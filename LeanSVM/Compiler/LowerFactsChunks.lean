import LeanSVM.Compiler.LowerFactsReplay
import LeanSVM.Verify.Hygiene

/-!
Block- and chunk-level certification of checked fact tables (`LeanSVM.Compiler.LowerFactsChunks`).

`LowerFactsReplay.CheckedRegFacts` and `CheckedNarrowFacts` need `checkRegFacts p cert = true`
and `checkNarrowFacts p cert = true`. For a program with hundreds of blocks a single kernel
reduction of either checker is impractical. This module splits both obligations into small,
independently kernel-checked pieces and composes them with ordinary lemmas.

## Trust boundary

* The fact tables (`RegFactsCert`, `NarrowFactsCert`), the reified out-slot summaries, call-site
  lists and reachability vectors are UNTRUSTED inputs. Any solver or script may produce them.
* Every accepted piece is a closed Boolean equation closed by `decide +kernel`, so the Lean
  kernel re-runs the corresponding slice of the checker. Nothing is taken from the host
  evaluator, and the tactic below only decides where to cut the list.
* Composition is by the theorems of this module, which depend only on the standard axioms
  `propext`, `Classical.choice` and `Quot.sound` (audited at the end of the file).

## Usage pattern

1. Reify `target`, `regFacts` and `narrowFacts` as Lean literals.
2. Blocks: `checkFunc cert f = true` by `certify_reg_func K`, and
   `checkNarrowFunc cert f = true` by `certify_narrow_func K`. Both cut
   `f.blocks.toList` into `K`-block chunks. `certify_block_chunks K` does the same for any goal
   `l.all p = true` (for example the per-function node lists of `LowerProgramReplay`).
3. Helper entries: `checkHelperEntry_of_isEmpty` when the helper has no entry facts, otherwise
   `checkHelperEntry_of_sites` against a literal call-site list (`sites_of_parts` splits that
   equation per function). The narrow versions are `checkHelperEntryNarrow_of_isEmpty`,
   `checkHelperEntryNarrow_of_sites` and `narrowSites_of_parts`.
   Call sites depend on `reachableSet f`, the most expensive single reduction for a large
   function. Prove `reachableSet f = reach` once per function for a literal `reach` and reuse
   it through `useReachFor_of_reach`, `funcSites_of_reach` and `funcNarrowSites_of_reach`.
4. Assemble with `CheckedRegFacts.ofParts` and `CheckedNarrowFacts.ofParts`, then feed both into `LowerProgramReplay`.

Blocks that are unreachable and fail their edge check are handled by `checkFunc_of_reach` and
`checkNarrowFunc_of_reach`, which take the reachability vector as a literal.
Not chunked: `reachableSet f = reach` is one reduction per function.
The block checks never evaluate `reachableSet`. It is needed only for call-site lists, that
is for helpers that carry entry facts, and it dominates the cost of that path.
`LowerFactsChunksExample` is the runnable end-to-end example.
-/

namespace LeanSVM.Compiler.LowerFactsChunks

open LeanSVM SBPF Compiler Proofs LowerProofs LowerIRBridge LowerCertificate
open LowerRegFacts LowerNarrowMask LowerFactsReplay

/-! ### Generic `List.all` slice composition -/

/-- Two adjacent slices `[i, i + a)` and `[i + a, i + a + b)` compose to `[i, i + a + b)`. -/
theorem all_slice_append {α : Type} {l : List α} {p : α → Bool} (i a b : Nat)
    (h₁ : ((l.drop i).take a).all p = true)
    (h₂ : ((l.drop (i + a)).take b).all p = true) :
    ((l.drop i).take (a + b)).all p = true := by
  rw [List.take_add, List.all_append, List.drop_drop, h₁, h₂, Bool.and_self]

/-- A checked prefix slice `[0, n)` and a checked remainder cover the whole list. When `n` is
    the length of `l` the remainder is the empty list. -/
theorem all_of_slice {α : Type} {l : List α} {p : α → Bool} (n : Nat)
    (h₁ : ((l.drop 0).take n).all p = true)
    (h₂ : (l.drop n).all p = true) :
    l.all p = true := by
  rw [← List.take_append_drop n l, List.all_append, h₂, Bool.and_true]
  exact h₁

/-- Append form of chunk composition for explicitly split lists. -/
theorem all_append_of {α : Type} {xs ys : List α} {p : α → Bool}
    (hx : xs.all p = true) (hy : ys.all p = true) : (xs ++ ys).all p = true := by
  rw [List.all_append, hx, hy, Bool.and_self]

/-- Cons form of chunk composition, for short lists assembled one element at a time. -/
theorem all_cons_of {α : Type} {x : α} {xs : List α} {p : α → Bool}
    (hx : p x = true) (hxs : xs.all p = true) : (x :: xs).all p = true := by
  rw [List.all_cons, hx, hxs, Bool.and_self]

/-- A list split at any index `k` is checked by checking both halves. -/
theorem all_of_take_drop {α : Type} {l : List α} {p : α → Bool} (k : Nat)
    (h₁ : (l.take k).all p = true) (h₂ : (l.drop k).all p = true) : l.all p = true := by
  rw [← List.take_append_drop k l]
  exact all_append_of h₁ h₂

/-- `flatMap` over a list split at any index `k`, for splitting call-site equations by hand. -/
theorem flatMap_of_take_drop {α β : Type} {l : List α} {g : α → List β} {a b : List β} (k : Nat)
    (h₁ : (l.take k).flatMap g = a) (h₂ : (l.drop k).flatMap g = b) : l.flatMap g = a ++ b := by
  rw [← List.take_append_drop k l, List.flatMap_append, h₁, h₂]

/-! ### Chunking tactic (`certify_block_chunks`) -/

section Tactic

open Lean Elab Tactic Meta

/-- Number of cons cells of a closed list term, found by kernel weak-head normalisation of its
    spine. This is only a hint for where to cut: a wrong value cannot make a proof succeed. -/
private partial def spineLength? (e : Expr) (acc : Nat := 0) : MetaM (Option Nat) := do
  match Kernel.whnf (← getEnv) (← getLCtx) e with
  | .error _ => return none
  | .ok r =>
    if r.isAppOfArity ``List.nil 1 then return some acc
    else if r.isAppOfArity ``List.cons 3 then spineLength? (r.getArg! 2) (acc + 1)
    else return none

/-- Run `tac` on a fresh goal of type `ty` and return the closed proof term. -/
private def closeWith (tac : Syntax) (ty : Expr) (what : MessageData) : TacticM Expr := do
  let g ← mkFreshExprSyntheticOpaqueMVar ty
  let rest ← try Tactic.run g.mvarId! (evalTactic tac) catch e =>
    throwError "certify_block_chunks: {what} was rejected:{indentD e.toMessageData}"
  unless rest.isEmpty do
    throwError "certify_block_chunks: {what} was left open by the closing tactic"
  instantiateMVars g

/-- Proof of `((l.drop i).take n).all p = true`, cutting `[i, i + n)` into balanced halves
    whose sizes are multiples of `k` until a slice has at most `k` elements. -/
private partial def certifySlice (tac : Syntax) (α l p : Expr) (k i n : Nat) : TacticM Expr := do
  if n ≤ k then
    let slice ← mkAppM ``List.take #[mkNatLit n, ← mkAppM ``List.drop #[mkNatLit i, l]]
    let ty ← mkEq (← mkAppM ``List.all #[slice, p]) (mkConst ``Bool.true)
    closeWith tac ty m!"chunk [{i}, {i + n})"
  else
    let a := ((n + k - 1) / k / 2) * k
    let h₁ ← certifySlice tac α l p k i a
    let h₂ ← certifySlice tac α l p k (i + a) (n - a)
    return mkAppN (mkConst ``all_slice_append)
      #[α, l, p, mkNatLit i, mkNatLit a, mkNatLit (n - a), h₁, h₂]

/-- `certify_block_chunks K` proves a goal `l.all p = true` for a closed list `l` by cutting it
    into chunks of at most `K` elements. Each chunk becomes its own closed goal
    `((l.drop i).take n).all p = true`, closed by `decide +kernel` (or by the tactic given after
    `using`), and the chunks are composed with `all_slice_append` and `all_of_slice`. A failing
    chunk is reported with its index range. -/
syntax (name := certifyBlockChunks) "certify_block_chunks " num (" using " tacticSeq)? : tactic

@[tactic certifyBlockChunks] def evalCertifyBlockChunks : Tactic := fun stx => do
  let k := stx[1].isNatLit?.getD 0
  if k == 0 then throwError "certify_block_chunks: the chunk size must be positive"
  let dflt ← `(tactic| decide +kernel)
  let tac : Syntax := if stx[2].isNone then dflt.raw else stx[2][1]
  let goal ← getMainGoal
  goal.withContext do
    let ty ← instantiateMVars (← goal.getType)
    let some (_, lhs, rhs) := ty.eq? | throwError "certify_block_chunks: expected `l.all p = true`"
    unless lhs.isAppOfArity ``List.all 3 && rhs.isConstOf ``Bool.true do
      throwError "certify_block_chunks: expected `l.all p = true`, got{indentExpr ty}"
    let α := lhs.getArg! 0
    let l := lhs.getArg! 1
    let p := lhs.getArg! 2
    unless (← getLevel α).isEquiv (.succ .zero) do
      throwError "certify_block_chunks: the element type must live in `Type`"
    let some n ← spineLength? l
      | throwError "certify_block_chunks: the list is not a closed term with a finite spine"
    let h₁ ← certifySlice tac α l p k 0 n
    let restTy ← mkEq (← mkAppM ``List.all #[← mkAppM ``List.drop #[mkNatLit n, l], p])
      (mkConst ``Bool.true)
    let h₂ ← closeWith tac restTy m!"the remainder after index {n}"
    let prf := mkAppN (mkConst ``all_of_slice) #[α, l, p, mkNatLit n, h₁, h₂]
    unless (← isDefEq (← inferType prf) ty) do
      throwError "certify_block_chunks: internal error, the composed chunks do not match the goal"
    goal.assign prf
    replaceMainGoal []

end Tactic

/-! ### Register facts: blocks, reachability, helper entries, call sites -/

/-- Chunk composition for register-fact block checks. -/
theorem checkRegBlocks_append {cert : RegFactsCert} {f : Func} {xs ys : List Block}
    (hx : xs.all (checkRegBlock cert f) = true) (hy : ys.all (checkRegBlock cert f) = true) :
    (xs ++ ys).all (checkRegBlock cert f) = true :=
  all_append_of hx hy

/-- Reach-aware function check against a literal reachability vector `reach` and flag `ur`.
    Unreachable blocks are skipped exactly as in `checkFunc`. -/
theorem checkFunc_of_reach {cert : RegFactsCert} {f : Func} {reach : Array Bool} {ur : Bool}
    (hReach : reachableSet f = reach) (hUr : useReach cert f = ur)
    (h : f.blocks.toList.all
      (fun b => (ur && !(reach[b.id]?.getD false)) || checkRegBlock cert f b) = true) :
    checkFunc cert f = true := by
  subst hReach hUr
  exact h

/-- A helper without block-0 entry facts passes the entry check for every call-site list. -/
theorem checkHelperEntry_of_isEmpty {S : List CallSite} {cert : RegFactsCert} {f : Func}
    (h : (entryFacts cert f 0).isEmpty = true) : checkHelperEntry S cert f = true := by
  unfold checkHelperEntry
  rw [List.isEmpty_iff.mp h]
  rfl

/-- Helper-entry check against a literal call-site list `S`. -/
theorem checkHelperEntry_of_sites {p : Program} {cert : RegFactsCert} {S : List CallSite}
    {f : Func} (hS : sites p cert = S) (h : checkHelperEntry S cert f = true) :
    checkHelperEntry (sites p cert) cert f = true := by
  subst hS
  exact h

/-- Call sites contributed by one function (the per-function body of `sites`). -/
def funcSites (C : RegFactsCert) (f : Func) : List CallSite :=
  let reach := reachableSet f
  let ur := useReach C f
  f.blocks.toList.flatMap fun b =>
    if ur && !(reach[b.id]?.getD false) then []
    else scanCalls (entryFacts C f b.id) b.stmts.toList

/-- `useReach` and `useReachNarrow` against a literal reachability vector, so the flag costs
    one cheap pass instead of a second reachability search. -/
theorem useReachFor_of_reach {nonEmpty : Bool} {f : Func} {reach : Array Bool}
    (hReach : reachableSet f = reach) :
    useReachFor nonEmpty f = (nonEmpty && reach[0]?.getD false &&
      f.blocks.toList.all fun b =>
        !(reach[b.id]?.getD false) ||
        (edges b.term).all fun e =>
          match findBlock? f.blocks.toList e.target with
          | none => true
          | some _ => reach[e.target]?.getD false) := by
  subst hReach
  rfl

/-- One function's call sites against a literal reachability vector and flag. -/
theorem funcSites_of_reach {C : RegFactsCert} {f : Func} {reach : Array Bool} {ur : Bool}
    {S : List CallSite} (hReach : reachableSet f = reach) (hUr : useReach C f = ur)
    (h : (f.blocks.toList.flatMap fun b =>
      if ur && !(reach[b.id]?.getD false) then []
      else scanCalls (entryFacts C f b.id) b.stmts.toList) = S) :
    funcSites C f = S := by
  subst hReach hUr
  exact h

/-- Per-function split of the `sites p C = S` equation. -/
theorem sites_of_parts {p : Program} {C : RegFactsCert} {sE sH : List CallSite}
    (hE : funcSites C p.entry = sE) (hH : p.helpers.toList.flatMap (funcSites C) = sH) :
    sites p C = sE ++ sH := by
  subst hE hH
  exact List.flatMap_cons

/-! ### Narrow facts: blocks, reachability, helper entries, call sites -/

/-- Chunk composition for narrow-mask block checks. -/
theorem checkNarrowBlocks_append {cert : NarrowFactsCert}
    {f : Func} {xs ys : List Block}
    (hx : xs.all (checkNarrowBlock cert f) = true)
    (hy : ys.all (checkNarrowBlock cert f) = true) :
    (xs ++ ys).all (checkNarrowBlock cert f) = true :=
  all_append_of hx hy

/-- Reach-aware narrow function check against a literal reachability vector and flag. -/
theorem checkNarrowFunc_of_reach {cert : NarrowFactsCert}
    {f : Func} {reach : Array Bool} {ur : Bool}
    (hReach : reachableSet f = reach) (hUr : useReachNarrow cert f = ur)
    (h : f.blocks.toList.all
      (fun b => (ur && !(reach[b.id]?.getD false)) || checkNarrowBlock cert f b) = true) :
    checkNarrowFunc cert f = true := by
  subst hReach hUr
  exact h

/-- A helper without block-0 narrow entry facts passes the entry check for every site list. -/
theorem checkHelperEntryNarrow_of_isEmpty {S : List NarrowCallSite} {cert : NarrowFactsCert}
    {f : Func} (h : (entryNarrowFacts cert f 0).isEmpty = true) :
    checkHelperEntryNarrow S cert f = true := by
  unfold checkHelperEntryNarrow
  rw [List.isEmpty_iff.mp h]
  rfl

/-- Narrow helper-entry check against a literal call-site list `S`. -/
theorem checkHelperEntryNarrow_of_sites {p : Program}
    {cert : NarrowFactsCert} {S : List NarrowCallSite} {f : Func}
    (hS : narrowSites p cert = S) (h : checkHelperEntryNarrow S cert f = true) :
    checkHelperEntryNarrow (narrowSites p cert) cert f = true := by
  subst hS
  exact h

/-- Narrow call sites contributed by one function (the per-function body of `narrowSites`). -/
def funcNarrowSites (C : NarrowFactsCert) (f : Func) :
    List NarrowCallSite :=
  let reach := reachableSet f
  let ur := useReachNarrow C f
  f.blocks.toList.flatMap fun b =>
    if ur && !(reach[b.id]?.getD false) then []
    else scanNarrowCalls (entryNarrowFacts C f b.id) b.stmts.toList

/-- One function's narrow call sites against a literal reachability vector and flag. -/
theorem funcNarrowSites_of_reach {C : NarrowFactsCert} {f : Func}
    {reach : Array Bool} {ur : Bool} {S : List NarrowCallSite}
    (hReach : reachableSet f = reach) (hUr : useReachNarrow C f = ur)
    (h : (f.blocks.toList.flatMap fun b =>
      if ur && !(reach[b.id]?.getD false) then []
      else scanNarrowCalls (entryNarrowFacts C f b.id) b.stmts.toList) = S) :
    funcNarrowSites C f = S := by
  subst hReach hUr
  exact h

/-- Per-function split of the `narrowSites p C = S` equation. -/
theorem narrowSites_of_parts {p : Program}
    {C : NarrowFactsCert} {sE sH : List NarrowCallSite}
    (hE : funcNarrowSites C p.entry = sE)
    (hH : p.helpers.toList.flatMap (funcNarrowSites C) = sH) :
    narrowSites p C = sE ++ sH := by
  subst hE hH
  exact List.flatMap_cons

/-! ### Out-slot summaries -/

/-! ### Assembly against literal out-slot summaries -/

/-! ### Function-level wrapper tactics -/

/-- `certify_reg_func K` proves `checkFunc cert f = true` in `K`-block chunks. -/
macro "certify_reg_func " k:num : tactic =>
  `(tactic| exact checkFunc_of_listAll (by certify_block_chunks $k))

/-- `certify_narrow_func K` proves `checkNarrowFunc cert f = true` in `K`-block
    chunks. -/
macro "certify_narrow_func " k:num : tactic =>
  `(tactic| exact checkNarrowFunc_of_listAll (by certify_block_chunks $k))

end LeanSVM.Compiler.LowerFactsChunks

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerFactsChunks.")
