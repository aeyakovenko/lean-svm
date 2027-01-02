import LeanSVM.Verify.DslArith
import LeanSVM.Verify.DslEvent
import LeanSVM.Verify.DslMultiWrite
import LeanSVM.Verify.VerifiedCpiHandler
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.DslWritesExt
import LeanSVM.Verify.DslIxSysvar
import LeanSVM.Verify.QueryShared
import LeanSVM.Verify.QueryTrailing

/-!
# Short proofs about DSL handlers

Every certified handler needs `Safe` (writes go to distinct writable accounts of the program and fit) and
`Bounded` (no read leaves an account). Both follow from the declared specs:

```
theorem cast_safe (now : UInt64) : (cast now).toUpdateN.Safe := by dsl_safe cast now
theorem cast_bounded (now : UInt64) : (cast now).toUpdateN.Bounded := by dsl_bounded cast now
```

A handler with arguments: `dsl_safe request now`.

Two more for the proofs of promises: `dsl_unpack h at read compute` and `dsl_read_back`.

If `dsl_safe` or `dsl_bounded` fails, use the handler's `safe` or `bounded` theorem by hand.
-/
namespace LeanSVM.Verify

open LeanSVM.Verify.Query

open Lean Meta Elab Tactic in
/-- Unfold the queries a handler's read is built from: every definition whose value is a `Query`, except the SDK's
own reads in the `Query` namespace, which have bounds lemmas. -/
elab "dsl_unfold_queries" : tactic => do
  for _ in [0:64] do
    let goal ← getMainGoal
    let type ← instantiateMVars (← goal.getType)
    let env ← getEnv
    let found ← type.getUsedConstants.filterM fun name => do
      if (`LeanSVM.Verify.Query).isPrefixOf name then return false
      let some info := env.find? name | return false
      unless info.hasValue do return false
      forallTelescopeReducing info.type fun _ result => return result.getAppFn.isConstOf ``Query
    if found.isEmpty then return
    let unfolded ← deltaExpand type found.contains
    replaceMainGoal [← goal.replaceTargetDefEq (← Core.betaReduce unfolded)]

open Lean Meta Elab Tactic in
/-- Unfold the program's own definitions in the goal: an offset that depends on a byte of the data is often a function
of the program with a few values. -/
elab "dsl_delta_own" : tactic => do
  let goal ← getMainGoal
  let type ← instantiateMVars (← goal.getType)
  let env ← getEnv
  let library := [`Init, `Std, `Lean, `LeanSVM]
  let own := type.getUsedConstants.filter fun name =>
    let other := match env.getModuleIdxFor? name with
      | some i => !library.contains env.header.moduleNames[i.toNat]!.getRoot
      | none => true
    other && (env.find? name).any fun info => info.hasValue
  let unfolded ← deltaExpand type own.contains
  replaceMainGoal [← goal.replaceTargetDefEq (← Core.betaReduce unfolded)]

open Lean Meta Elab Tactic in
/-- Split every hypothesis that says what an `if` returned, so that what the read checked before is at hand. -/
partial def splitGuards (goal : MVarId) (fuel : Nat) : MetaM (List MVarId) := goal.withContext do
  if fuel == 0 then return [goal]
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let some (_, lhs, _) := (← instantiateMVars decl.type).eq? | continue
    unless lhs.isAppOfArity ``ite 5 || lhs.isAppOfArity ``dite 5 do continue
    let some goals ← splitLocalDecl? goal decl.fvarId | continue
    return (← goals.mapM fun g => splitGuards g (fuel - 1)).flatten
  return [goal]

open Lean Elab Tactic in
elab "dsl_split_guards" : tactic => do replaceMainGoal (← splitGuards (← getMainGoal) 8)

open Lean Elab Tactic in
/-- Fails unless the goal reads a trailing account. -/
elab "dsl_reads_trailing" : tactic => do
  unless (← instantiateMVars (← (← getMainGoal).getType)).getUsedConstants.contains ``Query.findTrailing do
    throwError "no trailing account is read"

open Lean Meta Elab Tactic in
/-- The goal about the reads of `shared` becomes the goal about its `spec`. They are equal by definition; rewriting does
not work, because the spec may be unfolded already and the proof that the compiled copy runs it still names it. -/
elab "dsl_open_shared" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
  let type ← instantiateMVars (← goal.getType)
  unless type.isAppOf ``Query.bounded do throwError "not the reads of a query"
  let args := type.getAppArgs
  let query := args[args.size - 2]!
  unless query.isAppOf ``Query.shared do throwError "not the reads of a shared check"
  let parts := query.getAppArgs
  let only ← mkAppM ``Query.onlyInputs #[args.back!, parts[parts.size - 4]!]
  let target ← mkAppM ``Query.bounded #[parts[parts.size - 3]!, only]
  replaceMainGoal [← goal.replaceTargetDefEq target]

open Lean Meta Elab Tactic in
/-- One read of a trailing account that passed its check: inside the size that the check guarantees. It looks at the
read's account first, so that it costs nothing on any other goal. -/
elab "dsl_trailing_read" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
  let type ← instantiateMVars (← goal.getType)
  unless type.isAppOf ``Query.bounded do throwError "not the reads of a query"
  let query := type.getAppArgs[type.getAppNumArgs - 2]!
  unless query.isAppOf ``Query.byte || query.isAppOf ``Query.word || query.isAppOf ``Query.tag do
    throwError "not a read of a field"
  unless query.getAppArgs.any (·.isAppOf ``Option.none) do throwError "not a trailing account"
  let fits ← whnfHeadPred type fun e => return !e.isAppOf ``Query.Fits
  replaceMainGoal [← goal.replaceTargetDefEq fits]
  evalTactic (← `(tactic|
    refine LeanSVM.Verify.VerifiedHandler.AccountSpec.Sat.fits (by assumption) (by decide) (by
      first
      | decide
      | (dsl_delta_own; repeat' split
         all_goals decide))))

/-- Take the reads apart as far as the trailing accounts that are looked for, so that what follows knows that each
account found passed its check. -/
scoped macro "dsl_trailing" : tactic =>
  `(tactic| (
    repeat' first
      | with_reducible refine LeanSVM.Verify.Query.findTrailing_bounded ?_ (by decide) (fun _ _ => ?_)
      | with_reducible refine LeanSVM.Verify.Query.branch_bounded (fun _ => ?_) (fun _ => ?_)
      | with_reducible refine LeanSVM.Verify.Query.bounded_bind.mpr ⟨?_, fun _ _ => ?_⟩
      | dsl_open_shared))

/-! ### Reads at an offset computed from data

The query compares the account's size with the offset before it reads: `check (size >= a + s)`, then a field at
`a + k` within those `s` bytes. All that is left is that `a + s` does not wrap, which holds because `a` is built from
narrow numbers. -/

/-- A field at `a + k` is inside an account whose size was compared with `a + s`. -/
theorem inside_checked {a s k size : UInt64} {w bound : Nat} (checked : size ≥ a + s) (low : a.toNat ≤ bound)
    (small : bound + s.toNat < 18446744073709551616) (within : k.toNat + w ≤ s.toNat) :
    (a + k).toNat + w ≤ size.toNat := by
  have h : (a + s).toNat ≤ size.toNat := UInt64.le_iff_toNat_le.mp checked
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)] at h
  have := Nat.mod_le (a.toNat + k.toNat) (2 ^ 64)
  rw [UInt64.toNat_add]
  omega

theorem toNat_add_bound {a b : UInt64} {m n : Nat} (ha : a.toNat ≤ m) (hb : b.toNat ≤ n) : (a + b).toNat ≤ m + n := by
  rw [UInt64.toNat_add]
  exact Nat.le_trans (Nat.mod_le _ _) (Nat.add_le_add ha hb)

theorem toNat_mul_bound {a b : UInt64} {m n : Nat} (ha : a.toNat ≤ m) (hb : b.toNat ≤ n) : (a * b).toNat ≤ m * n := by
  rw [UInt64.toNat_mul]
  exact Nat.le_trans (Nat.mod_le _ _) (Nat.mul_le_mul ha hb)

/-- A remainder by a `u32` that is not zero. -/
theorem toNat_mod_u32_bound {a : UInt64} {b : UInt32} (nonzero : ¬b = 0) : (a % b.toUInt64).toNat ≤ 4294967296 := by
  rw [UInt64.toNat_mod, UInt32.toNat_toUInt64]
  have : b.toNat ≠ 0 := fun h => nonzero (UInt32.toNat_inj.mp h)
  have := Nat.mod_lt a.toNat (y := b.toNat) (by omega)
  have := b.toNat_lt
  omega

theorem toNat_u32_bound (b : UInt32) : b.toUInt64.toNat ≤ 4294967296 := by
  rw [UInt32.toNat_toUInt64]
  exact Nat.le_of_lt b.toNat_lt

theorem toNat_ite_bound {p : Prop} [Decidable p] {a b : UInt64} {m n : Nat} (ha : p → a.toNat ≤ m)
    (hb : ¬p → b.toNat ≤ n) : (if p then a else b).toNat ≤ max m n := by
  split
  · exact Nat.le_trans (ha ‹_›) (Nat.le_max_left _ _)
  · exact Nat.le_trans (hb ‹_›) (Nat.le_max_right _ _)

/-- A bound of a number computed from constants and `u32` reads. -/
scoped macro "dsl_bound" : tactic =>
  `(tactic| (
    repeat' first
      | apply LeanSVM.Verify.toNat_ite_bound (fun _ => ?_) (fun _ => ?_)
      | apply LeanSVM.Verify.toNat_add_bound
      | apply LeanSVM.Verify.toNat_mul_bound
      | exact LeanSVM.Verify.toNat_mod_u32_bound (by assumption)
      | exact LeanSVM.Verify.toNat_u32_bound _
      | exact Nat.le_refl _))

/-- A read at a computed offset, inside the size that the query checked before it. -/
scoped macro "dsl_checked" : tactic =>
  `(tactic| (
    refine LeanSVM.Verify.inside_checked (by assumption) (by dsl_bound) (by decide) (by decide)))

/-- Membership in a literal list, with an unknown part of the element. -/
scoped macro "dsl_mem" : tactic =>
  `(tactic| (
    repeat
      first
      | exact List.Mem.head _
      | apply List.Mem.tail
    done))

scoped macro "dsl_omega" : tactic =>
  `(tactic| (
    try simp only [LeanSVM.Verify.HandlerContract.patch_size]
    omega))

/-- Read a word or an address back from account data that was just written. -/
scoped macro "dsl_read_back" : tactic =>
  `(tactic| simp (disch := dsl_omega) only [LeanSVM.Verify.byteArrayReadPubkey,
    LeanSVM.Verify.HandlerContract.Contract.byteArrayReadU64_patch_u64,
    LeanSVM.Verify.HandlerCpiWriteback.byteArrayReadU64_patch_disjoint,
    LeanSVM.Verify.HandlerContract.patch_size, and_self, and_true, true_and])

/-- Turn a successful `read` and `compute` of the handler into the conditions they checked, stated on the
    accounts. -/
scoped macro "dsl_unpack " h:ident loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| (
    svm_query_ok [$h, LeanSVM.Verify.DslPubkeyQuery.readKey, LeanSVM.Verify.DslPubkeyQuery.pubkeyField] $[$loc]?
    try dsimp (config := { instances := true }) only [LeanSVM.Verify.Query.Key.get] $[$loc]?
    try simp only [LeanSVM.Verify.DslArith.checkedAdd_eval_ok_iff, LeanSVM.Verify.DslArith.checkedSub_eval_ok_iff,
      LeanSVM.Verify.DslArith.checkedMul_eval_ok_iff, LeanSVM.Verify.DslArith.requireLt_eval_ok_iff,
      LeanSVM.Verify.DslArith.requireLe_eval_ok_iff, LeanSVM.Verify.DslArith.requireEq_eval_ok_iff,
      LeanSVM.Verify.DslArith.requireNe_eval_ok_iff, LeanSVM.Verify.DslArith.requirePos_eval_ok_iff,
      decide_eq_true_eq, bne_iff_ne] $[$loc]?))

/-- A property of every element of a literal list, one element at a time. -/
scoped macro "dsl_each " t:tacticSeq : tactic =>
  `(tactic| (
    repeat (refine List.forall_mem_cons.2 ⟨by $t, ?_⟩)
    exact fun _ none => nomatch none))

/-- Every word of a list of writes fits in the size of its account: the offsets are closed terms, however the list is
built, so the whole list is computed. -/
scoped macro "dsl_words" : tactic =>
  `(tactic| (
    intro f hf
    refine of_decide_eq_true ((List.all_eq_true
      (p := fun g : UInt64 × UInt64 => decide (g.1.toNat + 8 ≤ _))).mp ?_ f hf)
    first
    | rfl
    | (split <;> rfl)))

/-- Every word of the writes fits in the declared size of its account. -/
scoped macro "dsl_fits " h:ident : tactic =>
  `(tactic| (
    intro x a slot b _ _ _ _ _
    simp only [$h:ident, LeanSVM.Writes.putPubkey, LeanSVM.Writes.putPubkeyWords, LeanSVM.Writes.put,
      LeanSVM.Writes.nil, LeanSVM.Verify.HandlerContract.Contract.Fits]
    repeat' apply And.intro
    all_goals dsl_words))

/-- A property of every element of `Fin k`, for a literal `k`. -/
scoped macro "dsl_fin " t:tacticSeq : tactic =>
  `(tactic| (
    intro i
    revert i
    repeat
      refine Fin.cases ?_ ?_
      next => $t
    exact fun i => i.elim0))

/-- `Safe` of a handler, of any kind. -/
scoped syntax (name := dsl_safeTac) "dsl_safe " ident (ppSpace colGt term:max)* : tactic
scoped macro_rules
  | `(tactic| dsl_safe $h:ident $args*) =>
  `(tactic| (first
    | refine' ($h $args*).safe ?mem ?wr ?own ?fit
      case mem => dsl_mem
      case wr => rfl
      case own => rfl
      case fit => dsl_fits $h
    | refine' ($h $args*).safe
        (tSpecs := fun i => ((($h $args*).specs.find? (·.1 == ($h $args*).targets i)).map (·.2)).getD {})
        ?dist ?mem ?wr ?own ?fit
      case mem => dsl_fin dsl_mem
      case wr => dsl_fin rfl
      case own => dsl_fin rfl
      case dist =>
        intro i
        revert i
        repeat
          refine Fin.cases ?_ ?_
          next =>
            dsl_fin
              intro ne
              first
              | exact absurd rfl ne
              | refine Or.inl ?_
                dsl_mem
              | refine Or.inr ?_
                dsl_mem
        exact fun i => i.elim0
      case fit =>
        intro x a slot b _ _ _ _ _
        dsl_fin
          simp only [$h:ident, LeanSVM.Writes.putPubkey, LeanSVM.Writes.putPubkeyWords, LeanSVM.Writes.put,
            LeanSVM.Writes.nil, LeanSVM.Verify.HandlerContract.Contract.Fits]
          dsl_words
    | fail "dsl_safe: each written account needs a spec with `writable := true` and `owner := .program`, two \
        written accounts a pair in `distinct`, and every write inside `minSize`"))

/-- A read inside the declared size of one of the specs stays inside the account. -/
theorem fits_of_specs {ι : Type} {specs : List (ι × VerifiedHandler.AccountSpec ι)} {x : Query.Inputs ι}
    (sat : ∀ p ∈ specs, p.2.Sat x p.1) {i : ι} {spec : VerifiedHandler.AccountSpec ι} {off : UInt64} {w : Nat}
    (mem : (i, spec) ∈ specs) (wide : 0 < w) (inside : off.toNat + w ≤ spec.minSize.toNat) :
    Query.Fits x i off w := (sat _ mem).fits wide inside

/-- A read left over is inside the declared size of a spec. -/
scoped macro "dsl_in_spec " sat:term : tactic =>
  `(tactic| (
    show LeanSVM.Verify.Query.Fits _ _ _ _
    apply fits_of_specs $sat
    case mem => dsl_mem
    all_goals first
      | decide
      | (dsl_delta_own; repeat' split
         all_goals decide)))

/-- `Bounded` of a handler: the specs are well formed and every read is inside a declared size. -/
scoped syntax (name := dsl_boundedTac) "dsl_bounded " ident (ppSpace colGt term:max)* : tactic
scoped macro_rules
  | `(tactic| dsl_bounded $h:ident $args*) =>
  `(tactic| (
    refine ($h $args*).bounded ?wf (fun x hIx $(Lean.mkIdent `sat):ident _ => ?read)
    case wf => dsl_each decide
    case read =>
      first
      | ((try dsimp only [$h:ident]
          dsl_unfold_queries)
         dsl_reads_trailing
         dsl_trailing
         all_goals try exact True.intro
         all_goals try dsl_trailing_read
         all_goals try svm_query_bounds [$h, LeanSVM.Verify.DslIxSysvar.queryU16]
         all_goals first
           | exact Nat.le_trans (by decide) hIx
           | exact LeanSVM.Verify.Query.requireLamports_bounded _ _ _
           | dsl_in_spec $(Lean.mkIdent `sat)
           | dsl_checked
           | (dsl_split_guards <;> (simp_all <;> decide)))
      | (svm_query_bounds [$h]
         all_goals first
           | exact Nat.le_trans (by decide) hIx
           | dsl_in_spec $(Lean.mkIdent `sat)
           | dsl_checked
           | (dsl_split_guards <;> (simp_all <;> decide)))
      | (try dsimp only [$h:ident]
         dsl_unfold_queries
         svm_query_bounds [$h, LeanSVM.Verify.DslIxSysvar.queryU16]
         all_goals first
           | exact Nat.le_trans (by decide) hIx
           | dsl_in_spec $(Lean.mkIdent `sat)
           | dsl_checked
           | (dsl_split_guards <;> (simp_all <;> decide)))))

end LeanSVM.Verify
