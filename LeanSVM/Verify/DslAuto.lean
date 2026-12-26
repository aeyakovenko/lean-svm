import LeanSVM.Verify.DslArith
import LeanSVM.Verify.DslEvent
import LeanSVM.Verify.DslMultiWrite
import LeanSVM.Verify.VerifiedCpiHandler
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.DslWritesExt
import LeanSVM.Verify.DslIxSysvar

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
/-- Unfold the program's own queries: every definition outside the SDK whose value is a `Query`. A handler's read is
usually built from a few of them, and their reads are what `Bounded` is about. -/
elab "dsl_unfold_queries" : tactic => do
  for _ in [0:64] do
    let goal ← getMainGoal
    let type ← instantiateMVars (← goal.getType)
    let env ← getEnv
    let found ← type.getUsedConstants.filterM fun name => do
      if name.getRoot == `LeanSVM then return false
      let some info := env.find? name | return false
      unless info.hasValue do return false
      forallTelescopeReducing info.type fun _ result => return result.getAppFn.isConstOf ``Query
    if found.isEmpty then return
    let unfolded ← deltaExpand type found.contains
    replaceMainGoal [← goal.replaceTargetDefEq (← Core.betaReduce unfolded)]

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

/-- Every word of a literal list of writes fits in the declared size of its account. -/
scoped macro "dsl_fits " h:ident : tactic =>
  `(tactic| (
    intro x a slot b _ _ _ _ _
    simp only [$h:ident, LeanSVM.Writes.putPubkey, LeanSVM.Writes.putPubkeyWords, LeanSVM.Writes.put,
      LeanSVM.Writes.nil, LeanSVM.Verify.HandlerContract.Contract.Fits]
    repeat' apply And.intro
    all_goals
      dsl_each
        dsimp only
        decide))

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
          dsl_each
            dsimp only
            decide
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
    all_goals decide))

/-- `Bounded` of a handler: the specs are well formed and every read is inside a declared size. -/
scoped syntax (name := dsl_boundedTac) "dsl_bounded " ident (ppSpace colGt term:max)* : tactic
scoped macro_rules
  | `(tactic| dsl_bounded $h:ident $args*) =>
  `(tactic| (
    refine ($h $args*).bounded ?wf (fun x _ $(Lean.mkIdent `sat):ident _ => ?read)
    case wf => dsl_each decide
    case read =>
      first
      | (svm_query_bounds [$h]; all_goals dsl_in_spec $(Lean.mkIdent `sat))
      | (try dsimp only [$h:ident]
         dsl_unfold_queries
         svm_query_bounds [$h, LeanSVM.Verify.DslIxSysvar.queryU16]
         all_goals dsl_in_spec $(Lean.mkIdent `sat))))

end LeanSVM.Verify
