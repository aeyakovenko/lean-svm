import LeanSVM.Verify.DslArith
import LeanSVM.Verify.DslEvent
import LeanSVM.Verify.DslMultiWrite
import LeanSVM.Verify.VerifiedCpiHandler
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.DslWritesExt

/-!
# Short proofs about DSL handlers

Every certified handler needs `Safe` (writes go to distinct writable accounts of the program and fit) and
`Bounded` (no read leaves an account). Both follow from the declared specs:

```
theorem cast_safe : cast.toUpdate2.Safe := by dsl_safe cast
theorem cast_bounded : cast.toUpdate2.Bounded := by dsl_bounded cast
```

A handler with arguments: `dsl_safe request now`.

Two more for the proofs of promises: `dsl_unpack h at read compute` and `dsl_read_back`.

If `dsl_safe` or `dsl_bounded` fails, use the handler's `safe` or `bounded` theorem by hand.
-/
namespace LeanSVM.Verify

open LeanSVM.Verify.Query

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
    | refine' ($h $args*).safe ?dist ?mem1 ?wr1 ?own1 ?mem2 ?wr2 ?own2 ?fit
      case mem1 => dsl_mem
      case wr1 => rfl
      case own1 => rfl
      case mem2 => dsl_mem
      case wr2 => rfl
      case own2 => rfl
      case dist =>
        first
        | refine Or.inl ?_
          dsl_mem
        | refine Or.inr ?_
          dsl_mem
      case fit => dsl_fits $h
    | refine' ($h $args*).safe ?dist ?mem1 ?wr1 ?own1 ?mem2 ?wr2 ?fit
      case mem1 => dsl_mem
      case wr1 => rfl
      case own1 => rfl
      case mem2 => dsl_mem
      case wr2 => rfl
      case dist =>
        first
        | refine Or.inl ?_
          dsl_mem
        | refine Or.inr ?_
          dsl_mem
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

/-- `Bounded` of a handler: the specs are well formed and every read is inside a declared size. -/
scoped syntax (name := dsl_boundedTac) "dsl_bounded " ident (ppSpace colGt term:max)* : tactic
scoped macro_rules
  | `(tactic| dsl_bounded $h:ident $args*) =>
  `(tactic| (
    refine ($h $args*).bounded ?wf (fun x _ sat _ => ?read)
    case wf => dsl_each decide
    case read =>
      svm_query_bounds [$h]
      all_goals
        show LeanSVM.Verify.Query.Fits _ _ _ _
        apply fits_of_specs sat
        case mem => dsl_mem
        all_goals decide))

end LeanSVM.Verify
