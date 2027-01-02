import Lean
import LeanSVM.Verify.DslBoundCpiInvoke

/-!
# LeanSVM.Verify.CallSizes

The two stack sizes of a declared call, computed from the call (`lean-svm#245`): `reserve`, the account table, from
the number of accounts, and `ixReserve`, the instruction data, from its length. `CallSizes` holds the numbers with
the proof that they suffice, and `call_sizes` builds it. A number of accounts or a length that depends on a value of
the instruction is an error: the sizes of a call are constants of the program.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslBoundCpiExt

/-- Stack sizes that suffice for a call with these instruction data, account entries and `passed` maximum. -/
structure CallSizes {ι α β : Type} (data : α → UInt64 → β → IxBytes)
    (entries : α → UInt64 → β → BoundEntries ι) (passed : Option Nat) where
  reserve : UInt64
  ixReserve : UInt64
  ixAligned : ((ixReserve + 7) &&& 0xfffffffffffffff8) = ixReserve
  ixFits : ∀ a slot b, (data a slot b).byteLen ≤ ixReserve.toNat
  aligned : ((reserve + 7) &&& 0xfffffffffffffff8) = reserve
  fits : ∀ a slot b, 40 + 72 * ((entries a slot b).list.length + passed.getD 0) ≤ reserve.toNat

open Lean Meta Elab Tactic

private def dependsOnValue {α : Type} (what : String) (stuck : Expr) : MetaM α :=
  throwError "call_sizes: {what} of this call depends on a value, or is not built from constructors that Lean can \
    see:{indentExpr stuck}\nThe stack sizes of a call are constants of the program."

/-- `weight` summed over the elements of `list`. Only the list itself is evaluated, never what does not decide its
shape, so that an element may depend on values of the instruction. -/
private partial def sumList (what : String) (weight : Expr → MetaM Nat) (list : Expr) : MetaM Nat := do
  let list ← whnfD list
  match_expr list with
  | List.nil _ => return 0
  | List.cons _ head tail => return (← weight head) + (← sumList what weight tail)
  | _ => dependsOnValue what list

/-- How many bytes an atom of the instruction data takes, whatever its value. -/
private def atomBytes (atom : Expr) : MetaM Nat := do
  let atom ← whnfD atom
  match atom.getAppFn.constName? with
  | some ``IxAtom.u8 => return 1
  | some ``IxAtom.u16 => return 2
  | some ``IxAtom.u32 => return 4
  | some ``IxAtom.u64 => return 8
  | _ => dependsOnValue "the length of the data" atom

/-- The `passed` maximum, or 0 for a call without one. -/
private def passedMost (passed : Expr) : MetaM Nat := do
  let passed ← whnfD passed
  match_expr passed with
  | Option.none _ => return 0
  | Option.some _ max =>
    let max ← whnfD max
    let some n ← (evalNat max).run
      | throwError "call_sizes: the `passed` maximum is not a number:{indentExpr max}"
    return n
  | _ => dependsOnValue "the `passed` maximum" passed

/-- `CallSizes data entries passed`: `ixReserve` is the length of the data rounded up to 8, and `reserve` is
`40 + 72 * (number of entries + the `passed` maximum)`. -/
elab "call_sizes" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let type ← instantiateMVars (← goal.getType)
    let type := type.consumeMData
    let_expr CallSizes ι α β data entries passed := type
      | throwError "call_sizes: the goal is not `CallSizes data entries passed`"
    let most ← passedMost passed
    let (bytes, count) ← withLocalDeclD `a α fun a =>
      withLocalDeclD `slot (mkConst ``UInt64) fun slot =>
      withLocalDeclD `b β fun b => do
        let atoms ← mkAppM ``IxBytes.atoms #[mkAppN data #[a, slot, b]]
        let bytes ← sumList "the length of the data" atomBytes atoms
        let list ← mkAppM ``BoundEntries.list #[mkAppN entries #[a, slot, b]]
        let count ← sumList "the number of accounts" (fun _ => pure 1) list
        return (bytes, count)
    let number (n : Nat) : MetaM Expr := mkNumeral (mkConst ``UInt64) n
    let reserve ← number (40 + 72 * (count + most))
    let ixReserve ← number ((bytes + 7) / 8 * 8)
    let proofs ← goal.apply (← mkAppOptM ``CallSizes.mk
      #[some ι, some α, some β, some data, some entries, some passed, some reserve, some ixReserve])
    for proof in proofs do
      let (_, inner) ← proof.intros
      inner.withContext do
        match (← inner.getType).consumeMData with
        | target@(.app (.app (.app (.const ``Eq _) _) _) _) => inner.assign (← mkDecideProof target)
        | target =>
          let_expr LE.le _ _ low high := target
            | throwError "call_sizes: unexpected goal{indentExpr target}"
          let holds ← mkEqRefl (mkConst ``Bool.true)
          inner.assign (← mkAppOptM ``Nat.le_of_ble_eq_true #[some low, some high, some holds])
    replaceMainGoal []

end LeanSVM.Verify.DslBoundCpiExt
