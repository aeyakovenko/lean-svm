import LeanSVM.Verify.Apart
import LeanSVM.Verify.DslArith
import LeanSVM.Verify.DslEvent
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Compiler.CertifyDriver

/-!
Test of `LeanSVM.Verify.Apart` (`lean-svm#191`): a withdrawal that can fail, on a record, as a function of its own.
A loop calls it twice with one buffer. `call_spec` applies with every premise proved, and the program certifies.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.ApartTest
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith

structure Account where
  balance : UInt64
  amount : UInt64
  isOpen : Bool

@[inline] instance : InMemory Account :=
  InMemory.iso (fun a => (a.balance, a.amount, a.isOpen)) (fun (b, c, d) => ⟨b, c, d⟩) (fun _ => rfl)

/-- What is left, and the amount once more, to be read back. Fails on a closed account and on too small a balance. -/
@[inline] def withdraw (a : Account) : Scalar (UInt64 × UInt64) := do
  Scalar.require a.isOpen 100
  let left ← checkedSub a.balance a.amount 101
  Pure.pure (left, a.amount)

@[noinline] def withdrawFn (i o : Ptr) : SolanaM Unit :=
  unroll_entry_flat [Apart.body, withdraw, InMemory.load, InMemory.store, InMemory.size, checkedSub]
    (Apart.body withdraw i o)

theorem withdrawFn_eq : withdrawFn = Apart.body withdraw := by
  funext i o
  unfold withdrawFn
  exact DslEvent.verifiedBody_eq ..

/-- Every premise of `call_spec`, for a buffer of 40 bytes from a stack that has room for it. -/
theorem call_from_stack (a : Account) (s : SvmState) (low : 40 ≤ s.stackSp.toNat)
    (high : s.stackSp.toNat ≤ 0x200001000) :
    ∃ s', Apart.call (β := UInt64 × UInt64) withdrawFn (s.stackSp - 40) a { s with stackSp := s.stackSp - 40 } =
      Query.result s' (withdraw a).eval := by
  have argument : InMemory.bytes Account = 24 := rfl
  have result : InMemory.bytes (UInt64 × UInt64) = 16 := rfl
  have buffer : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr low)
  obtain ⟨s', _, _, h⟩ := Apart.call_spec withdraw withdrawFn withdrawFn_eq (s.stackSp - 40) a
    { s with stackSp := s.stackSp - 40 } (by rw [argument, result, buffer]; omega)
  exact ⟨s', h⟩

/-- Two withdrawals of `amount`, the second from what the first left. The buffer is allocated once, outside. -/
def twice (buf : Ptr) (amount : UInt64) (isOpen : Bool) (i balance : UInt64) : SolanaM UInt64 := do
  if _h : i < 2 then
    let r ← Apart.call (β := UInt64 × UInt64) withdrawFn buf (⟨balance, amount, isOpen⟩ : Account)
    twice buf amount isOpen (i + 1) r.1
  else
    return balance
termination_by 2 - i.toNat
decreasing_by
  have h : i.toNat < 2 := UInt64.lt_iff_toNat_lt.mp _h
  have : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  omega

def entry (input : Ptr) : SolanaM Unit :=
  unroll_entry_flat [Apart.call, InMemory.load, InMemory.store, InMemory.size] (do
    let balance ← loadU64 input 8
    let amount ← loadU64 input 16
    let isOpen ← loadU64 input 24
    let buf ← stackAlloc 40
    let left ← twice buf amount (isOpen == 1) 0 balance
    storeU64 input 32 left)

#eval show Lean.Elab.Command.CommandElabM Unit from do
  match LeanSVM.Compiler.compileEntrypointCertifiedStrict (← Lean.getEnv) ``entry with
  | .ok res =>
    if !res.lowerValid || res.heapBytes != 0 then throwError "{res.lowerValid} {res.heapBytes}"
    IO.println s!"[STRICT-CERT OK] calculate apart in a loop: insns={res.insnCount} stack={res.stackBytes}"
  | .error err => throwError "does not certify: {err}"

end LeanSVM.Verify.ApartTest
