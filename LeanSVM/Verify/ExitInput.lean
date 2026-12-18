import LeanSVM.Verify.ExitViewAuto
import LeanSVM.Verify.CheckedDispatch
import LeanSVM.Verify.Hygiene

/-! Receipt checks shared by request, cancellation and redemption of a delayed exit. -/
set_option autoImplicit false
namespace LeanSVM.Verify.ExitViewAuto
open LeanSVM LeanSVM.Verify TxForward
open LeanSVM.AccountView (keyPtr ownerPtr dataPtr)
open LeanSVM.Verify.CheckedDispatch (bind_ok)

/-- Exact-size account with a four-byte discriminator at the beginning of its data. -/
abbrev OwnedRecord (s : SvmState) (prog : Ptr) (size : UInt64) (magic : UInt32) (a : AccountView) : Prop :=
  readPubkey s (ownerPtr a) = readPubkey s prog ∧
  s.readU64 (a + ABI.accDataLenOffset) = size ∧ s.readU32 (dataPtr a + 0) = magic

/-- A receipt binds the signer to the specified pool or vault. Both offsets are in its data. -/
structure ExitInput (s : SvmState) (prog : Ptr) (parent receipt owner : AccountView)
    (size : UInt64) (magic : UInt32) (parentOff ownerOff : UInt64) : Prop where
  auth : (s.readU8 (owner + ABI.accIsSignerOffset) != 0) = true
  record : OwnedRecord s prog size magic receipt
  bound : readPubkey s (dataPtr receipt + parentOff) = readPubkey s (keyPtr parent)
  mine : readPubkey s (dataPtr receipt + ownerOff) = readPubkey s (keyPtr owner)

variable {s : SvmState} {prog size parent receipt owner parentOff ownerOff : Ptr} {magic : UInt32}
  {α : Type} {next : SolanaM α} {e₁ e₂ e₃ e₄ e₅ : UInt64}

/-- Expose primitive boolean guards for forward execution through interleaved checks. -/
theorem OwnedRecord.guards (h : OwnedRecord s prog size magic receipt) :
    readPubkey s (ownerPtr receipt) = readPubkey s prog ∧
    (s.readU64 (receipt + ABI.accDataLenOffset) == size) = true ∧
    (s.readU32 (dataPtr receipt + 0) == magic) = true :=
  ⟨h.1, beq_iff_eq.mpr h.2.1, beq_iff_eq.mpr h.2.2⟩

theorem ExitInput.guards (h : ExitInput s prog parent receipt owner size magic parentOff ownerOff) :
    (s.readU8 (owner + ABI.accIsSignerOffset) != 0) = true ∧
    (decide (readPubkey s (dataPtr receipt + parentOff) = readPubkey s (keyPtr parent))) = true ∧
    (decide (readPubkey s (dataPtr receipt + ownerOff) = readPubkey s (keyPtr owner))) = true :=
  ⟨h.auth, decide_eq_true h.bound, decide_eq_true h.mine⟩

/-- Discharge the three checks with the program's own error codes. -/
theorem OwnedRecord.check (h : OwnedRecord s prog size magic receipt) :
    (do
      SolanaM.require (← pubkeyEq (ownerPtr receipt) prog) e₁
      SolanaM.require ((← AccountView.dataLen receipt) == size) e₂
      SolanaM.require ((← loadU32 (dataPtr receipt) 0) == magic) e₃
      next) s = next s := by
  refine (sameKey h.1).trans ?_
  refine (bind_ok (fwd_dataLen _ _).run).trans ?_
  refine (bind_ok (require_succeeds _ _ _ (beq_iff_eq.mpr h.2.1))).trans ?_
  refine (bind_ok (fwd_loadU32 _ _ _).run).trans ?_
  exact bind_ok (require_succeeds _ _ _ (beq_iff_eq.mpr h.2.2))

theorem ExitInput.check (h : ExitInput s prog parent receipt owner size magic parentOff ownerOff) :
    (do
      SolanaM.require (← pubkeyEq (ownerPtr receipt) prog) e₁
      SolanaM.require ((← AccountView.dataLen receipt) == size) e₂
      SolanaM.require ((← loadU32 (dataPtr receipt) 0) == magic) e₃
      SolanaM.require (← pubkeyEq (dataPtr receipt + parentOff) (keyPtr parent)) e₄
      SolanaM.require (← pubkeyEq (dataPtr receipt + ownerOff) (keyPtr owner)) e₅
      next) s = next s := by
  refine h.record.check.trans ?_
  exact (sameKey h.bound).trans (sameKey h.mine)

end LeanSVM.Verify.ExitViewAuto
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.ExitViewAuto."
