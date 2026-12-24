import LeanSVM.Verify.TransferWrapped
import LeanSVM.Verify.CpiPolicyNested

/-!
# `accepts_of_ready_any` for wrapped SOL: its premises hold

Two wrapped SOL accounts, 100 lamports of wrapped SOL in the first. The first one's owner sends 40.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.SplTransfer.WrappedTest
open LeanSVM LeanSVM.Verify

private def src : Pubkey := ⟨1, 0, 0, 0⟩
private def dst : Pubkey := ⟨2, 0, 0, 0⟩
private def auth : Pubkey := ⟨3, 0, 0, 0⟩
private def reserve : UInt64 := 2039280

/-- The bytes of a wrapped SOL account that `auth` owns, with `amount` tokens and the mark. -/
private def wrapped (amount : UInt64) : ByteArray :=
  ⟨(pubkeyToBytes nativeMintPubkey ++ pubkeyToBytes auth ++ u64ToLeBytes amount ++ List.replicate 36 0 ++ [1] ++
    [1, 0, 0, 0] ++ u64ToLeBytes reserve ++ List.replicate 44 0).toArray⟩

private def account (key : Pubkey) (amount : UInt64) : ChainAcct :=
  { key, owner := splTokenProgId, lamports := reserve + amount, data := wrapped amount, executable := false }

private def chain : Chain :=
  { accts := fun k => [account src 100, account dst 0].find? (·.key == k)
    keysConsistent := fun k a found => by
      have := List.find?_some found
      exact eq_of_beq this }

/-- The accounts are ready, distinct and not executable, the source is wrapped SOL, and something moves. -/
theorem premises : TransferReady chain src dst auth 40 ∧ [src, dst, auth].Nodup ∧
    ((chain.acctOrEmpty src).executable = false ∧ (chain.acctOrEmpty dst).executable = false) ∧
    (chain.acctOrEmpty src).splIsNative ≠ 0 := by
  have token (k : Pubkey) (at_ : k = src ∨ k = dst) :
      IsTokenAccount chain (chain.acctOrEmpty src).splMint k := by
    rcases at_ with rfl | rfl
    all_goals exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  refine ⟨⟨token src (.inl rfl), token dst (.inr rfl), ⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, ?_, by decide +kernel, by decide +kernel,
    fun _ => ⟨by decide +kernel, by decide +kernel⟩⟩, by decide +kernel, ⟨by decide +kernel, by decide +kernel⟩, by decide +kernel⟩
  rw [ite_eq_right (show ¬ ((chain.acctOrEmpty src).splDelegateOpt = 1 ∧
    (chain.acctOrEmpty src).splDelegate = auth) by decide +kernel)]
  decide +kernel

/-- So Solana's token program accepts it, whatever program calls. -/
theorem accepted (pid : Pubkey) :
    Accepts defaultCpiHandler splTokenProgId (data 40) (accounts src dst auth) chain :=
  accepts_of_ready_any (defaultCpiHandler_satisfies_cpiPolicyNested pid) premises.2.1 premises.1 premises.2.2.1

end LeanSVM.Verify.SplTransfer.WrappedTest
