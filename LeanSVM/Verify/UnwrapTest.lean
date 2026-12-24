import LeanSVM.Verify.UnwrapAccepted
import LeanSVM.Verify.CpiPolicyNested

/-!
# `SplUnwrap.accepts_of_ready`: its premises hold

A wrapped SOL account with 100 lamports of wrapped SOL. Its owner unwraps 40 of them to the incinerator, an address
where no account is. This also shows that the modelled instruction 45 can succeed.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.SplUnwrap.Test
open LeanSVM LeanSVM.Verify

private def src : Pubkey := ⟨1, 0, 0, 0⟩
private def auth : Pubkey := ⟨3, 0, 0, 0⟩
/-- `1nc1nerator11111111111111111111111111111111` -/
private def incinerator : Pubkey := ⟨0x6011348d72903300, 0xdb00ffbf11c9bd79, 0xa69cf7cccd2e4dd4, 0x00000000e13800e1⟩
private def reserve : UInt64 := 2039280

/-- The bytes of a wrapped SOL account that `auth` owns, with `amount` tokens and the mark. -/
private def wrapped (amount : UInt64) : ByteArray :=
  ⟨(pubkeyToBytes nativeMintPubkey ++ pubkeyToBytes auth ++ u64ToLeBytes amount ++ List.replicate 36 0 ++ [1] ++
    [1, 0, 0, 0] ++ u64ToLeBytes reserve ++ List.replicate 44 0).toArray⟩

private def account : ChainAcct :=
  { key := src, owner := splTokenProgId, lamports := reserve + 100, data := wrapped 100, executable := false }

private def chain : Chain :=
  { accts := fun k => [account].find? (·.key == k)
    keysConsistent := fun k a found => by
      have := List.find?_some found
      exact eq_of_beq this }

/-- The accounts are ready, distinct, not executable, and the destination is small. -/
theorem premises : UnwrapReady chain src incinerator auth 40 ∧ [src, incinerator, auth].Nodup ∧
    ((chain.acctOrEmpty src).executable = false ∧ (chain.acctOrEmpty incinerator).executable = false) ∧
    (chain.acctOrEmpty incinerator).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat := by
  refine ⟨⟨⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel, ?_,
    by decide +kernel, ⟨by decide +kernel, by decide +kernel⟩⟩, by decide +kernel,
    ⟨by decide +kernel, by decide +kernel⟩, by decide +kernel⟩
  rw [ite_eq_right (show ¬ ((chain.acctOrEmpty src).splDelegateOpt = 1 ∧
    (chain.acctOrEmpty src).splDelegate = auth) by decide +kernel)]
  decide +kernel

/-- So p-token accepts it, whatever program calls. -/
theorem accepted (pid : Pubkey) :
    Accepts defaultCpiHandler splTokenProgId (data 40) (accounts src incinerator auth) chain :=
  accepts_of_ready (defaultCpiHandler_satisfies_cpiPolicyNested pid) premises.2.1 premises.1 premises.2.2.1
    premises.2.2.2

end LeanSVM.Verify.SplUnwrap.Test
