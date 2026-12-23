import LeanSVM.Svm.CheckerBurnFixtures.Audit

/-!
# LeanSVM.Svm.CheckerBurnFixtures.Proofs

Proof half of the fixture.
-/

set_option autoImplicit false

namespace LeanSVM.Svm.CheckerBurnFixtures.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Svm.CheckerBurnFixtures

def key (n : UInt64) : Pubkey := ⟨n, 0, 0, 0⟩

def tokenAccount (data : List UInt8) : ChainAcct where
  key := key 0
  owner := key 5
  lamports := 1
  data := ⟨data.toArray⟩

/-- Balance 9, held by authority `key 4`. -/
def source : ChainAcct :=
  tokenAccount (List.replicate 32 0 ++ [4] ++ List.replicate 31 0 ++ [9] ++ List.replicate 100 0)

/-- Supply 9. -/
def mint : ChainAcct := tokenAccount (List.replicate 36 0 ++ [9] ++ List.replicate 45 0)

def accounts : AccountDb := fun k => if k = key 2 then mint else source

def inputs : Query.Inputs (Fin 6) where
  key := fun i => key i.val.toUInt64
  acct := fun i => accounts (key i.val.toUInt64)
  signer := fun _ => false
  writable := fun _ => true
  ix := ⟨#[7, 0, 0, 0, 0, 0, 0, 0]⟩
  pid := key 9

theorem audit_complete : Audit.AllPromises :=
  ⟨⟨rfl, fun pda db x amount on => ((Impl.burnCall.contract_enabled_iff pda db x amount).mp on).2.1⟩,
    accounts, inputs, 7, rfl,
    (Impl.burnCall.contract_enabled_iff _ _ _ _).mpr (by decide +kernel)⟩

end LeanSVM.Svm.CheckerBurnFixtures.Proofs
