import LeanSVM.Verify.AccountHeaderTactic
import LeanSVM.Verify.CalleeEntry
import LeanSVM.Verify.ConstructiveChainAutoCore

namespace LeanSVM.Verify.CpiCallerTransport
open CpiSlotEffect WireAuto.CpiBufAuto ConstructiveAuto ConstructiveChainAuto
open AccountView (dataPtr)

/-- The parts of an account that a callee uses to decode a record or check a token transfer.
Keys are indexed by transaction address, independently of the database record. -/
structure AccountImage (s : SvmState) (p : AccountView) (account : ChainAcct) : Prop where
  owner : accOwner s p = account.owner
  size : (s.readU64 (p + ABI.accDataLenOffset)).toNat = account.data.size
  exec : account.executable = false → s.mem (p + ABI.accIsExecutableOffset) = 0
  bytes : ∀ k < account.data.size, byteArrayRead account.data k = s.mem (dataPtr p + UInt64.ofNat k)

variable {s : SvmState} {specs : List SerializedAccSpec} {width : UInt64} {j : Nat} {acct : ChainAcct}
local notation "a" k:max => accPtr ACC_MEM_LO specs k

namespace AccountImage

theorem length {p : AccountView} {n : UInt64} (h : AccountImage s p acct) (len : acct.data.size = n.toNat) :
    s.readU64 (p + ABI.accDataLenOffset) = n :=
  UInt64.toNat_inj.mp (h.size.trans len)

theorem data {p : AccountView} {n : UInt64} (h : AccountImage s p acct) (len : acct.data.size = n.toNat) :
    ∀ k < n.toNat, byteArrayRead acct.data k = s.mem (dataPtr p + UInt64.ofNat k) :=
  fun k hk => h.bytes k (len.symm ▸ hk)

theorem recordRegion (h : AccountImage s (a j) acct) (entry : CalleeEntry s specs width)
    (lt : j < specs.length) {n : UInt64} (len : acct.data.size = n.toNat) :
    Region ACC_MEM_LO specs j (dataPtr (a j)) n :=
  record entry.valid lt (entry.full j lt) (UInt64.le_of_eq (h.length len).symm)

theorem of_bundle {c ms sg ix pid n} (b : TxSlotBundle c ms sg ix pid n) {i : Fin n}
    (nd : b.nonDup i = true) : AccountImage b.sPre (b.slotPtr i.val) (b.acct i) := by
  have f := slotFacts b i.isLt nd
  refine ⟨f.owner, ?_, ?_, fun k hk => (f.data k hk).symm⟩
  · have := f.fits
    rw [f.dataLen, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  intro e
  have exec := (AccountHeaderTactic.slot_hdr_facts b nd).2.2.2.2.2.2.2
  rw [e] at exec
  exact exec

private theorem sameMem {s t : SvmState} {p : AccountView} {k : Pubkey} {account : ChainAcct}
    (eq : t.mem = s.mem) (key : accKey s p = k) (image : AccountImage s p account) :
    accKey t p = k ∧ AccountImage t p account := by
  cases s
  cases t
  simp only at eq
  subst eq
  exact ⟨key, image.owner, image.size, image.exec, image.bytes⟩

/-- A linked runtime can replace the CPI configuration without changing the entry accounts. -/
theorem of_input {c ms sg ix pid n} (b : TxSlotBundle c ms sg ix pid n)
    {st : SvmState} (eq : st.mem = b.sPre.mem) (j : Fin n) (nd : b.nonDup j = true) :
    accKey st (b.slotPtr j.val) = b.key j ∧ AccountImage st (b.slotPtr j.val) (b.acct j) :=
  sameMem eq (slotFacts b j.isLt nd).key (of_bundle b nd)

end AccountImage
end LeanSVM.Verify.CpiCallerTransport
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CpiCallerTransport.AccountImage."
