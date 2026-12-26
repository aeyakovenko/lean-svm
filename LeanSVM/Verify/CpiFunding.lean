import LeanSVM.Verify.TxCpiFrameAuto
import LeanSVM.Verify.AccountFunding
import LeanSVM.Verify.CpiSlotEffect
import LeanSVM.Verify.CpiCallerReread

/-! Transport caller balances into a linked invocation, once for any number of accounts. -/
set_option autoImplicit false
namespace LeanSVM.Verify.CpiFunding
open LeanSVM LeanSVM.Verify CpiInvokeAuto WireAuto.CpiBufAuto LinkedCpiAuto

section Staged
open TxCpiFrameAuto CpiCallerTransport
variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {packet : ByteArray}
  {pid : Pubkey} {h : VerifyCpiHandler} {linked : List (List UInt8)} {n : Nat}
  {s : SvmState} (b : TxSlotBundle c ms sg packet pid n) {i : Fin n} (inv : TxInv c ms sg packet pid h linked s)
include inv

/-- A non-duplicate header still denotes the original account after staging. -/
theorem callerKey (nd : b.nonDup i = true) : accKey s (b.slotPtr i.val) = b.key i :=
  (inv.slotHdrFacts (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i nd)).key

theorem callerAccount (nd : b.nonDup i = true) : CallerAccount s (b.slotPtr i.val) := by
  obtain ⟨lo, hi, _⟩ := b.slot_info nd
  have lt : i.val < b.specs.length :=
    (txAccSpecs_length c ms sg).symm ▸ Nat.lt_of_lt_of_le i.isLt b.hLen
  have recorded := callerRecorded_of_table (validSerializedInput_reread b.validInput inv.hdr)
    (inv.cfg.lengths.trans (callerSlotsOfSpecs_reread s ACC_MEM_LO b.specs).symm)
    (k := i.val) (rereadSpecs_length.symm ▸ lt) (by rw [rereadSpecs_getElem]; exact b.hNonDup i nd)
  rw [accPtr_rereadSpecs] at recorded
  refine ⟨lo, by omega, ?_, recorded⟩
  have priv : s.callerSlotPrivileges = b.sPre.callerSlotPrivileges := inv.cfg.privileges
  rw [priv, b.bundle_callerSlotPrivileges_at nd]
  simp

theorem callerSlot (nd : b.nonDup i = true) {write : Bool}
    (ok : (!write || !(b.acct i).executable) = true) :
    AgaveAuto.CallerSlotConsistent s (b.slotPtr i.val) write :=
  (callerSlotCert_of_serialized b nd ok).of_mem_eq inv.cfg.lengths inv.hdr

theorem callerWritable (nd : b.nonDup i = true)
    (wr : (b.sPre.readU8 (b.slotPtr i.val + ABI.accIsWritableOffset) != 0) = true) :
    SplTokenSpecs.accCallerWritable s (b.slotPtr i.val) = true := by
  apply (SplTokenSpecs.accCallerWritable_iff_metaIsWritable c ms sg packet pid b.hB inv.cfg.privileges
    (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i nd)).mpr
  exact (b.slot_info nd).2.2.2.2.2.2.2.2.1.mp (bne_iff_ne.mp wr)

/-- Reordering a set of distinct canonical slots cannot introduce duplicate account keys. -/
theorem callerDistinct {indices : List (Fin n)} (unique : indices.Nodup)
    (nd : ∀ j ∈ indices, b.nonDup j = true) :
    (indices.map fun j => accKey s (b.slotPtr j.val)).Nodup := by
  apply List.pairwise_map.mpr
  refine List.Pairwise.imp_of_mem ?_ unique
  intro a z ha hz ne eq
  exact b.key_ne ne (nd a ha) (nd z hz) ((callerKey b inv (nd a ha)).symm.trans
    (eq.trans (callerKey b inv (nd z hz))))

end Staged

/-- A funded account in the serialized caller, before marshalling a CPI. -/
structure FundedView (s : SvmState) (a : AccountView) : Prop where
  live : s.readU64 (a + ABI.accLamportsOffset) ≠ 0
  native : accOwner s a = splTokenProgId → s.readU64 (a + ABI.accDataLenOffset) = 165 →
    inAccMem a.dataPtr 165 ∧ (s.readU32 (a.dataPtr + 109) ≠ 0 →
      s.readU64 (a.dataPtr + 64) < s.readU64 (a + ABI.accLamportsOffset))

variable {s u : SvmState} {call : CpiCallArgs} {program : AccountView} {ix : ByteSlice}
  {entries : List MetaEntry} {views : List AccountView}

/-- Serialize an existing funded key. A caller may write other accounts before the CPI.
The data frame is needed only for accounts with the classic token owner and length. -/
theorem FundedView.of_slot {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {packet : ByteArray}
    {pid : Pubkey} {n : Nat} (b : TxSlotBundle c ms sg packet pid n) (j : Fin n)
    (nd : b.nonDup j = true) (funded : LedgerFunds c) (existsKey : (c.accts (b.key j)).isSome)
    (header : HdrEq b.sPre s (b.slotPtr j.val))
    (data : accOwner b.sPre (b.slotPtr j.val) = splTokenProgId →
      b.sPre.readU64 (b.slotPtr j.val + ABI.accDataLenOffset) = 165 →
      AccMemUnchanged b.sPre s (b.dataPtr j.val) 165) :
    FundedView s (b.slotPtr j.val) := by
  have present : c.accts (b.key j) = some (b.acct j) := by
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp existsKey
    simp [TxSlotBundle.acct, Chain.acctOrEmpty, ha]
  obtain ⟨_, room, _, _, owner, lam, len, _⟩ := b.slot_info nd
  have money := header.lamports.trans lam
  refine ⟨fun zero => funded.live _ _ present (money.symm.trans zero), ?_⟩
  intro own sz
  have size := header.dataLen.symm.trans sz
  have span := b.slot_dataSpanValid_of_eq nd size
  have same := data (header.owner.symm.trans own) size
  have fit : (b.acct j).data.size = 165 := by
    have h := congrArg UInt64.toNat (len.symm.trans size)
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at h
    exact h
  have lt := Nat.lt_of_lt_of_le j.isLt b.hLen
  have flag : b.sPre.readU32 (b.dataPtr j.val + 109) = (b.acct j).splIsNative :=
    serializeTx_slot_readU32 c ms sg packet pid b.hB lt (b.hNonDup j nd) 109
      (show 109 + 4 ≤ (b.acct j).data.size by omega)
  have bal : b.sPre.readU64 (b.dataPtr j.val + 64) = (b.acct j).splAmount :=
    serializeTx_slot_readU64 c ms sg packet pid b.hB lt (b.hNonDup j nd) 64
      (show 64 + 8 ≤ (b.acct j).data.size by omega)
  refine ⟨span, fun native => ?_⟩
  change s.readU64 (b.dataPtr j.val + 64) < _
  rw [money, ← same.readU64 span (off := 64) (by decide), bal]
  apply funded.backed _ _ present
  exact ⟨owner.symm.trans (header.owner.symm.trans own), fit,
    fun zero => native ((same.readU32 span (off := 109) (by decide)).symm.trans (flag.trans zero))⟩

private theorem view_of_mem {i : CpiAccountInfo} {p : Ptr}
    (mem : i ∈ expectedCpiInfosList s p views) :
    ∃ a ∈ views, ∃ q, i = expectedCpiInfo s q a := by
  induction views generalizing p with
  | nil => cases mem
  | cons a vs ih =>
    rcases List.mem_cons.mp mem with eq | tail
    · exact ⟨a, List.mem_cons_self, p, eq⟩
    obtain ⟨b, hb, rest⟩ := ih tail
    exact ⟨b, List.mem_cons_of_mem _ hb, rest⟩

/-- Resolution reads the actual header and token bytes above the scratch stack.
The resulting guarantee covers any writable subset of the resolved accounts. -/
theorem callee_funds (wire : CpiInvokeSpec s u call program ix entries views)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (headers : ∀ a ∈ views, inAccMem a 88)
    (resolved : resolveCpiInfos u.mem (call.inv u) = some (expectedCpiInfosList s call.infosPtr views))
    (funded : ∀ a ∈ views, FundedView s a) :
    LedgerFunds (calleeViewChain u.mem (call.inv u)) := by
  have kept {a : Ptr} {n : Nat} (span : inAccMem a n) : AccMemUnchanged s u a n.toUInt64 :=
    fun x hx => (wire.above x (Nat.le_trans hi (Nat.le_trans span.1 hx.1))).symm
  have found (k : Pubkey) (b : ChainAcct) (read : (calleeViewChain u.mem (call.inv u)).accts k = some b) :
      b.lamports ≠ 0 ∧ (NativeAccount b → b.splAmount < b.lamports) := by
    simp only [calleeViewChain, cpiResolved, resolved, Option.getD_some] at read
    obtain ⟨info, lookup, rfl⟩ := Option.map_eq_some_iff.mp read
    obtain ⟨a, ha, q, rfl⟩ := view_of_mem (List.mem_of_find?_eq_some lookup)
    have hdr : HdrEq s u a := HdrEq.of_unchanged (headers a ha) (kept (headers a ha))
    have live := funded a ha
    change u.readU64 (a + ABI.accLamportsOffset) ≠ 0 ∧ _
    refine ⟨hdr.lamports.symm ▸ live.live, ?_⟩
    rintro ⟨owner, len, native⟩
    change accOwner u a = splTokenProgId at owner
    change (memBytes u.mem a.dataPtr (s.readU64 (a + ABI.accDataLenOffset)).toNat).size = 165 at len
    rw [memBytes_size] at len
    obtain ⟨span, reserve⟩ := live.native (hdr.owner.symm.trans owner) (UInt64.toNat_inj.mp len)
    change byteArrayReadU32 (memBytes u.mem a.dataPtr (s.readU64 (a + ABI.accDataLenOffset)).toNat) 109 ≠ 0 at native
    change byteArrayReadU64 (memBytes u.mem a.dataPtr (s.readU64 (a + ABI.accDataLenOffset)).toNat) 64 <
      u.readU64 (a + ABI.accLamportsOffset)
    rw [len, memBytes, byteArrayReadU32_readByteArray _ _ _ _ (by decide) span.2] at native
    have nw := span.2
    rw [len, memBytes, byteArrayReadU64_readByteArray _ _ 165 64 (by decide) (by omega), hdr.lamports]
    have data := kept span
    exact (data.readU64 span (off := 64) (by decide)) ▸
      reserve (fun z => native ((data.readU32 span (off := 109) (by decide)).symm.trans z))
  exact ⟨fun k b h => (found k b h).1, fun k b h => (found k b h).2⟩

end LeanSVM.Verify.CpiFunding
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CpiFunding."
