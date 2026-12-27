import LeanSVM.Verify.ChainLiveness
import LeanSVM.Verify.CpiSlotEffect
import LeanSVM.Verify.CpiCommitted

/-! What a callee account that survives its instruction holds, at the call boundary and in the ledger. -/
set_option autoImplicit false
namespace LeanSVM.Verify.CpiHeader
open LeanSVM LeanSVM.Verify CpiInvokeAuto CpiCommitAuto CpiSlotEffect

structure Live (s : SvmState) (a : AccountView) (owner : Pubkey) (size : Nat) : Prop where
  funded : s.readU64 (a + ABI.accLamportsOffset) ≠ 0
  owned : accOwner s a = owner
  length : (s.readU64 (a + ABI.accDataLenOffset)).toNat = size

variable {s t endState : SvmState} {call : CpiCallArgs} {resolved : List CpiAccountInfo}
  {views : List AccountView} {owner : Pubkey} {size : Nat}

open LinkedCpiAuto

/-- A committed slot, read back at the original caller's owner and length. The callee
bundle may select a prefix of the resolved accounts. -/
theorem of_commit {mem : Ptr → UInt8} {inv : CpiInvocation} {pid : Pubkey} {n : Nat}
    (res : resolveCpiInfos mem inv = some resolved) (unique : (resolved.map (cpiInfoKey mem)).Nodup)
    (b : TxSlotBundle (calleeViewChain mem inv) (calleeViewMetas mem inv) (calleeViewSigners mem inv)
      (calleeViewIx mem inv) pid n) (i : Fin n) (hi : i.val < resolved.length)
    (wr : cpiMetaAllowsWrite mem inv resolved[i.val] = true)
    (kept : ∃ a, (commitTx (calleeViewChain mem inv) (calleeViewMetas mem inv)
        (calleeViewSigners mem inv) endState).accts (b.key i) = some a ∧
      a.owner = (b.acct i).owner ∧ a.data.size = (b.acct i).data.size) :
    Live endState (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) i.val)
      (memReadPubkey mem resolved[i.val].ownerPtr) resolved[i.val].dataLen.toNat := by
  let info := resolved[i.val]
  have got : resolved.find? (fun a => cpiInfoKey mem a == cpiInfoKey mem info) = some info := by
    cases found : resolved.find? (fun a => cpiInfoKey mem a == cpiInfoKey mem info) with
    | none => exact absurd (List.find?_eq_none.mp found info (List.getElem_mem hi)) (by simp)
    | some a =>
      have key := List.find?_some found
      exact congrArg some (nodup_map_keyOf_inj _ _ _ _ unique (List.mem_of_find?_eq_some found)
        (List.getElem_mem hi) (beq_iff_eq.mp key))
  have lt := Nat.lt_of_lt_of_le i.isLt b.hLen
  have row : b.accMeta i = ⟨cpiInfoKey mem info, cpiMetaAllowsWrite mem inv info⟩ := by
    simp only [TxSlotBundle.accMeta, calleeViewMetas, cpiResolved, res, Option.getD_some, List.getElem_map, info]
  have writable : metaIsWritable (calleeViewMetas mem inv) (b.key i) = true :=
    List.any_eq_true.mpr ⟨b.accMeta i, List.getElem_mem lt, by simp [TxSlotBundle.key, row, info, wr]⟩
  have nd : ((calleeViewMetas mem inv).map TxAccMeta.key).Nodup := by
    simpa [calleeViewMetas, cpiResolved, res, Function.comp_def] using unique
  obtain ⟨a, read, owner, size⟩ := kept
  obtain ⟨money, eq⟩ := commitTx_writable_at_slot_some _ _ _ _ writable lt rfl
    (ChainLiveness.txAccSpecs_all_nonDup_of_nodup _ _ _ nd i.val lt) read
  have initial : (b.acct i).owner = memReadPubkey mem info.ownerPtr ∧
      (b.acct i).data.size = info.dataLen.toNat := by
    rw [TxSlotBundle.acct, TxSlotBundle.key, row]
    simp only [Chain.acctOrEmpty, calleeViewChain, cpiResolved,
      res, Option.getD_some, got, Option.map_some, memBytes_size, and_self]
  subst a
  rw [← canonSpec_accPtr, ← calleeView_canon res, canonSpec_accPtr]
  refine ⟨money, owner.trans initial.1, ?_⟩
  rw [readChainAcctFromSlot, readByteArray_size] at size
  exact size.trans initial.2

open WireAuto.CpiBufAuto

/-- The info's size was read before staging. The owner was read at invocation.
A caller that preserves the header can refer both observations to its input. -/
theorem Live.before_call {a : AccountView} {before staged u : SvmState}
    (kept : HdrEq before staged a) (span : inAccMem a 88)
    (hi : staged.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (above : ∀ p, staged.stackSp.toNat ≤ p.toNat → u.mem p = staged.mem p)
    (h : Live t a (accOwner u a) (staged.readU64 (a + ABI.accDataLenOffset)).toNat) :
    Live t a (accOwner before a) (before.readU64 (a + ABI.accDataLenOffset)).toNat := by
  have hdr : HdrEq staged u a := HdrEq.of_unchanged span fun z hz =>
    (above z (Nat.le_trans hi (Nat.le_trans (stackHi_le_of_accLo span.1) hz.1))).symm
  exact ⟨h.funded, h.owned.trans (kept.trans hdr).owner, h.length.trans (congrArg UInt64.toNat kept.dataLen)⟩

/-- Recover the original owner and size at the ledger boundary. The states may differ
    by metadata before the call or by logging after it. -/
theorem Live.of_slot {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} {n : Nat} (b : TxSlotBundle c ms sg ix progId n) {j : Fin n} {before t post : SvmState}
    (serialized : b.sPre.mem = before.mem)
    (nd : b.nonDup j = true) (same : t.mem = post.mem)
    (alive : Live t (b.slotPtr j.val) (accOwner before (b.slotPtr j.val))
      (before.readU64 (b.slotPtr j.val + ABI.accDataLenOffset)).toNat) :
    CpiHeader.Live post (b.slotPtr j.val) (b.acct j).owner (b.acct j).data.size := by
  obtain ⟨_, bound, _, _, owner, _, len, _⟩ := b.slot_info nd
  have size := congrArg UInt64.toNat len
  change (b.sPre.readU64 (b.slotPtr j.val + ABI.accDataLenOffset)).toNat =
    (UInt64.ofNat (b.acct j).data.size).toNat at size
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at size
  have word (z) : post.readU64 z = t.readU64 z := congrArg (fun mem => memReadU64 mem z) same.symm
  have own : accOwner post (b.slotPtr j.val) = accOwner t (b.slotPtr j.val) :=
    congrArg (fun mem => memReadPubkey mem (AccountView.ownerPtr (b.slotPtr j.val))) same.symm
  have prior := congrArg (fun mem => memReadPubkey mem (AccountView.ownerPtr (b.slotPtr j.val))) serialized.symm
  have sz := congrArg (fun mem => memReadU64 mem (b.slotPtr j.val + ABI.accDataLenOffset)) serialized.symm
  exact ⟨fun zero => alive.funded ((word _).symm.trans zero), own.trans (alive.owned.trans (prior.trans owner)),
    (congrArg UInt64.toNat (word _)).trans (alive.length.trans ((congrArg UInt64.toNat sz).trans size))⟩

end LeanSVM.Verify.CpiHeader
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CpiHeader."
