import LeanSVM.Verify.ChainLiveness
import LeanSVM.Verify.CpiSlotEffect
import LeanSVM.Verify.CpiCommitted

/-! Carry a surviving callee account through proposal and signed CPI writeback. -/
set_option autoImplicit false
namespace LeanSVM.Verify.CpiHeader
open LeanSVM LeanSVM.Verify CpiInvokeAuto CpiCommitAuto CpiSlotEffect

structure Live (s : SvmState) (a : AccountView) (owner : Pubkey) (size : Nat) : Prop where
  funded : s.readU64 (a + ABI.accLamportsOffset) ≠ 0
  owned : accOwner s a = owner
  length : (s.readU64 (a + ABI.accDataLenOffset)).toNat = size

variable {s t endState : SvmState} {call : CpiCallArgs} {resolved : List CpiAccountInfo}
  {views : List AccountView} {owner : Pubkey} {size : Nat}

/-- The active writable window contains the lamports, owner and serialized length of
an account owned by the callee or returned by a committed invocation. -/
private theorem header_byte (run : SignedCpiCallSpec call s t) {info : CpiAccountInfo}
    (active : info ∈ cpiActiveInfos s.mem (call.inv s)) (wr : cpiMetaAllowsWrite s.mem (call.inv s) info = true)
    (allowed : memEq32 s.mem info.ownerPtr (call.inv s).progKeyPtr = true ∨ cpiModeOf s (call.inv s) = .committed)
    {x : Ptr} (field : x - info.lamportsPtr < 8 ∨ x - info.ownerPtr < 32) :
    t.mem x = proposal call s x := by
  rw [run.writeback]
  apply ite_eq_left
  unfold cpiAddrWritable
  refine List.any_eq_true.mpr ⟨info, active, ?_⟩
  unfold cpiAccountWritable cpiWriteWindowOf CpiWriteWindow.contains
  rcases allowed with owned | mode
  · simp [wr, owned]
    grind only
  · simp [wr, mode, show (CpiWritebackMode.committed == .committed) = true from rfl]
    grind only

theorem writeback (run : SignedCpiCallSpec call s t)
    (proposalEq : proposal call s = commitCpiCalleeWritable s.mem (call.inv s) endState)
    (res : resolveCpiInfos s.mem (call.inv s) = some resolved)
    (unique : (resolved.map (cpiInfoKey s.mem)).Nodup) (geom : CpiSlotsGeom resolved views)
    {i : Nat} (hi : i < resolved.length) (passed : resolved[i] ∈ (call.inv s).infos)
    (wr : cpiMetaAllowsWrite s.mem (call.inv s) resolved[i] = true)
    (allowed : memEq32 s.mem resolved[i].ownerPtr (call.inv s).progKeyPtr = true ∨
      cpiModeOf s (call.inv s) = .committed)
    (live : Live endState (accPtr ACC_MEM_LO (cpiCalleeAccSpecs s.mem (call.inv s)) i) owner size)
    (fresh : memReadU64 s.mem (resolved[i].lamportsPtr + 8) = resolved[i].dataLen)
    (bound : resolved[i].lamportsPtr.toNat + 16 ≤ 2 ^ 64) :
    Live t (views[i]'(geom.lenEq ▸ hi)) owner size := by
  have shape := geom.shape i hi
  have active := resolved_active res hi passed run.privileges wr
  obtain ⟨lam, lenInfo, len, own, _⟩ :=
    commitCpiCalleeWritable_slot_readback (cs' := endState) res unique geom hi wr
  rw [← proposalEq] at lam lenInfo len own
  have cancel (a b : UInt64) : a + b - a = b := by rw [UInt64.add_comm, UInt64.add_sub_cancel]
  have take := @header_byte _ _ _ run _ active wr allowed
  have money : t.readU64 resolved[i].lamportsPtr = memReadU64 (proposal call s) resolved[i].lamportsPtr := by
    apply CpiCommitted.word_eq
    intro k hk
    apply take
    refine .inl ?_
    rw [cancel, UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    exact hk
  have length : t.readU64 (resolved[i].lamportsPtr + 8) =
      memReadU64 (proposal call s) (resolved[i].lamportsPtr + 8) := by
    apply CpiCommitted.word_eq
    intro k hk
    rw [run.writeback]
    refine cpiCommit_dataLen_byte s.mem (proposal call s) (call.inv s) resolved[i] _ _ active wr allowed bound
      fresh (len.trans lenInfo.symm) ?_
    rw [cancel, UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    exact hk
  constructor
  · rw [← shape.lamEq, money, lam]
    exact live.funded
  · change memReadPubkey t.mem (_ + ABI.accOwnerOffset) = owner
    rw [← shape.ownEq, ← live.owned]
    change memReadPubkey _ _ = memReadPubkey endState.mem (_ + ABI.accOwnerOffset)
    apply pubkeyToBytes_injective
    rw [← memReadBytes_32_eq_pubkeyToBytes_mem, ← memReadBytes_32_eq_pubkeyToBytes_mem]
    apply CpiCommitted.bytes_eq
    intro k hk
    refine Eq.trans (take (.inr ?_)) (own k hk)
    rw [cancel, UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    exact hk
  · have ptr : views[i]'(geom.lenEq ▸ hi) + ABI.accDataLenOffset = resolved[i].lamportsPtr + 8 := by
      rw [shape.lamEq, UInt64.add_assoc]
      rfl
    rw [ptr, length, len]
    exact live.length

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
    (above z (Nat.le_trans hi (Nat.le_trans span.1 hz.1))).symm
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
