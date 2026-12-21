import LeanSVM.Verify.TxForward
import LeanSVM.Verify.SymExec
import LeanSVM.Verify.TxCommitFrame
import LeanSVM.Verify.Harness
import LeanSVM.Verify.CalleeLinkResolve

/-!
# Agave transaction proof automation

Connect certified serialized slots, CPI buffers, and successful handler runs to account lookups
and framed Agave traces. All commit and CPI conclusions refer to the existing runtime model.
-/

namespace LeanSVM.Verify.AgaveAuto

open LeanSVM
open LeanSVM.Verify.FrameAuto (WithinSlot slot_spanValid slots_disjoint CommitCoverage)
open LeanSVM.Verify.TxCommitFrame (SlotReadback WritableSlot dirtyData dirtyKeys)
open LeanSVM.Verify.WireAuto (DirtySlotSet MultiSlotPost SlotSpec postAcct)
open LeanSVM.Verify.WireAuto.CpiBufAuto (Avoids)
open LeanSVM.Verify.TxForward (FramedAgaveTrace)
open LeanSVM.Verify.SymExec (SymFrame)
open LeanSVM.Verify.Harness (readAccDataLen readAccDataBytes)

section Slots

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {pid : Pubkey} {n : Nat} {b : TxSlotBundle c metas signers ix pid n}

/-- Validate serialization directly from account and packet size bounds. Duplicate metas are supported. -/
theorem validInput_of_sizes (count : metas.length ≤ MAX_TX_ACCOUNTS) (packet : ix.size ≤ PACKET_DATA_SIZE)
    (sizes : ∀ m ∈ metas, (c.acctOrEmpty m.key).data.size ≤ MAX_PERMITTED_DATA_LENGTH) :
    ValidSerializedInput (serializeTx c metas signers ix pid) ACC_MEM_LO
      (txAccSpecs c metas signers) (UInt64.ofNat ix.size) :=
  (TxBuilderAuto.agaveTxBounds_of_slot_sizes count packet sizes).valid_input pid

/-- Certify disjointness for a family of spans in distinct canonical slots. -/
theorem slotSpans_disjoint {base size : Fin n → UInt64}
    (canonical : ∀ i, b.nonDup i = true)
    (within : ∀ i, WithinSlot b i (base i) (size i)) :
    ∀ i j, i ≠ j → spansDisjoint (base i) (size i) (base j) (size j) :=
  fun i j ne => slots_disjoint (within i) (within j) ne (canonical i) (canonical j)

/-- A single dirty-slot frame preserves every fitting span in a clean canonical slot. -/
theorem cleanSlot_unchanged {s t : SvmState} {dirty : List (Fin n)} {i : Fin n} {p w : UInt64}
    (frame : MemStackOr s t (dirtyData b dirty)) (within : WithinSlot b i p w)
    (canonical : b.nonDup i = true) (clean : i ∉ dirty) : AccMemUnchanged s t p w :=
  frame.accMemUnchanged (slot_spanValid within canonical) (Avoids.clean_slot within canonical clean)

/-- Convert an actual database lookup into the corresponding defaulted account view. -/
theorem acctOrEmpty_eq_of_lookup {key : Pubkey} {a : ChainAcct} (lookup : c.accts key = some a) :
    c.acctOrEmpty key = a := by
  rw [Chain.acctOrEmpty, lookup]

/-- Decode the specific account returned by a committed database lookup. -/
theorem readStruct_of_lookup {s : SvmState} {i : Fin n} {a : ChainAcct} {α : Type}
    (slot : SlotReadback b s i) (lookup : (commitTx c metas signers s).accts (b.key i) = some a)
    (codec : TypedStructCodec α) (fit : codec.size.toNat ≤ (b.acct i).data.size) :
    codec.readBytes a.data = codec.read s (b.dataPtr i.val) := by
  rw [← acctOrEmpty_eq_of_lookup lookup]
  exact slot.readStruct codec fit

/-- With the original serialized length, harness and commit reads return the same bytes. -/
theorem readAccDataBytes_commit {s : SvmState} {i : Fin n} (slot : SlotReadback b s i)
    (len : (readAccDataLen s (b.slotPtr i.val)).toNat = (b.acct i).data.size) :
    readAccDataBytes s (b.slotPtr i.val) = (postAcct b s i).data := by
  rw [slot.data_eq]
  exact congrArg (readByteArray s (b.dataPtr i.val)) len

/-- Decode a struct via the harness's serialized account reader. -/
theorem readStruct_readAccDataBytes {s : SvmState} {i : Fin n} {α : Type}
    (slot : SlotReadback b s i) (len : (readAccDataLen s (b.slotPtr i.val)).toNat = (b.acct i).data.size)
    (codec : TypedStructCodec α) (fit : codec.size.toNat ≤ (b.acct i).data.size) :
    codec.readBytes (readAccDataBytes s (b.slotPtr i.val)) = codec.read s (b.dataPtr i.val) :=
  (congrArg codec.readBytes (readAccDataBytes_commit slot len)).trans (slot.readStruct codec fit)

/-- The post-state length needed for harness reads follows from a data-only frame. -/
theorem readAccDataLen_of_dataFrame {s : SvmState} {dirty : List (Fin n)} {i : Fin n}
    (frame : MemStackOr b.sPre s (dirtyData b dirty)) (canonical : b.nonDup i = true) :
    (readAccDataLen s (b.slotPtr i.val)).toNat = (b.acct i).data.size := by
  have hslot := b.slot_info canonical
  have hm := WireAuto.CpiBufAuto.inAccMem_slot canonical
  have hlen := (WireAuto.CpiBufAuto.HdrEq.of_unchanged (hm.mono (by change 88 ≤ _; omega))
    (b.hdr_unchanged_of_inDirtyDataSlots frame canonical)).dataLen
  change (s.readU64 (b.slotPtr i.val + ABI.accDataLenOffset)).toNat = _
  rw [hlen, hslot.2.2.2.2.2.2.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

/-- Any observed function of a clean account is preserved, including its presence bit. -/
theorem commitLookup_preserved {s : SvmState} {dirty : List (Fin n)} {specs : List (SlotSpec b s)}
    {key : Pubkey} (post : MultiSlotPost b dirty s specs) (clean : key ∉ dirtyKeys b dirty)
    {α : Type} (observe : Option ChainAcct → α) :
    observe ((commitTx c metas signers s).accts key) = observe (c.accts key) :=
  congrArg observe (post.clean key clean)

/-- The footprint avoids owner, length and data bytes of every canonical slot outside the dirty keys. -/
def SlotsAvoid (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (dirty : Pubkey → Prop) (W : Ptr → Prop) : Prop :=
  ∀ (j : Nat) (hj : j < metas.length),
    ((txAccSpecs c metas signers)[j]'(by rwa [txAccSpecs_length])).isDup = false →
    ¬ dirty (metas[j]'hj).key → ∀ x,
    inSlotHeaderOrData (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
      (c.acctOrEmpty (metas[j]'hj).key).data.size x → ¬ W x

theorem SlotsAvoid.mono {dirty : Pubkey → Prop} {W V : Ptr → Prop}
    (avoid : SlotsAvoid c metas signers dirty W) (sub : ∀ x, V x → W x) :
    SlotsAvoid c metas signers dirty V :=
  fun j hj nd clean x hx hw => avoid j hj nd clean x hx (sub x hw)

theorem SlotsAvoid.union {dirty : Pubkey → Prop} {W V : Ptr → Prop}
    (left : SlotsAvoid c metas signers dirty W) (right : SlotsAvoid c metas signers dirty V) :
    SlotsAvoid c metas signers dirty (fun x => W x ∨ V x) :=
  fun j hj nd clean x hx hw => hw.elim (left j hj nd clean x hx) (right j hj nd clean x hx)

theorem SlotsAvoid.of_dirtySlots {dirty : Pubkey → Prop} {slots : List Nat}
    (keys : ∀ i : Fin n, i.val ∈ slots → dirty (b.key i)) :
    SlotsAvoid c metas signers dirty (b.inDirtySlots slots) := by
  intro j hj nd clean x hx hw
  obtain ⟨i, hi, ndi, hxi⟩ := hw
  have ne : i.val ≠ j := by
    intro eq
    apply clean
    have hKey := keys i hi
    change dirty (metas[i.val]'(Nat.lt_of_lt_of_le i.isLt b.hLen)).key at hKey
    simpa only [eq] using hKey
  have info := serializeTx_slot_info c metas signers ix pid b.hB hj nd
  exact inSlotFull_disjoint_of_ne c metas signers ix pid b.hB
    (Nat.lt_of_lt_of_le i.isLt b.hLen) hj ne (b.hNonDup i ndi) nd
    (inSlotHeaderOrData_sub_inSlotFull info.2.1 hx) hxi

theorem SlotsAvoid.of_dirtyDataSlots {dirty : Pubkey → Prop} {slots : List Nat}
    (keys : ∀ i : Fin n, i.val ∈ slots → dirty (b.key i)) :
    SlotsAvoid c metas signers dirty (b.inDirtyDataSlots slots) :=
  (of_dirtySlots (b := b) keys).mono fun _ h => b.inDirtyDataSlots_sub_inDirtySlots h

/-- Dirty-slot certificates use finite indices. Lift their keys directly into a commit footprint. -/
theorem SlotsAvoid.of_dirtyData {dirty : Pubkey → Prop} {slots : List (Fin n)}
    (keys : ∀ k ∈ dirtyKeys b slots, dirty k) : SlotsAvoid c metas signers dirty (dirtyData b slots) := by
  apply of_dirtyDataSlots
  intro i hi
  obtain ⟨j, hj, eq⟩ := List.mem_map.mp hi
  cases Fin.ext eq
  exact keys _ (List.mem_map_of_mem hj)

/-- Owner, data and executable status are preserved for present clean keys. A writable key that
    was absent may be materialized with empty System-owned data. Lamports may change. -/
structure AccountFrame (c post : Chain) (dirty : Pubkey → Prop) : Prop where
  present : ∀ k a, ¬ dirty k → c.accts k = some a →
    ∃ a', post.accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data ∧ a'.executable = a.executable
  absent : ∀ k, ¬ dirty k → c.accts k = none → ∀ a', post.accts k = some a' →
    a'.owner = Pubkey.zero ∧ a'.data.size = 0

/-- Commit a handler frame with arbitrary byte writes and an explicit clean-slot avoidance proof. -/
theorem accountFrame_of_avoid {s t : SvmState} {dirty : Pubkey → Prop} {W : Ptr → Prop}
    (bounds : AgaveTxBounds c metas signers ix) (pre : s.mem = (serializeTx c metas signers ix pid).mem)
    (frame : MemStackOr s t W) (avoid : SlotsAvoid c metas signers dirty W)
    (live : ∀ k a, ¬ dirty k → c.accts k = some a → metaIsWritable metas k = true →
      ∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = k →
        ((txAccSpecs c metas signers)[j]'(txAccSpecs_length c metas signers ▸ hj)).isDup = false →
        t.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accLamportsOffset) ≠ 0) :
    AccountFrame c (commitTx c metas signers t) dirty := by
  have hMem (x : Ptr) (hx : ACC_MEM_LO.toNat ≤ x.toNat) (hn : ¬ W x) :
      t.mem x = (serializeTxWithCpi c metas signers ix pid defaultCpiHandler).mem x := by
    change t.mem x = (serializeTx c metas signers ix pid).mem x
    rw [← pre]
    exact frame x (fun h => h.elim (fun hs =>
      Nat.not_lt_of_ge (Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat) hx) hs) hn)
  refine ⟨fun k a clean old => ?_, fun k clean missing a lookup => ?_⟩
  · apply commitTx_preserves_acct_outside_written_slots
      c metas signers ix pid defaultCpiHandler t W k a bounds old
      (fun j hj key nd hw => live k a clean old hw j hj key nd) hMem
    intro j hj nd key x hx
    exact avoid j hj nd (key ▸ clean) x (by rwa [key, acctOrEmpty_eq_of_lookup old])
  · exact commitTx_preserves_universal_acct_pred
      (fun key a => c.accts key = none → ¬ dirty key → a.owner = Pubkey.zero ∧ a.data.size = 0)
      (fun _ _ _ h hNone hClean => h hNone hClean) (fun _ _ _ _ => ⟨rfl, rfl⟩)
      c metas signers ix pid defaultCpiHandler t W bounds (fun _ _ old none => nomatch old.symm.trans none)
      hMem (fun _ j hj key nd _ ⟨x, hx, hw⟩ _ hc => (avoid j hj nd (key ▸ hc) x (key ▸ hx) hw).elim)
      k a lookup missing clean

end Slots

/-- Close routine serialization, slot-disjointness, readback and commit frame obligations. -/
macro "svm_agave_close" : tactic =>
  `(tactic| first
    | assumption
    | solve
      | apply TxSlotBundle.validInput <;> assumption
      | apply TxSlotBundle.validInputWithCpi <;> assumption
      | apply AgaveTxBounds.valid_input <;> assumption
      | apply AgaveTxBounds.valid_input_withCpi <;> assumption
      | apply validInput_of_sizes <;> (first | assumption | decide)
      | apply slotSpans_disjoint <;> assumption
      | apply slots_disjoint <;> (first | assumption | decide)
      | apply cleanSlot_unchanged <;> (first | assumption | decide)
      | apply readStruct_of_lookup <;> assumption
      | apply readAccDataBytes_commit <;> assumption
      | apply readAccDataLen_of_dataFrame <;> assumption
      | apply SlotsAvoid.of_dirtyData <;> assumption
      | apply SlotsAvoid.of_dirtySlots <;> assumption
      | apply SlotsAvoid.of_dirtyDataSlots <;> assumption
      | apply readStruct_readAccDataBytes <;> assumption
      | apply TxForward.commitSlot_preserved <;> assumption
      | apply commitLookup_preserved <;> assumption
      | apply accountFrame_of_avoid <;> (first | assumption | rfl))

/-! ## CPI stack buffers and runtime privilege checks -/

namespace CpiFrame

open LeanSVM.Verify.WireAuto.CpiBufAuto

variable {s t u : SvmState} {W V : Ptr → Prop}

/-- Compose a stack-buffer preparation phase with its CPI or handler tail. -/
theorem prepend (prep : MemStackOr s t (fun _ => False)) (tail : MemStackOr t u W) :
    MemStackOr s u W :=
  (stackOnly_weaken W prep).trans_same tail

/-- Compose a CPI or handler prefix with a stack-only cleanup phase. -/
theorem append (head : MemStackOr s t W) (cleanup : MemStackOr t u (fun _ => False)) :
    MemStackOr s u W :=
  head.trans_same (stackOnly_weaken W cleanup)

/-- The syscall's runtime writeback filter provides an account-memory frame for any callee. -/
theorem invoke {ip ap al sp sl rc : UInt64} (run : sysInvokeSignedC ip ap al sp sl s = .ok rc t) :
    MemStackOr s t (SymExec.cpiWriteback s ip ap al sp sl) :=
  fun x hx => (sysInvokeSignedC_preserves_non_writable ip ap al sp sl s t rc run).2 x
    (Bool.eq_false_iff.mpr fun hw => hx (Or.inr hw))

/-- Keep a clean account span across stack preparation, CPI writeback, and a handler tail. -/
theorem preserve {p len : UInt64} {v : SvmState}
    (prep : MemStackOr s t (fun _ => False)) (call : MemStackOr t u W) (tail : MemStackOr u v V)
    (span : SpanValid p len) (safeCpi : Avoids p len W) (safeTail : Avoids p len V) :
    AccMemUnchanged s v p len :=
  ((prepend prep call).trans_union tail).accMemUnchanged span (safeCpi.or safeTail)

private theorem stackEnd : STACK_MEM_HI.toNat ≤ 2 ^ 64 := by decide

/-- Decode the meta just written, preserving the rest of account memory. -/
theorem writeMeta {p : Ptr} {a : AccountView} {w sg : UInt8}
    (bound : p.toNat + 16 ≤ STACK_MEM_HI.toNat) (run : CPI.writeMeta p a w sg s = .ok () t) :
    decodeCpiMetas t.mem p 1 = [⟨a.keyPtr, w != 0, sg != 0⟩] ∧ MemStackOr s t (fun _ => False) := by
  obtain ⟨_, _, _, _, key, writable, signer, _⟩ :=
    writeMeta_ok_spec p a w sg s t (Nat.le_trans bound stackEnd) run
  exact ⟨by simp only [decodeCpiMetas, memReadU64_eq_readU64, key, writable, signer],
    writeMeta_stackOnly bound run⟩

/-- Decode the info just written, preserving the rest of account memory. -/
theorem writeAccountInfo {p : Ptr} {a : AccountView}
    (bound : p.toNat + 56 ≤ STACK_MEM_HI.toNat) (run : CPI.writeAccountInfo p a s = .ok () t) :
    decodeCpiInfos t.mem p 1 =
      [⟨p, a.keyPtr, a + ABI.accLamportsOffset, readAccDataLen s a, a.dataPtr, a.ownerPtr,
        s.mem (a + ABI.accIsSignerOffset) != 0, s.mem (a + ABI.accIsWritableOffset) != 0⟩] ∧
      MemStackOr s t (fun _ => False) := by
  obtain ⟨_, _, _, _, key, lamports, len, data, owner, signer, writable, _⟩ :=
    writeAccountInfo_ok_spec p a s t (Nat.le_trans bound stackEnd) run
  exact ⟨by simp only [decodeCpiInfos, memReadU64_eq_readU64, key, lamports, len, data, owner,
      signer, writable, readAccDataLen],
    writeAccountInfo_stackOnly bound run⟩

/-- Frame a pair of ABI buffer writes as a single stack-only preparation phase. -/
theorem writeMetaInfo {mp ip : Ptr} {a : AccountView} {w sg : UInt8}
    (metaBound : mp.toNat + 16 ≤ STACK_MEM_HI.toNat) (infoBound : ip.toNat + 56 ≤ STACK_MEM_HI.toNat)
    (run : (do CPI.writeMeta mp a w sg; CPI.writeAccountInfo ip a) s = .ok () t) :
    MemStackOr s t (fun _ => False) := by
  obtain ⟨⟨⟩, mid, metaRun, infoRun⟩ := (bind_ok_iff _ _ _ _ _).mp run
  exact (writeMeta_stackOnly metaBound metaRun).trans_same (writeAccountInfo_stackOnly infoBound infoRun)

end CpiFrame

/-- Recover the checked signer and writable guard from a successful CPI return code. -/
theorem invoke_privileges {s t : SvmState} {ip ap al sp sl : UInt64}
    (run : sysInvokeSignedC ip ap al sp sl s = .ok 0 t) :
    cpiPrivilegesValid s.mem (decodeCpiInvocation s.mem ip ap al sp sl
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
      s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch s.unixTimestamp s.rent
      s.callerSlotOrigDataLens) = true :=
  (sysInvokeSignedC_ok0_elim ip ap al sp sl s t run).2.2.1

/-- Discharge the runtime guard from a resolved table and per-meta writable and signer evidence.
    The signer evidence explicitly includes the runtime PDA check for a delegated signer. -/
theorem cpiPrivileges_of_resolved {mem : Ptr → UInt8} {inv : CpiInvocation}
    {infos : List CpiAccountInfo}
    (seedsValid : cpiSignerSeedsValid mem inv = true)
    (metaCount : inv.metasLen ≤ 255) (metaPtr : inv.metasLen ≠ 0 → inv.metasPtr ≠ 0)
    (flagsValid : inv.metasLen ≠ 0 → cpiMetaFlagsValid mem inv.metasPtr inv.metasLen.toNat = true)
    (slotsEmpty : inv.callerSlots = [])
    (resolved : resolveCpiInfos mem inv = some infos)
    (privileges : ∀ (i : Nat) (hm : i < (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat).length)
      (hi : i < infos.length),
      (!((decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat)[i]'hm).isWritable ||
        (cpiCallerPrivileges inv.callerSlotPrivileges mem (infos[i]'hi)).2) = true ∧
      (!((decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat)[i]'hm).isSigner ||
        (cpiCallerPrivileges inv.callerSlotPrivileges mem (infos[i]'hi)).1 ||
        cpiSignedBySeeds mem inv.callerProgramId (infos[i]'hi).keyPtr inv.seedsPtr inv.seedsLen) =
        true) :
    cpiPrivilegesValid mem inv = true :=
  (cpiMetasResolveOk_eq_true_iff mem inv).mpr
    ⟨seedsValid, metaCount, metaPtr, fun hnz =>
      ⟨flagsValid hnz, by
        simpa [slotsEmpty] using
          ⟨infos, resolved, fun i hm hi => by
            simpa only [Bool.or_eq_true, Bool.not_eq_true'] using privileges i hm hi⟩⟩⟩

/-- Construct a successful invocation from the runtime's pointer, privilege, callee and growth checks. -/
theorem invoke_ok {s : SvmState} {ip ap al sp sl : UInt64} {proposed : Ptr → UInt8}
    (ixPtr : ip ≠ 0) (infosPtr : al ≠ 0 → ap ≠ 0) (infosLen : al ≤ 255)
    (priv : cpiPrivilegesValid s.mem (decodeCpiInvocation s.mem ip ap al sp sl
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
      s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch s.unixTimestamp s.rent
      s.callerSlotOrigDataLens) = true)
    (pinned : cpiAccountInfosValid s.mem (decodeCpiInvocation s.mem ip ap al sp sl
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
      s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch s.unixTimestamp s.rent
      s.callerSlotOrigDataLens) = true)
    (dataLens : cpiDataLensValid s.mem proposed (decodeCpiInvocation s.mem ip ap al sp sl
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
      s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch s.unixTimestamp s.rent
      s.callerSlotOrigDataLens)
      (cpiActiveInfos s.mem (decodeCpiInvocation s.mem ip ap al sp sl
        s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
        s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch s.unixTimestamp s.rent
        s.callerSlotOrigDataLens)) = true)
    (baseOk : s.cpiBaselineMem.isSome = true →
      cpiDirectDiffValid (s.cpiBaselineMem.getD s.mem) s.mem s.callerProgramId
        s.cpiBaselineSlots = true)
    (callee : s.cpiHandler s.mem (decodeCpiInvocation s.mem ip ap al sp sl
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
      s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch s.unixTimestamp s.rent
      s.callerSlotOrigDataLens) = (0, proposed))
    (commitOk : cpiModeOf s (decodeCpiInvocation s.mem ip ap al sp sl
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
      s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch s.unixTimestamp s.rent
      s.callerSlotOrigDataLens) == .committed →
      cpiCommittedWritebackOk s.mem proposed (decodeCpiInvocation s.mem ip ap al sp sl
        s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
        s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch s.unixTimestamp s.rent
        s.callerSlotOrigDataLens) = true)
    (budget :
      let inv := decodeCpiInvocation s.mem ip ap al sp sl
        s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
        s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch s.unixTimestamp s.rent
        s.callerSlotOrigDataLens
      let used := s.txDataAllocated + cpiTotalDataIncrease s.mem proposed inv (cpiActiveInfos s.mem inv)
      s.txDataAllocated ≤ used ∧ used ≤ MAX_TX_DATA_ALLOC) :
    ∃ t, sysInvokeSignedC ip ap al sp sl s = .ok 0 t := by
  have infoGuard : (al != 0 && ap == 0) = false := by
    by_cases len : al = 0
    · simp [len]
    · simp [len, infosPtr len]
  have baseGuard : (s.cpiBaselineMem.isSome &&
      !cpiDirectDiffValid (s.cpiBaselineMem.getD s.mem) s.mem s.callerProgramId
        s.cpiBaselineSlots) = false := by
    cases hBase : s.cpiBaselineMem.isSome with
    | false => rfl
    | true => simp [baseOk hBase]
  have commitGuard : (cpiModeOf s (decodeCpiInvocation s.mem ip ap al sp sl
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
      s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch
      s.unixTimestamp s.rent s.callerSlotOrigDataLens) == CpiWritebackMode.committed &&
      !cpiCommittedWritebackOk s.mem proposed (decodeCpiInvocation s.mem ip ap al sp sl
        s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
        s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch
        s.unixTimestamp s.rent s.callerSlotOrigDataLens)) = false := by
    cases hMode : cpiModeOf s (decodeCpiInvocation s.mem ip ap al sp sl
        s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
        s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch
        s.unixTimestamp s.rent s.callerSlotOrigDataLens) == CpiWritebackMode.committed with
    | false => rfl
    | true => simp [commitOk hMode]
  have notTooMany : ¬ al > 255 := UInt64.not_lt.mpr infosLen
  have notWrap := UInt64.not_lt.mpr budget.1
  have notOver := UInt64.not_lt.mpr budget.2
  unfold sysInvokeSignedC
  simp only [beq_eq_false_iff_ne.mpr ixPtr, infoGuard, notTooMany, decide_false, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte, priv, pinned, Bool.not_true, Bool.or_self, baseGuard, callee, bne_self_eq_false,
    commitGuard, dataLens, notWrap, notOver]
  exact ⟨_, rfl⟩

/-- Close buffer writes and frames using local run equations, stack bounds, and privilege evidence. -/
macro "svm_cpi_close" : tactic =>
  `(tactic| first
    | assumption
    | solve
      | apply CpiFrame.writeMeta <;> (first | assumption | omega)
      | apply CpiFrame.writeAccountInfo <;> (first | assumption | omega)
      | apply CpiFrame.writeMetaInfo <;> (first | assumption | omega)
      | apply WireAuto.CpiBufAuto.writeMeta_stackOnly <;> (first | assumption | omega)
      | apply WireAuto.CpiBufAuto.writeAccountInfo_stackOnly <;> (first | assumption | omega)
      | apply WireAuto.CpiBufAuto.writeInstruction_stackOnly <;> (first | assumption | omega)
      | apply CpiFrame.invoke <;> assumption
      | apply CpiFrame.preserve <;> assumption
      | apply invoke_privileges <;> assumption
      | apply cpiPrivileges_of_resolved <;> (first | assumption | omega)
      | apply invoke_ok <;> (first | assumption | omega |
          (apply cpiPrivileges_of_resolved <;> (first | assumption | omega)))
    | svm_frame_close)

/-! ## Caller-slot consistency with `decodeCpiCallerSlots` -/

/-- Compatibility between a CPI meta/info and the serialized `callerSlots` table:
    either `inv.callerSlots = []` (standalone memory), OR `callerSlots.find?` matching `keyPtr`
    returns a slot `cs` with the same `cpiCallerPrivileges` as `info`
    (and `!cs.isExecutable` when `mustBeNonExec = true`). -/
def CpiCallerSlotMatch (mem : Ptr → UInt8) (inv : CpiInvocation) (keyPtr : UInt64)
    (info : CpiAccountInfo) (mustBeNonExec : Bool := false) : Prop :=
  inv.callerSlots = [] ∨
    ∃ cs, cpiCallerSlotLookup mem inv keyPtr = some cs ∧
      (!mustBeNonExec || !cs.isExecutable) = true ∧
      cpiCallerPrivileges inv.callerSlotPrivileges mem info =
        cpiCallerPrivileges inv.callerSlotPrivileges mem cs.info

/-- Account-view consistency with `decodeCpiCallerSlots`: either `decodeCpiCallerSlots` is empty
    (for every memory agreeing with `s.mem` at or above `STACK_MEM_HI`), OR `acc` matches a
    caller slot whose `keyPtr` and `lamportsPtr` match `acc`
    (and `!cs.isExecutable` when `mustBeNonExec = true`), preserved above `STACK_MEM_HI`. -/
def CallerSlotConsistent (s : SvmState) (acc : AccountView) (mustBeNonExec : Bool := false) : Prop :=
  (decodeCpiCallerSlots s.mem s.callerSlotOrigDataLens = [] ∧
    ∀ mem, (∀ x, STACK_MEM_HI.toNat ≤ x.toNat → mem x = s.mem x) →
      decodeCpiCallerSlots mem s.callerSlotOrigDataLens = []) ∨
    ∃ cs, (decodeCpiCallerSlots s.mem s.callerSlotOrigDataLens).find?
        (fun c => memEq32 s.mem c.info.keyPtr acc.keyPtr) = some cs ∧
      (!mustBeNonExec || !cs.isExecutable) = true ∧
      cs.info.keyPtr = acc.keyPtr ∧
      cs.info.lamportsPtr = acc + ABI.accLamportsOffset ∧
      (∀ mem, (∀ x, STACK_MEM_HI.toNat ≤ x.toNat → mem x = s.mem x) →
        (decodeCpiCallerSlots mem s.callerSlotOrigDataLens).find?
          (fun c => memEq32 mem c.info.keyPtr acc.keyPtr) = some cs)

theorem CallerSlotConsistent.of_empty {s : SvmState} {acc : AccountView} {mustBeNonExec : Bool}
    (hEmp : memReadU64 s.mem ACC_MEM_LO = 0 ∨ memReadU64 s.mem ACC_MEM_LO > 255) :
    CallerSlotConsistent s acc mustBeNonExec := by
  have hStackHi : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hAccLt : ACC_MEM_LO.toNat + 8 < 2 ^ 64 := by decide
  have hRead : ∀ mem, (∀ x, STACK_MEM_HI.toNat ≤ x.toNat → mem x = s.mem x) →
      memReadU64 mem ACC_MEM_LO = memReadU64 s.mem ACC_MEM_LO := fun mem hAgree => by
    rw [memReadU64_eq_readU64 { SvmState.empty with mem := mem },
      memReadU64_eq_readU64 { SvmState.empty with mem := s.mem }]
    exact readU64_eq_of_memEqRange (by omega) fun x hx =>
      hAgree x (Nat.le_trans hStackHi hx.1)
  left
  refine ⟨?_, fun mem hAgree => ?_⟩
  · unfold decodeCpiCallerSlots
    rcases hEmp with hz | hgt
    · simp [hz]
    · simp [hgt]
  · unfold decodeCpiCallerSlots
    rw [hRead mem hAgree]
    rcases hEmp with hz | hgt
    · simp [hz]
    · simp [hgt]

theorem CallerSlotConsistent.to_match {s u : SvmState} {acc : AccountView} {mustBeNonExec : Bool}
    {inv : CpiInvocation} {info : CpiAccountInfo}
    (hc : CallerSlotConsistent s acc mustBeNonExec)
    (hAgree : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → u.mem x = s.mem x)
    (hSlots : inv.callerSlots = decodeCpiCallerSlots u.mem s.callerSlotOrigDataLens)
    (hKeyPtr : info.keyPtr = acc.keyPtr)
    (hLam : info.lamportsPtr = acc + ABI.accLamportsOffset) :
    CpiCallerSlotMatch u.mem inv acc.keyPtr info mustBeNonExec := by
  rcases hc with ⟨_, hEmp⟩ | ⟨cs, _, hEx, hCsKey, hCsLam, hFind⟩
  · left
    rw [hSlots]
    exact hEmp u.mem hAgree
  · right
    refine ⟨cs, ?_, hEx, ?_⟩
    · unfold cpiCallerSlotLookup
      rw [hSlots]
      exact hFind u.mem hAgree
    · have hKeyEq : cs.info.keyPtr = info.keyPtr := hCsKey.trans hKeyPtr.symm
      have hLamEq : cs.info.lamportsPtr = info.lamportsPtr := hCsLam.trans hLam.symm
      unfold cpiCallerPrivileges
      rw [hKeyEq, hLamEq]

private theorem decodeCpiCallerSlotsLoop_find_of_valid
    {s : SvmState} {accs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s ACC_MEM_LO accs ixLen)
    {k : Nat} (hk : k < accs.length) (hNdK : (accs[k]'hk).isDup = false)
    (hUniq : ∀ j (hj : j < k), (accs[j]'(by omega)).isDup = false →
      (accs[j]'(by omega)).key ≠ (accs[k]'hk).key)
    (mem : Ptr → UInt8) (hAgree : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → mem x = s.mem x)
    (origLens : UInt64 → Option UInt64)
    (hOrig : ∀ j (hj : j < accs.length), (accs[j]'hj).isDup = false →
      (origLens (accPtr ACC_MEM_LO accs j)).getD (accs[j]'hj).dataLen = (accs[j]'hj).dataLen) :
    ∀ (rem idx : Nat), idx + rem = accs.length → idx ≤ k →
      let pK := accPtr ACC_MEM_LO accs k
      let slotK : CpiCallerSlot :=
        { info :=
            { infoPtr := pK + 64
              keyPtr := pK + ABI.accKeyOffset
              lamportsPtr := pK + ABI.accLamportsOffset
              dataLen := (accs[k]'hk).dataLen
              dataPtr := pK + ABI.accDataOffset
              ownerPtr := pK + ABI.accOwnerOffset
              isSigner := s.mem (pK + ABI.accIsSignerOffset) != 0
              isWritable := s.mem (pK + ABI.accIsWritableOffset) != 0 }
          isExecutable := s.mem (pK + ABI.accIsExecutableOffset) != 0 }
      (decodeCpiCallerSlotsLoop mem (accPtr ACC_MEM_LO accs idx) rem origLens).find?
          (fun c => memEq32 mem c.info.keyPtr (pK + ABI.accKeyOffset)) = some slotK := by
  intro rem
  induction rem with
  | zero =>
    intro idx hSum hLe
    omega
  | succ r ih =>
    intro idx hSum hLe
    have hi : idx < accs.length := by omega
    have hStackHi : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have hNoWrap := hv.noWrap
    have hTotI := accOffsetNat_add_stride_le_total hi
    have hPI := hv.accPtr_toNat (Nat.le_of_lt hi)
    have hPI1 := hv.accPtr_toNat (Nat.succ_le_of_lt hi)
    have hAccLo : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO accs idx).toNat := by
      have := hv.aboveAccLo
      omega
    have hSlot := hv.slotsValid idx hi
    unfold ValidAccSlot at hSlot
    cases hDup : (accs[idx]'hi).isDup with
    | true =>
      simp only [hDup, ↓reduceIte] at hSlot
      rcases hSlot with ⟨hRd, hNe⟩
      have hMemP : mem (accPtr ACC_MEM_LO accs idx) = s.mem (accPtr ACC_MEM_LO accs idx) :=
        hAgree _ (Nat.le_trans hStackHi hAccLo)
      have hNotNonDup : (mem (accPtr ACC_MEM_LO accs idx) == ABI.nonDupMarker) = false := by
        change (mem (accPtr ACC_MEM_LO accs idx) == ABI.nonDupMarker) = false
        rw [hMemP]
        refine beq_false_of_ne ?_
        change s.readU8 (accPtr ACC_MEM_LO accs idx) ≠ ABI.nonDupMarker
        rw [hRd]
        exact hNe
      have hStride : (accs[idx]'hi).stride = 8 := by simp [SerializedAccSpec.stride, hDup]
      have hNext : accPtr ACC_MEM_LO accs idx + 8 = accPtr ACC_MEM_LO accs (idx + 1) := by
        apply UInt64.toNat_inj.mp
        have h8 : (8 : UInt64).toNat = 8 := rfl
        have hTotL : (accPtr ACC_MEM_LO accs idx).toNat + (8 : UInt64).toNat < 2 ^ 64 := by
          rw [hPI, h8]
          rw [hStride, h8] at hTotI
          omega
        rw [u64_add_toNat_noWrap hTotL, hPI, hPI1, accOffsetNat_succ hi, hStride, h8]
        omega
      have hNeK : idx ≠ k := by
        intro hEq
        subst hEq
        rw [hNdK] at hDup
        cases hDup
      unfold decodeCpiCallerSlotsLoop
      simp only [hNotNonDup, Bool.false_eq_true, ↓reduceIte, hNext]
      exact ih (idx + 1) (by omega) (by omega)
    | false =>
      simp only [hDup, Bool.false_eq_true, ↓reduceIte] at hSlot
      rcases hSlot with ⟨hRd, _, _, _, hKeyI, _, _, hDlen, hSmall⟩
      have h88Stride : 88 ≤ (accs[idx]'hi).stride.toNat := by
        simp only [SerializedAccSpec.stride, hDup, Bool.false_eq_true, ↓reduceIte, align8Mask_toNat]
        have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
        rw [u64_add_toNat_noWrap (by omega), hR]
        omega
      have hPI88 : (accPtr ACC_MEM_LO accs idx).toNat + 88 < 2 ^ 64 := by omega
      have hMemEq : ∀ off w : Nat, off + w ≤ 88 →
          memEqRange mem s.mem (accPtr ACC_MEM_LO accs idx + UInt64.ofNat off) (UInt64.ofNat w) := by
        intro off w hFit x hx
        apply hAgree
        unfold inSpan at hx
        have hO : (accPtr ACC_MEM_LO accs idx + UInt64.ofNat off).toNat =
            (accPtr ACC_MEM_LO accs idx).toNat + off :=
          u64_add_ofNat_toNat_noWrap (by omega)
        have hx1 := hx.1
        omega
      have hMemP : mem (accPtr ACC_MEM_LO accs idx) = ABI.nonDupMarker := by
        have h0 := hAgree (accPtr ACC_MEM_LO accs idx) (Nat.le_trans hStackHi hAccLo)
        exact h0.trans hRd
      have hDlenEq : memReadU64 mem (accPtr ACC_MEM_LO accs idx + ABI.accDataLenOffset) =
          (accs[idx]'hi).dataLen := by
        rw [memReadU64_eq_readU64 { SvmState.empty with mem := mem }]
        dsimp only [ABI.accDataLenOffset]
        have h80 : (80 : UInt64).toNat = 80 := rfl
        have hNW80 : (accPtr ACC_MEM_LO accs idx + (80 : UInt64)).toNat + 8 ≤ 2 ^ 64 := by
          rw [u64_add_toNat_noWrap (by
            rw [h80]
            omega), h80]
          omega
        exact (readU64_eq_of_memEqRange (s1 := { SvmState.empty with mem := mem }) (s2 := s)
          hNW80 (hMemEq 80 8 (by decide))).trans hDlen
      have hStride : (accs[idx]'hi).stride =
          ((accs[idx]'hi).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
        simp [SerializedAccSpec.stride, hDup]
      have hNext : accPtr ACC_MEM_LO accs idx +
            (((accs[idx]'hi).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask) =
          accPtr ACC_MEM_LO accs (idx + 1) := by
        apply UInt64.toNat_inj.mp
        have hNoWrap : (accPtr ACC_MEM_LO accs idx).toNat +
            (((accs[idx]'hi).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask).toNat < 2 ^ 64 := by
          rw [hPI, ← hStride]
          omega
        rw [u64_add_toNat_noWrap hNoWrap, hPI1, accOffsetNat_succ hi, hPI, ← hStride]
        omega
      have hNonDupB : (mem (accPtr ACC_MEM_LO accs idx) == ABI.nonDupMarker) = true := by
        rw [hMemP]
        rfl
      have hOrigIdx := hOrig idx hi hDup
      unfold decodeCpiCallerSlotsLoop
      simp only [hNonDupB, ↓reduceIte, hDlenEq, hOrigIdx, hNext]
      by_cases hEqK : idx = k
      · subst hEqK
        have hSelf : memEq32 mem (accPtr ACC_MEM_LO accs idx + ABI.accKeyOffset)
            (accPtr ACC_MEM_LO accs idx + ABI.accKeyOffset) = true := memEq32_self ..
        have hB1 : mem (accPtr ACC_MEM_LO accs idx + ABI.accIsSignerOffset) =
            s.mem (accPtr ACC_MEM_LO accs idx + ABI.accIsSignerOffset) :=
          hAgree _ (Nat.le_trans hStackHi (by
            dsimp only [ABI.accIsSignerOffset]
            have h1 : (1 : UInt64).toNat = 1 := rfl
            rw [u64_add_toNat_noWrap (by
              rw [hPI, h1]
              omega)]
            omega))
        have hB2 : mem (accPtr ACC_MEM_LO accs idx + ABI.accIsWritableOffset) =
            s.mem (accPtr ACC_MEM_LO accs idx + ABI.accIsWritableOffset) :=
          hAgree _ (Nat.le_trans hStackHi (by
            dsimp only [ABI.accIsWritableOffset]
            have h2 : (2 : UInt64).toNat = 2 := rfl
            rw [u64_add_toNat_noWrap (by
              rw [hPI, h2]
              omega)]
            omega))
        have hB3 : mem (accPtr ACC_MEM_LO accs idx + ABI.accIsExecutableOffset) =
            s.mem (accPtr ACC_MEM_LO accs idx + ABI.accIsExecutableOffset) :=
          hAgree _ (Nat.le_trans hStackHi (by
            dsimp only [ABI.accIsExecutableOffset]
            have h3 : (3 : UInt64).toNat = 3 := rfl
            rw [u64_add_toNat_noWrap (by
              rw [hPI, h3]
              omega)]
            omega))
        rw [List.find?_cons, hSelf]
        simp [hB1, hB2, hB3]
      · have hLtK : idx < k := by omega
        have hKeyDiff : (accs[idx]'hi).key ≠ (accs[k]'hk).key := hUniq idx hLtK hDup
        have hSlotK := hv.slotsValid k hk
        unfold ValidAccSlot at hSlotK
        simp only [hNdK, Bool.false_eq_true, ↓reduceIte] at hSlotK
        rcases hSlotK with ⟨_, _, _, _, hKeyK, _, _, _, _⟩
        have hPK := hv.accPtr_toNat (Nat.le_of_lt hk)
        have hTotK := accOffsetNat_add_stride_le_total hk
        have hAccLoK : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO accs k).toNat := by
          have := hv.aboveAccLo
          omega
        have h8 : (8 : UInt64).toNat = 8 := rfl
        have hPubI : memReadPubkey mem (accPtr ACC_MEM_LO accs idx + ABI.accKeyOffset) = (accs[idx]'hi).key := by
          dsimp only [ABI.accKeyOffset]
          have hNW8 : (accPtr ACC_MEM_LO accs idx + (8 : UInt64)).toNat + 32 ≤ 2 ^ 64 := by
            rw [u64_add_toNat_noWrap (by
              rw [hPI, h8]
              omega), hPI, h8]
            omega
          exact (readPubkey_eq_of_memEqRange (s1 := { SvmState.empty with mem := mem }) (s2 := s)
            hNW8 (hMemEq 8 32 (by decide))).trans hKeyI
        have hPubK : memReadPubkey mem (accPtr ACC_MEM_LO accs k + ABI.accKeyOffset) = (accs[k]'hk).key := by
          dsimp only [ABI.accKeyOffset]
          have hNW8 : (accPtr ACC_MEM_LO accs k + (8 : UInt64)).toNat + 32 ≤ 2 ^ 64 := by
            rw [u64_add_toNat_noWrap (by
              rw [hPK, h8]
              omega), hPK, h8]
            omega
          refine (readPubkey_eq_of_memEqRange (s1 := { SvmState.empty with mem := mem }) (s2 := s)
            hNW8 fun x hx => hAgree _ (Nat.le_trans hStackHi (by
              unfold inSpan at hx
              rw [u64_add_toNat_noWrap (by
                rw [hPK, h8]
                omega)] at hx
              have hx1 := hx.1
              omega))).trans hKeyK
        have hNeEq32 : memEq32 mem (accPtr ACC_MEM_LO accs idx + ABI.accKeyOffset)
            (accPtr ACC_MEM_LO accs k + ABI.accKeyOffset) = false := by
          apply Bool.eq_false_iff.mpr
          intro heq
          rw [memEq32_iff_readPubkey { SvmState.empty with mem := mem }] at heq
          change memReadPubkey mem _ = memReadPubkey mem _ at heq
          rw [hPubI, hPubK] at heq
          exact hKeyDiff heq
        rw [List.find?_cons, hNeEq32]
        exact ih (idx + 1) (by omega) (by omega)

theorem CallerSlotConsistent.iff_exec
    {s : SvmState} {accs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s ACC_MEM_LO accs ixLen)
    (hLen : accs.length ≤ 255) {k : Nat} (hk : k < accs.length)
    (hNd : (accs[k]'hk).isDup = false)
    (hUniq : ∀ j (hj : j < k), (accs[j]'(by omega)).isDup = false →
      (accs[j]'(by omega)).key ≠ (accs[k]'hk).key)
    {mustBeNonExec : Bool}
    (hOrig : ∀ j (hj : j < accs.length), (accs[j]'hj).isDup = false →
      (s.callerSlotOrigDataLens (accPtr ACC_MEM_LO accs j)).getD (accs[j]'hj).dataLen =
        (accs[j]'hj).dataLen) :
    CallerSlotConsistent s (accPtr ACC_MEM_LO accs k) mustBeNonExec ↔
      (!mustBeNonExec || !(s.mem (accPtr ACC_MEM_LO accs k + ABI.accIsExecutableOffset) != 0)) = true := by
  have hStackHi : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hAccLt : ACC_MEM_LO.toNat + 8 ≤ 2 ^ 64 := by decide
  have hNum : ∀ mem, (∀ x, STACK_MEM_HI.toNat ≤ x.toNat → mem x = s.mem x) →
      memReadU64 mem ACC_MEM_LO = UInt64.ofNat accs.length := fun mem hAgree => by
    rw [memReadU64_eq_readU64 { SvmState.empty with mem := mem }]
    exact (readU64_eq_of_memEqRange (s1 := { SvmState.empty with mem := mem }) (s2 := s)
      hAccLt fun x hx => hAgree x (Nat.le_trans hStackHi hx.1)).trans hv.numAccsEq
  have hLenNz : (UInt64.ofNat accs.length == 0) = false := by
    apply Bool.eq_false_iff.mpr
    intro heq
    have hv0 := congrArg UInt64.toNat (beq_iff_eq.mp heq)
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hv0
    have hz0 : (0 : UInt64).toNat = 0 := rfl
    rw [hz0] at hv0
    omega
  have hLenLe : (decide (UInt64.ofNat accs.length > 255)) = false := by
    apply decide_eq_false
    intro hgt
    have hvgt := UInt64.lt_iff_toNat_lt.mp hgt
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hvgt
    change 255 < accs.length at hvgt
    omega
  have hFirstAcc : accPtr ACC_MEM_LO accs 0 = ACC_MEM_LO + 8 := by
    unfold accPtr
    have h0 : accOffsetNat accs 0 = 0 := by
      cases accs
      · rfl
      · rfl
    rw [h0]
    exact u64_add_0 _
  have hNatEq : (UInt64.ofNat accs.length).toNat = accs.length := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hFind : ∀ mem, (∀ x, STACK_MEM_HI.toNat ≤ x.toNat → mem x = s.mem x) →
      (decodeCpiCallerSlots mem s.callerSlotOrigDataLens).find?
        (fun c => memEq32 mem c.info.keyPtr (AccountView.keyPtr (accPtr ACC_MEM_LO accs k))) =
        some
          { info :=
              { infoPtr := accPtr ACC_MEM_LO accs k + 64
                keyPtr := accPtr ACC_MEM_LO accs k + ABI.accKeyOffset
                lamportsPtr := accPtr ACC_MEM_LO accs k + ABI.accLamportsOffset
                dataLen := (accs[k]'hk).dataLen
                dataPtr := accPtr ACC_MEM_LO accs k + ABI.accDataOffset
                ownerPtr := accPtr ACC_MEM_LO accs k + ABI.accOwnerOffset
                isSigner := s.mem (accPtr ACC_MEM_LO accs k + ABI.accIsSignerOffset) != 0
                isWritable := s.mem (accPtr ACC_MEM_LO accs k + ABI.accIsWritableOffset) != 0 }
            isExecutable := s.mem (accPtr ACC_MEM_LO accs k + ABI.accIsExecutableOffset) != 0 } :=
    fun mem hAgree => by
      have h0 := decodeCpiCallerSlotsLoop_find_of_valid hv hk hNd hUniq mem hAgree
        s.callerSlotOrigDataLens hOrig accs.length 0 (Nat.zero_add _) (Nat.zero_le k)
      simp only [decodeCpiCallerSlots, hNum mem hAgree, hLenNz, hLenLe, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte, hNatEq]
      simpa only [← hFirstAcc, AccountView.keyPtr] using h0
  have found := hFind s.mem (fun _ _ => rfl)
  constructor
  · rintro (⟨empty, _⟩ | ⟨cs, eq, exec, _⟩)
    · rw [empty] at found
      contradiction
    cases Option.some.inj (eq.symm.trans found)
    exact exec
  exact fun ok => .inr ⟨_, found, ok, rfl, rfl, hFind⟩

theorem CallerSlotConsistent.of_validInput
    {s : SvmState} {accs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s ACC_MEM_LO accs ixLen)
    (hLen : accs.length ≤ 255) {k : Nat} (hk : k < accs.length)
    (hNd : (accs[k]'hk).isDup = false)
    (hUniq : ∀ j (hj : j < k), (accs[j]'(by omega)).isDup = false →
      (accs[j]'(by omega)).key ≠ (accs[k]'hk).key)
    {mustBeNonExec : Bool}
    (hExec : (!mustBeNonExec || !(s.mem (accPtr ACC_MEM_LO accs k + ABI.accIsExecutableOffset) != 0)) = true)
    (hOrig : ∀ j (hj : j < accs.length), (accs[j]'hj).isDup = false →
      (s.callerSlotOrigDataLens (accPtr ACC_MEM_LO accs j)).getD (accs[j]'hj).dataLen =
        (accs[j]'hj).dataLen) :
    CallerSlotConsistent s (accPtr ACC_MEM_LO accs k) mustBeNonExec :=
  (CallerSlotConsistent.iff_exec hv hLen hk hNd hUniq hOrig).mpr hExec

private theorem findKeyIdx_none_not_mem (k : Pubkey) :
    ∀ (l : List Pubkey), findKeyIdx k l = none → k ∉ l
  | [], _ => List.not_mem_nil
  | x :: xs, h => by
    unfold findKeyIdx at h
    by_cases heq : x = k
    · simp [heq] at h
    · have hne : (x == k) = false := beq_false_of_ne heq
      simp only [hne, Bool.false_eq_true, ↓reduceIte, Option.map_eq_none_iff] at h
      intro hmem
      cases List.mem_cons.mp hmem with
      | inl hEq => exact heq hEq.symm
      | inr hTail => exact findKeyIdx_none_not_mem k xs h hTail

private theorem txAccSpecsAux_nonDup_spec (c : Chain) (allMetas : List TxAccMeta)
    (signers : List Pubkey) :
    ∀ (ms : List TxAccMeta) (seenRev : List Pubkey) (k : Nat) (hk : k < ms.length),
      let specs := txAccSpecsAux c allMetas signers seenRev ms
      let hkS : k < specs.length := (txAccSpecsAux_length ..).symm ▸ hk
      (specs[k]'hkS).isDup = false →
        (specs[k]'hkS).key = (ms[k]'hk).key ∧
        (specs[k]'hkS).isExecutable =
          (if (c.acctOrEmpty (ms[k]'hk).key).executable then 1 else 0) ∧
        (ms[k]'hk).key ∉ seenRev ∧
        ∀ j (hj : j < k), (ms[j]'(by omega)).key ≠ (ms[k]'hk).key
  | [], _, k, hk, _ => by cases hk
  | m :: rest, seenRev, 0, hk, hNd => by
    unfold txAccSpecsAux at hNd ⊢
    cases hIdx : findKeyIdx m.key seenRev.reverse with
    | some j =>
      simp only [hIdx] at hNd
      cases hNd
    | none =>
      have hNotSeen : m.key ∉ seenRev := fun hm =>
        findKeyIdx_none_not_mem m.key seenRev.reverse hIdx (List.mem_reverse.mpr hm)
      refine ⟨?_, ?_, hNotSeen, fun j hj => by cases hj⟩
      · simp [hIdx]
      · simp [hIdx]
  | m :: rest, seenRev, k + 1, hk, hNd => by
    have hkRest : k < rest.length := by
      simp at hk
      omega
    have hTail : ((txAccSpecsAux c allMetas signers (m.key :: seenRev) rest)[k]'(by
        rw [txAccSpecsAux_length]
        exact hkRest)).isDup = false := hNd
    have ih := txAccSpecsAux_nonDup_spec c allMetas signers rest (m.key :: seenRev) k hkRest hTail
    obtain ⟨hkEq, hkEx, hNotIn, hPrev⟩ := ih
    refine ⟨hkEq, hkEx, fun hm => hNotIn (List.mem_cons_of_mem _ hm), ?_⟩
    intro j hj
    cases j with
    | zero => exact fun heq => hNotIn (heq ▸ List.mem_cons_self)
    | succ j' => exact hPrev j' (by omega)

theorem CallerSlotConsistent.of_txSlotBundle {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n) (i : Fin n) (hnd : b.nonDup i = true)
    {mustBeNonExec : Bool} (hExec : (!mustBeNonExec || !(b.acct i).executable) = true) :
    CallerSlotConsistent b.sPre (b.slotPtr i.val) mustBeNonExec := by
  have hiM : i.val < metas.length := Nat.lt_of_lt_of_le i.isLt b.hLen
  have hiS : i.val < b.specs.length := by
    rw [TxSlotBundle.specs, txAccSpecs_length]
    exact hiM
  have hNdSpec : (b.specs[i.val]'hiS).isDup = false := b.hNonDup i hnd
  have hv := b.hB.valid_input progId
  have hLen : b.specs.length ≤ 255 := by
    rw [TxSlotBundle.specs, txAccSpecs_length]
    exact b.hB.1
  have hSpecI := txAccSpecsAux_nonDup_spec c metas signers metas [] i.val hiM hNdSpec
  have hUniq : ∀ j (hj : j < i.val), (b.specs[j]'(by omega)).isDup = false →
      (b.specs[j]'(by omega)).key ≠ (b.specs[i.val]'hiS).key := by
    intro j hj hjNd
    have hSpecJ := txAccSpecsAux_nonDup_spec c metas signers metas [] j (by omega) hjNd
    have hK1 : (b.specs[j]'(by omega)).key = (metas[j]'(by omega)).key := hSpecJ.1
    have hK2 : (b.specs[i.val]'hiS).key = (metas[i.val]'hiM).key := hSpecI.1
    rw [hK1, hK2]
    exact hSpecI.2.2.2 j hj
  have hSlotI := hv.slotsValid i.val hiS
  unfold ValidAccSlot at hSlotI
  change ((txAccSpecs c metas signers)[i.val]'hiS).isDup = false at hNdSpec
  rw [hNdSpec] at hSlotI
  simp only [Bool.false_eq_true, ↓reduceIte] at hSlotI
  rcases hSlotI with ⟨_, _, _, hEx3, _, _, _, _, _⟩
  have hSpecEx : (b.specs[i.val]'hiS).isExecutable =
      (if (b.acct i).executable then 1 else 0) := hSpecI.2.1
  have hEx0 : ((serializeTx c metas signers ix progId).mem
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i.val + ABI.accIsExecutableOffset) != 0) =
      (b.acct i).executable := by
    change ((serializeTx c metas signers ix progId).readU8
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i.val + ABI.accIsExecutableOffset) != 0) =
      (b.acct i).executable
    rw [hEx3]
    change ((b.specs[i.val]'hiS).isExecutable != 0) = (b.acct i).executable
    rw [hSpecEx]
    cases (b.acct i).executable
    · rfl
    · rfl
  have hRun : (!mustBeNonExec ||
      !((serializeTx c metas signers ix progId).mem
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i.val + ABI.accIsExecutableOffset) != 0)) =
      true := by
    rw [hEx0]
    exact hExec
  exact CallerSlotConsistent.of_validInput hv hLen (k := i.val) hiS hNdSpec hUniq hRun
    (fun j hj hNdJ => by
      change (origDataLensOfSpecs ACC_MEM_LO (txAccSpecs c metas signers)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).getD _ = _
      rw [hv.origDataLensOfSpecs_accPtr hj hNdJ]
      rfl)

/-! ## Framed Agave trace composition -/

namespace FramedAgaveTrace

variable {pid : Pubkey} {prog : SvmProgram} {offCurve : IsOffCurvePda}
  {progPda allowed inbound keep : Pubkey → Prop} {guard : ByteArray → Prop}
  {c₀ c t : Chain} {sg : List Pubkey}

local notation "Trace" => TxForward.FramedAgaveTrace pid prog offCurve progPda allowed inbound guard keep
local notation "Step" => ProgramAgaveStep pid prog offCurve progPda allowed inbound guard

/-- Append any real Agave step with a verified frame on the protected keys. -/
theorem snoc (prev : Trace c₀ c) (step : Step c t sg)
    (frame : ∀ k, keep k → t.accts k = c.accts k) : Trace c₀ t :=
  ⟨prev.trace.step step, fun k hk => (frame k hk).trans (prev.lookup k hk)⟩

theorem single (step : Step c t sg) (frame : ∀ k, keep k → t.accts k = c.accts k) : Trace c t :=
  snoc (TxForward.FramedAgaveTrace.refl c) step frame

/-- Append a commit with a data-only handler frame and coverage for absent writable keys. -/
theorem commit_mem {metas : List TxAccMeta} {ix : ByteArray} {n : Nat}
    {b : TxSlotBundle c metas sg ix pid n} {s : SvmState} (prev : Trace c₀ c)
    (step : Step c (commitTx c metas sg s) sg) (dirty : DirtySlotSet b)
    (frame : MemStackOr b.sPre s (dirtyData b dirty.slots))
    (dirtyLive : ∀ i ∈ dirty.slots, (b.acct i).lamports ≠ 0)
    (live : ∀ k, metaIsWritable metas k = true → ∀ a, c.accts k = some a → a.lamports ≠ 0)
    (clean : ∀ k, keep k → k ∉ dirtyKeys b dirty.slots) :
    Trace c₀ (commitTx c metas sg s) :=
  prev.commit step (dirty.commit rfl frame dirtyLive live [] (fun _ h => (List.not_mem_nil h).elim)) clean

/-- Transport an arbitrary predicate on protected lookups across the entire trace. -/
theorem preserves (trace : Trace c t) (Inv : Pubkey → Option ChainAcct → Prop)
    (initial : ∀ k, keep k → Inv k (c.accts k)) : ∀ k, keep k → Inv k (t.accts k) :=
  fun k hk => (trace.lookup k hk).symm ▸ initial k hk

end FramedAgaveTrace

/-- Close one framed trace step, given its successful Agave transition and account frame. -/
macro "svm_agave_step" : tactic =>
  `(tactic| first
    | assumption
    | solve
      | apply FramedAgaveTrace.commit_mem <;> assumption
      | apply FramedAgaveTrace.snoc <;> assumption
      | apply FramedAgaveTrace.single <;> assumption
      | apply TxForward.FramedAgaveTrace.refl)

/-- Compose an ordered list of framed Agave steps or trace segments. -/
macro "svm_agave_step" "[" segments:term,+ "]" : tactic => do
  let segments := segments.getElems
  let mut proof := segments[0]!
  for next in segments.toList.drop 1 do
    proof ← `(TxForward.FramedAgaveTrace.trans $proof $next)
  `(tactic| exact $proof)

/-! ## Standard symbolic execution rules -/

attribute [svm_symexec_rule]
  SymExec.step_loadU8 SymExec.step_loadU16 SymExec.step_loadU32 SymExec.step_loadU64
  SymExec.step_dataLen SymExec.step_lamports SymExec.step_isSigner SymExec.step_isWritable
  SymExec.step_isExecutable SymExec.step_pubkeyEq SymExec.step_require
  SymExec.step_checkSigner SymExec.step_checkWritable SymExec.step_checkOwned
  SymExec.step_requireKeyEq SymExec.step_requireKeyNe
  SymExec.step_sysGetClock SymExec.step_sysInvokeSignedC SymExec.step_mulDiv64 SymExec.step_mulDiv64Ceil
  PeelFrameAuto.bind_readDataU8_ok PeelFrameAuto.bind_readDataU32_ok PeelFrameAuto.bind_readDataU64_ok

section Rules

variable {β : Type} {r : β} {s t : SvmState}

@[svm_symexec_rule]
theorem step_requireSigner {a : AccountView} {err : UInt64} {f : Unit → SolanaM β}
    (run : (LeanSVM.requireSigner a err >>= f) s = .ok r t) :
    s.readU8 (a + ABI.accIsSignerOffset) ≠ 0 ∧ f () s = .ok r t :=
  SymExec.step_checkSigner run

@[svm_symexec_rule]
theorem step_requireWritable {a : AccountView} {err : UInt64} {f : Unit → SolanaM β}
    (run : (LeanSVM.requireWritable a err >>= f) s = .ok r t) :
    s.readU8 (a + ABI.accIsWritableOffset) ≠ 0 ∧ f () s = .ok r t :=
  SymExec.step_checkWritable run

@[svm_symexec_rule]
theorem step_getClockSlot {f : UInt64 → SolanaM β} (room : 41 ≤ s.stackSp.toNat)
    (run : (getClockSlot >>= f) s = .ok r t) :
    ∃ u, getClockSlot s = .ok s.slot u ∧ SymFrame (fun _ => False) s u ∧
      MathSpecs.StackStep s u 40 ∧ f s.slot u = .ok r t := by
  obtain ⟨value, u, clock, next⟩ := (bind_ok_iff _ _ _ _ _).mp run
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have sub : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 := u64_sub_toNat_noWrap (by rw [h40]; omega)
  have nonzero : s.stackSp - 40 ≠ 0 := by
    intro eq
    rw [eq] at sub
    change 0 = _ at sub
    omega
  obtain ⟨rfl, slot, sp, mem⟩ := DoStep.do_getClockSlot_ok (by omega) nonzero clock
  have spNat : u.stackSp.toNat = s.stackSp.toNat - 40 := by rw [sp, sub]
  have le : u.stackSp.toNat ≤ s.stackSp.toNat := by omega
  refine ⟨u, clock, ⟨fun x hx => mem x (fun h => hx (Or.inl ?_)), le, slot⟩, ⟨by omega, le⟩, next⟩
  unfold inSpan at h
  omega

@[svm_symexec_rule]
theorem step_writeMeta {p : Ptr} {a : AccountView} {w sg : UInt8} {f : Unit → SolanaM β}
    (bound : p.toNat + 16 ≤ 2 ^ 64) (run : (CPI.writeMeta p a w sg >>= f) s = .ok r t) :
    ∃ u, CPI.writeMeta p a w sg s = .ok () u ∧
      SymFrame (inSpanNat p 16) s u ∧ f () u = .ok r t := by
  obtain ⟨⟨⟩, u, hu, next⟩ := (bind_ok_iff _ _ _ _ _).mp run
  obtain ⟨sp, _, _, _, _, _, _, outside⟩ := writeMeta_ok_spec p a w sg s u bound hu
  refine ⟨u, hu, ⟨fun x hx => outside x (fun h => hx (Or.inr ?_)), Nat.le_of_eq (congrArg UInt64.toNat sp),
    ?_⟩, next⟩
  · unfold inSpanNat at *
    omega
  · unfold CPI.writeMeta at hu
    cases hu
    rfl

@[svm_symexec_rule]
theorem step_writeAccountInfo {p : Ptr} {a : AccountView} {f : Unit → SolanaM β}
    (bound : p.toNat + 56 ≤ 2 ^ 64) (run : (CPI.writeAccountInfo p a >>= f) s = .ok r t) :
    ∃ u, CPI.writeAccountInfo p a s = .ok () u ∧
      SymFrame (inSpanNat p 56) s u ∧ f () u = .ok r t := by
  obtain ⟨⟨⟩, u, hu, next⟩ := (bind_ok_iff _ _ _ _ _).mp run
  obtain ⟨sp, _, _, _, _, _, _, _, _, _, _, outside⟩ := writeAccountInfo_ok_spec p a s u bound hu
  refine ⟨u, hu, ⟨fun x hx => outside x (fun h => hx (Or.inr ?_)), Nat.le_of_eq (congrArg UInt64.toNat sp),
    ?_⟩, next⟩
  · unfold inSpanNat at *
    omega
  · unfold CPI.writeAccountInfo at hu
    cases hu
    rfl

/-- Serialized geometry used by the classic SPL Token summaries, for either authority mode. -/
structure TransferContext (s : SvmState) (token src mint dst authority : AccountView) : Prop where
  tokenLo : ACC_MEM_LO.toNat ≤ token.toNat
  tokenEnd : token.toNat + 88 < 2 ^ 64
  tokenId : accKey s token = splTokenProgId
  srcLo : ACC_MEM_LO.toNat ≤ src.toNat
  srcEnd : src.toNat + 88 + (readAccDataLen s src).toNat + 10240 < 2 ^ 64
  dstLo : ACC_MEM_LO.toNat ≤ dst.toNat
  dstEnd : dst.toNat + 88 + (readAccDataLen s dst).toNat + 10240 < 2 ^ 64
  mintLo : ACC_MEM_LO.toNat ≤ mint.toNat
  mintEnd : mint.toNat + 170 < 2 ^ 64
  authorityLo : ACC_MEM_LO.toNat ≤ authority.toNat
  authorityEnd : authority.toNat + 88 < 2 ^ 64
  distinct : accKey s src ≠ accKey s dst
  disjoint : spansDisjoint src 253 dst 253

/-- Build the SPL context at any handler phase that has changed only stack and account data. -/
theorem TransferContext.of_bundle {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat} {b : TxSlotBundle c metas signers ix pid n}
    {dirty : List (Fin n)} (slots : TxCommitFrame.TransferSlots b)
    (frame : MemStackOr b.sPre s (dirtyData b dirty)) :
    TransferContext s (b.slotPtr slots.token.val) (b.slotPtr slots.source.val) (b.slotPtr slots.mint.val)
      (b.slotPtr slots.destination.val) (b.slotPtr slots.authority.val) := by
  have bounds (i : Fin n) (nd : b.nonDup i = true) := (b.slot_info nd).2.1
  have lower (i : Fin n) (nd : b.nonDup i = true) := (b.slot_info nd).1
  have key (i : Fin n) (nd : b.nonDup i = true) :=
    (b.slot_hdr_info_of_unchanged nd (b.hdr_unchanged_of_inDirtyDataSlots frame nd)).1
  have realloc : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have width (i : Fin n) : (253 : UInt64).toNat ≤ FrameAuto.slotSize b i := by
    change 253 ≤ 88 + (b.acct i).data.size + ABI.maxPermittedDataIncrease.toNat
    omega
  refine ⟨lower _ slots.token_nonDup, ?_, (key _ slots.token_nonDup).trans slots.token_key,
    lower _ slots.source_nonDup, ?_, lower _ slots.destination_nonDup, ?_,
    lower _ slots.mint_nonDup, ?_, lower _ slots.authority_nonDup, ?_, ?_, ?_⟩
  · have := bounds _ slots.token_nonDup
    omega
  · rw [readAccDataLen_of_dataFrame frame slots.source_nonDup, ← realloc]
    exact bounds _ slots.source_nonDup
  · rw [readAccDataLen_of_dataFrame frame slots.destination_nonDup, ← realloc]
    exact bounds _ slots.destination_nonDup
  · have := bounds _ slots.mint_nonDup
    omega
  · have := bounds _ slots.authority_nonDup
    omega
  · rw [key _ slots.source_nonDup, key _ slots.destination_nonDup]
    exact b.key_ne slots.source_ne_destination slots.source_nonDup slots.destination_nonDup
  · exact slots_disjoint (FrameAuto.slot_base_span (width _)) (FrameAuto.slot_base_span (width _))
      slots.source_ne_destination slots.source_nonDup slots.destination_nonDup

/-- The account-memory footprint of the classic transfer summary, including lamport writeback. -/
def transferWrites (src dst : AccountView) (x : Ptr) : Prop :=
  x.toNat < ACC_MEM_LO.toNat ∨ SplTokenSpecs.SplTransferFootprintGen src dst x

private theorem transferFrame {u : SvmState} {src dst : AccountView} {spent : UInt64}
    (room : spent.toNat ≤ s.stackSp.toNat) (sp : u.stackSp = s.stackSp - spent) (slot : u.slot = s.slot)
    (mem : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → ¬ SplTokenSpecs.SplTransferFootprintGen src dst x →
      u.mem x = s.mem x) : SymFrame (transferWrites src dst) s u ∧ MathSpecs.StackStep s u spent.toNat := by
  have hsp : u.stackSp.toNat = s.stackSp.toNat - spent.toNat := by
    rw [sp, u64_sub_toNat_noWrap room]
  have le : u.stackSp.toNat ≤ s.stackSp.toNat := hsp ▸ Nat.sub_le _ _
  refine ⟨⟨fun x hx => mem x ?_ ?_, le, slot⟩, ⟨Nat.le_of_eq hsp.symm, le⟩⟩
  · exact Nat.le_of_not_lt (fun h => hx (Or.inr (Or.inl h)))
  · exact fun h => hx (Or.inr (Or.inr h))

/-- Keep the balance equations, caller privileges, and bounded frame of a classic unsigned transfer. -/
@[svm_symexec_rule]
theorem step_tokenTransferChecked {token src mint dst authority : AccountView}
    {amt : UInt64} {decimals : UInt8} {f : Unit → SolanaM β}
    (policy : CpiPolicyAgave (bytesToPubkey s.callerProgramId) s.cpiHandler)
    (room : MathSpecs.StackRoom s 376) (ctx : TransferContext s token src mint dst authority)
    (run : (CPI.tokenTransferChecked token src mint dst authority amt decimals >>= f) s = .ok r t) :
    ∃ u, CPI.tokenTransferChecked token src mint dst authority amt decimals s = .ok () u ∧
      amt.toNat ≤ (splBalance s src).toNat ∧ (splBalance s dst).toNat + amt.toNat < 2 ^ 64 ∧
      splBalance u src = splBalance s src - amt ∧ splBalance u dst = splBalance s dst + amt ∧
      SplTokenSpecs.accCallerWritable s src = true ∧
      SplTokenSpecs.accCallerWritable s dst = true ∧
      (∃ a ∈ [src, mint, dst, authority], accKey s a = accKey s authority ∧
        SplTokenSpecs.accCallerSigner s a = true) ∧
      SymFrame (transferWrites src dst) s u ∧ MathSpecs.StackStep s u 376 ∧ f () u = .ok r t := by
  obtain ⟨⟨⟩, u, hu, next⟩ := (bind_ok_iff _ _ _ _ _).mp run
  obtain ⟨sp, _, _, slot, debit, credit, source, dest, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    srcWrite, dstWrite, signer, mem, _⟩ :=
    SplTokenSpecs.tokenTransferChecked_general_ok policy rfl room.1 room.2 ctx.tokenLo ctx.tokenEnd
      ctx.tokenId ctx.srcLo ctx.srcEnd ctx.dstLo ctx.dstEnd ctx.mintLo ctx.mintEnd ctx.authorityLo
      ctx.authorityEnd ctx.distinct ctx.disjoint hu
  obtain ⟨frame, stack⟩ := transferFrame (spent := 376) room.1 sp slot mem
  exact ⟨u, hu, debit, credit, source, dest, srcWrite, dstWrite, signer, frame, stack, next⟩

/-- Keep the balance equations, writable privileges, and the PDA derivation if the caller did
    not sign for the authority. -/
@[svm_symexec_rule]
theorem step_tokenTransferCheckedSigned {token src mint dst authority : AccountView}
    {amt : UInt64} {decimals bump : UInt8} {tag : UInt32} {seed : Ptr} {f : Unit → SolanaM β}
    (policy : CpiPolicyAgave (bytesToPubkey s.callerProgramId) s.cpiHandler)
    (room : MathSpecs.StackRoom s 449) (ctx : TransferContext s token src mint dst authority)
    (seedLo : ACC_MEM_LO.toNat ≤ seed.toNat) (seedEnd : seed.toNat + 32 < 2 ^ 64)
    (run : (CPI.tokenTransferCheckedSigned token src mint dst authority amt decimals tag seed bump >>= f) s =
      .ok r t) :
    ∃ u, CPI.tokenTransferCheckedSigned token src mint dst authority amt decimals tag seed bump s = .ok () u ∧
      amt.toNat ≤ (splBalance s src).toNat ∧ (splBalance s dst).toNat + amt.toNat < 2 ^ 64 ∧
      splBalance u src = splBalance s src - amt ∧ splBalance u dst = splBalance s dst + amt ∧
      SplTokenSpecs.accCallerWritable s src = true ∧
      SplTokenSpecs.accCallerWritable s dst = true ∧
      ((∀ a ∈ [src, mint, dst, authority], accKey s a = accKey s authority →
          SplTokenSpecs.accCallerSigner s a = false) →
        pdaDerive (pda3SeedsBytes tag (readPubkey s seed) bump) s.callerProgramId =
          pubkeyToBytes (accKey s authority)) ∧
      SymFrame (transferWrites src dst) s u ∧ MathSpecs.StackStep s u 448 ∧ f () u = .ok r t := by
  obtain ⟨⟨⟩, u, hu, next⟩ := (bind_ok_iff _ _ _ _ _).mp run
  obtain ⟨sp, _, _, slot, debit, credit, source, dest, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    srcWrite, dstWrite, signer, mem, _⟩ :=
    SplTokenSpecs.tokenTransferCheckedSigned_general_ok policy rfl room.1 room.2 ctx.tokenLo ctx.tokenEnd
      ctx.tokenId ctx.srcLo ctx.srcEnd ctx.dstLo ctx.dstEnd ctx.mintLo ctx.mintEnd ctx.authorityLo
      ctx.authorityEnd seedLo seedEnd ctx.distinct ctx.disjoint hu
  obtain ⟨frame, stack⟩ := transferFrame (spent := 448) (Nat.le_trans (by decide : 448 ≤ 449) room.1) sp slot mem
  exact ⟨u, hu, debit, credit, source, dest, srcWrite, dstWrite, signer, frame, stack, next⟩

end Rules

namespace SelfTest

open Lean Elab Tactic in
local elab "check_agave_budget" name:str tac:tacticSeq : tactic => do
  let start ← IO.getNumHeartbeats
  evalTactic tac
  let used := (← IO.getNumHeartbeats) - start
  if used ≥ 10000 * 1000 then
    throwError "{name.getString} used {used / 1000} heartbeats (limit: 10000)"
  logInfo m!"{name.getString}: {used / 1000} heartbeats"

private theorem sixAccountReadback
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c metas signers ix pid 6) (s : SvmState)
    (frame : MemStackOr b.sPre s (dirtyData b (List.finRange 6)))
    (coverage : CommitCoverage b (List.finRange 6)) (writable : ∀ i, WritableSlot b i)
    (dirtyLive : ∀ i ∈ List.finRange 6, (b.acct i).lamports ≠ 0)
    (live : ∀ key, metaIsWritable metas key = true → ∀ a, c.accts key = some a → a.lamports ≠ 0)
    (α : Fin 6 → Type) (codec : ∀ i, TypedStructCodec (α i))
    (fit : ∀ i, (codec i).size.toNat ≤ (b.acct i).data.size) :
    ∀ i, (commitTx c metas signers s).accts (b.key i) = some (postAcct b s i) ∧
      (codec i).readBytes (postAcct b s i).data = (codec i).read s (b.dataPtr i.val) ∧
      (codec i).readBytes (readAccDataBytes s (b.slotPtr i.val)) = (codec i).read s (b.dataPtr i.val) := by
  check_agave_budget "six-account commit readback"
    have post := WireAuto.commit_dirty_and_clean rfl frame (fun i _ => writable i)
      coverage dirtyLive live [] (by simp)
    intro i
    have slot := post.readback i (List.mem_finRange i)
    have len := readAccDataLen_of_dataFrame frame (writable i).1
    exact ⟨slot.lookup, slot.readStruct (codec i) (fit i), readStruct_readAccDataBytes slot len (codec i) (fit i)⟩

private theorem cpiStackBuffer {s beforeCall afterCall : SvmState} {mp ip : Ptr} {a : AccountView}
    {ix infos count seeds groups : UInt64}
    (metaBound : mp.toNat + 16 ≤ STACK_MEM_HI.toNat) (infoBound : ip.toNat + 56 ≤ STACK_MEM_HI.toNat)
    (setup : (do CPI.writeMeta mp a 1 0; CPI.writeAccountInfo ip a) s = .ok () beforeCall)
    (run : sysInvokeSignedC ix infos count seeds groups beforeCall = .ok 0 afterCall)
    {p len : UInt64} (span : SpanValid p len)
    (safe : Avoids p len (SymExec.cpiWriteback beforeCall ix infos count seeds groups)) :
    AccMemUnchanged s afterCall p len := by
  check_agave_budget "CPI stack buffer and writeback"
    have prep : MemStackOr s beforeCall (fun _ => False) := by svm_cpi_close
    have call : MemStackOr beforeCall afterCall (SymExec.cpiWriteback beforeCall ix infos count seeds groups) :=
      by svm_cpi_close
    exact (CpiFrame.prepend prep call).accMemUnchanged span safe

private theorem sdkHandler {a : AccountView} {pid p : Ptr} {s t : SvmState} {out : Bool}
    (run : (do
      LeanSVM.requireSigner a
      LeanSVM.requireWritable a
      checkOwned a pid 8
      let tag ← AccountView.readDataU64 a 0
      SolanaM.require (tag == 2) Err.invalidAccountData
      pubkeyEq p pid) s = .ok out t) :
    s.readU8 (a + ABI.accIsSignerOffset) ≠ 0 ∧ s.readU8 (a + ABI.accIsWritableOffset) ≠ 0 ∧
      accOwner s a = readPubkey s pid ∧ s.readU64 (a + ABI.accDataLenOffset) = 8 ∧
      out = decide (readPubkey s p = readPubkey s pid) ∧ t = s := by
  svm_symexec run
  exact ⟨by assumption, by assumption, by assumption, by assumption, by assumption, by assumption⟩

private theorem splHandler {s t : SvmState} {token src mint dst authority : AccountView}
    (policy : CpiPolicyAgave (bytesToPubkey s.callerProgramId) s.cpiHandler)
    (room : MathSpecs.StackRoom s 376) (ctx : TransferContext s token src mint dst authority)
    (run : (do
      CPI.tokenTransferChecked token src mint dst authority 5 6
      log64 0 0 0 0 0) s = .ok () t) :
    SymFrame (transferWrites src dst) s t ∧
      (∃ a ∈ [src, mint, dst, authority], accKey s a = accKey s authority ∧
        SplTokenSpecs.accCallerSigner s a = true) := by
  svm_symexec run
  exact ⟨by svm_frame_close, ⟨_, by assumption, by assumption, by assumption⟩⟩

private theorem signedHandler {s t : SvmState} {token src mint dst authority : AccountView}
    {tag : UInt32} {seed : Ptr} {bump : UInt8}
    (policy : CpiPolicyAgave (bytesToPubkey s.callerProgramId) s.cpiHandler)
    (room : MathSpecs.StackRoom s 449) (ctx : TransferContext s token src mint dst authority)
    (seedLo : ACC_MEM_LO.toNat ≤ seed.toNat) (seedEnd : seed.toNat + 32 < 2 ^ 64)
    (run : CPI.tokenTransferCheckedSigned token src mint dst authority 5 6 tag seed bump s = .ok () t) :
    splBalance t dst = splBalance s dst + 5 ∧
      ((∀ a ∈ [src, mint, dst, authority], accKey s a = accKey s authority →
          SplTokenSpecs.accCallerSigner s a = false) →
        pdaDerive (pda3SeedsBytes tag (readPubkey s seed) bump) s.callerProgramId =
          pubkeyToBytes (accKey s authority)) := by
  svm_symexec run
  exact ⟨by assumption, by assumption⟩

private theorem closeAccountFrame {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {s : SvmState} {W : Ptr → Prop} {dirty : Pubkey → Prop}
    (bounds : AgaveTxBounds c metas signers ix)
    (frame : MemStackOr (serializeTx c metas signers ix pid) s W)
    (avoids : SlotsAvoid c metas signers dirty W)
    (live : ∀ k a, ¬ dirty k → c.accts k = some a → metaIsWritable metas k = true →
      ∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = k →
        ((txAccSpecs c metas signers)[j]'(txAccSpecs_length c metas signers ▸ hj)).isDup = false →
        s.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accLamportsOffset) ≠ 0) :
    AccountFrame c (commitTx c metas signers s) dirty := by
  svm_agave_close

private abbrev key (v : UInt64) : Pubkey := ⟨v, 0, 0, 0⟩
private abbrev pid := key 7
private abbrev metas : List TxAccMeta := [⟨key 1, true⟩]
private abbrev ix := ByteArray.empty

private def handler (input : Ptr) : SolanaM Unit :=
  rawStoreU8 (AccountView.dataPtr (Input.firstAccount input)) 7

private def stateAfter (c : Chain) : SvmState :=
  (serializeTx c metas [] ix pid).writeU8
    (AccountView.dataPtr (Input.firstAccount ACC_MEM_LO)) 7

private def next (c : Chain) : Chain := commitTx c metas [] (stateAfter c)

private abbrev Trace :=
  TxForward.FramedAgaveTrace pid handler (fun _ => False) (fun _ => False) (fun _ => False)
    (fun _ => False) (fun _ => True) (· ≠ key 1)

private def genesis : Chain where
  accts k := if k = key 1 then some { emptyChainAcct (key 1) with lamports := 1, data := ⟨#[0]⟩ } else none
  keysConsistent := by
    intro k a h
    split at h
    · rename_i eq
      cases h
      exact eq.symm
    · cases h

private abbrev OneByte (c : Chain) : Prop :=
  (c.acctOrEmpty (key 1)).data.size = 1 ∧ (c.acctOrEmpty (key 1)).lamports ≠ 0

private theorem transaction {c : Chain} (size : OneByte c) : Trace c (next c) ∧ OneByte (next c) := by
  let b : TxSlotBundle c metas [] ix pid 1 := TxBuilderAuto.mkBundle
    (by decide) (by decide) (by decide) (by
      intro m hm
      obtain rfl := List.mem_singleton.mp hm
      change (c.acctOrEmpty (key 1)).data.size ≤ MAX_PERMITTED_DATA_LENGTH
      rw [size.1]
      decide)
  let d : DirtySlotSet b :=
    ⟨List.finRange 1, fun i _ => by
      have : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
      subst i
      exact ⟨rfl, rfl⟩,
      WireAuto.commitCoverage_of_slots (by decide) (fun i => Or.inr (Or.inr (List.mem_finRange i)))⟩
  have hFrame : MemStackOr b.sPre (stateAfter c) (dirtyData b d.slots) := by
    intro x hx
    apply SymExec.mem_writeU8_of_not_wspan _ _
    intro h
    apply hx
    right
    have hp : AccountView.dataPtr (Input.firstAccount ACC_MEM_LO) = b.dataPtr 0 :=
      congrArg AccountView.dataPtr b.firstAcc_eq
    have hsize : (b.acct 0).data.size = 1 := size.1
    have hv := (b.slot_spanValid (i := (0 : Fin 1)) rfl).1.2
    rw [hsize] at hv
    have noWrap : (b.dataPtr 0).toNat + 1 ≤ 2 ^ 64 := Nat.le_of_lt hv
    rw [hp, SymExec.WSpan.iff_inSpanNat noWrap] at h
    refine ⟨0, List.mem_map_of_mem (List.mem_finRange 0), rfl, h.1, ?_⟩
    change x.toNat < (b.dataPtr 0).toNat + ((b.acct 0).data.size + ABI.maxPermittedDataIncrease.toNat)
    rw [hsize]
    exact Nat.lt_of_lt_of_le h.2 (by omega)
  have step := TxCommitFrame.AgaveConstructiveStep.target_of_ok (prog := handler) b
    (isOffCurve := fun _ => False) (isProgPda := fun _ => False) (allowedSigners := fun _ => False)
    (allowedInboundPdas := fun _ => False) (matcherIxGuard := fun _ => True) (by simp)
    (show handler ACC_MEM_LO b.sPre = .ok () (stateAfter c) from rfl)
  have clean (k : Pubkey) (hk : k ≠ key 1) : k ∉ dirtyKeys b d.slots := by
    change k ∉ [key 1]
    simpa using hk
  have hDirtyLive : ∀ i ∈ d.slots, (b.acct i).lamports ≠ 0 := by
    intro i _
    have : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
    subst i
    exact size.2
  have hLive : ∀ k, metaIsWritable metas k = true → ∀ a, c.accts k = some a → a.lamports ≠ 0 := by
    intro k hw a ha
    have hk : k = key 1 := by
      simp only [metaIsWritable, metas, List.any_cons, List.any_nil, Bool.or_false,
        Bool.and_true, beq_iff_eq] at hw
      exact hw.symm
    rw [hk] at ha
    have hL := size.2
    simpa [Chain.acctOrEmpty, ha] using hL
  have post := d.commit rfl hFrame hDirtyLive hLive [] (by simp)
  have slot := post.readback 0 (List.mem_finRange 0)
  have start : Trace c c := TxForward.FramedAgaveTrace.refl c
  exact ⟨by svm_agave_step, slot.data_size_eq.trans size.1,
    (post.lamports_all (key 1)).symm ▸ size.2⟩

private theorem tenTransactions : Trace genesis (next (next (next (next (next
    (next (next (next (next (next genesis)))))))))) := by
  check_agave_budget "ten Agave transactions"
    obtain ⟨t₁, s₁⟩ := transaction (show OneByte genesis from ⟨rfl, by decide⟩)
    obtain ⟨t₂, s₂⟩ := transaction s₁
    obtain ⟨t₃, s₃⟩ := transaction s₂
    obtain ⟨t₄, s₄⟩ := transaction s₃
    obtain ⟨t₅, s₅⟩ := transaction s₄
    obtain ⟨t₆, s₆⟩ := transaction s₅
    obtain ⟨t₇, s₇⟩ := transaction s₆
    obtain ⟨t₈, s₈⟩ := transaction s₇
    obtain ⟨t₉, s₉⟩ := transaction s₈
    obtain ⟨t₁₀, _⟩ := transaction s₉
    svm_agave_step [t₁, t₂, t₃, t₄, t₅, t₆, t₇, t₈, t₉, t₁₀]

end SelfTest

#eval Hygiene.auditNamespace "LeanSVM.Verify.AgaveAuto."

end LeanSVM.Verify.AgaveAuto
