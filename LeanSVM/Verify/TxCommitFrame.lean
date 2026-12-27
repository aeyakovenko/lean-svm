import LeanSVM.Verify.TxCommitFrameCore
import LeanSVM.Verify.TypedProgramCore
import LeanSVM.Verify.TypedCpi

namespace LeanSVM.Verify.TxCommitFrame

open LeanSVM

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {progId : Pubkey} {n : Nat}
  {b : TxSlotBundle c metas signers ix progId n} {dirty : List (Fin n)}
  {sPost : SvmState} {i : Fin n}

/-- The five serialized account arguments of a classic SPL Token `TransferChecked`.
    The debit and credit use distinct canonical slots. -/
structure TransferSlots (b : TxSlotBundle c metas signers ix progId n) where
  token : Fin n
  source : Fin n
  mint : Fin n
  destination : Fin n
  authority : Fin n
  token_nonDup : b.nonDup token = true
  source_nonDup : b.nonDup source = true
  mint_nonDup : b.nonDup mint = true
  destination_nonDup : b.nonDup destination = true
  authority_nonDup : b.nonDup authority = true
  source_ne_destination : source ≠ destination
  token_key : b.key token = splTokenProgId

/-- Account-database result of one `TransferChecked` surrounded by writes to core data.
    Native transfers can change the two token accounts' lamports. -/
structure TransferFrame (b : TxSlotBundle c metas signers ix progId n)
    (dirty : List (Fin n)) (sPost : SvmState) (slots : TransferSlots b) (amount : UInt64) :
    Prop extends Frame b (slots.source :: slots.destination :: dirty) sPost where
  debit_le : amount.toNat ≤ (b.acct slots.source).splAmount.toNat
  credit_fits : (b.acct slots.destination).splAmount.toNat + amount.toNat < 2 ^ 64
  source_amount : ((commitTx c metas signers sPost).acctOrEmpty (b.key slots.source)).splAmount =
    (b.acct slots.source).splAmount - amount
  destination_amount :
    ((commitTx c metas signers sPost).acctOrEmpty (b.key slots.destination)).splAmount =
      (b.acct slots.destination).splAmount + amount
  lamports_unchanged : ∀ key, key ≠ b.key slots.source → key ≠ b.key slots.destination →
    ((commitTx c metas signers sPost).acctOrEmpty key).lamports = (c.acctOrEmpty key).lamports

private theorem token_fields_in_full_slot (hnd : b.nonDup i = true) {x : Ptr}
    (hx : inSpan (b.dataPtr i.val + 64) 65 x ∨
      inSpan (b.slotPtr i.val + ABI.accLamportsOffset) 8 x) :
    inSlotFull (b.slotPtr i.val) (b.acct i).data.size x := by
  have hInfo := (b.slot_info hnd).2.1
  have hPadding : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hData : (b.dataPtr i.val).toNat = (b.slotPtr i.val).toNat + 88 :=
    dataPtr_toNat_of_lt (by omega)
  have h64 : (64 : UInt64).toNat = 64 := rfl
  have h65 : (65 : UInt64).toNat = 65 := rfl
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  unfold inSlotFull inSpanNat
  rcases hx with hx | hx
  · unfold inSpan at hx
    rw [u64_add_toNat_noWrap (by omega), hData, h64, h65] at hx
    omega
  · unfold inSpan at hx
    rw [u64_add_toNat_noWrap (by omega), h72, h8] at hx
    omega

/-- Enclose the general SPL footprint, including native lamports, in the two canonical slots. -/
theorem transfer_slotFrame {source destination : Fin n}
    (src : b.nonDup source = true) (dst : b.nonDup destination = true) {sMid sAfter : SvmState}
    (hCpi : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ SplTokenSpecs.SplTransferFootprintGen
        (b.slotPtr source.val) (b.slotPtr destination.val) x →
      sAfter.mem x = sMid.mem x) :
    ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ b.inDirtySlots ([source, destination].map Fin.val) x →
      sAfter.mem x = sMid.mem x := by
  intro x hLo hOut
  apply hCpi x hLo
  have hSrc := fun h => hOut ⟨source, by simp, src,
    token_fields_in_full_slot src h⟩
  have hDst := fun h => hOut ⟨destination, by simp, dst,
    token_fields_in_full_slot dst h⟩
  rintro (h | h | h | h)
  · exact hSrc (Or.inl h)
  · change inSpan (b.dataPtr destination.val + 64) 8 x at h
    apply hDst (Or.inl ⟨h.1, ?_⟩)
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h65 : (65 : UInt64).toNat = 65 := rfl
    have := h.2
    omega
  · exact hSrc (Or.inr h)
  · exact hDst (Or.inr h)

theorem transfer_geometry (slots : TransferSlots b) {sMid : SvmState}
    (hPre : MemStackOr b.sPre sMid (dirtyData b dirty)) :
    let tok := b.slotPtr slots.token.val
    let src := b.slotPtr slots.source.val
    let dst := b.slotPtr slots.destination.val
    let mint := b.slotPtr slots.mint.val
    let auth := b.slotPtr slots.authority.val
    ACC_MEM_LO.toNat ≤ tok.toNat ∧ tok.toNat + 88 < 2 ^ 64 ∧ accKey sMid tok = splTokenProgId ∧
    ACC_MEM_LO.toNat ≤ src.toNat ∧
      src.toNat + 88 + (sMid.readU64 (src + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64 ∧
    ACC_MEM_LO.toNat ≤ dst.toNat ∧
      dst.toNat + 88 + (sMid.readU64 (dst + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64 ∧
    ACC_MEM_LO.toNat ≤ mint.toNat ∧ mint.toNat + 170 < 2 ^ 64 ∧
    ACC_MEM_LO.toNat ≤ auth.toNat ∧ auth.toNat + 88 < 2 ^ 64 ∧
    accKey sMid src ≠ accKey sMid dst ∧ spansDisjoint src 253 dst 253 := by
  have hTok := b.slot_info slots.token_nonDup
  have hMint := b.slot_info slots.mint_nonDup
  have hAuth := b.slot_info slots.authority_nonDup
  have hPadding : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hInfo := fun j hnd => b.slot_hdr_info_of_unchanged (i := j) hnd
    (b.hdr_unchanged_of_inDirtyDataSlots hPre hnd)
  obtain ⟨hSrcKey, _, hSrcLen, hSrcLo, _⟩ := hInfo slots.source slots.source_nonDup
  obtain ⟨hDstKey, _, hDstLen, hDstLo, _⟩ := hInfo slots.destination slots.destination_nonDup
  have hSrc := (b.slot_info slots.source_nonDup).2.1
  have hDst := (b.slot_info slots.destination_nonDup).2.1
  refine ⟨hTok.1, by have := hTok.2.1; omega,
    (hInfo slots.token slots.token_nonDup).1.trans slots.token_key,
    hSrcLo, ?_, hDstLo, ?_, hMint.1, by have := hMint.2.1; omega,
    hAuth.1, by have := hAuth.2.1; omega, ?_, ?_⟩
  · rw [hSrcLen, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (slot_size_lt b _)]
    omega
  · rw [hDstLen, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (slot_size_lt b _)]
    omega
  · rw [hSrcKey, hDstKey]
    exact b.key_ne slots.source_ne_destination slots.source_nonDup slots.destination_nonDup
  · have h253 : (253 : UInt64).toNat = 253 := rfl
    unfold spansDisjoint
    rw [h253]
    rcases slotDisjoint slots.source_ne_destination slots.source_nonDup slots.destination_nonDup with
      h | h
    · left; omega
    · right; omega

private theorem transfer_readback (hnd : b.nonDup i = true) (hClean : i ∉ dirty)
    {sMid sAfter : SvmState}
    (hPriv : sMid.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (hPre : MemStackOr b.sPre sMid (dirtyData b dirty))
    (hTail : MemStackOr sAfter sPost (dirtyData b dirty))
    (hWritable : SplTokenSpecs.accCallerWritable sMid (b.slotPtr i.val) = true)
    (hLamNz : sAfter.readU64 (b.slotPtr i.val + ABI.accLamportsOffset) ≠ 0)
    (hOwnerMid : accOwner sMid (b.slotPtr i.val) = splTokenProgId)
    (hOwnerAfter : accOwner sAfter (b.slotPtr i.val) = splTokenProgId)
    (hLenMid : sMid.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = 165)
    (hLenAfter : sAfter.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = 165) :
    SlotReadback b sPost i ∧
    splBalance sMid (b.slotPtr i.val) = (b.acct i).splAmount ∧
    ((commitTx c metas signers sPost).acctOrEmpty (b.key i)).splAmount =
      splBalance sAfter (b.slotPtr i.val) := by
  have hv := header_span b hnd
  have hHead := b.hdr_unchanged_of_inDirtyDataSlots hPre hnd
  have hHeadTail := hTail.accMemUnchanged hv (fun _ hx => header_not_dirtyData hnd hx)
  have hInfo := b.slot_hdr_info_of_unchanged hnd hHead
  have hW : metaIsWritable metas (b.key i) = true :=
    (SplTokenSpecs.accCallerWritable_iff_metaIsWritable c metas signers ix progId b.hB hPriv
      (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i hnd)).mp hWritable
  have hOwner : accOwner sPost (b.slotPtr i.val) = (b.acct i).owner := by
    have hEq := hHeadTail.readPubkey (off := ABI.accOwnerOffset) hv (by decide)
    change accOwner sAfter (b.slotPtr i.val) = accOwner sPost (b.slotPtr i.val) at hEq
    rw [← hEq, hOwnerAfter, ← hOwnerMid]
    exact hInfo.2.1
  have hSize : (b.acct i).data.size = 165 := by
    have h := congrArg UInt64.toNat (hInfo.2.2.1.symm.trans hLenMid)
    rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (slot_size_lt b i)] at h
  have hLen : (sPost.readU64 (b.slotPtr i.val + ABI.accDataLenOffset)).toNat = (b.acct i).data.size := by
    rw [← hHeadTail.readU64 (off := ABI.accDataLenOffset) hv (by decide), hLenAfter, hSize]
    rfl
  have hLamPost : sPost.readU64 (b.slotPtr i.val + ABI.accLamportsOffset) ≠ 0 := by
    rwa [← hHeadTail.readU64 (off := ABI.accLamportsOffset) hv (by decide)]
  have hRead := readback_of_fields ⟨hnd, hW⟩ hLamPost hOwner hLen
  have cleanData := fun {s t} (h : MemStackOr s t (dirtyData b dirty)) =>
    (b.slot_unchanged_of_memStackOr (h.weaken (fun _ => b.inDirtyDataSlots_sub_inDirtySlots))
      hnd (fun hMem => hClean (by
        obtain ⟨j, hj, he⟩ := List.mem_map.mp hMem
        have hEq : j = i := Fin.ext he
        exact hEq ▸ hj))).2
  have hvData := (b.slot_spanValid hnd).1
  have hFits : SPL_TOKEN_AMOUNT_OFF.toNat + 8 ≤ (UInt64.ofNat (b.acct i).data.size).toNat := by
    rw [hSize]; decide
  have hMemPre := (cleanData hPre).readU64 hvData hFits
  have hMemTail := (cleanData hTail).readU64 hvData hFits
  refine ⟨hRead, ?_, ?_⟩
  · unfold splBalance ChainAcct.splAmount
    change sMid.readU64 (b.dataPtr i.val + 64) = _
    rw [← hMemPre]
    exact serializeTx_slot_readU64 c metas signers ix progId b.hB
      (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i hnd) 64 (by change 72 ≤ (b.acct i).data.size; omega)
  · unfold splBalance ChainAcct.splAmount
    rw [hRead.data_eq, byteArrayReadU64_readByteArray _ _ _ _ (by omega) (by
      have := hRead.span_valid.2; omega)]
    exact hMemTail.symm

private theorem transfer_commit (slots : TransferSlots b) {sMid sAfter : SvmState} {amount : UInt64}
    (hw : ∀ j ∈ dirty, WritableSlot b j)
    (hAbsent : CoversAbsentWritable b (slots.source :: slots.destination :: dirty))
    (hDirtyLive : ∀ j ∈ dirty, (b.acct j).lamports ≠ 0)
    (hLive : ∀ key, metaIsWritable metas key = true → ∀ a, c.accts key = some a → a.lamports ≠ 0)
    (hCleanSrc : slots.source ∉ dirty) (hCleanDst : slots.destination ∉ dirty)
    (hPre : MemStackOr b.sPre sMid (dirtyData b dirty))
    (hTail : MemStackOr sAfter sPost (dirtyData b dirty))
    (hCpi : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ SplTokenSpecs.SplTransferFootprintGen
        (b.slotPtr slots.source.val) (b.slotPtr slots.destination.val) x →
      sAfter.mem x = sMid.mem x)
    (hSource : SlotReadback b sPost slots.source ∧
      splBalance sMid (b.slotPtr slots.source.val) = (b.acct slots.source).splAmount ∧
      ((commitTx c metas signers sPost).acctOrEmpty (b.key slots.source)).splAmount =
        splBalance sAfter (b.slotPtr slots.source.val))
    (hDest : SlotReadback b sPost slots.destination ∧
      splBalance sMid (b.slotPtr slots.destination.val) = (b.acct slots.destination).splAmount ∧
      ((commitTx c metas signers sPost).acctOrEmpty (b.key slots.destination)).splAmount =
        splBalance sAfter (b.slotPtr slots.destination.val))
    (hDebit : amount.toNat ≤ (splBalance sMid (b.slotPtr slots.source.val)).toNat)
    (hCredit : (splBalance sMid (b.slotPtr slots.destination.val)).toNat + amount.toNat < 2 ^ 64)
    (hSrcAmount : splBalance sAfter (b.slotPtr slots.source.val) =
      splBalance sMid (b.slotPtr slots.source.val) - amount)
    (hDstAmount : splBalance sAfter (b.slotPtr slots.destination.val) =
      splBalance sMid (b.slotPtr slots.destination.val) + amount) :
    TransferFrame b dirty sPost slots amount := by
  have hCpiSlots := transfer_slotFrame slots.source_nonDup slots.destination_nonDup hCpi
  have coreRead : ∀ j ∈ dirty, SlotReadback b sPost j ∧
      ((commitTx c metas signers sPost).acctOrEmpty (b.key j)).lamports = (b.acct j).lamports := by
    intro j hj
    have hnd := (hw j hj).1
    have hi := b.slot_info hnd
    have hHeaderCpi : AccMemUnchanged sMid sAfter (b.slotPtr j.val) 88 := by
      intro x hx
      have h88 : (88 : UInt64).toNat = 88 := rfl
      have hxFull : inSlotFull (b.slotPtr j.val) (b.acct j).data.size x := by
        unfold inSlotFull inSpanNat inSpan at *
        omega
      refine (hCpiSlots x (Nat.le_trans hi.1 hx.1) ?_).symm
      rintro ⟨k, hk, hKnd, hIn⟩
      have hNe : k.val ≠ j.val := by
        intro he
        have he' : k = j := Fin.ext he
        subst k
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hk
        exact hk.elim (fun h => hCleanSrc ((Fin.ext h) ▸ hj))
          (fun h => hCleanDst ((Fin.ext h) ▸ hj))
      exact inSlotFull_disjoint_of_ne c metas signers ix progId b.hB
        (Nat.lt_of_lt_of_le k.isLt b.hLen) (Nat.lt_of_lt_of_le j.isLt b.hLen) hNe
        (b.hNonDup k hKnd) (b.hNonDup j hnd) hxFull hIn
    exact readback_of_header (hw j hj) (hDirtyLive j hj)
      ((b.hdr_unchanged_of_inDirtyDataSlots hPre hnd).trans
        (hHeaderCpi.trans (hTail.accMemUnchanged (header_span b hnd)
          (fun _ hx => header_not_dirtyData hnd hx))))
  have frame : Frame b (slots.source :: slots.destination :: dirty) sPost := by
    constructor
    · intro key hClean
      refine accts_unchanged_of_slotFrame ?_ hAbsent hClean (hLive key)
      intro x hLo hx
      have hAcc : ¬ x.toNat < STACK_MEM_HI.toNat :=
        Nat.not_lt.mpr (Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat) hLo)
      have hData : ¬ dirtyData b dirty x := by
        intro h
        obtain ⟨j, hj, hnd, hIn⟩ := b.inDirtyDataSlots_sub_inDirtySlots h
        exact hx ⟨j, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj), hnd, hIn⟩
      have hCpiOut : ¬ b.inDirtySlots ([slots.source, slots.destination].map Fin.val) x := by
        rintro ⟨j, hj, hnd, hIn⟩
        exact hx ⟨j, by simpa only [List.map_cons, List.map_nil, List.cons_append, List.nil_append] using
          List.mem_append_left (dirty.map Fin.val) hj, hnd, hIn⟩
      exact (hTail x (fun h => h.elim hAcc hData)).trans
        ((hCpiSlots x hLo hCpiOut).trans (hPre x (fun h => h.elim hAcc hData)))
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hSource.1
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hDest.1
      · exact (coreRead j hj).1
  refine ⟨frame, by simpa only [hSource.2.1] using hDebit,
    by simpa only [hDest.2.1] using hCredit, ?_, ?_, ?_⟩
  · rw [hSource.2.2, hSrcAmount, hSource.2.1]
  · rw [hDest.2.2, hDstAmount, hDest.2.1]
  · intro key hSrc hDst
    by_cases hMem : key ∈ dirtyKeys b dirty
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hMem
      exact (coreRead j hj).2
    · apply congrArg ChainAcct.lamports (frame.acct_unchanged _)
      simpa only [dirtyKeys, List.map_cons, List.mem_cons, not_or] using ⟨hSrc, hDst, hMem⟩

theorem transfer_slot_key_eq_authority (slots : TransferSlots b)
    {sMid : SvmState} (hPrefix : MemStackOr b.sPre sMid (dirtyData b dirty))
    {a : AccountView}
    (hMem : a ∈ [b.slotPtr slots.source.val, b.slotPtr slots.mint.val,
      b.slotPtr slots.destination.val, b.slotPtr slots.authority.val])
    (hKeyEq : accKey sMid a = accKey sMid (b.slotPtr slots.authority.val)) :
    a = b.slotPtr slots.authority.val := by
  have hAuth := b.slot_hdr_info_of_unchanged slots.authority_nonDup
    (b.hdr_unchanged_of_inDirtyDataSlots hPrefix slots.authority_nonDup)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl
  · have hSrc := b.slot_hdr_info_of_unchanged slots.source_nonDup
      (b.hdr_unchanged_of_inDirtyDataSlots hPrefix slots.source_nonDup)
    have hIdx : slots.source = slots.authority := Classical.byContradiction fun hNe => by
      rw [hSrc.1, hAuth.1] at hKeyEq
      exact b.key_ne hNe slots.source_nonDup slots.authority_nonDup hKeyEq
    rw [hIdx]
  · have hMint := b.slot_hdr_info_of_unchanged slots.mint_nonDup
      (b.hdr_unchanged_of_inDirtyDataSlots hPrefix slots.mint_nonDup)
    have hIdx : slots.mint = slots.authority := Classical.byContradiction fun hNe => by
      rw [hMint.1, hAuth.1] at hKeyEq
      exact b.key_ne hNe slots.mint_nonDup slots.authority_nonDup hKeyEq
    rw [hIdx]
  · have hDst := b.slot_hdr_info_of_unchanged slots.destination_nonDup
      (b.hdr_unchanged_of_inDirtyDataSlots hPrefix slots.destination_nonDup)
    have hIdx : slots.destination = slots.authority := Classical.byContradiction fun hNe => by
      rw [hDst.1, hAuth.1] at hKeyEq
      exact b.key_ne hNe slots.destination_nonDup slots.authority_nonDup hKeyEq
    rw [hIdx]
  · rfl

/-- Lift a real successful `CPI.tokenTransferChecked` between two handler phases.
    The phases can write stack and dirty core data. The policy supplies the SPL
    semantics, including delegated and native transfers. -/
theorem splTransfer_of_memStackOr (slots : TransferSlots b)
    {sPre sMid sAfter : SvmState} {hCpi : VerifyCpiHandler}
    {amount : UInt64} {decimals : UInt8}
    (hPol : CpiPolicyAgave progId hCpi) (hHandler : sMid.cpiHandler = hCpi)
    (hPriv : sMid.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (hPre : sPre.mem = b.sPre.mem)
    (hPrefix : MemStackOr sPre sMid (dirtyData b dirty))
    (hTail : MemStackOr sAfter sPost (dirtyData b dirty))
    (hw : ∀ j ∈ dirty, WritableSlot b j)
    (hAbsent : CoversAbsentWritable b (slots.source :: slots.destination :: dirty))
    (hDirtyLive : ∀ j ∈ dirty, (b.acct j).lamports ≠ 0)
    (hLive : ∀ key, metaIsWritable metas key = true → ∀ a, c.accts key = some a → a.lamports ≠ 0)
    (hSrcLam : sAfter.readU64 (b.slotPtr slots.source.val + ABI.accLamportsOffset) ≠ 0)
    (hDstLam : sAfter.readU64 (b.slotPtr slots.destination.val + ABI.accLamportsOffset) ≠ 0)
    (hCleanSrc : slots.source ∉ dirty) (hCleanDst : slots.destination ∉ dirty)
    (hRoom : 376 ≤ sMid.stackSp.toNat) (hStack : sMid.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hRun : CPI.tokenTransferChecked (b.slotPtr slots.token.val) (b.slotPtr slots.source.val)
      (b.slotPtr slots.mint.val) (b.slotPtr slots.destination.val)
      (b.slotPtr slots.authority.val) amount decimals sMid = .ok () sAfter) :
    TransferFrame b dirty sPost slots amount ∧ b.key slots.authority ∈ signers := by
  have hPrefix := dirtyData_from_serialized hPre hPrefix
  obtain ⟨tokLo, tokNW, tokId, srcLo, srcNW, dstLo, dstNW, mintLo, mintNW, authLo, authNW,
    distinct, disjoint⟩ := transfer_geometry slots hPrefix
  obtain ⟨_, _, _, _, debit, credit, srcAmount, dstAmount, srcOwnerAfter, dstOwnerAfter,
    srcLenAfter, dstLenAfter, _, _, _, _, _, _, _, _, _, _, _, _, srcWritable, dstWritable,
    signed, frame, _, srcOwnerMid, dstOwnerMid, srcLenMid, dstLenMid, _, _⟩ :=
    SplTokenSpecs.tokenTransferChecked_general_ok hPol hHandler hRoom hStack tokLo tokNW tokId
      srcLo srcNW dstLo dstNW mintLo mintNW authLo authNW distinct disjoint hRun
  refine ⟨transfer_commit slots hw hAbsent hDirtyLive hLive hCleanSrc hCleanDst hPrefix hTail frame
    (transfer_readback slots.source_nonDup hCleanSrc hPriv hPrefix hTail srcWritable hSrcLam
      srcOwnerMid srcOwnerAfter srcLenMid srcLenAfter)
    (transfer_readback slots.destination_nonDup hCleanDst hPriv hPrefix hTail dstWritable hDstLam
      dstOwnerMid dstOwnerAfter dstLenMid dstLenAfter)
    debit credit srcAmount dstAmount, ?_⟩
  rcases signed with ⟨a, hMem, hKeyEq, hSigA⟩
  rw [transfer_slot_key_eq_authority slots hPrefix hMem hKeyEq] at hSigA
  exact (SplTokenSpecs.accCallerSigner_iff_mem_signers c metas signers ix progId b.hB hPriv
    (Nat.lt_of_lt_of_le slots.authority.isLt b.hLen)
    (b.hNonDup slots.authority slots.authority_nonDup)).mp hSigA


/-- Lift a whole handler's successful run using its phase spec. The first and last
    phases can supply their frames via `MemStackOr.of_writesWithin`. -/
theorem handler_lift_splTransfer (slots : TransferSlots b)
    {handler : SolanaM Unit} {sPre : SvmState} {hCpi : VerifyCpiHandler}
    {amount : UInt64} {decimals : UInt8}
    (hPol : CpiPolicyAgave progId hCpi) (hPre : sPre.mem = b.sPre.mem)
    (spec : ∀ final, handler sPre = .ok () final →
      ∃ mid after, CPI.tokenTransferChecked (b.slotPtr slots.token.val) (b.slotPtr slots.source.val)
        (b.slotPtr slots.mint.val) (b.slotPtr slots.destination.val)
        (b.slotPtr slots.authority.val) amount decimals mid = .ok () after ∧
      mid.cpiHandler = hCpi ∧ mid.callerSlotPrivileges = b.sPre.callerSlotPrivileges ∧
      376 ≤ mid.stackSp.toNat ∧ mid.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
      after.readU64 (b.slotPtr slots.source.val + ABI.accLamportsOffset) ≠ 0 ∧
      after.readU64 (b.slotPtr slots.destination.val + ABI.accLamportsOffset) ≠ 0 ∧
      MemStackOr sPre mid (dirtyData b dirty) ∧ MemStackOr after final (dirtyData b dirty))
    (hRun : handler sPre = .ok () sPost)
    (hw : ∀ j ∈ dirty, WritableSlot b j)
    (hAbsent : CoversAbsentWritable b (slots.source :: slots.destination :: dirty))
    (hDirtyLive : ∀ j ∈ dirty, (b.acct j).lamports ≠ 0)
    (hLive : ∀ key, metaIsWritable metas key = true → ∀ a, c.accts key = some a → a.lamports ≠ 0)
    (hCleanSrc : slots.source ∉ dirty) (hCleanDst : slots.destination ∉ dirty) :
    TransferFrame b dirty sPost slots amount ∧ b.key slots.authority ∈ signers := by
  obtain ⟨mid, after, hCpi, hHandler, hPriv, hRoom, hStack, hSrcLam, hDstLam, hPrefix, hTail⟩ :=
    spec sPost hRun
  exact splTransfer_of_memStackOr slots hPol hHandler hPriv hPre hPrefix hTail hw hAbsent
    hDirtyLive hLive hSrcLam hDstLam hCleanSrc hCleanDst hRoom hStack hCpi

/-- The PDA-signed transfer uses the same commit frame and connects the unsigned
    authority slot to the seeds read by the CPI. -/
theorem splTransferSigned_of_memStackOr (slots : TransferSlots b)
    {sPre sMid sAfter : SvmState} {hCpi : VerifyCpiHandler}
    {amount : UInt64} {decimals : UInt8} {tag : UInt32} {seed : Ptr} {bump : UInt8}
    (hPol : CpiPolicyAgave progId hCpi) (hHandler : sMid.cpiHandler = hCpi)
    (hPriv : sMid.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (hPre : sPre.mem = b.sPre.mem)
    (hPrefix : MemStackOr sPre sMid (dirtyData b dirty))
    (hTail : MemStackOr sAfter sPost (dirtyData b dirty))
    (hw : ∀ j ∈ dirty, WritableSlot b j)
    (hAbsent : CoversAbsentWritable b (slots.source :: slots.destination :: dirty))
    (hDirtyLive : ∀ j ∈ dirty, (b.acct j).lamports ≠ 0)
    (hLive : ∀ key, metaIsWritable metas key = true → ∀ a, c.accts key = some a → a.lamports ≠ 0)
    (hSrcLam : sAfter.readU64 (b.slotPtr slots.source.val + ABI.accLamportsOffset) ≠ 0)
    (hDstLam : sAfter.readU64 (b.slotPtr slots.destination.val + ABI.accLamportsOffset) ≠ 0)
    (hCleanSrc : slots.source ∉ dirty) (hCleanDst : slots.destination ∉ dirty)
    (hRoom : 449 ≤ sMid.stackSp.toNat) (hStack : sMid.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSeedLo : ACC_MEM_LO.toNat ≤ seed.toNat) (hSeedNW : seed.toNat + 32 < 2 ^ 64)
    (hRun : CPI.tokenTransferCheckedSigned (b.slotPtr slots.token.val) (b.slotPtr slots.source.val)
      (b.slotPtr slots.mint.val) (b.slotPtr slots.destination.val)
      (b.slotPtr slots.authority.val) amount decimals tag seed bump sMid = .ok () sAfter) :
    TransferFrame b dirty sPost slots amount ∧
    (b.key slots.authority ∉ signers →
      pdaDerive (pda3SeedsBytes tag (readPubkey sMid seed) bump) sMid.callerProgramId =
        pubkeyToBytes (b.key slots.authority)) := by
  have hPrefix := dirtyData_from_serialized hPre hPrefix
  obtain ⟨tokLo, tokNW, tokId, srcLo, srcNW, dstLo, dstNW, mintLo, mintNW, authLo, authNW,
    distinct, disjoint⟩ := transfer_geometry slots hPrefix
  obtain ⟨_, _, _, _, debit, credit, srcAmount, dstAmount, srcOwnerAfter, dstOwnerAfter,
    srcLenAfter, dstLenAfter, _, _, _, _, _, _, _, _, _, _, _, _, srcWritable, dstWritable,
    signed, frame, _, srcOwnerMid, dstOwnerMid, srcLenMid, dstLenMid, _, _⟩ :=
    SplTokenSpecs.tokenTransferCheckedSigned_general_ok hPol hHandler hRoom hStack tokLo tokNW tokId
      srcLo srcNW dstLo dstNW mintLo mintNW authLo authNW hSeedLo hSeedNW distinct disjoint hRun
  refine ⟨transfer_commit slots hw hAbsent hDirtyLive hLive hCleanSrc hCleanDst hPrefix hTail frame
    (transfer_readback slots.source_nonDup hCleanSrc hPriv hPrefix hTail srcWritable hSrcLam
      srcOwnerMid srcOwnerAfter srcLenMid srcLenAfter)
    (transfer_readback slots.destination_nonDup hCleanDst hPriv hPrefix hTail dstWritable hDstLam
      dstOwnerMid dstOwnerAfter dstLenMid dstLenAfter)
    debit credit srcAmount dstAmount, fun hNotSign => ?_⟩
  have hnd := slots.authority_nonDup
  have hHeader := b.hdr_unchanged_of_inDirtyDataSlots hPrefix hnd
  rw [← (b.slot_hdr_info_of_unchanged hnd hHeader).1]
  apply signed
  intro a hMem hKeyEq
  rw [transfer_slot_key_eq_authority slots hPrefix hMem hKeyEq]
  apply Bool.eq_false_iff.mpr
  intro hSig
  apply hNotSign
  exact (SplTokenSpecs.accCallerSigner_iff_mem_signers c metas signers ix progId b.hB hPriv
    (Nat.lt_of_lt_of_le slots.authority.isLt b.hLen) (b.hNonDup _ hnd)).mp hSig


end LeanSVM.Verify.TxCommitFrame
