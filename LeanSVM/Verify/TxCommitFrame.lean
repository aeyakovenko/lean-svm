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

end LeanSVM.Verify.TxCommitFrame
