/-
  LeanSVM.Verify.TokenCpiBridge
  Modeled CPI-handler effect and serialized-slot framing lemmas bridging `defaultCpiHandler`
  (SPL Token v1 op 12, op 7, op 8) and `token2022CpiHandler` (Token-2022 op 12) to
  `LeanSVM.Verify.TokenTransferAuto`.
-/
import LeanSVM.Verify.Token2022Cpi
import LeanSVM.Verify.SplTransferAuto
import LeanSVM.Verify.CommitLift
import LeanSVM.Verify.Hygiene

set_option autoImplicit false
namespace LeanSVM.Verify.TokenCpiBridge
open LeanSVM LeanSVM.Verify

theorem u64_add_val {a b : UInt64} {k : Nat} (hb : b.toNat = k) (h : a.toNat + k < 2 ^ 64) :
    (a + b).toNat = a.toNat + k := by
  rw [u64_add_toNat_noWrap (by omega), hb]

private theorem bool_not_eq_false {b : Bool} (h : (!b) = false) : b = true := by
  cases b with | true => rfl | false => cases h

private theorem splV1_prog_flags {mem : UInt64 → UInt8} {inv : CpiInvocation}
    (hProg : isSplTokenV1Inv mem inv) :
    ((memReadU64 mem inv.progKeyPtr ||| memReadU64 mem (inv.progKeyPtr + 8) |||
      memReadU64 mem (inv.progKeyPtr + 16) ||| memReadU64 mem (inv.progKeyPtr + 24)) == 0) = false ∧
    (memReadU64 mem inv.progKeyPtr == 0x93a165d7e1f6dd06 &&
     memReadU64 mem (inv.progKeyPtr + 8) == 0xac79ebce46e1cbd9 &&
     memReadU64 mem (inv.progKeyPtr + 16) == 0x91375b5fed85b41c &&
     memReadU64 mem (inv.progKeyPtr + 24) == 0xa900ff7e85f58c3a) = true := by
  rcases hProg with ⟨hw0, hw1, hw2, hw3⟩
  rw [hw0, hw1, hw2, hw3]
  exact ⟨by decide, by decide⟩

private theorem inv_not_lt1_of_ge9 {len : UInt64} (h : len ≥ 9) : ¬ len < 1 := by
  have h9 := UInt64.le_iff_toNat_le.mp h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have h9' : (9 : UInt64).toNat = 9 := rfl
  intro hlt
  have := UInt64.lt_iff_toNat_lt.mp hlt
  omega

private theorem spl_ownerOrDelegate_of_check {mem : UInt64 → UInt8} {src auth : CpiAccountInfo} {amt : UInt64}
    (h : (if (memReadU32 mem (src.dataPtr + 72) == 1 && memEq32 mem (src.dataPtr + 76) auth.keyPtr) = true
      then decide (memReadU64 mem (src.dataPtr + 121) ≥ amt)
      else memEq32 mem (src.dataPtr + 32) auth.keyPtr) = true) :
    memEq32 mem (src.dataPtr + 32) auth.keyPtr = true ∨
      (memReadU32 mem (src.dataPtr + 72) = 1 ∧ memEq32 mem (src.dataPtr + 76) auth.keyPtr = true ∧
       amt.toNat ≤ (memReadU64 mem (src.dataPtr + 121)).toNat) := by
  by_cases hD : (memReadU32 mem (src.dataPtr + 72) == 1 && memEq32 mem (src.dataPtr + 76) auth.keyPtr) = true
  · rw [ite_eq_left hD] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at hD
    exact Or.inr ⟨hD.1, hD.2, UInt64.le_iff_toNat_le.mp (of_decide_eq_true h)⟩
  · rw [ite_eq_right hD] at h
    exact Or.inl h

/-! ### 1. Shared Slot Geometry & Framing Primitives -/

abbrev SlotPtr (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (j : Nat) : Ptr :=
  accPtr ACC_MEM_LO (txAccSpecs c metas signers) j
abbrev SlotNonDup (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (j : Nat) (hj : j < metas.length) : Prop :=
  ((txAccSpecs c metas signers)[j]'(txAccSpecs_length c metas signers ▸ hj)).isDup = false

structure CpiWritableSlot (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) where
  idx : Nat
  hLt : idx < metas.length
  hNd : SlotNonDup c metas signers idx hLt
  hWrt : metaIsWritable metas (metas[idx]'hLt).key = true
  acct : ChainAcct
  hGet : c.accts (metas[idx]'hLt).key = some acct

abbrev CpiWritableSlot.key {c metas signers} (S : CpiWritableSlot c metas signers) : Pubkey :=
  (metas[S.idx]'S.hLt).key
abbrev CpiWritableSlot.ptr {c metas signers} (S : CpiWritableSlot c metas signers) : Ptr :=
  SlotPtr c metas signers S.idx

def NonParticipantAgree (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) (sPost : SvmState) (k1 k2 : Pubkey) (IsExtraDirty : Pubkey → Prop) : Prop :=
  ∀ (k : Pubkey) (a : ChainAcct), k ≠ k1 → k ≠ k2 → ¬ IsExtraDirty k → c.accts k = some a →
    ∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = k → SlotNonDup c metas signers j hj →
      ∀ x : UInt64, inSpanNat (SlotPtr c metas signers j + 40) (48 + a.data.size) x →
        sPost.mem x = (serializeTx c metas signers ix progId).mem x

structure SlotHeaderPreserved (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) (sPost : SvmState) (j : Nat) : Prop where
  ownUnch : ∀ x : UInt64, inSpanNat (SlotPtr c metas signers j + 40) 32 x →
    sPost.mem x = (serializeTx c metas signers ix progId).mem x
  lenUnch : ∀ x : UInt64, inSpanNat (SlotPtr c metas signers j + 80) 8 x →
    sPost.mem x = (serializeTx c metas signers ix progId).mem x

structure TokenSlotMetaPreserved (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) (sPost : SvmState) (j : Nat) : Prop
    extends SlotHeaderPreserved c metas signers ix progId sPost j where
  prefixUnch : ∀ i : Nat, i < 64 →
    sPost.mem (AccountView.dataPtr (SlotPtr c metas signers j) + UInt64.ofNat i) =
    (serializeTx c metas signers ix progId).mem (AccountView.dataPtr (SlotPtr c metas signers j) + UInt64.ofNat i)
  stateUnch : sPost.mem (AccountView.dataPtr (SlotPtr c metas signers j) + 108) =
    (serializeTx c metas signers ix progId).mem (AccountView.dataPtr (SlotPtr c metas signers j) + 108)

structure MintSlotMetaPreserved (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) (sPost : SvmState) (j : Nat) : Prop
    extends SlotHeaderPreserved c metas signers ix progId sPost j where
  authUnch : ∀ i : Nat, i < 36 →
    sPost.mem (AccountView.dataPtr (SlotPtr c metas signers j) + UInt64.ofNat i) =
    (serializeTx c metas signers ix progId).mem (AccountView.dataPtr (SlotPtr c metas signers j) + UInt64.ofNat i)
  decUnch : sPost.mem (AccountView.dataPtr (SlotPtr c metas signers j) + 44) =
    (serializeTx c metas signers ix progId).mem (AccountView.dataPtr (SlotPtr c metas signers j) + 44)
  initUnch : sPost.mem (AccountView.dataPtr (SlotPtr c metas signers j) + 45) =
    (serializeTx c metas signers ix progId).mem (AccountView.dataPtr (SlotPtr c metas signers j) + 45)

theorem TokenSlotMetaPreserved.of_mem_agree {c metas signers ix progId sPost j}
    (hAgree : ∀ x : UInt64, (inSpanNat (SlotPtr c metas signers j + 40) 32 x ∨
       inSpanNat (SlotPtr c metas signers j + 80) 8 x ∨
       inSpanNat (AccountView.dataPtr (SlotPtr c metas signers j)) 64 x ∨
       x = AccountView.dataPtr (SlotPtr c metas signers j) + 108) →
      sPost.mem x = (serializeTx c metas signers ix progId).mem x)
    (hNW : (AccountView.dataPtr (SlotPtr c metas signers j)).toNat + 64 < 2 ^ 64) :
    TokenSlotMetaPreserved c metas signers ix progId sPost j := by
  refine ⟨⟨fun x hx => hAgree x (Or.inl hx), fun x hx => hAgree x (Or.inr (Or.inl hx))⟩,
    fun i hi => ?_, hAgree _ (Or.inr (Or.inr (Or.inr rfl)))⟩
  have hAdd := u64_add_ofNat_toNat_noWrap (a := AccountView.dataPtr (SlotPtr c metas signers j)) (k := i) (by omega)
  exact hAgree _ (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))

theorem slot_acctOrEmpty {c metas signers} (S : CpiWritableSlot c metas signers) :
    c.acctOrEmpty S.key = S.acct := by
  unfold Chain.acctOrEmpty
  rw [S.hGet]

theorem slot_bounds {c metas signers ix} {progId : Pubkey} (hB : AgaveTxBounds c metas signers ix)
    (S : CpiWritableSlot c metas signers) :
    S.ptr.toNat + 88 + S.acct.data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 ∧
    (AccountView.dataPtr S.ptr).toNat = S.ptr.toNat + 88 := by
  have hNW : S.ptr.toNat + 88 + S.acct.data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := by
    rw [← slot_acctOrEmpty S]
    exact (serializeTx_slot_info c metas signers ix progId hB S.hLt S.hNd).2.1
  exact ⟨hNW, dataPtr_toNat_of_lt (a := S.ptr) (by omega)⟩

theorem slot_nonDup_disj {c metas signers ix} {progId : Pubkey} (hB : AgaveTxBounds c metas signers ix)
    (S : CpiWritableSlot c metas signers) {j : Nat} (hj : j < metas.length)
    (hNd : SlotNonDup c metas signers j hj) (hne : S.idx ≠ j) :
    S.ptr.toNat + 88 + S.acct.data.size + ABI.maxPermittedDataIncrease.toNat ≤ (SlotPtr c metas signers j).toNat ∨
    (SlotPtr c metas signers j).toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size +
      ABI.maxPermittedDataIncrease.toNat ≤ S.ptr.toNat := by
  have hD := serializeTx_nonDup_disj_slots c metas signers ix progId hB S.hLt hj hne S.hNd hNd
  rw [slot_acctOrEmpty S] at hD
  exact hD

theorem slot_readU64 {c metas signers ix} {progId : Pubkey} (hB : AgaveTxBounds c metas signers ix)
    (S : CpiWritableSlot c metas signers) (off : Nat) (hOff : off + 8 ≤ S.acct.data.size) :
    memReadU64 (serializeTx c metas signers ix progId).mem (AccountView.dataPtr S.ptr + UInt64.ofNat off) =
      byteArrayReadU64 S.acct.data off := by
  have hP := serializeTx_slot_readU64 c metas signers ix progId hB S.hLt S.hNd off
    (by rw [slot_acctOrEmpty S]
        exact hOff)
  rw [slot_acctOrEmpty S] at hP
  exact hP
theorem slot_readU32 {c metas signers ix} {progId : Pubkey} (hB : AgaveTxBounds c metas signers ix)
    (S : CpiWritableSlot c metas signers) (off : Nat) (hOff : off + 4 ≤ S.acct.data.size) :
    memReadU32 (serializeTx c metas signers ix progId).mem (AccountView.dataPtr S.ptr + UInt64.ofNat off) =
      byteArrayReadU32 S.acct.data off := by
  have hP := serializeTx_slot_readU32 c metas signers ix progId hB S.hLt S.hNd off
    (by rw [slot_acctOrEmpty S]
        exact hOff)
  rw [slot_acctOrEmpty S] at hP
  exact hP
theorem slot_readPubkey {c metas signers ix} {progId : Pubkey} (hB : AgaveTxBounds c metas signers ix)
    (S : CpiWritableSlot c metas signers) (off : Nat) (hOff : off + 32 ≤ S.acct.data.size) :
    readPubkey (serializeTx c metas signers ix progId) (AccountView.dataPtr S.ptr + UInt64.ofNat off) =
      byteArrayReadPubkey S.acct.data off := by
  have hP := serializeTx_slot_readPubkey c metas signers ix progId hB S.hLt S.hNd off
    (by rw [slot_acctOrEmpty S]
        exact hOff)
  rw [slot_acctOrEmpty S] at hP
  exact hP
theorem slot_readU8 {c metas signers ix} {progId : Pubkey} (hB : AgaveTxBounds c metas signers ix)
    (S : CpiWritableSlot c metas signers) (off : Nat) (hOff : off < S.acct.data.size) :
    (serializeTx c metas signers ix progId).mem (AccountView.dataPtr S.ptr + UInt64.ofNat off) =
      byteArrayRead S.acct.data off := by
  have hP := serializeTx_slot_readU8 c metas signers ix progId hB S.hLt S.hNd off
    (by rw [slot_acctOrEmpty S]
        exact hOff)
  rw [slot_acctOrEmpty S] at hP
  exact hP

theorem slot_frame_nonParticipant {c metas signers ix progId sPost IsExtraDirty}
    (hB : AgaveTxBounds c metas signers ix) (S1 S2 : CpiWritableSlot c metas signers)
    (hFrame : ∀ x : UInt64,
      (x.toNat < S1.ptr.toNat ∨ S1.ptr.toNat + 88 + S1.acct.data.size ≤ x.toNat) →
      (x.toNat < S2.ptr.toNat ∨ S2.ptr.toNat + 88 + S2.acct.data.size ≤ x.toNat) →
      sPost.mem x = (serializeTx c metas signers ix progId).mem x) :
    NonParticipantAgree c metas signers ix progId sPost S1.key S2.key IsExtraDirty := by
  intro k a hk1 hk2 _ hGet j hj hkj hNd x hx
  have hNe1 : S1.idx ≠ j := fun h => hk1 (by rw [← hkj]
                                             simp only [CpiWritableSlot.key, h])
  have hNe2 : S2.idx ≠ j := fun h => hk2 (by rw [← hkj]
                                             simp only [CpiWritableSlot.key, h])
  have hOrJ : c.acctOrEmpty (metas[j]'hj).key = a := by
    unfold Chain.acctOrEmpty
    rw [hkj, hGet]
  have hJN := (serializeTx_slot_info c metas signers ix progId hB hj hNd).2.1
  rw [hOrJ] at hJN
  have hJ40 : (SlotPtr c metas signers j + 40).toNat = (SlotPtr c metas signers j).toNat + 40 := by
    dsimp only [SlotPtr]
    exact u64_add_val (k := 40) rfl (by omega)
  have hD1 := slot_nonDup_disj (progId := progId) hB S1 hj hNd hNe1
  have hD2 := slot_nonDup_disj (progId := progId) hB S2 hj hNd hNe2
  rw [hOrJ] at hD1 hD2
  unfold inSpanNat at hx
  refine hFrame x ?_ ?_
  · rcases hD1 with h | h
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)
  · rcases hD2 with h | h
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)

theorem token_meta_of_slot_frame {c metas signers ix progId sPost}
    (hB : AgaveTxBounds c metas signers ix) (S : CpiWritableSlot c metas signers) (hSz : 165 ≤ S.acct.data.size)
    (hFrame : ∀ x : UInt64, S.ptr.toNat ≤ x.toNat → x.toNat < S.ptr.toNat + 88 + S.acct.data.size →
      ¬ (S.ptr.toNat + 152 ≤ x.toNat ∧ x.toNat < S.ptr.toNat + 217) →
      ¬ (S.ptr.toNat + 72 ≤ x.toNat ∧ x.toNat < S.ptr.toNat + 80) →
      sPost.mem x = (serializeTx c metas signers ix progId).mem x)
    (hState : sPost.mem (AccountView.dataPtr S.ptr + 108) =
      (serializeTx c metas signers ix progId).mem (AccountView.dataPtr S.ptr + 108)) :
    TokenSlotMetaPreserved c metas signers ix progId sPost S.idx := by
  obtain ⟨hNW, hPD⟩ := slot_bounds (progId := progId) hB S
  dsimp only [CpiWritableSlot.ptr] at hNW hPD hFrame hState
  have h40 : (SlotPtr c metas signers S.idx + 40).toNat = (SlotPtr c metas signers S.idx).toNat + 40 :=
    u64_add_val (k := 40) rfl (by omega)
  have h80 : (SlotPtr c metas signers S.idx + 80).toNat = (SlotPtr c metas signers S.idx).toNat + 80 :=
    u64_add_val (k := 80) rfl (by omega)
  refine TokenSlotMetaPreserved.of_mem_agree (fun x hx => ?_) (by omega)
  rcases hx with h1 | h2 | h3 | rfl
  · unfold inSpanNat at h1
    exact hFrame x (by omega) (by omega) (by omega) (by omega)
  · unfold inSpanNat at h2
    exact hFrame x (by omega) (by omega) (by omega) (by omega)
  · unfold inSpanNat at h3
    exact hFrame x (by omega) (by omega) (by omega) (by omega)
  · exact hState

theorem mint_meta_of_slot_frame {c metas signers ix progId sPost}
    (hB : AgaveTxBounds c metas signers ix) (M : CpiWritableSlot c metas signers) (hSz : 82 ≤ M.acct.data.size)
    (hFrame : ∀ x : UInt64, M.ptr.toNat ≤ x.toNat → x.toNat < M.ptr.toNat + 88 + M.acct.data.size →
      ¬ (M.ptr.toNat + 124 ≤ x.toNat ∧ x.toNat < M.ptr.toNat + 132) →
      sPost.mem x = (serializeTx c metas signers ix progId).mem x) :
    MintSlotMetaPreserved c metas signers ix progId sPost M.idx := by
  obtain ⟨hNW, hPD⟩ := slot_bounds (progId := progId) hB M
  dsimp only [CpiWritableSlot.ptr] at hNW hPD hFrame
  have h40 : (SlotPtr c metas signers M.idx + 40).toNat = (SlotPtr c metas signers M.idx).toNat + 40 :=
    u64_add_val (k := 40) rfl (by omega)
  have h80 : (SlotPtr c metas signers M.idx + 80).toNat = (SlotPtr c metas signers M.idx).toNat + 80 :=
    u64_add_val (k := 80) rfl (by omega)
  have h44 : (AccountView.dataPtr (SlotPtr c metas signers M.idx) + 44).toNat =
      (SlotPtr c metas signers M.idx).toNat + 132 := by
    rw [u64_add_val (k := 44) rfl (by omega), hPD]
  have h45 : (AccountView.dataPtr (SlotPtr c metas signers M.idx) + 45).toNat =
      (SlotPtr c metas signers M.idx).toNat + 133 := by
    rw [u64_add_val (k := 45) rfl (by omega), hPD]
  refine ⟨⟨fun x hx => ?_, fun x hx => ?_⟩, fun i hi => ?_,
    hFrame _ (by omega) (by omega) (by omega), hFrame _ (by omega) (by omega) (by omega)⟩
  · unfold inSpanNat at hx
    exact hFrame x (by omega) (by omega) (by omega)
  · unfold inSpanNat at hx
    exact hFrame x (by omega) (by omega) (by omega)
  · have hAi := u64_add_ofNat_toNat_noWrap
      (a := AccountView.dataPtr (SlotPtr c metas signers M.idx)) (k := i) (by omega)
    exact hFrame _ (by omega) (by omega) (by omega)

theorem splHandlerGeom_of_slots {c metas signers ix} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) (src dst : CpiWritableSlot c metas signers)
    (hDistinct : src.key ≠ dst.key) (hSrcSz : 165 ≤ src.acct.data.size) (hDstSz : 165 ≤ dst.acct.data.size)
    {srcInfo dstInfo : CpiAccountInfo}
    (hSrcD : srcInfo.dataPtr = AccountView.dataPtr src.ptr) (hSrcL : srcInfo.lamportsPtr = src.ptr + 72)
    (hDstD : dstInfo.dataPtr = AccountView.dataPtr dst.ptr) (hDstL : dstInfo.lamportsPtr = dst.ptr + 72) :
    SplTransferAuto.SplHandlerGeom srcInfo dstInfo := by
  have hNeIdx : src.idx ≠ dst.idx := fun h => hDistinct (by simp only [CpiWritableSlot.key, h])
  obtain ⟨hSNW, hSPD⟩ := slot_bounds (progId := progId) hB src
  obtain ⟨hDNW, hDPD⟩ := slot_bounds (progId := progId) hB dst
  have hSD := slot_nonDup_disj (progId := progId) hB src dst.hLt dst.hNd hNeIdx
  rw [slot_acctOrEmpty dst] at hSD
  dsimp only [CpiWritableSlot.ptr] at hSNW hSPD hDNW hDPD hSD hSrcD hSrcL hDstD hDstL
  have hS64 : (AccountView.dataPtr (SlotPtr c metas signers src.idx) + 64).toNat =
      (SlotPtr c metas signers src.idx).toNat + 152 := by
    rw [u64_add_val (k := 64) rfl (by omega), hSPD]
  have hD64 : (AccountView.dataPtr (SlotPtr c metas signers dst.idx) + 64).toNat =
      (SlotPtr c metas signers dst.idx).toNat + 152 := by
    rw [u64_add_val (k := 64) rfl (by omega), hDPD]
  have hS72 : (SlotPtr c metas signers src.idx + 72).toNat = (SlotPtr c metas signers src.idx).toNat + 72 :=
    u64_add_val (k := 72) rfl (by omega)
  have hD72 : (SlotPtr c metas signers dst.idx + 72).toNat = (SlotPtr c metas signers dst.idx).toNat + 72 :=
    u64_add_val (k := 72) rfl (by omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h65 : (65 : UInt64).toNat = 65 := rfl
  refine ⟨by rw [hSrcD]
             omega,
    by rw [hDstD]
       omega,
    by rw [hSrcL]
       omega,
    by rw [hDstL]
       omega,
    by rw [hSrcD, hDstD]
       unfold spansDisjoint
       rcases hSD with h | h
       · exact Or.inl (by omega)
       · exact Or.inr (by omega),
    by rw [hSrcL, hSrcD]
       unfold spansDisjoint
       exact Or.inl (by omega),
    by rw [hSrcL, hDstD]
       unfold spansDisjoint
       rcases hSD with h | h
       · exact Or.inl (by omega)
       · exact Or.inr (by omega),
    by rw [hDstL, hSrcD]
       unfold spansDisjoint
       rcases hSD with h | h
       · exact Or.inr (by omega)
       · exact Or.inl (by omega),
    by rw [hDstL, hDstD]
       unfold spansDisjoint
       exact Or.inl (by omega),
    by rw [hSrcL, hDstL]
       unfold spansDisjoint
       rcases hSD with h | h
       · exact Or.inl (by omega)
       · exact Or.inr (by omega)⟩

/-! ### 2. Modeled Handler-Effect Theorems (SPL v1 op 12/7/8 + Token-2022 op 12) -/

theorem splV1_transferChecked_handler_effect {mem mem' : UInt64 → UInt8} {inv : CpiInvocation}
    {src mint dst auth : CpiAccountInfo} {rest : List CpiAccountInfo}
    (hProg : isSplTokenV1Inv mem inv) (hLen : inv.dataLen ≥ 10) (hOp : mem inv.dataPtr = 12)
    (hResolved : resolveDefaultCpiInfos mem inv = some (src :: mint :: dst :: auth :: rest))
    (hNotSelf : memEq32 mem src.keyPtr dst.keyPtr = false)
    (hGeom : SplTransferAuto.SplHandlerGeom src dst)
    (hOk : defaultCpiHandler mem inv = (0, mem')) :
    let amt := memReadU64 mem (inv.dataPtr + 1)
    (memEq32 mem (src.dataPtr + 32) auth.keyPtr = true ∨
      (memReadU32 mem (src.dataPtr + 72) = 1 ∧ memEq32 mem (src.dataPtr + 76) auth.keyPtr = true ∧
       amt.toNat ≤ (memReadU64 mem (src.dataPtr + 121)).toNat)) ∧
    amt.toNat ≤ (memReadU64 mem (src.dataPtr + 64)).toNat ∧
    (memReadU64 mem (dst.dataPtr + 64)).toNat + amt.toNat < 2 ^ 64 ∧
    memReadU64 mem' (src.dataPtr + 64) = memReadU64 mem (src.dataPtr + 64) - amt ∧
    memReadU64 mem' (dst.dataPtr + 64) = memReadU64 mem (dst.dataPtr + 64) + amt ∧
    mem' (src.dataPtr + 108) = mem (src.dataPtr + 108) ∧
    (∀ x, ¬ inSpan (src.dataPtr + 64) 65 x → ¬ inSpan (dst.dataPtr + 64) 8 x →
      ¬ inSpan src.lamportsPtr 8 x → ¬ inSpan dst.lamportsPtr 8 x → mem' x = mem x) := by
  have hEff : SplTransferAuto.SplDistinctEffect mem mem' src dst auth (memReadU64 mem (inv.dataPtr + 1)) := by
    rcases SplTransferAuto.spl_transfer_checked_handler_spec mem mem' inv src mint dst auth rest
      hProg hLen hOp hResolved (fun _ => hGeom) hOk with ⟨hS, _⟩ | ⟨_, _, hE⟩
    · rw [hNotSelf] at hS
      cases hS
    · exact hE
  have hAuth : memEq32 mem (src.dataPtr + 32) auth.keyPtr = true ∨
      (memReadU32 mem (src.dataPtr + 72) = 1 ∧ memEq32 mem (src.dataPtr + 76) auth.keyPtr = true ∧
       (memReadU64 mem (inv.dataPtr + 1)).toNat ≤ (memReadU64 mem (src.dataPtr + 121)).toNat) := by
    obtain ⟨hNotSys, hIsTok⟩ := splV1_prog_flags hProg
    have hL1 : ¬ inv.dataLen < 1 := by
      have h10 := UInt64.le_iff_toNat_le.mp hLen
      have h1t : (1 : UInt64).toNat = 1 := rfl
      have h10t : (10 : UInt64).toNat = 10 := rfl
      intro hlt
      have := UInt64.lt_iff_toNat_lt.mp hlt
      omega
    have hL10 : ¬ inv.dataLen < 10 := UInt64.not_lt.mpr hLen
    unfold defaultCpiHandler at hOk
    simp only [hNotSys, hIsTok, hL1, hL10, hOp, hResolved, Bool.false_eq_true, ↓reduceIte,
      show ((12 : UInt8) == 3) = false by decide, show ((12 : UInt8) == 12) = true by decide] at hOk
    by_cases hM : (!memEq32 mem mint.ownerPtr inv.progKeyPtr || !(mint.dataLen == 82) ||
        mem (mint.dataPtr + 45) != 1 || mem (mint.dataPtr + 44) != mem (inv.dataPtr + 9) ||
        !memEq32 mem src.dataPtr mint.keyPtr) = true
    · rw [ite_eq_left hM] at hOk
      cases hOk
    · rw [ite_eq_right hM] at hOk
      by_cases hV : (!(cpiCalleeIsWritable mem inv 0 src && cpiCalleeIsWritable mem inv 2 dst &&
          cpiCalleeIsSigner mem inv 3 auth && memEq32 mem src.ownerPtr inv.progKeyPtr &&
          memEq32 mem dst.ownerPtr inv.progKeyPtr && (src.dataLen == 165) && (dst.dataLen == 165) &&
          (mem (src.dataPtr + 108) == 1) && (mem (dst.dataPtr + 108) == 1) &&
          memEq32 mem src.dataPtr dst.dataPtr)) = true
      · rw [ite_eq_left hV] at hOk
        cases hOk
      · rw [ite_eq_right hV] at hOk
        by_cases hNat : ((memReadU32 mem (src.dataPtr + 109) != 0) !=
            (memReadU32 mem (dst.dataPtr + 109) != 0)) = true
        · rw [ite_eq_left hNat] at hOk
          cases hOk
        · rw [ite_eq_right hNat] at hOk
          by_cases hA : (!(if (memReadU32 mem (src.dataPtr + 72) == 1 &&
              memEq32 mem (src.dataPtr + 76) auth.keyPtr) = true
            then decide (memReadU64 mem (src.dataPtr + 121) ≥ memReadU64 mem (inv.dataPtr + 1))
            else memEq32 mem (src.dataPtr + 32) auth.keyPtr)) = true
          · rw [ite_eq_left hA] at hOk
            cases hOk
          · exact spl_ownerOrDelegate_of_check (bool_not_eq_false (Bool.eq_false_iff.mpr hA))
  have h13 : (13 : UInt64).toNat = 13 := rfl
  have hIn108 : inSpan (src.dataPtr + 108) 13 (src.dataPtr + 108) := by
    unfold inSpan
    omega
  exact ⟨hAuth, hEff.1, hEff.2.1, hEff.2.2.1, hEff.2.2.2.1,
    hEff.2.2.2.2.2.2.2.2.2.2.1 (src.dataPtr + 108) hIn108, hEff.2.2.2.2.2.2.2.2.2.2.2⟩

private theorem tok22_patch_in_bounds {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {src mint dst auth : CpiAccountInfo} {x : UInt64}
    (hSNW : src.dataPtr.toNat + 165 < 2 ^ 64) (hDNW : dst.dataPtr.toNat + 165 < 2 ^ 64)
    (hDistinct : memEq32 mem src.keyPtr dst.keyPtr = false)
    (hZeroFee : Token2022Cpi.transferFee mem inv mint (memReadU64 mem (inv.dataPtr + 1)) = 0)
    {p : Token2022Cpi.Patch}
    (hp : p ∈ Token2022Cpi.transferPatches mem inv src mint dst auth)
    (hin : inSpanNat p.base p.size x) :
    (src.dataPtr.toNat + 64 ≤ x.toNat ∧ x.toNat < src.dataPtr.toNat + 129 ∧ x.toNat ≠ src.dataPtr.toNat + 108) ∨
    (dst.dataPtr.toNat + 64 ≤ x.toNat ∧ x.toNat < dst.dataPtr.toNat + 72) := by
  have hS64 : (src.dataPtr + 64).toNat = src.dataPtr.toNat + 64 := u64_add_val (k := 64) rfl (by omega)
  have hS72 : (src.dataPtr + 72).toNat = src.dataPtr.toNat + 72 := u64_add_val (k := 72) rfl (by omega)
  have hS121 : (src.dataPtr + 121).toNat = src.dataPtr.toNat + 121 := u64_add_val (k := 121) rfl (by omega)
  have hD64 : (dst.dataPtr + 64).toNat = dst.dataPtr.toNat + 64 := u64_add_val (k := 64) rfl (by omega)
  unfold Token2022Cpi.transferPatches at hp
  dsimp only at hp
  have hSelfF : Token2022Cpi.selfTransfer mem src dst = false := hDistinct
  rw [hZeroFee, hSelfF] at hp
  simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, List.append_nil] at hp
  split at hp
  · split at hp
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with (rfl | rfl) | (rfl | rfl)
      · exact Or.inl (by simp only [Token2022Cpi.wordPatch, inSpanNat] at hin
                         omega)
      · exact Or.inr (by simp only [Token2022Cpi.wordPatch, inSpanNat] at hin
                         omega)
      · exact Or.inl (by simp only [Token2022Cpi.wordPatch, inSpanNat] at hin
                         omega)
      · exact Or.inl (by simp only [inSpanNat] at hin
                         omega)
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with (rfl | rfl) | rfl
      · exact Or.inl (by simp only [Token2022Cpi.wordPatch, inSpanNat] at hin
                         omega)
      · exact Or.inr (by simp only [Token2022Cpi.wordPatch, inSpanNat] at hin
                         omega)
      · exact Or.inl (by simp only [Token2022Cpi.wordPatch, inSpanNat] at hin
                         omega)
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact Or.inl (by simp only [Token2022Cpi.wordPatch, inSpanNat] at hin
                       omega)
    · exact Or.inr (by simp only [Token2022Cpi.wordPatch, inSpanNat] at hin
                       omega)

theorem tok22_transferChecked_handler_effect {mem mem' : UInt64 → UInt8} {inv : CpiInvocation}
    {src mint dst auth : CpiAccountInfo}
    (h22 : isToken2022Inv mem inv) (hOp : mem inv.dataPtr = 12)
    (hInfos : inv.infos = [src, mint, dst, auth])
    (hSNW : src.dataPtr.toNat + 165 < 2 ^ 64) (hDNW : dst.dataPtr.toNat + 165 < 2 ^ 64)
    (hDistinct : memEq32 mem src.keyPtr dst.keyPtr = false)
    (hNoPermDel : Token2022Cpi.permanentDelegate mem mint auth = false)
    (hZeroFee : Token2022Cpi.transferFee mem inv mint (memReadU64 mem (inv.dataPtr + 1)) = 0)
    (hOk : token2022CpiHandler mem inv = (0, mem')) :
    let amt := memReadU64 mem (inv.dataPtr + 1)
    (memEq32 mem (src.dataPtr + 32) auth.keyPtr = true ∨
      (memReadU32 mem (src.dataPtr + 72) = 1 ∧ memEq32 mem (src.dataPtr + 76) auth.keyPtr = true ∧
       amt.toNat ≤ (memReadU64 mem (src.dataPtr + 121)).toNat)) ∧
    amt.toNat ≤ (memReadU64 mem (src.dataPtr + 64)).toNat ∧
    (memReadU64 mem (dst.dataPtr + 64)).toNat + amt.toNat < 2 ^ 64 ∧
    memReadU64 mem' (src.dataPtr + 64) = memReadU64 mem (src.dataPtr + 64) - amt ∧
    memReadU64 mem' (dst.dataPtr + 64) = memReadU64 mem (dst.dataPtr + 64) + amt ∧
    (∀ x, ¬ (src.dataPtr.toNat + 64 ≤ x.toNat ∧ x.toNat < src.dataPtr.toNat + 129 ∧
        x.toNat ≠ src.dataPtr.toNat + 108) →
      ¬ (dst.dataPtr.toNat + 64 ≤ x.toNat ∧ x.toNat < dst.dataPtr.toNat + 72) → mem' x = mem x) := by
  obtain ⟨sI, mI, dI, aI, hInf', hChk, _, hLe, hBal, hPFrame, _, _⟩ :=
    token2022_transferChecked_effect h22 hOp hOk
  have hEq := hInfos.symm.trans hInf'
  simp only [List.cons.injEq, and_true] at hEq
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hEq
  have hSelfF : Token2022Cpi.selfTransfer mem src dst = false := hDistinct
  simp only [hSelfF, Bool.false_eq_true, ↓reduceIte, hZeroFee, UInt64.sub_zero] at hBal
  obtain ⟨hNoOv, hSBNat, hDBNat⟩ := hBal
  have hAuth : memEq32 mem (src.dataPtr + 32) auth.keyPtr = true ∨
      (memReadU32 mem (src.dataPtr + 72) = 1 ∧ memEq32 mem (src.dataPtr + 76) auth.keyPtr = true ∧
       (memReadU64 mem (inv.dataPtr + 1)).toNat ≤ (memReadU64 mem (src.dataPtr + 121)).toNat) := by
    have hA := Token2022Cpi.transferChecks_authority hChk
    rw [hNoPermDel, Bool.false_or] at hA
    by_cases hD : Token2022Cpi.delegated mem src mint auth = true
    · rw [ite_eq_left hD] at hA
      simp only [Token2022Cpi.delegated, hNoPermDel, Bool.not_false, Bool.true_and,
        Bool.and_eq_true, beq_iff_eq] at hD
      exact Or.inr ⟨hD.1, hD.2, UInt64.le_iff_toNat_le.mp (of_decide_eq_true hA)⟩
    · rw [ite_eq_right hD] at hA
      exact Or.inl hA
  refine ⟨hAuth, hLe, hNoOv,
    UInt64.toNat_inj.mp (hSBNat.trans (u64_sub_toNat_noWrap hLe).symm),
    UInt64.toNat_inj.mp (hDBNat.trans (u64_add_toNat_noWrap hNoOv).symm),
    fun x hNS hND => hPFrame x (fun p hp hin => ?_)⟩
  rcases tok22_patch_in_bounds hSNW hDNW hDistinct hZeroFee hp hin with h1 | h2
  · exact hNS h1
  · exact hND h2

theorem splV1_mintTo_handler_effect {mem mem' : UInt64 → UInt8} {inv : CpiInvocation}
    {mint tok auth : CpiAccountInfo} {rest : List CpiAccountInfo}
    (hProg : isSplTokenV1Inv mem inv) (hLen : inv.dataLen ≥ 9) (hOp : mem inv.dataPtr = 7)
    (hResolved : resolveDefaultCpiInfos mem inv = some (mint :: tok :: auth :: rest))
    (hMNW : (mint.dataPtr + 36).toNat + 8 ≤ 2 ^ 64)
    (hTNW : (tok.dataPtr + 64).toNat + 8 ≤ 2 ^ 64)
    (hDisj : spansDisjoint (tok.dataPtr + 64) 8 (mint.dataPtr + 36) 8)
    (hOk : defaultCpiHandler mem inv = (0, mem')) :
    let amt := memReadU64 mem (inv.dataPtr + 1)
    memReadU32 mem mint.dataPtr = 1 ∧ memEq32 mem (mint.dataPtr + 4) auth.keyPtr = true ∧
    (memReadU64 mem (mint.dataPtr + 36)).toNat + amt.toNat < 2 ^ 64 ∧
    (memReadU64 mem (tok.dataPtr + 64)).toNat + amt.toNat < 2 ^ 64 ∧
    memReadU64 mem' (mint.dataPtr + 36) = memReadU64 mem (mint.dataPtr + 36) + amt ∧
    memReadU64 mem' (tok.dataPtr + 64) = memReadU64 mem (tok.dataPtr + 64) + amt ∧
    (∀ x, ¬ inSpan (mint.dataPtr + 36) 8 x → ¬ inSpan (tok.dataPtr + 64) 8 x → mem' x = mem x) := by
  obtain ⟨hNotSys, hIsTok⟩ := splV1_prog_flags hProg
  have hL1 := inv_not_lt1_of_ge9 hLen
  have hL9 : ¬ inv.dataLen < 9 := UInt64.not_lt.mpr hLen
  unfold defaultCpiHandler at hOk
  simp only [hNotSys, hIsTok, hL1, hL9, hOp, hResolved, Bool.false_eq_true, ↓reduceIte,
    show ((7 : UInt8) == 3) = false by decide, show ((7 : UInt8) == 12) = false by decide,
    show ((7 : UInt8) == 7) = true by decide] at hOk
  split at hOk
  · cases hOk
  next hChk =>
    split at hOk
    · cases hOk
    next hNoOv =>
      have hMemEq : mem' = memWriteU64
          (memWriteU64 mem (mint.dataPtr + 36) (memReadU64 mem (mint.dataPtr + 36) + memReadU64 mem (inv.dataPtr + 1)))
          (tok.dataPtr + 64) (memReadU64 mem (tok.dataPtr + 64) + memReadU64 mem (inv.dataPtr + 1)) :=
        (Prod.mk.inj hOk).2.symm
      have hChkF : (!cpiCalleeIsWritable mem inv 0 mint || !cpiCalleeIsWritable mem inv 1 tok ||
          !cpiCalleeIsSigner mem inv 2 auth || !memEq32 mem mint.ownerPtr inv.progKeyPtr ||
          !memEq32 mem tok.ownerPtr inv.progKeyPtr || !(mint.dataLen == 82) || !(tok.dataLen == 165) ||
          mem (mint.dataPtr + 45) != 1 || memReadU32 mem mint.dataPtr != 1 ||
          !memEq32 mem (mint.dataPtr + 4) auth.keyPtr || mem (tok.dataPtr + 108) != 1 ||
          !memEq32 mem tok.dataPtr mint.keyPtr) = false := Bool.eq_false_iff.mpr hChk
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false', bne_eq_false_iff_eq] at hChkF
      have hNoOvF : (decide (memReadU64 mem (mint.dataPtr + 36) + memReadU64 mem (inv.dataPtr + 1) <
          memReadU64 mem (mint.dataPtr + 36)) ||
          decide (memReadU64 mem (tok.dataPtr + 64) + memReadU64 mem (inv.dataPtr + 1) <
          memReadU64 mem (tok.dataPtr + 64))) = false := Bool.eq_false_iff.mpr hNoOv
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hNoOvF
      have hS1 := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hNoOvF.1)
      have hS2 := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hNoOvF.2)
      rw [UInt64.toNat_add] at hS1 hS2
      have ha := (memReadU64 mem (mint.dataPtr + 36)).toNat_lt
      have hb := (memReadU64 mem (tok.dataPtr + 64)).toNat_lt
      have hc := (memReadU64 mem (inv.dataPtr + 1)).toNat_lt
      refine ⟨hChkF.1.1.1.2, hChkF.1.1.2, by omega, by omega, ?_, ?_, fun x hM hT => ?_⟩
      · rw [hMemEq, memReadU64_writeU64_disjoint _ _ _ _ hTNW hMNW hDisj, memReadU64_writeU64_same]
      · rw [hMemEq, memReadU64_writeU64_same]
      · rw [hMemEq, memWriteU64_outside _ _ x _ hTNW hT, memWriteU64_outside _ _ x _ hMNW hM]

theorem splV1_burn_handler_effect {mem mem' : UInt64 → UInt8} {inv : CpiInvocation}
    {tok mint auth : CpiAccountInfo} {rest : List CpiAccountInfo}
    (hProg : isSplTokenV1Inv mem inv) (hLen : inv.dataLen ≥ 9) (hOp : mem inv.dataPtr = 8)
    (hResolved : resolveDefaultCpiInfos mem inv = some (tok :: mint :: auth :: rest))
    (hMNW : (mint.dataPtr + 36).toNat + 8 ≤ 2 ^ 64)
    (hTNW : (tok.dataPtr + 64).toNat + 65 ≤ 2 ^ 64)
    (hDisj : spansDisjoint (mint.dataPtr + 36) 8 (tok.dataPtr + 64) 8)
    (hOk : defaultCpiHandler mem inv = (0, mem')) :
    let amt := memReadU64 mem (inv.dataPtr + 1)
    (memEq32 mem (tok.dataPtr + 32) auth.keyPtr = true ∨
      (memReadU32 mem (tok.dataPtr + 72) = 1 ∧ memEq32 mem (tok.dataPtr + 76) auth.keyPtr = true ∧
       amt.toNat ≤ (memReadU64 mem (tok.dataPtr + 121)).toNat)) ∧
    amt.toNat ≤ (memReadU64 mem (mint.dataPtr + 36)).toNat ∧
    amt.toNat ≤ (memReadU64 mem (tok.dataPtr + 64)).toNat ∧
    memReadU64 mem' (mint.dataPtr + 36) = memReadU64 mem (mint.dataPtr + 36) - amt ∧
    memReadU64 mem' (tok.dataPtr + 64) = memReadU64 mem (tok.dataPtr + 64) - amt ∧
    (∀ x, ¬ inSpan (mint.dataPtr + 36) 8 x → ¬ inSpan (tok.dataPtr + 64) 8 x →
      ¬ inSpan (tok.dataPtr + 121) 8 x → ¬ inSpanNat (tok.dataPtr + 72) 36 x → mem' x = mem x) := by
  obtain ⟨hNotSys, hIsTok⟩ := splV1_prog_flags hProg
  have hL1 := inv_not_lt1_of_ge9 hLen
  have hL9 : ¬ inv.dataLen < 9 := UInt64.not_lt.mpr hLen
  unfold defaultCpiHandler at hOk
  simp only [hNotSys, hIsTok, hL1, hL9, hOp, hResolved, Bool.false_eq_true, ↓reduceIte,
    show ((8 : UInt8) == 3) = false by decide, show ((8 : UInt8) == 12) = false by decide,
    show ((8 : UInt8) == 7) = false by decide, show ((8 : UInt8) == 8) = true by decide] at hOk
  split at hOk
  · cases hOk
  by_cases hA : (!(if (memReadU32 mem (tok.dataPtr + 72) == 1 &&
      memEq32 mem (tok.dataPtr + 76) auth.keyPtr) = true
    then decide (memReadU64 mem (tok.dataPtr + 121) ≥ memReadU64 mem (inv.dataPtr + 1))
    else memEq32 mem (tok.dataPtr + 32) auth.keyPtr)) = true
  · rw [ite_eq_left hA] at hOk
    cases hOk
  · rw [ite_eq_right hA] at hOk
    split at hOk
    · cases hOk
    next hGe =>
      have hMemEq : mem' = memWriteU64
          (memWriteU64 (SplTransferAuto.splDelegateMem mem tok auth (memReadU64 mem (inv.dataPtr + 1)))
            (tok.dataPtr + 64) (memReadU64 mem (tok.dataPtr + 64) - memReadU64 mem (inv.dataPtr + 1)))
          (mint.dataPtr + 36) (memReadU64 mem (mint.dataPtr + 36) - memReadU64 mem (inv.dataPtr + 1)) := by
        simpa [SplTransferAuto.splDelegateMem] using (Prod.mk.inj hOk).2.symm
      have hGeF : (decide (memReadU64 mem (tok.dataPtr + 64) < memReadU64 mem (inv.dataPtr + 1)) ||
          decide (memReadU64 mem (mint.dataPtr + 36) < memReadU64 mem (inv.dataPtr + 1))) = false :=
        Bool.eq_false_iff.mpr hGe
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hGeF
      refine ⟨spl_ownerOrDelegate_of_check (bool_not_eq_false (Bool.eq_false_iff.mpr hA)),
        UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hGeF.2),
        UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hGeF.1), ?_, ?_, fun x hM hT h121 h72 => ?_⟩
      · rw [hMemEq, memReadU64_writeU64_same]
      · rw [hMemEq, memReadU64_writeU64_disjoint _ _ _ _ hMNW (by omega) hDisj, memReadU64_writeU64_same]
      · rw [hMemEq, memWriteU64_outside _ _ x _ hMNW hM, memWriteU64_outside _ _ x _ (by omega) hT]
        exact SplTransferAuto.splDelegateMem_frame hTNW x h121 h72

theorem transfer_frame_metas {c metas signers ix progId sPost IsExtraDirty}
    (hB : AgaveTxBounds c metas signers ix) (src dst : CpiWritableSlot c metas signers)
    (hDistinct : src.key ≠ dst.key) (hSrcSz : 165 ≤ src.acct.data.size) (hDstSz : 165 ≤ dst.acct.data.size)
    (hFr : ∀ x, ¬ (src.ptr.toNat + 152 ≤ x.toNat ∧ x.toNat < src.ptr.toNat + 217) →
      ¬ (dst.ptr.toNat + 152 ≤ x.toNat ∧ x.toNat < dst.ptr.toNat + 160) →
      ¬ (src.ptr.toNat + 72 ≤ x.toNat ∧ x.toNat < src.ptr.toNat + 80) →
      ¬ (dst.ptr.toNat + 72 ≤ x.toNat ∧ x.toNat < dst.ptr.toNat + 80) →
      sPost.mem x = (serializeTx c metas signers ix progId).mem x)
    (hStateS : sPost.mem (AccountView.dataPtr src.ptr + 108) =
      (serializeTx c metas signers ix progId).mem (AccountView.dataPtr src.ptr + 108)) :
    TokenSlotMetaPreserved c metas signers ix progId sPost src.idx ∧
    TokenSlotMetaPreserved c metas signers ix progId sPost dst.idx ∧
    NonParticipantAgree c metas signers ix progId sPost src.key dst.key IsExtraDirty := by
  have hNeIdx : src.idx ≠ dst.idx := fun h => hDistinct (by simp only [CpiWritableSlot.key, h])
  obtain ⟨hDNW, hDPD⟩ := slot_bounds (progId := progId) hB dst
  have hSD := slot_nonDup_disj (progId := progId) hB src dst.hLt dst.hNd hNeIdx
  rw [slot_acctOrEmpty dst] at hSD
  dsimp only [CpiWritableSlot.ptr] at hSD hDNW hDPD hFr
  have hD108 : (AccountView.dataPtr (SlotPtr c metas signers dst.idx) + 108).toNat =
      (SlotPtr c metas signers dst.idx).toNat + 196 := by
    rw [u64_add_val (k := 108) rfl (by omega), hDPD]
  refine ⟨token_meta_of_slot_frame hB src hSrcSz (fun x hx1 hx2 hS1 hS2 => by
      dsimp only [CpiWritableSlot.ptr] at hx1 hx2 hS1 hS2
      rcases hSD with h | h
      · exact hFr x hS1 (by omega) hS2 (by omega)
      · exact hFr x hS1 (by omega) hS2 (by omega)) hStateS,
    token_meta_of_slot_frame hB dst hDstSz (fun x hx1 hx2 hD1 hD2 => by
      dsimp only [CpiWritableSlot.ptr] at hx1 hx2 hD1 hD2
      rcases hSD with h | h
      · exact hFr x (by omega) (by omega) (by omega) hD2
      · exact hFr x (by omega) (by omega) (by omega) hD2) (by
      dsimp only [CpiWritableSlot.ptr]
      rcases hSD with h | h
      · exact hFr _ (by omega) (by omega) (by omega) (by omega)
      · exact hFr _ (by omega) (by omega) (by omega) (by omega)),
    slot_frame_nonParticipant (IsExtraDirty := IsExtraDirty) hB src dst (fun x hOS hOD => by
      dsimp only [CpiWritableSlot.ptr] at hOS hOD
      rcases hOS with h1 | h1
      · rcases hOD with h2 | h2
        · exact hFr x (by omega) (by omega) (by omega) (by omega)
        · exact hFr x (by omega) (by omega) (by omega) (by omega)
      · rcases hOD with h2 | h2
        · exact hFr x (by omega) (by omega) (by omega) (by omega)
        · exact hFr x (by omega) (by omega) (by omega) (by omega))⟩

theorem mintBurn_frame_metas {c metas signers ix progId sPost IsExtraDirty}
    (hB : AgaveTxBounds c metas signers ix) (mint tok : CpiWritableSlot c metas signers)
    (hDistinct : mint.key ≠ tok.key) (hMintSz : 82 ≤ mint.acct.data.size) (hTokSz : 165 ≤ tok.acct.data.size)
    (hFr : ∀ x, ¬ (mint.ptr.toNat + 124 ≤ x.toNat ∧ x.toNat < mint.ptr.toNat + 132) →
      ¬ (tok.ptr.toNat + 152 ≤ x.toNat ∧ x.toNat < tok.ptr.toNat + 217 ∧ x.toNat ≠ tok.ptr.toNat + 196) →
      sPost.mem x = (serializeTx c metas signers ix progId).mem x) :
    MintSlotMetaPreserved c metas signers ix progId sPost mint.idx ∧
    TokenSlotMetaPreserved c metas signers ix progId sPost tok.idx ∧
    NonParticipantAgree c metas signers ix progId sPost mint.key tok.key IsExtraDirty := by
  have hNeIdx : mint.idx ≠ tok.idx := fun h => hDistinct (by simp only [CpiWritableSlot.key, h])
  obtain ⟨hTNW, hTPD⟩ := slot_bounds (progId := progId) hB tok
  have hMT := slot_nonDup_disj (progId := progId) hB mint tok.hLt tok.hNd hNeIdx
  rw [slot_acctOrEmpty tok] at hMT
  dsimp only [CpiWritableSlot.ptr] at hMT hTNW hTPD hFr
  have hT108 : (AccountView.dataPtr (SlotPtr c metas signers tok.idx) + 108).toNat =
      (SlotPtr c metas signers tok.idx).toNat + 196 := by
    rw [u64_add_val (k := 108) rfl (by omega), hTPD]
  refine ⟨mint_meta_of_slot_frame hB mint hMintSz (fun x hx1 hx2 hM => by
      dsimp only [CpiWritableSlot.ptr] at hx1 hx2 hM
      rcases hMT with h | h
      · exact hFr x hM (by omega)
      · exact hFr x hM (by omega)),
    token_meta_of_slot_frame hB tok hTokSz (fun x hx1 hx2 hT _ => by
      dsimp only [CpiWritableSlot.ptr] at hx1 hx2 hT
      rcases hMT with h | h
      · exact hFr x (by omega) (by omega)
      · exact hFr x (by omega) (by omega)) (by
      dsimp only [CpiWritableSlot.ptr]
      rcases hMT with h | h
      · exact hFr _ (by omega) (by omega)
      · exact hFr _ (by omega) (by omega)),
    slot_frame_nonParticipant (IsExtraDirty := IsExtraDirty) hB mint tok (fun x hOM hOT => by
      dsimp only [CpiWritableSlot.ptr] at hOM hOT
      rcases hOM with h1 | h1
      · rcases hOT with h2 | h2
        · exact hFr x (by omega) (by omega)
        · exact hFr x (by omega) (by omega)
      · rcases hOT with h2 | h2
        · exact hFr x (by omega) (by omega)
        · exact hFr x (by omega) (by omega))⟩

private theorem readPubkey_eq_of_prefix64 {s1 s2 : SvmState} {base : Ptr} {off : Nat}
    (hNW : base.toNat + 64 < 2 ^ 64) (hOff : off + 32 ≤ 64)
    (hPre : ∀ i : Nat, i < 64 → s1.mem (base + UInt64.ofNat i) = s2.mem (base + UInt64.ofNat i)) :
    readPubkey s1 (base + UInt64.ofNat off) = readPubkey s2 (base + UInt64.ofNat off) := by
  have hBO := u64_add_ofNat_toNat_noWrap (a := base) (k := off) (by omega)
  apply readPubkey_eq_of_memEqRange (by omega)
  intro x hx
  have h32 : (32 : UInt64).toNat = 32 := rfl
  unfold inSpan at hx
  have hxEq : x = base + UInt64.ofNat (x.toNat - base.toNat) := by
    apply UInt64.toNat_inj.mp
    rw [u64_add_ofNat_toNat_noWrap (by omega)]
    omega
  rw [hxEq]
  exact hPre _ (by omega)

theorem commitTx_token_slot_core {c metas signers ix progId sPost}
    (hB : AgaveTxBounds c metas signers ix) (S : CpiWritableSlot c metas signers)
    (hSz165 : 165 ≤ S.acct.data.size) (hMeta : TokenSlotMetaPreserved c metas signers ix progId sPost S.idx)
    (hLamNz : sPost.readU64 (S.ptr + ABI.accLamportsOffset) ≠ 0)
    {newAmt : UInt64} (hAmtPost : sPost.readU64 (AccountView.dataPtr S.ptr + 64) = newAmt) :
    ∃ a', (commitTx c metas signers sPost).accts S.key = some a' ∧
      a'.owner = S.acct.owner ∧ a'.data.size = S.acct.data.size ∧
      a'.splMint = S.acct.splMint ∧ a'.splOwner = S.acct.splOwner ∧
      a'.splState = S.acct.splState ∧ a'.splAmount = newAmt := by
  obtain ⟨a', hC, hOwn, hSz, _, hB1, _, _, hU64, hPk⟩ :=
    commitTx_writable_slot_read c metas signers ix progId sPost S.key S.acct
      hB S.hGet S.idx S.hLt rfl S.hNd S.hWrt hLamNz hMeta.ownUnch hMeta.lenUnch
  obtain ⟨hPHi, hPD⟩ := slot_bounds (progId := progId) hB S
  dsimp only [CpiWritableSlot.ptr] at hPHi hPD
  refine ⟨a', hC, hOwn, hSz, ?_, ?_, ?_, ?_⟩
  · change byteArrayReadPubkey a'.data 0 = byteArrayReadPubkey S.acct.data 0
    rw [hPk 0 (by omega), readPubkey_eq_of_prefix64 (by omega) (by decide) hMeta.prefixUnch,
      slot_readPubkey hB S 0 (by omega)]
  · change byteArrayReadPubkey a'.data 32 = byteArrayReadPubkey S.acct.data 32
    rw [hPk 32 (by omega), readPubkey_eq_of_prefix64 (by omega) (by decide) hMeta.prefixUnch,
      slot_readPubkey hB S 32 (by omega)]
  · change byteArrayRead a'.data 108 = byteArrayRead S.acct.data 108
    rw [hB1 108 (by omega), show (UInt64.ofNat 108) = (108 : UInt64) from rfl, hMeta.stateUnch]
    exact slot_readU8 hB S 108 (by omega)
  · change byteArrayReadU64 a'.data 64 = newAmt
    rw [hU64 64 (by omega), show (UInt64.ofNat 64) = (64 : UInt64) from rfl, hAmtPost]

theorem commitTx_mint_slot_core {c metas signers ix progId sPost}
    (hB : AgaveTxBounds c metas signers ix) (S : CpiWritableSlot c metas signers)
    (hSz82 : 82 ≤ S.acct.data.size) (hMeta : MintSlotMetaPreserved c metas signers ix progId sPost S.idx)
    (hLamNz : sPost.readU64 (S.ptr + ABI.accLamportsOffset) ≠ 0)
    {newSupply : UInt64} (hSupPost : sPost.readU64 (AccountView.dataPtr S.ptr + 36) = newSupply) :
    ∃ m', (commitTx c metas signers sPost).accts S.key = some m' ∧
      m'.owner = S.acct.owner ∧ m'.data.size = S.acct.data.size ∧
      byteArrayRead m'.data 44 = byteArrayRead S.acct.data 44 ∧
      byteArrayRead m'.data 45 = byteArrayRead S.acct.data 45 ∧
      byteArrayReadU64 m'.data 36 = newSupply := by
  obtain ⟨m', hC, hOwn, hSz, _, hB1, _, _, hU64, _⟩ :=
    commitTx_writable_slot_read c metas signers ix progId sPost S.key S.acct
      hB S.hGet S.idx S.hLt rfl S.hNd S.hWrt hLamNz hMeta.ownUnch hMeta.lenUnch
  refine ⟨m', hC, hOwn, hSz, ?_, ?_, ?_⟩
  · rw [hB1 44 (by omega), show (UInt64.ofNat 44) = (44 : UInt64) from rfl, hMeta.decUnch]
    exact slot_readU8 hB S 44 (by omega)
  · rw [hB1 45 (by omega), show (UInt64.ofNat 45) = (45 : UInt64) from rfl, hMeta.initUnch]
    exact slot_readU8 hB S 45 (by omega)
  · rw [hU64 36 (by omega), show (UInt64.ofNat 36) = (36 : UInt64) from rfl, hSupPost]

end LeanSVM.Verify.TokenCpiBridge
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.TokenCpiBridge."
