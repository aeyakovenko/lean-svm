import LeanSVM.Verify.HandlerCpiWriteback
import LeanSVM.Verify.QueryCpiUpdate
import LeanSVM.Verify.StrictInput
import LeanSVM.Verify.CalleeOrdered
import LeanSVM.Verify.Hygiene

/-!
Generic forwarded-slot CPI writeback transport (`CpiWriteback.of_forwarded`), `transferBalanceWrites`
disjointness, and multi-slot committed readback combinators for `Query.CpiUpdate2.verify_cpi`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.HandlerCpiForwarded

open LeanSVM LeanSVM.Verify
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.HandlerCpiWriteback
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.CpiCommitAuto LeanSVM.Verify.CpiSlotEffect
open LeanSVM.Verify.CpiCallerTransport LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open LeanSVM.AccountView (dataPtr)

/-! ### Disjointness of `transferBalanceWrites` on serialized callee slots -/

section TransferBalanceDisj
variable {cs stg tCal : SvmState} {views : List SerializedAccSpec} {ixLen len : UInt64} {src dst j off : Nat}

private theorem dataPtr_off_toNat {base : Ptr} {n : UInt64} (hNW : base.toNat + n.toNat < 2 ^ 64)
    (hoff : off < n.toNat) : (base + UInt64.ofNat off).toNat = base.toNat + off := by
  rw [u64_add_toNat_noWrap (by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

private theorem not_inSpan_bal64 (hValid : ValidSerializedInput cs ACC_MEM_LO views ixLen)
    (hJ : j < views.length) (hNdJ : (views[j]'hJ).isDup = false)
    (hLenJ : cs.readU64 (accPtr ACC_MEM_LO views j + ABI.accDataLenOffset) = len)
    (hGe : 72 ≤ len.toNat) (hoff : off < len.toNat) (hOut : off < 64 ∨ 72 ≤ off) :
    ¬ inSpan (dataPtr (accPtr ACC_MEM_LO views j) + 64) 8
        (dataPtr (accPtr ACC_MEM_LO views j) + UInt64.ofNat off) := by
  have hNW := (record hValid hJ hNdJ (UInt64.le_of_eq hLenJ.symm)).span.2
  have h64 : (64 : UInt64).toNat = 64 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hAdd := dataPtr_off_toNat hNW hoff
  have hBase : (dataPtr (accPtr ACC_MEM_LO views j) + 64).toNat =
      (dataPtr (accPtr ACC_MEM_LO views j)).toNat + 64 := u64_add_toNat_noWrap (by omega)
  intro hBal
  unfold inSpan at hBal
  omega

private theorem transferBalanceWrites_disj_core (hValid : ValidSerializedInput cs ACC_MEM_LO views ixLen)
    (hSrc : src < views.length) (hDst : dst < views.length) (hJ : j < views.length)
    (hNdSrc : (views[src]'hSrc).isDup = false) (hNdDst : (views[dst]'hDst).isDup = false)
    (hNdJ : (views[j]'hJ).isDup = false)
    (hSrcLen : 72 ≤ (cs.readU64 (accPtr ACC_MEM_LO views src + ABI.accDataLenOffset)).toNat)
    (hDstLen : 72 ≤ (cs.readU64 (accPtr ACC_MEM_LO views dst + ABI.accDataLenOffset)).toNat)
    (hSplFrame : MemStackOr stg tCal
      (transferBalanceWrites (accPtr ACC_MEM_LO views src) (accPtr ACC_MEM_LO views dst)))
    (hLenJ : cs.readU64 (accPtr ACC_MEM_LO views j + ABI.accDataLenOffset) = len) (hoff : off < len.toNat)
    (hS : j ≠ src ∨ (off < 64 ∨ 72 ≤ off)) (hD : j ≠ dst ∨ (off < 64 ∨ 72 ≤ off)) :
    tCal.mem (dataPtr (accPtr ACC_MEM_LO views j) + UInt64.ofNat off) =
      stg.mem (dataPtr (accPtr ACC_MEM_LO views j) + UInt64.ofNat off) := by
  have rSrc := record hValid hSrc hNdSrc
    (UInt64.le_iff_toNat_le.mpr (by exact hSrcLen : (72 : UInt64).toNat ≤ _))
  have rDst := record hValid hDst hNdDst
    (UInt64.le_iff_toNat_le.mpr (by exact hDstLen : (72 : UInt64).toNat ≤ _))
  have rJ := record hValid hJ hNdJ (UInt64.le_of_eq hLenJ.symm)
  have hAdd := dataPtr_off_toNat rJ.span.2 hoff
  have hIn : inSpan (dataPtr (accPtr ACC_MEM_LO views j)) len
      (dataPtr (accPtr ACC_MEM_LO views j) + UInt64.ofNat off) := ⟨by omega, by omega⟩
  have hAvoid {k : Nat} (hk : k < views.length) (hNdk : (views[k]'hk).isDup = false)
      (hLenk : 72 ≤ (cs.readU64 (accPtr ACC_MEM_LO views k + ABI.accDataLenOffset)).toNat)
      (rK : Region ACC_MEM_LO views k (dataPtr (accPtr ACC_MEM_LO views k)) 72)
      (hCond : j ≠ k ∨ (off < 64 ∨ 72 ≤ off))
      (hHit : inSpan (dataPtr (accPtr ACC_MEM_LO views k) + 64) 8
        (dataPtr (accPtr ACC_MEM_LO views j) + UInt64.ofNat off)) : False := by
    by_cases hEq : j = k
    · rcases hCond with hne | hOut
      · exact hne hEq
      · subst hEq
        exact not_inSpan_bal64 hValid hk hNdk hLenJ (hLenJ ▸ hLenk) hoff hOut hHit
    · exact not_inSpan_of_spansDisjoint
        ((rK.field (off := 64) (n := 8) (by decide)).disjoint rJ hValid (Ne.symm hEq)) hIn hHit
  refine hSplFrame _ fun bad => ?_
  rcases bad with low | hHitS | hHitD
  · have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have := rJ.span.1
    omega
  · exact hAvoid hSrc hNdSrc hSrcLen rSrc hS hHitS
  · exact hAvoid hDst hNdDst hDstLen rDst hD hHitD

/-- `transferBalanceWrites` on callee slots `src`, `dst` leaves every byte of any other
    non-duplicate callee slot `j` (`j ≠ src`, `j ≠ dst`) unchanged. -/
theorem transferBalanceWrites_disj_other (hValid : ValidSerializedInput cs ACC_MEM_LO views ixLen)
    (hSrc : src < views.length) (hDst : dst < views.length) (hJ : j < views.length)
    (hNdSrc : (views[src]'hSrc).isDup = false) (hNdDst : (views[dst]'hDst).isDup = false)
    (hNdJ : (views[j]'hJ).isDup = false)
    (hSrcLen : 72 ≤ (cs.readU64 (accPtr ACC_MEM_LO views src + ABI.accDataLenOffset)).toNat)
    (hDstLen : 72 ≤ (cs.readU64 (accPtr ACC_MEM_LO views dst + ABI.accDataLenOffset)).toNat)
    (hSplFrame : MemStackOr stg tCal
      (transferBalanceWrites (accPtr ACC_MEM_LO views src) (accPtr ACC_MEM_LO views dst)))
    (hneSrc : j ≠ src) (hneDst : j ≠ dst)
    (hLenJ : cs.readU64 (accPtr ACC_MEM_LO views j + ABI.accDataLenOffset) = len) (hoff : off < len.toNat) :
    tCal.mem (dataPtr (accPtr ACC_MEM_LO views j) + UInt64.ofNat off) =
      stg.mem (dataPtr (accPtr ACC_MEM_LO views j) + UInt64.ofNat off) :=
  transferBalanceWrites_disj_core hValid hSrc hDst hJ hNdSrc hNdDst hNdJ hSrcLen hDstLen hSplFrame
    hLenJ hoff (.inl hneSrc) (.inl hneDst)

/-- `transferBalanceWrites` on callee slots `src`, `dst` leaves every byte outside the `[64, 72)`
    SPL balance field on both `src` and `dst` unchanged. -/
theorem transferBalanceWrites_disj_self (hValid : ValidSerializedInput cs ACC_MEM_LO views ixLen)
    (hSrc : src < views.length) (hDst : dst < views.length)
    (hNdSrc : (views[src]'hSrc).isDup = false) (hNdDst : (views[dst]'hDst).isDup = false)
    (hSrcLen : 72 ≤ (cs.readU64 (accPtr ACC_MEM_LO views src + ABI.accDataLenOffset)).toNat)
    (hDstLen : 72 ≤ (cs.readU64 (accPtr ACC_MEM_LO views dst + ABI.accDataLenOffset)).toNat)
    (hSplFrame : MemStackOr stg tCal
      (transferBalanceWrites (accPtr ACC_MEM_LO views src) (accPtr ACC_MEM_LO views dst)))
    (hj : j = src ∨ j = dst)
    (hLenJ : cs.readU64 (accPtr ACC_MEM_LO views j + ABI.accDataLenOffset) = len)
    (hoff : off < len.toNat) (hOut : off < 64 ∨ 72 ≤ off) :
    tCal.mem (dataPtr (accPtr ACC_MEM_LO views j) + UInt64.ofNat off) =
      stg.mem (dataPtr (accPtr ACC_MEM_LO views j) + UInt64.ofNat off) := by
  rcases hj with rfl | rfl
  · exact transferBalanceWrites_disj_core hValid hSrc hDst hSrc hNdSrc hNdDst hNdSrc hSrcLen hDstLen
      hSplFrame hLenJ hoff (.inr hOut) (.inr hOut)
  · exact transferBalanceWrites_disj_core hValid hSrc hDst hDst hNdSrc hNdDst hNdDst hSrcLen hDstLen
      hSplFrame hLenJ hoff (.inr hOut) (.inr hOut)

end TransferBalanceDisj

/-! ### Committed-slot readback reconstruction (`CommittedSlot`) -/

/-- Re-associate `(p + o) + r` as `p + (o.toNat + r)` for a byte offset `r < 8` within a word. -/
theorem dataPtr_add_ofNat_eq {p o : UInt64} {r : Nat} (hr : r < 8) (hFit : o.toNat + 8 < 2 ^ 64) :
    p + o + UInt64.ofNat r = p + UInt64.ofNat (o.toNat + r) := by
  rw [u64_add_assoc]
  congr 1
  apply UInt64.toNat_inj.mp
  rw [u64_add_toNat_noWrap (by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega),
    UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

/-- Caller data pointer + account data size never wraps `2 ^ 64` on a non-duplicate prefix slot. -/
theorem slot_dataPtr_noWrap {n : Nat} {c : Chain} {wm : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : StrictInput.Prefix n c wm sg ix pid)
    (hn : n ≤ wm.length) (i : Nat) (hi : i < n) :
    (dataPtr (S.slots.slotPtr i)).toNat +
      (c.acctOrEmpty ((wm)[i]'(Nat.lt_of_lt_of_le hi hn)).key).data.size ≤ 2 ^ 64 := by
  have hi' : i < wm.length := Nat.lt_of_lt_of_le hi hn
  have hInfo := serializeTx_slot_info c wm sg ix pid S.bounds hi' (of_decide_eq_true (S.full ⟨i, hi'⟩ hi))
  have : ABI.accDataOffset.toNat = 88 := rfl
  have : 0 ≤ ABI.maxPermittedDataIncrease.toNat := Nat.zero_le _
  dsimp only [TxSlotBundle.slotPtr, TxSlotBundle.specs]
  have hEq : (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c wm sg) i)).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c wm sg) i).toNat + 88 := u64_add_toNat_noWrap (by omega)
  omega

/-- Post-CPI committed readback facts for a single writable caller slot linked to callee `calSlot`. -/
structure CommittedSlot (post tCal : SvmState) (key : Pubkey) (slot calSlot : AccountView)
    (acct : ChainAcct) (len : UInt64) : Prop where
  lamports : post.readU64 (slot + ABI.accLamportsOffset) = acct.lamports
  dataLen : post.readU64 (slot + ABI.accDataLenOffset) = len
  owner : readPubkey post (slot + ABI.accOwnerOffset) = acct.owner
  data : ∀ off, off < len.toNat →
    post.mem (dataPtr slot + UInt64.ofNat off) = tCal.mem (dataPtr calSlot + UInt64.ofNat off)
  size : acct.data.size = len.toNat
  keyEq : acct.key = key
  noWrap : (dataPtr slot).toNat + acct.data.size ≤ 2 ^ 64

section CommittedReadback
variable {cs stg post tCal : SvmState} {views : List SerializedAccSpec} {key : Pubkey}
  {slot calSlot : AccountView} {acct : ChainAcct} {ixLen len o1 v1 o2 v2 pay : UInt64} {src dst : Nat}

private theorem committed_word_eq (cSlot : CommittedSlot post tCal key slot calSlot acct len)
    {o : UInt64} (hFit : o.toNat + 8 ≤ len.toNat) :
    post.readU64 (dataPtr slot + o) = tCal.readU64 (dataPtr calSlot + o) := by
  have hLenLt : len.toNat < 2 ^ 64 := len.toNat_lt
  rw [← memReadU64_eq_readU64, ← memReadU64_eq_readU64]
  refine CpiCommitted.word_eq fun r hr => ?_
  rw [dataPtr_add_ofNat_eq hr (by omega), dataPtr_add_ofNat_eq hr (by omega)]
  exact cSlot.data (o.toNat + r) (by omega)

private theorem readChainAcct_of_data (cSlot : CommittedSlot post tCal key slot calSlot acct len)
    {ba : ByteArray} (hData : readByteArray post (dataPtr slot) len.toNat = ba) :
    readChainAcctFromSlot post key slot acct.executable = { acct with data := ba } := by
  simp only [readChainAcctFromSlot, AccountView.ownerPtr, cSlot.lamports, cSlot.dataLen, cSlot.owner, hData]
  have hKey := cSlot.keyEq
  cases acct
  simp only [ChainAcct.mk.injEq, and_true] at hKey ⊢
  exact hKey.symm

/-- Reconstruct an unmodified committed slot when all callee post-state bytes equal `acct.data`. -/
theorem slot_committed_unchanged (cSlot : CommittedSlot post tCal key slot calSlot acct len)
    (hBytes : ∀ off, off < len.toNat →
      tCal.mem (dataPtr calSlot + UInt64.ofNat off) = byteArrayRead acct.data off) :
    readChainAcctFromSlot post key slot acct.executable = acct :=
  readChainAcct_of_data cSlot
    (readByteArray_eq_of_bytes cSlot.size fun off hoff => (cSlot.data off hoff).trans (hBytes off hoff))

/-- Reconstruct a single-word-patched committed slot from callee word + outside byte preservation. -/
theorem slot_committed_words_one (cSlot : CommittedSlot post tCal key slot calSlot acct len)
    (hFit : o1.toNat + 8 ≤ len.toNat) (hW1 : tCal.readU64 (dataPtr calSlot + o1) = v1)
    (hOut : ∀ off, off < len.toNat → (off < o1.toNat ∨ o1.toNat + 8 ≤ off) →
      tCal.mem (dataPtr calSlot + UInt64.ofNat off) = byteArrayRead acct.data off) :
    readChainAcctFromSlot post key slot acct.executable =
      { acct with data := patch acct.data o1.toNat (u64ToLeBytes v1) } := by
  refine readChainAcct_of_data cSlot (cSlot.size ▸ readByteArray_patch_one cSlot.noWrap
    ((committed_word_eq cSlot hFit).trans hW1) fun off hoff hOutOff => ?_)
  exact (cSlot.data off (cSlot.size ▸ hoff)).trans (hOut off (cSlot.size ▸ hoff) hOutOff)

/-- Reconstruct a two-word-patched committed slot from callee words + outside byte preservation. -/
theorem slot_committed_words_two (cSlot : CommittedSlot post tCal key slot calSlot acct len)
    (hFit1 : o1.toNat + 8 ≤ len.toNat) (hFit2 : o2.toNat + 8 ≤ len.toNat)
    (hW1 : tCal.readU64 (dataPtr calSlot + o1) = v1) (hW2 : tCal.readU64 (dataPtr calSlot + o2) = v2)
    (hOut : ∀ off, off < len.toNat →
      (off < o1.toNat ∨ o1.toNat + 8 ≤ off) → (off < o2.toNat ∨ o2.toNat + 8 ≤ off) →
      tCal.mem (dataPtr calSlot + UInt64.ofNat off) = byteArrayRead acct.data off) :
    readChainAcctFromSlot post key slot acct.executable =
      { acct with data := patch (patch acct.data o1.toNat (u64ToLeBytes v1)) o2.toNat (u64ToLeBytes v2) } := by
  refine readChainAcct_of_data cSlot (cSlot.size ▸ readByteArray_patch_two cSlot.noWrap
    ((committed_word_eq cSlot hFit1).trans hW1) ((committed_word_eq cSlot hFit2).trans hW2)
    fun off hoff hOut1 hOut2 => ?_)
  exact (cSlot.data off (cSlot.size ▸ hoff)).trans (hOut off (cSlot.size ▸ hoff) hOut1 hOut2)

/-- Reconstruct a debited SPL token account slot (offset-64 `amount - pay`) after `transferBalanceWrites`. -/
theorem slot_committed_spl_debit
    (hCom : CommittedSlot post tCal key slot (accPtr ACC_MEM_LO views src) acct len)
    (hValid : ValidSerializedInput cs ACC_MEM_LO views ixLen)
    (hSrc : src < views.length) (hDst : dst < views.length)
    (hNdSrc : (views[src]'hSrc).isDup = false) (hNdDst : (views[dst]'hDst).isDup = false)
    (hLenGe : 72 ≤ len.toNat) (hSrcLen : cs.readU64 (accPtr ACC_MEM_LO views src + ABI.accDataLenOffset) = len)
    (hDstLen : 72 ≤ (cs.readU64 (accPtr ACC_MEM_LO views dst + ABI.accDataLenOffset)).toNat)
    (hSplFrame : MemStackOr stg tCal
      (transferBalanceWrites (accPtr ACC_MEM_LO views src) (accPtr ACC_MEM_LO views dst)))
    (hDebit : splBalance tCal (accPtr ACC_MEM_LO views src) =
      splBalance stg (accPtr ACC_MEM_LO views src) - pay)
    (hStgMem : ∀ off, off < len.toNat →
      stg.mem (dataPtr (accPtr ACC_MEM_LO views src) + UInt64.ofNat off) = byteArrayRead acct.data off) :
    readChainAcctFromSlot post key slot acct.executable =
      { acct with data := patch acct.data 64 (u64ToLeBytes (acct.splAmount - pay)) } :=
  slot_committed_words_one hCom (o1 := 64) hLenGe
    (hDebit.trans (congrArg (· - pay) (rb_u64_of_mem (fun k hk => (hStgMem k hk).symm)
      (record hValid hSrc hNdSrc (UInt64.le_of_eq hSrcLen.symm)).span (off := 64) hLenGe).symm))
    fun off hoff hOut => (transferBalanceWrites_disj_self hValid hSrc hDst hNdSrc hNdDst
      (hSrcLen.symm ▸ hLenGe) hDstLen hSplFrame (.inl rfl) hSrcLen hoff hOut).trans (hStgMem off hoff)

/-- Reconstruct a credited SPL token account slot (offset-64 `amount + pay`) after `transferBalanceWrites`. -/
theorem slot_committed_spl_credit
    (hCom : CommittedSlot post tCal key slot (accPtr ACC_MEM_LO views dst) acct len)
    (hValid : ValidSerializedInput cs ACC_MEM_LO views ixLen)
    (hSrc : src < views.length) (hDst : dst < views.length)
    (hNdSrc : (views[src]'hSrc).isDup = false) (hNdDst : (views[dst]'hDst).isDup = false)
    (hLenGe : 72 ≤ len.toNat)
    (hSrcLen : 72 ≤ (cs.readU64 (accPtr ACC_MEM_LO views src + ABI.accDataLenOffset)).toNat)
    (hDstLen : cs.readU64 (accPtr ACC_MEM_LO views dst + ABI.accDataLenOffset) = len)
    (hSplFrame : MemStackOr stg tCal
      (transferBalanceWrites (accPtr ACC_MEM_LO views src) (accPtr ACC_MEM_LO views dst)))
    (hCredit : splBalance tCal (accPtr ACC_MEM_LO views dst) =
      splBalance stg (accPtr ACC_MEM_LO views dst) + pay)
    (hStgMem : ∀ off, off < len.toNat →
      stg.mem (dataPtr (accPtr ACC_MEM_LO views dst) + UInt64.ofNat off) = byteArrayRead acct.data off) :
    readChainAcctFromSlot post key slot acct.executable =
      { acct with data := patch acct.data 64 (u64ToLeBytes (acct.splAmount + pay)) } :=
  slot_committed_words_one hCom (o1 := 64) hLenGe
    (hCredit.trans (congrArg (· + pay) (rb_u64_of_mem (fun k hk => (hStgMem k hk).symm)
      (record hValid hDst hNdDst (UInt64.le_of_eq hDstLen.symm)).span (off := 64) hLenGe).symm))
    fun off hoff hOut => (transferBalanceWrites_disj_self hValid hSrc hDst hNdSrc hNdDst
      hSrcLen (hDstLen.symm ▸ hLenGe) hSplFrame (.inr rfl) hDstLen hoff hOut).trans (hStgMem off hoff)

end CommittedReadback

/-! ### Generic multi-slot `Forwarded` route & committed-mode transport -/

/-- Canonical account views derived from a forwarding route `route : Fin m → Fin n × UInt8 × UInt8`. -/
def routeViews {n m : Nat} {c : Chain} {wm : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} (S : StrictInput.Prefix n c wm sg ix pid) (route : Fin m → Fin n × UInt8 × UInt8) :
    List AccountView :=
  List.ofFn fun j => S.slots.slotPtr (route j).1.val

/-- Canonical CPI meta entries derived from a forwarding route `route : Fin m → Fin n × UInt8 × UInt8`. -/
def routeEntries {n m : Nat} {c : Chain} {wm : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} (S : StrictInput.Prefix n c wm sg ix pid) (route : Fin m → Fin n × UInt8 × UInt8) :
    List MetaEntry :=
  List.ofFn fun j => (S.slots.slotPtr (route j).1.val, (route j).2)

/-- Caller account key selected by callee route index `j`. -/
abbrev routeKey {n m : Nat} {wm : List TxAccMeta} (hn : n ≤ wm.length)
    (route : Fin m → Fin n × UInt8 × UInt8) (j : Fin m) : Pubkey :=
  ((wm)[(route j).1.val]'(Nat.lt_of_lt_of_le (route j).1.isLt hn)).key

private theorem expectedCpiInfosList_length (v : SvmState) (base : Ptr) (views : List AccountView) :
    (expectedCpiInfosList v base views).length = views.length := by
  induction views generalizing base with
  | nil => rfl
  | cons _ _ ih => simp [expectedCpiInfosList, ih]

private theorem expectedCpiInfosList_get (v : SvmState) (base : Ptr) (views : List AccountView)
    {j : Nat} (hj : j < views.length) :
    ∃ ip, (expectedCpiInfosList v base views)[j]'(expectedCpiInfosList_length v base views ▸ hj) =
      expectedCpiInfo v ip (views[j]'hj) := by
  induction views generalizing base j with
  | nil => simp at hj
  | cons a rest ih =>
    cases j with
    | zero => exact ⟨base, rfl⟩
    | succ k => exact ih (base + 56) (by simpa using hj)

private theorem expectedCpiMetasList_get {entries : List MetaEntry} {j : Nat}
    {p : AccountView} {w sg : UInt8} (h : entries[j]? = some (p, w, sg)) :
    (expectedCpiMetasList entries)[j]? = some (expectedCpiMeta p w sg) := by
  induction entries generalizing j with
  | nil => simp at h
  | cons e rest ih =>
    cases j with
    | zero => exact (Option.some.inj h) ▸ rfl
    | succ k => exact ih h

/-- Bundled committed-mode CPI call over a `StrictInput.Prefix` and `route : Fin m → Fin n × UInt8 × UInt8`. -/
structure ForwardedCpi {n m : Nat} {c : Chain} {wm : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : StrictInput.Prefix n c wm sg ix pid) (hn : n ≤ wm.length)
    (route : Fin m → Fin n × UInt8 × UInt8) (a : Contract) (mid v u t post cs tCal : SvmState)
    (call : CpiCallArgs) (prog : AccountView) (cpiIx : ByteSlice) (reserve : Nat) (ixLen : UInt64) : Prop where
  spec : CpiForwardSpec v u t call prog cpiIx (routeEntries S route) (routeViews S route) reserve
  vRoom : v.stackSp.toNat ≤ STACK_MEM_HI.toNat
  vFrame : MemStackOr mid v (fun _ => False)
  postMem : post.mem = t.mem
  propEq : proposal call u = commitCpiCalleeWritable u.mem (call.inv u) tCal
  committed : cpiModeOf u (call.inv u) = .committed
  validCs : ValidSerializedInput cs ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) ixLen
  dataFrame : MemStackOr cs tCal (DataByte ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)))
  routeInj : Function.Injective fun j => (route j).1
  vHeaders : ∀ i : Fin n, HdrEq S.slots.sPre v (S.slots.slotPtr i.val)
  geom : CpiSlotsGeom (expectedCpiInfosList v call.infosPtr (routeViews S route)) (routeViews S route)
  midEnc : Contract.Encodes c ⟨pid, wm, sg⟩ (a.apply c.acctOrEmpty) mid
  wrCaller : ∀ j : Fin m, (route j).2.1 ≠ 0 → metaIsWritable wm (routeKey hn route j) = true →
    SplTokenSpecs.accCallerWritable v (S.slots.slotPtr (route j).1.val) = true

namespace ForwardedCpi
variable {n m : Nat} {c : Chain} {wm : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {S : StrictInput.Prefix n c wm sg ix pid} {hn : n ≤ wm.length} {route : Fin m → Fin n × UInt8 × UInt8}
  {a : Contract} {mid v u t post cs tCal : SvmState} {call : CpiCallArgs} {prog : AccountView}
  {cpiIx : ByteSlice} {reserve : Nat} {ixLen : UInt64}

private theorem prefix_inAccMem88 (S : StrictInput.Prefix n c wm sg ix pid) (hn : n ≤ wm.length)
    (i : Fin n) : inAccMem (S.slots.slotPtr i.val) 88 := by
  have hi : i.val < wm.length := Nat.lt_of_lt_of_le i.isLt hn
  have hInfo := serializeTx_slot_info c wm sg ix pid S.bounds hi (of_decide_eq_true (S.full ⟨i.val, hi⟩ i.isLt))
  have hStk : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have : 0 ≤ ABI.maxPermittedDataIncrease.toNat := Nat.zero_le _
  dsimp only [inAccMem, TxSlotBundle.slotPtr, TxSlotBundle.specs]
  exact ⟨Nat.le_trans hStk hInfo.1, by omega⟩

private theorem prefix_key_v
    (F : ForwardedCpi S hn route a mid v u t post cs tCal call prog cpiIx reserve ixLen) (i : Fin n) :
    accKey v (S.slots.slotPtr i.val) = ((wm)[i.val]'(Nat.lt_of_lt_of_le i.isLt hn)).key :=
  (F.vHeaders i).key.trans (S.facts i.val (Nat.lt_of_lt_of_le i.isLt hn) i.isLt).key

private theorem views_distinct
    (F : ForwardedCpi S hn route a mid v u t post cs tCal call prog cpiIx reserve ixLen) :
    ((routeViews S route).map (accKey v)).Nodup := by
  rw [List.Nodup, List.pairwise_iff_getElem]
  intro i j hi hj hlt
  simp only [List.length_map, routeViews, List.length_ofFn] at hi hj
  simp only [List.getElem_map, routeViews, List.getElem_ofFn]
  rw [F.prefix_key_v (route ⟨i, hi⟩).1, F.prefix_key_v (route ⟨j, hj⟩).1]
  exact txAccSpecs_nonDup_key_ne c wm sg
    (Nat.lt_of_lt_of_le (route ⟨i, hi⟩).1.isLt hn) (Nat.lt_of_lt_of_le (route ⟨j, hj⟩).1.isLt hn)
    (fun hEq => Nat.ne_of_lt hlt (congrArg Fin.val (F.routeInj (Fin.ext hEq))))
    (of_decide_eq_true (S.full ⟨_, Nat.lt_of_lt_of_le (route ⟨i, hi⟩).1.isLt hn⟩ (route ⟨i, hi⟩).1.isLt))
    (of_decide_eq_true (S.full ⟨_, Nat.lt_of_lt_of_le (route ⟨j, hj⟩).1.isLt hn⟩ (route ⟨j, hj⟩).1.isLt))

/-- Resolve `cpiAccountInfos` positionally along `routeViews S route` with nodup keys. -/
theorem ordered (F : ForwardedCpi S hn route a mid v u t post cs tCal call prog cpiIx reserve ixLen) :
    resolveCpiInfos u.mem (call.inv u) =
      some (expectedCpiInfosList v call.infosPtr (routeViews S route)) ∧
    ((expectedCpiInfosList v call.infosPtr (routeViews S route)).map (cpiInfoKey u.mem)).Nodup :=
  CpiSlotEffect.ordered F.spec.wire F.vRoom
    (fun p hp => by
      simp only [routeViews, List.mem_ofFn] at hp
      obtain ⟨j, rfl⟩ := hp
      exact prefix_inAccMem88 S hn (route j).1)
    (by simp only [routeEntries, routeViews, List.map_ofFn]
        rfl)
    F.views_distinct

private theorem prefix_len_v
    (F : ForwardedCpi S hn route a mid v u t post cs tCal call prog cpiIx reserve ixLen) (i : Fin n) :
    (v.readU64 (S.slots.slotPtr i.val + ABI.accDataLenOffset)).toNat =
      (c.acctOrEmpty ((wm)[i.val]'(Nat.lt_of_lt_of_le i.isLt hn)).key).data.size := by
  have hF := S.facts i.val (Nat.lt_of_lt_of_le i.isLt hn) i.isLt
  rw [(F.vHeaders i).dataLen.trans hF.dataLen, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by
    have := hF.fits
    omega)]
  rfl

/-- Any non-duplicate writable caller slot `q` not forwarded as writable in `route` is
    completely unchanged by the committed CPI (`post` matches `mid`). -/
theorem slot_unchanged_other
    (F : ForwardedCpi S hn route a mid v u t post cs tCal call prog cpiIx reserve ixLen)
    {q : Nat} (hq : q < wm.length) (wr : metaIsWritable wm ((wm)[q]'hq).key = true)
    (nd : ((txAccSpecs c wm sg)[q]'(txAccSpecs_length c wm sg ▸ hq)).isDup = false)
    (hNotWr : ∀ j : Fin m, (route j).2.1 ≠ 0 → q ≠ (route j).1.val) :
    let key := ((wm)[q]'hq).key
    let ptr := accPtr ACC_MEM_LO (txAccSpecs c wm sg) q
    readChainAcctFromSlot post key ptr (c.acctOrEmpty key).executable =
      readChainAcctFromSlot mid key ptr (c.acctOrEmpty key).executable := by
  let key := ((wm)[q]'hq).key
  let ptr := accPtr ACC_MEM_LO (txAccSpecs c wm sg) q
  obtain ⟨res, ndRes⟩ := F.ordered
  have hSizeEq : (mid.readU64 (ptr + ABI.accDataLenOffset)).toNat = (c.acctOrEmpty key).data.size := by
    have hSz := congrArg (fun x : ChainAcct => x.data.size) (F.midEnc q hq wr nd)
    simp only [readChainAcctFromSlot, readByteArray_size] at hSz
    exact hSz.trans (a.metadata c.acctOrEmpty key).2.2.2
  have hSlotInfo := serializeTx_slot_info c wm sg ix pid S.bounds hq nd
  have hPtrEnd : ptr.toNat + 88 + (mid.readU64 (ptr + ABI.accDataLenOffset)).toNat < 2 ^ 64 := by
    rw [hSizeEq]
    dsimp only [key, ptr]
    have := hSlotInfo.2.1
    have : 0 ≤ ABI.maxPermittedDataIncrease.toNat := Nat.zero_le _
    omega
  have hStkLe : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  refine readChainAcctFromSlot_eq_of_mem (Nat.le_of_lt hPtrEnd) fun x hxLo hxHi => ?_
  have hUV : u.mem x = v.mem x := F.spec.wire.above x
    (Nat.le_trans F.vRoom (Nat.le_trans hStkLe (Nat.le_trans hSlotInfo.1 hxLo)))
  have hVM : v.mem x = mid.mem x := F.vFrame x fun bad => by
    rcases bad with low | f
    · exact Nat.not_lt_of_ge (Nat.le_trans hStkLe (Nat.le_trans hSlotInfo.1 hxLo)) low
    · exact f.elim
  have hTU : t.mem x = u.mem x := by
    refine cpiSlot_unchanged_of_prop F.spec.ok (ptr := ptr)
      (endNat := ptr.toNat + 88 + (mid.readU64 (ptr + ABI.accDataLenOffset)).toNat)
      (fun y hyLo hyHi => ?_) x hxLo hxHi
    rw [F.propEq]
    by_cases hFwd : ∃ j : Fin m, q = (route j).1.val
    · obtain ⟨j, hEqQ⟩ := hFwd
      have hjViews : j.val < (routeViews S route).length := by simp [routeViews]
      have hjRes : j.val < (expectedCpiInfosList v call.infosPtr (routeViews S route)).length :=
        expectedCpiInfosList_length .. ▸ hjViews
      obtain ⟨ip, hIp⟩ := expectedCpiInfosList_get v call.infosPtr (routeViews S route) hjViews
      have hViewJ : (routeViews S route)[j.val]'hjViews = S.slots.slotPtr (route j).1.val := by
        simp [routeViews]
      have hViewEq : (routeViews S route)[j.val]'hjViews = ptr := by
        rw [hViewJ, ← hEqQ]
        rfl
      have hRoMeta : cpiMetaAllowsWrite u.mem (call.inv u)
          ((expectedCpiInfosList v call.infosPtr (routeViews S route))[j.val]'hjRes) = false := by
        rw [hIp, hViewJ]
        refine CpiCommitted.readonly_meta_preserved F.spec.wire F.vRoom _
          (AccWindow.of_inAccMem88 (prefix_inAccMem88 S hn (route j).1))
          (fun e he _ => by
            simp only [routeEntries, List.mem_ofFn] at he
            obtain ⟨r, rfl⟩ := he
            exact AccWindow.of_inAccMem88 (prefix_inAccMem88 S hn (route r).1))
          (fun e he wnz => by
            simp only [routeEntries, List.mem_ofFn] at he
            obtain ⟨r, rfl⟩ := he
            rw [F.prefix_key_v (route r).1, F.prefix_key_v (route j).1]
            exact txAccSpecs_nonDup_key_ne c wm sg
              (Nat.lt_of_lt_of_le (route r).1.isLt hn) (Nat.lt_of_lt_of_le (route j).1.isLt hn)
              (hEqQ ▸ (hNotWr r wnz).symm)
              (of_decide_eq_true (S.full ⟨_, Nat.lt_of_lt_of_le (route r).1.isLt hn⟩ (route r).1.isLt))
              (of_decide_eq_true (S.full ⟨_, Nat.lt_of_lt_of_le (route j).1.isLt hn⟩ (route j).1.isLt))) ip
      have hLenV : ((expectedCpiInfosList v call.infosPtr (routeViews S route))[j.val]'hjRes).dataLen.toNat =
          (c.acctOrEmpty key).data.size := by
        rw [hIp, hViewJ]
        change (v.readU64 (S.slots.slotPtr (route j).1.val + ABI.accDataLenOffset)).toNat = _
        rw [F.prefix_len_v (route j).1]
        dsimp only [key]
        subst hEqQ
        rfl
      exact commitCpiCalleeWritable_ro_slot res ndRes F.geom hjRes hRoMeta y
        ⟨by
          rw [hViewEq, hLenV, ← hSizeEq]
          exact hyHi, hViewEq ▸ hyLo⟩
    · refine commitCpiCalleeWritable_outside_views res ndRes F.geom fun j hj => ?_
      have hjViews : j < (routeViews S route).length := by rwa [expectedCpiInfosList_length] at hj
      let r : Fin m := ⟨j, by simpa [routeViews] using hjViews⟩
      obtain ⟨ipR, hIpR⟩ := expectedCpiInfosList_get v call.infosPtr (routeViews S route) hjViews
      have hViewEq : (routeViews S route)[j]'hjViews = S.slots.slotPtr (route r).1.val := by
        simp [routeViews, r]
      have hLenR : ((expectedCpiInfosList v call.infosPtr (routeViews S route))[j]'hj).dataLen.toNat =
          (c.acctOrEmpty (routeKey hn route r)).data.size := hIpR ▸ hViewEq ▸ F.prefix_len_v (route r).1
      have hDisj := serializeTx_nonDup_disj_slots c wm sg ix pid S.bounds hq
        (Nat.lt_of_lt_of_le (route r).1.isLt hn) (fun hEq => hFwd ⟨r, hEq⟩) nd
        (of_decide_eq_true (S.full ⟨(route r).1.val, Nat.lt_of_lt_of_le (route r).1.isLt hn⟩ (route r).1.isLt))
      have hInfoHi := (F.geom.shape j hj).infoHi
      constructor
      · rw [hViewEq, hLenR]
        have : 0 ≤ ABI.maxPermittedDataIncrease.toNat := Nat.zero_le _
        rw [hSizeEq] at hyHi
        dsimp only [TxSlotBundle.slotPtr, TxSlotBundle.specs, ptr, key, routeKey] at hDisj hyLo hyHi ⊢
        rcases hDisj with hL | hR
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
      · exact Or.inr (Nat.le_trans (Nat.le_trans (by omega) hInfoHi)
          (Nat.le_trans hStkLe (Nat.le_trans hSlotInfo.1 hyLo)))
  exact F.postMem ▸ hTU.trans (hUV.trans hVM)

private theorem callee_lamports_eq {resolved : List CpiAccountInfo} {j : Nat}
    (res : resolveCpiInfos u.mem (call.inv u) = some resolved) (hj : j < resolved.length)
    (hValid : ValidSerializedInput cs ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) ixLen)
    (hNd : ((cpiCalleeAccSpecs u.mem (call.inv u))[j]'(cpiCalleeAccSpecs_length res ▸ hj)).isDup = false) :
    cs.readU64 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) j + ABI.accLamportsOffset) =
      u.readU64 (resolved[j]'hj).lamportsPtr := by
  let inv := call.inv u
  let cSpecs := cpiCalleeAccSpecs u.mem inv
  have hjSpecs : j < cSpecs.length := cpiCalleeAccSpecs_length res ▸ hj
  have hVSlot := hValid.slotsValid j hjSpecs
  simp only [ValidAccSlot, hNd, Bool.false_eq_true, ↓reduceIte] at hVSlot
  have hSpecOf : cSpecs = cpiCalleeAccSpecsOf u.mem inv resolved := by
    dsimp only [cSpecs, cpiCalleeAccSpecs]
    rw [res]
  have hNdOf : ((cpiCalleeAccSpecsOf u.mem inv resolved)[j]'(hSpecOf ▸ hjSpecs)).isDup = false := by
    have hC : cSpecs[j]'hjSpecs = (cpiCalleeAccSpecsOf u.mem inv resolved)[j]'(hSpecOf ▸ hjSpecs) := by
      simp only [hSpecOf]
    exact hC ▸ hNd
  rw [hVSlot.2.2.2.2.2.2.1, show cSpecs[j]'hjSpecs = cpiCalleeAccSpec u.mem inv (resolved[j]'hj) from by
    simpa only [hSpecOf] using cpiCalleeAccSpecsOf_nonDup_eq u.mem inv resolved hj hNdOf]
  exact memReadU64_eq_readU64 ..

/-- Extract `CommittedSlot` readback for any writable forwarded callee slot `j : Fin m`. -/
theorem slot_committed
    (F : ForwardedCpi S hn route a mid v u t post cs tCal call prog cpiIx reserve ixLen)
    (j : Fin m) (hWRoute : (route j).2.1 ≠ 0) (hwMeta : metaIsWritable wm (routeKey hn route j) = true)
    (hNdCs : ((cpiCalleeAccSpecs u.mem (call.inv u))[j.val]'(by
      obtain ⟨res, _⟩ := F.ordered
      rw [cpiCalleeAccSpecs_length res, expectedCpiInfosList_length]
      simp [routeViews])).isDup = false)
    {len : UInt64} (hSz : (a.apply c.acctOrEmpty (routeKey hn route j)).data.size = len.toNat)
    (hLenMax : len ≤ MAX_ACCOUNT_DATA_LEN)
    (hImgCs : AccountImage cs (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) j.val)
      (a.apply c.acctOrEmpty (routeKey hn route j))) :
    CommittedSlot post tCal (routeKey hn route j) (S.slots.slotPtr (route j).1.val)
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) j.val)
      (a.apply c.acctOrEmpty (routeKey hn route j)) len := by
  let idx := (route j).1
  have hIdxLt : idx.val < wm.length := Nat.lt_of_lt_of_le idx.isLt hn
  let key := routeKey hn route j
  let slot := S.slots.slotPtr idx.val
  let midAcct := a.apply c.acctOrEmpty key
  obtain ⟨res, nd⟩ := F.ordered
  have hjViews : j.val < (routeViews S route).length := by simp [routeViews]
  have hjRes : j.val < (expectedCpiInfosList v call.infosPtr (routeViews S route)).length :=
    expectedCpiInfosList_length .. ▸ hjViews
  obtain ⟨ip, hIp⟩ := expectedCpiInfosList_get v call.infosPtr (routeViews S route) hjViews
  have hViewJ : (routeViews S route)[j.val]'hjViews = slot := by simp [routeViews, slot, idx]
  rw [hViewJ] at hIp
  have hW := hIp.symm ▸ F.spec.ok.writable_view (i := j.val) (w := (route j).2.1) (sg := (route j).2.2)
    (infoPtr := ip) F.spec.wire F.vRoom (AccWindow.of_inAccMem (prefix_inAccMem88 S hn idx))
    (expectedCpiMetasList_get (by simp [routeEntries, idx])) hWRoute (F.wrCaller j hWRoute hwMeta)
  have hMidEncJ := F.midEnc idx.val hIdxLt hwMeta (of_decide_eq_true (S.full ⟨idx.val, hIdxLt⟩ idx.isLt))
  have hMidLam : mid.readU64 (slot + ABI.accLamportsOffset) = midAcct.lamports := by
    simpa [readChainAcctFromSlot, TxSlotBundle.slotPtr, TxSlotBundle.specs, slot, idx, midAcct, key, routeKey]
      using congrArg ChainAcct.lamports hMidEncJ
  have hMidOwn : readPubkey mid (slot + ABI.accOwnerOffset) = midAcct.owner := by
    simpa [readChainAcctFromSlot, AccountView.ownerPtr, TxSlotBundle.slotPtr, TxSlotBundle.specs,
      slot, idx, midAcct, key, routeKey] using congrArg ChainAcct.owner hMidEncJ
  have hMidLen : mid.readU64 (slot + ABI.accDataLenOffset) = len := by
    have h := congrArg (fun x : ChainAcct => x.data.size) hMidEncJ
    simp only [readChainAcctFromSlot, readByteArray_size] at h
    exact UInt64.toNat_inj.mp (h.trans hSz)
  have hMidV : HdrEq mid v slot := HdrEq.of_avoids F.vFrame (prefix_inAccMem88 S hn idx) (fun _ _ f => f.elim)
  have hUVHdr : HdrEq v u slot :=
    HdrEq.of_avoids (W := fun _ => False) (fun p hp =>
      F.spec.wire.above p (Nat.le_trans F.vRoom (Nat.le_of_not_lt fun hlt => hp (Or.inl hlt))))
      (prefix_inAccMem88 S hn idx) (fun _ _ f => f.elim)
  have hVLam := hMidV.lamports.trans hMidLam
  have hVLen := hMidV.dataLen.trans hMidLen
  have hVOwn := hMidV.owner.trans hMidOwn
  have hInfoDataLen : ((expectedCpiInfosList v call.infosPtr (routeViews S route))[j.val]'hjRes).dataLen = len :=
    hIp ▸ hVLen
  have hSlotLam : ((expectedCpiInfosList v call.infosPtr (routeViews S route))[j.val]'hjRes).lamportsPtr =
      slot + ABI.accLamportsOffset := hIp ▸ rfl
  have hSlotLen : ((expectedCpiInfosList v call.infosPtr (routeViews S route))[j.val]'hjRes).lamportsPtr + 8 =
      slot + ABI.accDataLenOffset := hIp ▸ u64_add_assoc slot ABI.accLamportsOffset 8
  have hSlotOwn : ((expectedCpiInfosList v call.infosPtr (routeViews S route))[j.val]'hjRes).ownerPtr =
      slot + ABI.accOwnerOffset := hIp ▸ rfl
  have hSlotDat : ((expectedCpiInfosList v call.infosPtr (routeViews S route))[j.val]'hjRes).dataPtr =
      dataPtr slot := hIp ▸ rfl
  obtain ⟨hLamT, hLenT, hOwnT, hDatT⟩ := writable_slot_committed_readback
    (call := call) (resolved := expectedCpiInfosList v call.infosPtr (routeViews S route))
    (views := routeViews S route) hjRes F.spec.ok F.committed F.propEq res nd F.geom
    F.spec.wire.infos hW (hInfoDataLen ▸ hLenMax) F.validCs hNdCs F.dataFrame
    (callee_lamports_eq res hjRes F.validCs hNdCs)
    (hSlotLen.symm ▸ (hImgCs.length hSz).trans (hVLen.symm.trans hUVHdr.dataLen.symm))
    (hSlotOwn.symm ▸ hImgCs.owner.trans (hVOwn.symm.trans hUVHdr.owner.symm))
  rw [hSlotLam] at hLamT
  rw [hSlotLen] at hLenT
  rw [hSlotOwn] at hOwnT
  rw [hSlotDat, hInfoDataLen] at hDatT
  have hPostU64 (p : Ptr) : post.readU64 p = t.readU64 p := by
    rw [← memReadU64_eq_readU64, ← memReadU64_eq_readU64, F.postMem]
  have hPostOwn : readPubkey post (slot + ABI.accOwnerOffset) = readPubkey t (slot + ABI.accOwnerOffset) := by
    unfold readPubkey
    rw [hPostU64, hPostU64, hPostU64, hPostU64]
  have hMeta := a.metadata c.acctOrEmpty key
  exact ⟨(hPostU64 _).trans (hLamT.trans (hUVHdr.lamports.trans hVLam)),
    (hPostU64 _).trans (hLenT.trans (hUVHdr.dataLen.trans hVLen)),
    hPostOwn.trans (hOwnT.trans (hUVHdr.owner.trans hVOwn)),
    fun off hoff => (congrFun F.postMem _).trans (hDatT off hoff),
    hSz, hMeta.1.trans (acctOrEmpty_key c key),
    hMeta.2.2.2.symm ▸ slot_dataPtr_noWrap S hn idx.val idx.isLt⟩

end ForwardedCpi

/-! ### Top-level `CpiWriteback.of_forwarded` combinators -/

section WritebackCombinators
variable {n m : Nat} {c : Chain} {wm : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {S : StrictInput.Prefix n c wm sg ix pid} {hn : n ≤ wm.length} {route : Fin m → Fin n × UInt8 × UInt8}
  {child : Scope} {a body : Contract} {mid v u t post cs stg tCal : SvmState}
  {call : CpiCallArgs} {prog : AccountView} {cpiIx : ByteSlice} {reserve : Nat} {ixLen : UInt64}

/-- Generic `Query.CpiUpdate2.CpiWriteback` builder from a `ForwardedCpi` call:
    non-writable / unforwarded slots are automatically discharged as unchanged (`Or.inl`), while
    each writable forwarded slot receives its pre-built `CommittedSlot` proof to discharge `Or.inr`. -/
theorem CpiWriteback.of_forwarded
    (F : ForwardedCpi S hn route a mid v u t post cs tCal call prog cpiIx reserve ixLen)
    (hChildRo : ∀ q (hq : q < wm.length),
      ((txAccSpecs c wm sg)[q]'(txAccSpecs_length c wm sg ▸ hq)).isDup = false →
      (∀ j : Fin m, (route j).2.1 ≠ 0 → q ≠ (route j).1.val) →
      metaIsWritable child.metas ((wm)[q]'hq).key = false)
    (hWrSlot : ∀ (j : Fin m), (route j).2.1 ≠ 0 → metaIsWritable wm (routeKey hn route j) = true →
      (∀ (len : UInt64),
        ((cpiCalleeAccSpecs u.mem (call.inv u))[j.val]'(by
          obtain ⟨res, _⟩ := F.ordered
          rw [cpiCalleeAccSpecs_length res, expectedCpiInfosList_length]
          simp [routeViews])).isDup = false →
        (a.apply c.acctOrEmpty (routeKey hn route j)).data.size = len.toNat → len ≤ MAX_ACCOUNT_DATA_LEN →
        AccountImage cs (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) j.val)
          (a.apply c.acctOrEmpty (routeKey hn route j)) →
        CommittedSlot post tCal (routeKey hn route j) (S.slots.slotPtr (route j).1.val)
          (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) j.val)
          (a.apply c.acctOrEmpty (routeKey hn route j)) len) →
      readChainAcctFromSlot post (routeKey hn route j) (S.slots.slotPtr (route j).1.val)
        (c.acctOrEmpty (routeKey hn route j)).executable =
        body.apply (a.apply c.acctOrEmpty) (routeKey hn route j)) :
    Query.CpiUpdate2.CpiWriteback c ⟨pid, wm, sg⟩ child a body mid post := by
  intro q hq
  dsimp only
  intro wr nd
  by_cases hHit : ∃ j : Fin m, (route j).2.1 ≠ 0 ∧ q = (route j).1.val
  · obtain ⟨j, hW, hEqQ⟩ := hHit
    subst hEqQ
    exact Or.inr (hWrSlot j hW wr fun len hNdCs hSz hLenMax hImgCs =>
      F.slot_committed j hW wr hNdCs hSz hLenMax hImgCs)
  · have hNotWr : ∀ j : Fin m, (route j).2.1 ≠ 0 → q ≠ (route j).1.val :=
      fun j hW hEq => hHit ⟨j, hW, hEq⟩
    exact Or.inl ⟨hChildRo q hq nd hNotWr, F.slot_unchanged_other hq wr nd hNotWr⟩

/-- Callee-side evidence for a 2-account word-patch (2 words on `j1`, 1 word on `j2`) followed
    by an SPL Token transfer (`jSrc → jDst`) via `transferBalanceWrites`. -/
structure Words2SplCallee {n m : Nat} (c : Chain) {wm : List TxAccMeta}
    (hn : n ≤ wm.length) (route : Fin m → Fin n × UInt8 × UInt8)
    (a : Contract) (cs stg tCal : SvmState) (cSpecs : List SerializedAccSpec)
    (j1 j2 jSrc jDst : Fin m) (len1 len2 lenSrc lenDst o1a v1a o1b v1b o2 v2 amt : UInt64) : Prop where
  distinct : j1 ≠ j2 ∧ j1 ≠ jSrc ∧ j1 ≠ jDst ∧ j2 ≠ jSrc ∧ j2 ≠ jDst ∧ jSrc ≠ jDst
  wrOnly : ∀ j : Fin m, (route j).2.1 ≠ 0 → j = j1 ∨ j = j2 ∨ j = jSrc ∨ j = jDst
  sizes : (a.apply c.acctOrEmpty (routeKey hn route j1)).data.size = len1.toNat ∧
    (a.apply c.acctOrEmpty (routeKey hn route j2)).data.size = len2.toNat ∧
    (a.apply c.acctOrEmpty (routeKey hn route jSrc)).data.size = lenSrc.toNat ∧
    (a.apply c.acctOrEmpty (routeKey hn route jDst)).data.size = lenDst.toNat
  bounds : len1 ≤ MAX_ACCOUNT_DATA_LEN ∧ len2 ≤ MAX_ACCOUNT_DATA_LEN ∧
    lenSrc ≤ MAX_ACCOUNT_DATA_LEN ∧ lenDst ≤ MAX_ACCOUNT_DATA_LEN ∧
    72 ≤ lenSrc.toNat ∧ 72 ≤ lenDst.toNat ∧
    o1a.toNat + 8 ≤ len1.toNat ∧ o1b.toNat + 8 ≤ len1.toNat ∧ o2.toNat + 8 ≤ len2.toNat
  images : AccountImage cs (accPtr ACC_MEM_LO cSpecs j1.val) (a.apply c.acctOrEmpty (routeKey hn route j1)) ∧
    AccountImage cs (accPtr ACC_MEM_LO cSpecs j2.val) (a.apply c.acctOrEmpty (routeKey hn route j2)) ∧
    AccountImage cs (accPtr ACC_MEM_LO cSpecs jSrc.val) (a.apply c.acctOrEmpty (routeKey hn route jSrc)) ∧
    AccountImage cs (accPtr ACC_MEM_LO cSpecs jDst.val) (a.apply c.acctOrEmpty (routeKey hn route jDst))
  splFrame : MemStackOr stg tCal
    (transferBalanceWrites (accPtr ACC_MEM_LO cSpecs jSrc.val) (accPtr ACC_MEM_LO cSpecs jDst.val))
  debit : splBalance tCal (accPtr ACC_MEM_LO cSpecs jSrc.val) =
    splBalance stg (accPtr ACC_MEM_LO cSpecs jSrc.val) - amt
  credit : splBalance tCal (accPtr ACC_MEM_LO cSpecs jDst.val) =
    splBalance stg (accPtr ACC_MEM_LO cSpecs jDst.val) + amt
  stg1 : stg.readU64 (dataPtr (accPtr ACC_MEM_LO cSpecs j1.val) + o1a) = v1a ∧
    stg.readU64 (dataPtr (accPtr ACC_MEM_LO cSpecs j1.val) + o1b) = v1b ∧
    ∀ off, off < len1.toNat →
      (off < o1a.toNat ∨ o1a.toNat + 8 ≤ off) → (off < o1b.toNat ∨ o1b.toNat + 8 ≤ off) →
      stg.mem (dataPtr (accPtr ACC_MEM_LO cSpecs j1.val) + UInt64.ofNat off) =
        byteArrayRead (a.apply c.acctOrEmpty (routeKey hn route j1)).data off
  stg2 : stg.readU64 (dataPtr (accPtr ACC_MEM_LO cSpecs j2.val) + o2) = v2 ∧
    ∀ off, off < len2.toNat → (off < o2.toNat ∨ o2.toNat + 8 ≤ off) →
      stg.mem (dataPtr (accPtr ACC_MEM_LO cSpecs j2.val) + UInt64.ofNat off) =
        byteArrayRead (a.apply c.acctOrEmpty (routeKey hn route j2)).data off
  stgSrc : ∀ off, off < lenSrc.toNat →
    stg.mem (dataPtr (accPtr ACC_MEM_LO cSpecs jSrc.val) + UInt64.ofNat off) =
      byteArrayRead (a.apply c.acctOrEmpty (routeKey hn route jSrc)).data off
  stgDst : ∀ off, off < lenDst.toNat →
    stg.mem (dataPtr (accPtr ACC_MEM_LO cSpecs jDst.val) + UInt64.ofNat off) =
      byteArrayRead (a.apply c.acctOrEmpty (routeKey hn route jDst)).data off

/-- Specialized `CpiWriteback` builder for a 2-account word-patch + SPL Token transfer executed
    inside a committed forwarded CPI. Replaces per-handler multi-slot readback in one call. -/
theorem CpiWriteback.of_forwarded_words2_spl {j1 j2 jSrc jDst : Fin m}
    {len1 len2 lenSrc lenDst o1a v1a o1b v1b o2 v2 amt : UInt64}
    (F : ForwardedCpi S hn route a mid v u t post cs tCal call prog cpiIx reserve ixLen)
    (hChildRo : ∀ q (hq : q < wm.length),
      ((txAccSpecs c wm sg)[q]'(txAccSpecs_length c wm sg ▸ hq)).isDup = false →
      (∀ j : Fin m, (route j).2.1 ≠ 0 → q ≠ (route j).1.val) →
      metaIsWritable child.metas ((wm)[q]'hq).key = false)
    (hNdAll : ∀ j : Fin m, ((cpiCalleeAccSpecs u.mem (call.inv u))[j.val]'(by
      obtain ⟨res, _⟩ := F.ordered
      rw [cpiCalleeAccSpecs_length res, expectedCpiInfosList_length]
      simp [routeViews])).isDup = false)
    (W : Words2SplCallee c hn route a cs stg tCal (cpiCalleeAccSpecs u.mem (call.inv u))
      j1 j2 jSrc jDst len1 len2 lenSrc lenDst o1a v1a o1b v1b o2 v2 amt) :
    Query.CpiUpdate2.CpiWriteback c ⟨pid, wm, sg⟩ child a
      (.seq (.words (routeKey hn route j1) [(o1a, v1a), (o1b, v1b)])
        (.seq (.words (routeKey hn route j2) [(o2, v2)])
          (.splTransfer (a.apply c.acctOrEmpty) (routeKey hn route jSrc) (routeKey hn route jDst) amt)))
      mid post := by
  let cSpecs := cpiCalleeAccSpecs u.mem (call.inv u)
  let k1 := routeKey hn route j1
  let k2 := routeKey hn route j2
  let kSrc := routeKey hn route jSrc
  let kDst := routeKey hn route jDst
  let midDb := a.apply c.acctOrEmpty
  obtain ⟨res, _⟩ := F.ordered
  have hCLen (j : Fin m) : j.val < cSpecs.length := by
    dsimp only [cSpecs]
    rw [cpiCalleeAccSpecs_length res, expectedCpiInfosList_length]
    simp [routeViews]
  have hKeyNe {x y : Fin m} (hne : x ≠ y) : routeKey hn route x ≠ routeKey hn route y :=
    txAccSpecs_nonDup_key_ne c wm sg
      (Nat.lt_of_lt_of_le (route x).1.isLt hn) (Nat.lt_of_lt_of_le (route y).1.isLt hn)
      (fun hEq => hne (F.routeInj (Fin.ext hEq)))
      (of_decide_eq_true (S.full ⟨_, Nat.lt_of_lt_of_le (route x).1.isLt hn⟩ (route x).1.isLt))
      (of_decide_eq_true (S.full ⟨_, Nat.lt_of_lt_of_le (route y).1.isLt hn⟩ (route y).1.isLt))
  obtain ⟨h12, h1S, h1D, h2S, h2D, hSD⟩ := W.distinct
  obtain ⟨hSz1, hSz2, hSzSrc, hSzDst⟩ := W.sizes
  obtain ⟨hMax1, hMax2, hMaxSrc, hMaxDst, hSrcGe, hDstGe, hFit1a, hFit1b, hFit2⟩ := W.bounds
  obtain ⟨hImg1, hImg2, hImgSrc, hImgDst⟩ := W.images
  have hK12 : k1 ≠ k2 := hKeyNe h12
  have hK1S : k1 ≠ kSrc := hKeyNe h1S
  have hK1D : k1 ≠ kDst := hKeyNe h1D
  have hK2S : k2 ≠ kSrc := hKeyNe h2S
  have hK2D : k2 ≠ kDst := hKeyNe h2D
  have hKSD : kSrc ≠ kDst := hKeyNe hSD
  have hLen1Cs := hImg1.length hSz1
  have hLen2Cs := hImg2.length hSz2
  have hLenSrcCs := hImgSrc.length hSzSrc
  have hLenDstCs := hImgDst.length hSzDst
  have hSrcGeCs : 72 ≤ (cs.readU64 (accPtr ACC_MEM_LO cSpecs jSrc.val + ABI.accDataLenOffset)).toNat :=
    hLenSrcCs.symm ▸ hSrcGe
  have hDstGeCs : 72 ≤ (cs.readU64 (accPtr ACC_MEM_LO cSpecs jDst.val + ABI.accDataLenOffset)).toNat :=
    hLenDstCs.symm ▸ hDstGe
  have hOtherWord {j : Fin m} {len o : UInt64} (hneS : j ≠ jSrc) (hneD : j ≠ jDst)
      (hLenJ : cs.readU64 (accPtr ACC_MEM_LO cSpecs j.val + ABI.accDataLenOffset) = len)
      (hFit : o.toNat + 8 ≤ len.toNat) :
      tCal.readU64 (dataPtr (accPtr ACC_MEM_LO cSpecs j.val) + o) =
        stg.readU64 (dataPtr (accPtr ACC_MEM_LO cSpecs j.val) + o) := by
    have hLenLt : len.toNat < 2 ^ 64 := len.toNat_lt
    rw [← memReadU64_eq_readU64, ← memReadU64_eq_readU64]
    refine CpiCommitted.word_eq fun r hr => ?_
    rw [dataPtr_add_ofNat_eq hr (by omega)]
    exact transferBalanceWrites_disj_other F.validCs (hCLen jSrc) (hCLen jDst) (hCLen j)
      (hNdAll jSrc) (hNdAll jDst) (hNdAll j) hSrcGeCs hDstGeCs W.splFrame
      (fun h => hneS (Fin.ext h)) (fun h => hneD (Fin.ext h)) hLenJ (by omega)
  have hPreSrc : (Contract.words k2 [(o2, v2)]).apply ((Contract.words k1 [(o1a, v1a), (o1b, v1b)]).apply midDb) kSrc =
      midDb kSrc := by rw [words_apply_other k2 kSrc _ _ hK2S.symm, words_apply_other k1 kSrc _ _ hK1S.symm]
  have hPreDst : (Contract.words k2 [(o2, v2)]).apply ((Contract.words k1 [(o1a, v1a), (o1b, v1b)]).apply midDb) kDst =
      midDb kDst := by rw [words_apply_other k2 kDst _ _ hK2D.symm, words_apply_other k1 kDst _ _ hK1D.symm]
  have hSplEq : Contract.splTransfer midDb kSrc kDst amt =
      Contract.splTransfer
        ((Contract.words k2 [(o2, v2)]).apply ((Contract.words k1 [(o1a, v1a), (o1b, v1b)]).apply midDb))
        kSrc kDst amt := by simp only [Contract.splTransfer, hPreSrc, hPreDst]
  let bodyC : Contract :=
    .seq (.words k1 [(o1a, v1a), (o1b, v1b)]) (.seq (.words k2 [(o2, v2)]) (.splTransfer midDb kSrc kDst amt))
  refine CpiWriteback.of_forwarded F hChildRo fun j hW _ mkCom => ?_
  rcases W.wrOnly j hW with hEq | hEq | hEq | hEq
  · subst j
    rw [← (a.metadata c.acctOrEmpty k1).2.2.1]
    refine (slot_committed_words_two (mkCom len1 (hNdAll j1) hSz1 hMax1 hImg1) hFit1a hFit1b
      ((hOtherWord h1S h1D hLen1Cs hFit1a).trans W.stg1.1)
      ((hOtherWord h1S h1D hLen1Cs hFit1b).trans W.stg1.2.1) fun off hoff hOut1 hOut2 =>
        (transferBalanceWrites_disj_other F.validCs (hCLen jSrc) (hCLen jDst) (hCLen j1)
          (hNdAll jSrc) (hNdAll jDst) (hNdAll j1) hSrcGeCs hDstGeCs W.splFrame
          (fun h => h1S (Fin.ext h)) (fun h => h1D (Fin.ext h)) hLen1Cs hoff).trans
          (W.stg1.2.2 off hoff hOut1 hOut2)).trans ?_
    change _ = bodyC.apply midDb k1
    simp only [bodyC, Contract.apply]
    rw [hSplEq, Contract.splTransfer_apply_other hK1S hK1D, words_apply_other k2 k1 _ _ hK12, words_apply_two]
  · subst j
    rw [← (a.metadata c.acctOrEmpty k2).2.2.1]
    refine (slot_committed_words_one (mkCom len2 (hNdAll j2) hSz2 hMax2 hImg2) hFit2
      ((hOtherWord h2S h2D hLen2Cs hFit2).trans W.stg2.1) fun off hoff hOut =>
        (transferBalanceWrites_disj_other F.validCs (hCLen jSrc) (hCLen jDst) (hCLen j2)
          (hNdAll jSrc) (hNdAll jDst) (hNdAll j2) hSrcGeCs hDstGeCs W.splFrame
          (fun h => h2S (Fin.ext h)) (fun h => h2D (Fin.ext h)) hLen2Cs hoff).trans
          (W.stg2.2 off hoff hOut)).trans ?_
    change _ = bodyC.apply midDb k2
    simp only [bodyC, Contract.apply]
    rw [hSplEq, Contract.splTransfer_apply_other hK2S hK2D, words_apply_one, words_apply_other k1 k2 _ _ hK12.symm]
  · subst j
    rw [← (a.metadata c.acctOrEmpty kSrc).2.2.1]
    refine (slot_committed_spl_debit (mkCom lenSrc (hNdAll jSrc) hSzSrc hMaxSrc hImgSrc)
      F.validCs (hCLen jSrc) (hCLen jDst) (hNdAll jSrc) (hNdAll jDst) hSrcGe hLenSrcCs hDstGeCs
      W.splFrame W.debit W.stgSrc).trans ?_
    change _ = bodyC.apply midDb kSrc
    simp only [bodyC, Contract.apply]
    rw [hSplEq, Contract.splTransfer_apply_src hKSD, hPreSrc]
  · subst j
    rw [← (a.metadata c.acctOrEmpty kDst).2.2.1]
    refine (slot_committed_spl_credit (mkCom lenDst (hNdAll jDst) hSzDst hMaxDst hImgDst)
      F.validCs (hCLen jSrc) (hCLen jDst) (hNdAll jSrc) (hNdAll jDst) hDstGe hSrcGeCs hLenDstCs
      W.splFrame W.credit W.stgDst).trans ?_
    change _ = bodyC.apply midDb kDst
    simp only [bodyC, Contract.apply]
    rw [hSplEq, Contract.splTransfer_apply_dst hKSD, hPreDst]

end WritebackCombinators

/-! ### Non-vacuous concrete regression witness -/

section Regression

private def regProg : Pubkey := ⟨99, 0, 0, 0⟩
private def regKey0 : Pubkey := ⟨1, 0, 0, 0⟩
private def regKey1 : Pubkey := ⟨2, 0, 0, 0⟩

private def regAcct (k : Pubkey) (val : UInt64) : ChainAcct :=
  { key := k, owner := regProg, lamports := 1000
    data := ⟨(u64ToLeBytes val).toArray⟩, executable := false }

private def regChain : Chain where
  accts k :=
    if k = regKey0 then some (regAcct regKey0 10)
    else if k = regKey1 then some (regAcct regKey1 20)
    else none
  keysConsistent k a h := by
    by_cases h0 : k = regKey0
    · subst h0
      simp only [↓reduceIte, Option.some.injEq] at h
      exact h ▸ rfl
    · by_cases h1 : k = regKey1
      · subst h1
        simp only [h0, ↓reduceIte, Option.some.injEq] at h
        exact h ▸ rfl
      · simp [h0, h1] at h

private def regMetas : List TxAccMeta :=
  [{ key := regKey0, isWritable := true }, { key := regKey1, isWritable := true }]

private def regRoute : Fin 1 → Fin 2 × UInt8 × UInt8 := fun _ => (⟨0, by decide⟩, 1, 0)

private def regChildScope : Scope :=
  { program := regProg, metas := [{ key := regKey0, isWritable := true }], signers := [] }

/-- Non-vacuous regression witness exercising `CpiWriteback.of_forwarded` and
    `slot_committed_words_one` on a 2-slot caller chain where slot 0 is forwarded as writable
    and patched to `42`, while unforwarded slot 1 stays unchanged at `20`. -/
private theorem reg_of_forwarded_witness
    (S : StrictInput.Prefix 2 regChain regMetas [] ByteArray.empty regProg)
    {mid v u t post cs tCal : SvmState} {call : CpiCallArgs} {prog : AccountView}
    {cpiIx : ByteSlice} {reserve : Nat} {ixLen : UInt64}
    (F : ForwardedCpi S (by decide : 2 ≤ regMetas.length) regRoute
      (.words regKey1 [(0, 20)]) mid v u t post cs tCal call prog cpiIx reserve ixLen)
    (hNd0 : ((cpiCalleeAccSpecs u.mem (call.inv u))[0]'(by
      obtain ⟨res, _⟩ := F.ordered
      rw [cpiCalleeAccSpecs_length res, expectedCpiInfosList_length]
      simp [routeViews])).isDup = false)
    (hImg0 : AccountImage cs (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 0)
      ((Contract.words regKey1 [(0, 20)]).apply regChain.acctOrEmpty regKey0))
    (hPatched : tCal.readU64
      (dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 0) + 0) = 42) :
    Query.CpiUpdate2.CpiWriteback regChain ⟨regProg, regMetas, []⟩ regChildScope
      (.words regKey1 [(0, 20)]) (.words regKey0 [(0, 42)]) mid post := by
  have hNe01 : regKey0 ≠ regKey1 := by decide
  refine CpiWriteback.of_forwarded F ?_ ?_
  · intro q hq _ hNotWr
    have hq0 : q ≠ 0 := hNotWr ⟨0, by decide⟩ (by decide)
    have hq1 : q = 1 := by
      have : q < 2 := hq
      omega
    subst hq1
    simp [regChildScope, regMetas, metaIsWritable, hNe01]
  · intro j _ _ mkCom
    have hj : j = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt)
    subst hj
    have hK0 : routeKey (by decide : 2 ≤ regMetas.length) regRoute ⟨0, by decide⟩ = regKey0 := rfl
    have hMid0 : (Contract.words regKey1 [(0, 20)]).apply regChain.acctOrEmpty regKey0 =
        regAcct regKey0 10 := by
      rw [words_apply_other regKey1 regKey0 _ _ hNe01]
      simp [regChain, Chain.acctOrEmpty]
    have hSz0 : ((Contract.words regKey1 [(0, 20)]).apply regChain.acctOrEmpty regKey0).data.size =
        (8 : UInt64).toNat := hMid0 ▸ rfl
    have hPost := slot_committed_words_one (mkCom 8 hNd0 hSz0 (by decide) hImg0)
      (o1 := 0) (v1 := 42) (by decide) hPatched fun off hoff hOut => by
        have : (8 : UInt64).toNat = 8 := rfl
        have : (0 : UInt64).toNat = 0 := rfl
        omega
    rw [hK0] at hPost ⊢
    rw [← ((Contract.words regKey1 [(0, 20)]).metadata regChain.acctOrEmpty regKey0).2.2.1]
    exact hPost.trans (words_apply_one regKey0 0 42 _).symm

end Regression

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.HandlerCpiForwarded.")

end LeanSVM.Verify.HandlerCpiForwarded
