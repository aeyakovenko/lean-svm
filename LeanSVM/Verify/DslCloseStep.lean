import LeanSVM.Verify.DslCloseSilent
import LeanSVM.Verify.DslPostStage
import LeanSVM.Verify.DslLifecycle

/-!
# LeanSVM.Verify.DslCloseStep

Composable cursor-level account-close steps (`lean-svm#141`):
- `closeAccountStep`, `closeAccountTombstoneStep`, `closeAccountIf`
- Exact post-state (`closePostState`, `closeIfPostState`), `StageMetaEq` + zero-log preservation,
  `MemStackOr` dirty-footprint frames (`closePostState_memStackOr`, `closeIfPostState_memStackOr`),
  and generalized `encode_lamports_close` lifting any intermediate `AccountDb` encoding across a
  close drain.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslCloseExt

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslCloseSilent LeanSVM.Verify.DslPostStage LeanSVM.Verify.DslLifecycle
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward TxCommitFrame

@[inline] def closeAccountStep (target dest : AccountView) (clearFields : LeanSVM.Writes) :
    SolanaM Unit := do
  let lam ← AccountView.lamports target
  let dstLam ← AccountView.lamports dest
  let total ← checkedAdd64 dstLam lam
  clearFields.emit (AccountView.dataPtr target)
    (VerifiedCloseHandlerSilent.tailSilent target dest total)

@[inline] def closeAccountTombstoneStep (target dest : AccountView)
    (clearFields : LeanSVM.Writes) (tombstoneOff tombstone : UInt64)
    (_hNz : tombstone ≠ 0) : SolanaM Unit :=
  closeAccountStep target dest (writesSnoc clearFields tombstoneOff tombstone)

@[inline] def closeAccountIf (cond : Bool) (target dest : AccountView)
    (clearFields elseFields : LeanSVM.Writes) : SolanaM Unit :=
  if cond then closeAccountStep target dest clearFields
  else elseFields.emit (AccountView.dataPtr target) (pure ())

def closePostState (target dest : AccountView) (fs : Contract.Words)
    (lam dstLam : UInt64) (s : SvmState) : SvmState :=
  ((Contract.writeWords (AccountView.dataPtr target) s fs).writeU64
    (dest + ABI.accLamportsOffset) (dstLam + lam)).writeU64
    (target + ABI.accLamportsOffset) 0

def closeIfPostState (cond : Bool) (target dest : AccountView)
    (closeFs elseFs : Contract.Words) (lam dstLam : UInt64) (s : SvmState) : SvmState :=
  if cond then closePostState target dest closeFs lam dstLam s
  else Contract.writeWords (AccountView.dataPtr target) s elseFs

private theorem writeU64_metaEq (s : SvmState) (p v : UInt64) :
    StageMetaEq s (s.writeU64 p v) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem closePostState_metaEq (target dest : AccountView) (fs : Contract.Words)
    (lam dstLam : UInt64) (s : SvmState) :
    StageMetaEq s (closePostState target dest fs lam dstLam s) :=
  StageMetaEq.trans (writeWords_metaEq (AccountView.dataPtr target) fs s)
    (StageMetaEq.trans (writeU64_metaEq _ _ _) (writeU64_metaEq _ _ _))

theorem closePostState_logs (target dest : AccountView) (fs : Contract.Words)
    (lam dstLam : UInt64) (s : SvmState) :
    (closePostState target dest fs lam dstLam s).logs = s.logs := by
  unfold closePostState
  simp only [SvmState.writeU64]
  induction fs generalizing s with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem closeAccountStep_ok {target dest : AccountView} {clearFields : LeanSVM.Writes}
    {s : SvmState} {lam dstLam : UInt64}
    (hLamT : AccountView.lamports target s = .ok lam s)
    (hLamD : AccountView.lamports dest s = .ok dstLam s)
    (hNoOv : dstLam.toNat + lam.toNat < 2 ^ 64) :
    closeAccountStep target dest clearFields s =
      .ok () (closePostState target dest clearFields.words lam dstLam s) := by
  unfold closeAccountStep
  simp only [Bind.bind, SolanaM.bind, hLamT, hLamD, checkedAdd64, SolanaM.require,
    decide_eq_true_eq, u64_add_ge_self_iff, hNoOv, ↓reduceIte, Pure.pure, SolanaM.pure]
  rw [congrFun (clearFields.valid _ _) s, VerifiedCloseHandlerSilent.wordStores_tailSilent_eq]
  rfl

theorem closeAccountStep_overflow {target dest : AccountView} {clearFields : LeanSVM.Writes}
    {s : SvmState} {lam dstLam : UInt64}
    (hLamT : AccountView.lamports target s = .ok lam s)
    (hLamD : AccountView.lamports dest s = .ok dstLam s)
    (hOv : ¬ dstLam.toNat + lam.toNat < 2 ^ 64) :
    closeAccountStep target dest clearFields s = .err Err.arithmeticOverflow s := by
  unfold closeAccountStep
  simp only [Bind.bind, SolanaM.bind, hLamT, hLamD, checkedAdd64, SolanaM.require,
    decide_eq_true_eq, u64_add_ge_self_iff, hOv, ↓reduceIte]
  rfl

theorem closeAccountStep_ok_iff {target dest : AccountView} {clearFields : LeanSVM.Writes}
    {s post : SvmState} {lam dstLam : UInt64}
    (hLamT : AccountView.lamports target s = .ok lam s)
    (hLamD : AccountView.lamports dest s = .ok dstLam s) :
    closeAccountStep target dest clearFields s = .ok () post ↔
      dstLam.toNat + lam.toNat < 2 ^ 64 ∧
      post = closePostState target dest clearFields.words lam dstLam s := by
  by_cases hNoOv : dstLam.toNat + lam.toNat < 2 ^ 64
  · rw [closeAccountStep_ok hLamT hLamD hNoOv]
    exact ⟨fun h => (by cases h
                        exact ⟨hNoOv, rfl⟩), fun ⟨_, h⟩ => (by rw [h])⟩
  · rw [closeAccountStep_overflow hLamT hLamD hNoOv]
    exact ⟨fun h => (by cases h), fun ⟨h, _⟩ => absurd h hNoOv⟩

theorem closeAccountIf_ok_iff {cond : Bool} {target dest : AccountView}
    {clearFields elseFields : LeanSVM.Writes} {s post : SvmState} {lam dstLam : UInt64}
    (hLamT : cond = true → AccountView.lamports target s = .ok lam s)
    (hLamD : cond = true → AccountView.lamports dest s = .ok dstLam s) :
    closeAccountIf cond target dest clearFields elseFields s = .ok () post ↔
      (cond = true → dstLam.toNat + lam.toNat < 2 ^ 64) ∧
      post = closeIfPostState cond target dest clearFields.words elseFields.words lam dstLam s := by
  cases cond with
  | true =>
    simp only [closeAccountIf, closeIfPostState, ↓reduceIte, forall_const]
    exact closeAccountStep_ok_iff (hLamT rfl) (hLamD rfl)
  | false =>
    simp only [closeAccountIf, closeIfPostState, Bool.false_eq_true, ↓reduceIte,
      false_implies, true_and]
    rw [congrFun (elseFields.valid _ _) s, wordStores_eq]
    exact ⟨fun h => (by cases h
                        rfl), fun h => (by rw [h]
                                           rfl)⟩

theorem closePostState_memStackOr {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {b : TxSlotBundle c ms sg ix pid ms.length}
    {i j : Fin ms.length} {fs : Contract.Words} {lam dstLam : UInt64} (s : SvmState)
    (hi : b.nonDup i = true) (hj : b.nonDup j = true)
    (hFit : Contract.Fits (b.acct i).data.size fs) :
    MemStackOr s (closePostState (b.slotPtr i) (b.slotPtr j) fs lam dstLam s)
      (Query.Close.dirty b i j) := by
  let t1 := Contract.writeWords (b.dataPtr i) s fs
  have hW1 : MemStackOr s t1 (dirtyData b [i]) := writeWords_memStackOr s hi hFit
  have hW2 : MemStackOr t1 (t1.writeU64 (b.slotPtr j + ABI.accLamportsOffset) (dstLam + lam))
      (inSpan (b.slotPtr j + ABI.accLamportsOffset) 8) :=
    (fwd_rawStoreU64 _ _ t1 (Contract.lamports_bound (s := ⟨pid, ms, sg⟩) (b := b) hj).2).mem
  have hW3 : MemStackOr (t1.writeU64 (b.slotPtr j + ABI.accLamportsOffset) (dstLam + lam))
      (closePostState (b.slotPtr i) (b.slotPtr j) fs lam dstLam s)
      (inSpan (b.slotPtr i + ABI.accLamportsOffset) 8) :=
    (fwd_rawStoreU64 _ 0 _ (Contract.lamports_bound (s := ⟨pid, ms, sg⟩) (b := b) hi).2).mem
  exact ((hW1.trans hW2).trans hW3).weaken fun _ hx => by
    rcases hx with (hD | hJ) | hI
    · exact Or.inl hD
    · exact Or.inr (Or.inr hJ)
    · exact Or.inr (Or.inl hI)

theorem closeIfPostState_memStackOr {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {b : TxSlotBundle c ms sg ix pid ms.length}
    {i j : Fin ms.length} {cond : Bool} {closeFs elseFs : Contract.Words}
    {lam dstLam : UInt64} (s : SvmState)
    (hi : b.nonDup i = true) (hj : b.nonDup j = true)
    (hFitC : cond = true → Contract.Fits (b.acct i).data.size closeFs)
    (hFitE : cond = false → Contract.Fits (b.acct i).data.size elseFs) :
    MemStackOr s (closeIfPostState cond (b.slotPtr i) (b.slotPtr j) closeFs elseFs lam dstLam s)
      (Query.Close.dirty b i j) := by
  cases cond with
  | true => exact closePostState_memStackOr s hi hj (hFitC rfl)
  | false => exact (writeWords_memStackOr s hi (hFitE rfl)).weaken fun _ hx => Or.inl hx

private theorem not_in_lam_slot {c : Chain} {s : Scope} {ix : ByteArray}
    {b : TxSlotBundle c s.metas s.signers ix s.program s.metas.length}
    {q r : Fin s.metas.length} (hq : b.nonDup q = true) (hr : b.nonDup r = true) {x : Ptr}
    (inQ : (b.slotPtr q).toNat ≤ x.toNat ∧
      x.toNat < (b.slotPtr q).toNat + 88 + (b.acct q).data.size + ABI.maxPermittedDataIncrease.toNat)
    (off : q = r → x.toNat < (b.slotPtr q).toNat + 72 ∨ (b.slotPtr q).toNat + 80 ≤ x.toNat) :
    ¬ inSpan (b.slotPtr r + ABI.accLamportsOffset) 8 x := by
  have h72 := (Contract.lamports_bound (s := s) hr).1
  intro hx
  unfold inSpan at hx
  rw [h72] at hx
  change _ ≤ x.toNat ∧ x.toNat < _ + 8 at hx
  by_cases eq : q = r
  · have h := off eq
    subst eq
    omega
  · have disj := slotDisjoint eq hq hr
    unfold SlotDisjoint at disj
    omega

/-- Generalized close lamport-drain encoding theorem: lifts ANY intermediate `Encodes c s db1 t1`
    whose data lengths are unchanged across the two lamport writes `dest += lam`, `target := 0`. -/
theorem encode_lamports_close {c : Chain} {s : Scope} {ix : ByteArray}
    {b : TxSlotBundle c s.metas s.signers ix s.program s.metas.length}
    {i j : Fin s.metas.length} {db1 : AccountDb} {t1 post : SvmState}
    (hi : b.nonDup i = true) (hj : b.nonDup j = true) (neKey : b.key i ≠ b.key j)
    (enc1 : Contract.Encodes c s db1 t1)
    (hLenUnch : ∀ q : Fin s.metas.length,
      (canonical b.hB s.program).nonDup q = true →
      t1.readU64 ((canonical b.hB s.program).slotPtr q + ABI.accDataLenOffset) =
        UInt64.ofNat ((canonical b.hB s.program).acct q).data.size)
    (done : post.mem = ((t1.writeU64 (b.slotPtr j + ABI.accLamportsOffset)
      ((db1 (b.key j)).lamports + (db1 (b.key i)).lamports)).writeU64
      (b.slotPtr i + ABI.accLamportsOffset) 0).mem) :
    Contract.Encodes c s
      ((Contract.transfer (b.key i) (b.key j) (db1 (b.key i)).lamports).apply db1) post := by
  let all := canonical b.hB s.program
  have neFin : i ≠ j := fun h => neKey (congrArg b.key h)
  have allNdI : all.nonDup i = true := by simp [all, canonical, b.hNonDup i hi]
  have allNdJ : all.nonDup j = true := by simp [all, canonical, b.hNonDup j hj]
  have limI := (Contract.lamports_bound (s := s) hi).2
  have limJ := (Contract.lamports_bound (s := s) hj).2
  have agree (x) (ni : ¬ inSpan (b.slotPtr i + ABI.accLamportsOffset) 8 x)
      (nj : ¬ inSpan (b.slotPtr j + ABI.accLamportsOffset) 8 x) : post.mem x = t1.mem x := by
    rw [done, mem_writeU64_outside_span _ _ _ _ limI ni, mem_writeU64_outside_span _ _ _ _ limJ nj]
  intro qIdx hq _ wr full
  let q : Fin s.metas.length := ⟨qIdx, hq⟩
  have nd : all.nonDup q = true := by simp [all, canonical, q, full]
  have infoQ := (all.slot_info nd).2.1
  have eq1 : readChainAcctFromSlot t1 (all.key q) (all.slotPtr q) (all.acct q).executable =
      db1 (all.key q) := enc1 qIdx hq wr full
  have len1 : t1.readU64 (all.slotPtr q + ABI.accDataLenOffset) = UInt64.ofNat (all.acct q).data.size :=
    hLenUnch q nd
  have rangeEq (base w : UInt64) (disj : base.toNat + w.toNat ≤ 72 ∨ 80 ≤ base.toNat)
      (fit : base.toNat + w.toNat ≤ 88 + (all.acct q).data.size + ABI.maxPermittedDataIncrease.toNat) :
      memEqRange post.mem t1.mem (all.slotPtr q + base) w := by
    intro x hx
    unfold inSpan at hx
    rw [u64_add_toNat_noWrap (by omega)] at hx
    exact agree x (not_in_lam_slot (s := s) nd allNdI ⟨by omega, by omega⟩ fun _ => by omega)
      (not_in_lam_slot (s := s) nd allNdJ ⟨by omega, by omega⟩ fun _ => by omega)
  have addBound (base : UInt64) (w : Nat)
      (fit : base.toNat + w ≤ 88 + (all.acct q).data.size + ABI.maxPermittedDataIncrease.toNat) :
      (all.slotPtr q + base).toNat + w ≤ 2 ^ 64 := by
    rw [u64_add_toNat_noWrap (by omega)]
    omega
  have ownerEq := readPubkey_eq_of_memEqRange
    (addBound ABI.accOwnerOffset 32 (by change 40 + 32 ≤ _
                                        omega))
    (rangeEq ABI.accOwnerOffset 32 (.inl (by decide)) (by change 40 + 32 ≤ _
                                                          omega))
  have lenEq := readU64_eq_of_memEqRange
    (addBound ABI.accDataLenOffset 8 (by change 80 + 8 ≤ _
                                         omega))
    (rangeEq ABI.accDataLenOffset 8 (.inr (by decide)) (by change 80 + 8 ≤ _
                                                           omega))
  have dataEq : readByteArray post (all.slotPtr q + ABI.accDataOffset)
      (post.readU64 (all.slotPtr q + ABI.accDataLenOffset)).toNat =
      readByteArray t1 (all.slotPtr q + ABI.accDataOffset)
      (t1.readU64 (all.slotPtr q + ABI.accDataLenOffset)).toNat := by
    rw [lenEq, len1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    apply byteArray_ext_of_read_eq (by rw [readByteArray_size, readByteArray_size])
    intro k hk
    rw [readByteArray_size] at hk
    rw [byteArrayRead_readByteArray _ _ _ _ hk, byteArrayRead_readByteArray _ _ _ _ hk]
    have hD : (all.slotPtr q + ABI.accDataOffset).toNat = (all.slotPtr q).toNat + 88 :=
      u64_add_toNat_noWrap (by change _ + 88 < _
                               omega)
    have h88 : (all.slotPtr q + ABI.accDataOffset + UInt64.ofNat k).toNat = (all.slotPtr q).toNat + 88 + k := by
      rw [u64_add_ofNat_toNat_noWrap (by omega), hD]
    exact agree _ (not_in_lam_slot (s := s) nd allNdI ⟨by omega, by omega⟩ fun _ => by omega)
      (not_in_lam_slot (s := s) nd allNdJ ⟨by omega, by omega⟩ fun _ => by omega)
  have lamEq : post.readU64 (all.slotPtr q + ABI.accLamportsOffset) =
      ((Contract.transfer (b.key i) (b.key j) (db1 (b.key i)).lamports).apply db1 (all.key q)).lamports := by
    by_cases hqi : q = i
    · subst hqi
      change post.readU64 (b.slotPtr q + ABI.accLamportsOffset) = _
      rw [(readU64_eq_of_mem_eq (fun _ _ => congrFun done _)).trans (readU64_writeU64_same' _ _ _)]
      simp [Contract.apply, TxSlotBundle.key, TxSlotBundle.accMeta]
    · have neKi : all.key q ≠ b.key i := fun e => hqi (Fin.ext
        (txAccSpecs_nonDup_unique c s.metas s.signers q.isLt i.isLt (all.hNonDup q nd) (b.hNonDup i hi) e))
      by_cases hqj : q = j
      · subst hqj
        have disj := slotDisjoint neFin allNdI nd
        have disjIJ : spansDisjoint (all.slotPtr i + ABI.accLamportsOffset) 8
            (all.slotPtr q + ABI.accLamportsOffset) 8 := by
          unfold spansDisjoint
          unfold SlotDisjoint at disj
          rw [(Contract.lamports_bound (s := s) allNdI).1, (Contract.lamports_bound (s := s) nd).1]
          change _ + 8 ≤ _ ∨ _ + 8 ≤ _
          omega
        change post.readU64 (b.slotPtr q + ABI.accLamportsOffset) = _
        rw [readU64_eq_of_mem_eq (fun _ _ => congrFun done _),
          readU64_writeU64_disjoint_span _ _ _ _ limI limJ disjIJ, readU64_writeU64_same' _ _ _]
        have hNeKey : s.metas[q.val].key ≠ s.metas[i.val].key := neKi
        simp [Contract.apply, hNeKey, TxSlotBundle.key, TxSlotBundle.accMeta]
      · have neKj : all.key q ≠ b.key j := fun e => hqj (Fin.ext
          (txAccSpecs_nonDup_unique c s.metas s.signers q.isLt j.isLt (all.hNonDup q nd) (b.hNonDup j hj) e))
        have rQ : post.readU64 (all.slotPtr q + ABI.accLamportsOffset) =
            t1.readU64 (all.slotPtr q + ABI.accLamportsOffset) :=
          readU64_eq_of_memEqRange (addBound ABI.accLamportsOffset 8 (by change 72 + 8 ≤ _
                                                                         omega))
            fun x hx => by
              unfold inSpan at hx
              rw [(Contract.lamports_bound (s := s) nd).1] at hx
              change _ ≤ x.toNat ∧ x.toNat < _ + 8 at hx
              exact agree x (not_in_lam_slot (s := s) nd allNdI ⟨by omega, by omega⟩ fun e => (hqi e).elim)
                (not_in_lam_slot (s := s) nd allNdJ ⟨by omega, by omega⟩ fun e => (hqj e).elim)
        have l1 : t1.readU64 (all.slotPtr q + ABI.accLamportsOffset) = (db1 (all.key q)).lamports :=
          congrArg ChainAcct.lamports eq1
        rw [rQ, l1]
        simp [Contract.apply, neKi, neKj]
  have sameFields : readChainAcctFromSlot post (all.key q) (all.slotPtr q) (all.acct q).executable =
      { readChainAcctFromSlot t1 (all.key q) (all.slotPtr q) (all.acct q).executable with
        lamports := post.readU64 (all.slotPtr q + ABI.accLamportsOffset) } := by
    unfold readChainAcctFromSlot AccountView.ownerPtr AccountView.dataPtr
    dsimp only
    rw [ownerEq, dataEq]
  change readChainAcctFromSlot post (all.key q) (all.slotPtr q) (all.acct q).executable =
    ((Contract.transfer (b.key i) (b.key j) (db1 (b.key i)).lamports).apply db1 (all.key q))
  rw [sameFields, eq1, lamEq]
  simp only [Contract.apply]
  split
  · rfl
  · split
    all_goals rfl

end LeanSVM.Verify.DslCloseExt

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslCloseExt."
