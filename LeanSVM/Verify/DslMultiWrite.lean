import LeanSVM.Verify.VerifiedHandler
import LeanSVM.Verify.HandlerCpiWriteback
import LeanSVM.Verify.DslEvent

/-!
Generic multi-account validated updates (`UpdateN`, `VerifiedHandlerN`) for arbitrary `k : Nat`
targets, plus zero-allocation `Update3`/`Update4` and `VerifiedHandler3`/`VerifiedHandler4`
builders (`mk3`, `mk4`) for 3- and 4-target Core ops (e.g., two portfolios + market + dex).
For every concrete `k`, `emitTargets k` unfolds by `rfl` to straight-line `storeU64` + `log64`.
-/
namespace LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward
open LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.VerifiedHandler

/-! ### 1. Generic `k`-Target Helpers & Compositional Encoding Engine -/

@[inline] def emitTargets {ι : Type} : (k : Nat) → (Fin k → ι) → (Fin k → LeanSVM.Writes) →
    Cursor ι → SolanaM Unit → SolanaM Unit
  | 0, _, _, _, done => done
  | k + 1, ts, fs, p, done => (fs 0).emit (AccountView.dataPtr (p.slot (ts 0)))
      (emitTargets k (fun i => ts i.succ) (fun i => fs i.succ) p done)
def wordStoresN : (k : Nat) → (Fin k → Ptr) → (Fin k → Contract.Words) → SolanaM Unit → SolanaM Unit
  | 0, _, _, done => done
  | k + 1, ps, fs, done =>
      wordStores (ps 0) (fs 0) (wordStoresN k (fun i => ps i.succ) (fun i => fs i.succ) done)
def writeWordsN : (k : Nat) → (Fin k → Ptr) → (Fin k → Contract.Words) → SvmState → SvmState
  | 0, _, _, st => st
  | k + 1, ps, fs, st =>
      writeWordsN k (fun i => ps i.succ) (fun i => fs i.succ) (Contract.writeWords (ps 0) st (fs 0))
def contractNGo : (k : Nat) → (Fin k → Pubkey) → (Fin k → Contract.Words) → Contract → Contract
  | 0, _, _, acc => acc
  | k + 1, ks, fs, acc =>
      contractNGo k (fun i => ks i.succ) (fun i => fs i.succ) (.seq acc (.words (ks 0) (fs 0)))
def contractN (k : Nat) (ks : Fin k → Pubkey) (fs : Fin k → Contract.Words) : Contract :=
  contractNGo k ks fs (.require true)
def slotsListN {α : Type} : (k : Nat) → (Fin k → α) → List α
  | 0, _ => []
  | k + 1, f => f 0 :: slotsListN k (fun i => f i.succ)
theorem emitTargets_valid {ι : Type} : ∀ (k : Nat) (ts : Fin k → ι) (fs : Fin k → LeanSVM.Writes)
    (p : Cursor ι) (done : SolanaM Unit),
    emitTargets k ts fs p done =
      wordStoresN k (fun i => AccountView.dataPtr (p.slot (ts i))) (fun i => (fs i).words) done
  | 0, _, _, _, _ => rfl
  | k + 1, ts, fs, p, done => by
    simp only [emitTargets, wordStoresN, (fs 0).valid,
      emitTargets_valid k (fun i => ts i.succ) (fun i => fs i.succ) p done]
theorem wordStoresN_ok_tail {tail : SolanaM Unit} :
    ∀ {k : Nat} {ps : Fin k → Ptr} {fs : Fin k → Contract.Words} {s post : SvmState},
    wordStoresN k ps fs tail s = .ok () post → tail (writeWordsN k ps fs s) = .ok () post
  | 0, _, _, _, _, h => h
  | k + 1, ps, fs, _, _, h => by
    dsimp only [wordStoresN] at h
    exact wordStoresN_ok_tail (k := k) (ps := fun i => ps i.succ) (fs := fun i => fs i.succ)
      (wordStores_ok_tail h)
private theorem writeU8_mem_congr {s₁ s₂ : SvmState} {a x : Ptr} {b : UInt8}
    (h : s₁.mem x = s₂.mem x) : (s₁.writeU8 a b).mem x = (s₂.writeU8 a b).mem x := by
  simp only [SvmState.writeU8]
  split
  · rfl
  · exact h
theorem writeWords_mem_congr {p x : Ptr} {s₁ s₂ : SvmState} {fs : Contract.Words}
    (h : s₁.mem x = s₂.mem x) :
    (Contract.writeWords p s₁ fs).mem x = (Contract.writeWords p s₂ fs).mem x := by
  induction fs generalizing s₁ s₂ with
  | nil => exact h
  | cons _ _ ih =>
    apply ih
    unfold SvmState.writeU64
    exact writeU8_mem_congr (writeU8_mem_congr (writeU8_mem_congr (writeU8_mem_congr
      (writeU8_mem_congr (writeU8_mem_congr (writeU8_mem_congr (writeU8_mem_congr h)))))))
theorem words_at (k : Pubkey) (fs : Contract.Words) {db₁ db₂ : AccountDb} (eq : db₁ k = db₂ k) :
    (Contract.words k fs).apply db₁ k = (Contract.words k fs).apply db₂ k := by
  induction fs generalizing db₁ db₂ with
  | nil => exact eq
  | cons _ _ ih => exact ih (by simp [Contract.apply, eq])
theorem event_emit_ok_mem {ev : Event} {s post : SvmState}
    (h : ev.emit s = .ok () post) : post.mem = s.mem := by
  unfold Event.emit at h
  rw [(fwd_log64 ..).run] at h
  cases h
  rfl
theorem contractNGo_foreign {owner pid : Pubkey} (ne : pid ≠ owner) :
    ∀ (k : Nat) (ks : Fin k → Pubkey) (fs : Fin k → Contract.Words) (acc : Contract),
    acc.Foreign owner pid → (contractNGo k ks fs acc).Foreign owner pid
  | 0, _, _, _, hAcc => hAcc
  | k + 1, ks, fs, acc, hAcc => contractNGo_foreign ne k (fun i => ks i.succ) (fun i => fs i.succ)
      (.seq acc (.words (ks 0) (fs 0))) ⟨hAcc, Update2.words_foreign _ _ ne⟩
theorem contractNGo_other {x : Pubkey} :
    ∀ (k : Nat) (ks : Fin k → Pubkey) (fs : Fin k → Contract.Words) (acc : Contract) (db : AccountDb),
    (∀ i : Fin k, x ≠ ks i) → (contractNGo k ks fs acc).apply db x = acc.apply db x
  | 0, _, _, _, _, _ => rfl
  | k + 1, ks, fs, acc, db, hNe => by
    dsimp only [contractNGo]
    rw [contractNGo_other k (fun i => ks i.succ) (fun i => fs i.succ)
      (.seq acc (.words (ks 0) (fs 0))) db (fun i => hNe i.succ)]
    exact Update2.words_other (ks 0) x (fs 0) (acc.apply db) (hNe 0)
theorem contractN_other {k : Nat} {ks : Fin k → Pubkey} {fs : Fin k → Contract.Words}
    {db : AccountDb} {x : Pubkey} (hNe : ∀ i : Fin k, x ≠ ks i) :
    (contractN k ks fs).apply db x = db x := contractNGo_other k ks fs (.require true) db hNe
theorem contractNGo_enabled {pda : Pubkey → Pubkey → Prop} {s : Scope} {db : AccountDb} :
    ∀ (k : Nat) (ks : Fin k → Pubkey) (fs : Fin k → Contract.Words) (acc : Contract),
    acc.Enabled pda s db → (∀ i : Fin k, acc.apply db (ks i) = db (ks i)) →
    (∀ i j : Fin k, i ≠ j → ks i ≠ ks j) →
    (∀ i : Fin k, metaIsWritable s.metas (ks i) = true ∧ (db (ks i)).owner = s.program ∧
      Contract.Fits (db (ks i)).data.size (fs i)) →
    (contractNGo k ks fs acc).Enabled pda s db
  | 0, _, _, _, hAcc, _, _, _ => hAcc
  | k + 1, ks, fs, acc, hAcc, hAccOther, hDist, hOk => by
    obtain ⟨wr0, own0, fit0⟩ := hOk 0
    have hEq0 := hAccOther 0
    refine contractNGo_enabled k (fun i => ks i.succ) (fun i => fs i.succ)
      (.seq acc (.words (ks 0) (fs 0)))
      ⟨hAcc, Contract.words_enabled wr0 (hEq0.symm ▸ own0) (hEq0.symm ▸ fit0)⟩
      (fun i => by
        simp only [Contract.apply]
        rw [Update2.words_other (ks 0) (ks i.succ) (fs 0) (acc.apply db)
          (hDist i.succ 0 (Fin.succ_ne_zero i)), hAccOther i.succ])
      (fun i j hij => hDist i.succ j.succ fun h => hij (Fin.succ_inj.mp h)) (fun i => hOk i.succ)

section SlotEngine
variable {c : Chain} {ix : ByteArray} {s : Scope}
private theorem slot_read_congr {b : TxSlotBundle c s.metas s.signers ix s.program s.metas.length}
    {q : Fin s.metas.length} (nd : b.nonDup q = true) {s₁ s₂ : SvmState}
    (lenEq : s₂.readU64 (b.slotPtr q + ABI.accDataLenOffset) = UInt64.ofNat (b.acct q).data.size)
    (agree : ∀ x, (b.slotPtr q).toNat ≤ x.toNat →
      x.toNat < (b.slotPtr q).toNat + 88 + (b.acct q).data.size → s₁.mem x = s₂.mem x) :
    readChainAcctFromSlot s₁ (b.key q) (b.slotPtr q) (b.acct q).executable =
      readChainAcctFromSlot s₂ (b.key q) (b.slotPtr q) (b.acct q).executable := by
  have info := (b.slot_info nd).2.1
  have hLenNat : (s₂.readU64 (b.slotPtr q + ABI.accDataLenOffset)).toNat = (b.acct q).data.size := by
    rw [lenEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  exact HandlerCpiWriteback.readChainAcctFromSlot_eq_of_mem (by omega) fun x hlo hhi => agree x hlo (by omega)
private theorem slot_hdr_len {b : TxSlotBundle c s.metas s.signers ix s.program s.metas.length}
    {q : Fin s.metas.length} {rs : List (Fin s.metas.length)} {st : SvmState}
    (nd : (canonical b.hB s.program).nonDup q = true) (m : MemStackOr b.sPre st (dirtyData b rs)) :
    st.readU64 ((canonical b.hB s.program).slotPtr q + ABI.accDataLenOffset) =
      UInt64.ofNat ((canonical b.hB s.program).acct q).data.size := by
  let all := canonical b.hB s.program
  have hdr := all.hdr_unchanged_of_inDirtyDataSlots
    (m.weaken fun _ ⟨k, hk, hnd, span⟩ => ⟨k, hk, by simp [all, canonical, b.hNonDup k hnd], span⟩) nd
  have lim := (all.slot_info nd).2.1
  exact (hdr.readU64 ⟨Nat.le_trans (by decide) (all.slot_info nd).1, by change _ + 88 < _
                                                                        omega⟩
    (by decide : ABI.accDataLenOffset.toNat + 8 ≤ 88)).symm.trans (all.slot_info nd).2.2.2.2.2.2.1
private theorem outside_dirty_list {b : TxSlotBundle c s.metas s.signers ix s.program s.metas.length}
    {q : Fin s.metas.length} {rs : List (Fin s.metas.length)}
    (hq : b.nonDup q = true) (hDisj : ∀ r ∈ rs, q ≠ r ∧ b.nonDup r = true) {x : Ptr}
    (inQ : (b.slotPtr q).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr q).toNat + 88 + (b.acct q).data.size) :
    ¬ stackOrRegion (dirtyData b rs) x := by
  have infoQ := (b.slot_info hq).1
  have hStk : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  rintro (stk | ⟨k, hk, _, span⟩)
  · omega
  · obtain ⟨r, hrMem, hkr⟩ := List.mem_map.mp hk
    cases Fin.ext hkr.symm
    obtain ⟨ne, hr⟩ := hDisj k hrMem
    have infoK := (b.slot_info hr).2.1
    have disj := slotDisjoint ne hq hr
    unfold SlotDisjoint at disj
    unfold inSpanNat at span
    have hD : (b.dataPtr k).toNat = (b.slotPtr k).toNat + 88 :=
      u64_add_toNat_noWrap (by change _ + 88 < _
                               omega)
    omega
/-- Compositional multi-target encoding step: appending a fresh non-duplicate target `j`
    whose key was untouched by `prev` preserves `Contract.Encodes`. -/
theorem encode_words_snoc {b : TxSlotBundle c s.metas s.signers ix s.program s.metas.length}
    {prev : Contract} {prevSlots : List (Fin s.metas.length)} {j : Fin s.metas.length}
    {fsJ : Contract.Words} {tPrev post : SvmState}
    (hj : b.nonDup j = true) (hDisj : ∀ r ∈ prevSlots, r ≠ j ∧ b.nonDup r = true)
    (hFitJ : Contract.Fits (b.acct j).data.size fsJ)
    (hMemPrev : MemStackOr b.sPre tPrev (dirtyData b prevSlots))
    (hEncPrev : Contract.Encodes c s (prev.apply c.acctOrEmpty) tPrev)
    (hPrevOther : prev.apply c.acctOrEmpty (b.key j) = c.acctOrEmpty (b.key j))
    (hDone : post.mem = (Contract.writeWords (b.dataPtr j) tPrev fsJ).mem) :
    Contract.Encodes c s ((Contract.seq prev (Contract.words (b.key j) fsJ)).apply c.acctOrEmpty) post := by
  let all := canonical b.hB s.program
  have allNdJ : all.nonDup j = true := by simp [all, canonical, b.hNonDup j hj]
  have runJ := Contract.run_stores (b := b) (i := j) (fields := fsJ) (st := b.sPre) hj hFitJ
    (fwd_pure (Contract.writeWords (b.dataPtr j) b.sPre fsJ) ())
  have runJPrev := Contract.run_stores (b := b) (i := j) (fields := fsJ) (st := tPrev) hj hFitJ
    (fwd_pure (Contract.writeWords (b.dataPtr j) tPrev fsJ) ())
  have encJ := Contract.encode_words (b := b) (i := j) (fields := fsJ) hj hFitJ (MemStackOr.refl _ _) runJ.mem rfl
  have liftMem {rs : List (Fin s.metas.length)} {s₁ s₂ : SvmState}
      (m : MemStackOr s₁ s₂ (dirtyData b rs)) : MemStackOr s₁ s₂ (dirtyData all rs) :=
    m.weaken fun _ ⟨k, hk, hnd, span⟩ => ⟨k, hk, by simp [all, canonical, b.hNonDup k hnd], span⟩
  intro qIdx hq _ wr full
  let q : Fin s.metas.length := ⟨qIdx, hq⟩
  have nd : all.nonDup q = true := by simp [all, canonical, q, full]
  by_cases hqj : q = j
  · subst hqj
    have eqSlot := slot_read_congr (s := s) (b := all) nd (slot_hdr_len nd runJ.mem) fun x lo hiX => by
      rw [hDone]
      exact writeWords_mem_congr (liftMem hMemPrev x (outside_dirty_list nd (fun r hr =>
        ⟨(hDisj r hr).1.symm, by simp [all, canonical, b.hNonDup r (hDisj r hr).2]⟩) ⟨lo, hiX⟩))
    exact eqSlot.trans ((encJ qIdx hq wr full).trans (words_at (b.key q) fsJ hPrevOther).symm)
  · have neKj : all.key q ≠ b.key j := fun e => hqj (Fin.ext
      (txAccSpecs_nonDup_unique c s.metas s.signers q.isLt j.isLt (all.hNonDup q nd) (b.hNonDup j hj) e))
    have eqSlot := slot_read_congr (s := s) (b := all) nd (slot_hdr_len nd hMemPrev) fun x lo hiX => by
      rw [hDone]
      exact liftMem runJPrev.mem x (outside_dirty_list nd
        (fun r hr => List.mem_singleton.mp hr ▸ ⟨hqj, allNdJ⟩) ⟨lo, hiX⟩)
    exact eqSlot.trans ((hEncPrev qIdx hq wr full).trans
      (Update2.words_other (b.key j) (all.key q) fsJ _ neKj).symm)
theorem encode_wordsNGo {b : TxSlotBundle c s.metas s.signers ix s.program s.metas.length} :
    ∀ (k : Nat) (idx : Fin k → Fin s.metas.length) (fs : Fin k → Contract.Words)
      (prev : Contract) (prevSlots : List (Fin s.metas.length)) {tPrev post : SvmState},
    (∀ i : Fin k, b.nonDup (idx i) = true) → (∀ i j : Fin k, i ≠ j → b.key (idx i) ≠ b.key (idx j)) →
    (∀ i : Fin k, Contract.Fits (b.acct (idx i)).data.size (fs i)) →
    (∀ r ∈ prevSlots, (∀ i : Fin k, r ≠ idx i) ∧ b.nonDup r = true) →
    (∀ i : Fin k, prev.apply c.acctOrEmpty (b.key (idx i)) = c.acctOrEmpty (b.key (idx i))) →
    MemStackOr b.sPre tPrev (dirtyData b prevSlots) → Contract.Encodes c s (prev.apply c.acctOrEmpty) tPrev →
    post.mem = (writeWordsN k (fun i => b.dataPtr (idx i)) fs tPrev).mem →
    Contract.Encodes c s ((contractNGo k (fun i => b.key (idx i)) fs prev).apply c.acctOrEmpty) post
  | 0, _, _, _, _, _, _, _, _, _, _, _, hMemPrev, hEncPrev, hDone => by
    intro qIdx hq _ wr full
    have nd : (canonical b.hB s.program).nonDup ⟨qIdx, hq⟩ = true := by simp [canonical, full]
    exact (slot_read_congr (s := s) (b := canonical b.hB s.program) nd (slot_hdr_len nd hMemPrev)
      fun x _ _ => congrFun hDone x).trans (hEncPrev qIdx hq wr full)
  | k + 1, idx, fs, prev, prevSlots, tPrev, _, hNd, hDist, hFit, hPrevDisj, hPrevOther,
      hMemPrev, hEncPrev, hDone => by
    have r0 := Contract.run_stores (b := b) (i := idx 0) (fields := fs 0) (st := tPrev)
      (hNd 0) (hFit 0) (fwd_pure (Contract.writeWords (b.dataPtr (idx 0)) tPrev (fs 0)) ())
    have hMem1 : MemStackOr b.sPre _ (dirtyData b (prevSlots ++ [idx 0])) :=
      (hMemPrev.trans r0.mem).weaken fun _ hx => hx.elim
        (WireAuto.dirtyData_subset_of_mem fun _ hm => List.mem_append_left _ hm)
        (WireAuto.dirtyData_subset_of_mem fun _ hm => List.mem_append_right _ hm)
    refine encode_wordsNGo k (fun i => idx i.succ) (fun i => fs i.succ)
      (.seq prev (.words (b.key (idx 0)) (fs 0))) (prevSlots ++ [idx 0])
      (fun i => hNd i.succ) (fun i j hij => hDist i.succ j.succ fun h => hij (Fin.succ_inj.mp h))
      (fun i => hFit i.succ) (fun r hr => (List.mem_append.mp hr).elim
        (fun hL => ⟨fun i => (hPrevDisj r hL).1 i.succ, (hPrevDisj r hL).2⟩)
        (fun hR => List.mem_singleton.mp hR ▸
          ⟨fun i hEq => hDist 0 i.succ (Fin.succ_ne_zero i).symm (congrArg b.key hEq), hNd 0⟩))
      (fun i => by
        simp only [Contract.apply]
        rw [Update2.words_other (b.key (idx 0)) (b.key (idx i.succ)) (fs 0) _
          (hDist i.succ 0 (Fin.succ_ne_zero i)), hPrevOther i.succ])
      hMem1 (encode_words_snoc (hNd 0) (fun r hr => ⟨(hPrevDisj r hr).1 0, (hPrevDisj r hr).2⟩)
        (hFit 0) hMemPrev hEncPrev (hPrevOther 0) rfl) hDone
theorem encode_wordsN {b : TxSlotBundle c s.metas s.signers ix s.program s.metas.length}
    {k : Nat} {idx : Fin k → Fin s.metas.length} {fs : Fin k → Contract.Words} {w post : SvmState}
    (hNd : ∀ i : Fin k, b.nonDup (idx i) = true) (hDist : ∀ i j : Fin k, i ≠ j → b.key (idx i) ≠ b.key (idx j))
    (hFit : ∀ i : Fin k, Contract.Fits (b.acct (idx i)).data.size (fs i))
    (pre : MemStackOr b.sPre w (fun _ => False))
    (done : post.mem = (writeWordsN k (fun i => b.dataPtr (idx i)) fs w).mem) :
    Contract.Encodes c s ((contractN k (fun i => b.key (idx i)) fs).apply c.acctOrEmpty) post :=
  encode_wordsNGo k idx fs (.require true) [] hNd hDist hFit (fun _ hr => nomatch hr) (fun _ => rfl)
    (pre.weaken fun _ h => False.elim h) (by
      intro qIdx hq _ wr full
      have nd : (canonical b.hB s.program).nonDup ⟨qIdx, hq⟩ = true := by simp [canonical, full]
      have hPre' : MemStackOr (canonical b.hB s.program).sPre w (fun _ => False) := pre
      exact Contract.encode_words (b := canonical b.hB s.program) (i := ⟨qIdx, hq⟩) (fields := [])
        nd (fun _ hm => nomatch hm) hPre' (hPre'.weaken fun _ h => False.elim h) rfl qIdx hq wr full) done
end SlotEngine
theorem run_storesN {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {b : TxSlotBundle c ms sg ix pid ms.length} {tail : SolanaM Unit} :
    ∀ (k : Nat) (idx : Fin k → Fin ms.length) (fs : Fin k → Contract.Words) {st post : SvmState},
    (∀ i : Fin k, b.nonDup (idx i) = true) → (∀ i : Fin k, Contract.Fits (b.acct (idx i)).data.size (fs i)) →
    TxExecState (fun _ => False) tail (writeWordsN k (fun i => b.dataPtr (idx i)) fs st) () post →
    TxExecState (dirtyData b (slotsListN k idx))
      (wordStoresN k (fun i => b.dataPtr (idx i)) fs tail) st () post
  | 0, _, _, _, _, _, _, hTail => hTail.weaken fun _ h => False.elim h
  | k + 1, idx, fs, st, post, hNd, hFit, hTail =>
    (Contract.run_stores_then (b := b) (i := idx 0) (fields := fs 0) (st := st) (hNd 0) (hFit 0)
      (run_storesN k (fun i => idx i.succ) (fun i => fs i.succ)
        (st := Contract.writeWords (b.dataPtr (idx 0)) st (fs 0)) (post := post)
        (fun i => hNd i.succ) (fun i => hFit i.succ) hTail)).weaken fun _ hx => hx.elim
      (WireAuto.dirtyData_subset_of_mem fun _ hm => List.mem_singleton.mp hm ▸ List.mem_cons_self ..)
      (WireAuto.dirtyData_subset_of_mem fun _ hm => List.mem_cons_of_mem _ hm)

/-! ### 2. Generic `k`-Target `UpdateN` & `VerifiedHandlerN` -/
/-- Query entry snapshot, read clock, compute scalars, and commit word batches to `k`
    distinct writable program-owned accounts. -/
structure UpdateN (k : Nat) (ι : Type) (len : UInt64) (α β : Type) where
  targets : Fin k → ι
  read : Query ι len.toNat α
  compute : α → UInt64 → Scalar β
  fields : Fin k → α → UInt64 → β → LeanSVM.Writes
  event : α → UInt64 → β → Event
namespace UpdateN
variable {k : Nat} {ι α β : Type} {len : UInt64} (u : UpdateN k ι len α β)
@[inline] def run (clock : SolanaM UInt64) (p : Cursor ι) : SolanaM Unit := do
  SolanaM.require (p.ix.len >= len) Err.invalidInstructionData
  let a ← u.read.run p
  let slot ← clock
  let b ← (u.compute a slot).run
  emitTargets k u.targets (fun i => u.fields i a slot b) p (u.event a slot b).emit
def eval (x : Inputs ι) (slot : UInt64) : Except UInt64 (Fin k → Contract.Words) := do
  if x.ix.size < len.toNat then throw Err.invalidInstructionData
  let a ← u.read.eval x
  let b ← (u.compute a slot).eval
  return fun i => (u.fields i a slot b).words
def Bounded : Prop := ∀ x : Inputs ι, len.toNat ≤ x.ix.size → u.read.bounded x
def Safe : Prop :=
  ∀ x slot fs, u.eval x slot = .ok fs →
    (∀ i j : Fin k, i ≠ j → x.key (u.targets i) ≠ x.key (u.targets j)) ∧
    ∀ i : Fin k, x.writable (u.targets i) = true ∧ (x.acct (u.targets i)).owner = x.pid ∧
      Contract.Fits (x.acct (u.targets i)).data.size (fs i)
def contract (ks : Fin k → Pubkey) : Except UInt64 (Fin k → Contract.Words) → Contract
  | .error _ => .require false
  | .ok fs => contractN k ks fs
def model (x : Inputs ι) (slot : UInt64) : Contract :=
  contract (fun i => x.key (u.targets i)) (u.eval x slot)
theorem eval_ok (x : Inputs ι) (slot : UInt64) (fs : Fin k → Contract.Words) :
    u.eval x slot = .ok fs ↔ len.toNat ≤ x.ix.size ∧
      ∃ v, u.read.eval x = .ok v ∧ ∃ b, (u.compute v slot).eval = .ok b ∧
        (fun i => (u.fields i v slot b).words) = fs := by
  unfold eval
  split
  · rename_i short
    simp only [Nat.not_le.mpr short, false_and]
    exact iff_false_intro fun h => by cases h
  rename_i fits
  simp only [Nat.le_of_not_lt fits, true_and, succeeds_bind, Pure.pure, Except.pure, Except.ok.injEq]
theorem foreign (x : Inputs ι) (slot : UInt64) {owner pid : Pubkey} (ne : pid ≠ owner) :
    (u.model x slot).Foreign owner pid := by
  unfold model
  cases u.eval x slot with
  | error => exact ne
  | ok fs => exact contractNGo_foreign ne k _ fs (.require true) ne
def Performs (out : SvmStep Unit) (w : SvmState) (ps : Fin k → Ptr) :
    Except UInt64 (Fin k → Contract.Words) → Prop
  | .error e => ∃ t, out = .err e t
  | .ok fs => ∃ event : Event, out = wordStoresN k ps fs event.emit w
theorem performs (bound : u.Bounded) {x : Inputs ι} {p : Cursor ι} {s w : SvmState}
    {clock : SolanaM UInt64} {slot : UInt64} (packet : p.ix.len.toNat = x.ix.size)
    (reads : len.toNat ≤ x.ix.size → Decodes len.toNat x p s) (time : clock s = .ok slot w) :
    Performs (u.run clock p s) w (fun i => AccountView.dataPtr (p.slot (u.targets i))) (u.eval x slot) := by
  have enough : decide (p.ix.len ≥ len) = true ↔ len.toNat ≤ x.ix.size := by
    rw [decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le, packet]
  unfold run eval
  by_cases h : len.toNat ≤ x.ix.size
  · simp only [SolanaM.require, enough.mpr h, Nat.not_lt.mpr h, ↓reduceIte, Bind.bind, SolanaM.bind,
      Pure.pure, SolanaM.pure, u.read.valid (reads h) (bound x h), Except.bind, result]
    cases hq : u.read.eval x with
    | error => exact ⟨s, rfl⟩
    | ok a =>
      simp only [result, time, Scalar.valid]
      cases hc : (u.compute a slot).eval with
      | error => exact ⟨w, rfl⟩
      | ok b =>
        refine ⟨u.event a slot b, ?_⟩
        dsimp only
        rw [emitTargets_valid]
  · simp only [SolanaM.require, mt enough.mp h, Nat.lt_of_not_ge h, ↓reduceIte]
    exact ⟨s, rfl⟩
theorem run_error (bound : u.Bounded) {x : Inputs ι} {p : Cursor ι} {s w : SvmState}
    {clock : SolanaM UInt64} {slot e : UInt64} (packet : p.ix.len.toNat = x.ix.size)
    (reads : len.toNat ≤ x.ix.size → Decodes len.toNat x p s) (time : clock s = .ok slot w)
    (err : u.eval x slot = .error e) : ∃ t, u.run clock p s = .err e t := by
  have h := u.performs bound packet reads time
  rwa [err] at h
def Written (x : Inputs ι) (slot : UInt64) (ps : Fin k → Ptr) (st t : SvmState) : Prop :=
  ∃ fs w, u.eval x slot = .ok fs ∧ MemStackOr st w (fun _ => False) ∧ t.mem = (writeWordsN k ps fs w).mem

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
theorem enabled (safe : u.Safe) (index : ι → Fin ms.length) (slot : UInt64) :
    let x := inputs c ms sg ix pid index
    (u.model x slot).Enabled (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty ↔ ∃ fs, u.eval x slot = .ok fs := by
  let x := inputs c ms sg ix pid index
  dsimp only [model]
  cases eq : u.eval (inputs c ms sg ix pid index) slot with
  | error => simp [contract, Contract.Enabled]
  | ok fs =>
    obtain ⟨hDist, hOk⟩ := safe x slot fs eq
    exact ⟨fun _ => ⟨fs, rfl⟩, fun _ => contractNGo_enabled k _ fs (.require true) rfl (fun _ => rfl) hDist hOk⟩
open Contract in
/-- `verifySlots` from any state with the serialized memory, whatever it assumes about called programs. -/
theorem verifyAt (safe : u.Safe) (bound : u.Bounded) (b : TxSlotBundle c ms sg ix pid ms.length)
    (index : ι → Fin ms.length) (full : ∀ j, b.nonDup (index j) = true) (st : SvmState)
    (same : st.mem = b.sPre.mem) (slot : UInt64) {clock : SolanaM UInt64} {w : SvmState} {prog : SolanaM Unit}
    (time : TxExecState (fun _ => False) clock st slot w)
    (route : prog st = u.run clock (slotCursor b index) st) :
    let idx := fun i => index (u.targets i)
    let x := inputs c ms sg ix pid index
    Verified (u.model x slot) (fun _ _ => False) ⟨pid, ms, sg⟩ c st
      prog (dirtyData b (slotsListN k idx)) (u.Written x slot (fun i => b.dataPtr (idx i)) b.sPre) := by
  let idx := fun i => index (u.targets i)
  let x := inputs c ms sg ix pid index
  have result : Performs (prog st) w (fun i => b.dataPtr (idx i)) (u.eval x slot) :=
    route ▸ u.performs bound (p := slotCursor b index) (x := x) b.ixSlice_len_toNat
      (decodeSlots b index full (Query.Update.memStackOr_of_mem_eq same)) time.run
  have before : MemStackOr b.sPre w (fun _ => False) := fun x h => (time.mem x h).trans (congrFun same x)
  dsimp only [model]
  cases eq : u.eval (inputs c ms sg ix pid index) slot with
  | error e =>
    rw [show u.eval x slot = _ from eq] at result
    obtain ⟨t, err⟩ := result
    have dis : ¬ (contract (fun i => b.key (idx i)) (.error e)).Enabled
        (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty := by simp [contract, Enabled]
    exact ⟨err ▸ .err dis, fun h => False.elim (dis h)⟩
  | ok fs =>
    rw [show u.eval x slot = _ from eq] at result
    obtain ⟨event, ok⟩ := result
    obtain ⟨hDist, hOk⟩ := safe x slot fs eq
    obtain ⟨tPost, hLog, hMem⟩ := Contract.logged event.id event.a event.b event.c event.d
      (writeWordsN k (fun i => b.dataPtr (idx i)) fs w)
    let cont := wordStoresN k (fun i => b.dataPtr (idx i)) fs event.emit
    have runAll := fwd_bind (f := fun _ => cont) time
      (run_storesN k idx fs (fun i => full (u.targets i)) (fun i => (hOk i).2.2) hLog)
    have exec : TxExecState (dirtyData b (slotsListN k idx)) prog st () tPost :=
      { runAll.weaken fun _ hx => hx.elim False.elim id with
        run := ok.trans ((CheckedDispatch.bind_ok (f := fun _ => cont) time.run).symm.trans runAll.run) }
    have bytes := encode_wordsN (s := ⟨pid, ms, sg⟩) (b := b)
      (fun i => full (u.targets i)) hDist (fun i => (hOk i).2.2) before hMem
    have en : (contract (fun i => b.key (idx i)) (.ok fs)).Enabled
        (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty := by
      have h := (u.enabled safe index slot).mpr ⟨fs, eq⟩
      dsimp only [model] at h
      rwa [eq] at h
    exact ⟨exec.run ▸ .ok en bytes, fun _ => ⟨(), tPost, exec, fs, w, eq, before, hMem⟩⟩
open Contract in
/-- `verifyAt` on the serialized state of `serializeTx`. -/
theorem verifySlots (safe : u.Safe) (bound : u.Bounded) (b : TxSlotBundle c ms sg ix pid ms.length)
    (index : ι → Fin ms.length) (full : ∀ j, b.nonDup (index j) = true) (sp slot : UInt64)
    {clock : SolanaM UInt64} {w : SvmState} {prog : SolanaM Unit}
    (time : TxExecState (fun _ => False) clock { b.sPre with stackSp := sp } slot w)
    (route : prog { b.sPre with stackSp := sp } =
      u.run clock (slotCursor b index) { b.sPre with stackSp := sp }) :
    let idx := fun i => index (u.targets i)
    let x := inputs c ms sg ix pid index
    Verified (u.model x slot) (fun _ _ => False) ⟨pid, ms, sg⟩ c { b.sPre with stackSp := sp }
      prog (dirtyData b (slotsListN k idx)) (u.Written x slot (fun i => b.dataPtr (idx i)) b.sPre) :=
  verifyAt u safe bound b index full { b.sPre with stackSp := sp } rfl slot time route
theorem verify (safe : u.Safe) (bound : u.Bounded) (S : LocalTxSetup c ms sg ix pid)
    (index : ι → Fin ms.length) (sp slot : UInt64) {clock : SolanaM UInt64} {w : SvmState}
    {prog : SolanaM Unit} (time : TxExecState (fun _ => False) clock { S.slots.sPre with stackSp := sp } slot w)
    (route : prog { S.slots.sPre with stackSp := sp } =
      u.run clock (cursor S index) { S.slots.sPre with stackSp := sp }) :
    Verified (u.model (inputs c ms sg ix pid index) slot) (fun _ _ => False) ⟨pid, ms, sg⟩ c
      { S.slots.sPre with stackSp := sp } prog (dirtyData S.slots (slotsListN k fun i => index (u.targets i)))
      (u.Written (inputs c ms sg ix pid index) slot (fun i => S.slots.dataPtr (index (u.targets i))) S.slots.sPre) :=
  verifySlots u safe bound S.slots index (fun _ => S.nonDup _) sp slot time route
theorem ledger {pda : Pubkey → Pubkey → Prop} {s : Scope} {next : Chain} {ok : Bool} (x : Inputs ι)
    (slot : UInt64) (run : (u.model x slot).Outcome pda s c ok next.accts)
    (token : s.program ≠ splTokenProgId) (initial : LedgerFunds c) : LedgerFunds next :=
  run.ledger (u.foreign x slot token) initial
end UpdateN
/-- Declarative `k`-target verified handler compiling directly to `UpdateN`. -/
structure VerifiedHandlerN (k : Nat) (ι : Type) (len : UInt64) (α β : Type) where
  targets : Fin k → ι
  specs : List (ι × AccountSpec ι)
  distinct : List (ι × ι) := []
  errAlias : UInt64 := Err.invalidAccountData
  read : Query ι len.toNat α
  compute : α → UInt64 → Scalar β
  fields : Fin k → α → UInt64 → β → LeanSVM.Writes
  event : α → UInt64 → β → Event
namespace VerifiedHandlerN
variable {k : Nat} {ι α β : Type} {len : UInt64} (h : VerifiedHandlerN k ι len α β)
@[inline] def toUpdateN : UpdateN k ι len α β :=
  ⟨h.targets, guardedRead h.specs h.errAlias h.distinct h.read, h.compute, h.fields, h.event⟩
@[inline] def run (clock : SolanaM UInt64) (p : Cursor ι) : SolanaM Unit := h.toUpdateN.run clock p
def model (x : Inputs ι) (slot : UInt64) : Contract := h.toUpdateN.model x slot
@[inline] def entry {n : Nat} (h : VerifiedHandlerN k (Fin n) len α β)
    (clock : SolanaM UInt64) (dupErr : UInt64 := Err.invalidAccountData) (input : Ptr) : SolanaM Unit := do
  let cur ← parsePrefixStrict n input dupErr
  h.run clock cur
theorem bounded (hWf : ∀ p ∈ h.specs, p.2.WellFormed)
    (hRead : ∀ x, len.toNat ≤ x.ix.size → (∀ p ∈ h.specs, p.2.Sat x p.1) →
      (∀ p ∈ h.distinct, x.key p.1 ≠ x.key p.2) → h.read.bounded x) : h.toUpdateN.Bounded :=
  guardedRead_bounded h.specs h.errAlias h.distinct h.read hWf hRead
theorem safe {tSpecs : Fin k → AccountSpec ι}
    (hDist : ∀ i j : Fin k, i ≠ j →
      (h.targets i, h.targets j) ∈ h.distinct ∨ (h.targets j, h.targets i) ∈ h.distinct)
    (hMem : ∀ i : Fin k, (h.targets i, tSpecs i) ∈ h.specs)
    (hWr : ∀ i : Fin k, (tSpecs i).writable = true) (hOwn : ∀ i : Fin k, (tSpecs i).owner = .program)
    (hFields : ∀ x a slot b, len.toNat ≤ x.ix.size → (∀ p ∈ h.specs, p.2.Sat x p.1) →
      (∀ p ∈ h.distinct, x.key p.1 ≠ x.key p.2) → h.read.eval x = .ok a → (h.compute a slot).eval = .ok b →
      ∀ i : Fin k, Contract.Fits (tSpecs i).minSize.toNat (h.fields i a slot b).words) : h.toUpdateN.Safe := by
  intro x slot fs hOk
  rw [UpdateN.eval_ok] at hOk
  obtain ⟨hIx, a, hFull, b, hComp, rfl⟩ := hOk
  obtain ⟨hSatAll, hDistAll, hReadOk⟩ := (guardedRead_eval_ok_iff h.specs h.errAlias h.distinct h.read x a).mp hFull
  refine ⟨fun i j hij => (hDist i j hij).elim (hDistAll _) fun hm => (hDistAll _ hm).symm, fun i => ?_⟩
  have hSat := hSatAll (h.targets i, tSpecs i) (hMem i)
  have hOwnEq : (x.acct (h.targets i)).owner = x.pid := by simpa [hOwn i] using hSat.owner
  exact ⟨hSat.writable (hWr i), hOwnEq, hSat.fitsWords (hFields x a slot b hIx hSatAll hDistAll hReadOk hComp i)⟩
def PostSpec (x : Inputs ι) (slot : UInt64) (w post : SvmState) (ps : Fin k → Ptr) : Prop :=
  len.toNat ≤ x.ix.size ∧ (∀ q ∈ h.specs, q.2.Sat x q.1) ∧ (∀ q ∈ h.distinct, x.key q.1 ≠ x.key q.2) ∧
  match h.read.eval x with
  | .error _ => False
  | .ok a => match (h.compute a slot).eval with
    | .error _ => False
    | .ok b => post.mem = (writeWordsN k ps (fun i => (h.fields i a slot b).words) w).mem
theorem backward_ok (bound : h.toUpdateN.Bounded) {x : Inputs ι} {cur : Cursor ι} {s w post : SvmState}
    {clock : SolanaM UInt64} {slot : UInt64} (packet : cur.ix.len.toNat = x.ix.size)
    (reads : len.toNat ≤ x.ix.size → Decodes len.toNat x cur s) (time : clock s = .ok slot w)
    (hOk : h.run clock cur s = .ok () post) :
    h.PostSpec x slot w post (fun i => AccountView.dataPtr (cur.slot (h.targets i))) := by
  have hPerf := h.toUpdateN.performs bound packet reads time
  cases hEv : h.toUpdateN.eval x slot with
  | error _ =>
    rw [hEv] at hPerf
    obtain ⟨_, hErr⟩ := hPerf
    rw [show h.toUpdateN.run clock cur s = .ok () post from hOk] at hErr
    cases hErr
  | ok fs =>
    rw [hEv] at hPerf
    obtain ⟨_, hRun⟩ := hPerf
    obtain ⟨hIx, a, hFull, b, hComp, hFs⟩ := (h.toUpdateN.eval_ok x slot fs).mp hEv
    obtain ⟨hSat, hDist, hRead⟩ := (guardedRead_eval_ok_iff h.specs h.errAlias h.distinct h.read x a).mp hFull
    rw [show h.toUpdateN.run clock cur s = .ok () post from hOk] at hRun
    refine ⟨hIx, hSat, hDist, ?_⟩
    dsimp only [toUpdateN] at hComp hFs
    simp only [hRead, hComp]
    simpa [toUpdateN, hFs] using event_emit_ok_mem (wordStoresN_ok_tail hRun.symm)
theorem run_error (bound : h.toUpdateN.Bounded) {x : Inputs ι} {cur : Cursor ι} {s w : SvmState}
    {clock : SolanaM UInt64} {slot e : UInt64} (packet : cur.ix.len.toNat = x.ix.size)
    (reads : len.toNat ≤ x.ix.size → Decodes len.toNat x cur s) (time : clock s = .ok slot w)
    (err : h.toUpdateN.eval x slot = .error e) : ∃ t, h.run clock cur s = .err e t :=
  h.toUpdateN.run_error bound packet reads time err
section ChainExtractors
variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {s : Scope} {pda : Pubkey → Pubkey → Prop} {ok : Bool} {result : Pubkey → Option ChainAcct}
theorem backward_ok_prefix {n : Nat} (h : VerifiedHandlerN k (Fin n) len α β) (bound : h.toUpdateN.Bounded)
    (b : TxSlotBundle c ms sg ix pid ms.length) (hCpi : VerifyCpiHandler) (sp dupErr : UInt64)
    (hLen : n ≤ ms.length) (hNd : ∀ j : Fin n, b.nonDup (prefixIndex n hLen j) = true)
    {clock : SolanaM UInt64} {slot : UInt64} {w post : SvmState}
    (time : clock { b.sPreCpi hCpi with stackSp := sp } = .ok slot w)
    (hOk : h.entry clock dupErr ACC_MEM_LO { b.sPreCpi hCpi with stackSp := sp } = .ok () post) :
    h.PostSpec (inputs c ms sg ix pid (prefixIndex n hLen)) slot w post
      (fun i => b.dataPtr (prefixIndex n hLen (h.targets i)).val) := by
  unfold entry at hOk
  rw [bind_ok (parsePrefixStrict_valid_mem (s := { b.sPreCpi hCpi with stackSp := sp })
    n dupErr b hLen hNd rfl)] at hOk
  exact h.backward_ok bound b.ixSlice_len_toNat
    (fun hIx => decodeSlots b (prefixIndex n hLen) hNd (memStackOr_sPreCpi b hCpi sp) hIx) time hOk
theorem protects {owner : Pubkey} (x : Inputs ι) (slot : UInt64)
    (step : (h.model x slot).Outcome pda s c ok result) (other : s.program ≠ owner)
    (live : ∀ q, metaIsWritable s.metas q = true → ∀ r, c.accts q = some r → r.lamports ≠ 0) :
    Contract.Protects owner c result := step.protects (h.toUpdateN.foreign x slot other) live
theorem nonTarget_apply_eq (x : Inputs ι) (slot : UInt64) (db : AccountDb) {q : Pubkey}
    (ne : ∀ i : Fin k, q ≠ x.key (h.targets i)) : (h.model x slot).apply db q = db q := by
  unfold model UpdateN.model
  cases h.toUpdateN.eval x slot with
  | error => rfl
  | ok fs => exact contractN_other ne
theorem nonTarget_unchanged {q : Pubkey} (x : Inputs ι) (slot : UInt64)
    (step : (h.model x slot).Outcome pda s c ok result) (ne : ∀ i : Fin k, q ≠ x.key (h.targets i))
    (live : ∀ r, c.accts q = some r → r.lamports ≠ 0) : result q = c.accts q :=
  outcome_unchanged_of_apply_eq step (h.nonTarget_apply_eq x slot c.acctOrEmpty ne) live
theorem verify_prefix {n : Nat} (h : VerifiedHandlerN k (Fin n) len α β) (safe : h.toUpdateN.Safe)
    (bound : h.toUpdateN.Bounded) (S : StrictInput.Prefix n c ms sg ix pid) (dupErr sp slot : UInt64)
    (hLen : n ≤ ms.length) {clock : SolanaM UInt64} {w : SvmState}
    (time : TxExecState (fun _ => False) clock { S.slots.sPre with stackSp := sp } slot w) :
    let idx := prefixIndex n hLen
    let tIdx := fun i => idx (h.targets i)
    Verified (h.model (inputs c ms sg ix pid idx) slot) (fun _ _ => False) ⟨pid, ms, sg⟩ c
      { S.slots.sPre with stackSp := sp } (h.entry clock dupErr ACC_MEM_LO)
      (dirtyData S.slots (slotsListN k tIdx))
      (h.toUpdateN.Written (inputs c ms sg ix pid idx) slot (fun i => S.slots.dataPtr (tIdx i)) S.slots.sPre) :=
  h.toUpdateN.verifySlots safe bound S.slots (prefixIndex n hLen) (fun j => S.full _ j.isLt) sp slot time (by
    dsimp only [entry]
    rw [bind_ok (parsePrefixStrict_valid_mem (s := { S.slots.sPre with stackSp := sp })
      n dupErr S.slots hLen (fun j => S.full _ j.isLt) rfl)]
    rfl)
end ChainExtractors
end VerifiedHandlerN

/-! ### 3. Zero-Allocation `Update3`/`Update4` & `VerifiedHandler3`/`VerifiedHandler4` -/
@[inline] def vec3 {α : Type} (a₀ a₁ a₂ : α) : Fin 3 → α
  | ⟨0, _⟩ => a₀ | ⟨1, _⟩ => a₁ | ⟨2, _⟩ => a₂
@[inline] def vec4 {α : Type} (a₀ a₁ a₂ a₃ : α) : Fin 4 → α
  | ⟨0, _⟩ => a₀ | ⟨1, _⟩ => a₁ | ⟨2, _⟩ => a₂ | ⟨3, _⟩ => a₃
abbrev Update3 := UpdateN 3
abbrev Update4 := UpdateN 4
abbrev VerifiedHandler3 := VerifiedHandlerN 3
abbrev VerifiedHandler4 := VerifiedHandlerN 4
@[inline] def VerifiedHandlerN.mk3 {ι α β : Type} {len : UInt64} (t₁ t₂ t₃ : ι)
    (specs : List (ι × AccountSpec ι)) (distinct : List (ι × ι)) (read : Query ι len.toNat α)
    (compute : α → UInt64 → Scalar β) (f₁ f₂ f₃ : α → UInt64 → β → LeanSVM.Writes)
    (event : α → UInt64 → β → Event) (errAlias : UInt64 := Err.invalidAccountData) :
    VerifiedHandler3 ι len α β :=
  ⟨vec3 t₁ t₂ t₃, specs, distinct, errAlias, read, compute, vec3 f₁ f₂ f₃, event⟩
@[inline] def VerifiedHandlerN.mk4 {ι α β : Type} {len : UInt64} (t₁ t₂ t₃ t₄ : ι)
    (specs : List (ι × AccountSpec ι)) (distinct : List (ι × ι)) (read : Query ι len.toNat α)
    (compute : α → UInt64 → Scalar β) (f₁ f₂ f₃ f₄ : α → UInt64 → β → LeanSVM.Writes)
    (event : α → UInt64 → β → Event) (errAlias : UInt64 := Err.invalidAccountData) :
    VerifiedHandler4 ι len α β :=
  ⟨vec4 t₁ t₂ t₃ t₄, specs, distinct, errAlias, read, compute, vec4 f₁ f₂ f₃ f₄, event⟩
theorem emitTargets_zero {ι : Type} (ts : Fin 0 → ι) (fs : Fin 0 → LeanSVM.Writes)
    (p : Cursor ι) (ev : SolanaM Unit) : emitTargets 0 ts fs p ev = ev := rfl
theorem emitTargets_succ {ι : Type} {k : Nat} (ts : Fin (k + 1) → ι) (fs : Fin (k + 1) → LeanSVM.Writes)
    (p : Cursor ι) (ev : SolanaM Unit) :
    emitTargets (k + 1) ts fs p ev =
      (fs 0).emit (AccountView.dataPtr (p.slot (ts 0)))
        (emitTargets k (fun i => ts i.succ) (fun i => fs i.succ) p ev) := rfl
theorem vec3_0 {α : Type} (a₀ a₁ a₂ : α) : vec3 a₀ a₁ a₂ 0 = a₀ := rfl
theorem vec3_1 {α : Type} (a₀ a₁ a₂ : α) : vec3 a₀ a₁ a₂ 1 = a₁ := rfl
theorem vec3_2 {α : Type} (a₀ a₁ a₂ : α) : vec3 a₀ a₁ a₂ 2 = a₂ := rfl
theorem vec4_0 {α : Type} (a₀ a₁ a₂ a₃ : α) : vec4 a₀ a₁ a₂ a₃ 0 = a₀ := rfl
theorem vec4_1 {α : Type} (a₀ a₁ a₂ a₃ : α) : vec4 a₀ a₁ a₂ a₃ 1 = a₁ := rfl
theorem vec4_2 {α : Type} (a₀ a₁ a₂ a₃ : α) : vec4 a₀ a₁ a₂ a₃ 2 = a₂ := rfl
theorem vec4_3 {α : Type} (a₀ a₁ a₂ a₃ : α) : vec4 a₀ a₁ a₂ a₃ 3 = a₃ := rfl
theorem emitTargets3_rfl {ι : Type} (t₁ t₂ t₃ : ι) (f₁ f₂ f₃ : LeanSVM.Writes) (p : Cursor ι)
    (ev : SolanaM Unit) :
    emitTargets 3 (vec3 t₁ t₂ t₃) (vec3 f₁ f₂ f₃) p ev = f₁.emit (AccountView.dataPtr (p.slot t₁))
      (f₂.emit (AccountView.dataPtr (p.slot t₂)) (f₃.emit (AccountView.dataPtr (p.slot t₃)) ev)) := rfl
theorem emitTargets4_rfl {ι : Type} (t₁ t₂ t₃ t₄ : ι) (f₁ f₂ f₃ f₄ : LeanSVM.Writes) (p : Cursor ι)
    (ev : SolanaM Unit) :
    emitTargets 4 (vec4 t₁ t₂ t₃ t₄) (vec4 f₁ f₂ f₃ f₄) p ev = f₁.emit (AccountView.dataPtr (p.slot t₁))
      (f₂.emit (AccountView.dataPtr (p.slot t₂))
        (f₃.emit (AccountView.dataPtr (p.slot t₃)) (f₄.emit (AccountView.dataPtr (p.slot t₄)) ev))) := rfl
theorem contractN4_rfl (k₁ k₂ k₃ k₄ : Pubkey) (f₁ f₂ f₃ f₄ : Contract.Words) :
    contractN 4 (vec4 k₁ k₂ k₃ k₄) (vec4 f₁ f₂ f₃ f₄) =
      .seq (.seq (.seq (.seq (.require true) (.words k₁ f₁)) (.words k₂ f₂)) (.words k₃ f₃)) (.words k₄ f₄) := rfl

/-! ### 4. Optional `DeclEvent` Multi-Target Updates (`UpdateNEv`, `VerifiedHandlerNEv`) -/

open LeanSVM.Verify.DslEvent in
theorem writeWordsN_logs_eq : ∀ (k : Nat) (ps : Fin k → Ptr) (fs : Fin k → Contract.Words) (w : SvmState),
    (writeWordsN k ps fs w).logs = w.logs
  | 0, _, _, _ => rfl
  | k + 1, ps, fs, w =>
    (writeWordsN_logs_eq k (fun i => ps i.succ) (fun i => fs i.succ) (Contract.writeWords (ps 0) w (fs 0))).trans
      (UpdateEv.writeWords_logs_eq (ps 0) (fs 0) w)

/-- Multi-target (`k ≥ 0`) update with optional `DeclEvent` output (default `DeclEvent.silent`,
    0 CU / 0 `log64` syscalls when silent). -/
structure UpdateNEv (k : Nat) (ι : Type) (len : UInt64) (α β : Type) where
  targets : Fin k → ι
  read    : Query ι len.toNat α
  compute : α → UInt64 → Scalar β
  fields  : Fin k → α → UInt64 → β → LeanSVM.Writes
  event   : α → UInt64 → β → DslEvent.DeclEvent := fun _ _ _ => DslEvent.DeclEvent.silent

namespace UpdateNEv
open LeanSVM.Verify.DslEvent
variable {k : Nat} {ι α β : Type} {len : UInt64} (u : UpdateNEv k ι len α β)

@[inline] def run (clock : SolanaM UInt64) (p : Cursor ι) : SolanaM Unit := do
  SolanaM.require (p.ix.len >= len) Err.invalidInstructionData
  let a ← u.read.run p
  let slot ← clock
  let b ← (u.compute a slot).run
  emitTargets k u.targets (fun i => u.fields i a slot b) p (u.event a slot b).emit

def eval (x : Inputs ι) (slot : UInt64) : Except UInt64 ((Fin k → Contract.Words) × DeclEvent) := do
  if x.ix.size < len.toNat then throw Err.invalidInstructionData
  let a ← u.read.eval x
  let b ← (u.compute a slot).eval
  return (fun i => (u.fields i a slot b).words, u.event a slot b)

def evalWords (x : Inputs ι) (slot : UInt64) : Except UInt64 (Fin k → Contract.Words) :=
  match u.eval x slot with
  | .error e => .error e
  | .ok (fs, _) => .ok fs

def Bounded : Prop := ∀ x : Inputs ι, len.toNat ≤ x.ix.size → u.read.bounded x

def Safe : Prop :=
  ∀ x slot fs ev, u.eval x slot = .ok (fs, ev) →
    (∀ i j : Fin k, i ≠ j → x.key (u.targets i) ≠ x.key (u.targets j)) ∧
    ∀ i : Fin k, x.writable (u.targets i) = true ∧ (x.acct (u.targets i)).owner = x.pid ∧
      Contract.Fits (x.acct (u.targets i)).data.size (fs i)

def model (x : Inputs ι) (slot : UInt64) : Contract :=
  UpdateN.contract (fun i => x.key (u.targets i)) (u.evalWords x slot)

def Performs (out : SvmStep Unit) (w : SvmState) (ps : Fin k → Ptr) :
    Except UInt64 ((Fin k → Contract.Words) × DeclEvent) → Prop
  | .error e => ∃ t, out = .err e t
  | .ok (fs, ev) => out = wordStoresN k ps fs ev.emit w

theorem eval_ok_iff (x : Inputs ι) (slot : UInt64) (fs : Fin k → Contract.Words) (ev : DeclEvent) :
    u.eval x slot = .ok (fs, ev) ↔
      len.toNat ≤ x.ix.size ∧
      ∃ a, u.read.eval x = .ok a ∧
      ∃ b, (u.compute a slot).eval = .ok b ∧
      (fun i => (u.fields i a slot b).words) = fs ∧ u.event a slot b = ev := by
  unfold eval
  by_cases h : x.ix.size < len.toNat
  · simp [h, Nat.not_le.mpr h, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind]
  · have hGe : len.toNat ≤ x.ix.size := Nat.le_of_not_lt h
    simp only [h, ↓reduceIte, hGe, true_and, succeeds_bind, Pure.pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq]

theorem performs (bound : u.Bounded) {x : Inputs ι} {p : Cursor ι} {s w : SvmState}
    {clock : SolanaM UInt64} {slot : UInt64} (packet : p.ix.len.toNat = x.ix.size)
    (reads : len.toNat ≤ x.ix.size → Decodes len.toNat x p s) (time : clock s = .ok slot w) :
    Performs (u.run clock p s) w (fun i => AccountView.dataPtr (p.slot (u.targets i))) (u.eval x slot) := by
  have enough : decide (p.ix.len ≥ len) = true ↔ len.toNat ≤ x.ix.size := by
    rw [decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le, packet]
  unfold run eval
  by_cases h : len.toNat ≤ x.ix.size
  · simp only [SolanaM.require, enough.mpr h, Nat.not_lt.mpr h, ↓reduceIte, Bind.bind, SolanaM.bind,
      Pure.pure, SolanaM.pure, u.read.valid (reads h) (bound x h), Except.bind, result]
    cases hq : u.read.eval x with
    | error => exact ⟨s, rfl⟩
    | ok a =>
      simp only [result, time, Scalar.valid]
      cases hc : (u.compute a slot).eval with
      | error => exact ⟨w, rfl⟩
      | ok b =>
        exact congrFun
          (emitTargets_valid k u.targets (fun i => u.fields i a slot b) p (u.event a slot b).emit) w
  · simp only [SolanaM.require, mt enough.mp h, Nat.lt_of_not_ge h, ↓reduceIte]
    exact ⟨s, rfl⟩

def WrittenEv (x : Inputs ι) (slot : UInt64) (ps : Fin k → Ptr) (w t : SvmState) : Prop :=
  match u.eval x slot with
  | .error _ => False
  | .ok (fs, ev) => t.mem = (writeWordsN k ps fs w).mem ∧ t.logs = ev.applyLogs w.logs

theorem foreign (x : Inputs ι) (slot : UInt64) {owner pid : Pubkey} (ne : pid ≠ owner) :
    (u.model x slot).Foreign owner pid := by
  unfold model evalWords
  cases u.eval x slot with
  | error => exact ne
  | ok res => exact contractNGo_foreign ne k _ res.1 (.require true) ne

open Contract in
/-- `verifySlots` from any state with the serialized memory, whatever it assumes about called programs. -/
theorem verifyAt {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (safe : u.Safe) (bound : u.Bounded) (b : TxSlotBundle c ms sg ix pid ms.length)
    (index : ι → Fin ms.length) (full : ∀ j, b.nonDup (index j) = true) (st : SvmState)
    (same : st.mem = b.sPre.mem) (slot : UInt64) {clock : SolanaM UInt64} {w : SvmState} {prog : SolanaM Unit}
    (time : TxExecState (fun _ => False) clock st slot w)
    (route : prog st = u.run clock (slotCursor b index) st) :
    let idx := fun i => index (u.targets i)
    let x := inputs c ms sg ix pid index
    Verified (u.model x slot) (fun _ _ => False) ⟨pid, ms, sg⟩ c st
      prog (dirtyData b (slotsListN k idx)) (u.WrittenEv x slot (fun i => b.dataPtr (idx i)) w) := by
  let idx := fun i => index (u.targets i)
  let x := inputs c ms sg ix pid index
  have hRes : Performs (prog st) w (fun i => b.dataPtr (idx i)) (u.eval x slot) :=
    route ▸ u.performs bound (p := slotCursor b index) (x := x) b.ixSlice_len_toNat
      (decodeSlots b index full (Query.Update.memStackOr_of_mem_eq same)) time.run
  have before : MemStackOr b.sPre w (fun _ => False) := fun x h => (time.mem x h).trans (congrFun same x)
  dsimp only [model, evalWords]
  cases eq : u.eval (inputs c ms sg ix pid index) slot with
  | error e =>
    rw [show u.eval x slot = _ from eq] at hRes
    obtain ⟨t, err⟩ := hRes
    have dis : ¬ (UpdateN.contract (fun i => b.key (idx i)) (.error e)).Enabled
        (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty := by simp [UpdateN.contract, Enabled]
    exact ⟨err ▸ .err dis, fun h => False.elim (dis h)⟩
  | ok pair =>
    rcases pair with ⟨fs, ev⟩
    rw [show u.eval x slot = _ from eq] at hRes
    obtain ⟨hDist, hOk⟩ := safe x slot fs ev eq
    let cont := wordStoresN k (fun i => b.dataPtr (idx i)) fs ev.emit
    have runAll := fwd_bind (f := fun _ => cont) time
      (run_storesN k idx fs (fun i => full (u.targets i)) (fun i => (hOk i).2.2) (ev.fwd_emit _))
    have exec : TxExecState (dirtyData b (slotsListN k idx)) prog st () _ :=
      { runAll.weaken fun _ hx => hx.elim False.elim id with
        run := hRes.trans ((CheckedDispatch.bind_ok (f := fun _ => cont) time.run).symm.trans runAll.run) }
    have bytes := encode_wordsN (s := ⟨pid, ms, sg⟩) (b := b)
      (fun i => full (u.targets i)) hDist (fun i => (hOk i).2.2) before rfl
    have en : (UpdateN.contract (fun i => b.key (idx i)) (.ok fs)).Enabled
        (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty :=
      contractNGo_enabled k _ fs (.require true) rfl (fun _ => rfl) hDist hOk
    have hLogs : (ev.nextState (writeWordsN k (fun i => b.dataPtr (idx i)) fs w)).logs = ev.applyLogs w.logs := by
      simp [DeclEvent.nextState, writeWordsN_logs_eq]
    have hWrit : u.WrittenEv x slot (fun i => b.dataPtr (idx i)) w
        (ev.nextState (writeWordsN k (fun i => b.dataPtr (idx i)) fs w)) := by
      unfold WrittenEv
      rw [show u.eval x slot = .ok (fs, ev) from eq]
      exact ⟨rfl, hLogs⟩
    exact ⟨exec.run ▸ .ok en bytes, fun _ => ⟨(), _, exec, hWrit⟩⟩

open Contract in
/-- `verifyAt` on the serialized state of `serializeTx`. -/
theorem verifySlots {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (safe : u.Safe) (bound : u.Bounded) (b : TxSlotBundle c ms sg ix pid ms.length)
    (index : ι → Fin ms.length) (full : ∀ j, b.nonDup (index j) = true) (sp slot : UInt64)
    {clock : SolanaM UInt64} {w : SvmState} {prog : SolanaM Unit}
    (time : TxExecState (fun _ => False) clock { b.sPre with stackSp := sp } slot w)
    (route : prog { b.sPre with stackSp := sp } =
      u.run clock (slotCursor b index) { b.sPre with stackSp := sp }) :
    let idx := fun i => index (u.targets i)
    let x := inputs c ms sg ix pid index
    Verified (u.model x slot) (fun _ _ => False) ⟨pid, ms, sg⟩ c { b.sPre with stackSp := sp }
      prog (dirtyData b (slotsListN k idx)) (u.WrittenEv x slot (fun i => b.dataPtr (idx i)) w) :=
  verifyAt u safe bound b index full { b.sPre with stackSp := sp } rfl slot time route

end UpdateNEv

/-- Declarative `k`-target verified handler with optional `DeclEvent` (default `DeclEvent.silent`, 0 CU). -/
structure VerifiedHandlerNEv (k : Nat) (ι : Type) (len : UInt64) (α β : Type) where
  targets  : Fin k → ι
  specs    : List (ι × AccountSpec ι)
  distinct : List (ι × ι) := []
  errAlias : UInt64 := Err.invalidAccountData
  read     : Query ι len.toNat α
  compute  : α → UInt64 → Scalar β
  fields   : Fin k → α → UInt64 → β → LeanSVM.Writes
  event    : α → UInt64 → β → DslEvent.DeclEvent := fun _ _ _ => DslEvent.DeclEvent.silent

namespace VerifiedHandlerNEv
open LeanSVM.Verify.DslEvent
variable {k : Nat} {ι α β : Type} {len : UInt64} (h : VerifiedHandlerNEv k ι len α β)

@[inline] def toUpdateNEv : UpdateNEv k ι len α β :=
  ⟨h.targets, guardedRead h.specs h.errAlias h.distinct h.read, h.compute, h.fields, h.event⟩
@[inline] def run (clock : SolanaM UInt64) (p : Cursor ι) : SolanaM Unit := h.toUpdateNEv.run clock p
def model (x : Inputs ι) (slot : UInt64) : Contract := h.toUpdateNEv.model x slot
@[inline] def entry {n : Nat} (h : VerifiedHandlerNEv k (Fin n) len α β)
    (clock : SolanaM UInt64) (dupErr : UInt64 := Err.invalidAccountData) (input : Ptr) : SolanaM Unit := do
  let cur ← parsePrefixStrict n input dupErr
  h.run clock cur

theorem bounded (hWf : ∀ p ∈ h.specs, p.2.WellFormed)
    (hRead : ∀ x, len.toNat ≤ x.ix.size → (∀ p ∈ h.specs, p.2.Sat x p.1) →
      (∀ p ∈ h.distinct, x.key p.1 ≠ x.key p.2) → h.read.bounded x) : h.toUpdateNEv.Bounded :=
  guardedRead_bounded h.specs h.errAlias h.distinct h.read hWf hRead

theorem safe {tSpecs : Fin k → AccountSpec ι}
    (hDist : ∀ i j : Fin k, i ≠ j →
      (h.targets i, h.targets j) ∈ h.distinct ∨ (h.targets j, h.targets i) ∈ h.distinct)
    (hMem : ∀ i : Fin k, (h.targets i, tSpecs i) ∈ h.specs)
    (hWr : ∀ i : Fin k, (tSpecs i).writable = true) (hOwn : ∀ i : Fin k, (tSpecs i).owner = .program)
    (hFields : ∀ x a slot b, len.toNat ≤ x.ix.size → (∀ p ∈ h.specs, p.2.Sat x p.1) →
      (∀ p ∈ h.distinct, x.key p.1 ≠ x.key p.2) → h.read.eval x = .ok a → (h.compute a slot).eval = .ok b →
      ∀ i : Fin k, Contract.Fits (tSpecs i).minSize.toNat (h.fields i a slot b).words) : h.toUpdateNEv.Safe := by
  intro x slot fs ev hOk
  obtain ⟨hIx, a, hFull, b, hComp, rfl, rfl⟩ := (h.toUpdateNEv.eval_ok_iff x slot fs ev).mp hOk
  obtain ⟨hSatAll, hDistAll, hReadOk⟩ := (guardedRead_eval_ok_iff h.specs h.errAlias h.distinct h.read x a).mp hFull
  refine ⟨fun i j hij => (hDist i j hij).elim (hDistAll _) fun hm => (hDistAll _ hm).symm, fun i => ?_⟩
  have hSat := hSatAll (h.targets i, tSpecs i) (hMem i)
  have hOwnEq : (x.acct (h.targets i)).owner = x.pid := by simpa [hOwn i] using hSat.owner
  exact ⟨hSat.writable (hWr i), hOwnEq, hSat.fitsWords (hFields x a slot b hIx hSatAll hDistAll hReadOk hComp i)⟩

def PostSpec (x : Inputs ι) (slot : UInt64) (w post : SvmState) (ps : Fin k → Ptr) : Prop :=
  len.toNat ≤ x.ix.size ∧ (∀ q ∈ h.specs, q.2.Sat x q.1) ∧ (∀ q ∈ h.distinct, x.key q.1 ≠ x.key q.2) ∧
  match h.read.eval x with
  | .error _ => False
  | .ok a => match (h.compute a slot).eval with
    | .error _ => False
    | .ok b =>
      post.mem = (writeWordsN k ps (fun i => (h.fields i a slot b).words) w).mem ∧
      post.logs = (h.event a slot b).applyLogs w.logs

theorem backward_ok (bound : h.toUpdateNEv.Bounded) {x : Inputs ι} {cur : Cursor ι} {s w post : SvmState}
    {clock : SolanaM UInt64} {slot : UInt64} (packet : cur.ix.len.toNat = x.ix.size)
    (reads : len.toNat ≤ x.ix.size → Decodes len.toNat x cur s) (time : clock s = .ok slot w)
    (hOk : h.run clock cur s = .ok () post) :
    h.PostSpec x slot w post (fun i => AccountView.dataPtr (cur.slot (h.targets i))) := by
  have hPerf := h.toUpdateNEv.performs bound packet reads time
  cases hEv : h.toUpdateNEv.eval x slot with
  | error _ =>
    rw [hEv] at hPerf
    obtain ⟨_, hErr⟩ := hPerf
    rw [show h.toUpdateNEv.run clock cur s = .ok () post from hOk] at hErr
    cases hErr
  | ok pair =>
    rcases pair with ⟨fs, ev⟩
    rw [hEv] at hPerf
    obtain ⟨hIx, a, hFull, b, hComp, hFs, hEvent⟩ := (h.toUpdateNEv.eval_ok_iff x slot fs ev).mp hEv
    obtain ⟨hSat, hDist, hRead⟩ := (guardedRead_eval_ok_iff h.specs h.errAlias h.distinct h.read x a).mp hFull
    rw [show h.toUpdateNEv.run clock cur s = .ok () post from hOk] at hPerf
    refine ⟨hIx, hSat, hDist, ?_⟩
    dsimp only [toUpdateNEv] at hComp hFs hEvent
    simp only [hRead, hComp]
    have ⟨hMem, hLogs⟩ := DeclEvent.emit_ok_mem_logs (wordStoresN_ok_tail hPerf.symm)
    rw [writeWordsN_logs_eq] at hLogs
    exact ⟨hFs ▸ hMem, hEvent ▸ hLogs⟩

theorem backward_ok_prefix {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {n : Nat} (h : VerifiedHandlerNEv k (Fin n) len α β) (bound : h.toUpdateNEv.Bounded)
    (b : TxSlotBundle c ms sg ix pid ms.length) (hCpi : VerifyCpiHandler) (sp dupErr : UInt64)
    (hLen : n ≤ ms.length) (hNd : ∀ j : Fin n, b.nonDup (prefixIndex n hLen j) = true)
    {clock : SolanaM UInt64} {slot : UInt64} {w post : SvmState}
    (time : clock { b.sPreCpi hCpi with stackSp := sp } = .ok slot w)
    (hOk : h.entry clock dupErr ACC_MEM_LO { b.sPreCpi hCpi with stackSp := sp } = .ok () post) :
    h.PostSpec (inputs c ms sg ix pid (prefixIndex n hLen)) slot w post
      (fun i => b.dataPtr (prefixIndex n hLen (h.targets i)).val) := by
  unfold entry at hOk
  rw [bind_ok (parsePrefixStrict_valid_mem (s := { b.sPreCpi hCpi with stackSp := sp })
    n dupErr b hLen hNd rfl)] at hOk
  exact h.backward_ok bound b.ixSlice_len_toNat
    (fun hIx => decodeSlots b (prefixIndex n hLen) hNd (memStackOr_sPreCpi b hCpi sp) hIx) time hOk

theorem verify_prefix {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {n : Nat} (h : VerifiedHandlerNEv k (Fin n) len α β) (safe : h.toUpdateNEv.Safe)
    (bound : h.toUpdateNEv.Bounded) (S : StrictInput.Prefix n c ms sg ix pid) (dupErr sp slot : UInt64)
    (hLen : n ≤ ms.length) {clock : SolanaM UInt64} {w : SvmState}
    (time : TxExecState (fun _ => False) clock { S.slots.sPre with stackSp := sp } slot w) :
    let idx := prefixIndex n hLen
    let tIdx := fun i => idx (h.targets i)
    Verified (h.model (inputs c ms sg ix pid idx) slot) (fun _ _ => False) ⟨pid, ms, sg⟩ c
      { S.slots.sPre with stackSp := sp } (h.entry clock dupErr ACC_MEM_LO)
      (dirtyData S.slots (slotsListN k tIdx))
      (h.toUpdateNEv.WrittenEv (inputs c ms sg ix pid idx) slot (fun i => S.slots.dataPtr (tIdx i)) w) :=
  h.toUpdateNEv.verifySlots safe bound S.slots (prefixIndex n hLen) (fun j => S.full _ j.isLt) sp slot time (by
    dsimp only [entry]
    rw [bind_ok (parsePrefixStrict_valid_mem (s := { S.slots.sPre with stackSp := sp })
      n dupErr S.slots hLen (fun j => S.full _ j.isLt) rfl)]
    rfl)

@[inline] def mk2 {ι α β : Type} {len : UInt64} (t₁ t₂ : ι)
    (specs : List (ι × AccountSpec ι)) (distinct : List (ι × ι)) (read : Query ι len.toNat α)
    (compute : α → UInt64 → Scalar β) (f₁ f₂ : α → UInt64 → β → LeanSVM.Writes)
    (event : α → UInt64 → β → DeclEvent := fun _ _ _ => DeclEvent.silent)
    (errAlias : UInt64 := Err.invalidAccountData) : VerifiedHandlerNEv 2 ι len α β :=
  ⟨fun i => match i.val with | 0 => t₁ | _ => t₂, specs, distinct, errAlias, read, compute,
    fun i => match i.val with | 0 => f₁ | _ => f₂, event⟩

@[inline] def mk3 {ι α β : Type} {len : UInt64} (t₁ t₂ t₃ : ι)
    (specs : List (ι × AccountSpec ι)) (distinct : List (ι × ι)) (read : Query ι len.toNat α)
    (compute : α → UInt64 → Scalar β) (f₁ f₂ f₃ : α → UInt64 → β → LeanSVM.Writes)
    (event : α → UInt64 → β → DeclEvent := fun _ _ _ => DeclEvent.silent)
    (errAlias : UInt64 := Err.invalidAccountData) : VerifiedHandlerNEv 3 ι len α β :=
  ⟨vec3 t₁ t₂ t₃, specs, distinct, errAlias, read, compute, vec3 f₁ f₂ f₃, event⟩

@[inline] def mk4 {ι α β : Type} {len : UInt64} (t₁ t₂ t₃ t₄ : ι)
    (specs : List (ι × AccountSpec ι)) (distinct : List (ι × ι)) (read : Query ι len.toNat α)
    (compute : α → UInt64 → Scalar β) (f₁ f₂ f₃ f₄ : α → UInt64 → β → LeanSVM.Writes)
    (event : α → UInt64 → β → DeclEvent := fun _ _ _ => DeclEvent.silent)
    (errAlias : UInt64 := Err.invalidAccountData) : VerifiedHandlerNEv 4 ι len α β :=
  ⟨vec4 t₁ t₂ t₃ t₄, specs, distinct, errAlias, read, compute, vec4 f₁ f₂ f₃ f₄, event⟩

end VerifiedHandlerNEv

/-- Flatten a `VerifiedHandlerN` / `VerifiedHandlerNEv` / `UpdateN` / `UpdateNEv` application into
    straight-line zero-allocation `SolanaM`, anchored to the spec by kernel `Eq.refl`. -/
macro "unroll_multi " "[" ds:ident,* "]" t:term : term =>
  `(unroll_handler [LeanSVM.Verify.DslMultiWrite.VerifiedHandlerN.run,
    LeanSVM.Verify.DslMultiWrite.VerifiedHandlerN.toUpdateN,
    LeanSVM.Verify.DslMultiWrite.UpdateN.run,
    LeanSVM.Verify.DslMultiWrite.VerifiedHandlerNEv.run,
    LeanSVM.Verify.DslMultiWrite.VerifiedHandlerNEv.toUpdateNEv,
    LeanSVM.Verify.DslMultiWrite.UpdateNEv.run,
    LeanSVM.Verify.DslMultiWrite.emitTargets,
    LeanSVM.Verify.DslMultiWrite.vec3, LeanSVM.Verify.DslMultiWrite.vec4,
    LeanSVM.Verify.DslMultiWrite.VerifiedHandlerN.mk3,
    LeanSVM.Verify.DslMultiWrite.VerifiedHandlerN.mk4,
    LeanSVM.Verify.DslMultiWrite.VerifiedHandlerNEv.mk2,
    LeanSVM.Verify.DslMultiWrite.VerifiedHandlerNEv.mk3,
    LeanSVM.Verify.DslMultiWrite.VerifiedHandlerNEv.mk4,
    Fin.succ, $ds,*] $t)
end LeanSVM.Verify.DslMultiWrite
