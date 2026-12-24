import LeanSVM.Verify.VerifiedHandler
import LeanSVM.Verify.HandlerCpiWriteback
import LeanSVM.Verify.DslEvent

/-!
Generic multi-account validated updates (`UpdateN`, `VerifiedHandlerN`) for arbitrary `k : Nat`
targets. `vec3` and `vec4` give the targets and the writes of three or four accounts.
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
theorem contractNGo_other {x : Pubkey} :
    ∀ (k : Nat) (ks : Fin k → Pubkey) (fs : Fin k → Contract.Words) (acc : Contract) (db : AccountDb),
    (∀ i : Fin k, x ≠ ks i) → (contractNGo k ks fs acc).apply db x = acc.apply db x
  | 0, _, _, _, _, _ => rfl
  | k + 1, ks, fs, acc, db, hNe => by
    dsimp only [contractNGo]
    rw [contractNGo_other k (fun i => ks i.succ) (fun i => fs i.succ)
      (.seq acc (.words (ks 0) (fs 0))) db (fun i => hNe i.succ)]
    exact Contract.words_other (ks 0) x (fs 0) (acc.apply db) (hNe 0)
theorem contractN_other {k : Nat} {ks : Fin k → Pubkey} {fs : Fin k → Contract.Words}
    {db : AccountDb} {x : Pubkey} (hNe : ∀ i : Fin k, x ≠ ks i) :
    (contractN k ks fs).apply db x = db x := contractNGo_other k ks fs (.require true) db hNe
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
      (Contract.words_other (b.key j) (all.key q) fsJ _ neKj).symm)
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
        rw [Contract.words_other (b.key (idx 0)) (b.key (idx i.succ)) (fs 0) _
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
variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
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
end VerifiedHandlerN

/-! ### 3. Three and four targets -/
@[inline] def vec3 {α : Type} (a₀ a₁ a₂ : α) : Fin 3 → α
  | ⟨0, _⟩ => a₀ | ⟨1, _⟩ => a₁ | ⟨2, _⟩ => a₂
@[inline] def vec4 {α : Type} (a₀ a₁ a₂ a₃ : α) : Fin 4 → α
  | ⟨0, _⟩ => a₀ | ⟨1, _⟩ => a₁ | ⟨2, _⟩ => a₂ | ⟨3, _⟩ => a₃
theorem vec3_0 {α : Type} (a₀ a₁ a₂ : α) : vec3 a₀ a₁ a₂ 0 = a₀ := rfl
theorem vec3_1 {α : Type} (a₀ a₁ a₂ : α) : vec3 a₀ a₁ a₂ 1 = a₁ := rfl
theorem vec3_2 {α : Type} (a₀ a₁ a₂ : α) : vec3 a₀ a₁ a₂ 2 = a₂ := rfl
theorem vec4_0 {α : Type} (a₀ a₁ a₂ a₃ : α) : vec4 a₀ a₁ a₂ a₃ 0 = a₀ := rfl
theorem vec4_1 {α : Type} (a₀ a₁ a₂ a₃ : α) : vec4 a₀ a₁ a₂ a₃ 1 = a₁ := rfl
theorem vec4_2 {α : Type} (a₀ a₁ a₂ a₃ : α) : vec4 a₀ a₁ a₂ a₃ 2 = a₂ := rfl
theorem vec4_3 {α : Type} (a₀ a₁ a₂ a₃ : α) : vec4 a₀ a₁ a₂ a₃ 3 = a₃ := rfl
end LeanSVM.Verify.DslMultiWrite
