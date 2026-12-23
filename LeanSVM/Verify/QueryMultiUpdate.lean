import LeanSVM.Verify.QueryUpdate
import LeanSVM.Verify.HandlerLedger

/-! Validated two-account update: query guards, clock and scalar compute, word stores
    to two distinct writable program-owned accounts, and event log. -/
namespace LeanSVM.Verify.Query
open ConstructiveChainAuto HandlerContract TxForward TxCommitFrame

/-- Query the entry snapshot, read the clock, calculate final values and commit
    word batches to two distinct target accounts. -/
structure Update2 (ι : Type) (len : UInt64) (α β : Type) where
  first : ι
  second : ι
  read : Query ι len.toNat α
  compute : α → UInt64 → Scalar β
  fields₁ : α → UInt64 → β → LeanSVM.Writes
  fields₂ : α → UInt64 → β → LeanSVM.Writes
  event : α → UInt64 → β → Event

namespace Update2
variable {ι α β : Type} {len : UInt64} (u : Update2 ι len α β)

@[inline] def run (clock : SolanaM UInt64) (p : Cursor ι) : SolanaM Unit := do
  SolanaM.require (p.ix.len >= len) Err.invalidInstructionData
  let a ← u.read.run p
  let slot ← clock
  let b ← (u.compute a slot).run
  (u.fields₁ a slot b).emit (AccountView.dataPtr (p.slot u.first))
    ((u.fields₂ a slot b).emit (AccountView.dataPtr (p.slot u.second)) (u.event a slot b).emit)

def eval (x : Inputs ι) (slot : UInt64) : Except UInt64 (Contract.Words × Contract.Words) := do
  if x.ix.size < len.toNat then throw Err.invalidInstructionData
  let a ← u.read.eval x
  let b ← (u.compute a slot).eval
  return ((u.fields₁ a slot b).words, (u.fields₂ a slot b).words)

/-- Includes reads on the path to rejection. The instruction length check precedes the query. -/
def Bounded : Prop := ∀ x : Inputs ι, len.toNat ≤ x.ix.size → u.read.bounded x

/-- Distinctness, write permissions, program ownership and bounds for both targets. -/
def Safe : Prop :=
  ∀ x slot fs₁ fs₂, u.eval x slot = .ok (fs₁, fs₂) →
    x.key u.first ≠ x.key u.second ∧
    x.writable u.first = true ∧ (x.acct u.first).owner = x.pid ∧ Contract.Fits (x.acct u.first).data.size fs₁ ∧
    x.writable u.second = true ∧ (x.acct u.second).owner = x.pid ∧ Contract.Fits (x.acct u.second).data.size fs₂

def contract (k₁ k₂ : Pubkey) : Except UInt64 (Contract.Words × Contract.Words) → Contract
  | .error _ => .require false
  | .ok (fs₁, fs₂) => .seq (.words k₁ fs₁) (.words k₂ fs₂)

def model (x : Inputs ι) (slot : UInt64) : Contract :=
  contract (x.key u.first) (x.key u.second) (u.eval x slot)

theorem eval_ok (x : Inputs ι) (slot : UInt64) (fs₁ fs₂ : Contract.Words) :
    u.eval x slot = .ok (fs₁, fs₂) ↔ len.toNat ≤ x.ix.size ∧
      ∃ v, u.read.eval x = .ok v ∧ ∃ b, (u.compute v slot).eval = .ok b ∧
        (u.fields₁ v slot b).words = fs₁ ∧ (u.fields₂ v slot b).words = fs₂ := by
  unfold eval
  split
  · rename_i short
    simp only [Nat.not_le.mpr short, false_and]
    exact iff_false_intro fun h => by cases h
  rename_i fits
  simp only [Nat.le_of_not_lt fits, true_and, succeeds_bind, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq]

theorem words_foreign (k : Pubkey) (fs : Contract.Words) {owner pid : Pubkey} (ne : pid ≠ owner) :
    (Contract.words k fs).Foreign owner pid := by
  induction fs with
  | nil => exact ne
  | cons _ _ ih => exact ⟨ne, ih⟩

theorem foreign (x : Inputs ι) (slot : UInt64) {owner pid : Pubkey} (ne : pid ≠ owner) :
    (u.model x slot).Foreign owner pid := by
  unfold model
  cases u.eval x slot with
  | error => exact ne
  | ok fs => exact ⟨words_foreign _ _ ne, words_foreign _ _ ne⟩

theorem words_other (k x : Pubkey) (fs : Contract.Words) (db : AccountDb) (ne : x ≠ k) :
    (Contract.words k fs).apply db x = db x := by
  induction fs generalizing db with
  | nil => rfl
  | cons _ _ ih =>
    refine (ih _).trans ?_
    simp [Contract.apply, ne]

private theorem words_at (k : Pubkey) (fs : Contract.Words) {db₁ db₂ : AccountDb} (eq : db₁ k = db₂ k) :
    (Contract.words k fs).apply db₁ k = (Contract.words k fs).apply db₂ k := by
  induction fs generalizing db₁ db₂ with
  | nil => exact eq
  | cons f _ ih =>
    apply ih
    simp [Contract.apply, eq]

def Performs (out : SvmStep Unit) (w : SvmState) (p₁ p₂ : Ptr) :
    Except UInt64 (Contract.Words × Contract.Words) → Prop
  | .error e => ∃ t, out = .err e t
  | .ok (fs₁, fs₂) => ∃ event : Event, out = wordStores p₁ fs₁ (wordStores p₂ fs₂ event.emit) w

theorem performs (bound : u.Bounded) {x : Inputs ι} {p : Cursor ι} {s w : SvmState}
    {clock : SolanaM UInt64} {slot : UInt64}
    (packet : p.ix.len.toNat = x.ix.size) (reads : len.toNat ≤ x.ix.size → Decodes len.toNat x p s)
    (time : clock s = .ok slot w) :
    Performs (u.run clock p s) w (AccountView.dataPtr (p.slot u.first)) (AccountView.dataPtr (p.slot u.second))
      (u.eval x slot) := by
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
        rw [congrFun ((u.fields₁ a slot b).valid _ _) w, (u.fields₂ a slot b).valid]
  · simp only [SolanaM.require, mt enough.mp h, Nat.lt_of_not_ge h, ↓reduceIte]
    exact ⟨s, rfl⟩

/-- Raw readback for clients that need a typed view of both updated accounts. -/
def Written (x : Inputs ι) (slot : UInt64) (p₁ p₂ : Ptr) (st t : SvmState) : Prop :=
  ∃ fs₁ fs₂ w, u.eval x slot = .ok (fs₁, fs₂) ∧ MemStackOr st w (fun _ => False) ∧
    t.mem = (Contract.writeWords p₂ (Contract.writeWords p₁ w fs₁) fs₂).mem

private theorem writeU8_mem_congr {s₁ s₂ : SvmState} {a x : Ptr} {b : UInt8} (h : s₁.mem x = s₂.mem x) :
    (s₁.writeU8 a b).mem x = (s₂.writeU8 a b).mem x := by
  simp only [SvmState.writeU8]
  split
  · rfl
  · exact h

private theorem writeU64_mem_congr {s₁ s₂ : SvmState} {a x : Ptr} {v : UInt64} (h : s₁.mem x = s₂.mem x) :
    (s₁.writeU64 a v).mem x = (s₂.writeU64 a v).mem x := by
  unfold SvmState.writeU64
  exact writeU8_mem_congr (writeU8_mem_congr (writeU8_mem_congr (writeU8_mem_congr
    (writeU8_mem_congr (writeU8_mem_congr (writeU8_mem_congr (writeU8_mem_congr h)))))))

private theorem writeWords_mem_congr {p x : Ptr} {s₁ s₂ : SvmState} {fs : Contract.Words}
    (h : s₁.mem x = s₂.mem x) : (Contract.writeWords p s₁ fs).mem x = (Contract.writeWords p s₂ fs).mem x := by
  induction fs generalizing s₁ s₂ with
  | nil => exact h
  | cons f _ ih => exact ih (writeU64_mem_congr h)

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

private theorem slot_read_congr {s : Scope} {b : TxSlotBundle c s.metas s.signers ix s.program s.metas.length}
    {q : Fin s.metas.length} (nd : b.nonDup q = true) {s₁ s₂ : SvmState}
    (lenEq : s₂.readU64 (b.slotPtr q + ABI.accDataLenOffset) = UInt64.ofNat (b.acct q).data.size)
    (agree : ∀ x, (b.slotPtr q).toNat ≤ x.toNat →
      x.toNat < (b.slotPtr q).toNat + 88 + (b.acct q).data.size → s₁.mem x = s₂.mem x) :
    readChainAcctFromSlot s₁ (b.key q) (b.slotPtr q) (b.acct q).executable =
      readChainAcctFromSlot s₂ (b.key q) (b.slotPtr q) (b.acct q).executable := by
  have info := (b.slot_info nd).2.1
  have rangeEq (base w : UInt64) (fit : base.toNat + w.toNat ≤ 88 + (b.acct q).data.size) :
      memEqRange s₁.mem s₂.mem (b.slotPtr q + base) w := by
    intro x hx
    unfold inSpan at hx
    rw [u64_add_toNat_noWrap (by omega)] at hx
    exact agree x (by omega) (by omega)
  have bound (base : UInt64) (w : Nat) (fit : base.toNat + w ≤ 88 + (b.acct q).data.size) :
      (b.slotPtr q + base).toNat + w ≤ 2 ^ 64 := by
    rw [u64_add_toNat_noWrap (by omega)]
    omega
  have h88 : ∀ n, n ≤ 88 → n ≤ 88 + (b.acct q).data.size := fun _ h => Nat.le_trans h (Nat.le_add_right _ _)
  have own := readPubkey_eq_of_memEqRange (bound ABI.accOwnerOffset 32 (h88 _ (by decide)))
    (rangeEq ABI.accOwnerOffset 32 (h88 _ (by decide)))
  have lam := readU64_eq_of_memEqRange (bound ABI.accLamportsOffset 8 (h88 _ (by decide)))
    (rangeEq ABI.accLamportsOffset 8 (h88 _ (by decide)))
  have dlen := readU64_eq_of_memEqRange (bound ABI.accDataLenOffset 8 (h88 _ (by decide)))
    (rangeEq ABI.accDataLenOffset 8 (h88 _ (by decide)))
  have data : readByteArray s₁ (b.slotPtr q + ABI.accDataOffset)
      (s₁.readU64 (b.slotPtr q + ABI.accDataLenOffset)).toNat =
      readByteArray s₂ (b.slotPtr q + ABI.accDataOffset)
      (s₂.readU64 (b.slotPtr q + ABI.accDataLenOffset)).toNat := by
    rw [dlen, lenEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    apply byteArray_ext_of_read_eq (by rw [readByteArray_size, readByteArray_size])
    intro k hk
    rw [readByteArray_size] at hk
    rw [byteArrayRead_readByteArray _ _ _ _ hk, byteArrayRead_readByteArray _ _ _ _ hk]
    have hD : (b.slotPtr q + ABI.accDataOffset).toNat = (b.slotPtr q).toNat + 88 :=
      u64_add_toNat_noWrap (by change _ + 88 < _
                               omega)
    have hK : (b.slotPtr q + ABI.accDataOffset + UInt64.ofNat k).toNat = (b.slotPtr q).toNat + 88 + k := by
      rw [u64_add_ofNat_toNat_noWrap (by omega), hD]
    exact agree _ (by omega) (by omega)
  unfold readChainAcctFromSlot AccountView.ownerPtr AccountView.dataPtr
  dsimp only
  rw [own, lam, data]

private theorem outside_dirty_single {s : Scope}
    {b : TxSlotBundle c s.metas s.signers ix s.program s.metas.length}
    {q r : Fin s.metas.length} (ne : q ≠ r) (hq : b.nonDup q = true) (hr : b.nonDup r = true) {x : Ptr}
    (inQ : (b.slotPtr q).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr q).toNat + 88 + (b.acct q).data.size) :
    ¬ stackOrRegion (dirtyData b [r]) x := by
  have infoQ := (b.slot_info hq).1
  have infoR := (b.slot_info hr).2.1
  have hStk : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have disj := slotDisjoint ne hq hr
  unfold SlotDisjoint at disj
  rintro (stk | ⟨k, hk, _, span⟩)
  · omega
  · have hkr : k = r := Fin.ext (List.mem_singleton.mp hk)
    subst hkr
    unfold inSpanNat at span
    have hD : (b.dataPtr k).toNat = (b.slotPtr k).toNat + 88 :=
      u64_add_toNat_noWrap (by change _ + 88 < _
                               omega)
    rw [hD] at span
    omega

open Contract in
theorem encode_words2 {s : Scope}
    {b : TxSlotBundle c s.metas s.signers ix s.program s.metas.length}
    {i j : Fin s.metas.length} {fs₁ fs₂ : Words} {w post : SvmState}
    (hi : b.nonDup i = true) (hj : b.nonDup j = true) (neKey : b.key i ≠ b.key j)
    (fit₁ : Contract.Fits (b.acct i).data.size fs₁) (fit₂ : Contract.Fits (b.acct j).data.size fs₂)
    (pre : MemStackOr b.sPre w (fun _ => False))
    (done : post.mem = (writeWords (b.dataPtr j) (writeWords (b.dataPtr i) w fs₁) fs₂).mem) :
    Encodes c s ((seq (words (b.key i) fs₁) (words (b.key j) fs₂)).apply c.acctOrEmpty) post := by
  let all := canonical b.hB s.program
  have allNdI : all.nonDup i = true := by simp [all, canonical, b.hNonDup i hi]
  have allNdJ : all.nonDup j = true := by simp [all, canonical, b.hNonDup j hj]
  have neFin : i ≠ j := fun h => neKey (congrArg b.key h)
  let t1 := writeWords (b.dataPtr i) w fs₁
  let t2 := writeWords (b.dataPtr j) t1 fs₂
  let t1' := writeWords (b.dataPtr j) w fs₂
  have run1 := run_stores (b := b) (i := i) (fields := fs₁) (st := w) hi fit₁ (fwd_pure t1 ())
  have run2 := run_stores (b := b) (i := j) (fields := fs₂) (st := t1) hj fit₂ (fwd_pure t2 ())
  have run2' := run_stores (b := b) (i := j) (fields := fs₂) (st := w) hj fit₂ (fwd_pure t1' ())
  have mem1 := MemStackOr.stack_then pre run1.mem
  have mem2' := MemStackOr.stack_then pre run2'.mem
  have enc1 : Encodes c s ((words (b.key i) fs₁).apply c.acctOrEmpty) t1 :=
    encode_words hi fit₁ pre mem1 rfl
  have enc2' : Encodes c s ((words (b.key j) fs₂).apply c.acctOrEmpty) t1' :=
    encode_words hj fit₂ pre mem2' rfl
  have liftMem {r : Fin s.metas.length} {s₁ s₂ : SvmState} (m : MemStackOr s₁ s₂ (dirtyData b [r])) :
      MemStackOr s₁ s₂ (dirtyData all [r]) := m.weaken fun _ hit => by
    obtain ⟨k, hk, hnd, span⟩ := hit
    exact ⟨k, hk, by simp [all, canonical, b.hNonDup k hnd], span⟩
  intro qIdx hq _ wr full
  let q : Fin s.metas.length := ⟨qIdx, hq⟩
  have nd : all.nonDup q = true := by simp [all, canonical, q, full]
  have hdrLen {r : Fin s.metas.length} {st : SvmState} (m : MemStackOr b.sPre st (dirtyData b [r])) :
      st.readU64 (all.slotPtr q + ABI.accDataLenOffset) = UInt64.ofNat (all.acct q).data.size := by
    have hdr := all.hdr_unchanged_of_inDirtyDataSlots (liftMem m) nd
    have lim := (all.slot_info nd).2.1
    exact (hdr.readU64 ⟨Nat.le_trans (by decide) (all.slot_info nd).1, by change _ + 88 < _
                                                                          omega⟩
      (by decide : ABI.accDataLenOffset.toNat + 8 ≤ 88)).symm.trans (all.slot_info nd).2.2.2.2.2.2.1
  by_cases hqj : q = j
  · subst hqj
    have eqSlot : readChainAcctFromSlot post (all.key q) (all.slotPtr q) (all.acct q).executable =
        readChainAcctFromSlot t1' (all.key q) (all.slotPtr q) (all.acct q).executable := by
      refine slot_read_congr (s := s) (b := all) nd (hdrLen mem2') fun x lo hiX => ?_
      rw [done]
      exact writeWords_mem_congr (liftMem run1.mem x (outside_dirty_single neFin.symm nd allNdI ⟨lo, hiX⟩))
    have hEnc : readChainAcctFromSlot t1' (all.key q) (all.slotPtr q) (all.acct q).executable =
        (words (b.key q) fs₂).apply c.acctOrEmpty (all.key q) := enc2' qIdx hq wr full
    exact eqSlot.trans (hEnc.trans
      (words_at (b.key q) fs₂ (words_other (b.key i) (b.key q) fs₁ c.acctOrEmpty neKey.symm)).symm)
  · have neKj : all.key q ≠ b.key j := fun e => hqj (Fin.ext
      (txAccSpecs_nonDup_unique c s.metas s.signers q.isLt j.isLt (all.hNonDup q nd) (b.hNonDup j hj) e))
    have eqSlot : readChainAcctFromSlot post (all.key q) (all.slotPtr q) (all.acct q).executable =
        readChainAcctFromSlot t1 (all.key q) (all.slotPtr q) (all.acct q).executable := by
      refine slot_read_congr (s := s) (b := all) nd (hdrLen mem1) fun x lo hiX => ?_
      rw [done]
      exact liftMem run2.mem x (outside_dirty_single hqj nd allNdJ ⟨lo, hiX⟩)
    have hEnc : readChainAcctFromSlot t1 (all.key q) (all.slotPtr q) (all.acct q).executable =
        (words (b.key i) fs₁).apply c.acctOrEmpty (all.key q) := enc1 qIdx hq wr full
    exact eqSlot.trans (hEnc.trans (words_other (b.key j) (all.key q) fs₂ _ neKj).symm)

private theorem enabled_rest (safe : u.Safe) (index : ι → Fin ms.length) (es : List TrailEntry) (slot : UInt64) :
    let x : Inputs ι := { inputs c ms sg ix pid index with rest := es }
    (u.model x slot).Enabled (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty ↔
      ∃ fields, u.eval x slot = .ok fields := by
  let x : Inputs ι := { inputs c ms sg ix pid index with rest := es }
  dsimp only [model]
  cases eq : u.eval { inputs c ms sg ix pid index with rest := es } slot with
  | error => simp [contract, Contract.Enabled]
  | ok fs =>
    obtain ⟨fs₁, fs₂⟩ := fs
    obtain ⟨ne, wr₁, own₁, fit₁, wr₂, own₂, fit₂⟩ := safe x slot fs₁ fs₂ eq
    have same₂ := words_other (x.key u.first) (x.key u.second) fs₁ c.acctOrEmpty ne.symm
    refine ⟨fun _ => ⟨(fs₁, fs₂), rfl⟩, fun _ => ⟨Contract.words_enabled wr₁ own₁ fit₁, ?_⟩⟩
    exact Contract.words_enabled wr₂ (by rw [same₂]
                                         exact own₂) (by rw [same₂]
                                                         exact fit₂)

theorem enabled (safe : u.Safe) (index : ι → Fin ms.length) (slot : UInt64) :
    let x := inputs c ms sg ix pid index
    (u.model x slot).Enabled (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty ↔
      ∃ fields, u.eval x slot = .ok fields :=
  u.enabled_rest safe index [] slot

open Contract in
/-- `verifyAt` for a cursor that also carries trailing accounts, from any state that has the serialized memory
outside the stack: `es` is what the query sees in them. -/
theorem verifyDecoded (safe : u.Safe) (bound : u.Bounded) (b : TxSlotBundle c ms sg ix pid ms.length)
    (index : ι → Fin ms.length) (full : ∀ j, b.nonDup (index j) = true)
    (es : List TrailEntry) (rest : Trailing) (st : SvmState) (frame : MemStackOr b.sPre st (fun _ => False))
    (reads : len.toNat ≤ ix.size → Decodes len.toNat { inputs c ms sg ix pid index with rest := es }
      { slotCursor b index with rest := rest } st)
    (slot : UInt64)
    {clock : SolanaM UInt64} {w : SvmState} {prog : SolanaM Unit}
    (time : TxExecState (fun _ => False) clock st slot w)
    (route : prog st = u.run clock { slotCursor b index with rest := rest } st) :
    let i := index u.first
    let j := index u.second
    let x : Inputs ι := { inputs c ms sg ix pid index with rest := es }
    Verified (u.model x slot) (fun _ _ => False) ⟨pid, ms, sg⟩ c st
      prog (dirtyData b [i, j]) (u.Written x slot (b.dataPtr i) (b.dataPtr j) b.sPre) := by
  let i := index u.first
  let j := index u.second
  let x : Inputs ι := { inputs c ms sg ix pid index with rest := es }
  have result : Performs (prog st) w (b.dataPtr i) (b.dataPtr j) (u.eval x slot) := by
    rw [route]
    exact u.performs bound (p := { slotCursor b index with rest := rest }) (x := x) b.ixSlice_len_toNat
      reads time.run
  have before : MemStackOr b.sPre w (fun _ => False) := fun x h => (time.mem x h).trans (frame x h)
  dsimp only [model]
  cases eq : u.eval { inputs c ms sg ix pid index with rest := es } slot with
  | error e =>
    rw [show u.eval x slot = _ from eq] at result
    obtain ⟨t, err⟩ := result
    have dis : ¬ (contract (b.key i) (b.key j) (.error e)).Enabled (fun _ _ => False)
        ⟨pid, ms, sg⟩ c.acctOrEmpty := by simp [contract, Enabled]
    refine ⟨?_, fun h => False.elim (dis h)⟩
    rw [show prog _ = _ from err]
    exact .err dis
  | ok fs =>
    obtain ⟨fs₁, fs₂⟩ := fs
    rw [show u.eval x slot = _ from eq] at result
    obtain ⟨event, ok⟩ := result
    obtain ⟨ne, _, _, fit₁, _, _, fit₂⟩ := safe x slot fs₁ fs₂ eq
    let t1 := writeWords (b.dataPtr i) w fs₁
    let t2 := writeWords (b.dataPtr j) t1 fs₂
    obtain ⟨tPost, hLog, hMem⟩ := Contract.logged event.id event.a event.b event.c event.d t2
    have run2 := run_stores (b := b) (i := j) (fields := fs₂) (st := t1) (full u.second) fit₂ hLog
    let cont := wordStores (b.dataPtr i) fs₁ (wordStores (b.dataPtr j) fs₂ event.emit)
    have runAll := fwd_bind (f := fun _ => cont) time (run_stores_then (full u.first) fit₁ run2)
    have exec : TxExecState (dirtyData b [i, j]) prog st () tPost :=
      { runAll.weaken fun _ hx => by
          rcases hx with hF | hI | hJ
          · exact False.elim hF
          · exact WireAuto.dirtyData_subset_of_mem (fun _ hm => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
              exact Or.inl hm) hI
          · exact WireAuto.dirtyData_subset_of_mem (fun _ hm => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
              exact Or.inr hm) hJ with
        run := ok.trans ((CheckedDispatch.bind_ok (f := fun _ => cont) time.run).symm.trans runAll.run) }
    have bytes := encode_words2 (s := ⟨pid, ms, sg⟩) (b := b) (full u.first) (full u.second)
      ne fit₁ fit₂ before hMem
    have en : (contract (b.key i) (b.key j) (.ok (fs₁, fs₂))).Enabled
        (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty := by
      have h := (u.enabled_rest safe index es slot).mpr ⟨(fs₁, fs₂), eq⟩
      dsimp only [model] at h
      rwa [eq] at h
    refine ⟨?_, fun _ => ⟨(), tPost, exec, fs₁, fs₂, w, eq, before, hMem⟩⟩
    rw [show prog _ = _ from exec.run]
    exact .ok en bytes

/-- Validate any checked two-account update after routing, from any state with the serialized memory, whatever
it assumes about called programs. -/
theorem verifyAt (safe : u.Safe) (bound : u.Bounded) (b : TxSlotBundle c ms sg ix pid ms.length)
    (index : ι → Fin ms.length) (full : ∀ j, b.nonDup (index j) = true)
    (st : SvmState) (same : st.mem = b.sPre.mem) (slot : UInt64)
    {clock : SolanaM UInt64} {w : SvmState} {prog : SolanaM Unit}
    (time : TxExecState (fun _ => False) clock st slot w)
    (route : prog st = u.run clock (slotCursor b index) st) :
    let i := index u.first
    let j := index u.second
    let x := inputs c ms sg ix pid index
    Verified (u.model x slot) (fun _ _ => False) ⟨pid, ms, sg⟩ c st
      prog (dirtyData b [i, j]) (u.Written x slot (b.dataPtr i) (b.dataPtr j) b.sPre) :=
  u.verifyDecoded safe bound b index full [] ⟨0, 0⟩ st (Update.memStackOr_of_mem_eq same)
    (fun len => decodeSlots b index full (Update.memStackOr_of_mem_eq same) len) slot time route

open Contract in
/-- `verifyAt` on the serialized state of `serializeTx`. -/
theorem verifySlots (safe : u.Safe) (bound : u.Bounded) (b : TxSlotBundle c ms sg ix pid ms.length)
    (index : ι → Fin ms.length) (full : ∀ j, b.nonDup (index j) = true)
    (sp slot : UInt64) {clock : SolanaM UInt64} {w : SvmState} {prog : SolanaM Unit}
    (time : TxExecState (fun _ => False) clock { b.sPre with stackSp := sp } slot w)
    (route : let st := { b.sPre with stackSp := sp }
      prog st = u.run clock (slotCursor b index) st) :
    let i := index u.first
    let j := index u.second
    let x := inputs c ms sg ix pid index
    Verified (u.model x slot) (fun _ _ => False) ⟨pid, ms, sg⟩ c { b.sPre with stackSp := sp }
      prog (dirtyData b [i, j]) (u.Written x slot (b.dataPtr i) (b.dataPtr j) b.sPre) :=
  verifyAt u safe bound b index full { b.sPre with stackSp := sp } rfl slot time route

theorem verify (safe : u.Safe) (bound : u.Bounded) (S : LocalTxSetup c ms sg ix pid) (index : ι → Fin ms.length)
    (sp slot : UInt64) {clock : SolanaM UInt64} {w : SvmState} {prog : SolanaM Unit}
    (time : TxExecState (fun _ => False) clock { S.slots.sPre with stackSp := sp } slot w)
    (route : let st := { S.slots.sPre with stackSp := sp }
      prog st = u.run clock (cursor S index) st) :
    let i := index u.first
    let j := index u.second
    let x := inputs c ms sg ix pid index
    Verified (u.model x slot) (fun _ _ => False) ⟨pid, ms, sg⟩ c { S.slots.sPre with stackSp := sp }
      prog (dirtyData S.slots [i, j]) (u.Written x slot (S.slots.dataPtr i) (S.slots.dataPtr j) S.slots.sPre) :=
  verifySlots u safe bound S.slots index (fun _ => S.nonDup _) sp slot time route

/-- Updating two accounts owned by a non-SPL program preserves `LedgerFunds`. -/
theorem ledger {pda : Pubkey → Pubkey → Prop} {s : Scope} {next : Chain} {ok : Bool}
    (x : Inputs ι) (slot : UInt64) (run : (u.model x slot).Outcome pda s c ok next.accts)
    (token : s.program ≠ splTokenProgId) (initial : LedgerFunds c) : LedgerFunds next :=
  run.ledger (u.foreign x slot token) initial

end Update2
end LeanSVM.Verify.Query
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.Query.Update2."
