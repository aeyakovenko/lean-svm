import LeanSVM.Verify.QueryMultiUpdate
import LeanSVM.Verify.HandlerCpiValidate
/-! Validated two-account update with a post-write continuation (`CpiUpdate2`):
    query guards (bounded by `CpiUpdate2.Bounded`), clock and scalar compute, word stores
    to two distinct writable program-owned accounts, followed by an effectful `after`
    continuation (such as a local log or a CPI, noting reads inside `after` lie outside `Bounded`). -/
namespace LeanSVM.Verify.Query
open ConstructiveChainAuto HandlerContract TxForward TxCommitFrame
/-- Two-account update with an effectful post-local-write continuation `after`. -/
structure CpiUpdate2 (ι : Type) (len : UInt64) (α β : Type) where
  first : ι
  second : ι
  read : Query ι len.toNat α
  compute : α → UInt64 → Scalar β
  fields₁ : α → UInt64 → β → LeanSVM.Writes
  fields₂ : α → UInt64 → β → LeanSVM.Writes
  after : α → UInt64 → β → Cursor ι → SolanaM Unit
namespace CpiUpdate2
variable {ι α β : Type} {len : UInt64} (u : CpiUpdate2 ι len α β)
@[inline] def run (clock : SolanaM UInt64) (p : Cursor ι) : SolanaM Unit := do
  SolanaM.require (p.ix.len >= len) Err.invalidInstructionData
  let a ← u.read.run p
  let slot ← clock
  let b ← (u.compute a slot).run
  (u.fields₁ a slot b).emit (AccountView.dataPtr (p.slot u.first))
    ((u.fields₂ a slot b).emit (AccountView.dataPtr (p.slot u.second)) (u.after a slot b p))
def eval (x : Inputs ι) (slot : UInt64) : Except UInt64 (α × β × Contract.Words × Contract.Words) := do
  if x.ix.size < len.toNat then throw Err.invalidInstructionData
  let a ← u.read.eval x
  let b ← (u.compute a slot).eval
  return (a, b, (u.fields₁ a slot b).words, (u.fields₂ a slot b).words)
/-- Enforces SIMD-0460 read bounds on `u.read` across every branch (including zero-payout and
    rejection). Note: this constrains reads inside `u.read` only — any account reads performed
    inside the `after` continuation lie outside `CpiUpdate2.Bounded`, so callers should place
    all account reads inside `u.read`. -/
def Bounded : Prop := ∀ x : Inputs ι, len.toNat ≤ x.ix.size → u.read.bounded x
/-- Distinctness, write permissions, program ownership, and write bounds for both targets. -/
def Safe : Prop :=
  ∀ x slot a b fs₁ fs₂, u.eval x slot = .ok (a, b, fs₁, fs₂) →
    x.key u.first ≠ x.key u.second ∧
    x.writable u.first = true ∧ (x.acct u.first).owner = x.pid ∧ Contract.Fits (x.acct u.first).data.size fs₁ ∧
    x.writable u.second = true ∧ (x.acct u.second).owner = x.pid ∧ Contract.Fits (x.acct u.second).data.size fs₂
def localContract (k₁ k₂ : Pubkey) : Except UInt64 (α × β × Contract.Words × Contract.Words) → Contract
  | .error _ => .require false
  | .ok (_, _, fs₁, fs₂) => .seq (.words k₁ fs₁) (.words k₂ fs₂)
def localModel (x : Inputs ι) (slot : UInt64) : Contract :=
  localContract (x.key u.first) (x.key u.second) (u.eval x slot)
theorem eval_ok (x : Inputs ι) (slot : UInt64) (v : α) (b : β) (fs₁ fs₂ : Contract.Words) :
    u.eval x slot = .ok (v, b, fs₁, fs₂) ↔ len.toNat ≤ x.ix.size ∧ u.read.eval x = .ok v ∧
      (u.compute v slot).eval = .ok b ∧ (u.fields₁ v slot b).words = fs₁ ∧ (u.fields₂ v slot b).words = fs₂ := by
  unfold eval
  split
  · rename_i short
    simp only [Nat.not_le.mpr short, false_and]
    exact iff_false_intro fun h => by cases h
  rename_i fits
  simp only [Nat.le_of_not_lt fits, true_and, succeeds_bind, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq]
  exact ⟨fun ⟨_, ha, _, hr, rfl, rfl, h1, h2⟩ => ⟨ha, hr, h1, h2⟩,
    fun ⟨ha, hr, h1, h2⟩ => ⟨v, ha, b, hr, rfl, rfl, h1, h2⟩⟩
theorem localModel_foreign (x : Inputs ι) (slot : UInt64) {owner pid : Pubkey} (ne : pid ≠ owner) :
    (u.localModel x slot).Foreign owner pid := by
  unfold localModel
  cases u.eval x slot with
  | error => exact ne
  | ok _ => exact ⟨Update2.words_foreign _ _ ne, Update2.words_foreign _ _ ne⟩
private theorem wordStores_eq (p : Ptr) (fs : Contract.Words) (tail : SolanaM Unit) (w : SvmState) :
    wordStores p fs tail w = tail (Contract.writeWords p w fs) := by
  induction fs generalizing w with
  | nil => rfl
  | cons _ _ ih => exact ih _

/-- On failure preserve the exact error code. On success execute both word batches then `u.after`. -/
def Performs (out : SvmStep Unit) (w : SvmState) (p : Cursor ι) (slot : UInt64) :
    Except UInt64 (α × β × Contract.Words × Contract.Words) → Prop
  | .error e => ∃ t, out = .err e t
  | .ok (a, b, fs₁, fs₂) =>
      out = wordStores (AccountView.dataPtr (p.slot u.first)) fs₁
        (wordStores (AccountView.dataPtr (p.slot u.second)) fs₂ (u.after a slot b p)) w

theorem performs (bound : u.Bounded) {x : Inputs ι} {p : Cursor ι} {s w : SvmState}
    {clock : SolanaM UInt64} {slot : UInt64} (packet : p.ix.len.toNat = x.ix.size)
    (reads : len.toNat ≤ x.ix.size → Decodes len.toNat x p s)
    (time : clock s = .ok slot w) : u.Performs (u.run clock p s) w p slot (u.eval x slot) := by
  have enough : decide (p.ix.len ≥ len) = true ↔ len.toNat ≤ x.ix.size := by
    rw [decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le, packet]
  unfold run eval
  by_cases h : len.toNat ≤ x.ix.size
  · simp only [SolanaM.require, enough.mpr h, Nat.not_lt.mpr h, ↓reduceIte, Bind.bind, SolanaM.bind,
      Pure.pure, SolanaM.pure, Except.pure, u.read.valid (reads h) (bound x h), Except.bind, result]
    cases hq : u.read.eval x with
    | error => exact ⟨s, rfl⟩
    | ok a =>
      simp only [result, time, Scalar.valid]
      cases hc : (u.compute a slot).eval with
      | error => exact ⟨w, rfl⟩
      | ok b =>
        dsimp only [Performs]
        rw [congrFun ((u.fields₁ a slot b).valid _ _) w, (u.fields₂ a slot b).valid]
  · simp only [SolanaM.require, mt enough.mp h, Nat.lt_of_not_ge h, ↓reduceIte]
    exact ⟨s, rfl⟩

/-- Exact error-code preservation whenever `u.eval` rejects. -/
theorem run_error (bound : u.Bounded) {x : Inputs ι} {p : Cursor ι} {s w : SvmState}
    {clock : SolanaM UInt64} {slot e : UInt64} (packet : p.ix.len.toNat = x.ix.size)
    (reads : len.toNat ≤ x.ix.size → Decodes len.toNat x p s)
    (time : clock s = .ok slot w) (err : u.eval x slot = .error e) : ∃ t, u.run clock p s = .err e t := by
  have h := u.performs bound packet reads time
  rwa [err] at h

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {clock : SolanaM UInt64} {w : SvmState} {prog : SolanaM Unit}
  {child : Scope} {body : Contract} {pda : Pubkey → Pubkey → Prop}
/-- Intermediate machine state right after both local word batches are written. -/
abbrev midState (bs : TxSlotBundle c ms sg ix pid ms.length) (index : ι → Fin ms.length)
    (w : SvmState) (fs₁ fs₂ : Contract.Words) : SvmState :=
  Contract.writeWords (bs.dataPtr (index u.second)) (Contract.writeWords (bs.dataPtr (index u.first)) w fs₁) fs₂
theorem localModel_enabled (safe : u.Safe) (index : ι → Fin ms.length) (slot : UInt64) :
    let x := inputs c ms sg ix pid index
    (u.localModel x slot).Enabled pda ⟨pid, ms, sg⟩ c.acctOrEmpty ↔ ∃ r, u.eval x slot = .ok r := by
  let x := inputs c ms sg ix pid index
  dsimp only [localModel]
  cases eq : u.eval (inputs c ms sg ix pid index) slot with
  | error => simp [localContract, Contract.Enabled]
  | ok r =>
    obtain ⟨v, res, fs₁, fs₂⟩ := r
    obtain ⟨ne, wr₁, own₁, fit₁, wr₂, own₂, fit₂⟩ := safe x slot v res fs₁ fs₂ eq
    have same₂ := Update2.words_other (x.key u.first) (x.key u.second) fs₁ c.acctOrEmpty ne.symm
    exact ⟨fun _ => ⟨(v, res, fs₁, fs₂), rfl⟩, fun _ =>
      ⟨Contract.words_enabled wr₁ own₁ fit₁, Contract.words_enabled wr₂ (same₂ ▸ own₂) (same₂ ▸ fit₂)⟩⟩
private theorem localModel_disabled {index : ι → Fin ms.length} {slot e : UInt64}
    (eq : u.eval (inputs c ms sg ix pid index) slot = .error e) :
    ¬ (u.localModel (inputs c ms sg ix pid index) slot).Enabled pda ⟨pid, ms, sg⟩ c.acctOrEmpty := by
  simp [localModel, eq, localContract, Contract.Enabled]
/-- Per-slot CPI writeback condition matching `Contract.Encodes.of_cpi_writeback`. -/
def CpiWriteback (c : Chain) (s child : Scope) (a body : Contract) (mid post : SvmState) : Prop :=
  let specs := txAccSpecs c s.metas s.signers
  ∀ q (hq : q < s.metas.length), let key := s.metas[q].key
    metaIsWritable s.metas key = true → (specs[q]'(txAccSpecs_length c s.metas s.signers ▸ hq)).isDup = false →
    (metaIsWritable child.metas key = false ∧
      readChainAcctFromSlot post key (accPtr ACC_MEM_LO specs q) (c.acctOrEmpty key).executable =
      readChainAcctFromSlot mid key (accPtr ACC_MEM_LO specs q) (c.acctOrEmpty key).executable) ∨
    readChainAcctFromSlot post key (accPtr ACC_MEM_LO specs q) (c.acctOrEmpty key).executable =
      body.apply (a.apply c.acctOrEmpty) key

/-- Build `CpiWriteback` for `Contract.splTransfer` directly from a successful
    `CPI.splTokenTransferV1` transition for use with `CpiUpdate2.verify_cpi`. -/
theorem CpiWriteback.of_splTokenTransferV1 {s : Scope} {a : Contract} {mid post : SvmState}
    {src dst authority : Pubkey} {amount : UInt64} {s' d' : CPI.SplTokenAccountV1}
    (midEnc : Contract.Encodes c s (a.apply c.acctOrEmpty) mid)
    (hKeyS : (a.apply c.acctOrEmpty src).key = src)
    (hKeyD : (a.apply c.acctOrEmpty dst).key = dst)
    (hNe : src ≠ dst)
    (hInitS : (a.apply c.acctOrEmpty src).isInitSplTokenV1)
    (hInitD : (a.apply c.acctOrEmpty dst).isInitSplTokenV1)
    (hMint : (a.apply c.acctOrEmpty src).splMint = (a.apply c.acctOrEmpty dst).splMint)
    (hAuth : authority = (a.apply c.acctOrEmpty src).splOwner)
    (hOk : CPI.splTokenTransferV1 (Contract.toSplTokenAccountV1 (a.apply c.acctOrEmpty src))
      (Contract.toSplTokenAccountV1 (a.apply c.acctOrEmpty dst))
      (Contract.toPubkeyWords authority) true amount = .ok (s', d'))
    (slots : let specs := txAccSpecs c s.metas s.signers
      let midDb := a.apply c.acctOrEmpty
      ∀ q (hq : q < s.metas.length),
        let key := s.metas[q].key
        let ptr := accPtr ACC_MEM_LO specs q
        let exe := (c.acctOrEmpty key).executable
        metaIsWritable s.metas key = true →
        (specs[q]'(txAccSpecs_length c s.metas s.signers ▸ hq)).isDup = false →
        (key = src ∧ readChainAcctFromSlot post key ptr exe =
          { midDb src with data := patch (midDb src).data 64 (u64ToLeBytes s'.amount) }) ∨
        (key = dst ∧ readChainAcctFromSlot post key ptr exe =
          { midDb dst with data := patch (midDb dst).data 64 (u64ToLeBytes d'.amount) }) ∨
        (key ≠ src ∧ key ≠ dst ∧
          readChainAcctFromSlot post key ptr exe = readChainAcctFromSlot mid key ptr exe)) :
    CpiWriteback c s child a (Contract.splTransfer (a.apply c.acctOrEmpty) src dst amount) mid post := by
  obtain ⟨_, _, hBytesS, hBytesD⟩ :=
    Contract.splTokenTransferV1_eq_splTransfer_of_ok hKeyS hKeyD hNe hInitS hInitD hMint hAuth hOk
  intro q hq
  dsimp only
  intro wr nd
  rcases slots q hq wr nd with ⟨hEqS, hPost⟩ | ⟨hEqD, hPost⟩ | ⟨hNeS, hNeD, hPost⟩
  · exact Or.inr (hPost.trans (by rw [hEqS, hBytesS]))
  · exact Or.inr (hPost.trans (by rw [hEqD, hBytesD]))
  · exact Or.inr (hPost.trans ((midEnc q hq wr nd).trans (Contract.splTransfer_apply_other hNeS hNeD).symm))
private theorem memStackOr_of_mem_eq {s1 s2 : SvmState} (hMem : s2.mem = s1.mem) :
    MemStackOr s1 s2 (fun _ => False) := fun x _ => congrFun hMem x

private theorem run_error_state (bound : u.Bounded) {bs : TxSlotBundle c ms sg ix pid ms.length}
    {index : ι → Fin ms.length} (full : ∀ q, bs.nonDup (index q) = true) {st : SvmState}
    (hMem : st.mem = bs.sPre.mem) {slot e : UInt64}
    (time : TxExecState (fun _ => False) clock st slot w)
    (err : u.eval (inputs c ms sg ix pid index) slot = .error e) :
    ∃ t, u.run clock (slotCursor bs index) st = .err e t :=
  u.run_error bound (x := inputs c ms sg ix pid index) (p := slotCursor bs index) bs.ixSlice_len_toNat
    (decodeSlots (t := st) bs index full (memStackOr_of_mem_eq hMem)) time.run err

/-- On `.ok`, `u.run` writes both local batches into `mid`, hands off to `u.after`, and certifies
    `Contract.Encodes` for `u.localModel` at `mid` via `Update2.encode_words2` from any initial
    state `st` whose memory matches `bs.sPre.mem` (including linked-CPI states). -/
theorem run_to_mid_state (safe : u.Safe) (bound : u.Bounded) (bs : TxSlotBundle c ms sg ix pid ms.length)
    (index : ι → Fin ms.length) (full : ∀ q, bs.nonDup (index q) = true) {st : SvmState}
    (hMem : st.mem = bs.sPre.mem) (slot : UInt64)
    {v : α} {res : β} {fs₁ fs₂ : Contract.Words}
    (time : TxExecState (fun _ => False) clock st slot w)
    (ok : u.eval (inputs c ms sg ix pid index) slot = .ok (v, res, fs₁, fs₂)) :
    let mid := u.midState bs index w fs₁ fs₂
    u.run clock (slotCursor bs index) st = u.after v slot res (slotCursor bs index) mid ∧
    Contract.Encodes c ⟨pid, ms, sg⟩ ((u.localModel (inputs c ms sg ix pid index) slot).apply c.acctOrEmpty) mid := by
  obtain ⟨neKey, _, _, fit₁, _, _, fit₂⟩ := safe (inputs c ms sg ix pid index) slot v res fs₁ fs₂ ok
  have hPerf := u.performs bound (x := inputs c ms sg ix pid index) (p := slotCursor bs index)
    bs.ixSlice_len_toNat (decodeSlots (t := st) bs index full (memStackOr_of_mem_eq hMem)) time.run
  rw [ok] at hPerf
  have hWMem : MemStackOr bs.sPre w (fun _ => False) := fun x hx => (time.mem x hx).trans (congrFun hMem x)
  refine ⟨hPerf.trans ((wordStores_eq ..).trans (wordStores_eq ..)), ?_⟩
  dsimp only [localModel]
  rw [ok]
  exact Update2.encode_words2 (s := ⟨pid, ms, sg⟩) (b := bs) (full u.first) (full u.second)
    neKey fit₁ fit₂ hWMem rfl

/-- Specialization of `run_to_mid_state` for `{ bs.sPre with stackSp := sp }`. -/
theorem run_to_mid (safe : u.Safe) (bound : u.Bounded) (bs : TxSlotBundle c ms sg ix pid ms.length)
    (index : ι → Fin ms.length) (full : ∀ q, bs.nonDup (index q) = true) (sp slot : UInt64)
    {v : α} {res : β} {fs₁ fs₂ : Contract.Words}
    (time : TxExecState (fun _ => False) clock { bs.sPre with stackSp := sp } slot w)
    (ok : u.eval (inputs c ms sg ix pid index) slot = .ok (v, res, fs₁, fs₂)) :
    let mid := u.midState bs index w fs₁ fs₂
    u.run clock (slotCursor bs index) { bs.sPre with stackSp := sp } = u.after v slot res (slotCursor bs index) mid ∧
    Contract.Encodes c ⟨pid, ms, sg⟩ ((u.localModel (inputs c ms sg ix pid index) slot).apply c.acctOrEmpty) mid :=
  u.run_to_mid_state safe bound bs index full (st := { bs.sPre with stackSp := sp }) rfl slot time ok

/-- Local no-CPI branch (`payout = 0`) from any state `st` matching `bs.sPre.mem`. -/
theorem verify_local_state (safe : u.Safe) (bound : u.Bounded) (bs : TxSlotBundle c ms sg ix pid ms.length)
    (index : ι → Fin ms.length) (full : ∀ q, bs.nonDup (index q) = true) {st : SvmState}
    (hMem : st.mem = bs.sPre.mem) (slot : UInt64)
    (time : TxExecState (fun _ => False) clock st slot w)
    (route : prog st = u.run clock (slotCursor bs index) st)
    (after_mem : ∀ v res fs₁ fs₂, u.eval (inputs c ms sg ix pid index) slot = .ok (v, res, fs₁, fs₂) →
      ∃ t, u.after v slot res (slotCursor bs index) (u.midState bs index w fs₁ fs₂) = .ok () t ∧
        t.mem = (u.midState bs index w fs₁ fs₂).mem) :
    (u.localModel (inputs c ms sg ix pid index) slot).Validates (fun _ _ => False)
      ⟨pid, ms, sg⟩ c (prog st) := by
  rw [route]
  cases eq : u.eval (inputs c ms sg ix pid index) slot with
  | error => exact (u.run_error_state bound full hMem time eq).choose_spec ▸ .err (u.localModel_disabled eq)
  | ok r =>
    obtain ⟨v, res, fs₁, fs₂⟩ := r
    obtain ⟨hRun, midEnc⟩ := u.run_to_mid_state safe bound bs index full hMem slot time eq
    obtain ⟨t, hAfter, hMemT⟩ := after_mem v res fs₁ fs₂ eq
    rw [hRun, hAfter]
    exact .ok ((u.localModel_enabled safe index slot).mpr ⟨_, eq⟩) (midEnc.of_mem_eq hMemT)

/-- Local no-CPI branch (`payout = 0`): validates `u.localModel` when `u.after` preserves memory. -/
theorem verify_local (safe : u.Safe) (bound : u.Bounded) (bs : TxSlotBundle c ms sg ix pid ms.length)
    (index : ι → Fin ms.length) (full : ∀ q, bs.nonDup (index q) = true) (sp slot : UInt64)
    (time : TxExecState (fun _ => False) clock { bs.sPre with stackSp := sp } slot w)
    (route : prog { bs.sPre with stackSp := sp } = u.run clock (slotCursor bs index) { bs.sPre with stackSp := sp })
    (after_mem : ∀ v res fs₁ fs₂, u.eval (inputs c ms sg ix pid index) slot = .ok (v, res, fs₁, fs₂) →
      ∃ t, u.after v slot res (slotCursor bs index) (u.midState bs index w fs₁ fs₂) = .ok () t ∧
        t.mem = (u.midState bs index w fs₁ fs₂).mem) :
    (u.localModel (inputs c ms sg ix pid index) slot).Validates (fun _ _ => False)
      ⟨pid, ms, sg⟩ c (prog { bs.sPre with stackSp := sp }) :=
  u.verify_local_state safe bound bs index full (st := { bs.sPre with stackSp := sp }) rfl slot time route after_mem

/-- CPI branch (`payout > 0`) from any state `st` matching `bs.sPre.mem` (e.g. linked-CPI runtime). -/
theorem verify_cpi_state (safe : u.Safe) (bound : u.Bounded) (bs : TxSlotBundle c ms sg ix pid ms.length)
    (index : ι → Fin ms.length) (full : ∀ q, bs.nonDup (index q) = true) {st : SvmState}
    (hMem : st.mem = bs.sPre.mem) (slot : UInt64)
    (time : TxExecState (fun _ => False) clock st slot w)
    (route : prog st = u.run clock (slotCursor bs index) st)
    (after_req : ∀ v res fs₁ fs₂ t, u.eval (inputs c ms sg ix pid index) slot = .ok (v, res, fs₁, fs₂) →
      u.after v slot res (slotCursor bs index) (u.midState bs index w fs₁ fs₂) = .ok () t →
      (⟨pid, ms, sg⟩ : Scope).grants child pda ∧
        body.Enabled pda child ((u.localModel (inputs c ms sg ix pid index) slot).apply c.acctOrEmpty))
    (after_ok : ∀ v res fs₁ fs₂, u.eval (inputs c ms sg ix pid index) slot = .ok (v, res, fs₁, fs₂) →
      (⟨pid, ms, sg⟩ : Scope).grants child pda →
      body.Enabled pda child ((u.localModel (inputs c ms sg ix pid index) slot).apply c.acctOrEmpty) →
      ∃ t, u.after v slot res (slotCursor bs index) (u.midState bs index w fs₁ fs₂) = .ok () t ∧
        CpiWriteback c ⟨pid, ms, sg⟩ child (u.localModel (inputs c ms sg ix pid index) slot) body
          (u.midState bs index w fs₁ fs₂) t) :
    (Contract.seq (u.localModel (inputs c ms sg ix pid index) slot) (.invoke child body)).Validates
      pda ⟨pid, ms, sg⟩ c (prog st) := by
  rw [route]
  cases eq : u.eval (inputs c ms sg ix pid index) slot with
  | error =>
      exact (u.run_error_state bound full hMem time eq).choose_spec ▸ .err fun en => u.localModel_disabled eq en.1
  | ok r =>
    obtain ⟨v, res, fs₁, fs₂⟩ := r
    obtain ⟨hRun, midEnc⟩ := u.run_to_mid_state safe bound bs index full hMem slot time eq
    rw [hRun]
    exact Contract.Validates.seq_invoke_of_runs (a := u.localModel _ slot) (child := child) (body := body)
      (fun t hOk => ⟨(u.localModel_enabled safe index slot).mpr ⟨_, eq⟩, after_req v res fs₁ fs₂ t eq hOk⟩)
      fun _ grants bodyEn =>
        let ⟨t, hAfter, hSlots⟩ := after_ok v res fs₁ fs₂ eq grants bodyEn
        ⟨t, hAfter, Contract.Encodes.of_cpi_writeback midEnc bodyEn hSlots⟩

/-- CPI branch (`payout > 0`): composes the validated local update with a CPI realizing `body`. -/
theorem verify_cpi (safe : u.Safe) (bound : u.Bounded) (bs : TxSlotBundle c ms sg ix pid ms.length)
    (index : ι → Fin ms.length) (full : ∀ q, bs.nonDup (index q) = true) (sp slot : UInt64)
    (time : TxExecState (fun _ => False) clock { bs.sPre with stackSp := sp } slot w)
    (route : prog { bs.sPre with stackSp := sp } = u.run clock (slotCursor bs index) { bs.sPre with stackSp := sp })
    (after_req : ∀ v res fs₁ fs₂ t, u.eval (inputs c ms sg ix pid index) slot = .ok (v, res, fs₁, fs₂) →
      u.after v slot res (slotCursor bs index) (u.midState bs index w fs₁ fs₂) = .ok () t →
      (⟨pid, ms, sg⟩ : Scope).grants child pda ∧
        body.Enabled pda child ((u.localModel (inputs c ms sg ix pid index) slot).apply c.acctOrEmpty))
    (after_ok : ∀ v res fs₁ fs₂, u.eval (inputs c ms sg ix pid index) slot = .ok (v, res, fs₁, fs₂) →
      (⟨pid, ms, sg⟩ : Scope).grants child pda →
      body.Enabled pda child ((u.localModel (inputs c ms sg ix pid index) slot).apply c.acctOrEmpty) →
      ∃ t, u.after v slot res (slotCursor bs index) (u.midState bs index w fs₁ fs₂) = .ok () t ∧
        CpiWriteback c ⟨pid, ms, sg⟩ child (u.localModel (inputs c ms sg ix pid index) slot) body
          (u.midState bs index w fs₁ fs₂) t) :
    (Contract.seq (u.localModel (inputs c ms sg ix pid index) slot) (.invoke child body)).Validates
      pda ⟨pid, ms, sg⟩ c (prog { bs.sPre with stackSp := sp }) :=
  u.verify_cpi_state safe bound bs index full (st := { bs.sPre with stackSp := sp }) rfl slot time route
    after_req after_ok
theorem ledger_local {prog : Ptr → SolanaM Unit} (index : ι → Fin ms.length) (slot : UInt64)
    (v : (u.localModel (inputs c ms sg ix pid index) slot).Validates pda ⟨pid, ms, sg⟩ c
      (prog ACC_MEM_LO (serializeTx c ms sg ix pid))) (token : pid ≠ splTokenProgId) (initial : LedgerFunds c) :
    LedgerFunds (executeChainTxn c pid prog ms sg ix) :=
  (Contract.refines v).ledger (u.localModel_foreign _ slot token) initial
theorem ledger_cpi {prog : Ptr → SolanaM Unit} (index : ι → Fin ms.length) (slot : UInt64)
    (v : (Contract.seq (u.localModel (inputs c ms sg ix pid index) slot) (.invoke child body)).Validates
      pda ⟨pid, ms, sg⟩ c (prog ACC_MEM_LO (serializeTx c ms sg ix pid))) (token : pid ≠ splTokenProgId)
    (safeBody : body.SplNativeSafe child ((u.localModel (inputs c ms sg ix pid index) slot).apply c.acctOrEmpty))
    (initial : LedgerFunds c) : LedgerFunds (executeChainTxn c pid prog ms sg ix) :=
  Contract.Validates.ledger_of_seq_invoke (s := ⟨pid, ms, sg⟩) (a := u.localModel _ slot) (child := child)
    (body := body) v (.foreign (u.localModel_foreign _ slot token)) safeBody initial
theorem protects_cpi {owner : Pubkey} {prog : Ptr → SolanaM Unit} (index : ι → Fin ms.length) (slot : UInt64)
    (v : (Contract.seq (u.localModel (inputs c ms sg ix pid index) slot) (.invoke child body)).Validates
      pda ⟨pid, ms, sg⟩ c (prog ACC_MEM_LO (serializeTx c ms sg ix pid)))
    (foreignLocal : pid ≠ owner) (foreignBody : body.Foreign owner child.program) (initial : LedgerFunds c) :
    Contract.Protects owner c (executeChainTxn c pid prog ms sg ix).accts :=
  Contract.Validates.protects_of_seq_invoke (s := ⟨pid, ms, sg⟩) (a := u.localModel _ slot) (child := child)
    (body := body) v (u.localModel_foreign _ slot foreignLocal) foreignBody initial
end CpiUpdate2

section CpiScalarRegression

private def cpiScalarDemo : CpiUpdate2 Bool 8 (UInt64 × UInt64 × UInt64) UInt64 where
  first := false
  second := true
  read := do
    check (!(← same (.account false) (.account true))) 7100
    check (← writable false) Err.invalidAccountData
    check (← writable true) Err.invalidAccountData
    check (← same (.owner false) .program) Err.illegalOwner
    check (← same (.owner true) .program) Err.illegalOwner
    check ((← size false) >= 8) Err.invalidAccountData
    check ((← size true) >= 8) Err.invalidAccountData
    let depSlot ← word false 0
    let cd ← word true 0
    let cap ← arg 0
    return (depSlot, cd, cap)
  compute v slot := do
    let (depSlot, cd, cap) := v
    Scalar.when (cd > 0) (do
      let unlock ← Scalar.satAdd depSlot cd
      Scalar.require (slot >= unlock) 7101)
    Scalar.ite (cap > 0) (Scalar.satAdd cap 1) (return 0)
  fields₁ _ _ res := Writes.put 0 res Writes.nil
  fields₂ _ _ res := Writes.put 0 res Writes.nil
  after _ _ _ _ := return ()

private theorem cpiScalarDemo_bounded : cpiScalarDemo.Bounded := by
  intro x _
  svm_query_bounds [cpiScalarDemo]

private theorem cpiScalarDemo_safe : cpiScalarDemo.Safe := by
  intro x slot v res fs₁ fs₂ hEv
  rw [CpiUpdate2.eval_ok] at hEv
  obtain ⟨_, hRead, _, rfl, rfl⟩ := hEv
  svm_query_ok [cpiScalarDemo] at hRead
  obtain ⟨hNe, hW0, hW1, hO0, hO1, hS0, hS1, rfl⟩ := hRead
  refine ⟨?_, hW0, of_decide_eq_true hO0, ?_, hW1, of_decide_eq_true hO1, ?_⟩
  · intro hEq
    dsimp only [cpiScalarDemo] at hEq
    simp [hEq] at hNe
  · intro f hf
    simp only [cpiScalarDemo, Writes.put, Writes.nil, List.mem_cons, List.not_mem_nil, or_false] at hf
    rw [hf]
    exact u64_le_ofNat_le hS0
  · intro f hf
    simp only [cpiScalarDemo, Writes.put, Writes.nil, List.mem_cons, List.not_mem_nil, or_false] at hf
    rw [hf]
    exact u64_le_ofNat_le hS1

private def cpiDemoInputs (depSlot cd cap : UInt64) : Inputs Bool where
  key b := if b then ⟨2, 0, 0, 0⟩ else ⟨1, 0, 0, 0⟩
  acct b :=
    ⟨if b then ⟨2, 0, 0, 0⟩ else ⟨1, 0, 0, 0⟩, ⟨9, 0, 0, 0⟩, 0,
      ⟨(u64ToLeBytes (if b then cd else depSlot)).toArray⟩, false⟩
  writable _ := true
  signer _ := false
  ix := ⟨(u64ToLeBytes cap).toArray⟩
  pid := ⟨9, 0, 0, 0⟩

private theorem cpiScalarDemo_eval_ok :
    cpiScalarDemo.eval (cpiDemoInputs 100 50 7) 160 =
      .ok ((100, 50, 7), 8, [(0, 8)], [(0, 8)]) := rfl

private theorem cpiScalarDemo_eval_err_cooldown :
    cpiScalarDemo.eval (cpiDemoInputs 0xFFFFFFFFFFFFFFF0 32 7) 160 = .error 7101 := rfl

end CpiScalarRegression

end LeanSVM.Verify.Query
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.Query.CpiUpdate2."
