import LeanSVM.RecordAction
import LeanSVM.Verify.HandlerStore
import LeanSVM.Verify.CheckedDispatchPrelude
import LeanSVM.Verify.ConstructiveChainAutoCore

/-! Exact validation by separating read-only checks from the effectful continuation. -/
namespace LeanSVM.Verify.HandlerContract
open TxForward ConstructiveChainAuto CheckedDispatch DoStep

/-- The prefix succeeds exactly when its predicate holds and leaves the state unchanged. -/
def Guard (st : SvmState) (prog : SolanaM Unit) (test : Prop) (body : SolanaM Unit) : Prop :=
  ∀ t, prog st = .ok () t ↔ test ∧ body st = .ok () t

variable {st : SvmState} {prog body tail : SolanaM Unit} {P Q : Prop}

theorem Guard.trans (left : Guard st prog P body) (right : P → Guard st body Q tail) :
    Guard st prog (P ∧ Q) tail := by
  intro t
  rw [left, and_assoc]
  exact and_congr_right fun p => right p t

theorem Guard.iff (g : Guard st prog P body) (eq : P ↔ Q) : Guard st prog Q body :=
  fun t => (g t).trans (and_congr_left fun _ => eq)

theorem Guard.of_read {α : Type} {m : SolanaM α} {f : α → SolanaM Unit} {x : α}
    (read : m st = .ok x st) (rest : Guard st (f x) P body) : Guard st (m >>= f) P body :=
  fun t => by rw [bind_ok read, rest]

theorem Guard.require {cond : Bool} {err : UInt64} {f : Unit → SolanaM Unit}
    (eq : cond = true ↔ P) : Guard st (SolanaM.require cond err >>= f) P (f ()) :=
  fun _ => (do_require_bind_ok ..).trans (and_congr_left fun _ => eq)

/-- A single certificate supplies both directions of validation and the framed
    execution required by the transaction trace. -/
structure Verified (a : Contract) (pda : Pubkey → Pubkey → Prop) (s : Scope) (c : Chain)
    (st : SvmState) (prog : SolanaM Unit) (W : Ptr → Prop) (view : SvmState → Prop) : Prop where
  valid : a.Validates pda s c (prog st)
  forward : a.Enabled pda s c.acctOrEmpty → TxExecution W prog st (fun _ t => view t)

theorem Guard.verify {c : Chain} {s : Scope} {a : Contract} {pda W view}
    (g : Guard st prog (a.Enabled pda s c.acctOrEmpty) body)
    (run : a.Enabled pda s c.acctOrEmpty → TxExecution W body st fun _ t =>
      view t ∧ Contract.Encodes c s (a.apply c.acctOrEmpty) t) :
    Verified a pda s c st prog W view := by
  constructor
  · refine Contract.Validates.of_runs (fun t h => ((g t).mp h).1) fun ok => ?_
    obtain ⟨⟨⟩, t, cert, _, bytes⟩ := run ok
    exact ⟨t, (g t).mpr ⟨ok, cert.run⟩, bytes⟩
  · intro ok
    obtain ⟨⟨⟩, t, cert, v, _⟩ := run ok
    exact ⟨(), t, { cert with run := (g t).mpr ⟨ok, cert.run⟩ }, v⟩

open AccountView (keyPtr ownerPtr dataPtr)
open Contract (stack8 stack32 stack64 stackKey)

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {n : Nat} {b : TxSlotBundle c ms sg ix pid n}

private theorem signed_raw {t : SvmState} {a u prog size off : Ptr} {magic : UInt32}
    {e₀ e₁ e₂ e₃ e₄ e₅ : UInt64} {next : SolanaM Unit} :
    Guard t (signedRecord a u prog size off magic e₀ e₁ e₂ e₃ e₄ e₅ next)
      (t.readU8 (a + ABI.accIsWritableOffset) ≠ 0 ∧ t.readU8 (u + ABI.accIsSignerOffset) ≠ 0 ∧
       readPubkey t (ownerPtr a) = readPubkey t prog ∧ t.readU64 (a + ABI.accDataLenOffset) = size ∧
       t.readU32 (dataPtr a + 0) = magic ∧ readPubkey t (dataPtr a + off) = readPubkey t (keyPtr u)) next := by
  intro out
  unfold signedRecord
  rw [bind_ok (fwd_isWritable _ t).run, do_require_bind_ok, bind_ok (fwd_isSigner _ t).run, do_require_bind_ok,
      bind_ok (fwd_pubkeyEq _ _ t).run, do_require_bind_ok, decide_eq_true_eq,
      bind_ok (fwd_dataLen _ t).run, do_require_bind_ok,
      bind_ok (fwd_loadU32 _ _ t).run, do_require_bind_ok, bind_ok (fwd_pubkeyEq _ _ t).run, do_require_bind_ok,
      decide_eq_true_eq]
  simp only [bne_iff_ne, beq_iff_eq, and_assoc]

theorem Guard.signed {i j : Fin n} (sp : UInt64) (slot : SlotFacts b i.val i.isLt)
    (signer : SlotFacts b j.val j.isLt)
    {size off : UInt64} {magic : UInt32} (disc : 4 ≤ size.toNat) (fits : off.toNat + 32 ≤ size.toNat)
    {e₀ e₁ e₂ e₃ e₄ e₅ : UInt64} {next : SolanaM Unit} :
    Guard { b.sPre with stackSp := sp }
      (signedRecord (b.slotPtr i) (b.slotPtr j) b.progIdPtr size off magic e₀ e₁ e₂ e₃ e₄ e₅ next)
      (metaIsWritable ms (b.key i) = true ∧ b.key j ∈ sg ∧ (b.acct i).owner = pid ∧ (b.acct i).data.size = size.toNat ∧
        byteArrayReadU32 (b.acct i).data 0 = magic ∧ byteArrayReadPubkey (b.acct i).data off.toNat = b.key j) next := by
  refine Guard.iff signed_raw ?_
  have length : UInt64.ofNat (b.acct i).data.size = size ↔ (b.acct i).data.size = size.toNat := by
    have limit : (b.slotPtr i).toNat + 88 + (b.acct i).data.size +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := slot.fits
    constructor
    · intro h
      rw [← h, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    · intro h
      rw [h, UInt64.ofNat_toNat]
  have own := slot.owner
  have key := signer.key
  unfold accOwner at own
  unfold accKey at key
  simp only [stack8, stack32, stack64, stackKey]
  rw [slot.writable, signer.signer, own, b.lift_progId, slot.dataLen, length, key]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun len => ?_
  rw [slot.readU32 0 (Nat.le_trans disc (Nat.le_of_eq len.symm)),
    slot.readPubkey off (Nat.le_trans fits (Nat.le_of_eq len.symm))]
  rfl

/-- Route an instruction with a nonzero tag at the supplied stack pointer. -/
theorem Guard.opcode (b : TxSlotBundle c ms sg ix pid ms.length) (sp : UInt64) {op : UInt8}
    (tag : byteArrayRead ix 0 = op) (nz : op ≠ 0)
    (route : OpcodeInput op ACC_MEM_LO { b.sPre with stackSp := sp } →
      prog { b.sPre with stackSp := sp } = body { b.sPre with stackSp := sp })
    (rest : Guard { b.sPre with stackSp := sp } body P tail) :
    Guard { b.sPre with stackSp := sp } prog P tail := by
  have packet : 0 < ix.size := Decidable.byContradiction fun h => nz (tag.symm.trans (dite_eq_right h))
  have len : 1 ≤ (TxBuilderAuto.ixSlice b).len.toNat := b.ixSlice_len_toNat ▸ packet
  have byte := TxBuilderAuto.readIxByte b 0 packet
  rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at byte
  have opInput : OpcodeInput op ACC_MEM_LO { b.sPre with stackSp := sp } :=
    ⟨_, _, _, _, (Contract.stack_input sp b.validInput).parseIxOnly_valid, len,
      (stack8 ..).trans (byte.trans tag)⟩
  intro t
  rw [route opInput, rest]

theorem parsePair (b : TxSlotBundle c ms sg ix pid ms.length) (sp err : UInt64)
    (count : 2 ≤ ms.length) (full : ∀ k : Fin ms.length, k.val < 2 → b.nonDup k = true) :
    let t := { b.sPre with stackSp := sp }
    Input.parseStrict2 ACC_MEM_LO err t = .ok (b.slotPtr 0, b.slotPtr 1, TxBuilderAuto.ixSlice b, b.progIdPtr) t := by
  have hv := Contract.stack_input sp b.validInput
  have h2 : 2 ≤ b.specs.length := by
    rw [TxSlotBundle.specs, txAccSpecs_length]
    exact count
  have nd (k : Nat) (hk : k < 2) := hv.requireNonDup_at (k := k) (Nat.lt_of_lt_of_le hk h2)
    (b.hNonDup ⟨k, Nat.lt_of_lt_of_le hk count⟩ (full _ hk)) err
  simp only [Input.parseStrict2, Bind.bind, SolanaM.bind, hv.parse2_valid h2, nd 0 (by decide), nd 1 (by decide)]
  rfl

open TxCommitFrame

namespace Contract

abbrev stores := wordStores

theorem run_stores {i : Fin n} {fields : Words} {t : SvmState}
    (nd : b.nonDup i = true) (fits : Fits (b.acct i).data.size fields)
    (last : TxExecState (fun _ => False) tail (writeWords (b.dataPtr i) st fields) () t) :
    TxExecState (dirtyData b [i]) (stores (b.dataPtr i) fields tail) st () t := by
  induction fields generalizing st with
  | nil => exact last.weaken (fun _ h => h.elim)
  | cons f rest ih =>
    obtain ⟨off, v⟩ := f
    have fit : off.toNat + 8 ≤ (b.acct i).data.size := fits _ List.mem_cons_self
    have addr := ((slotFacts b i.isLt nd).field (off := off) (w := 8) fit).2.1
    have write := fwd_storeU64 (b.dataPtr i) off v st addr
    have after := ih (st := st.writeU64 (b.dataPtr i + off) v)
      (fun _ h => fits _ (List.mem_cons_of_mem _ h)) last
    refine (fwd_bind (f := fun _ => stores (b.dataPtr i) rest tail) write after).weaken ?_
    exact fun _ h => h.elim (WireAuto.in_dirtyData_padded List.mem_cons_self nd
      (Nat.le_trans fit (Nat.le_add_right _ _))) id

theorem run_stores_then {i : Fin n} {W : Ptr → Prop} {fields : Words} {t : SvmState}
    (nd : b.nonDup i = true) (fits : Fits (b.acct i).data.size fields)
    (last : TxExecState W tail (writeWords (b.dataPtr i) st fields) () t) :
    TxExecState (fun p => dirtyData b [i] p ∨ W p) (stores (b.dataPtr i) fields tail) st () t := by
  induction fields generalizing st with
  | nil => exact last.weaken fun _ h => Or.inr h
  | cons f rest ih =>
    have fit : f.1.toNat + 8 ≤ (b.acct i).data.size := fits _ List.mem_cons_self
    have write := fwd_storeU64 (b.dataPtr i) f.1 f.2 st ((slotFacts b i.isLt nd).field (w := 8) fit).2.1
    have after := ih (st := st.writeU64 (b.dataPtr i + f.1) f.2)
      (fun _ h => fits _ (List.mem_cons_of_mem _ h)) last
    exact (fwd_bind (f := fun _ => stores (b.dataPtr i) rest tail) write after).weaken fun _ h =>
      h.elim (fun hw => Or.inl (WireAuto.in_dirtyData_padded List.mem_cons_self nd
        (Nat.le_trans fit (Nat.le_add_right _ _)) hw)) id

/-- The prefix computes the inputs using stack scratch. The field list determines both
    compiled stores and the functional effect. The final instruction preserves memory. -/
theorem run_words {i : Fin n} {α : Type} {prep : SolanaM α} {x : α} {fields : α → Words}
    {finish : α → SolanaM Unit} {w t : SvmState}
    (nd : b.nonDup i = true) (fits : Fits (b.acct i).data.size (fields x))
    (read : TxExecState (fun _ => False) prep st x w)
    (last : TxExecState (fun _ => False) (finish x) (writeWords (b.dataPtr i) w (fields x)) () t) :
    TxExecState (dirtyData b [i])
      (prep >>= fun r => stores (b.dataPtr i) (fields r) (finish r)) st () t :=
  (fwd_bind read (run_stores nd fits last)).weaken (fun _ h => h.elim False.elim id)

/-- Compile a sequence of contract stores after a read-only computation. -/
def update {α : Type} (p : Ptr) (prep : SolanaM α) (fields : α → Words) (finish : α → SolanaM Unit) :
    SolanaM Unit := prep >>= fun x => stores p (fields x) (finish x)

/-- One field list determines the machine writes, byte model and transaction frame.
    The client can read back its typed record after those writes. -/
theorem execute_update {s : Scope} {b : TxSlotBundle c s.metas s.signers ix s.program s.metas.length}
    {i : Fin s.metas.length} {sp : UInt64} {α : Type} {prep : SolanaM α} {x : α} {w : SvmState}
    {fields : α → Words} {finish : α → SolanaM Unit} {view : SvmState → Prop}
    (slots : b.nonDup i = true) (fits : Fits (b.acct i).data.size (fields x))
    (read : TxExecState (fun _ => False) prep { b.sPre with stackSp := sp } x w)
    (last : ∀ u, ∃ t, TxExecState (fun _ => False) (finish x) u () t ∧ t.mem = u.mem)
    (typed : ∀ u t, MemStackOr b.sPre u (fun _ => False) →
      MemStackOr (writeWords (b.dataPtr i) u (fields x)) t (fun _ => False) → view t) :
    TxExecution (dirtyData b [i]) (update (b.dataPtr i) prep fields finish) { b.sPre with stackSp := sp } fun _ t =>
      view t ∧ Encodes c s ((words (b.key i) (fields x)).apply c.acctOrEmpty) t := by
  refine execute_words_at sp slots fits ?_
  obtain ⟨t, stop, mem⟩ := last (writeWords (b.dataPtr i) w (fields x))
  exact ⟨(), t, run_words (fields := fields) (finish := finish) slots fits read stop,
    typed w t read.mem stop.mem, w, read.mem, mem⟩

theorem logged (a b c d e : UInt64) (u : SvmState) :
    ∃ t, TxExecState (fun _ => False) (log64 a b c d e) u () t ∧ t.mem = u.mem :=
  ⟨_, fwd_log64 .., rfl⟩

end Contract

namespace Record
open Contract

/-- Layout bounds checked once when the record action is defined. -/
structure Layout (a : RecordAction) : Prop where
  magic : 4 ≤ a.size.toNat
  authority : a.authority.toNat + 32 ≤ a.size.toNat
  updates : ∀ slot, (a.fields slot).words ≠ []
  fits : ∀ slot, Fits a.size.toNat (a.fields slot).words

/-- The functional step. The store rules supply writability and program ownership. -/
def model (a : RecordAction) (c : Chain) (record signer : Pubkey) : Contract :=
  let data := (c.acctOrEmpty record).data
  .seq (.signed signer) (.seq (.require (data.size == a.size.toNat &&
    byteArrayReadU32 data 0 == a.magic && byteArrayReadPubkey data a.authority.toNat == signer))
    (.words record (a.fields c.slot).words))

variable {a : RecordAction} {key signer : Pubkey}

theorem enabled (safe : Layout a) :
    (model a c key signer).Enabled (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty ↔
      metaIsWritable ms key = true ∧ signer ∈ sg ∧ (c.acctOrEmpty key).owner = pid ∧
      (c.acctOrEmpty key).data.size = a.size.toNat ∧ byteArrayReadU32 (c.acctOrEmpty key).data 0 = a.magic ∧
      byteArrayReadPubkey (c.acctOrEmpty key).data a.authority.toNat = signer := by
  simp only [model, Enabled, Contract.apply, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨signed, ⟨⟨size, magic⟩, mine⟩, effects⟩
    cases h : (a.fields c.slot).words with
    | nil => exact absurd h (safe.updates _)
    | cons f fs =>
      rw [h] at effects
      exact ⟨effects.1.1, signed, effects.1.2.1, size, magic, mine⟩
  rintro ⟨wr, signed, own, size, magic, mine⟩
  exact ⟨signed, ⟨⟨size, magic⟩, mine⟩, words_enabled wr own (size.symm ▸ safe.fits _)⟩

/-- Exact straight-line stores between two stack-only computations. -/
def Written (a : RecordAction) (p : Ptr) (st t : SvmState) : Prop :=
  ∃ u, MemStackOr st u (fun _ => False) ∧
    MemStackOr (writeWords p u (a.fields st.slot).words) t (fun _ => False)

/-- A single validation proof for every action, dispatch route and admissible entry stack.
    Trailing accounts are allowed. A read-only record makes the transaction reject. -/
theorem verifySlots (safe : Layout a) (b : TxSlotBundle c ms sg ix pid ms.length)
    (count : 2 ≤ ms.length) (full : ∀ k : Fin ms.length, k.val < 2 → b.nonDup k = true)
    {op : UInt8} (tag : byteArrayRead ix 0 = op) (nz : op ≠ 0) {sp : UInt64}
    {clock : SolanaM UInt64} {w : SvmState}
    (read : TxExecState (fun _ => False) clock { b.sPre with stackSp := sp } c.slot w)
    (route : OpcodeInput op ACC_MEM_LO { b.sPre with stackSp := sp } →
      prog { b.sPre with stackSp := sp } =
        a.runEntry clock ACC_MEM_LO { b.sPre with stackSp := sp }) :
    let i : Fin ms.length := ⟨0, by omega⟩
    let j : Fin ms.length := ⟨1, count⟩
    Verified (model a c (b.key i) (b.key j)) (fun _ _ => False) ⟨pid, ms, sg⟩ c
      { b.sPre with stackSp := sp } prog (dirtyData b [i])
        (Written a (b.dataPtr 0) b.sPre) := by
  let i : Fin ms.length := ⟨0, by omega⟩
  let j : Fin ms.length := ⟨1, count⟩
  let fields := fun slot => (a.fields slot).words
  let finish := fun slot => log64 a.event slot 0 0 0
  let effect := update (b.dataPtr 0) clock fields finish
  have gate : Guard { b.sPre with stackSp := sp } prog
      ((model a c (b.key i) (b.key j)).Enabled (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty)
      effect := by
    refine Guard.opcode b sp tag nz route ?_
    unfold RecordAction.runEntry
    refine Guard.of_read (parsePair b sp a.aliasErr count full) ?_
    simp only [Writes.valid]
    exact (Guard.signed (i := i) (j := j) sp
      (slotFacts b i.isLt (full i (show 0 < 2 by decide))) (slotFacts b j.isLt (full j (show 1 < 2 by decide)))
      (size := a.size) (off := a.authority) (magic := a.magic) safe.magic safe.authority
      (e₀ := Err.invalidAccountData) (e₁ := Err.missingRequiredSignature) (e₂ := Err.illegalOwner)
      (e₃ := Err.invalidAccountData) (e₄ := a.magicErr) (e₅ := a.authErr) (next := effect)).iff (enabled safe).symm
  refine gate.verify fun ok => ?_
  refine execute_update (s := ⟨pid, ms, sg⟩) (b := b) (i := i) (sp := sp)
    (fields := fields) (finish := finish) (full i (show 0 < 2 by decide)) ?_ read (fun _ => logged ..) ?_
  · exact ((enabled safe).mp ok).2.2.2.1.symm ▸ safe.fits _
  exact fun u _ before after => ⟨u, before, after⟩

theorem verify (safe : Layout a) (S : LocalTxSetup c ms sg ix pid) (count : 2 ≤ ms.length)
    {op : UInt8} (tag : byteArrayRead ix 0 = op) (nz : op ≠ 0) {sp : UInt64}
    {clock : SolanaM UInt64} {w : SvmState}
    (read : TxExecState (fun _ => False) clock { S.slots.sPre with stackSp := sp } c.slot w)
    (route : OpcodeInput op ACC_MEM_LO { S.slots.sPre with stackSp := sp } →
      prog { S.slots.sPre with stackSp := sp } =
        a.runEntry clock ACC_MEM_LO { S.slots.sPre with stackSp := sp }) :
    let i : Fin ms.length := ⟨0, by omega⟩
    let j : Fin ms.length := ⟨1, count⟩
    Verified (model a c (S.slots.key i) (S.slots.key j)) (fun _ _ => False) ⟨pid, ms, sg⟩ c
      { S.slots.sPre with stackSp := sp } prog (dirtyData S.slots [i])
        (Written a (S.slots.dataPtr 0) S.slots.sPre) :=
  verifySlots safe S.slots count (fun j _ => S.nonDup j) tag nz read route

end Record

end LeanSVM.Verify.HandlerContract
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.HandlerContract."
