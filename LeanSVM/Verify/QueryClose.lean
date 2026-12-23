import LeanSVM.Verify.QueryUpdate
import LeanSVM.Verify.HandlerClose
import LeanSVM.Verify.HandlerLedger

/-! Validated account closure (`lean-svm#199`): query guards, optional clock and scalar compute, then the account is
    given up and an event is logged. After a close the address holds nothing: the lamports of `target` are at `dest`,
    `target` has no data and belongs to the System program. -/
namespace LeanSVM.Verify.Query
open ConstructiveChainAuto HandlerContract TxForward TxCommitFrame

structure Close (ι : Type) (len : UInt64) (α β : Type) where
  target : ι
  dest : ι
  read : Query ι len.toNat α
  compute : α → UInt64 → Scalar β
  /-- Event emitted on closure, receiving `(decoded, slot, computed, drainedTargetLamports)`. -/
  event : α → UInt64 → β → UInt64 → Event

namespace Close
variable {ι α β : Type} {len : UInt64} (u : Close ι len α β)

/-- Give up the account `target`: `dest` gets the balance `total`, and `target` is left with 0 lamports, no data and
    the System program as its owner. If any step of the instruction fails, the runtime drops all of its changes, so
    no half closed account can remain. -/
@[inline] def release (target dest : AccountView) (total : UInt64) : SolanaM Unit := do
  AccountView.setLamports dest total
  AccountView.setLamports target 0
  storeU64 target ABI.accDataLenOffset 0
  storePubkeyAt target ABI.accOwnerOffset Pubkey.zero

@[inline] def tail (target dest : AccountView) (total : UInt64) (e : Event) : SolanaM Unit := do
  release target dest total
  e.emit

@[inline] def run (clock : SolanaM UInt64) (p : Cursor ι) : SolanaM Unit := do
  SolanaM.require (p.ix.len >= len) Err.invalidInstructionData
  let a ← u.read.run p
  let slot ← clock
  let b ← (u.compute a slot).run
  let lam ← AccountView.lamports (p.slot u.target)
  let dstLam ← AccountView.lamports (p.slot u.dest)
  let total ← checkedAdd64 dstLam lam
  tail (p.slot u.target) (p.slot u.dest) total (u.event a slot b lam)

/-- Run a close handler that does not need a clock syscall (`slot := 0`). -/
@[inline] def runNoClock (p : Cursor ι) : SolanaM Unit :=
  u.run (Pure.pure (f := SolanaM) 0) p

def eval (x : Inputs ι) (slot : UInt64) : Except UInt64 Unit := do
  if x.ix.size < len.toNat then throw Err.invalidInstructionData
  let a ← u.read.eval x
  let _ ← (u.compute a slot).eval
  if (x.acct u.dest).lamports.toNat + (x.acct u.target).lamports.toNat < 2 ^ 64 then
    return ()
  else throw Err.arithmeticOverflow

def Bounded : Prop := ∀ x : Inputs ι, len.toNat ≤ x.ix.size → u.read.bounded x
def Safe : Prop := ∀ x slot, u.eval x slot = .ok () →
  x.key u.target ≠ x.key u.dest ∧ x.writable u.target = true ∧ x.writable u.dest = true ∧
  (x.acct u.target).owner = x.pid
def contract (target dest : Pubkey) (lam : UInt64) : Except UInt64 Unit → Contract
  | .error _ => .require false
  | .ok () => .transfer target dest lam
/-- What a close does by the end of the transaction, where an account with 0 lamports is gone. For the state right
    after the instruction see `after`. -/
def model (x : Inputs ι) (slot : UInt64) : Contract :=
  contract (x.key u.target) (x.key u.dest) (x.acct u.target).lamports (u.eval x slot)
/-- The accounts right after a successful close: the lamports have moved, and `target` holds nothing. -/
def after (x : Inputs ι) (slot : UInt64) (db : AccountDb) : AccountDb :=
  Contract.released (x.key u.target) ((u.model x slot).apply db)

theorem eval_ok (x : Inputs ι) (slot : UInt64) :
    u.eval x slot = .ok () ↔ len.toNat ≤ x.ix.size ∧
      (x.acct u.dest).lamports.toNat + (x.acct u.target).lamports.toNat < 2 ^ 64 ∧
      ∃ v, u.read.eval x = .ok v ∧ ∃ b, (u.compute v slot).eval = .ok b := by
  unfold eval
  by_cases h : len.toNat ≤ x.ix.size
  · simp only [h, Nat.not_lt.mpr h, ↓reduceIte, true_and, succeeds_bind]
    by_cases nw : (x.acct u.dest).lamports.toNat + (x.acct u.target).lamports.toNat < 2 ^ 64
    · simp only [nw, ↓reduceIte, true_and, Pure.pure, Except.pure, and_true]
    · simp only [nw, ↓reduceIte, false_and, iff_false]
      rintro ⟨_, _, _, _, eq⟩
      cases eq
  · simp only [h, Nat.lt_of_not_ge h, ↓reduceIte, false_and]
    exact iff_false_intro fun e => by cases e

theorem foreign (x : Inputs ι) (slot : UInt64) {owner pid : Pubkey} (ne : pid ≠ owner) :
    (u.model x slot).Foreign owner pid := by
  unfold model
  cases u.eval x slot with
  | error => exact ne
  | ok => exact ne

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

theorem enabled (safe : u.Safe) (index : ι → Fin ms.length) (slot : UInt64) :
    let x := inputs c ms sg ix pid index
    (u.model x slot).Enabled (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty ↔
      u.eval x slot = .ok () := by
  let x := inputs c ms sg ix pid index
  dsimp only [model]
  cases eq : u.eval (inputs c ms sg ix pid index) slot with
  | error => simp [contract, Contract.Enabled]
  | ok =>
    obtain ⟨ne, wrT, wrD, own⟩ := safe x slot eq
    have nw := ((u.eval_ok x slot).mp eq).2.1
    exact ⟨fun _ => rfl, fun _ => ⟨ne, wrT, wrD, own, UInt64.le_refl _, nw⟩⟩

/-- Right after the instruction and at the end of the transaction the accounts agree, except that the end of the
    transaction also removes `target`, which has 0 lamports. -/
theorem after_sameLive (index : ι → Fin ms.length) (slot : UInt64)
    (ok : u.eval (inputs c ms sg ix pid index) slot = .ok ()) :
    let x := inputs c ms sg ix pid index
    Contract.SameLive (u.after x slot c.acctOrEmpty) ((u.model x slot).apply c.acctOrEmpty) := by
  refine Contract.SameLive.released ?_
  dsimp only [model]
  rw [ok]
  simp only [contract, Contract.apply, ↓reduceIte]
  exact UInt64.sub_self _

/-- Closing an enabled target drains its lamports so outer commit reaps it to `none`. -/
theorem reaped (safe : u.Safe) (index : ι → Fin ms.length) (slot : UInt64)
    (ok : u.eval (inputs c ms sg ix pid index) slot = .ok ()) :
    let x := inputs c ms sg ix pid index
    (u.model x slot).commit ⟨pid, ms, sg⟩ c (x.key u.target) = none := by
  obtain ⟨_, wrT, _, _⟩ := safe (inputs c ms sg ix pid index) slot ok
  dsimp only [model]
  rw [ok]
  dsimp only [inputs] at wrT ⊢
  simp only [contract, Contract.commit, Contract.apply, wrT, ↓reduceIte, UInt64.sub_self, BEq.rfl]

/-- What a close writes: owner, lamports and length of `target`, which are 48 bytes in a row, and the lamports of
    `dest`. No byte of the data. -/
def dirty {n : Nat} (b : TxSlotBundle c ms sg ix pid n) (i j : Fin n) (x : Ptr) : Prop :=
  inSpan (b.slotPtr i + ABI.accOwnerOffset) 48 x ∨
  inSpan (b.slotPtr j + ABI.accLamportsOffset) 8 x

def Performs (out : SvmStep Unit) (w : SvmState) (target dest : AccountView) (lam dstLam : UInt64) :
    Except UInt64 Unit → Prop
  | .error e => ∃ t, out = .err e t
  | .ok () => ∃ event : Event, out = tail target dest (dstLam + lam) event w

theorem release_run (target dest : AccountView) (total : UInt64) (w : SvmState) :
    release target dest total w = .ok () (Contract.closedState target dest total w) := by
  unfold release storePubkeyAt Contract.closedState writePubkey
  simp only [AccountView.setLamports, storeU64, rawStoreU64, Bind.bind, SolanaM.bind, u64_add_assoc]

/-- `release` always succeeds, leaves `closedState`, and writes only the 56 bytes named here. -/
theorem release_exec (target dest : AccountView) (total : UInt64) (w : SvmState)
    (boundT : target.toNat + 88 ≤ 2 ^ 64) (boundD : dest.toNat + 88 ≤ 2 ^ 64) :
    TxExecState (fun x => inSpan (target + ABI.accOwnerOffset) 48 x ∨ inSpan (dest + ABI.accLamportsOffset) 8 x)
      (release target dest total) w () (Contract.closedState target dest total w) := by
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h48 : (48 : UInt64).toNat = 48 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have own : (target + ABI.accOwnerOffset).toNat = target.toNat + 40 :=
    u64_add_toNat_noWrap (by change _ + 40 < _
                             omega)
  have lam : (target + ABI.accLamportsOffset).toNat = target.toNat + 72 :=
    u64_add_toNat_noWrap (by change _ + 72 < _
                             omega)
  have len : (target + ABI.accDataLenOffset).toNat = target.toNat + 80 :=
    u64_add_toNat_noWrap (by change _ + 80 < _
                             omega)
  have lamD : (dest + ABI.accLamportsOffset).toNat = dest.toNat + 72 :=
    u64_add_toNat_noWrap (by change _ + 72 < _
                             omega)
  refine (fwd_bind (fwd_rawStoreU64 _ total w (by omega)) (fwd_bind (fwd_rawStoreU64 _ 0 _ (by omega))
    (fwd_bind (fwd_storeU64 _ _ 0 _ (by omega)) (fwd_storePubkeyAt _ _ Pubkey.zero _ (by omega))))).weaken ?_
  intro x hx
  unfold inSpan at hx ⊢
  omega

theorem performs (bound : u.Bounded) {x : Inputs ι} {p : Cursor ι} {s w : SvmState}
    {clock : SolanaM UInt64} {slot : UInt64} (packet : p.ix.len.toNat = x.ix.size)
    (reads : len.toNat ≤ x.ix.size → Decodes len.toNat x p s) (time : clock s = .ok slot w)
    (lamT : AccountView.lamports (p.slot u.target) w = .ok (x.acct u.target).lamports w)
    (lamD : AccountView.lamports (p.slot u.dest) w = .ok (x.acct u.dest).lamports w) :
    Performs (u.run clock p s) w (p.slot u.target) (p.slot u.dest)
      (x.acct u.target).lamports (x.acct u.dest).lamports (u.eval x slot) := by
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
        by_cases nw : (x.acct u.dest).lamports.toNat + (x.acct u.target).lamports.toNat < 2 ^ 64
        · simp only [lamT, lamD, checkedAdd64, SolanaM.require, decide_eq_true_eq,
            u64_add_ge_self_iff, nw, ↓reduceIte, Pure.pure, Except.pure]
          exact ⟨u.event a slot b (x.acct u.target).lamports, rfl⟩
        · simp only [lamT, lamD, checkedAdd64, SolanaM.require, decide_eq_true_eq,
            u64_add_ge_self_iff, nw, ↓reduceIte, throw, throwThe, MonadExceptOf.throw]
          exact ⟨w, rfl⟩
  · simp only [SolanaM.require, mt enough.mp h, Nat.lt_of_not_ge h, ↓reduceIte]
    exact ⟨s, rfl⟩

def Written (x : Inputs ι) (slot : UInt64) (target dest : AccountView) (st t : SvmState) : Prop :=
  ∃ w, u.eval x slot = .ok () ∧ MemStackOr st w (fun _ => False) ∧
    t.mem = (Contract.closedState target dest ((x.acct u.dest).lamports + (x.acct u.target).lamports) w).mem

open Contract in
/-- Validate any checked account close after routing, from any state with the serialized memory, whatever it
assumes about called programs. -/
theorem verifyAt (safe : u.Safe) (bound : u.Bounded) (b : TxSlotBundle c ms sg ix pid ms.length)
    (index : ι → Fin ms.length) (full : ∀ j, b.nonDup (index j) = true)
    (st : SvmState) (same : st.mem = b.sPre.mem) (slot : UInt64)
    {clock : SolanaM UInt64} {w : SvmState} {prog : SolanaM Unit}
    (time : TxExecState (fun _ => False) clock st slot w)
    (route : prog st = u.run clock (slotCursor b index) st) :
    let i := index u.target
    let j := index u.dest
    let x := inputs c ms sg ix pid index
    Contract.VerifiedTo (u.model x slot) (u.after x slot c.acctOrEmpty) (fun _ _ => False) ⟨pid, ms, sg⟩ c st
      prog (dirty b i j) (u.Written x slot (b.slotPtr i) (b.slotPtr j) b.sPre) := by
  let i := index u.target
  let j := index u.dest
  let x := inputs c ms sg ix pid index
  have before : MemStackOr b.sPre w (fun _ => False) := fun x h => (time.mem x h).trans (congrFun same x)
  have readLam (k : ι) : AccountView.lamports (b.slotPtr (index k)) w = .ok (x.acct k).lamports w := by
    have info := b.slot_info (full k)
    have hdr : SpanValid (b.slotPtr (index k)) 88 := ⟨Nat.le_trans (by decide) info.1, by
      change _ + 88 < _
      omega⟩
    have eq := before.readU64_outside hdr (off := ABI.accLamportsOffset) (by decide) (fun _ _ => id)
    exact (fwd_lamports ..).run.trans (congrArg (fun v => SvmStep.ok v w) (eq.trans info.2.2.2.2.2.1))
  have result : Performs (prog st) w (b.slotPtr i) (b.slotPtr j)
      (x.acct u.target).lamports (x.acct u.dest).lamports (u.eval x slot) := by
    rw [route]
    exact u.performs bound (p := slotCursor b index) (x := x) b.ixSlice_len_toNat
      (decodeSlots b index full (Update.memStackOr_of_mem_eq same)) time.run (readLam u.target) (readLam u.dest)
  dsimp only [model]
  cases eq : u.eval (inputs c ms sg ix pid index) slot with
  | error e =>
    rw [show u.eval x slot = _ from eq] at result
    obtain ⟨t, err⟩ := result
    have dis : ¬ (contract (b.key i) (b.key j) (b.acct i).lamports (.error e)).Enabled
        (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty := by simp [contract, Enabled]
    exact ⟨by rw [show prog _ = _ from err]
              exact .err dis, fun h => False.elim (dis h)⟩
  | ok =>
    rw [show u.eval x slot = _ from eq] at result
    obtain ⟨event, ok⟩ := result
    obtain ⟨ne, _, _, _⟩ := safe x slot eq
    have boundI : (b.slotPtr i).toNat + 88 ≤ 2 ^ 64 := by
      have info : (b.slotPtr i).toNat + 88 + (b.acct i).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 :=
        (b.slot_info (full u.target)).2.1
      omega
    have boundJ : (b.slotPtr j).toNat + 88 ≤ 2 ^ 64 := by
      have info : (b.slotPtr j).toNat + 88 + (b.acct j).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 :=
        (b.slot_info (full u.dest)).2.1
      omega
    obtain ⟨tPost, hLog, hMem⟩ := Contract.logged event.id event.a event.b event.c event.d
      (closedState (b.slotPtr i) (b.slotPtr j) ((b.acct j).lamports + (b.acct i).lamports) w)
    have closing := fwd_bind (f := fun _ => event.emit)
      (release_exec (b.slotPtr i) (b.slotPtr j) ((b.acct j).lamports + (b.acct i).lamports) w boundI boundJ) hLog
    have runAll := fwd_bind
      (f := fun _ => tail (b.slotPtr i) (b.slotPtr j) ((b.acct j).lamports + (b.acct i).lamports) event) time closing
    have exec : TxExecState (dirty b i j) prog st () tPost :=
      { runAll.weaken fun _ hx => by
          rcases hx with hF | hC | hF
          · exact False.elim hF
          · exact hC
          · exact False.elim hF with
        run := ok.trans closing.run }
    have bytes := encode_closed_entry (s := ⟨pid, ms, sg⟩) (b := b) (full u.target) (full u.dest) ne before hMem
    have en := (u.enabled safe index slot).mpr eq
    dsimp only [model] at en
    rw [eq] at en
    refine ⟨by rw [show prog _ = _ from exec.run]
               exact .ok en (by
                 dsimp only [after, model]
                 rw [eq]
                 exact bytes), fun _ => ⟨(), tPost, exec, w, eq, before, hMem⟩⟩

open Contract in
/-- `verifyAt` on the serialized state of `serializeTx`. -/
theorem verifySlots (safe : u.Safe) (bound : u.Bounded) (b : TxSlotBundle c ms sg ix pid ms.length)
    (index : ι → Fin ms.length) (full : ∀ j, b.nonDup (index j) = true)
    (sp slot : UInt64) {clock : SolanaM UInt64} {w : SvmState} {prog : SolanaM Unit}
    (time : TxExecState (fun _ => False) clock { b.sPre with stackSp := sp } slot w)
    (route : let st := { b.sPre with stackSp := sp }
      prog st = u.run clock (slotCursor b index) st) :
    let i := index u.target
    let j := index u.dest
    let x := inputs c ms sg ix pid index
    Contract.VerifiedTo (u.model x slot) (u.after x slot c.acctOrEmpty) (fun _ _ => False) ⟨pid, ms, sg⟩ c
      { b.sPre with stackSp := sp }
      prog (dirty b i j) (u.Written x slot (b.slotPtr i) (b.slotPtr j) b.sPre) :=
  verifyAt u safe bound b index full { b.sPre with stackSp := sp } rfl slot time route

theorem verify (safe : u.Safe) (bound : u.Bounded) (S : LocalTxSetup c ms sg ix pid) (index : ι → Fin ms.length)
    (sp slot : UInt64) {clock : SolanaM UInt64} {w : SvmState} {prog : SolanaM Unit}
    (time : TxExecState (fun _ => False) clock { S.slots.sPre with stackSp := sp } slot w)
    (route : let st := { S.slots.sPre with stackSp := sp }
      prog st = u.run clock (cursor S index) st) :
    let i := index u.target
    let j := index u.dest
    let x := inputs c ms sg ix pid index
    Contract.VerifiedTo (u.model x slot) (u.after x slot c.acctOrEmpty) (fun _ _ => False) ⟨pid, ms, sg⟩ c
      { S.slots.sPre with stackSp := sp }
      prog (dirty S.slots i j) (u.Written x slot (S.slots.slotPtr i) (S.slots.slotPtr j) S.slots.sPre) :=
  verifySlots u safe bound S.slots index (fun _ => S.nonDup _) sp slot time route

/-- Validate a clock-free account close (`runNoClock`, with `slot := 0`). -/
theorem verifyNoClock (safe : u.Safe) (bound : u.Bounded) (S : LocalTxSetup c ms sg ix pid)
    (index : ι → Fin ms.length) (sp : UInt64) {prog : SolanaM Unit}
    (route : let st := { S.slots.sPre with stackSp := sp }
      prog st = u.runNoClock (cursor S index) st) :
    let i := index u.target
    let j := index u.dest
    let x := inputs c ms sg ix pid index
    Contract.VerifiedTo (u.model x 0) (u.after x 0 c.acctOrEmpty) (fun _ _ => False) ⟨pid, ms, sg⟩ c
      { S.slots.sPre with stackSp := sp }
      prog (dirty S.slots i j) (u.Written x 0 (S.slots.slotPtr i) (S.slots.slotPtr j) S.slots.sPre) :=
  verify u safe bound S index sp 0 (fwd_pure _ 0) route

/-- When `eval` rejects, the close contract is disabled on any account database. -/
theorem disabled_of_eval_err {pda : Pubkey → Pubkey → Prop} {s : Scope} {db : AccountDb}
    (x : Inputs ι) (slot : UInt64) (rej : u.eval x slot ≠ .ok ()) :
    ¬ (u.model x slot).Enabled pda s db :=
  Update.disabled_of_except_err
    (f := contract (x.key u.target) (x.key u.dest) (x.acct u.target).lamports)
    (fun _ => rej) fun _ => by simp [contract, Contract.Enabled]

/-- Aliasing `target` and `dest` unconditionally disables the close contract. -/
theorem disabled_of_alias {pda : Pubkey → Pubkey → Prop} {s : Scope} {db : AccountDb}
    (x : Inputs ι) (slot : UInt64) (alias : x.key u.target = x.key u.dest) :
    ¬ (u.model x slot).Enabled pda s db := by
  dsimp only [model]
  cases u.eval x slot with
  | error => simp [contract, Contract.Enabled]
  | ok _ =>
    intro h
    exact h.1 alias

/-- Aliasing `target` and `dest` rolls back any close `Outcome`, leaving `c.accts` unchanged. -/
theorem reject_alias {pda : Pubkey → Pubkey → Prop} {s : Scope} {ok : Bool} {next : Pubkey → Option ChainAcct}
    (x : Inputs ι) (slot : UInt64) (alias : x.key u.target = x.key u.dest)
    (run : (u.model x slot).Outcome pda s c ok next) :
    ok = false ∧ next = c.accts :=
  Update.outcome_rollback_of_disabled
    (u.disabled_of_alias (pda := pda) (s := s) (db := c.acctOrEmpty) x slot alias) run

/-- Any close query guard enforcing `x.key i ≠ x.key j` causes aliased keys to roll back with `c.accts` unchanged. -/
theorem reject_alias_keys {pda : Pubkey → Pubkey → Prop} {s : Scope} {ok : Bool}
    {next : Pubkey → Option ChainAcct} (x : Inputs ι) (slot : UInt64) {i j : ι}
    (disj : u.eval x slot = .ok () → x.key i ≠ x.key j) (alias : x.key i = x.key j)
    (run : (u.model x slot).Outcome pda s c ok next) :
    ok = false ∧ next = c.accts :=
  Update.outcome_rollback_of_disabled
    (u.disabled_of_eval_err (pda := pda) (s := s) (db := c.acctOrEmpty) x slot fun eq => disj eq alias) run

/-- Aliasing `target` and `dest` rolls back `executeChainTxn`, leaving `c.accts` unchanged. -/
theorem reject_alias_txn {pda : Pubkey → Pubkey → Prop} {prog : Ptr → SolanaM Unit}
    (x : Inputs ι) (slot : UInt64) (alias : x.key u.target = x.key u.dest)
    (v : (u.model x slot).ValidatesTo (u.after x slot c.acctOrEmpty) pda ⟨pid, ms, sg⟩ c
      (prog ACC_MEM_LO (serializeTx c ms sg ix pid))) :
    (executeChainTxn c pid prog ms sg ix).accts = c.accts := by
  dsimp only [executeChainTxn]
  generalize prog ACC_MEM_LO (serializeTx c ms sg ix pid) = result at v ⊢
  cases v with
  | ok enabled _ => exact absurd enabled (u.disabled_of_alias x slot alias)
  | err _ => rfl

/-- Closing an account owned by a non-SPL program preserves `LedgerFunds` across reaping. -/
theorem ledger {pda : Pubkey → Pubkey → Prop} {s : Scope} {next : Chain} {ok : Bool}
    (x : Inputs ι) (slot : UInt64) (run : (u.model x slot).Outcome pda s c ok next.accts)
    (token : s.program ≠ splTokenProgId) (initial : LedgerFunds c) : LedgerFunds next :=
  run.ledger (u.foreign x slot token) initial

end Close
end LeanSVM.Verify.Query
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.Query.Close."
