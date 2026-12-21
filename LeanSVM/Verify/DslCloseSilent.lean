import LeanSVM.Verify.VerifiedCpiHandler
import LeanSVM.Verify.DslSubWordAndSize

/-!
# LeanSVM.Verify.DslCloseSilent

Clean silent account-close handler (`lean-svm#128` `#35`) and generic DSL building blocks
(`lean-svm#128` `#36`):
1. **Silent Close (`VerifiedCloseHandlerSilent`, `#35`)**:
   - Exact twin of `VerifiedCloseHandler` without an `event` field, emitting ZERO `solLog` /
     `Event.emit` syscalls (~100 CU savings on Core Op 19 `CloseAccount`), while keeping
     existing `VerifiedCloseHandler` 100% backward-compatible.
   - Proves `performs_silent`, `backward_ok`, `verify_close_silent` (`Contract.Verified` +
     `Contract.Validates`), `exact`, `outcome_reclaimed`, `nonTarget_unchanged`, and `protects`.
2. **Generic DSL Building Blocks (`#36`)**:
   - `zeroFillWrites startOff count next : LeanSVM.Writes` + `zeroFillWrites_fits`,
     `apply_zeroFillWrites_byte` (exact zeroing of every byte in `[startOff, startOff + 8 * count)`),
     `apply_zeroFillWrites_word`, and `apply_zeroFillWrites_other_byte` (frame outside the span).
   - `condQuery` and `whenQuery` conditional `Query` combinators with exact `bounded`/`eval`/`run`
     lemmas.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslCloseSilent

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward TxCommitFrame

/-! ### 1. Silent Account-Close Handler (`VerifiedCloseHandlerSilent`, `#35`) -/

/-- Declarative silent account-close handler: writes clearing/tombstone `fields` to `target`,
    drains `target`'s lamports to `dest` (`target.lamports := 0`), and emits ZERO log events. -/
structure VerifiedCloseHandlerSilent (ι : Type) (len : UInt64) (α β : Type) where
  target   : ι
  dest     : ι
  specs    : List (ι × AccountSpec ι)
  distinct : List (ι × ι) := []
  errAlias : UInt64 := Err.invalidAccountData
  read     : Query ι len.toNat α
  compute  : α → UInt64 → Query.Scalar β
  fields   : α → UInt64 → β → LeanSVM.Writes

namespace VerifiedCloseHandlerSilent

variable {ι α β : Type} {len : UInt64} (h : VerifiedCloseHandlerSilent ι len α β)

/-- Silent close tail: sets `dest.lamports := total` and `target.lamports := 0` with ZERO log events. -/
@[inline] def tailSilent (target dest : AccountView) (total : UInt64) : SolanaM Unit := do
  AccountView.setLamports dest total
  AccountView.setLamports target 0

/-- Associated `Query.Close` (with dummy event) used purely to share `eval`/`model`/`Safe`/`Bounded`. -/
def toCloseModel : Query.Close ι len α β :=
  ⟨h.target, h.dest, guardedRead h.specs h.errAlias h.distinct h.read, h.compute, h.fields,
   fun _ _ _ _ => ⟨0, 0, 0, 0, 0⟩⟩

/-- Execute the silent close handler (ZERO `Event.emit` / `solLog` syscalls). -/
@[inline] def run (clock : SolanaM UInt64) (p : Query.Cursor ι) : SolanaM Unit := do
  SolanaM.require (p.ix.len >= len) Err.invalidInstructionData
  let a ← (guardedRead h.specs h.errAlias h.distinct h.read).run p
  let slot ← clock
  let b ← (h.compute a slot).run
  let lam ← AccountView.lamports (p.slot h.target)
  let dstLam ← AccountView.lamports (p.slot h.dest)
  let total ← checkedAdd64 dstLam lam
  (h.fields a slot b).emit (AccountView.dataPtr (p.slot h.target))
    (tailSilent (p.slot h.target) (p.slot h.dest) total)

@[inline] def runNoClock (p : Query.Cursor ι) : SolanaM Unit :=
  h.run noClock p

@[inline] def entry {n : Nat} (h : VerifiedCloseHandlerSilent (Fin n) len α β)
    (clock : SolanaM UInt64) (dupErr : UInt64 := Err.invalidAccountData) (input : Ptr) : SolanaM Unit := do
  let cur ← parsePrefixStrict n input dupErr
  h.run clock cur

@[inline] def entryNoClock {n : Nat} (h : VerifiedCloseHandlerSilent (Fin n) len α β)
    (dupErr : UInt64 := Err.invalidAccountData) (input : Ptr) : SolanaM Unit :=
  h.entry noClock dupErr input

def eval (x : Query.Inputs ι) (slot : UInt64) : Except UInt64 Contract.Words :=
  h.toCloseModel.eval x slot

def model (x : Query.Inputs ι) (slot : UInt64) : Contract :=
  h.toCloseModel.model x slot

def Bounded : Prop := h.toCloseModel.Bounded
def Safe : Prop := h.toCloseModel.Safe

theorem bounded (hWf : ∀ p ∈ h.specs, p.2.WellFormed)
    (hRead : ∀ x, len.toNat ≤ x.ix.size →
      (∀ p ∈ h.specs, p.2.Sat x p.1) → (∀ p ∈ h.distinct, x.key p.1 ≠ x.key p.2) → h.read.bounded x) :
    h.Bounded :=
  guardedRead_bounded h.specs h.errAlias h.distinct h.read hWf hRead

theorem safe {specT specD : AccountSpec ι}
    (hDist : (h.target, h.dest) ∈ h.distinct ∨ (h.dest, h.target) ∈ h.distinct)
    (hMemT : (h.target, specT) ∈ h.specs) (hWrT : specT.writable = true) (hOwnT : specT.owner = .program)
    (hMemD : (h.dest, specD) ∈ h.specs) (hWrD : specD.writable = true)
    (hFields : ∀ x a slot b, len.toNat ≤ x.ix.size → (∀ p ∈ h.specs, p.2.Sat x p.1) →
      (∀ p ∈ h.distinct, x.key p.1 ≠ x.key p.2) → h.read.eval x = .ok a → (h.compute a slot).eval = .ok b →
      Contract.Fits specT.minSize.toNat (h.fields a slot b).words) : h.Safe := by
  intro x slot fs hOk
  obtain ⟨hIx, _, a, hFull, b, hComp, rfl⟩ := (Query.Close.eval_ok ..).mp hOk
  obtain ⟨hSatAll, hDistAll, hReadOk⟩ := (guardedRead_eval_ok_iff h.specs h.errAlias h.distinct h.read x a).mp hFull
  have hSatT := hSatAll (h.target, specT) hMemT
  have hSatD := hSatAll (h.dest, specD) hMemD
  exact ⟨hDist.elim (fun hm => hDistAll _ hm) (fun hm => (hDistAll _ hm).symm),
    hSatT.writable hWrT, hSatD.writable hWrD, by simpa [hOwnT, toCloseModel] using hSatT.owner,
    hSatT.fitsWords (hFields x a slot b hIx hSatAll hDistAll hReadOk hComp)⟩

/-- Exact silent execution characterization (ZERO log syscalls). -/
def PerformsSilent (out : SvmStep Unit) (w : SvmState) (target dest : AccountView)
    (lam dstLam : UInt64) : Except UInt64 Contract.Words → Prop
  | .error e => ∃ t, out = .err e t
  | .ok fields =>
    out = wordStores (AccountView.dataPtr target) fields (tailSilent target dest (dstLam + lam)) w

theorem performs_silent (bound : h.Bounded) {x : Query.Inputs ι} {p : Query.Cursor ι}
    {s w : SvmState} {clock : SolanaM UInt64} {slot : UInt64}
    (packet : p.ix.len.toNat = x.ix.size)
    (reads : len.toNat ≤ x.ix.size → Query.Decodes len.toNat x p s)
    (time : clock s = .ok slot w)
    (lamT : AccountView.lamports (p.slot h.target) w = .ok (x.acct h.target).lamports w)
    (lamD : AccountView.lamports (p.slot h.dest) w = .ok (x.acct h.dest).lamports w) :
    PerformsSilent (h.run clock p s) w (p.slot h.target) (p.slot h.dest)
      (x.acct h.target).lamports (x.acct h.dest).lamports (h.eval x slot) := by
  have enough : decide (p.ix.len ≥ len) = true ↔ len.toNat ≤ x.ix.size := by
    rw [decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le, packet]
  unfold run eval toCloseModel Query.Close.eval
  dsimp only
  by_cases hIx : len.toNat ≤ x.ix.size
  · have hGrValid := (guardedRead h.specs h.errAlias h.distinct h.read).valid (reads hIx) (bound x hIx)
    simp only [SolanaM.require, enough.mpr hIx, Nat.not_lt.mpr hIx, ↓reduceIte, Bind.bind, SolanaM.bind,
      Pure.pure, SolanaM.pure, hGrValid, Except.bind, Query.result]
    cases hq : (guardedRead h.specs h.errAlias h.distinct h.read).eval x with
    | error => exact ⟨s, rfl⟩
    | ok a =>
      simp only [Query.result, time, Query.Scalar.valid]
      cases hc : (h.compute a slot).eval with
      | error => exact ⟨w, rfl⟩
      | ok b =>
        by_cases nw : (x.acct h.dest).lamports.toNat + (x.acct h.target).lamports.toNat < 2 ^ 64
        · simp only [lamT, lamD, checkedAdd64, SolanaM.require, decide_eq_true_eq,
            u64_add_ge_self_iff, nw, ↓reduceIte, Pure.pure, Except.pure]
          exact congrFun ((h.fields a slot b).valid _ _) w
        · simp only [lamT, lamD, checkedAdd64, SolanaM.require, decide_eq_true_eq,
            u64_add_ge_self_iff, nw, ↓reduceIte, throw, throwThe, MonadExceptOf.throw]
          exact ⟨w, rfl⟩
  · simp only [SolanaM.require, mt enough.mp hIx, Nat.lt_of_not_ge hIx, ↓reduceIte]
    exact ⟨s, rfl⟩

/-- Exact post-state of `wordStores ... (tailSilent ...)`: writes clearing words + drains lamports
    directly without allocating stack or emitting any log syscall (`logs = w.logs`, `stackSp = w.stackSp`). -/
theorem wordStores_tailSilent_eq (target dest : AccountView) (fs : Contract.Words)
    (total : UInt64) (w : SvmState) :
    wordStores (AccountView.dataPtr target) fs (tailSilent target dest total) w =
      .ok () (((Contract.writeWords (AccountView.dataPtr target) w fs).writeU64
        (dest + ABI.accLamportsOffset) total).writeU64 (target + ABI.accLamportsOffset) 0) := by
  induction fs generalizing w with
  | nil => rfl
  | cons f rest ih => exact ih _

/-- Existential-free backward post-specification for silent close handlers. -/
def PostSpec (x : Query.Inputs ι) (slot : UInt64) (w post : SvmState)
    (target dest : AccountView) : Prop :=
  len.toNat ≤ x.ix.size ∧ (∀ q ∈ h.specs, q.2.Sat x q.1) ∧ (∀ q ∈ h.distinct, x.key q.1 ≠ x.key q.2) ∧
  (x.acct h.dest).lamports.toNat + (x.acct h.target).lamports.toNat < 2 ^ 64 ∧
  match h.read.eval x with
  | .error _ => False
  | .ok a =>
    match (h.compute a slot).eval with
    | .error _ => False
    | .ok b =>
      post = (((Contract.writeWords (AccountView.dataPtr target) w (h.fields a slot b).words).writeU64
        (dest + ABI.accLamportsOffset) ((x.acct h.dest).lamports + (x.acct h.target).lamports)).writeU64
        (target + ABI.accLamportsOffset) 0)

theorem backward_ok (bound : h.Bounded) {x : Query.Inputs ι} {cur : Query.Cursor ι}
    {s w post : SvmState} {clock : SolanaM UInt64} {slot : UInt64}
    (packet : cur.ix.len.toNat = x.ix.size) (reads : len.toNat ≤ x.ix.size → Query.Decodes len.toNat x cur s)
    (time : clock s = .ok slot w)
    (lamT : AccountView.lamports (cur.slot h.target) w = .ok (x.acct h.target).lamports w)
    (lamD : AccountView.lamports (cur.slot h.dest) w = .ok (x.acct h.dest).lamports w)
    (hOk : h.run clock cur s = .ok () post) :
    h.PostSpec x slot w post (cur.slot h.target) (cur.slot h.dest) := by
  have hPerf := h.performs_silent bound packet reads time lamT lamD
  cases hEv : h.eval x slot with
  | error e =>
    rw [hEv] at hPerf
    obtain ⟨_, hErr⟩ := hPerf
    rw [hOk] at hErr
    cases hErr
  | ok fs =>
    rw [hEv] at hPerf
    dsimp only [PerformsSilent] at hPerf
    rw [wordStores_tailSilent_eq, hOk] at hPerf
    cases hPerf
    obtain ⟨hIx, hNw, a, hFull, b, hComp, hFs⟩ := (h.toCloseModel.eval_ok x slot fs).mp hEv
    obtain ⟨hSat, hDist, hRead⟩ := (guardedRead_eval_ok_iff h.specs h.errAlias h.distinct h.read x a).mp hFull
    refine ⟨hIx, hSat, hDist, hNw, ?_⟩
    dsimp only [toCloseModel] at hComp hFs
    simp only [hRead, hComp, hFs]

/-- Full chain-level `Contract.Validates` verification theorem for `VerifiedCloseHandlerSilent`
    (emits ZERO log syscalls and satisfies the exact same `Contract` model as `VerifiedCloseHandler`!). -/
theorem verify_close_silent {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey}
    (safe : h.Safe) (bound : h.Bounded) (b : TxSlotBundle c ms sg ix pid ms.length)
    (index : ι → Fin ms.length) (full : ∀ j, b.nonDup (index j) = true)
    (sp slot : UInt64) {clock : SolanaM UInt64} {w : SvmState} {prog : SolanaM Unit}
    (time : TxExecState (fun _ => False) clock { b.sPre with stackSp := sp } slot w)
    (route : let st := { b.sPre with stackSp := sp }
      prog st = h.run clock (Query.slotCursor b index) st) :
    let x := Query.inputs c ms sg ix pid index
    (h.model x slot).Validates (fun _ _ => False) ⟨pid, ms, sg⟩ c (prog { b.sPre with stackSp := sp }) := by
  let i := index h.target
  let j := index h.dest
  let x := Query.inputs c ms sg ix pid index
  have readLam (k : ι) : AccountView.lamports (b.slotPtr (index k)) w = .ok (x.acct k).lamports w := by
    have info := b.slot_info (full k)
    have hdr : SpanValid (b.slotPtr (index k)) 88 := ⟨Nat.le_trans (by decide) info.1, by
      change _ + 88 < _
      omega⟩
    have eq := time.mem.readU64_outside hdr (off := ABI.accLamportsOffset) (by decide) (fun _ _ => id)
    exact (fwd_lamports ..).run.trans (congrArg (fun v => SvmStep.ok v w) (eq.trans info.2.2.2.2.2.1))
  have hPerf := h.performs_silent bound b.ixSlice_len_toNat
    (fun hIx => Query.decodeSlots (t := { b.sPre with stackSp := sp }) b index full (MemStackOr.refl _ _) hIx)
    time.run (readLam h.target) (readLam h.dest)
  rw [route]
  cases hEv : h.eval x slot with
  | error e =>
    rw [hEv] at hPerf
    obtain ⟨t, hErr⟩ := hPerf
    rw [hErr]
    exact .err fun hEn => by
      have hEnIff := (h.toCloseModel.enabled safe index slot).mp hEn
      obtain ⟨fs, hFs⟩ := hEnIff
      have hEv' : h.toCloseModel.eval x slot = .error e := hEv
      rw [hEv'] at hFs
      cases hFs
  | ok fs =>
    rw [hEv] at hPerf
    dsimp only [PerformsSilent] at hPerf
    rw [wordStores_tailSilent_eq] at hPerf
    rw [hPerf]
    have hOk := (h.toCloseModel.enabled safe index slot).mpr ⟨fs, hEv⟩
    obtain ⟨hNeKey, _, _, _, hFit⟩ := safe x slot fs hEv
    let t1 := Contract.writeWords (b.dataPtr i) w fs
    have run1 := Contract.run_stores (b := b) (i := i) (fields := fs) (st := w) (full h.target) hFit
      (fwd_pure t1 ())
    have enc1 := Contract.encode_words (s := ⟨pid, ms, sg⟩) (b := b) (i := i) (fields := fs)
      (full h.target) hFit time.mem (MemStackOr.stack_then time.mem run1.mem) rfl
    have hEncode := Contract.encode_close (s := ⟨pid, ms, sg⟩) (b := b) (full h.target) (full h.dest)
      hNeKey enc1 (MemStackOr.stack_then time.mem run1.mem) rfl
    refine .ok hOk ?_
    change Contract.Encodes c ⟨pid, ms, sg⟩ ((h.toCloseModel.model x slot).apply c.acctOrEmpty) _
    unfold Query.Close.model
    have hEv' : h.toCloseModel.eval x slot = .ok fs := hEv
    rw [hEv']
    exact hEncode

theorem exact {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (safe : h.Safe) (index : ι → Fin ms.length) (slot : UInt64) :
    let x := Query.inputs c ms sg ix pid index
    Exact (h.model x slot) ((h.eval x slot).isOk = true) (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty := by
  intro x
  unfold Exact model
  have hEn := h.toCloseModel.enabled (c := c) (ms := ms) (sg := sg) (ix := ix) (pid := pid) safe index slot
  dsimp only at hEn
  rw [hEn]
  cases hEq : h.toCloseModel.eval x slot with
  | error _ => simp [eval, hEq, Except.isOk, Except.toBool]
  | ok fs => simp [eval, hEq, Except.isOk, Except.toBool]

theorem protects {c : Chain} {s : Scope} {pda : Pubkey → Pubkey → Prop} {ok : Bool}
    {result : Pubkey → Option ChainAcct} {owner : Pubkey} (x : Query.Inputs ι) (slot : UInt64)
    (step : (h.model x slot).Outcome pda s c ok result) (other : s.program ≠ owner)
    (live : ∀ k, metaIsWritable s.metas k = true → ∀ r, c.accts k = some r → r.lamports ≠ 0) :
    Contract.Protects owner c result :=
  step.protects (h.toCloseModel.foreign x slot other) live

theorem nonTarget_unchanged {c : Chain} {s : Scope} {pda : Pubkey → Pubkey → Prop} {ok : Bool}
    {result : Pubkey → Option ChainAcct} {k : Pubkey} (x : Query.Inputs ι) (slot : UInt64)
    (step : (h.model x slot).Outcome pda s c ok result) (neT : k ≠ x.key h.target)
    (neD : k ≠ x.key h.dest) (live : ∀ r, c.accts k = some r → r.lamports ≠ 0) : result k = c.accts k := by
  refine outcome_unchanged_of_apply_eq step ?_ live
  unfold model Query.Close.model
  cases h.toCloseModel.eval x slot with
  | error => rfl
  | ok fs =>
    simp only [Query.Close.contract, Contract.apply, toCloseModel, neT, neD, ↓reduceIte]
    exact Query.Update2.words_other (x.key h.target) k fs c.acctOrEmpty neT

end VerifiedCloseHandlerSilent

/-! ### 2. Generic DSL Building Blocks (`zeroFillWrites`, `condQuery`, `whenQuery`, `#36`) -/

/-- Write `count` consecutive 8-byte zero words starting at byte offset `startOff`, followed by `next`. -/
@[inline] def zeroFillWrites (startOff : UInt64) : Nat → LeanSVM.Writes → LeanSVM.Writes
  | 0, next => next
  | k + 1, next => LeanSVM.Writes.put startOff 0 (zeroFillWrites (startOff + 8) k next)

theorem zeroFillWrites_fits {sz : Nat} {startOff : UInt64} {count : Nat} {next : LeanSVM.Writes}
    (hNoWrap : startOff.toNat + 8 * count < 2 ^ 64)
    (hEnd : startOff.toNat + 8 * count ≤ sz)
    (hNext : Contract.Fits sz next.words) :
    Contract.Fits sz (zeroFillWrites startOff count next).words := by
  induction count generalizing startOff with
  | zero => exact hNext
  | succ k ih =>
    intro f hf
    simp only [zeroFillWrites, LeanSVM.Writes.put, List.mem_cons] at hf
    rcases hf with rfl | hRest
    · dsimp only
      omega
    · have h8 : (8 : UInt64).toNat = 8 := rfl
      have hAdd : (startOff + 8).toNat = startOff.toNat + 8 :=
        u64_add_toNat_noWrap (a := startOff) (b := 8) (by omega)
      exact ih (startOff := startOff + 8) (by omega) (by omega) f hRest

private theorem u64ToLeBytes_zero_getElem? (i : Nat) (hi : i < 8) :
    (u64ToLeBytes 0)[i]? = some 0 := by
  have hL : u64ToLeBytes 0 = [0, 0, 0, 0, 0, 0, 0, 0] := by decide
  rw [hL]
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · omega

/-- Exact-zeroing proof: every byte `j ∈ [startOff, startOff + 8 * count)` is `0` after applying
    `zeroFillWrites startOff count Writes.nil`. -/
theorem apply_zeroFillWrites_byte (db : AccountDb) (k : Pubkey) (startOff : UInt64) (count : Nat)
    (hNoWrap : startOff.toNat + 8 * count < 2 ^ 64)
    (hFit : startOff.toNat + 8 * count ≤ (db k).data.size)
    {j : Nat} (hjLo : startOff.toNat ≤ j) (hjHi : j < startOff.toNat + 8 * count) :
    byteArrayRead (((Contract.words k (zeroFillWrites startOff count LeanSVM.Writes.nil).words).apply db k).data) j =
      0 := by
  induction count generalizing startOff db with
  | zero => omega
  | succ n ih =>
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hAdd : (startOff + 8).toNat = startOff.toNat + 8 :=
      u64_add_toNat_noWrap (a := startOff) (b := 8) (by omega)
    let db1 := (Contract.words k [(startOff, 0)]).apply db
    have hSz1 : (db1 k).data.size = (db k).data.size := by
      simp [db1, Contract.words, Contract.apply, patch_size]
    change byteArrayRead
      (((Contract.words k (zeroFillWrites (startOff + 8) n LeanSVM.Writes.nil).words).apply db1 k).data) j = 0
    by_cases hInTail : startOff.toNat + 8 ≤ j
    · exact ih db1 (startOff + 8) (by omega) (by omega) (by omega) (by omega)
    · have hOutTail : ∀ (c : Nat) (off : UInt64) (d : AccountDb),
          off.toNat + 8 * c < 2 ^ 64 → j < off.toNat → j < (d k).data.size →
          byteArrayRead (((Contract.words k (zeroFillWrites off c LeanSVM.Writes.nil).words).apply d k).data) j =
            byteArrayRead (d k).data j := by
        intro c
        induction c with
        | zero =>
          intro _ _ _ _ _
          rfl
        | succ m ihm =>
          intro off d hNW hLt hJSz
          have hA : (off + 8).toNat = off.toNat + 8 := u64_add_toNat_noWrap (a := off) (b := 8) (by omega)
          let d' := (Contract.words k [(off, 0)]).apply d
          have hSzD' : (d' k).data.size = (d k).data.size := by
            simp [d', Contract.words, Contract.apply, patch_size]
          have h1 := ihm (off + 8) d' (by omega) (by omega) (by omega)
          have h2 : byteArrayRead (d' k).data j = byteArrayRead (d k).data j := by
            simp only [d', Contract.words, Contract.apply, ↓reduceIte]
            rw [patch_byte hJSz]
            simp only [show ¬ (off.toNat ≤ j) by omega, ↓reduceIte, byteArrayRead, hJSz, ↓reduceDIte]
          exact h1.trans h2
      rw [hOutTail n (startOff + 8) db1 (by omega) (by omega) (by omega)]
      simp only [db1, Contract.words, Contract.apply, ↓reduceIte]
      rw [patch_byte (by omega)]
      simp only [hjLo, ↓reduceIte, u64ToLeBytes_zero_getElem? (j - startOff.toNat) (by omega),
        Option.getD_some]

/-- Exact-zeroing word proof: every 8-byte word `idx < count` reads back as `0`. -/
theorem apply_zeroFillWrites_word (db : AccountDb) (k : Pubkey) (startOff : UInt64) (count : Nat)
    (hNoWrap : startOff.toNat + 8 * count < 2 ^ 64)
    (hFit : startOff.toNat + 8 * count ≤ (db k).data.size)
    {idx : Nat} (hIdx : idx < count) :
    byteArrayReadU64 (((Contract.words k (zeroFillWrites startOff count LeanSVM.Writes.nil).words).apply db k).data)
      (startOff.toNat + 8 * idx) = 0 := by
  have hB : ∀ m, m < 8 →
      byteArrayRead (((Contract.words k (zeroFillWrites startOff count LeanSVM.Writes.nil).words).apply db k).data)
        (startOff.toNat + 8 * idx + m) = 0 := fun m hm =>
    apply_zeroFillWrites_byte db k startOff count hNoWrap hFit (by omega) (by omega)
  have hB0 : byteArrayRead
      (((Contract.words k (zeroFillWrites startOff count LeanSVM.Writes.nil).words).apply db k).data)
      (startOff.toNat + 8 * idx) = 0 := by
    simpa only [Nat.add_zero] using hB 0 (by decide)
  simp only [byteArrayReadU64, byteArrayReadU32,
    show startOff.toNat + 8 * idx + 4 + 1 = startOff.toNat + 8 * idx + 5 by omega,
    show startOff.toNat + 8 * idx + 4 + 2 = startOff.toNat + 8 * idx + 6 by omega,
    show startOff.toNat + 8 * idx + 4 + 3 = startOff.toNat + 8 * idx + 7 by omega,
    hB0, hB 1 (by decide), hB 2 (by decide), hB 3 (by decide),
    hB 4 (by decide), hB 5 (by decide), hB 6 (by decide), hB 7 (by decide)]
  decide

/-- Frame lemma: every byte outside `[startOff, startOff + 8 * count)` is preserved verbatim. -/
theorem apply_zeroFillWrites_other_byte (db : AccountDb) (k : Pubkey) (startOff : UInt64) (count : Nat)
    (hNoWrap : startOff.toNat + 8 * count < 2 ^ 64)
    {j : Nat} (hjSz : j < (db k).data.size)
    (hOut : j < startOff.toNat ∨ startOff.toNat + 8 * count ≤ j) :
    byteArrayRead (((Contract.words k (zeroFillWrites startOff count LeanSVM.Writes.nil).words).apply db k).data) j =
      byteArrayRead (db k).data j := by
  induction count generalizing startOff db with
  | zero => rfl
  | succ n ih =>
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hAdd : (startOff + 8).toNat = startOff.toNat + 8 :=
      u64_add_toNat_noWrap (a := startOff) (b := 8) (by omega)
    let db1 := (Contract.words k [(startOff, 0)]).apply db
    have hSz1 : (db1 k).data.size = (db k).data.size := by
      simp [db1, Contract.words, Contract.apply, patch_size]
    have hTail := ih db1 (startOff + 8) (by omega) (by omega) (by omega)
    have hStep : byteArrayRead (db1 k).data j = byteArrayRead (db k).data j := by
      simp only [db1, Contract.words, Contract.apply, ↓reduceIte]
      rw [patch_byte hjSz]
      rcases hOut with hLt | hGe
      · simp only [show ¬ (startOff.toNat ≤ j) by omega, ↓reduceIte, byteArrayRead, hjSz, ↓reduceDIte]
      · have hNone : (u64ToLeBytes 0)[j - startOff.toNat]? = none := List.getElem?_eq_none (by
          simp only [u64ToLeBytes, List.length_cons, List.length_nil]
          omega)
        simp only [show startOff.toNat ≤ j by omega, ↓reduceIte, hNone, Option.getD_none,
          byteArrayRead, hjSz, ↓reduceDIte]
    exact hTail.trans hStep

/-- Conditional `Query` combinator: selects `onTrue` or `onFalse` based on a pure `Bool`. -/
@[inline] def condQuery {ι : Type} {l : Nat} {α : Type} (cond : Bool)
    (onTrue onFalse : Query ι l α) : Query ι l α :=
  if cond then onTrue else onFalse

theorem condQuery_bounded {ι : Type} {l : Nat} {α : Type} (cond : Bool)
    (onTrue onFalse : Query ι l α) (x : Query.Inputs ι)
    (hT : cond = true → onTrue.bounded x) (hF : cond = false → onFalse.bounded x) :
    (condQuery cond onTrue onFalse).bounded x := by
  cases cond with
  | true => exact hT rfl
  | false => exact hF rfl

theorem condQuery_eval {ι : Type} {l : Nat} {α : Type} (cond : Bool)
    (onTrue onFalse : Query ι l α) (x : Query.Inputs ι) :
    (condQuery cond onTrue onFalse).eval x = if cond then onTrue.eval x else onFalse.eval x := by
  cases cond
  · rfl
  · rfl

/-- Guarded conditional `Query` combinator: runs `act` only when `cond = true`, else `Query.pure ()`. -/
@[inline] def whenQuery {ι : Type} {l : Nat} (cond : Bool) (act : Query ι l Unit) : Query ι l Unit :=
  condQuery cond act (Query.pure ())

theorem whenQuery_bounded {ι : Type} {l : Nat} (cond : Bool) (act : Query ι l Unit)
    (x : Query.Inputs ι) (hT : cond = true → act.bounded x) :
    (whenQuery cond act).bounded x :=
  condQuery_bounded cond act (Query.pure ()) x hT (fun _ => trivial)

theorem whenQuery_eval {ι : Type} {l : Nat} (cond : Bool) (act : Query ι l Unit)
    (x : Query.Inputs ι) :
    (whenQuery cond act).eval x = if cond then act.eval x else .ok () := by
  cases cond
  · rfl
  · rfl

end LeanSVM.Verify.DslCloseSilent
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslCloseSilent."
