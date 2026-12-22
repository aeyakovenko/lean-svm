import LeanSVM.Verify.DslCpiEffect
import LeanSVM.Verify.DslLoop

/-!
# LeanSVM.Verify.DslCpiEffectExt

Clock-aware pre-read guard extension (`VerifiedCpiClockHandler` / `withPreReadClock`) for
`VerifiedCpiEffectHandler` (Issue #128 Item #15):
- Passes `curSlot : UInt64` (read from `clock`, e.g. `getClockSlot`) directly into a declared
  `guard : UInt64 → Query ι len.toNat Unit` executed AFTER `h.specs` / `h.distinct` / `h.read`
  and BEFORE `h.compute`, local writes, and CPI `h.effect`.
- Enables Op 7 `WithdrawCollateral`'s `rSlot == curSlot` leg freshness check across `SlotTable`
  (`allSlotsClockPred`) with zero heap allocation and zero clock smuggling.
- Bridges all `VerifiedCpiEffectHandler` theorems (`runP_cpi_split`, `backward_spl_ok_slots`,
  `backward_spl2022_ok_slots`, `backward_spl2022_ok_token2022CpiHandler`, and error-side
  `cpiTrace` preservation) directly to `h.withPreReadClock guard`.
-/

set_option autoImplicit false

namespace LeanSVM.Verify.DslCpiEffectExt

open LeanSVM LeanSVM.Token2022 LeanSVM.Verify LeanSVM.Verify.Query
  LeanSVM.Verify.HandlerContract LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
  LeanSVM.Verify.DslCpiEffect LeanSVM.Verify.DslLoop
  LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward TxCommitFrame
  LeanSVM.Verify.CpiInvokeAuto CpiCommitAuto CpiSlotEffect CpiCallerTransport
open LeanSVM.AccountView (dataPtr)

/-! ### 1. Clock-Aware `SlotTable` Guard Helper -/

/-- Check a clock-dependent boolean predicate across every slot of `t` (e.g. `rSlot == curSlot`). -/
@[inline] def allSlotsClockPred {ι : Type} {l : Nat} (t : SlotTable ι)
    (pred : UInt64 → Fin t.count → Query ι l Bool) (err : UInt64) (curSlot : UInt64) :
    Query ι l Unit :=
  t.allSlotsPred (pred curSlot) err

theorem allSlotsClockPred_bounded {ι : Type} {l : Nat} (t : SlotTable ι)
    (pred : UInt64 → Fin t.count → Query ι l Bool) (err : UInt64)
    (x : Query.Inputs ι) (curSlot : UInt64) (hb : ∀ i : Fin t.count, (pred curSlot i).bounded x) :
    (allSlotsClockPred t pred err curSlot).bounded x :=
  t.allSlotsPred_bounded (pred curSlot) err x hb

theorem allSlotsClockPred_eval_ok_iff {ι : Type} {l : Nat} (t : SlotTable ι)
    (pred : UInt64 → Fin t.count → Query ι l Bool) (err : UInt64)
    (p : UInt64 → Fin t.count → Bool) (x : Query.Inputs ι) (curSlot : UInt64)
    (hp : ∀ i, (pred curSlot i).eval x = .ok (p curSlot i)) :
    (allSlotsClockPred t pred err curSlot).eval x = .ok () ↔
      ∀ i : Fin t.count, p curSlot i = true :=
  t.allSlotsPred_eval_ok_iff (pred curSlot) err (p curSlot) x hp

theorem allSlotsClockPred_eval_err_iff {ι : Type} {l : Nat} (t : SlotTable ι)
    (pred : UInt64 → Fin t.count → Query ι l Bool) (err : UInt64)
    (p : UInt64 → Fin t.count → Bool) (x : Query.Inputs ι) (curSlot : UInt64)
    (hp : ∀ i, (pred curSlot i).eval x = .ok (p curSlot i)) :
    (allSlotsClockPred t pred err curSlot).eval x = .error err ↔
      ∃ i : Fin t.count, p curSlot i = false :=
  t.allSlotsPred_eval_err_iff (pred curSlot) err (p curSlot) x hp

/-! ### 2. `VerifiedCpiClockHandler` (`withPreReadClock`) -/

/-- A `VerifiedCpiEffectHandler` extended with a clock-aware pre-compute read guard
    `guard : UInt64 → Query ι len.toNat Unit` that receives `curSlot` from `clock`
    immediately after `base.specs` / `base.distinct` / `base.read` and BEFORE `base.compute`,
    local writes, and CPI `base.effect`. -/
structure VerifiedCpiClockHandler (ι : Type) (len : UInt64) (α β : Type) where
  base  : VerifiedCpiEffectHandler ι len α β
  guard : UInt64 → Query ι len.toNat Unit

namespace VerifiedCpiClockHandler

variable {ι α β : Type} {len : UInt64} (h : VerifiedCpiClockHandler ι len α β)

/-- Execute `base` with `h.guard curSlot` inserted immediately after `clock` and before `compute`. -/
@[inline] def run (clock : SolanaM UInt64) (p : Query.Cursor ι) : SolanaM Unit := do
  SolanaM.require (p.ix.len >= len) Err.invalidInstructionData
  let a ← (guardedRead h.base.specs h.base.errAlias h.base.distinct h.base.read).run p
  let slot ← clock
  let _ ← (h.guard slot).run p
  let b ← (h.base.compute a slot).run
  (h.base.fields₁ a slot b).emit (dataPtr (p.slot h.base.first))
    ((h.base.fields₂ a slot b).emit (dataPtr (p.slot h.base.second))
      (h.base.effect.toAfter a slot b p))

/-- Prefix-entry wrapper for `Fin n` clock-guarded CPI handlers. -/
@[inline] def entry {n : Nat} (h : VerifiedCpiClockHandler (Fin n) len α β)
    (clock : SolanaM UInt64) (dupErr : UInt64 := Err.invalidAccountData) (input : Ptr) :
    SolanaM Unit := do
  let p ← parsePrefixStrict n input dupErr
  h.run clock p

/-- Pure evaluation: instruction length, specs, distinctness, `base.read`, `guard slot`,
    `base.compute`, and local field writes. -/
def eval (x : Query.Inputs ι) (slot : UInt64) :
    Except UInt64 (α × β × Contract.Words × Contract.Words) := do
  if x.ix.size < len.toNat then throw Err.invalidInstructionData
  let a ← (guardedRead h.base.specs h.base.errAlias h.base.distinct h.base.read).eval x
  let _ ← (h.guard slot).eval x
  let b ← (h.base.compute a slot).eval
  return (a, b, (h.base.fields₁ a slot b).words, (h.base.fields₂ a slot b).words)

/-- Local contract model gated by both `h.guard slot` and `h.base.localModel`. -/
def localModel (x : Query.Inputs ι) (slot : UInt64) : Contract :=
  guardContract ((h.guard slot).eval x).isOk (h.base.localModel x slot)

/-- Full chain-level contract model gated by `h.guard slot`. -/
def model (x : Query.Inputs ι) (slot : UInt64) (db : AccountDb) : Contract :=
  guardContract ((h.guard slot).eval x).isOk (h.base.model x slot db)

/-- Combined footprint equals the base handler footprint (pre-read guard is read-only). -/
def footprint : List ι := h.base.footprint

/-- SIMD-0460 read boundedness for both `base` and `guard slot` (for all `slot : UInt64`,
    under `specs` and `distinct`). -/
def Bounded : Prop :=
  h.base.toCpiUpdate2.Bounded ∧
  ∀ (x : Query.Inputs ι) (slot : UInt64),
    len.toNat ≤ x.ix.size →
    (∀ p ∈ h.base.specs, p.2.Sat x p.1) →
    (∀ p ∈ h.base.distinct, x.key p.1 ≠ x.key p.2) →
    (h.guard slot).bounded x

theorem eval_ok_iff (x : Query.Inputs ι) (slot : UInt64)
    (a : α) (bVal : β) (fs₁ fs₂ : Contract.Words) :
    h.eval x slot = .ok (a, bVal, fs₁, fs₂) ↔
      (h.guard slot).eval x = .ok () ∧ h.base.eval x slot = .ok (a, bVal, fs₁, fs₂) := by
  unfold eval VerifiedCpiEffectHandler.eval VerifiedCpiHandler2.eval Query.CpiUpdate2.eval
    VerifiedCpiEffectHandler.toCpiHandler VerifiedCpiHandler2.toCpiUpdate2
  dsimp only
  by_cases hIx : x.ix.size < len.toNat
  · simp [hIx, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind]
  · simp only [hIx, ↓reduceIte, succeeds_bind, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨a', hR, u, hG, b', hC, rfl, rfl, rfl, rfl⟩
      cases u
      exact ⟨hG, a', hR, b', hC, rfl, rfl, rfl, rfl⟩
    · rintro ⟨hG, a', hR, b', hC, rfl, rfl, rfl, rfl⟩
      exact ⟨a', hR, (), hG, b', hC, rfl, rfl, rfl, rfl⟩

theorem eval_err_of_guard_err {x : Query.Inputs ι} {slot e : UInt64}
    (hLen : len.toNat ≤ x.ix.size)
    (hRead : ∃ a, (guardedRead h.base.specs h.base.errAlias h.base.distinct h.base.read).eval x = .ok a)
    (hGuard : (h.guard slot).eval x = .error e) :
    h.eval x slot = .error e := by
  obtain ⟨a, hR⟩ := hRead
  unfold eval
  have hNotLt : ¬ x.ix.size < len.toNat := Nat.not_lt.mpr hLen
  simp [hNotLt, hR, hGuard, Bind.bind, Except.bind]

/-! ### 3. Exact Execution Bridge Between `h.run` and `h.base.run` -/

/-- Core reduction lemma: when `h.run clock p s = .ok () post`, `h.guard slot` succeeded on `x`
    AND `h.base.run clock p s = .ok () post` on the exact same `s`, `w`, `post`! -/
theorem run_ok_elim (bound : h.Bounded) {x : Query.Inputs ι} {p : Query.Cursor ι}
    {s w post : SvmState} {clock : SolanaM UInt64} {slot : UInt64}
    (packet : p.ix.len.toNat = x.ix.size)
    (readsS : len.toNat ≤ x.ix.size → Query.Decodes len.toNat x p s)
    (readsW : len.toNat ≤ x.ix.size → Query.Decodes len.toNat x p w)
    (time : clock s = .ok slot w)
    (hOk : h.run clock p s = .ok () post) :
    (h.guard slot).eval x = .ok () ∧ h.base.run clock p s = .ok () post := by
  have enough : decide (p.ix.len ≥ len) = true ↔ len.toNat ≤ x.ix.size := by
    rw [decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le, packet]
  unfold run at hOk
  by_cases hIx : len.toNat ≤ x.ix.size
  · have hReq : decide (p.ix.len ≥ len) = true := enough.mpr hIx
    have hBaseB := bound.1 x hIx
    have hReadValid :
        (guardedRead h.base.specs h.base.errAlias h.base.distinct h.base.read).run p s =
          Query.result s
            ((guardedRead h.base.specs h.base.errAlias h.base.distinct h.base.read).eval x) :=
      (guardedRead h.base.specs h.base.errAlias h.base.distinct h.base.read).valid
        (readsS hIx) hBaseB
    simp only [SolanaM.require, hReq, ↓reduceIte, Bind.bind, SolanaM.bind,
      SolanaM.pure, hReadValid] at hOk
    cases hGR : (guardedRead h.base.specs h.base.errAlias h.base.distinct h.base.read).eval x with
    | error e => simp [hGR, Query.result] at hOk
    | ok a =>
      have hSatDist := (guardedRead_eval_ok_iff h.base.specs h.base.errAlias h.base.distinct
        h.base.read x a).mp hGR
      have hGuardB : (h.guard slot).bounded x := bound.2 x slot hIx hSatDist.1 hSatDist.2.1
      have hGuardValid : (h.guard slot).run p w = Query.result w ((h.guard slot).eval x) :=
        (h.guard slot).valid (readsW hIx) hGuardB
      simp only [hGR, Query.result, time, hGuardValid] at hOk
      cases hG : (h.guard slot).eval x with
      | error e => simp [hG] at hOk
      | ok u =>
        cases u
        refine ⟨rfl, ?_⟩
        unfold VerifiedCpiEffectHandler.run VerifiedCpiHandler2.run Query.CpiUpdate2.run
          VerifiedCpiEffectHandler.toCpiHandler VerifiedCpiHandler2.toCpiUpdate2
        dsimp only
        simp only [SolanaM.require, hReq, ↓reduceIte, Bind.bind, SolanaM.bind,
          SolanaM.pure, hReadValid, hGR, Query.result, time]
        simpa [hG, Query.result] using hOk
  · have hReq : decide (p.ix.len ≥ len) = false := Bool.eq_false_iff.mpr (mt enough.mp hIx)
    simp [SolanaM.require, hReq, SolanaM.fail, Bind.bind, SolanaM.bind] at hOk

/-- Forward rejection lemma: whenever `h.guard slot` rejects with `e` (e.g. stale `rSlot ≠ curSlot`),
    `h.run clock p s` immediately fails with `.err e w` BEFORE `compute`, local writes, or any CPI! -/
theorem run_err_of_guard_err (bound : h.Bounded) {x : Query.Inputs ι} {p : Query.Cursor ι}
    {s w : SvmState} {clock : SolanaM UInt64} {slot e : UInt64}
    (packet : p.ix.len.toNat = x.ix.size)
    (readsS : len.toNat ≤ x.ix.size → Query.Decodes len.toNat x p s)
    (readsW : len.toNat ≤ x.ix.size → Query.Decodes len.toNat x p w)
    (time : clock s = .ok slot w)
    (hIx : len.toNat ≤ x.ix.size)
    (hRead : ∃ a, (guardedRead h.base.specs h.base.errAlias h.base.distinct h.base.read).eval x = .ok a)
    (hGuard : (h.guard slot).eval x = .error e) :
    h.run clock p s = .err e w := by
  obtain ⟨a, hGR⟩ := hRead
  have enough : decide (p.ix.len ≥ len) = true := by
    rw [decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le, packet]
    exact hIx
  have hSatDist := (guardedRead_eval_ok_iff h.base.specs h.base.errAlias h.base.distinct
    h.base.read x a).mp hGR
  have hReadValid :
      (guardedRead h.base.specs h.base.errAlias h.base.distinct h.base.read).run p s =
        Query.result s
          ((guardedRead h.base.specs h.base.errAlias h.base.distinct h.base.read).eval x) :=
    (guardedRead h.base.specs h.base.errAlias h.base.distinct h.base.read).valid
      (readsS hIx) (bound.1 x hIx)
  have hGuardValid : (h.guard slot).run p w = Query.result w ((h.guard slot).eval x) :=
    (h.guard slot).valid (readsW hIx) (bound.2 x slot hIx hSatDist.1 hSatDist.2.1)
  unfold run
  simp [SolanaM.require, enough, Bind.bind, SolanaM.bind, SolanaM.pure,
    hReadValid, hGR, Query.result, time, hGuardValid, hGuard]

/-- Error-side `cpiTrace` preservation when `h.guard slot` rejects: zero CPIs are emitted. -/
theorem run_err_cpiTrace_of_guard_err (bound : h.Bounded) {x : Query.Inputs ι} {p : Query.Cursor ι}
    {s w t : SvmState} {clock : SolanaM UInt64} {slot e e' : UInt64}
    (packet : p.ix.len.toNat = x.ix.size)
    (readsS : len.toNat ≤ x.ix.size → Query.Decodes len.toNat x p s)
    (readsW : len.toNat ≤ x.ix.size → Query.Decodes len.toNat x p w)
    (time : clock s = .ok slot w) (hClkTrace : w.cpiTrace = s.cpiTrace)
    (hIx : len.toNat ≤ x.ix.size)
    (hRead : ∃ a, (guardedRead h.base.specs h.base.errAlias h.base.distinct h.base.read).eval x = .ok a)
    (hGuard : (h.guard slot).eval x = .error e)
    (hErr : h.run clock p s = .err e' t) :
    e' = e ∧ t.cpiTrace = s.cpiTrace := by
  rw [h.run_err_of_guard_err bound packet readsS readsW time hIx hRead hGuard] at hErr
  cases hErr
  exact ⟨rfl, hClkTrace⟩

/-- General backward specification for `VerifiedCpiClockHandler`: pins BOTH `(h.guard slot).eval x = .ok ()`
    AND `h.base.EffectPostSpec x slot p w post`. -/
theorem backward_ok (bound : h.Bounded) {x : Query.Inputs ι} {p : Query.Cursor ι}
    {s w post : SvmState} {clock : SolanaM UInt64} {slot : UInt64}
    (packet : p.ix.len.toNat = x.ix.size)
    (readsS : len.toNat ≤ x.ix.size → Query.Decodes len.toNat x p s)
    (readsW : len.toNat ≤ x.ix.size → Query.Decodes len.toNat x p w)
    (time : clock s = .ok slot w)
    (hOk : h.run clock p s = .ok () post) :
    (h.guard slot).eval x = .ok () ∧ h.base.EffectPostSpec x slot p w post := by
  obtain ⟨hG, hBaseOk⟩ := h.run_ok_elim bound packet readsS readsW time hOk
  exact ⟨hG, h.base.runP_cpi_split bound.1 packet readsS time hBaseOk⟩

/-! ### 4. Automatic `Decodes` Transport Across `TxExecState` & Slot-Level SPL/Token-2022 Lift -/

section SlotLift

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- Transport `Query.Decodes` from `st` (`st.mem = b.sPre.mem`) to post-clock state `w`
    using only `TxExecState (fun _ => False) clock st slot w`. -/
theorem decodeSlots_of_txExec (b : TxSlotBundle c ms sg ix pid ms.length) (idx : ι → Fin ms.length)
    (hNd : ∀ j : ι, b.nonDup (idx j) = true) {st w : SvmState} {clock : SolanaM UInt64}
    {slot : UInt64} (hMem : st.mem = b.sPre.mem)
    (time : TxExecState (fun _ => False) clock st slot w) (hIx : len.toNat ≤ ix.size) :
    Query.Decodes len.toNat (Query.inputs c ms sg ix pid idx) (Query.slotCursor b idx) w :=
  Query.decodeSlots b idx hNd (fun z hz => (time.mem z hz).trans (congrFun hMem z)) hIx

/-- Eliminate the clock guard once, then pass the corresponding model to the base handler. -/
theorem backward_transfer_ok_slots (spl : SplTransferCall ι α β)
    (safe : h.base.toCpiUpdate2.Safe) (bound : h.Bounded)
    (b : TxSlotBundle c ms sg ix pid ms.length) (idx : ι → Fin ms.length)
    {hCpi : VerifyCpiHandler}
    {st : SvmState} (hMem : st.mem = b.sPre.mem)
    (hNd : ∀ j : ι, b.nonDup (idx j) = true) (hNeSD : idx spl.src ≠ idx spl.dst)
    (model : VerifiedCpiEffectHandler.TransferModel h.base.effect spl pid hCpi (b.key (idx spl.tokProg)))
    (hCleanSrc₁ : idx spl.src ≠ idx h.base.first) (hCleanSrc₂ : idx spl.src ≠ idx h.base.second)
    (hCleanDst₁ : idx spl.dst ≠ idx h.base.first) (hCleanDst₂ : idx spl.dst ≠ idx h.base.second)
    {clock : SolanaM UInt64} {slot : UInt64} {w post : SvmState}
    (time : TxExecState (fun _ => False) clock st slot w)
    (hHand : w.cpiHandler = hCpi) (hCaller : w.callerProgramId = pubkeyToBytes pid)
    (hPriv : w.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (hSpLo : spl.auth.minStack ≤ w.stackSp.toNat) (hSpHi : w.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAbsent : CoversAbsentWritable b [idx spl.src, idx spl.dst, idx h.base.first, idx h.base.second])
    (hLive₁ : (b.acct (idx h.base.first)).lamports ≠ 0)
    (hLive₂ : (b.acct (idx h.base.second)).lamports ≠ 0)
    (hLive : ∀ key, metaIsWritable ms key = true → ∀ a, c.accts key = some a → a.lamports ≠ 0)
    (hSrcLam : post.readU64 (b.slotPtr (idx spl.src).val + ABI.accLamportsOffset) ≠ 0)
    (hDstLam : post.readU64 (b.slotPtr (idx spl.dst).val + ABI.accLamportsOffset) ≠ 0)
    (hOk : h.run clock (Query.slotCursor b idx) st = .ok () post) :
    (h.guard slot).eval (Query.inputs c ms sg ix pid idx) = .ok () ∧
    h.base.SplPostSpecSlots spl b idx slot w post := by
  have hElim := h.run_ok_elim bound b.ixSlice_len_toNat
    (fun hIx => Query.decodeSlots b idx hNd (fun z _ => congrFun hMem z) hIx)
    (fun hIx => decodeSlots_of_txExec b idx hNd hMem time hIx) time.run hOk
  exact ⟨hElim.1, h.base.backward_transfer_ok_slots spl safe bound.1 b idx hMem hNd hNeSD model
    hCleanSrc₁ hCleanSrc₂ hCleanDst₁ hCleanDst₂ time hHand hCaller hPriv hSpLo hSpHi hAbsent
    hLive₁ hLive₂ hLive hSrcLam hDstLam hElim.2⟩

/-- Generic classic SPL (`CpiEffect.splTransfer`) post-CPI backward theorem for
    `VerifiedCpiClockHandler`: pins BOTH `(h.guard slot).eval x = .ok ()` AND `SplPostSpecSlots`. -/
theorem backward_spl_ok_slots (spl : SplTransferCall ι α β)
    (hEff : h.base.effect = .splTransfer spl)
    (safe : h.base.toCpiUpdate2.Safe) (bound : h.Bounded)
    (b : TxSlotBundle c ms sg ix pid ms.length) (idx : ι → Fin ms.length)
    {hCpi : (UInt64 → UInt8) → CpiInvocation → UInt64 × (UInt64 → UInt8)}
    (hPol : CpiPolicyAgave pid hCpi)
    {st : SvmState} (hMem : st.mem = b.sPre.mem)
    (hNd : ∀ j : ι, b.nonDup (idx j) = true) (hNeSD : idx spl.src ≠ idx spl.dst)
    (hTok : b.key (idx spl.tokProg) = splTokenProgId)
    (hCleanSrc₁ : idx spl.src ≠ idx h.base.first) (hCleanSrc₂ : idx spl.src ≠ idx h.base.second)
    (hCleanDst₁ : idx spl.dst ≠ idx h.base.first) (hCleanDst₂ : idx spl.dst ≠ idx h.base.second)
    {clock : SolanaM UInt64} {slot : UInt64} {w post : SvmState}
    (time : TxExecState (fun _ => False) clock st slot w)
    (hHand : w.cpiHandler = hCpi) (hCaller : w.callerProgramId = pubkeyToBytes pid)
    (hPriv : w.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (hSpLo : spl.auth.minStack ≤ w.stackSp.toNat) (hSpHi : w.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAbsent : CoversAbsentWritable b [idx spl.src, idx spl.dst, idx h.base.first, idx h.base.second])
    (hLive₁ : (b.acct (idx h.base.first)).lamports ≠ 0)
    (hLive₂ : (b.acct (idx h.base.second)).lamports ≠ 0)
    (hLive : ∀ key, metaIsWritable ms key = true → ∀ a, c.accts key = some a → a.lamports ≠ 0)
    (hSrcLam : post.readU64 (b.slotPtr (idx spl.src).val + ABI.accLamportsOffset) ≠ 0)
    (hDstLam : post.readU64 (b.slotPtr (idx spl.dst).val + ABI.accLamportsOffset) ≠ 0)
    (hOk : h.run clock (Query.slotCursor b idx) st = .ok () post) :
    (h.guard slot).eval (Query.inputs c ms sg ix pid idx) = .ok () ∧
    h.base.SplPostSpecSlots spl b idx slot w post :=
  h.backward_transfer_ok_slots spl safe bound b idx hMem hNd hNeSD (.classic hEff hPol hTok)
    hCleanSrc₁ hCleanSrc₂ hCleanDst₁ hCleanDst₂ time hHand hCaller hPriv hSpLo hSpHi
    hAbsent hLive₁ hLive₂ hLive hSrcLam hDstLam hOk

/-- Generic dual classic SPL v1 / Token-2022 (`CpiEffect.splTransfer2022`) post-CPI backward
    theorem for `VerifiedCpiClockHandler`: pins BOTH `(h.guard slot).eval x = .ok ()` AND
    `SplPostSpecSlots` under any `CpiPolicyAgaveToken2022 pid hCpi` (incl. `token2022CpiHandler`). -/
theorem backward_spl2022_ok_slots (spl : SplTransferCall ι α β) (allowKyc : Bool)
    (hEff : h.base.effect = .splTransfer2022 spl allowKyc)
    (safe : h.base.toCpiUpdate2.Safe) (bound : h.Bounded)
    (b : TxSlotBundle c ms sg ix pid ms.length) (idx : ι → Fin ms.length)
    {hCpi : (UInt64 → UInt8) → CpiInvocation → UInt64 × (UInt64 → UInt8)}
    (hPol22 : CpiPolicyAgaveToken2022 pid hCpi)
    {st : SvmState} (hMem : st.mem = b.sPre.mem)
    (hNd : ∀ j : ι, b.nonDup (idx j) = true) (hNeSD : idx spl.src ≠ idx spl.dst)
    (hTok : b.key (idx spl.tokProg) = splTokenProgId ∨ b.key (idx spl.tokProg) = splToken2022ProgId)
    (hCleanSrc₁ : idx spl.src ≠ idx h.base.first) (hCleanSrc₂ : idx spl.src ≠ idx h.base.second)
    (hCleanDst₁ : idx spl.dst ≠ idx h.base.first) (hCleanDst₂ : idx spl.dst ≠ idx h.base.second)
    {clock : SolanaM UInt64} {slot : UInt64} {w post : SvmState}
    (time : TxExecState (fun _ => False) clock st slot w)
    (hHand : w.cpiHandler = hCpi) (hCaller : w.callerProgramId = pubkeyToBytes pid)
    (hPriv : w.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (hSpLo : spl.auth.minStack ≤ w.stackSp.toNat) (hSpHi : w.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAbsent : CoversAbsentWritable b [idx spl.src, idx spl.dst, idx h.base.first, idx h.base.second])
    (hLive₁ : (b.acct (idx h.base.first)).lamports ≠ 0)
    (hLive₂ : (b.acct (idx h.base.second)).lamports ≠ 0)
    (hLive : ∀ key, metaIsWritable ms key = true → ∀ a, c.accts key = some a → a.lamports ≠ 0)
    (hSrcLam : post.readU64 (b.slotPtr (idx spl.src).val + ABI.accLamportsOffset) ≠ 0)
    (hDstLam : post.readU64 (b.slotPtr (idx spl.dst).val + ABI.accLamportsOffset) ≠ 0)
    (hOk : h.run clock (Query.slotCursor b idx) st = .ok () post) :
    (h.guard slot).eval (Query.inputs c ms sg ix pid idx) = .ok () ∧
    h.base.SplPostSpecSlots spl b idx slot w post :=
  h.backward_transfer_ok_slots spl safe bound b idx hMem hNd hNeSD (.checked allowKyc hEff hPol22 hTok)
    hCleanSrc₁ hCleanSrc₂ hCleanDst₁ hCleanDst₂ time hHand hCaller hPriv hSpLo hSpHi
    hAbsent hLive₁ hLive₂ hLive hSrcLam hDstLam hOk

/-- Convenience specialization of `backward_spl2022_ok_slots` for `token2022CpiHandler`. -/
theorem backward_spl2022_ok_token2022CpiHandler (spl : SplTransferCall ι α β) (allowKyc : Bool)
    (hEff : h.base.effect = .splTransfer2022 spl allowKyc)
    (safe : h.base.toCpiUpdate2.Safe) (bound : h.Bounded)
    (b : TxSlotBundle c ms sg ix pid ms.length) (idx : ι → Fin ms.length)
    {st : SvmState} (hMem : st.mem = b.sPre.mem)
    (hNd : ∀ j : ι, b.nonDup (idx j) = true) (hNeSD : idx spl.src ≠ idx spl.dst)
    (hTok : b.key (idx spl.tokProg) = splTokenProgId ∨ b.key (idx spl.tokProg) = splToken2022ProgId)
    (hCleanSrc₁ : idx spl.src ≠ idx h.base.first) (hCleanSrc₂ : idx spl.src ≠ idx h.base.second)
    (hCleanDst₁ : idx spl.dst ≠ idx h.base.first) (hCleanDst₂ : idx spl.dst ≠ idx h.base.second)
    {clock : SolanaM UInt64} {slot : UInt64} {w post : SvmState}
    (time : TxExecState (fun _ => False) clock st slot w)
    (hHand : w.cpiHandler = token2022CpiHandler) (hCaller : w.callerProgramId = pubkeyToBytes pid)
    (hPriv : w.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (hSpLo : spl.auth.minStack ≤ w.stackSp.toNat) (hSpHi : w.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAbsent : CoversAbsentWritable b [idx spl.src, idx spl.dst, idx h.base.first, idx h.base.second])
    (hLive₁ : (b.acct (idx h.base.first)).lamports ≠ 0)
    (hLive₂ : (b.acct (idx h.base.second)).lamports ≠ 0)
    (hLive : ∀ key, metaIsWritable ms key = true → ∀ a, c.accts key = some a → a.lamports ≠ 0)
    (hSrcLam : post.readU64 (b.slotPtr (idx spl.src).val + ABI.accLamportsOffset) ≠ 0)
    (hDstLam : post.readU64 (b.slotPtr (idx spl.dst).val + ABI.accLamportsOffset) ≠ 0)
    (hOk : h.run clock (Query.slotCursor b idx) st = .ok () post) :
    (h.guard slot).eval (Query.inputs c ms sg ix pid idx) = .ok () ∧
    h.base.SplPostSpecSlots spl b idx slot w post :=
  h.backward_spl2022_ok_slots spl allowKyc hEff safe bound b idx
    (token2022CpiHandler_satisfies_cpiPolicyAgaveToken2022 pid) hMem hNd hNeSD hTok
    hCleanSrc₁ hCleanSrc₂ hCleanDst₁ hCleanDst₂ time hHand hCaller hPriv hSpLo hSpHi
    hAbsent hLive₁ hLive₂ hLive hSrcLam hDstLam hOk

/-- Prefix-entry specialization (`Fin n`) of `backward_spl2022_ok_token2022CpiHandler`: unpacks
    `parsePrefixStrict` and yields BOTH `(h.guard slot).eval x = .ok ()` AND `SplPostSpecSlots`. -/
theorem backward_spl2022_ok_token2022CpiHandler_prefix {n : Nat}
    (h : VerifiedCpiClockHandler (Fin n) len α β) (spl : SplTransferCall (Fin n) α β)
    (allowKyc : Bool) (hEff : h.base.effect = .splTransfer2022 spl allowKyc)
    (safe : h.base.toCpiUpdate2.Safe) (bound : h.Bounded)
    (b : TxSlotBundle c ms sg ix pid ms.length)
    {st : SvmState} (hMem : st.mem = b.sPre.mem) (dupErr : UInt64)
    (hLen : n ≤ ms.length) (hNd : ∀ j : Fin n, b.nonDup (prefixIndex n hLen j) = true)
    (hNeSD : prefixIndex n hLen spl.src ≠ prefixIndex n hLen spl.dst)
    (hTok : b.key (prefixIndex n hLen spl.tokProg) = splTokenProgId ∨
            b.key (prefixIndex n hLen spl.tokProg) = splToken2022ProgId)
    (hCleanSrc₁ : prefixIndex n hLen spl.src ≠ prefixIndex n hLen h.base.first)
    (hCleanSrc₂ : prefixIndex n hLen spl.src ≠ prefixIndex n hLen h.base.second)
    (hCleanDst₁ : prefixIndex n hLen spl.dst ≠ prefixIndex n hLen h.base.first)
    (hCleanDst₂ : prefixIndex n hLen spl.dst ≠ prefixIndex n hLen h.base.second)
    {clock : SolanaM UInt64} {slot : UInt64} {w post : SvmState}
    (time : TxExecState (fun _ => False) clock st slot w)
    (hHand : w.cpiHandler = token2022CpiHandler) (hCaller : w.callerProgramId = pubkeyToBytes pid)
    (hPriv : w.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (hSpLo : spl.auth.minStack ≤ w.stackSp.toNat) (hSpHi : w.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAbsent : CoversAbsentWritable b [prefixIndex n hLen spl.src, prefixIndex n hLen spl.dst,
      prefixIndex n hLen h.base.first, prefixIndex n hLen h.base.second])
    (hLive₁ : (b.acct (prefixIndex n hLen h.base.first)).lamports ≠ 0)
    (hLive₂ : (b.acct (prefixIndex n hLen h.base.second)).lamports ≠ 0)
    (hLive : ∀ key, metaIsWritable ms key = true → ∀ a, c.accts key = some a → a.lamports ≠ 0)
    (hSrcLam : post.readU64 (b.slotPtr (prefixIndex n hLen spl.src).val + ABI.accLamportsOffset) ≠ 0)
    (hDstLam : post.readU64 (b.slotPtr (prefixIndex n hLen spl.dst).val + ABI.accLamportsOffset) ≠ 0)
    (hOk : h.entry clock dupErr ACC_MEM_LO st = .ok () post) :
    (h.guard slot).eval (Query.inputs c ms sg ix pid (prefixIndex n hLen)) = .ok () ∧
    h.base.SplPostSpecSlots spl b (prefixIndex n hLen) slot w post := by
  unfold entry at hOk
  simp only [Bind.bind, SolanaM.bind, parsePrefixStrict_valid_mem n dupErr b hLen hNd hMem] at hOk
  exact h.backward_spl2022_ok_token2022CpiHandler spl allowKyc hEff safe bound b
    (prefixIndex n hLen) hMem hNd hNeSD hTok hCleanSrc₁ hCleanSrc₂ hCleanDst₁ hCleanDst₂
    time hHand hCaller hPriv hSpLo hSpHi hAbsent hLive₁ hLive₂ hLive hSrcLam hDstLam hOk

end SlotLift

end VerifiedCpiClockHandler

/-- Dot-notation combinator attaching a clock-aware pre-read guard (`curSlot → Query ... Unit`)
    to any `VerifiedCpiEffectHandler` (Issue #128 Item #15, e.g. `rSlot == curSlot`). -/
@[inline] def _root_.LeanSVM.Verify.DslCpiEffect.VerifiedCpiEffectHandler.withPreReadClock
    {ι α β : Type} {len : UInt64}
    (h : VerifiedCpiEffectHandler ι len α β) (guard : UInt64 → Query ι len.toNat Unit) :
    VerifiedCpiClockHandler ι len α β :=
  ⟨h, guard⟩

end LeanSVM.Verify.DslCpiEffectExt
