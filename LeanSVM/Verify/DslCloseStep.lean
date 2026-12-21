import LeanSVM.Verify.DslCloseSilent
import LeanSVM.Verify.DslTrailAndMatcher

/-!
# LeanSVM.Verify.DslCloseStep

Declarative close-with-aliased-destination and close-as-a-step primitives (`lean-svm#141`,
`#128 #35 / #10` gap): `DestRole`, `closeTo` / `Writes.closeTo` / `closeToAfter`,
`VerifiedCloseDupHandler`, and dup-resilient `commitTx` reaping/conservation theorems.
-/
set_option autoImplicit false
namespace LeanSVM.Verify.DslCloseStep
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslCloseSilent LeanSVM.Verify.DslTrailAndMatcher
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward TxCommitFrame
/-! ### 1. Destination Role (`DestRole`) & Dup-Role Bridge -/
/-- Role of the lamport-receiving destination: distinct non-dup slot or dup of an earlier slot. -/
inductive DestRole (ι : Type) where | distinct | dupOf (i : ι) deriving DecidableEq, Repr
/-- Map `(dest, role)` to a `Fin n → DupRole` table for `parsePrefixWithDup`. -/
def DestRole.toDupRoles {n : Nat} (dest : Fin n) (role : DestRole (Fin n)) : Fin n → DupRole :=
  fun j => if j = dest then match role with | .distinct => .distinct | .dupOf prev => .dupOf prev.val
    else .distinct
theorem DestRole.toDupRoles_wellFormed {n : Nat} (dest : Fin n) (role : DestRole (Fin n))
    (hOrd : match role with | .distinct => True | .dupOf prev => prev.val < dest.val) :
    DupRole.WellFormed (role.toDupRoles dest) := by
  intro j
  unfold DestRole.toDupRoles
  by_cases hjd : j = dest
  · subst hjd
    simp only [↓reduceIte]
    cases role with
    | distinct => trivial
    | dupOf prev =>
      refine ⟨hOrd, ?_⟩
      have hNe : (⟨prev.val, Nat.lt_trans hOrd j.isLt⟩ : Fin n) ≠ j := by
        intro hEq
        have hV := congrArg Fin.val hEq
        dsimp at hV
        omega
      simp [hNe]
  · simp [hjd]
/-! ### 2. `closeTo` / `Writes.closeTo` Step (Usable in `after` / `fields₂`) -/
/-- Atomic silent close step on `(target, dest)` with 4B `tombstone` (0B stack, 0B heap, 0 logs). -/
@[inline] def closeTo {ι : Type} (target dest : ι) (tombstone : UInt32)
    (err : UInt64 := Err.invalidAccountData) (cur : Query.Cursor ι) : SolanaM Unit := do
  let tv := cur.slot target
  let dv := cur.slot dest
  let same ← pubkeyEq (AccountView.keyPtr tv) (AccountView.keyPtr dv)
  SolanaM.require (!same) err
  let sz ← AccountView.dataLen tv
  SolanaM.require (sz >= 4) err
  let lam ← AccountView.lamports tv
  let dstLam ← AccountView.lamports dv
  let total ← checkedAdd64 dstLam lam
  storeU32 (AccountView.dataPtr tv) 0 tombstone
  AccountView.setLamports dv total
  AccountView.setLamports tv 0
/-- Issue `#141` alias `Writes.closeTo` for declarative `after` steps. -/
@[inline] abbrev _root_.LeanSVM.Writes.closeTo {ι : Type} (target dest : ι) (tombstone : UInt32)
    (err : UInt64 := Err.invalidAccountData) (cur : Query.Cursor ι) : SolanaM Unit :=
  LeanSVM.Verify.DslCloseStep.closeTo target dest tombstone err cur
/-- Conditional `closeTo` formatted for `CpiUpdate2.after` / `VerifiedCpiHandler2.after`. -/
@[inline] def closeToAfter {ι α β : Type} (cond : α → UInt64 → β → Bool)
    (target dest : ι) (tombstone : UInt32) (err : UInt64 := Err.invalidAccountData) :
    α → UInt64 → β → Query.Cursor ι → SolanaM Unit :=
  fun a slot b cur => if cond a slot b then closeTo target dest tombstone err cur else Pure.pure ()

/-- Pure post-state produced by `closeTo` on memory when its guards pass. -/
def closeToState (s : SvmState) (tv dv : AccountView) (tombstone : UInt32)
    (total : UInt64) : SvmState :=
  ((s.writeU32 (AccountView.dataPtr tv) tombstone).writeU64
    (dv + ABI.accLamportsOffset) total).writeU64 (tv + ABI.accLamportsOffset) 0
/-- Pure semantic guard predicate for `closeTo` succeeding on `(tv, dv)` in state `s`. -/
def closeToEnabled (s : SvmState) (tv dv : AccountView) : Prop :=
  readPubkey s (AccountView.keyPtr tv) ≠ readPubkey s (AccountView.keyPtr dv) ∧
  4 ≤ (s.readU64 (tv + ABI.accDataLenOffset)).toNat ∧
  (s.readU64 (dv + ABI.accLamportsOffset)).toNat +
    (s.readU64 (tv + ABI.accLamportsOffset)).toNat < 2 ^ 64
/-- Disjointness and no-wrap geometry between `target` data[0..4], `target` lamports, and `dest` lamports. -/
structure CloseToGeom (tv dv : AccountView) : Prop where
  dataNoWrap : (AccountView.dataPtr tv).toNat + 4 ≤ 2 ^ 64
  dstNoWrap  : (dv + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64
  tgtNoWrap  : (tv + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64
  dataDisjDst : (AccountView.dataPtr tv).toNat + 4 ≤ (dv + ABI.accLamportsOffset).toNat ∨
    (dv + ABI.accLamportsOffset).toNat + 8 ≤ (AccountView.dataPtr tv).toNat
  dataDisjTgt : (AccountView.dataPtr tv).toNat + 4 ≤ (tv + ABI.accLamportsOffset).toNat ∨
    (tv + ABI.accLamportsOffset).toNat + 8 ≤ (AccountView.dataPtr tv).toNat
  dstDisjTgt  : (dv + ABI.accLamportsOffset).toNat + 8 ≤ (tv + ABI.accLamportsOffset).toNat ∨
    (tv + ABI.accLamportsOffset).toNat + 8 ≤ (dv + ABI.accLamportsOffset).toNat
private theorem step_bind {α β : Type} {m : SolanaM α} {k : α → SolanaM β} {s s' : SvmState} {a : α}
    (h : m s = .ok a s') : (m >>= k) s = k a s' := by
  simp [Bind.bind, SolanaM.bind, h]

/-- Exact execution theorem for `closeTo` (both success and failure paths). -/
theorem closeTo_exec {ι : Type} (target dest : ι) (tombstone : UInt32) (err : UInt64)
    (cur : Query.Cursor ι) (s : SvmState) :
    let tv := cur.slot target
    let dv := cur.slot dest
    let lam := s.readU64 (tv + ABI.accLamportsOffset)
    let dstLam := s.readU64 (dv + ABI.accLamportsOffset)
    let sz := s.readU64 (tv + ABI.accDataLenOffset)
    let kT := readPubkey s (AccountView.keyPtr tv)
    let kD := readPubkey s (AccountView.keyPtr dv)
    closeTo target dest tombstone err cur s =
      if kT = kD then .err err s
      else if sz.toNat < 4 then .err err s
      else if dstLam.toNat + lam.toNat < 2 ^ 64 then
        .ok () (closeToState s tv dv tombstone (dstLam + lam))
      else .err Err.arithmeticOverflow s := by
  intro tv dv lam dstLam sz kT kD
  unfold closeTo
  have hPk : pubkeyEq (AccountView.keyPtr tv) (AccountView.keyPtr dv) s =
      .ok (decide (kT = kD)) s := (pubkeyEq_ok_iff ..).mpr ⟨rfl, rfl⟩
  rw [step_bind hPk]
  by_cases hSame : kT = kD
  · simp only [hSame, decide_true, Bool.not_true, ↓reduceIte]
    rfl
  · have hNeB : (!decide (kT = kD)) = true := by simp [hSame]
    have hReq1 : SolanaM.require (!decide (kT = kD)) err s = .ok () s := by
      simp [SolanaM.require, hNeB, SolanaM.pure]
    rw [step_bind hReq1]
    have hSz : AccountView.dataLen tv s = .ok sz s := rfl
    rw [step_bind hSz]
    have hGe4 : decide (sz ≥ 4) = true ↔ ¬ sz.toNat < 4 := by
      rw [decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le]
      have : (4 : UInt64).toNat = 4 := rfl
      omega
    by_cases hLt4 : sz.toNat < 4
    · have hGeF : decide (sz ≥ 4) = false := by
        cases h : decide (sz ≥ 4)
        · rfl
        · exact absurd hLt4 (hGe4.mp h)
      simp only [hSame, ↓reduceIte, hLt4, SolanaM.require, hGeF]
      rfl
    · have hGeT : decide (sz ≥ 4) = true := hGe4.mpr hLt4
      have hReq2 : SolanaM.require (sz ≥ 4) err s = .ok () s := by
        simp [SolanaM.require, hGeT, SolanaM.pure]
      rw [step_bind hReq2]
      have hLam : AccountView.lamports tv s = .ok lam s := rfl
      have hDst : AccountView.lamports dv s = .ok dstLam s := rfl
      rw [step_bind hLam, step_bind hDst]
      by_cases hAdd : dstLam.toNat + lam.toNat < 2 ^ 64
      · have hChk : checkedAdd64 dstLam lam s = .ok (dstLam + lam) s := by
          unfold checkedAdd64
          simp [SolanaM.require, u64_add_ge_self_iff, hAdd, Bind.bind, SolanaM.bind,
            Pure.pure, SolanaM.pure]
        rw [step_bind hChk]
        have hSt32 : storeU32 (AccountView.dataPtr tv) 0 tombstone s =
            .ok () (s.writeU32 (AccountView.dataPtr tv) tombstone) := by
          unfold storeU32 rawStoreU32
          rw [u64_add_0]
        have hSetD : AccountView.setLamports dv (dstLam + lam)
            (s.writeU32 (AccountView.dataPtr tv) tombstone) =
            .ok () ((s.writeU32 (AccountView.dataPtr tv) tombstone).writeU64
              (dv + ABI.accLamportsOffset) (dstLam + lam)) := rfl
        rw [step_bind hSt32, step_bind hSetD]
        simp only [hSame, ↓reduceIte, hLt4, hAdd]
        rfl
      · have hChk : checkedAdd64 dstLam lam s = .err Err.arithmeticOverflow s := by
          unfold checkedAdd64
          simp [SolanaM.require, u64_add_ge_self_iff, hAdd, Bind.bind, SolanaM.bind, SolanaM.fail]
        simp only [hSame, ↓reduceIte, hLt4, hAdd, Bind.bind, SolanaM.bind, hChk]
/-- Exact bidirectional (`iff`) soundness and completeness of `closeTo`. -/
theorem closeTo_ok_iff {ι : Type} (target dest : ι) (tombstone : UInt32) (err : UInt64)
    (cur : Query.Cursor ι) (s s' : SvmState) :
    let tv := cur.slot target
    let dv := cur.slot dest
    let lam := s.readU64 (tv + ABI.accLamportsOffset)
    let dstLam := s.readU64 (dv + ABI.accLamportsOffset)
    closeTo target dest tombstone err cur s = .ok () s' ↔
      closeToEnabled s tv dv ∧ s' = closeToState s tv dv tombstone (dstLam + lam) := by
  intro tv dv lam dstLam
  have hExec := closeTo_exec target dest tombstone err cur s
  dsimp only at hExec
  rw [hExec]
  change (if readPubkey s tv.keyPtr = readPubkey s dv.keyPtr then SvmStep.err err s
      else if (s.readU64 (tv + ABI.accDataLenOffset)).toNat < 4 then SvmStep.err err s
      else if dstLam.toNat + lam.toNat < 2 ^ 64 then
        SvmStep.ok () (closeToState s tv dv tombstone (dstLam + lam))
      else SvmStep.err Err.arithmeticOverflow s) = SvmStep.ok () s' ↔
    closeToEnabled s tv dv ∧ s' = closeToState s tv dv tombstone (dstLam + lam)
  unfold closeToEnabled
  by_cases hSame : readPubkey s (AccountView.keyPtr tv) = readPubkey s (AccountView.keyPtr dv)
  · simp only [hSame, ↓reduceIte, reduceCtorEq, false_iff, not_and]
    intro hEn _
    exact hEn.1 rfl
  · by_cases hLt4 : (s.readU64 (tv + ABI.accDataLenOffset)).toNat < 4
    · simp only [hSame, ↓reduceIte, hLt4, reduceCtorEq, false_iff, not_and]
      intro hEn _
      have := hEn.2.1
      omega
    · by_cases hAdd : dstLam.toNat + lam.toNat < 2 ^ 64
      · simp only [hSame, ↓reduceIte, hLt4, hAdd, SvmStep.ok.injEq, true_and]
        exact ⟨fun h => ⟨⟨hSame, by omega, hAdd⟩, h.symm⟩, fun h => h.2.symm⟩
      · simp only [hSame, ↓reduceIte, hLt4, hAdd, reduceCtorEq, false_iff, not_and]
        intro hEn _
        exact absurd hEn.2.2 hAdd

/-- Exact post-state effect and memory/meta frame of `closeTo`:
    1. `tombstone` is written at offset 0 of `target.data`,
    2. `dest.lamports' = dstLam + lam` (with exact Nat conservation `= dstLam.toNat + lam.toNat`),
    3. `target.lamports' = 0`,
    4. every byte outside `target.data[0..4]`, `dest.lamports`, and `target.lamports` is preserved,
    5. `stackSp`, `logs`, `slot`, `unixTimestamp`, `epoch`, `cpiTrace`, `callerProgramId`, and
       `cpiHandler` are all preserved unchanged. -/
theorem closeTo_effect {ι : Type} {target dest : ι} {tombstone : UInt32} {err : UInt64}
    {cur : Query.Cursor ι} {s s' : SvmState}
    (hGeom : CloseToGeom (cur.slot target) (cur.slot dest))
    (hOk : closeTo target dest tombstone err cur s = .ok () s') :
    let tv := cur.slot target
    let dv := cur.slot dest
    let lam := s.readU64 (tv + ABI.accLamportsOffset)
    let dstLam := s.readU64 (dv + ABI.accLamportsOffset)
    readPubkey s (AccountView.keyPtr tv) ≠ readPubkey s (AccountView.keyPtr dv) ∧
    4 ≤ (s.readU64 (tv + ABI.accDataLenOffset)).toNat ∧
    dstLam.toNat + lam.toNat < 2 ^ 64 ∧
    s'.readU32 (AccountView.dataPtr tv) = tombstone ∧
    s'.readU64 (dv + ABI.accLamportsOffset) = dstLam + lam ∧
    (s'.readU64 (dv + ABI.accLamportsOffset)).toNat = dstLam.toNat + lam.toNat ∧
    s'.readU64 (tv + ABI.accLamportsOffset) = 0 ∧
    (∀ a : UInt64,
      ¬ inSpan (AccountView.dataPtr tv) 4 a →
      ¬ inSpan (dv + ABI.accLamportsOffset) 8 a →
      ¬ inSpan (tv + ABI.accLamportsOffset) 8 a →
      s'.mem a = s.mem a) ∧
    s'.stackSp = s.stackSp ∧ s'.logs = s.logs ∧
    s'.slot = s.slot ∧ s'.unixTimestamp = s.unixTimestamp ∧ s'.epoch = s.epoch ∧
    s'.cpiTrace = s.cpiTrace ∧ s'.callerProgramId = s.callerProgramId ∧
    s'.cpiHandler = s.cpiHandler := by
  intro tv dv lam dstLam
  have hG : CloseToGeom tv dv := hGeom
  obtain ⟨⟨hNe, hGe4, hAdd⟩, rfl⟩ := (closeTo_ok_iff target dest tombstone err cur s s').mp hOk
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h4 : (4 : UInt64).toNat = 4 := rfl
  have hTomb : (closeToState s tv dv tombstone (dstLam + lam)).readU32 (AccountView.dataPtr tv) =
      tombstone := by
    have hEqMem : ∀ a : UInt64, inSpan (AccountView.dataPtr tv) 4 a →
        (((s.writeU32 (AccountView.dataPtr tv) tombstone).writeU64
          (dv + ABI.accLamportsOffset) (dstLam + lam)).writeU64
          (tv + ABI.accLamportsOffset) 0).mem a =
        (s.writeU32 (AccountView.dataPtr tv) tombstone).mem a := fun a ha => by
      unfold inSpan at ha
      rw [h4] at ha
      rw [mem_writeU64_outside_span _ _ a _ hG.tgtNoWrap (fun hIn => by
        unfold inSpan at hIn
        rw [h8] at hIn
        have := hG.dataDisjTgt
        omega)]
      rw [mem_writeU64_outside_span _ _ a _ hG.dstNoWrap (fun hIn => by
        unfold inSpan at hIn
        rw [h8] at hIn
        have := hG.dataDisjDst
        omega)]
    have hR : (closeToState s tv dv tombstone (dstLam + lam)).readU32 (AccountView.dataPtr tv) =
        (s.writeU32 (AccountView.dataPtr tv) tombstone).readU32 (AccountView.dataPtr tv) := by
      have hIn : ∀ k : Nat, k < 4 → inSpan (AccountView.dataPtr tv) 4
          (AccountView.dataPtr tv + UInt64.ofNat k) := fun k hk => by
        unfold inSpan
        have hK : (UInt64.ofNat k).toNat = k := by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        have hNW : (AccountView.dataPtr tv).toNat + (UInt64.ofNat k).toNat < 2 ^ 64 := by
          have := hG.dataNoWrap
          omega
        rw [u64_add_toNat_noWrap hNW, hK, h4]
        omega
      have hb0 := hEqMem (AccountView.dataPtr tv) (by
        have := hIn 0 (by omega)
        rwa [show (UInt64.ofNat 0) = 0 from rfl, u64_add_0] at this)
      have hb1 := hEqMem (AccountView.dataPtr tv + 1) (hIn 1 (by omega))
      have hb2 := hEqMem (AccountView.dataPtr tv + 2) (hIn 2 (by omega))
      have hb3 := hEqMem (AccountView.dataPtr tv + 3) (hIn 3 (by omega))
      unfold SvmState.readU32 closeToState
      rw [hb0, hb1, hb2, hb3]
    rw [hR, readU32_writeU32_same]
  have hDstRead : (closeToState s tv dv tombstone (dstLam + lam)).readU64
      (dv + ABI.accLamportsOffset) = dstLam + lam := by
    unfold closeToState
    refine (readU64_eq_of_memEqRange hG.dstNoWrap fun a ha => ?_).trans
      (readU64_writeU64_same' (s.writeU32 (AccountView.dataPtr tv) tombstone)
        (dv + ABI.accLamportsOffset) (dstLam + lam))
    exact mem_writeU64_outside_span _ _ a _ hG.tgtNoWrap (fun hIn => by
      unfold inSpan at ha hIn
      rw [h8] at ha hIn
      have := hG.dstDisjTgt
      omega)
  have hTgtRead : (closeToState s tv dv tombstone (dstLam + lam)).readU64
      (tv + ABI.accLamportsOffset) = 0 := by
    unfold closeToState
    exact readU64_writeU64_same' _ _ _
  have hFrame : ∀ a : UInt64,
      ¬ inSpan (AccountView.dataPtr tv) 4 a →
      ¬ inSpan (dv + ABI.accLamportsOffset) 8 a →
      ¬ inSpan (tv + ABI.accLamportsOffset) 8 a →
      (closeToState s tv dv tombstone (dstLam + lam)).mem a = s.mem a := fun a h1 h2 h3 => by
    unfold closeToState
    rw [mem_writeU64_outside_span _ _ a _ hG.tgtNoWrap h3,
      mem_writeU64_outside_span _ _ a _ hG.dstNoWrap h2,
      mem_writeU32_outside _ _ a _ hG.dataNoWrap h1]
  refine ⟨hNe, hGe4, hAdd, hTomb, hDstRead, ?_, hTgtRead, hFrame, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [hDstRead, u64_add_toNat_noWrap hAdd]

/-- Exact execution of `closeToAfter`: runs `closeTo` when `cond` holds, otherwise no-op. -/
theorem closeToAfter_ok_iff {ι α β : Type} (cond : α → UInt64 → β → Bool)
    (target dest : ι) (tombstone : UInt32) (err : UInt64)
    (a : α) (slot : UInt64) (b : β) (cur : Query.Cursor ι) (s s' : SvmState) :
    let tv := cur.slot target
    let dv := cur.slot dest
    let lam := s.readU64 (tv + ABI.accLamportsOffset)
    let dstLam := s.readU64 (dv + ABI.accLamportsOffset)
    closeToAfter cond target dest tombstone err a slot b cur s = .ok () s' ↔
      (cond a slot b = true ∧ closeToEnabled s tv dv ∧
        s' = closeToState s tv dv tombstone (dstLam + lam)) ∨
      (cond a slot b = false ∧ s' = s) := by
  intro tv dv lam dstLam
  unfold closeToAfter
  cases hC : cond a slot b with
  | false =>
    simp [Pure.pure, SolanaM.pure, eq_comm]
  | true =>
    simp only [↓reduceIte, true_and, Bool.true_eq_false, false_and, or_false]
    exact closeTo_ok_iff target dest tombstone err cur s s'

/-! ### 3. Dup-Aware Silent Close Handler (`VerifiedCloseDupHandler`) -/
/-- Silent account-close handler where `dest` may be `.distinct` or `.dupOf owner` (0 logs). -/
structure VerifiedCloseDupHandler (ι : Type) (len : UInt64) (α β : Type) where
  target    : ι
  dest      : ι
  destRole  : DestRole ι := .distinct
  tombstone : Option UInt32 := none
  specs     : List (ι × AccountSpec ι)
  distinct  : List (ι × ι) := []
  errAlias  : UInt64 := Err.invalidAccountData
  read      : Query ι len.toNat α
  compute   : α → UInt64 → Query.Scalar β
  fields    : α → UInt64 → β → LeanSVM.Writes
namespace VerifiedCloseDupHandler
variable {ι α β : Type} {len : UInt64} (h : VerifiedCloseDupHandler ι len α β)
/-- Execute the dup-aware silent close handler (enforces `target ≠ dest`, ZERO log syscalls). -/
@[inline] def run (clock : SolanaM UInt64) (p : Query.Cursor ι) : SolanaM Unit := do
  SolanaM.require (p.ix.len >= len) Err.invalidInstructionData
  let tv := p.slot h.target
  let dv := p.slot h.dest
  let same ← pubkeyEq (AccountView.keyPtr tv) (AccountView.keyPtr dv)
  SolanaM.require (!same) h.errAlias
  let a ← (guardedRead h.specs h.errAlias h.distinct h.read).run p
  let slot ← clock
  let b ← (h.compute a slot).run
  let lam ← AccountView.lamports tv
  let dstLam ← AccountView.lamports dv
  let total ← checkedAdd64 dstLam lam
  (h.fields a slot b).emit (AccountView.dataPtr tv) do
    match h.tombstone with
    | some tomb =>
      let sz ← AccountView.dataLen tv
      SolanaM.require (sz >= 4) h.errAlias
      storeU32 (AccountView.dataPtr tv) 0 tomb
      VerifiedCloseHandlerSilent.tailSilent tv dv total
    | none =>
      VerifiedCloseHandlerSilent.tailSilent tv dv total

@[inline] def runNoClock (p : Query.Cursor ι) : SolanaM Unit := h.run noClock p
/-- Entrypoint parsing `n` slots via `parsePrefixWithDup` so `dest` may alias `owner`. -/
@[inline] def entryWithDup {n : Nat} (h : VerifiedCloseDupHandler (Fin n) len α β)
    (clock : SolanaM UInt64) (dupErr : UInt64 := Err.invalidAccountData)
    (input : Ptr) : SolanaM Unit := do
  let (accs, _, _, ix, pid) ← parsePrefixWithDup n (h.destRole.toDupRoles h.dest) input dupErr
  h.run clock ⟨accs, ix, pid⟩
@[inline] def entryWithDupNoClock {n : Nat} (h : VerifiedCloseDupHandler (Fin n) len α β)
    (dupErr : UInt64 := Err.invalidAccountData) (input : Ptr) : SolanaM Unit :=
  h.entryWithDup noClock dupErr input
/-- Pure evaluation matching `run`. -/
def eval (x : Query.Inputs ι) (slot : UInt64) : Except UInt64 Contract.Words :=
  if x.ix.size < len.toNat then .error Err.invalidInstructionData
  else if x.key h.target = x.key h.dest then .error h.errAlias
  else match (guardedRead h.specs h.errAlias h.distinct h.read).eval x with
  | .error e => .error e
  | .ok a =>
    match (h.compute a slot).eval with
    | .error e => .error e
    | .ok b =>
      if (x.acct h.dest).lamports.toNat + (x.acct h.target).lamports.toNat < 2 ^ 64 then
        match h.tombstone with
        | some _ =>
          if (x.acct h.target).data.size < 4 then .error h.errAlias
          else .ok (h.fields a slot b).words
        | none => .ok (h.fields a slot b).words
      else .error Err.arithmeticOverflow

def Bounded : Prop :=
  ∀ x : Query.Inputs ι, len.toNat ≤ x.ix.size →
    (guardedRead h.specs h.errAlias h.distinct h.read).bounded x

/-- Exact execution post-state for `VerifiedCloseDupHandler.run` (zero log syscalls). -/
def PerformsDup (out : SvmStep Unit) (w : SvmState) (tv dv : AccountView)
    (lam dstLam : UInt64) : Except UInt64 Contract.Words → Prop
  | .error e => ∃ t, out = .err e t
  | .ok fields =>
    let base := Contract.writeWords (AccountView.dataPtr tv) w fields
    let afterTomb := match h.tombstone with
      | some tomb => base.writeU32 (AccountView.dataPtr tv) tomb
      | none => base
    out = .ok () ((afterTomb.writeU64 (dv + ABI.accLamportsOffset) (dstLam + lam)).writeU64
      (tv + ABI.accLamportsOffset) 0)

theorem performs_dup (bound : h.Bounded) {x : Query.Inputs ι} {p : Query.Cursor ι}
    {s w : SvmState} {clock : SolanaM UInt64} {slot : UInt64}
    (packet : p.ix.len.toNat = x.ix.size)
    (reads : len.toNat ≤ x.ix.size → Query.Decodes len.toNat x p s)
    (time : clock s = .ok slot w)
    (lamT : AccountView.lamports (p.slot h.target) w = .ok (x.acct h.target).lamports w)
    (lamD : AccountView.lamports (p.slot h.dest) w = .ok (x.acct h.dest).lamports w)
    (szT : ∀ fs,
      let base := Contract.writeWords (AccountView.dataPtr (p.slot h.target)) w fs
      AccountView.dataLen (p.slot h.target) base = .ok (UInt64.ofNat (x.acct h.target).data.size) base)
    (hSzLt : (x.acct h.target).data.size < 2 ^ 64) :
    h.PerformsDup (h.run clock p s) w (p.slot h.target) (p.slot h.dest)
      (x.acct h.target).lamports (x.acct h.dest).lamports (h.eval x slot) := by
  have enough : decide (p.ix.len ≥ len) = true ↔ len.toNat ≤ x.ix.size := by
    rw [decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le, packet]
  unfold run eval
  dsimp only
  by_cases hIx : len.toNat ≤ x.ix.size
  · have hDec := reads hIx
    have hKT : readPubkey s (AccountView.keyPtr (p.slot h.target)) = x.key h.target :=
      hDec.key (.account h.target) trivial
    have hKD : readPubkey s (AccountView.keyPtr (p.slot h.dest)) = x.key h.dest :=
      hDec.key (.account h.dest) trivial
    have hPk : pubkeyEq (AccountView.keyPtr (p.slot h.target))
        (AccountView.keyPtr (p.slot h.dest)) s =
        .ok (decide (x.key h.target = x.key h.dest)) s :=
      (pubkeyEq_ok_iff ..).mpr ⟨by rw [hKT, hKD], rfl⟩
    have hReqIx : SolanaM.require (p.ix.len ≥ len) Err.invalidInstructionData s = .ok () s := by
      simp [SolanaM.require, enough.mpr hIx, SolanaM.pure]
    rw [step_bind hReqIx, step_bind hPk]
    simp only [Nat.not_lt.mpr hIx, ↓reduceIte]
    by_cases hSame : x.key h.target = x.key h.dest
    · simp only [hSame, decide_true, Bool.not_true, ↓reduceIte, PerformsDup]
      exact ⟨s, rfl⟩
    · have hNeB : (!decide (x.key h.target = x.key h.dest)) = true := by simp [hSame]
      have hReqNe : SolanaM.require (!decide (x.key h.target = x.key h.dest)) h.errAlias s =
          .ok () s := by simp [SolanaM.require, hNeB, SolanaM.pure]
      rw [step_bind hReqNe]
      have hGrValid := (guardedRead h.specs h.errAlias h.distinct h.read).valid hDec (bound x hIx)
      simp only [hSame, ↓reduceIte, Bind.bind, SolanaM.bind, hGrValid]
      cases hq : (guardedRead h.specs h.errAlias h.distinct h.read).eval x with
      | error => exact ⟨s, rfl⟩
      | ok a =>
        simp only [Query.result, time, Query.Scalar.valid]
        cases hc : (h.compute a slot).eval with
        | error => exact ⟨w, rfl⟩
        | ok b =>
          simp only [lamT, lamD]
          by_cases nw : (x.acct h.dest).lamports.toNat + (x.acct h.target).lamports.toNat < 2 ^ 64
          · have hChk : checkedAdd64 (x.acct h.dest).lamports (x.acct h.target).lamports w =
                .ok ((x.acct h.dest).lamports + (x.acct h.target).lamports) w := by
              unfold checkedAdd64
              simp [SolanaM.require, u64_add_ge_self_iff, nw, Bind.bind, SolanaM.bind,
                Pure.pure, SolanaM.pure]
            simp only [nw, ↓reduceIte, hChk]
            rw [(h.fields a slot b).valid (AccountView.dataPtr (p.slot h.target))]
            have hFold : ∀ (k : SolanaM Unit),
                wordStores (AccountView.dataPtr (p.slot h.target)) (h.fields a slot b).words k w =
                k (Contract.writeWords (AccountView.dataPtr (p.slot h.target)) w (h.fields a slot b).words) := by
              intro k
              have hGen : ∀ (fs : Contract.Words) (st : SvmState),
                  wordStores (AccountView.dataPtr (p.slot h.target)) fs k st =
                  k (Contract.writeWords (AccountView.dataPtr (p.slot h.target)) st fs) := by
                intro fs
                induction fs with
                | nil =>
                  intro st
                  rfl
                | cons fw rest ih =>
                  intro st
                  unfold wordStores Contract.writeWords
                  have hSt : storeU64 (AccountView.dataPtr (p.slot h.target)) fw.1 fw.2 st =
                      .ok () (st.writeU64 (AccountView.dataPtr (p.slot h.target) + fw.1) fw.2) := rfl
                  rw [step_bind hSt]
                  exact ih _
              exact hGen _ w
            rw [hFold]
            cases hT : h.tombstone with
            | none =>
              simp only [PerformsDup, hT]
              rfl
            | some tomb =>
              have hSzBase := szT (h.fields a slot b).words
              simp only [SolanaM.bind, hSzBase]
              have hU64Sz : (UInt64.ofNat (x.acct h.target).data.size).toNat =
                  (x.acct h.target).data.size := by
                rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hSzLt]
              have hGe4 : decide (UInt64.ofNat (x.acct h.target).data.size ≥ 4) = true ↔
                  ¬ (x.acct h.target).data.size < 4 := by
                rw [decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le, hU64Sz]
                have : (4 : UInt64).toNat = 4 := rfl
                omega
              by_cases hLt4 : (x.acct h.target).data.size < 4
              · have hGeF : decide (UInt64.ofNat (x.acct h.target).data.size ≥ 4) = false := by
                  cases hc4 : decide (UInt64.ofNat (x.acct h.target).data.size ≥ 4)
                  · rfl
                  · exact absurd hLt4 (hGe4.mp hc4)
                simp only [hLt4, ↓reduceIte, PerformsDup, SolanaM.require, hGeF]
                exact ⟨_, rfl⟩
              · have hGeT : decide (UInt64.ofNat (x.acct h.target).data.size ≥ 4) = true := hGe4.mpr hLt4
                simp only [hLt4, ↓reduceIte, PerformsDup, hT, SolanaM.require, hGeT,
                  SolanaM.pure, storeU32, rawStoreU32, u64_add_0,
                  VerifiedCloseHandlerSilent.tailSilent, AccountView.setLamports]
                rfl
          · have hChk : checkedAdd64 (x.acct h.dest).lamports (x.acct h.target).lamports w =
                .err Err.arithmeticOverflow w := by
              unfold checkedAdd64
              simp [SolanaM.require, u64_add_ge_self_iff, nw, Bind.bind, SolanaM.bind, SolanaM.fail]
            simp only [nw, ↓reduceIte, hChk, PerformsDup]
            exact ⟨w, rfl⟩
  · simp only [SolanaM.require, mt enough.mp hIx, Nat.lt_of_not_ge hIx, ↓reduceIte, PerformsDup]
    exact ⟨s, rfl⟩

/-- Bidirectional (`iff`) soundness & completeness of `VerifiedCloseDupHandler.run`:
    extracts `target ≠ dest`, spec/read/compute success, u64 no-overflow, and exact post-state! -/
theorem ok_iff (bound : h.Bounded) {x : Query.Inputs ι} {p : Query.Cursor ι}
    {s w s' : SvmState} {clock : SolanaM UInt64} {slot : UInt64}
    (packet : p.ix.len.toNat = x.ix.size)
    (reads : len.toNat ≤ x.ix.size → Query.Decodes len.toNat x p s)
    (time : clock s = .ok slot w)
    (lamT : AccountView.lamports (p.slot h.target) w = .ok (x.acct h.target).lamports w)
    (lamD : AccountView.lamports (p.slot h.dest) w = .ok (x.acct h.dest).lamports w)
    (szT : ∀ fs,
      let base := Contract.writeWords (AccountView.dataPtr (p.slot h.target)) w fs
      AccountView.dataLen (p.slot h.target) base = .ok (UInt64.ofNat (x.acct h.target).data.size) base)
    (hSzLt : (x.acct h.target).data.size < 2 ^ 64) :
    h.run clock p s = .ok () s' ↔
      ∃ fs, h.eval x slot = .ok fs ∧
        let base := Contract.writeWords (AccountView.dataPtr (p.slot h.target)) w fs
        let afterTomb := match h.tombstone with
          | some tomb => base.writeU32 (AccountView.dataPtr (p.slot h.target)) tomb
          | none => base
        s' = ((afterTomb.writeU64 (p.slot h.dest + ABI.accLamportsOffset)
          ((x.acct h.dest).lamports + (x.acct h.target).lamports)).writeU64
          (p.slot h.target + ABI.accLamportsOffset) 0) := by
  have hPerf := h.performs_dup bound packet reads time lamT lamD szT hSzLt
  cases hEv : h.eval x slot with
  | error e =>
    rw [hEv] at hPerf
    obtain ⟨t, hErr⟩ := hPerf
    simp [hErr]
  | ok fs =>
    rw [hEv] at hPerf
    dsimp only [PerformsDup] at hPerf
    rw [hPerf]
    simp [eq_comm]

end VerifiedCloseDupHandler

/-! ### 4. Dup-Resilient `commitTx` Reaping & Conservation Theorems -/

/-- Step-wise lookup lemma for `commitAcctsGo` that works seamlessly even when `allMetas`
    contains duplicate slots (such as `dest = .dupOf owner`). -/
theorem commitAcctsGo_eq_of_no_nonDup_match (allMetas : List TxAccMeta)
    (allSpecs : List SerializedAccSpec) (sPost : SvmState) (k : Pubkey) :
    ∀ (idx : Nat) (ms : List TxAccMeta) (ss : List SerializedAccSpec)
      (acc : Pubkey → Option ChainAcct),
      (∀ (j : Nat) (hjM : j < ms.length) (hjS : j < ss.length),
        (ms[j]'hjM).key = k → metaIsWritable allMetas k = true → (ss[j]'hjS).isDup = true) →
      commitAcctsGo allMetas allSpecs sPost idx ms ss acc k = acc k := by
  intro idx ms
  induction ms generalizing idx with
  | nil =>
    intro ss acc _
    cases ss with
    | nil => rfl
    | cons _ _ => rfl
  | cons m ms' ih =>
    intro ss acc hNo
    cases ss with
    | nil => rfl
    | cons sp ss' =>
      unfold commitAcctsGo
      have hTail : ∀ (j : Nat) (hjM : j < ms'.length) (hjS : j < ss'.length),
          (ms'[j]'hjM).key = k → metaIsWritable allMetas k = true → (ss'[j]'hjS).isDup = true :=
        fun j hjM hjS hK hW => hNo (j + 1) (Nat.succ_lt_succ hjM) (Nat.succ_lt_succ hjS) hK hW
      rw [ih (idx + 1) ss' _ hTail]
      by_cases hMk : m.key = k
      · subst hMk
        by_cases hWr : metaIsWritable allMetas m.key = true
        · have hDup : sp.isDup = true :=
            hNo 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) rfl hWr
          simp [hDup]
        · have hWrF : metaIsWritable allMetas m.key = false := by
            cases h : metaIsWritable allMetas m.key
            · rfl
            · exact absurd h hWr
          simp [hWrF]
      · have hNeEq : k ≠ m.key := Ne.symm hMk
        by_cases hCond : (metaIsWritable allMetas m.key && !sp.isDup) = true
        · simp [hCond, hNeEq]
        · have hCondF : (metaIsWritable allMetas m.key && !sp.isDup) = false := by
            cases h : (metaIsWritable allMetas m.key && !sp.isDup)
            · rfl
            · exact absurd h hCond
          simp [hCondF]
/-- Exact `commitAcctsGo` lookup at the unique non-dup slot `pos` of writable key `k`. -/
theorem commitAcctsGo_unique_nonDup (allMetas : List TxAccMeta) (allSpecs : List SerializedAccSpec)
    (sPost : SvmState) (k : Pubkey) (hWr : metaIsWritable allMetas k = true) :
    ∀ (idx pos : Nat) (ms : List TxAccMeta) (ss : List SerializedAccSpec)
      (acc : Pubkey → Option ChainAcct)
      (hpM : pos < ms.length) (hpS : pos < ss.length),
      (ms[pos]'hpM).key = k →
      (ss[pos]'hpS).isDup = false →
      (∀ (j : Nat) (hjM : j < ms.length) (hjS : j < ss.length),
        pos < j → (ms[j]'hjM).key = k → (ss[j]'hjS).isDup = true) →
      let aPost := readChainAcctFromSlot sPost k (accPtr ACC_MEM_LO allSpecs (idx + pos))
        ((ss[pos]'hpS).isExecutable != 0)
      commitAcctsGo allMetas allSpecs sPost idx ms ss acc k =
        if aPost.lamports == 0 then none else some aPost := by
  intro idx pos ms
  induction ms generalizing idx pos with
  | nil =>
    intro ss acc hpM
    exact absurd hpM (Nat.not_lt_zero _)
  | cons m ms' ih =>
    intro ss acc hpM hpS hKey hNd hLater
    cases ss with
    | nil => exact absurd hpS (Nat.not_lt_zero _)
    | cons sp ss' =>
      cases pos with
      | zero =>
        simp only [List.getElem_cons_zero] at hKey hNd ⊢
        subst hKey
        unfold commitAcctsGo
        have hNoLater : ∀ (j : Nat) (hjM : j < ms'.length) (hjS : j < ss'.length),
            (ms'[j]'hjM).key = m.key → metaIsWritable allMetas m.key = true →
            (ss'[j]'hjS).isDup = true :=
          fun j hjM hjS hK _ => hLater (j + 1) (Nat.succ_lt_succ hjM) (Nat.succ_lt_succ hjS)
            (Nat.zero_lt_succ j) hK
        rw [commitAcctsGo_eq_of_no_nonDup_match allMetas allSpecs sPost m.key (idx + 1) ms' ss' _ hNoLater]
        simp [hWr, hNd]
      | succ p' =>
        simp only [List.getElem_cons_succ] at hKey hNd ⊢
        unfold commitAcctsGo
        have hIdxEq : idx + (p' + 1) = idx + 1 + p' := by omega
        rw [hIdxEq]
        exact ih (idx + 1) p' ss' _ (Nat.lt_of_succ_lt_succ hpM) (Nat.lt_of_succ_lt_succ hpS)
          hKey hNd (fun j hjM hjS hGt hK =>
            hLater (j + 1) (Nat.succ_lt_succ hjM) (Nat.succ_lt_succ hjS) (Nat.succ_lt_succ hGt) hK)
/-- Commit-level reaping: writable non-dup slot `pos` with 0 lamports is reaped to `none`. -/
theorem commitTx_reaped_of_zero_slot (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (sPost : SvmState) (pos : Nat) (k : Pubkey)
    (hpM : pos < metas.length) (hpS : pos < (txAccSpecs c metas signers).length)
    (hWr : metaIsWritable metas k = true) (hKey : (metas[pos]'hpM).key = k)
    (hNd : ((txAccSpecs c metas signers)[pos]'hpS).isDup = false)
    (hLater : ∀ (j : Nat) (hjM : j < metas.length) (hjS : j < (txAccSpecs c metas signers).length),
      pos < j → (metas[j]'hjM).key = k → ((txAccSpecs c metas signers)[j]'hjS).isDup = true)
    (hZero : sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) pos + ABI.accLamportsOffset) = 0) :
    (commitTx c metas signers sPost).accts k = none := by
  unfold commitTx
  dsimp only
  have hU := commitAcctsGo_unique_nonDup metas (txAccSpecs c metas signers) sPost k hWr
    0 pos metas (txAccSpecs c metas signers) c.accts hpM hpS hKey hNd hLater
  dsimp only at hU
  rw [Nat.zero_add] at hU
  rw [hU]
  have hLam : (readChainAcctFromSlot sPost k (accPtr ACC_MEM_LO (txAccSpecs c metas signers) pos)
      (((txAccSpecs c metas signers)[pos]'hpS).isExecutable != 0)).lamports = 0 := hZero
  simp [hLam]
/-- Commit-level live update (distinct `dest` OR `dest = .dupOf owner`): credits `k` ONCE with `lam`. -/
theorem commitTx_live_of_nonzero_slot (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (sPost : SvmState) (pos : Nat) (k : Pubkey) (lam : UInt64) (hNz : lam ≠ 0)
    (hpM : pos < metas.length) (hpS : pos < (txAccSpecs c metas signers).length)
    (hWr : metaIsWritable metas k = true) (hKey : (metas[pos]'hpM).key = k)
    (hNd : ((txAccSpecs c metas signers)[pos]'hpS).isDup = false)
    (hLater : ∀ (j : Nat) (hjM : j < metas.length) (hjS : j < (txAccSpecs c metas signers).length),
      pos < j → (metas[j]'hjM).key = k → ((txAccSpecs c metas signers)[j]'hjS).isDup = true)
    (hLamEq : sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) pos + ABI.accLamportsOffset) = lam) :
    let aPost := readChainAcctFromSlot sPost k (accPtr ACC_MEM_LO (txAccSpecs c metas signers) pos)
      (((txAccSpecs c metas signers)[pos]'hpS).isExecutable != 0)
    (commitTx c metas signers sPost).accts k = some aPost ∧ aPost.lamports = lam := by
  intro aPost
  unfold commitTx
  dsimp only
  have hU := commitAcctsGo_unique_nonDup metas (txAccSpecs c metas signers) sPost k hWr
    0 pos metas (txAccSpecs c metas signers) c.accts hpM hpS hKey hNd hLater
  dsimp only at hU
  rw [Nat.zero_add] at hU
  rw [hU]
  have hLam : aPost.lamports = lam := hLamEq
  have hLamNe : aPost.lamports ≠ 0 := by
    rw [hLam]
    exact hNz
  have hBeqF : (aPost.lamports == 0) = false := beq_false_of_ne hLamNe
  refine ⟨?_, hLam⟩
  change (if aPost.lamports == 0 then none else some aPost) = some aPost
  rw [hBeqF]
  rfl

end LeanSVM.Verify.DslCloseStep
