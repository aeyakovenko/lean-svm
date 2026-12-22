import LeanSVM.Verify.DslPdaSeedTable
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslPdaExtCore

Stack-lowering soundness (`requirePdaMatchesExt_exec`) and `VerifiedPdaCheckExt` (`lean-svm#137`):
- Exact `.ok`/`.err` reduction for `requirePdaMatchesExt` (`144B` stack, 0B heap) with `MemStackOr` & `SameMeta`.
- `VerifiedPdaCheckExt` with `ok_iff`, `err_iff`, `ok_frame`, `oob_rejects`, and `liftPdaCheck`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslPdaExt

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward TxCommitFrame
open LeanSVM.Verify.DslPdaQuery

private theorem sysCreateProgramAddress_ok_meta {a b c d rc : UInt64} {s s' : SvmState}
    (h : sysCreateProgramAddress a b c d s = .ok rc s') : s'.stackSp = s.stackSp ∧ SameMeta s s' := by
  unfold sysCreateProgramAddress at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases hDec : decodeSignerSeedGroup s.mem a b.toNat with
      | none =>
        rw [hDec] at h
        cases h
      | some bs =>
        rw [hDec] at h
        dsimp only at h
        generalize Sha256.hash (bs ++ s.readBytes c 32 ++ pdaMarkerBytes) = dig at h
        cases hOff : Ed25519.isOffCurveBytes dig with
        | false =>
          rw [hOff] at h
          cases h
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        | true =>
          rw [hOff] at h
          cases hAddr : (d == 0) with
          | true =>
            rw [hAddr] at h
            cases h
          | false =>
            rw [hAddr] at h
            cases h
            exact writeBytes_meta s d dig

/-- Single-source execution reduction for `requirePdaMatchesExt`: exact `.ok`/`.err` semantics
    supporting 32B pubkey seeds, 8B LE `u64` seeds (`ix`/`field`/`const`), and dynamic bumps. -/
theorem requirePdaMatchesExt_exec {ι : Type} {l : Nat} (spec : PdaSeedSpecExt ι) (expected : Query.Key ι)
    (err : UInt64) {x : Query.Inputs ι} {p : Query.Cursor ι} {s : SvmState}
    (hDec : Query.Decodes l x p s) (hFits : spec.fits x ∧ expected.fits x)
    (hRoom : STACK_MEM_LO.toNat + 144 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAlign : s.stackSp.toNat % 8 = 0)
    (hPtrs : spec.ptrsAbove p s.stackSp ∧
      s.stackSp.toNat ≤ (expected.ptr p).toNat ∧ (expected.ptr p).toNat + 32 ≤ 2 ^ 64) :
    let matched := pdaMatchesBytes (spec.seedList x) (spec.prog.get x) (expected.get x)
    ∃ s' : SvmState,
      requirePdaMatchesExt spec expected p err s = (if matched then .ok () s' else .err err s') ∧
      MemStackOr s s' (fun _ => False) ∧ SameMeta s s' ∧ s'.stackSp = s.stackSp - 144 ∧
      ∀ a : Ptr, s.stackSp.toNat ≤ a.toNat → s'.mem a = s.mem a := by
  dsimp only
  have h144 : (144 : UInt64).toNat = 144 := rfl
  have hSpLo : (144 : UInt64).toNat ≤ s.stackSp.toNat := by omega
  have hSpLt : s.stackSp.toNat < 2 ^ 64 := s.stackSp.toNat_lt
  obtain ⟨sPre, hTab, hMetaPre, hSpPre, hPreAbove, hSeeds, hBp, hBl, hBumpConst, hProgBytes⟩ :=
    spec.toPdaSeeds.writeTable_exec (fun buf => spec.bump.ptr p (buf + 116)) spec.bump.constVal hDec
      ⟨hFits.1.1, hFits.1.2.1, hFits.1.2.2.1, hFits.1.2.2.2.1⟩ hRoom
      ⟨hPtrs.1.1, hPtrs.1.2.1, hPtrs.1.2.2.1, hPtrs.1.2.2.2.1⟩
  obtain ⟨buf, hBufEq⟩ : ∃ b : UInt64, b = s.stackSp - 144 := ⟨_, rfl⟩
  rw [← hBufEq] at hTab hSpPre hSeeds hBp hBl hBumpConst
  have hPreMeta : sPre.stackSp = buf ∧ SameMeta s sPre := ⟨hSpPre, hMetaPre⟩
  have hBufNat : buf.toNat = s.stackSp.toNat - 144 := by
    rw [hBufEq, UInt64.toNat_sub_of_le s.stackSp 144 (UInt64.le_iff_toNat_le.mpr hSpLo), h144]
  have h80 : (buf + 80).toNat = buf.toNat + 80 := u64_add_ofNat_toNat_noWrap (k := 80) (by omega)
  have h116 : (buf + 116).toNat = buf.toNat + 116 := u64_add_ofNat_toNat_noWrap (k := 116) (by omega)
  have hStackLoPos : 0 < STACK_MEM_LO.toNat := by decide
  have hZero : (0 : UInt64).toNat = 0 := rfl
  have hBufNe0 : buf ≠ 0 := ne_of_toNat_ne (by omega)
  have h80Ne0 : buf + 80 ≠ 0 := ne_of_toNat_ne (by omega)
  have h116Ne0 : buf + 116 ≠ 0 := ne_of_toNat_ne (by omega)
  have hNW80 : (buf + 80).toNat + 32 ≤ 2 ^ 64 := by omega
  have hProgPos := hPtrs.1.1.1
  have hProgNe0 : spec.prog.ptr p ≠ 0 := ne_of_toNat_ne (by omega)
  let bPtr := spec.bump.ptr p (buf + 116)
  have hBumpOk : ((1 : UInt64) > MAX_PDA_SEED_LEN || ((1 : UInt64) != 0 && bPtr == 0)) = false ∧
      memReadBytes sPre.mem bPtr 1 = [spec.bump.byte x] := by
    cases hB : spec.bump with
    | const b =>
      have hB1 : bPtr = buf + 116 := by simp [bPtr, hB, PdaBump.ptr]
      refine ⟨by simp [hB1, MAX_PDA_SEED_LEN, h116Ne0], ?_⟩
      simp [hB1, memReadBytes, hBumpConst, hB, PdaBump.constVal, PdaBump.byte]
    | ix off =>
      have hB1 : bPtr = p.ix.ptr + off := by simp [bPtr, hB, PdaBump.ptr]
      have hFitB0 : off.toNat + 1 ≤ (UInt64.ofNat x.ix.size).toNat := by
        simpa [PdaSeedSpecExt.fits, hB, PdaBump.fits] using hFits.1.2.2.2.2
      have hFitB : off.toNat + 1 ≤ x.ix.size := by
        have hMod : (UInt64.ofNat x.ix.size).toNat ≤ x.ix.size := by
          rw [UInt64.toNat_ofNat']
          exact Nat.mod_le _ _
        exact Nat.le_trans hFitB0 hMod
      have hPtrB : s.stackSp.toNat ≤ (p.ix.ptr + off).toNat ∧ (p.ix.ptr + off).toNat + 1 ≤ 2 ^ 64 := by
        simpa [PdaSeedSpecExt.ptrsAbove, hB, PdaBump.ptrAbove] using hPtrs.1.2.2.2.2
      have hNe0 : p.ix.ptr + off ≠ 0 := ne_of_toNat_ne (by omega)
      have hLoad := hDec.argByteAt off hFitB
      simp only [loadU8, rawLoadU8, SvmState.readU8, SvmStep.ok.injEq] at hLoad
      refine ⟨by simp [hB1, MAX_PDA_SEED_LEN, hNe0], ?_⟩
      simp only [hB1, memReadBytes, hPreAbove (p.ix.ptr + off) hPtrB.1, hLoad.1, PdaBump.byte]
    | field i off =>
      have hB1 : bPtr = AccountView.dataPtr (p.slot i) + off := by simp [bPtr, hB, PdaBump.ptr]
      have hFitB : Query.Fits x i off 1 := by
        simpa [PdaSeedSpecExt.fits, hB, PdaBump.fits] using hFits.1.2.2.2.2
      have hPtrB : s.stackSp.toNat ≤ (AccountView.dataPtr (p.slot i) + off).toNat ∧
          (AccountView.dataPtr (p.slot i) + off).toNat + 1 ≤ 2 ^ 64 := by
        simpa [PdaSeedSpecExt.ptrsAbove, hB, PdaBump.ptrAbove] using hPtrs.1.2.2.2.2
      have hNe0 : AccountView.dataPtr (p.slot i) + off ≠ 0 := ne_of_toNat_ne (by omega)
      have hLoad := hDec.byte i off hFitB
      simp only [loadU8, rawLoadU8, SvmState.readU8, SvmStep.ok.injEq] at hLoad
      refine ⟨by simp [hB1, MAX_PDA_SEED_LEN, hNe0], ?_⟩
      simp only [hB1, memReadBytes, hPreAbove (AccountView.dataPtr (p.slot i) + off) hPtrB.1, hLoad.1, PdaBump.byte]
  have hDecodeSeeds : decodeSignerSeedGroup sPre.mem buf 5 = some (spec.flatBytes x) := by
    have h := decodeSignerSeedGroup_snoc sPre.mem 4 buf _ hSeeds
    dsimp only at h
    rw [show UInt64.ofNat (16 * 4) = 64 from rfl, u64_add_assoc, show (64 : UInt64) + 8 = 72 from rfl, hBp, hBl] at h
    rw [h hBumpOk.1, show (1 : UInt64).toNat = 1 from rfl, hBumpOk.2]
    rfl
  have hRunPre : requirePdaMatchesExt spec expected p err s =
      (LeanSVM.createProgramAddress buf 5 (spec.prog.ptr p) (buf + 80) >>= fun rc =>
        SolanaM.require (rc == 0) err >>= fun _ =>
          pubkeyEq (buf + 80) (expected.ptr p) >>= fun eq => SolanaM.require eq err) sPre := by
    unfold requirePdaMatchesExt
    simp only [Bind.bind, SolanaM.bind,
      (spec.toPdaSeeds.requireFits_eq hDec err).1 ⟨hFits.1.1, hFits.1.2.1, hFits.1.2.2.1, hFits.1.2.2.2.1⟩,
      (requireBumpFits_eq hDec spec.bump err).1 hFits.1.2.2.2.2,
      (requireKeyFits_eq hDec expected err).1 hFits.2, hTab]
  let digest := Sha256.hash (spec.flatBytes x ++ pubkeyToBytes (spec.prog.get x) ++ pdaMarkerBytes)
  have hCpaSpec := (sysCreateProgramAddress_spec buf 5 (spec.prog.ptr p) (buf + 80) sPre).2
    (spec.flatBytes x) hProgNe0 (by decide) (Or.inr ⟨hBufNe0, by omega⟩) hDecodeSeeds
  dsimp only at hCpaSpec
  rw [hProgBytes] at hCpaSpec
  have hMatchEq : pdaMatchesBytes (spec.seedList x) (spec.prog.get x) (expected.get x) =
      ((digest == pubkeyToBytes (expected.get x)) && Ed25519.isOffCurveBytes digest) := by
    unfold pdaMatchesBytes
    rw [spec.flattenSeedBytes_seedList]
  have hFrameOf : ∀ {t : SvmState}, (∀ a : Ptr, s.stackSp.toNat ≤ a.toNat → t.mem a = s.mem a) →
      MemStackOr s t (fun _ => False) := fun hAb a hNot =>
    hAb a (Nat.le_trans hRoom.2 (Nat.le_of_not_lt fun hLt => hNot (Or.inl hLt)))
  cases hOff : Ed25519.isOffCurveBytes digest with
  | false =>
    have hCpaRun : LeanSVM.createProgramAddress buf 5 (spec.prog.ptr p) (buf + 80) sPre = .ok 1 sPre :=
      hCpaSpec.1 hOff
    refine ⟨sPre, ?_, hFrameOf hPreAbove, hPreMeta.2, hPreMeta.1.trans hBufEq, hPreAbove⟩
    rw [hMatchEq, hOff, Bool.and_false, hRunPre]
    simp only [Bind.bind, SolanaM.bind, hCpaRun, SolanaM.require, SolanaM.fail,
      show ((1 : UInt64) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  | true =>
    obtain ⟨sCpa, hCpaRun, hCpaDig, hCpaFrame⟩ := hCpaSpec.2 hOff h80Ne0 hNW80
    have hCpaMeta := sysCreateProgramAddress_ok_meta hCpaRun
    have hCpaAbove : ∀ a : Ptr, s.stackSp.toNat ≤ a.toNat → sCpa.mem a = s.mem a := fun a ha =>
      (hCpaFrame a (Or.inr (by omega))).trans (hPreAbove a ha)
    have hExpKey : readPubkey sCpa (expected.ptr p) = expected.get x := by
      rw [readPubkey_congr hPtrs.2.2 fun a ha1 _ => hCpaAbove a (Nat.le_trans hPtrs.2.1 ha1),
        hDec.key expected hFits.2]
    have hDigBytes : pubkeyToBytes (readPubkey sCpa (buf + 80)) = digest := by
      rw [← memReadBytes_32_eq_pubkeyToBytes, ← SvmState.readBytes_eq_memReadBytes, hCpaDig]
    have hEqBool : decide (readPubkey sCpa (buf + 80) = expected.get x) =
        (digest == pubkeyToBytes (expected.get x)) := by
      cases hB : (digest == pubkeyToBytes (expected.get x)) with
      | true => rw [decide_eq_true (pubkeyToBytes_injective (hDigBytes.trans (beq_iff_eq.mp hB)))]
      | false =>
        refine decide_eq_false fun hEq => ?_
        have hBytesEq : digest = pubkeyToBytes (expected.get x) := hDigBytes.symm.trans (congrArg pubkeyToBytes hEq)
        rw [hBytesEq, beq_self_eq_true] at hB
        cases hB
    have hPe : pubkeyEq (buf + 80) (expected.ptr p) sCpa = .ok (digest == pubkeyToBytes (expected.get x)) sCpa := by
      rw [← hEqBool]
      exact (pubkeyEq_ok_iff ..).mpr ⟨by rw [hExpKey], rfl⟩
    refine ⟨sCpa, ?_, hFrameOf hCpaAbove, hPreMeta.2.trans hCpaMeta.2,
      hCpaMeta.1.trans (hPreMeta.1.trans hBufEq), hCpaAbove⟩
    rw [hMatchEq, hOff, Bool.and_true, hRunPre]
    have hCpaRunM : LeanSVM.createProgramAddress buf 5 (spec.prog.ptr p) (buf + 80) sPre = .ok 0 sCpa := hCpaRun
    simp only [Bind.bind, SolanaM.bind, hCpaRunM, SolanaM.require, SolanaM.pure,
      beq_self_eq_true, ↓reduceIte, hPe]
    cases (digest == pubkeyToBytes (expected.get x)) with
    | false => rfl
    | true => rfl

/-! ### 3. `VerifiedPdaCheckExt` & `TxSlotBundle` Pointer Bridge -/

structure VerifiedPdaCheckExt (ι : Type) where
  spec     : PdaSeedSpecExt ι
  expected : Query.Key ι
  err      : UInt64 := Err.invalidSeeds

/-- Lift any legacy `VerifiedPdaCheck` into `VerifiedPdaCheckExt`. -/
def liftPdaCheck {ι : Type} (chk : VerifiedPdaCheck ι) : VerifiedPdaCheckExt ι where
  spec     := liftPdaSeedSpec chk.spec
  expected := chk.expected
  err      := chk.err

namespace VerifiedPdaCheckExt
variable {ι : Type}

def matchesPda (chk : VerifiedPdaCheckExt ι) (x : Query.Inputs ι) : Bool :=
  pdaMatchesBytes (chk.spec.seedList x) (chk.spec.prog.get x) (chk.expected.get x)

def eval (chk : VerifiedPdaCheckExt ι) (x : Query.Inputs ι) : Except UInt64 Unit :=
  if chk.matchesPda x then .ok () else .error chk.err

def bounded (chk : VerifiedPdaCheckExt ι) (x : Query.Inputs ι) : Prop :=
  chk.spec.fits x ∧ chk.expected.fits x

def ptrsAbove (chk : VerifiedPdaCheckExt ι) (p : Query.Cursor ι) (sp : UInt64) : Prop :=
  chk.spec.ptrsAbove p sp ∧ sp.toNat ≤ (chk.expected.ptr p).toNat ∧ (chk.expected.ptr p).toNat + 32 ≤ 2 ^ 64

@[inline] def run (chk : VerifiedPdaCheckExt ι) (p : Query.Cursor ι) : SolanaM Unit :=
  requirePdaMatchesExt chk.spec chk.expected p chk.err

theorem lift_matchesPda (chk : VerifiedPdaCheck ι) (x : Query.Inputs ι) :
    (liftPdaCheck chk).matchesPda x = chk.matchesPda x := by
  unfold liftPdaCheck matchesPda VerifiedPdaCheck.matchesPda pdaMatchesBytes
  rw [PdaSeedSpecExt.flattenSeedBytes_seedList, liftPdaSeedSpec_flatBytes,
    PdaSeedSpec.flattenSeedBytes_seedList]
  rfl

theorem ok_iff {l : Nat} (chk : VerifiedPdaCheckExt ι) {x : Query.Inputs ι} {p : Query.Cursor ι} {s : SvmState}
    (hDec : Query.Decodes l x p s) (hBnd : chk.bounded x)
    (hRoom : STACK_MEM_LO.toNat + 144 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAlign : s.stackSp.toNat % 8 = 0) (hPtrs : chk.ptrsAbove p s.stackSp) :
    (∃ s', chk.run p s = .ok () s') ↔ chk.matchesPda x = true := by
  obtain ⟨s', hRun, _, _, _, _⟩ :=
    requirePdaMatchesExt_exec chk.spec chk.expected chk.err hDec hBnd hRoom hAlign hPtrs
  change (∃ t, requirePdaMatchesExt chk.spec chk.expected p chk.err s = .ok () t) ↔ _
  rw [hRun]
  cases hM : chk.matchesPda x with
  | false =>
    have hM' : pdaMatchesBytes (chk.spec.seedList x) (chk.spec.prog.get x) (chk.expected.get x) = false := hM
    simp [hM']
  | true =>
    have hM' : pdaMatchesBytes (chk.spec.seedList x) (chk.spec.prog.get x) (chk.expected.get x) = true := hM
    simp [hM']

theorem err_iff {l : Nat} (chk : VerifiedPdaCheckExt ι) {x : Query.Inputs ι} {p : Query.Cursor ι} {s : SvmState}
    (hDec : Query.Decodes l x p s) (hBnd : chk.bounded x)
    (hRoom : STACK_MEM_LO.toNat + 144 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAlign : s.stackSp.toNat % 8 = 0) (hPtrs : chk.ptrsAbove p s.stackSp) :
    (∃ s', chk.run p s = .err chk.err s') ↔ chk.matchesPda x = false := by
  obtain ⟨s', hRun, _, _, _, _⟩ :=
    requirePdaMatchesExt_exec chk.spec chk.expected chk.err hDec hBnd hRoom hAlign hPtrs
  change (∃ t, requirePdaMatchesExt chk.spec chk.expected p chk.err s = .err chk.err t) ↔ _
  rw [hRun]
  cases hM : chk.matchesPda x with
  | false =>
    have hM' : pdaMatchesBytes (chk.spec.seedList x) (chk.spec.prog.get x) (chk.expected.get x) = false := hM
    simp [hM']
  | true =>
    have hM' : pdaMatchesBytes (chk.spec.seedList x) (chk.spec.prog.get x) (chk.expected.get x) = true := hM
    simp [hM']

theorem ok_frame {l : Nat} (chk : VerifiedPdaCheckExt ι) {x : Query.Inputs ι} {p : Query.Cursor ι}
    {s s' : SvmState} (hDec : Query.Decodes l x p s) (hBnd : chk.bounded x)
    (hRoom : STACK_MEM_LO.toNat + 144 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAlign : s.stackSp.toNat % 8 = 0) (hPtrs : chk.ptrsAbove p s.stackSp)
    (hOk : chk.run p s = .ok () s') :
    chk.matchesPda x = true ∧ MemStackOr s s' (fun _ => False) ∧
    SameMeta s s' ∧ s'.stackSp = s.stackSp - 144 := by
  obtain ⟨t, hRun, hFrame, hMeta, hSp, _⟩ :=
    requirePdaMatchesExt_exec chk.spec chk.expected chk.err hDec hBnd hRoom hAlign hPtrs
  change requirePdaMatchesExt chk.spec chk.expected p chk.err s = .ok () s' at hOk
  rw [hRun] at hOk
  cases hM : chk.matchesPda x with
  | false =>
    have hM' : pdaMatchesBytes (chk.spec.seedList x) (chk.spec.prog.get x) (chk.expected.get x) = false := hM
    rw [hM'] at hOk
    cases hOk
  | true =>
    have hM' : pdaMatchesBytes (chk.spec.seedList x) (chk.spec.prog.get x) (chk.expected.get x) = true := hM
    rw [hM'] at hOk
    obtain ⟨_, rfl⟩ := SvmStep.ok.inj hOk
    exact ⟨rfl, hFrame, hMeta, hSp⟩

theorem oob_rejects {l : Nat} (chk : VerifiedPdaCheckExt ι) {x : Query.Inputs ι} {p : Query.Cursor ι}
    {s : SvmState} (hDec : Query.Decodes l x p s) (hOob : ¬ chk.bounded x) :
    chk.run p s = .err chk.err s :=
  requirePdaMatchesExt_oob_rejects chk.spec chk.expected chk.err hDec hOob

end VerifiedPdaCheckExt

end LeanSVM.Verify.DslPdaExt

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslPdaExt."
