import LeanSVM.Verify.DslPdaSeedTable
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslPdaFind

The search for the canonical address (`lean-svm#137`), INTERNAL to `PdaCheck.run` (`DslPdaCanonical`). It does not
check the bounds of the seeds, so the audit checker rejects this module in a program: use `PdaCheck`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslPdaExt

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward TxCommitFrame
open LeanSVM.Verify.DslPdaQuery

/-- INTERNAL, use `PdaCheck.run`. Find the canonical address WITHOUT checking that the seeds lie inside their accounts
    and the instruction: the caller must run `PdaSeeds.requireFits` first, as `PdaCheck.run` does. The returned
    buffer holds the address at `+80` and the bump at `+116`. -/
@[inline] def PdaSeeds.findUnchecked {ι : Type} (seeds : PdaSeeds ι) (p : Query.Cursor ι) (err : UInt64) :
    SolanaM Ptr := do
  let buf ← seeds.writeTable p (fun buf => buf + 116) 0
  let rc ← tryFindProgramAddress buf 4 (seeds.prog.ptr p) (buf + 80) (buf + 116)
  SolanaM.require (rc == 0) err
  return buf

private theorem sysTryFindProgramAddress_ok_meta {a b c d e rc : UInt64} {s s' : SvmState}
    (h : sysTryFindProgramAddress a b c d e s = .ok rc s') : s'.stackSp = s.stackSp ∧ SameMeta s s' := by
  unfold sysTryFindProgramAddress at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · rename_i bs _ _
        unfold tryFindPdaDecoded at h
        dsimp only at h
        cases hF : tryFindPda bs (s.readBytes c 32) with
        | none =>
          rw [hF] at h
          cases h
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        | some r =>
          obtain ⟨dig, bump⟩ := r
          rw [hF] at h
          dsimp only [applyPdaResult] at h
          split at h
          · cases h
          · cases h
            exact writeBytes_meta _ d dig

/-- The table and the search of `PdaSeeds.findUnchecked`, without the test of the result. It is 0 iff the seeds have a
    canonical address, and then the buffer holds exactly that address and bump. The accounts are read at `s₀`, as in
    `PdaSeeds.writeTable_exec_from`. -/
theorem PdaSeeds.search_exec_from {ι : Type} {l : Nat} (seeds : PdaSeeds ι)
    {x : Query.Inputs ι} {p : Query.Cursor ι} {s₀ s : SvmState}
    (hDec : Query.Decodes l x p s₀) (hKept : ∀ a : Ptr, s.stackSp.toNat ≤ a.toNat → s.mem a = s₀.mem a)
    (hFits : seeds.fits x)
    (hRoom : STACK_MEM_LO.toNat + 144 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAlign : s.stackSp.toNat % 8 = 0) (hPtrs : seeds.ptrsAbove p s.stackSp) :
    let buf := s.stackSp - 144
    ∃ (sPre t : SvmState) (rc : UInt64), seeds.writeTable p (fun buf => buf + 116) 0 s = .ok buf sPre ∧
      tryFindProgramAddress buf 4 (seeds.prog.ptr p) (buf + 80) (buf + 116) sPre = .ok rc t ∧
      SameMeta s t ∧ t.stackSp = buf ∧
      (∀ a : Ptr, a.toNat < s.stackSp.toNat - 144 ∨ s.stackSp.toNat ≤ a.toNat → t.mem a = s.mem a) ∧
      (seeds.canonical x = none → rc = 1) ∧
      (∀ address bump, seeds.canonical x = some (address, bump) → rc = 0 ∧
        t.readBytes (buf + 80) 32 = address ∧ t.readU8 (buf + 116) = bump) := by
  dsimp only
  obtain ⟨sPre, hTab, hMetaPre, hSpPre, _, hSeeds, _, _, _, hProgBytes, _⟩ :=
    seeds.writeTable_exec_from (fun buf => buf + 116) 0 hDec hKept hFits hRoom hPtrs
  have hPreOut : ∀ a : Ptr, a.toNat < s.stackSp.toNat - 144 ∨ s.stackSp.toNat ≤ a.toNat → sPre.mem a = s.mem a := by
    obtain ⟨t, hTab', _, hOut⟩ := seeds.writeTable_frame p (fun buf => buf + 116) 0 s hRoom
    cases hTab.symm.trans hTab'
    exact hOut
  have h144 : (144 : UInt64).toNat = 144 := rfl
  have hSpLt : s.stackSp.toNat < 2 ^ 64 := s.stackSp.toNat_lt
  obtain ⟨buf, hBufEq⟩ : ∃ b : UInt64, b = s.stackSp - 144 := ⟨_, rfl⟩
  rw [← hBufEq] at hTab hSpPre hSeeds ⊢
  have hBufNat : buf.toNat = s.stackSp.toNat - 144 := by
    rw [hBufEq, UInt64.toNat_sub_of_le s.stackSp 144 (UInt64.le_iff_toNat_le.mpr (by omega)), h144]
  have h80 : (buf + 80).toNat = buf.toNat + 80 := u64_add_ofNat_toNat_noWrap (k := 80) (by omega)
  have h116 : (buf + 116).toNat = buf.toNat + 116 := u64_add_ofNat_toNat_noWrap (k := 116) (by omega)
  have hStackLoPos : 0 < STACK_MEM_LO.toNat := by decide
  have hZero : (0 : UInt64).toNat = 0 := rfl
  have hProgPos := hPtrs.1.1
  have hSpec := (sysTryFindProgramAddress_spec buf 4 (seeds.prog.ptr p) (buf + 80) (buf + 116) sPre).2
    (seeds.flatBytes x) (ne_of_toNat_ne (by omega)) (by decide)
    (Or.inr ⟨ne_of_toNat_ne (by omega), by omega⟩) hSeeds
  rw [hProgBytes] at hSpec
  generalize hF : seeds.canonical x = found
  cases found with
  | none =>
    unfold PdaSeeds.canonical at hF
    exact ⟨sPre, sPre, 1, hTab, hSpec.1 (Or.inr hF), hMetaPre, hSpPre, hPreOut, fun _ => rfl, fun _ _ h => (by cases h)⟩
  | some r =>
    obtain ⟨address, bump⟩ := r
    unfold PdaSeeds.canonical at hF
    obtain ⟨t, hCall, hAddr, hBump, _, hFrame⟩ := hSpec.2 address bump (by decide) (ne_of_toNat_ne (by omega))
      (ne_of_toNat_ne (by omega)) (Or.inr (by omega)) hF (by omega)
    have hMetaT := sysTryFindProgramAddress_ok_meta hCall
    refine ⟨sPre, t, 0, hTab, hCall, hMetaPre.trans hMetaT.2, hMetaT.1.trans hSpPre, fun a ha => ?_,
      fun h => (by cases h), fun _ _ h => ?_⟩
    · exact (hFrame a (by omega) (ne_of_toNat_ne (by omega))).trans (hPreOut a ha)
    · cases h
      exact ⟨rfl, hAddr, hBump⟩

/-- `PdaSeeds.findUnchecked` succeeds iff the seeds have a canonical address, and then returns exactly that address
    and bump. -/
theorem PdaSeeds.findUnchecked_exec {ι : Type} {l : Nat} (seeds : PdaSeeds ι) (err : UInt64)
    {x : Query.Inputs ι} {p : Query.Cursor ι} {s : SvmState}
    (hDec : Query.Decodes l x p s) (hFits : seeds.fits x)
    (hRoom : STACK_MEM_LO.toNat + 144 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAlign : s.stackSp.toNat % 8 = 0) (hPtrs : seeds.ptrsAbove p s.stackSp) :
    let buf := s.stackSp - 144
    ∃ t : SvmState, SameMeta s t ∧ t.stackSp = buf ∧
      (∀ a : Ptr, a.toNat < s.stackSp.toNat - 144 ∨ s.stackSp.toNat ≤ a.toNat → t.mem a = s.mem a) ∧
      (seeds.canonical x = none → seeds.findUnchecked p err s = .err err t) ∧
      (∀ address bump, seeds.canonical x = some (address, bump) → seeds.findUnchecked p err s = .ok buf t ∧
        t.readBytes (buf + 80) 32 = address ∧ t.readU8 (buf + 116) = bump) := by
  obtain ⟨sPre, t, rc, hTab, hCall, hMeta, hSp, hOut, hNone, hSome⟩ :=
    seeds.search_exec_from hDec (fun _ _ => rfl) hFits hRoom hAlign hPtrs
  have hRun : seeds.findUnchecked p err s = (SolanaM.require (rc == 0) err >>= fun _ =>
      (pure (s.stackSp - 144) : SolanaM Ptr)) t := by
    unfold PdaSeeds.findUnchecked
    simp only [Bind.bind, SolanaM.bind, hTab, hCall]
  refine ⟨t, hMeta, hSp, hOut, fun h => ?_, fun address bump h => ?_⟩
  · rw [hRun, hNone h]
    rfl
  · obtain ⟨hFound, held⟩ := hSome address bump h
    refine ⟨?_, held⟩
    rw [hRun, hFound]
    rfl

end LeanSVM.Verify.DslPdaExt

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslPdaExt."
