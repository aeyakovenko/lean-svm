import LeanSVM.Compiler.Certify
import LeanSVM.Verify.Hygiene

/-!
# Step 23: Certified emission is exact

`compileEntrypointCertified` ships the instruction stream produced by `generateFuncCodeWithAlloc`
for the entry function followed by every helper in certificate order, with no unverified peephole
pass. This file proves that `r.insns`, `r.elfBytes` equal the certified pre-peephole artifacts, that
all three validity flags are set, and that `r.insns` is exactly `certifiedInsns` of the certified
optimized program and its certificates.
-/

namespace LeanSVM.Compiler.CertifiedEmission

open Lean
open LeanSVM.Compiler.ProgramRefinement

/-- Instruction emission in certificate order: entry first, then each helper (paired with its
    certificate), concatenated. No peephole pass. -/
def certifiedInsns (p : Program) (entryCert : FuncCert) (helperCerts : List FuncCert) :
    Array SBPF.Insn :=
  (List.zip helperCerts p.helpers.toList).foldl
    (fun acc (hc, hf) => acc ++ generateFuncCodeWithAlloc hf hc.alloc)
    (generateFuncCodeWithAlloc p.entry entryCert.alloc)

/-- Non-vacuity witness: with one entry and two helpers, emission is the entry code followed by
    helper 1 then helper 2, in certificate order. -/
theorem certifiedInsns_entry_two_helpers (p : Program) (ec c1 c2 : FuncCert) (f1 f2 : Func)
    (hp : p.helpers.toList = [f1, f2]) :
    certifiedInsns p ec [c1, c2] =
      generateFuncCodeWithAlloc p.entry ec.alloc ++ generateFuncCodeWithAlloc f1 c1.alloc ++
        generateFuncCodeWithAlloc f2 c2.alloc := by
  unfold certifiedInsns
  rw [hp]
  rfl

/-- The emission loop of `compileEntrypointCertified` (state: instructions, max stack, spills)
    computes the instruction `foldl` of `certifiedInsns`. -/
theorem emission_loop_eq_foldl (l : List (FuncCert × Func)) (s : Array SBPF.Insn × Nat × Nat)
    (v : Array SBPF.Insn × Nat × Nat)
    (h : (forIn l s fun x (st : Array SBPF.Insn × Nat × Nat) =>
        (Except.ok (ForInStep.yield
          (st.fst ++ generateFuncCodeWithAlloc x.snd x.fst.alloc,
            max st.snd.fst x.fst.alloc.totalStackBytes,
            st.snd.snd + x.fst.alloc.spillCount)) : Except String _)) = Except.ok v) :
    v.fst = l.foldl (fun acc x => acc ++ generateFuncCodeWithAlloc x.snd x.fst.alloc) s.fst := by
  induction l generalizing s with
  | nil =>
    simp only [List.forIn_nil, List.foldl_nil] at h ⊢
    cases h
    rfl
  | cons x xs ih =>
    simp only [List.forIn_cons, List.foldl_cons] at h ⊢
    exact ih _ h

/-- **THEOREM (certified emission is exact)**: a successful `compileEntrypointCertified` ships the
    certified pre-peephole instructions and ELF, all validity flags hold, and the instructions are
    exactly `certifiedInsns` of the optimized program and its certificates. -/
theorem certified_emission_exact (e : Lean.Environment) (n : Lean.Name) (o : CompileOptions)
    (r : CertifiedCompileResult) (h : compileEntrypointCertified e n o = .ok r) :
    r.insns = r.prePeepholeInsns ∧ r.elfBytes = r.prePeepholeElf ∧ r.lowerValid = true ∧
      r.optValid = true ∧ r.refinementValid = true ∧
      r.insns = certifiedInsns r.optProg r.entryCert r.helperCerts := by
  unfold compileEntrypointCertified at h
  dsimp only [bind, Except.bind, pure, Except.pure] at h
  cases hLow : lowerEntrypoint e n with
  | error _ =>
    rw [hLow] at h
    cases h
  | ok prog =>
    rw [hLow] at h
    dsimp only at h
    have hSafe : validateTraceSpillSafe prog = none := by
      cases hs : validateTraceSpillSafe prog with
      | some _ =>
        rw [hs] at h
        cases h
      | none => rfl
    rw [hSafe] at h
    dsimp only at h
    cases hLC : OptimizeProofs.certifyLoweredProg prog with
    | false =>
      rw [hLC] at h
      simp at h
    | true =>
      rw [hLC] at h
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases hOC : OptimizeProofs.validateOptProgram prog
          (OptimizeProofs.optimizeProgramWithCert prog).1
          (OptimizeProofs.optimizeProgramWithCert prog).2 with
      | false =>
        rw [hOC] at h
        simp at h
      | true =>
        rw [hOC] at h
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        cases hCfg : validateProgramCFG (OptimizeProofs.optimizeProgramWithCert prog).1 with
        | error _ =>
          rw [hCfg] at h
          cases h
        | ok _ =>
          rw [hCfg] at h
          dsimp only at h
          cases hValE : validateFuncAlloc (OptimizeProofs.optimizeProgramWithCert prog).1.entry
              (buildFuncCert (OptimizeProofs.optimizeProgramWithCert prog).1.entry).alloc with
          | error _ =>
            rw [hValE] at h
            cases h
          | ok _ =>
            rw [hValE] at h
            dsimp only at h
            split at h
            · cases h
            · cases hRef : validateProgramRefinement
                  (OptimizeProofs.optimizeProgramWithCert prog).1
                  (buildFuncCert (OptimizeProofs.optimizeProgramWithCert prog).1.entry)
                  ((OptimizeProofs.optimizeProgramWithCert prog).1.helpers.toList.map
                    buildFuncCert) with
              | false =>
                rw [hRef] at h
                simp at h
              | true =>
                rw [hRef] at h
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                split at h
                · cases h
                · cases hValS : validateSbpfProgram n.toString _
                      (OptimizeProofs.optimizeProgramWithCert prog).1.rodata.size with
                  | error _ =>
                    rw [hValS] at h
                    cases h
                  | ok _ =>
                    rw [hValS] at h
                    dsimp only at h
                    cases hElf : SBPF.emitElf _
                        (OptimizeProofs.optimizeProgramWithCert prog).1.rodata with
                    | error _ =>
                      rw [hElf] at h
                      cases h
                    | ok elfPair =>
                      rw [hElf] at h
                      dsimp only at h
                      split at h
                      · cases h
                      · rename_i text _
                        cases hCheck : verifyCertifiedRodata elfPair.1 text.bytes
                            (OptimizeProofs.optimizeProgramWithCert prog).1 prog.rodataTables with
                        | error _ => simp [hCheck, Except.mapError] at h
                        | ok _ =>
                          rw [hCheck] at h
                          cases h
                          refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
                          exact emission_loop_eq_foldl _ _ _ ‹_›

end LeanSVM.Compiler.CertifiedEmission

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.CertifiedEmission."
