import LeanSVM.Compiler.LowerSemantics

/-! A small concrete lowering fragment, using the upstream Mono and IR
operational semantics on arbitrary inputs. This is a reference lowering,
not a theorem about the production MetaM Lower pass. -/
namespace LeanSVM.Compiler.LoweringScalarFragment

open LeanSVM LeanSVM.SBPF
open LowerSource LowerSemantics LowerObservation
open LowerProofs ProgramRefinement CompileProofs Proofs

inductive ScalarFragment where
  | literal (v : UInt64)
  | add (a b : UInt64)
  | inputAdd (b : UInt64)

def source : ScalarFragment → MonoProgram
  | .literal v =>
    mkProg (.letBind 1 (.atom (.lit (.uint64 v))) (.ret 1))
  | .add a b =>
    mkProg (.letBind 1 (.atom (.lit (.uint64 a)))
      (.letBind 2 (.atom (.lit (.uint64 b)))
        (.letBind 3 (.app `UInt64.add [.var 1, .var 2]) (.ret 3))))

  | .inputAdd b =>
    mkProg (.letBind 1 (.atom (.lit (.uint64 b)))
      (.letBind 2 (.app `UInt64.add [.var 0, .var 1]) (.ret 2)))

def lower : ScalarFragment → Program
  | .literal v =>
    { entry := { name := "entry", params := #[0],
                 blocks := #[{ id := 0, stmts := #[.constImm 1 v], term := .ret 1 }], nextVReg := 2 }
      rodata := ByteArray.empty }
  | .add a b =>
    { entry := { name := "entry", params := #[0],
                 blocks := #[{ id := 0,
                               stmts := #[.constImm 1 a, .constImm 2 b, .binOp .add64 3 1 2],
                               term := .ret 3 }], nextVReg := 4 }
      rodata := ByteArray.empty }

  | .inputAdd b =>
    { entry := { name := "entry", params := #[0],
                 blocks := #[{ id := 0,
                               stmts := #[.constImm 1 b, .binOp .add64 2 0 1],
                               term := .ret 2 }], nextVReg := 3 }
      rodata := ByteArray.empty }

def result : ScalarFragment → Input → UInt64
  | .literal v, _ => v
  | .add a b, _ => a + b
  | .inputAdd b, x => x.ptr + b

def output (f : ScalarFragment) (x : Input) : Output :=
  ⟨result f x, x.initMem, x.hostState⟩

private theorem add_mask (a b : UInt64) :
    (a + b) &&& (0xFFFFFFFFFFFFFFFF : UInt64) = a + b := by
  apply UInt64.toBitVec_inj.mp
  change (a + b).toBitVec &&& BitVec.allOnes 64 = (a + b).toBitVec
  exact BitVec.and_allOnes

theorem source_halts (f : ScalarFragment) (x : Input) :
    MonoHalts (source f) [] x (output f x) := by
  cases f with
  | literal v =>
    refine .step (.letVal rfl) ?_
    exact .step (.retTop rfl) (.refl _)
  | add a b =>
    refine .step (.letVal rfl) ?_
    refine .step (.letVal rfl) ?_
    refine .step (.letVal rfl) ?_
    refine .step (.retTop rfl) ?_
    have hm := add_mask a b
    change MonoStepStar _ _ (.halted ⟨(a + b) &&& 0xFFFFFFFFFFFFFFFF, x.initMem, x.hostState⟩) (.halted ⟨a + b, x.initMem, x.hostState⟩)
    rw [hm]
    exact .refl _

  | inputAdd b =>
    refine .step (.letVal rfl) ?_
    refine .step (.letVal rfl) ?_
    refine .step (.retTop rfl) ?_
    change MonoStepStar _ _ (.halted ⟨(x.ptr + b) &&& 0xFFFFFFFFFFFFFFFF, x.initMem, x.hostState⟩) (.halted ⟨x.ptr + b, x.initMem, x.hostState⟩)
    rw [add_mask]
    exact .refl _

theorem lowered_halts (f : ScalarFragment) (x : Input) :
    IRHalts (lower f) x (output f x) := by
  have hd64 : (BinOp.add64 == BinOp.div64) = false := rfl
  have hm64 : (BinOp.add64 == BinOp.mod64) = false := rfl
  have hd32 : (BinOp.add64 == BinOp.div32) = false := rfl
  have hm32 : (BinOp.add64 == BinOp.mod32) = false := rfl
  refine ⟨1, ?_⟩
  cases f <;>
    unfold IRHaltsWithFuel evalIRProg <;>
    simp [lower, output, result, evalIRProgBlocks, evalIRProgBlocks.evalIRProgStmts,
      evalIRStmt, evalIRTerm, initFuncIRState, findBlock?, bindParallelVals,
      IRState.setVReg, Proofs.evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, hd64, hm64, hd32, hm32]


/-- No refinement premise: both sides actually run, and source determinism
    establishes the correspondence for every halting source observation. -/
theorem lower_refines (f : ScalarFragment) :
    LowerRefines (source f) [] (lower f) := by
  intro x y hy
  have eq := monoHalts_deterministic hy (source_halts f x)
  subst y
  exact ⟨output f x, lowered_halts f x, ObsEq.refl x _⟩

/-- Reverse direction on halting observations, using IR determinism. -/
theorem lower_reverse (f : ScalarFragment) (x : Input) (y : Output)
    (hy : IRHalts (lower f) x y) :
    ∃ z, MonoHalts (source f) [] x z ∧ ObsEq x y z := by
  have eq := IRHalts_deterministic hy (lowered_halts f x)
  subst y
  exact ⟨output f x, source_halts f x, ObsEq.refl x _⟩

theorem exact_outputs (f : ScalarFragment) (x : Input) (a b : Output)
    (ha : MonoHalts (source f) [] x a) (hb : IRHalts (lower f) x b) :
    a = b :=
  (monoHalts_deterministic ha (source_halts f x)).trans
    (IRHalts_deterministic hb (lowered_halts f x)).symm

end LeanSVM.Compiler.LoweringScalarFragment

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LoweringScalarFragment.")
