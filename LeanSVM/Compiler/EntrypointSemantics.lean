/-
  Step 30: correspondence between executable SolanaM entrypoints and Mono semantics.
  The representation relations describe runtime observations independently of compilation.
  All execution witnesses are symbolic kernel proofs over arbitrary initial states.
-/
import LeanSVM.Compiler.LowerObservation
import LeanSVM.Compiler.LowerSemantics
import LeanSVM.Verify.Hygiene

namespace LeanSVM.Compiler.EntrypointSemantics

open LeanSVM
open LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics
open LeanSVM.Compiler.ProgramRefinement

/-- Executable source entrypoints take the serialized input pointer. -/
abbrev Entrypoint := Ptr → SolanaM Unit

/-- Runtime inputs agree on memory, stack pointer, and host metadata.
    Rodata placement and the observation's private region are independent parameters. -/
def InputRep (x : Input) (s : SvmState) : Prop :=
  x.initMem = s.mem ∧ x.initStackSp = s.stackSp ∧ x.hostState = s.toMeta

/-- Runtime snapshots represent inputs for any rodata placement and private region. -/
theorem InputRep.ofSvmState (ptr : Ptr) (s : SvmState) (rodataBase : UInt64)
    (privateRegion : UInt64 → Prop) :
    InputRep (Input.ofSvmState ptr s s.stackSp rodataBase privateRegion) s :=
  ⟨rfl, rfl, rfl⟩

/-- Relocating immutable data does not change the represented runtime input. -/
theorem InputRep.with_rodataBase {x : Input} {s : SvmState}
    (h : InputRep x s) (base : UInt64) :
    InputRep { x with rodataBase := base } s :=
  h

/-- Choosing an observation boundary does not constrain executable source inputs. -/
theorem InputRep.with_privateRegion {x : Input} {s : SvmState}
    (h : InputRep x s) (region : UInt64 → Prop) :
    InputRep { x with privateRegion := region } s :=
  h

/-- Runtime output representation compares return codes and all host metadata exactly,
    while allowing only the declared `x.privateRegion` to differ (exact match with `ObsEq`). -/
def OutputRep (x : Input) (y : Output) (code : UInt64) (s' : SvmState) : Prop :=
  y.retCode = code ∧
  y.finalHost = s'.toMeta ∧
  MemAgreeOutside x.privateRegion y.finalMem s'.mem

/-- Every byte outside the declared private region is directly observable and matches `s'`. -/
theorem OutputRep.mem_eq {x : Input} {y : Output} {code : UInt64} {s' : SvmState}
    (h : OutputRep x y code s') (addr : UInt64) (hRegion : ¬ x.privateRegion addr) :
    y.finalMem addr = s'.mem addr :=
  h.2.2 addr hRegion

/-- Exact memory agreement is sufficient for output representation. -/
theorem OutputRep.of_exact {x : Input} {y : Output} {code : UInt64} {s' : SvmState}
    (hCode : y.retCode = code) (hHost : y.finalHost = s'.toMeta)
    (hMem : y.finalMem = s'.mem) : OutputRep x y code s' := by
  refine ⟨hCode, hHost, ?_⟩
  intro addr _
  exact congrFun hMem addr

/-- Observationally equal compiled outputs represent the same runtime result. -/
theorem OutputRep.transport {x : Input} {y z : Output} {code : UInt64} {s' : SvmState}
    (h₁ : OutputRep x y code s') (h₂ : ObsEq x y z) : OutputRep x z code s' := by
  refine ⟨h₂.1.symm.trans h₁.1, h₂.2.1.symm.trans h₁.2.1, ?_⟩
  intro addr hOutside
  exact (h₂.2.2 addr hOutside).symm.trans (h₁.2.2 addr hOutside)

/-- Every execution of an entrypoint has a matching halting Mono execution.
    This is a source obligation, with no reference to a compiler or IR program. -/
def SourceCorrespondence (f : Entrypoint) (m : MonoProgram) (ro : MonoRodata) : Prop :=
  ∀ (x : Input) (s : SvmState), InputRep x s →
    ∀ (code : UInt64) (s' : SvmState),
      SolanaM.runEntry (f x.ptr) s = (code, s') →
      ∃ y, MonoHalts m ro x y ∧ OutputRep x y code s'

/-- Compose source correspondence with a source-to-IR refinement. -/
theorem SourceCorrespondence.refine_ir {f : Entrypoint} {m : MonoProgram} {ro : MonoRodata}
    {p : Program}
    (hSource : SourceCorrespondence f m ro) (hLower : LowerRefines m ro p)
    (x : Input) (s : SvmState) (code : UInt64) (s' : SvmState)
    (hInput : InputRep x s) (hRun : SolanaM.runEntry (f x.ptr) s = (code, s')) :
    ∃ z, IRHalts p x z ∧ OutputRep x z code s' := by
  obtain ⟨y, hMono, hRep⟩ := hSource x s hInput code s' hRun
  obtain ⟨z, hIR, hObs⟩ := hLower x y hMono
  exact ⟨z, hIR, hRep.transport hObs⟩

/-- Constant success at the executable source boundary. -/
def constOkEntry : Entrypoint := fun _ => pure ()

/-- Constant failure with zero, normalized by `runEntry` to `Err.customBase`. -/
def constErrEntry : Entrypoint := fun _ => SolanaM.fail 0

/-- A concrete entry declaration returning the `SvmStep.ok` constructor. -/
def constOkMono : MonoProgram :=
  mkProg (.letBind 1 (.ctor 0 [.erased]) (.ret 1))

/-- A concrete entry declaration returning `SvmStep.err 0`.
    Returning the constructor exercises the Mono entry-code normalization rule. -/
def constErrMono : MonoProgram :=
  mkProg (.letBind 1 (.atom (.lit (.uint64 0)))
    (.letBind 2 (.ctor 1 [.var 1, .erased]) (.ret 2)))

/-- The success witness is scoped and has a unary entry declaration. -/
theorem constOkMono_wf : MonoWF constOkMono :=
  checkMonoProgram_sound constOkMono (by decide)

/-- The failure witness is scoped and has a unary entry declaration. -/
theorem constErrMono_wf : MonoWF constErrMono :=
  checkMonoProgram_sound constErrMono (by decide)

/-- Success preserves the complete runtime state for every pointer and state. -/
theorem constOkEntry_run (ptr : Ptr) (s : SvmState) :
    SolanaM.runEntry (constOkEntry ptr) s = (0, s) :=
  rfl

/-- Zero failure becomes a nonzero custom error and preserves the runtime state. -/
theorem constErrEntry_run (ptr : Ptr) (s : SvmState) :
    SolanaM.runEntry (constErrEntry ptr) s = (Err.customBase, s) :=
  rfl

/-- The success Mono program halts without changing memory or host metadata. -/
theorem constOkMono_halts (x : Input) :
    MonoHalts constOkMono [] x ⟨0, x.initMem, x.hostState⟩ := by
  refine .step (.letVal rfl) ?_
  exact .step (.retTop rfl) (.refl _)

/-- The failure Mono program normalizes zero exactly as `SolanaM.runEntry` does. -/
theorem constErrMono_halts (x : Input) :
    MonoHalts constErrMono [] x ⟨Err.customBase, x.initMem, x.hostState⟩ := by
  refine .step (.letVal rfl) ?_
  refine .step (.letVal rfl) ?_
  exact .step (.retTop rfl) (.refl _)

/-- An unchanged observation represents the initial runtime snapshot. -/
private theorem unchanged_output_rep {x : Input} {s : SvmState}
    (hInput : InputRep x s) (code : UInt64) :
    OutputRep x ⟨code, x.initMem, x.hostState⟩ code s :=
  OutputRep.of_exact rfl hInput.2.2 hInput.1

/-- Non-vacuity witness: constant success corresponds for every represented runtime input.
    No choice of pointer, memory, host metadata, or rodata base is required. -/
theorem constOkEntry_correspondence : SourceCorrespondence constOkEntry constOkMono [] := by
  intro x s hInput code s' hRun
  rw [constOkEntry_run] at hRun
  have hPair := Prod.mk.inj hRun
  rcases hPair with ⟨hCode, hState⟩
  subst code
  subst s'
  exact ⟨_, constOkMono_halts x, unchanged_output_rep hInput 0⟩

/-- Non-vacuity witness: zero failure corresponds with its normalized custom error code.
    The complete runtime state is preserved on this error path. -/
theorem constErrEntry_correspondence : SourceCorrespondence constErrEntry constErrMono [] := by
  intro x s hInput code s' hRun
  rw [constErrEntry_run] at hRun
  have hPair := Prod.mk.inj hRun
  rcases hPair with ⟨hCode, hState⟩
  subst code
  subst s'
  exact ⟨_, constErrMono_halts x, unchanged_output_rep hInput Err.customBase⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.EntrypointSemantics."

end LeanSVM.Compiler.EntrypointSemantics
