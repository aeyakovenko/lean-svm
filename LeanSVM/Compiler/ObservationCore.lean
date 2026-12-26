import LeanSVM.Compiler.SyscallSemantics

/-!
# LeanSVM.Compiler.ObservationCore

Minimal, compiler-free observation boundary types (`Input`, `Output`, `ObsEq`, `Entrypoint`,
`InputRep`, `OutputRep`) for `LeanSVM.Svm.Chain` and `LeanSVM.Compiler.ProgramMachine`
(`lean-svm#124`).
-/

set_option autoImplicit false

namespace LeanSVM.Compiler.LowerObservation

open LeanSVM
open LeanSVM.Compiler.ProgramRefinement
open LeanSVM.Compiler.CompileProofs

/-- Initial execution observation under `CompileProofs.solanaSyscallSem`.
    `privateRegion` isolates compiler-private stack/spill scratch addresses from observable
    account and input memory. -/
structure Input where
  ptr           : Ptr
  initMem       : UInt64 → UInt8
  initStackSp   : UInt64
  rodataBase    : UInt64 := 0
  hostState     : SvmMeta
  privateRegion : UInt64 → Prop := fun _ => False

/-- Construct an observation `Input` from a `SvmState` snapshot. -/
def Input.ofSvmState (ptr : Ptr) (s : SvmState)
    (initStackSp : UInt64 := s.stackSp) (rodataBase : UInt64 := 0)
    (privateRegion : UInt64 → Prop := fun _ => False) : Input where
  ptr           := ptr
  initMem       := s.mem
  initStackSp   := initStackSp
  rodataBase    := rodataBase
  hostState     := s.toMeta
  privateRegion := privateRegion

/-- Whole-program observable execution output: return code, final byte memory, and final host
    metadata (`logs`, `cpiTrace`, `returnData`, etc.). -/
structure Output where
  retCode   : UInt64
  finalMem  : UInt64 → UInt8
  finalHost : SvmMeta

/-- Reconstruct a full `SvmState` from an observation `Output`. -/
def Output.toSvmState (y : Output) : SvmState :=
  SvmState.ofMemMeta y.finalMem y.finalHost

theorem Output.ext {a b : Output}
    (hRet : a.retCode = b.retCode)
    (hMem : a.finalMem = b.finalMem)
    (hHost : a.finalHost = b.finalHost) : a = b := by
  cases a
  cases b
  simp only [Output.mk.injEq]
  exact ⟨hRet, hMem, hHost⟩

/-- Whole-program observational equivalence for input `x`: return codes and host metadata match
    exactly, and final memories agree everywhere outside `x.privateRegion`. -/
def ObsEq (x : Input) (y z : Output) : Prop :=
  y.retCode = z.retCode ∧
  y.finalHost = z.finalHost ∧
  MemAgreeOutside x.privateRegion y.finalMem z.finalMem

theorem ObsEq.refl (x : Input) (y : Output) : ObsEq x y y :=
  ⟨rfl, rfl, fun _ _ => rfl⟩

theorem ObsEq.symm {x : Input} {y z : Output} (h : ObsEq x y z) : ObsEq x z y :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

theorem ObsEq.trans {x : Input} {a b c : Output} (h1 : ObsEq x a b) (h2 : ObsEq x b c) :
    ObsEq x a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩

end LeanSVM.Compiler.LowerObservation

namespace LeanSVM.Compiler.EntrypointSemantics

open LeanSVM
open LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.ProgramRefinement

/-- Executable source entrypoints take the serialized input pointer. -/
abbrev Entrypoint := Ptr → SolanaM Unit

/-- Runtime inputs agree on memory and host metadata. `x.initStackSp` is the machine's frame pointer and `s.stackSp`
    the model's `stackAlloc` pointer; they are independent. So are rodata placement and the private region. -/
def InputRep (x : Input) (s : SvmState) : Prop :=
  x.initMem = s.mem ∧ x.hostState = s.toMeta

/-- The host's stack pointer of a represented input is the model's. -/
theorem InputRep.host_stackSp {x : Input} {s : SvmState} (h : InputRep x s) : x.hostState.stackSp = s.stackSp := by
  rw [h.2]
  rfl

/-- Runtime snapshots represent inputs for any rodata placement and private region. -/
theorem InputRep.ofSvmState (ptr : Ptr) (s : SvmState) (rodataBase : UInt64)
    (privateRegion : UInt64 → Prop) {sp : UInt64} :
    InputRep (Input.ofSvmState ptr s sp rodataBase privateRegion) s :=
  ⟨rfl, rfl⟩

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

end LeanSVM.Compiler.EntrypointSemantics
