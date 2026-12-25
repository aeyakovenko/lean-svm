import LeanSVM.Compiler.LowerABIFrames

/-!
Core cursor-aware simulation relation and readiness definitions shared by
`LowerCursorABILift`, `LowerCursorScratch`, `LowerCursorDisplaced`, and `LowerABIEndToEnd`.
-/

namespace LeanSVM.Compiler.LowerABIEndToEnd.Cursor

open LeanSVM LeanSVM.Compiler LowerSource LowerSemantics LowerObservation LowerCertificate
open CompileProofs LowerIRBridge LowerProofs ProgramRefinement LowerRegFacts
open LowerStackAlloc LowerStackAlloc.Cursor

def RelWith (K : KontSpec) (ctx : LowerCtx) (n : LowerNode) (ks : List CallFrameRel) (x : Input)
    (ms : MonoState) (ic : IRCursor) (cs : List IRCursor) : Prop :=
  ∃ code env k mc, ms = .running code env k mc ∧
    (AllocationCursor.mk mc.host.stackSp mc.host.stackSp ic.env.stackSp).Rel mc ic ∧
    StateRelWith K ctx n ks { x with privateRegion := fun _ => False }
      (.running code env k (rebaseMach ic.env.stackSp mc)) ic cs

abbrev Rel := RelWith PlainK
abbrev RelFacts := RelWith (withFacts PlainK)

def AllocationReady (ctx : LowerCtx) (x : Input) (ms : MonoState) : Prop :=
  ∀ code env k mc, ms = .running code env k mc →
    ∀ n ∈ ctx.cert.nodes.toList, n.srcCode = code →
      ∀ site, nodeSite? ctx n = some site →
        ∀ d, n.callDepth? = some d →
          checkStackAllocNode ctx n = true →
          mc.host.stackSp = (x.initStackSp + UInt64.ofNat (4096 * d) + Proofs.signExt16 site.off) +
            UInt64.ofNat (align8 site.bytes)

def SimulationWith (K : KontSpec) (ctx : LowerCtx) (n : LowerNode) : Prop :=
  ∀ ks x ms ic cs, RelWith K ctx n ks x ms ic cs → AllocationReady ctx x ms →
    (∀ y, MonoStep ctx.source ctx.rodata ms (.halted y) →
      ∃ ic' z, IRSegs ctx.target ic ic' ∧ ic'.Ret z.retCode z.finalMem z.finalHost ∧
        CursorObsEq { x with privateRegion := fun _ => False } y z) ∧
    (∀ code env k mc, MonoStep ctx.source ctx.rodata ms (.running code env k mc) →
      ∃ j ∈ n.succs, ∃ n' ks' ic' cs', ctx.cert.nodes[j]? = some n' ∧
        StackSegs ctx.target (ic :: cs) (ic' :: cs') ∧
        RelWith K ctx n' ks' x (.running code env k mc) ic' cs')

abbrev Simulation := SimulationWith PlainK
abbrev SimulationFacts := SimulationWith (withFacts PlainK)

theorem rel_of_rebased {K : KontSpec} {ctx n ks x code env k mc ic cs}
    (hr : StateRelWith K ctx n ks { x with privateRegion := fun _ => False }
      (.running code env k (rebaseMach ic.env.stackSp mc)) ic cs) :
    RelWith K ctx n ks x (.running code env k mc) ic cs := by
  refine ⟨code, env, k, mc, rfl, ?_, hr⟩
  obtain ⟨c, e, kont, mach, he, _, _, _, _, _, _, _, hh, _⟩ := hr
  cases he
  exact ⟨rfl, rfl, rfl, hh.symm⟩

def ReachableFrontierAt (ctx : LowerCtx) (x : Input) : Prop :=
  ∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s → AllocationReady ctx x s

end LeanSVM.Compiler.LowerABIEndToEnd.Cursor
