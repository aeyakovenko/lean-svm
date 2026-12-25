import LeanSVM.Compiler.FrontendDischarge
import LeanSVM.Compiler.MeaningSame
import LeanSVM.Compiler.MeaningArith

/-!
The certificate's front-end record from a source correspondence alone, for a program whose compiler
has no private memory: there the load conditions are not asked (lean-svm#173).
-/

set_option autoImplicit false

namespace LeanSVM.Compiler.Meaning

open LeanSVM LeanSVM.Compiler
open LeanSVM.Compiler.LowerSemantics
open LeanSVM.Compiler.ExecutionContract
open LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.EntrypointSemantics
open LeanSVM.Compiler.LowerReachEndToEnd
open LeanSVM.Compiler.StrictElfDischargeCursor
open LeanSVM.Compiler.FrontendDischarge (NeverErr0)

theorem namedFrontendTcb_of_correspondence {c : FullCursorReplayCertificate} {f : Entrypoint}
    (hCorr : SourceCorrespondenceOn
      (fun x s => RuntimeInputContract x s ∧ x.initStackSp = sbpfInitStackSp)
      f c.lowerReplay.monoProg c.lowerReplay.rodata)
    (hNoPriv : checkNoPrivate c.lowerReplay.ctx = true)
    (hFast : (checkNoAllocOrClockWith c.lowerReplay.regFacts.cert c.lowerReplay.ctx &&
      c.cursorBundle.loads.allowedStackLoadNodes.isEmpty &&
      c.cursorBundle.loads.allowedStackShaNodes.isEmpty) = true)
    (hNoAlloc : monoProgHasNoStackAlloc c.lowerReplay.monoProg = true)
    (hErr : NeverErr0 (f ACC_MEM_LO)) :
    NamedFrontendTcb c f where
  sourceCorrespondence := hCorr.orRefuses
  boundaryAddrs := fun h => absurd (hNoPriv.symm.trans h) (by decide)
  monoTrackable := fun h => absurd (hFast.symm.trans h) (by decide)
  srcBumpReady := fun h => absurd (hNoAlloc.symm.trans h) (by decide)
  extraSyscalls := fun h => absurd (hNoPriv.symm.trans h) (by decide)
  errNonZero := fun _ s errCode post _ _ h => hErr s errCode post h

end LeanSVM.Compiler.Meaning
