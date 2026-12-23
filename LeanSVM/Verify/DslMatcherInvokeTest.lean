import LeanSVM.Verify.DslMatcherInvoke
import LeanSVM.Verify.DslTrailAndMatcherTest

/-!
# LeanSVM.Verify.DslMatcherInvokeTest

`invokeMatcher` on serialized transactions: it calls a program that passes the check, and calls nothing
otherwise.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslMatcherInvokeTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslTrailAndMatcher LeanSVM.Verify.DslTrailAndMatcherTest

/-- The called program writes 7 at the start of the matcher context. -/
private def called (context : AccountView) : (Ptr → UInt8) → CpiInvocation → UInt64 × (Ptr → UInt8) :=
  fun mem _ => (0, memWriteU64 mem (AccountView.dataPtr context) 7)

/-- Account `matcher` as the program and account `context` as its context, in the transaction of `c`. -/
private def runOn (c : Chain) (matcher context : Nat) : SvmState × SvmStep Unit :=
  let specs := txAccSpecs c sameOwnerMetas [kOwner]
  let ix := afterAccsPtr ACC_MEM_LO specs + 8
  let s := { serializeTx c sameOwnerMetas [kOwner] demoIx kPid with
    cpiHandler := called (accPtr ACC_MEM_LO specs context) }
  (s, invokeMatcher 112 (accPtr ACC_MEM_LO specs matcher) (accPtr ACC_MEM_LO specs context) []
    ⟨ix, 16⟩ (ix + 16) 77 s)

private def firstWord (c : Chain) (s : SvmState) : UInt64 :=
  s.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c sameOwnerMetas [kOwner]) 5))

/-- **Kernel witness.** The matcher of the transaction passes the check and is called. -/
theorem matcher_called : (match runOn chainFresh 4 5 with
    | (before, .ok _ after) => firstWord chainFresh before == 0 && firstWord chainFresh after == 7
    | (_, .err _ _) => false) = true := by decide +kernel

/-- **Kernel witness.** The same matcher, not executable: the error of the call, and nothing was called. -/
theorem not_executable_refused : (match runOn chainNonExec 4 5 with
    | (_, .err code after) => code == 77 && firstWord chainNonExec after == 0 && after.cpiTrace.isEmpty
    | (_, .ok _ _) => false) = true := by decide +kernel

/-- **Kernel witness.** A context that the matcher does not own (account 2): refused the same way. -/
theorem foreign_context_refused : (match runOn chainFresh 4 2 with
    | (_, .err code after) => code == 77 && after.cpiTrace.isEmpty
    | (_, .ok _ _) => false) = true := by decide +kernel

end LeanSVM.Verify.DslMatcherInvokeTest

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslMatcherInvokeTest."
