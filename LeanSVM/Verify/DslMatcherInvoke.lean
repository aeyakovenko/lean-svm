import LeanSVM.Verify.DslTrailAndMatcher
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslMatcherInvoke

What `invokeMatcher` guarantees: a successful run called a program that passed the check, and any other
program is refused before the call.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslTrailAndMatcher

open LeanSVM LeanSVM.Verify

variable {reserve : UInt64} {matcherProg matcherCtx : AccountView} {roAccs : List AccountView} {ix : ByteSlice}
  {pid : Ptr} {err : UInt64} {s t : SvmState}

/-- So everything below also holds for `invokeMatcher1`. -/
theorem invokeMatcher1_eq : invokeMatcher1 matcherProg matcherCtx ix pid err =
    invokeMatcher 112 matcherProg matcherCtx [] ix pid err := rfl

/-- A successful run: the program passed the check, and the call started in the same state. -/
theorem invokeMatcher_ok_iff : invokeMatcher reserve matcherProg matcherCtx roAccs ix pid err s = .ok () t ↔
    MatcherAllowed s matcherProg matcherCtx pid ∧
      sendMatcher reserve matcherProg matcherCtx roAccs ix s = .ok () t := by
  unfold invokeMatcher
  rw [bind_ok_iff]
  constructor
  · rintro ⟨_, _, check, sent⟩
    obtain ⟨rfl, allowed⟩ := (checkMatcher_ok_iff ..).mp check
    exact ⟨allowed, sent⟩
  · rintro ⟨allowed, sent⟩
    exact ⟨(), s, (checkMatcher_ok_iff ..).mpr ⟨rfl, allowed⟩, sent⟩

/-- Any other program is refused with `err` in the unchanged state, so nothing was called. -/
theorem invokeMatcher_refused (other : ¬ MatcherAllowed s matcherProg matcherCtx pid) :
    invokeMatcher reserve matcherProg matcherCtx roAccs ix pid err s = .err err s := by
  unfold invokeMatcher
  simp only [Bind.bind, SolanaM.bind, checkMatcher_refused other]

/-- The call changes nothing outside the matcher context, whatever the called program does. -/
theorem invokeMatcher_frame (setup : MatcherCpiSetup s reserve matcherCtx roAccs)
    (run : invokeMatcher reserve matcherProg matcherCtx roAccs ix pid err s = .ok () t) :
    ∀ x : Ptr, OutsideMatcherCtx s matcherCtx x → t.mem x = s.mem x :=
  (matcherCpi_frame setup (invokeMatcher_ok_iff.mp run).2).2.2.2

end LeanSVM.Verify.DslTrailAndMatcher

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslTrailAndMatcher."
