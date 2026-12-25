import LeanSVM.Svm.Checker
import LeanSVM.Svm.CheckerCreateFixtures.Program
import LeanSVM.Svm.CheckerHandlerFixtures.Program
import LeanSVM.Svm.CheckerHiddenFixtures.Program
import LeanSVM.Svm.CheckerUnlistedFixtures.Program

/-!
`#impl_check` (`lean-svm#251`): a program with declared handlers passes. It refuses a program with a hidden step in
`Impl`, one with code in a module that is not listed, one without anything in `Impl`, and an entry that is not in a
listed module.
-/
set_option autoImplicit false

#impl_check LeanSVM.Svm.CheckerCreateFixtures LeanSVM.Svm.CheckerCreateFixtures.Program.entry
  [LeanSVM.Svm.CheckerCreateFixtures.Program]

open LeanSVM.Svm.Checker Lean in
/-- The errors of a program must be exactly these, each named by a part of its text. -/
def refuses (pfx entry : Name) (deployed : List Name) (parts : List String) : Elab.Command.CommandElabM Unit := do
  let errors ← collectImplErrors pfx entry deployed
  let named (e part : String) : Bool := (e.splitOn part).length > 1
  unless !parts.isEmpty && parts.all (fun part => errors.any (named · part)) &&
      errors.all (fun e => parts.any (named e)) do
    throwError "expected errors with {parts}, got {errors}"

#eval refuses `LeanSVM.Svm.CheckerHiddenFixtures `LeanSVM.Svm.CheckerHiddenFixtures.Program.entry
  [`LeanSVM.Svm.CheckerHiddenFixtures.Program]
  ["Impl.count reaches forbidden constant LeanSVM.Verify.storePubkeyAt",
   "Impl.count._hidden.mk reaches forbidden constant LeanSVM.storeU64"]

#eval refuses `LeanSVM.Svm.CheckerUnlistedFixtures `LeanSVM.Svm.CheckerUnlistedFixtures.Program.entry
  [`LeanSVM.Svm.CheckerUnlistedFixtures.Program]
  ["Program imports LeanSVM.Svm.CheckerUnlistedFixtures.Elsewhere, which is not on the list",
   "Elsewhere is neither in Impl", "Program.entry reaches forbidden constant"]

#eval refuses `LeanSVM.Svm.CheckerHandlerFixtures `LeanSVM.Svm.CheckerHandlerFixtures.Program.stampEntry
  [`LeanSVM.Svm.CheckerHandlerFixtures.Program] ["no declaration under"]

#eval refuses `LeanSVM.Svm.CheckerCreateFixtures `LeanSVM.Svm.CheckerCreateFixtures.Program.entry []
  ["Program.entry is in LeanSVM.Svm.CheckerCreateFixtures.Program, which is not listed",
   "Program is neither in Impl"]
