/-
  LeanSVM.Verify.DslUnrollAttr

  `@[dsl_unroll]` marks a library combinator that `unroll_handler`, `unroll_entry`,
  `unroll_entry_flat` and the elaborators built on them unfold. An author then lists only the names
  they defined themselves. Put it on the definition of every combinator that has to disappear before
  lowering (`attribute [dsl_unroll] f` works for one defined elsewhere).
-/
import Lean

set_option autoImplicit false

namespace LeanSVM.Verify.DslUnroll

open Lean

initialize dslUnrollExt : SimplePersistentEnvExtension Name NameSet ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun imported =>
      imported.foldl (fun all names => names.foldl (fun all n => all.insert n) all) {}
    addEntryFn := fun all n => all.insert n
  }

initialize registerBuiltinAttribute {
  name := `dsl_unroll
  descr := "a combinator that the unroll_* elaborators unfold"
  add := fun decl _ _ => modifyEnv fun env => dslUnrollExt.addEntry env decl
}

/-- The names marked `@[dsl_unroll]` in this module and its imports. -/
def dslUnrollDecls : CoreM (Array Name) := do
  return (dslUnrollExt.getState (← getEnv)).toList.toArray

end LeanSVM.Verify.DslUnroll
