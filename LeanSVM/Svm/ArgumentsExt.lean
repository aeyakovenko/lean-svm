import Lean

/-!
# LeanSVM.Svm.ArgumentsExt

What the commands record about instruction arguments (`lean-svm#246`). Only Lean is imported, so that `#audit_check`
can read it.
-/

set_option autoImplicit false

namespace LeanSVM.Svm.Arguments
open Lean

/-- The type of one argument. -/
inductive Kind where
  | u8 | u64 | pubkey
  deriving DecidableEq, Inhabited, Repr

def Kind.width : Kind → Nat
  | .u8 => 1
  | .u64 => 8
  | .pubkey => 32

/-- One line of an `arguments` declaration: `count` is the length of an array, and 0 for a single value. -/
structure Field where
  name : Name
  kind : Kind
  off : Nat
  count : Nat
  deriving Inhabited, Repr

/-- The number of bytes that the field takes. -/
def Field.bytes (f : Field) : Nat := f.kind.width * max 1 f.count

/-- A persistent table by name. -/
abbrev Table (α : Type) := SimplePersistentEnvExtension (Name × α) (NameMap α)

private def table {α : Type} [Inhabited α] (name : Name) : IO (Table α) :=
  registerSimplePersistentEnvExtension {
    name
    addEntryFn := fun m (k, v) => m.insert k v
    addImportedFn := fun es => es.foldl (fun m a => a.foldl (fun m (k, v) => m.insert k v) m) {}
  }

/-- The fields of every `arguments` declaration, by its full name. -/
initialize layoutExt : Table (Array Field) ← table `LeanSVM.Svm.Arguments.layoutExt

/-- The calls that `svm_call` made with arguments, and their fields. `#audit_check` reads them. -/
initialize callExt : Table (Array Field) ← table `LeanSVM.Svm.Arguments.callExt

/-- The definitions that `arguments` and `svm_call` make. `#audit_check` does not take them for reads that the author
wrote, nor for code that the author left unused. -/
initialize madeExt : Table Unit ← table `LeanSVM.Svm.Arguments.madeExt

end LeanSVM.Svm.Arguments
