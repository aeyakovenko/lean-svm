import Lean

/-!
# LeanSVM.Svm.AccountsMacro

Declarative `accounts` command (`lean-svm#179`) for naming the accounts of a handler as
`@[reducible]` constants of `Fin n`:

```lean
accounts CloseEscrow := escrow, owner, dest
```

expands to:

```lean
namespace CloseEscrow
abbrev count : Nat := 3
@[reducible] def escrow : Fin 3 := 0
@[reducible] def owner  : Fin 3 := 1
@[reducible] def dest   : Fin 3 := 2
end CloseEscrow
```

Because `count` is an `abbrev` and each account index is `@[reducible]`, handlers written with
named constants reduce identically to `Fin n` numerals in `dsl_entry`, proofs, and compiled sBPF
ELF bytes.
-/

set_option autoImplicit false

namespace LeanSVM.Svm.AccountsMacro

open Lean Elab Command

/-- Declare named `@[reducible]` `Fin n` account indices inside a fresh namespace. -/
elab "accounts " name:ident " := " ids:ident,* : command => do
  let elems := ids.getElems
  if elems.isEmpty then
    throwError "accounts: expected at least one account name"
  let mut seen : Std.HashSet Name := {}
  for id in elems do
    let nm := id.getId
    if !nm.isAtomic then
      throwErrorAt id "accounts: account name '{nm}' must be a simple identifier"
    if seen.contains nm then
      throwErrorAt id "accounts: duplicate account name '{nm}'"
    seen := seen.insert nm
  let n := elems.size
  let nLit := Syntax.mkNumLit (toString n)
  let countId := mkIdent `count
  let mut cmds : Array Syntax := #[]
  cmds := cmds.push (← `(command| namespace $name))
  cmds := cmds.push (← `(command| abbrev $countId : Nat := $nLit))
  for idx in [:n] do
    let id := elems[idx]!
    let iLit := Syntax.mkNumLit (toString idx)
    cmds := cmds.push (← `(command| @[reducible] def $id : Fin $nLit := $iLit))
  cmds := cmds.push (← `(command| end $name))
  elabCommand (mkNullNode cmds)

end LeanSVM.Svm.AccountsMacro
