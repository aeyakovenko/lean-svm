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
ELF bytes. The leading `accounts` token is parsed via `nonReservedSymbol ... true`, so `accounts`
is never reserved as a global keyword and remains usable as an ordinary identifier or binder.
-/

set_option autoImplicit false

namespace LeanSVM.Svm.AccountsMacro

open Lean Parser Elab Command

/-- The account names of every `accounts` declaration, in order, by the full name of the declaration. `svm_call`
reads them. -/
initialize accountsExt : SimplePersistentEnvExtension (Name × Array Name) (NameMap (Array Name)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (k, v) => m.insert k v
    addImportedFn := fun es => es.foldl (fun m a => a.foldl (fun m (k, v) => m.insert k v) m) {}
  }

/-- Non-reserving command parser for `accounts <Name> := <id1>, <id2>, ...`. -/
@[command_parser]
def accountsCmd : Parser :=
  leadingNode `LeanSVM.Svm.AccountsMacro.accountsCmd maxPrec <|
    nonReservedSymbol "accounts " true >>
    ident >>
    symbol " := " >>
    sepBy ident ", "

/-- Elaborator for `accounts <Name> := <id1>, <id2>, ...`. -/
@[command_elab accountsCmd]
def elabAccountsCmd : CommandElab := fun stx => do
  let name : Ident := ⟨stx[1]⟩
  let elems := stx[3].getSepArgs
  if elems.isEmpty then
    throwError "accounts: expected at least one account name"
  let mut seen : Std.HashSet Name := {}
  for rawId in elems do
    let id : Ident := ⟨rawId⟩
    let nm := id.getId
    if !nm.isAtomic then
      throwErrorAt id "accounts: account name '{nm}' must be a simple identifier"
    if nm == `count then
      throwErrorAt id "accounts: account name 'count' is reserved"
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
    let id : Ident := ⟨elems[idx]!⟩
    let iLit := Syntax.mkNumLit (toString idx)
    cmds := cmds.push (← `(command| @[reducible] def $id : Fin $nLit := $iLit))
  cmds := cmds.push (← `(command| end $name))
  elabCommand (mkNullNode cmds)
  let full := (← getCurrNamespace) ++ name.getId
  modifyEnv fun env => accountsExt.addEntry env (full, elems.map (·.getId))

end LeanSVM.Svm.AccountsMacro
