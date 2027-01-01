import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.ArgumentsMacro
import LeanSVM.Verify.PromiseWords

/-!
# `svm_call`: the words of `PromiseWords` under the names of an `accounts` declaration (`lean-svm#192`)

`svm_call Cancel accounts Impl.Cancel entry dispatch opcode 5 records receipt : Receipt` gives, for
`accounts Impl.Cancel := receipt, owner`, exactly this:

```lean
abbrev Cancel := Attempt dispatch 5 Impl.Cancel.count
abbrev Cancel.receipt (d : Cancel) := d.account Impl.Cancel.receipt Receipt.readBytes
abbrev Cancel.owner (d : Cancel) := d.account Impl.Cancel.owner id
abbrev Cancel.AtLeastThisManyAccounts : Prop := Attempt.AtLeast dispatch 5 Impl.Cancel.count
abbrev Cancel.ExactlyThisManyAccounts : Prop := Attempt.Exactly dispatch 5 Impl.Cancel.count
```

`AtLeastThisManyAccounts` says that no successful call is left out by the type: with fewer accounts it is refused.
`ExactlyThisManyAccounts` says that also with more it is refused; a promise names the one that holds.

With `passed markets : Market` at the end there is also
`abbrev Cancel.markets (d : Cancel) := d.passed Market.readBytes`, the accounts after the declared ones.

With `arguments CancelArgs` after the opcode, for `arguments CancelArgs := amount : u64` (`ArgumentsMacro`), there is
also `abbrev Cancel.amount (d : Cancel) := CancelArgs.amountIn d.ix`, one reader for each field of the data.

Binders after the name are passed on: `svm_call Deposit (kind : Goal) accounts .. opcode kind.op`. The two sentences
about the number of accounts then speak of every `kind`.
-/

set_option autoImplicit false

namespace LeanSVM.Verify
open LeanSVM

namespace PromiseSyntax
open Lean Elab Command

syntax (name := svmCall) "svm_call " ident (ppSpace bracketedBinder)* &" accounts " ident &" entry " term:max
  &" opcode " term:max (&" arguments " ident)? (&" records " (ident " : " ident),+)?
  (&" passed " ident " : " ident)? : command

/-- Names that an account or an argument cannot have, since `d.name` already means something. -/
private def taken : List Name :=
  [`c, `pid, `sg, `ix, `metas, `cpi, `linked, `returns, `enough, `fits, `opcode, `policy, `unlinked, `start, `ok,
    `after, `calls, `account, `accountAt, `passed, `OnlyChanges, `Distinct, `refused, `AtLeast, `Exactly]

/-- The full name of the declaration `decl` that the command `word` made: looks in the current namespace and the ones
around it, then in the open ones. -/
private def findDecl (word : String) (known : Name → Bool) (decl : Ident) : CommandElabM Name := do
  let rec outward : Name → List Name
    | .str p s => .str p s :: outward p
    | _ => [.anonymous]
  let opened := (← getOpenDecls).filterMap fun
    | .simple ns _ => some ns
    | .explicit .. => none
  match (outward (← getCurrNamespace)).map (· ++ decl.getId) |>.find? known with
  | some full => pure full
  | none => match (opened.map (· ++ decl.getId)).filter known |>.eraseDups with
    | [full] => pure full
    | hits => throwErrorAt decl "svm_call: no `{word} {decl.getId}` declaration, or more than one: {hits}"

@[command_elab svmCall] def elabSvmCall : CommandElab := fun stx => do
  let `(svmCall| svm_call $name:ident $binders* accounts $decl:ident entry $entry:term opcode $op:term
      $[arguments $data:ident]? $[records $[$recs:ident : $types:ident],*]?
      $[passed $rest:ident : $restType:ident]?) := stx
    | throwUnsupportedSyntax
  let table := Svm.AccountsMacro.accountsExt.getState (← getEnv)
  let full ← findDecl "accounts" table.contains decl
  let some names := table.find? full | unreachable!
  let recs : Array (TSyntax `ident) := recs.getD #[]
  let types : Array (TSyntax `ident) := types.getD #[]
  for r in recs do
    unless names.contains r.getId do throwErrorAt r "svm_call: `{r.getId}` is not an account of {full}"
  let count := mkCIdentFrom decl (full ++ `count)
  -- Positions taken from the source, so that declaration ranges exist and `#audit_check` can count them.
  let gen (cmd : CommandElabM (TSyntax `command)) : CommandElabM Unit := do
    let cmd ← withRef stx cmd
    elabCommand cmd
  -- For the readers the binders become implicit: the attempt names them.
  let mut args : Array (TSyntax `term) := #[]
  let mut implicit : Array (TSyntax ``Lean.Parser.Term.bracketedBinder) := #[]
  for b in binders do
    let `(bracketedBinder| ($xs:ident* : $t)) := b | throwErrorAt b "svm_call: write binders as (x : T)"
    for x in xs do args := args.push x
    implicit := implicit.push (← `(bracketedBinder| {$xs:ident* : $t}))
  let attempt : TSyntax `term ← `($name:ident $args*)
  let under (s : Name) := mkIdentFrom stx (name.getId ++ s) (canonical := true)
  gen `(command| abbrev $name:ident $binders* := Attempt $entry $op $count)
  for a in names do
    if taken.contains a then throwErrorAt decl "svm_call: an account cannot be called `{a}`"
    let read : TSyntax `term ← match recs.findIdx? (·.getId == a) with
      | some i => pure (mkIdentFrom types[i]! (types[i]!.getId ++ `readBytes))
      | none => `(id)
    let pos := mkCIdentFrom decl (full ++ a)
    gen `(command| abbrev $(under a):ident $implicit* (d : $attempt) := Attempt.account d $pos $read)
  if let (some rest, some t) := (rest, restType) then
    if taken.contains rest.getId || names.contains rest.getId then
      throwErrorAt rest "svm_call: `{rest.getId}` already means something"
    let read := mkIdentFrom t (t.getId ++ `readBytes)
    gen `(command| abbrev $(under rest.getId):ident $implicit* (d : $attempt) := Attempt.passed d $read)
  if let some data := data then
    let table := ArgumentsMacro.argumentsExt.getState (← getEnv)
    let full ← findDecl "arguments" table.contains data
    for (f, type) in (table.find? full).getD #[] do
      if taken.contains f then throwErrorAt data "svm_call: an argument cannot be called `{f}`"
      if names.contains f || rest.any (·.getId == f) then
        throwErrorAt data "svm_call: `{f}` is an argument and also names accounts; rename one of them"
      let read := mkCIdentFrom data (full ++ ArgumentsMacro.inName f)
      gen `(command| abbrev $(under f):ident $implicit* (d : $attempt) : $(mkCIdent type) := $read (Attempt.ix d))
  for (sentence, word) in
      [(`AtLeastThisManyAccounts, ``Attempt.AtLeast), (`ExactlyThisManyAccounts, ``Attempt.Exactly)] do
    let body : TSyntax `term ← `($(mkCIdent word) $entry $op $count)
    let body ← if binders.isEmpty then pure body else `(∀ $binders*, $body)
    gen `(command| abbrev $(under sentence):ident : Prop := $body)

end PromiseSyntax
end LeanSVM.Verify
