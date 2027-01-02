import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.Arguments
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

With `arguments DepositArgs` after the accounts there is, for every field of that `arguments` declaration,
`abbrev Deposit.amount (d : Deposit) := byteArrayReadU64 d.ix 1` (an array takes an index below its length:
`d.price i`), and `d.DataComplete` and `d.DataExact`: the data has at least, or exactly, the declared length.
A promise needs one of the two, or a premise that gives it: every byte past the end of the data reads as 0
(`byteArrayRead`), so without it `d.amount` of a call with short data is the number made of the bytes that are
there, with 0 for the others.

With `passed markets : Market` at the end there is also
`abbrev Cancel.markets (d : Cancel) := d.passed Market.readBytes`, the accounts after the declared ones.

Binders after the name are passed on: `svm_call Deposit (kind : Goal) accounts .. opcode kind.op`. The two sentences
about the number of accounts then speak of every `kind`.
-/

set_option autoImplicit false

namespace LeanSVM.Verify
open LeanSVM

namespace PromiseSyntax
open Lean Elab Command

syntax (name := svmCall) "svm_call " ident (ppSpace bracketedBinder)* &" accounts " ident
  (&" arguments " ident)? &" entry " term:max &" opcode " term:max (&" records " (ident " : " ident),+)?
  (&" passed " ident " : " ident)? : command

/-- Names that an account cannot have, since `d.name` already means something. -/
private def taken : List Name :=
  [`c, `pid, `sg, `ix, `metas, `cpi, `linked, `returns, `enough, `fits, `opcode, `policy, `unlinked, `start, `ok,
    `after, `calls, `account, `accountAt, `passed, `OnlyChanges, `Distinct, `refused, `AtLeast, `Exactly,
    `DataComplete, `DataExact, `AtLeastThisManyAccounts, `ExactlyThisManyAccounts]

@[command_elab svmCall] def elabSvmCall : CommandElab := fun stx => do
  let `(svmCall| svm_call $name:ident $binders* accounts $decl:ident $[arguments $layout:ident]? entry $entry:term
      opcode $op:term $[records $[$recs:ident : $types:ident],*]? $[passed $rest:ident : $restType:ident]?) := stx
    | throwUnsupportedSyntax
  let table := Svm.AccountsMacro.accountsExt.getState (← getEnv)
  -- Look in the current namespace and the ones around it, then in the open ones.
  let rec outward : Name → List Name
    | .str p s => .str p s :: outward p
    | _ => [.anonymous]
  let opened := (← getOpenDecls).filterMap fun
    | .simple ns _ => some ns
    | .explicit .. => none
  let namespaces := outward (← getCurrNamespace)
  let find (kind : String) (id : Ident) (declared : Name → Bool) : CommandElabM Name := do
    match namespaces.map (· ++ id.getId) |>.find? declared with
    | some full => pure full
    | none => match (opened.map (· ++ id.getId)).filter declared |>.eraseDups with
      | [full] => pure full
      | hits => throwErrorAt id "svm_call: no `{kind} {id.getId}` declaration, or more than one: {hits}"
  let full ← find "accounts" decl table.contains
  let some names := table.find? full | unreachable!
  let layouts := Svm.Arguments.layoutExt.getState (← getEnv)
  let fields : Array Svm.Arguments.Field ← match layout with
    | some id => pure ((layouts.find? (← find "arguments" id layouts.contains)).getD #[])
    | none => pure #[]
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
  if let some layout := layout then
    let data : TSyntax `term ← `($(mkCIdent ``Attempt.ix) d)
    let mut readers : Array Name := #[]
    for f in fields do
      if taken.contains f.name || names.contains f.name || recs.any (·.getId == f.name) ||
          rest.any (·.getId == f.name) then
        throwErrorAt layout "svm_call: an argument cannot be called `{f.name}`: `d.{f.name}` already means something"
      let read := mkCIdent <| match f.kind with
        | .u8 => ``byteArrayRead
        | .u64 => ``byteArrayReadU64
        | .pubkey => ``byteArrayReadPubkey
      let off : Term := quote f.off
      if f.count == 0 then
        gen `(command| abbrev $(under f.name):ident $implicit* (d : $attempt) := $read $data $off)
      else
        let width : Term := quote f.kind.width
        -- a bound, not a `Fin`: the numeral 3 of `Fin 3` is 0
        let count : Term := quote f.count
        gen `(command| abbrev $(under f.name):ident $implicit* (d : $attempt) (i : Nat) (_h : i < $count := by omega) :=
          $read $data ($off + $width * i))
      readers := readers.push ((← getCurrNamespace) ++ name.getId ++ f.name)
    let total : Term := quote (fields.foldl (fun m f => max m (f.off + f.bytes)) 0)
    gen `(command| abbrev $(under `DataComplete):ident $implicit* (d : $attempt) : Prop := $total ≤ ($data).size)
    gen `(command| abbrev $(under `DataExact):ident $implicit* (d : $attempt) : Prop := ($data).size = $total)
    let call := (← getCurrNamespace) ++ name.getId
    modifyEnv fun env => readers.foldl (fun env r => Svm.Arguments.madeExt.addEntry env (r, ()))
      (Svm.Arguments.callExt.addEntry env (call, fields))
  for (sentence, word) in
      [(`AtLeastThisManyAccounts, ``Attempt.AtLeast), (`ExactlyThisManyAccounts, ``Attempt.Exactly)] do
    let body : TSyntax `term ← `($(mkCIdent word) $entry $op $count)
    let body ← if binders.isEmpty then pure body else `(∀ $binders*, $body)
    gen `(command| abbrev $(under sentence):ident : Prop := $body)

end PromiseSyntax
end LeanSVM.Verify
