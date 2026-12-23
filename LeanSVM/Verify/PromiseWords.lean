import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.Transaction

/-!
# Words for promises about one instruction (`lean-svm#192`)

`Attempt entry op n` is one attempted call: any chain, program id, signers and data whose first byte is `op`, any
list of at least `n` accounts, which may repeat, and any behaviour of called programs that the Solana rules allow
(the same as `EntryStep.ours`). Not covered: a call that another program makes into this one, and what the other
instructions of the same transaction do.

`d.ok` says the call succeeds. `d.after` is the chain right after it, or `d.c` if it is refused, since Solana then
undoes everything. An account with 0 lamports is still there in `d.after`; Solana removes it when the whole
transaction ends.

`svm_call Cancel accounts Impl.Cancel entry dispatch opcode 5 records receipt : Receipt` gives, for
`accounts Impl.Cancel := receipt, owner`, exactly this:

```lean
abbrev Cancel := Attempt dispatch 5 Impl.Cancel.count
abbrev Cancel.receipt (d : Cancel) := d.account Impl.Cancel.receipt Receipt.readBytes
abbrev Cancel.owner (d : Cancel) := d.account Impl.Cancel.owner id
abbrev Cancel.AtLeastTheseAccounts : Prop := Attempt.AtLeast dispatch 5 Impl.Cancel.count
abbrev Cancel.ExactlyTheseAccounts : Prop := Attempt.Exactly dispatch 5 Impl.Cancel.count
```

`AtLeastTheseAccounts` says that no successful call is left out by the type: with fewer accounts it is refused.
`ExactlyTheseAccounts` says that also with more it is refused; a promise names the one that holds.

Binders after the name are passed on: `svm_call Deposit (kind : Goal) accounts .. opcode kind.op`.
-/

set_option autoImplicit false

namespace LeanSVM.Verify
open LeanSVM

/-- One attempted call of the program `entry` whose data starts with `op`, with at least `n` accounts. -/
structure Attempt (entry : Ptr → SolanaM Unit) (op : UInt8) (n : Nat) where
  c : Chain
  pid : Pubkey
  sg : List Pubkey
  ix : ByteArray
  metas : List TxAccMeta
  /-- What the called programs do, which of them have their writes copied back, and what they return. -/
  cpi : VerifyCpiHandler
  linked : List (List UInt8)
  returns : (UInt64 → UInt8) → CpiInvocation → Option (List UInt8 × List UInt8)
  enough : n ≤ metas.length
  /-- The size limits of Solana. -/
  fits : AgaveTxBounds c metas sg ix
  opcode : 0 < ix.size ∧ byteArrayRead ix 0 = op
  /-- Called programs obey the Solana rules. -/
  policy : CpiPolicyNested pid cpi
  unlinked : PinnedUnlinked linked

/-- One account of an attempted call, before and after it. `R` is the record type its data is read as. -/
structure AttemptAccount (R : Type) where
  key : Pubkey
  signed : Prop
  writable : Prop
  old : ChainAcct
  new : ChainAcct
  read : ByteArray → R

namespace AttemptAccount
variable {R : Type} (a : AttemptAccount R)

/-- The record before and after the call. -/
def before : R := a.read a.old.data
def after : R := a.read a.new.data

/-- The account exists, and only its data changes, not the length: same owner, same lamports. -/
def OnlyDataChanges : Prop :=
  a.old.lamports ≠ 0 ∧ a.new = { a.old with data := a.new.data } ∧ a.new.data.size = a.old.data.size

end AttemptAccount

namespace Attempt
variable {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n)

/-- The state of the machine when the program starts. -/
def start : SvmState :=
  { serializeTxWithCpi d.c d.metas d.sg d.ix d.pid d.cpi with
    linkedCalleeProgs := d.linked, cpiReturnDataHandler := d.returns }

/-- The call succeeds. -/
def ok : Prop := ∃ post, entry ACC_MEM_LO d.start = .ok () post

/-- The chain right after the call. A refused call changes nothing. -/
def after : Chain :=
  match entry ACC_MEM_LO d.start with
  | .ok _ post => commitIx d.c d.metas d.sg post
  | .err _ _ => d.c

/-- The calls of other programs that a successful call made, in order. -/
def calls : List CpiCall :=
  match entry ACC_MEM_LO d.start with
  | .ok _ post => post.cpiCalls
  | .err _ _ => []

/-- The account in position `i`. -/
def account {R : Type} (i : Fin n) (read : ByteArray → R) : AttemptAccount R :=
  let m := d.metas[i.val]'(Nat.lt_of_lt_of_le i.isLt d.enough)
  { key := m.key, signed := m.key ∈ d.sg, writable := metaIsWritable d.metas m.key = true,
    old := d.c.acctOrEmpty m.key, new := d.after.acctOrEmpty m.key, read }

/-- Every address that is not in `keys` holds what it held, with an account or without. -/
def OnlyChanges (keys : List Pubkey) : Prop := ∀ k, k ∉ keys → d.after.acctOrEmpty k = d.c.acctOrEmpty k

/-- A refused call changes nothing. True for every program, from the definition of `after`. -/
theorem refused (no : ¬ d.ok) : d.after = d.c := by
  unfold after
  split
  · next post run => exact absurd ⟨post, run⟩ no
  · rfl

/-- A call with fewer than `n` accounts is refused. -/
def AtLeast (entry : Ptr → SolanaM Unit) (op : UInt8) (n : Nat) : Prop :=
  ∀ d : Attempt entry op 0, d.ok → n ≤ d.metas.length

/-- A call with another number of accounts than `n` is refused. -/
def Exactly (entry : Ptr → SolanaM Unit) (op : UInt8) (n : Nat) : Prop :=
  ∀ d : Attempt entry op 0, d.ok → d.metas.length = n

end Attempt

namespace PromiseSyntax
open Lean Elab Command

syntax (name := svmCall) "svm_call " ident (ppSpace bracketedBinder)* &" accounts " ident &" entry " term:max
  &" opcode " term:max (&" records " (ident " : " term),+)? : command

/-- Names that an account cannot have, since `d.name` already means something. -/
private def taken : List Name :=
  [`c, `pid, `sg, `ix, `metas, `cpi, `linked, `returns, `enough, `fits, `opcode, `policy, `unlinked, `start, `ok,
    `after, `calls, `account, `OnlyChanges, `refused, `AtLeast, `Exactly]

@[command_elab svmCall] def elabSvmCall : CommandElab := fun stx => do
  let `(svmCall| svm_call $name:ident $binders* accounts $decl:ident entry $entry:term opcode $op:term
      $[records $[$recs:ident : $types:term],*]?) := stx | throwUnsupportedSyntax
  let table := Svm.AccountsMacro.accountsExt.getState (← getEnv)
  -- Look in the current namespace and the ones around it, then in the open ones.
  let rec outward : Name → List Name
    | .str p s => .str p s :: outward p
    | _ => [.anonymous]
  let opened := (← getOpenDecls).filterMap fun
    | .simple ns _ => some ns
    | .explicit .. => none
  let full ← match (outward (← getCurrNamespace)).map (· ++ decl.getId) |>.find? table.contains with
    | some full => pure full
    | none => match (opened.map (· ++ decl.getId)).filter table.contains |>.eraseDups with
      | [full] => pure full
      | hits => throwErrorAt decl "svm_call: no `accounts {decl.getId}` declaration, or more than one: {hits}"
  let some names := table.find? full | unreachable!
  let recs : Array (TSyntax `ident) := recs.getD #[]
  let types : Array (TSyntax `term) := (types.map (·.map (⟨·.raw⟩))).getD #[]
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
      | some i => do
        let `($t:ident) := types[i]! | throwErrorAt types[i]! "svm_call: name a record type"
        pure (mkIdentFrom t (t.getId ++ `readBytes))
      | none => `(id)
    let pos := mkCIdentFrom decl (full ++ a)
    gen `(command| abbrev $(under a):ident $implicit* (d : $attempt) := Attempt.account d $pos $read)
  for (sentence, word) in [(`AtLeastTheseAccounts, ``Attempt.AtLeast), (`ExactlyTheseAccounts, ``Attempt.Exactly)] do
    let body : TSyntax `term ← `($(mkCIdent word) $entry $op $count)
    let body ← if binders.isEmpty then pure body else `(∀ $binders*, $body)
    gen `(command| abbrev $(under sentence):ident : Prop := $body)

end PromiseSyntax
end LeanSVM.Verify
