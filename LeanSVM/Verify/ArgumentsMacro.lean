import LeanSVM.Verify.DslPubkeyQuery

/-!
# `arguments`: the layout of an instruction's data, declared once (`lean-svm#246`)

```lean
arguments BurnArgs := amount : u64, kind : u8, source : pubkey @ 12
```

names what follows the opcode, which is byte 0. A field starts where the one before it ends (the first at byte 1), or at
the byte after `@`. For each field it gives the reader of the handler and the reader of a promise, from the same number,
and checks by `rfl` that the first evaluates to the second:

```lean
abbrev BurnArgs.size : UInt64 := 44                         -- the end of the last field
abbrev BurnArgs.amount : Query ι l UInt64 := Query.arg 1 -- in a handler: `let amount ← BurnArgs.amount`
abbrev BurnArgs.amountIn (ix : ByteArray) : UInt64 := byteArrayReadU64 ix 1
```

`svm_call .. arguments BurnArgs` then has `d.amount` for `BurnArgs.amountIn d.ix`.

The readers are `Query.arg` for `u64`, `DslPubkeyQuery.argPubkey` for `pubkey` and `Query.argByteAt` for `u8`, so the
program is the same as with the numbers written by hand, and a `u64` or `pubkey` that is past the data length of the
handler does not compile. Data whose layout depends on its values, such as a list of orders, has no such declaration.
-/

set_option autoImplicit false

namespace LeanSVM.Verify.ArgumentsMacro
open Lean Parser Elab Command

/-- The fields of every `arguments` declaration with the types of their values, by the full name of the declaration.
`svm_call` reads them. -/
initialize argumentsExt : SimplePersistentEnvExtension (Name × Array (Name × Name)) (NameMap (Array (Name × Name))) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (k, v) => m.insert k v
    addImportedFn := fun es => es.foldl (fun m a => a.foldl (fun m (k, v) => m.insert k v) m) {}
  }

/-- The reader of a promise for the field `f`, next to the one of the handler. -/
def inName (f : Name) : Name := f.appendAfter "In"

def argumentField : Parser := leading_parser
  ident >> " : " >> ident >> optional (" @ " >> numLit)

/-- `arguments <Name> := <field> : <u8 | u64 | pubkey> [@ <byte>], ...`. The word is not reserved. -/
@[command_parser]
def argumentsCmd : Parser :=
  leadingNode `LeanSVM.Verify.ArgumentsMacro.argumentsCmd maxPrec <|
    nonReservedSymbol "arguments " true >> ident >> symbol " := " >> sepBy1 argumentField ", "

/-- Solana gives no instruction more data than this. -/
private def maxData : Nat := 10240

@[command_elab argumentsCmd]
def elabArgumentsCmd : CommandElab := fun stx => do
  let name : Ident := ⟨stx[1]⟩
  let mut fields : Array (Name × Name) := #[]
  let mut spans : Array (Name × Nat × Nat) := #[]
  let mut next := 1
  let mut size := 1
  let mut cmds : Array Syntax := #[← `(command| namespace $name)]
  for d in stx[3].getSepArgs do
    let id : Ident := ⟨d[0]⟩
    let f := id.getId
    unless f.isAtomic do throwErrorAt id "arguments: the name `{f}` must be a simple identifier"
    if f == `size then throwErrorAt id "arguments: the name `size` is reserved"
    if fields.any (·.1 == f) then throwErrorAt id "arguments: there are two fields `{f}`"
    let (width, type) ← match d[2].getId with
      | `u8 => pure (1, ``UInt8)
      | `u64 => pure (8, ``UInt64)
      | `pubkey => pure (32, ``Pubkey)
      | t => throwErrorAt d[2] "arguments: a field is a `u8`, a `u64` or a `pubkey`, not `{t}`"
    let off := if d[3].isNone then next else d[3][1].toNat
    if off == 0 then throwErrorAt d[3] "arguments: byte 0 is the opcode, so no field starts there"
    if off + width > maxData then
      throwErrorAt d "arguments: `{f}` ends at byte {off + width}, and instruction data has at most {maxData}"
    if let some (g, o, w) := spans.find? fun (_, o, w) => off < o + w && o < off + width then
      throwErrorAt d "arguments: `{f}` takes bytes {off} to {off + width - 1}, and `{g}` takes {o} to {o + w - 1}"
    fields := fields.push (f, type)
    spans := spans.push (f, off, width)
    next := off + width
    size := max size next
    let o := Syntax.mkNumLit (toString off)
    let fitEnd := Syntax.mkNumLit (toString next)
    let here := mkIdentFrom id (inName f)
    let ty := mkCIdent type
    -- callers may name these: `BurnArgs.amount (l := 9)`
    let l := mkIdent `l; let fit := mkIdent `fit; let most := mkIdent `most
    cmds := cmds ++ (← match width with
      | 1 => do pure #[
          ← `(command| abbrev $id {ι : Type} {$l : Nat} : Query ι $l $ty := Query.argByteAt $o),
          ← `(command| abbrev $here (ix : ByteArray) : $ty := byteArrayRead ix $o),
          ← `(command| example {ι : Type} {l : Nat} (x : Query.Inputs ι) :
              ($id ($l := l)).eval x = .ok ($here x.ix) := rfl)]
      | 8 => do pure #[
          ← `(command| abbrev $id {ι : Type} {$l : Nat} ($fit : $fitEnd ≤ $l := by decide) : Query ι $l $ty :=
              Query.arg $o $fit),
          ← `(command| abbrev $here (ix : ByteArray) : $ty := byteArrayReadU64 ix $o),
          ← `(command| example {ι : Type} {l : Nat} (x : Query.Inputs ι) (fit : $fitEnd ≤ l) :
              ($id fit).eval x = .ok ($here x.ix) := rfl)]
      | _ => do pure #[
          ← `(command| abbrev $id {ι : Type} {$l : Nat} ($fit : $fitEnd ≤ $l := by decide)
              ($most : $l ≤ 10240 := by decide) : Query ι $l $ty := DslPubkeyQuery.argPubkey $o $fit $most),
          ← `(command| abbrev $here (ix : ByteArray) : $ty := byteArrayReadPubkey ix $o),
          ← `(command| example {ι : Type} {l : Nat} (x : Query.Inputs ι) (fit : $fitEnd ≤ l)
              (most : l ≤ 10240) : ($id fit most).eval x = .ok ($here x.ix) := rfl)])
  cmds := cmds.push (← `(command| abbrev $(mkIdentFrom name `size) : UInt64 := $(Syntax.mkNumLit (toString size))))
  cmds := cmds.push (← `(command| end $name))
  elabCommand (mkNullNode cmds)
  let full := (← getCurrNamespace) ++ name.getId
  modifyEnv fun env => argumentsExt.addEntry env (full, fields)

end LeanSVM.Verify.ArgumentsMacro
