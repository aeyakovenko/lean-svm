import LeanSVM.Svm.ArgumentsExt
import LeanSVM.Verify.DslPubkeyQuery

/-!
# LeanSVM.Verify.Arguments

The layout of the instruction data, declared once (`lean-svm#246`):

```lean
arguments DepositArgs where
  amount : u64
  owner : pubkey
```

The fields follow each other from byte 1, after the opcode, and `@ n` puts one elsewhere. The types are `u8`, `u64` and
`pubkey`, and `u64[8]` is an array. The command gives, under `DepositArgs`:

* `len`: the length of the data, which is where the last field ends.
* `amountOff`: where a field starts.
* `arg.amount`: the query that a handler reads the field with. It is `Query.arg` (`Query.argByteAt`, `argPubkey`) at
  that number, and it is an error to use it in a handler that does not ask for that many bytes. The elements of an
  array are `arg.price0`, `arg.price1`, and so on.

`svm_call .. arguments DepositArgs ..` gives a promise page `d.amount` for the same bytes. A promise that reads a
field needs `d.DataComplete`: every byte past the end of the data reads as 0 (`byteArrayRead`), so on short data a
field reads as the bytes that are there, with 0 for the others. Nothing forces a handler to
read through the declaration that its page names: `DepositArgs.len` in the type of the handler is the visible link.
-/

set_option autoImplicit false

namespace LeanSVM.Verify.Arguments
open Lean Parser Elab Command
open LeanSVM.Svm.Arguments

declare_syntax_cat svmArgument
syntax ident " : " ident ("[" num "]")? (" @ " num)? : svmArgument

/-- The parser of `arguments Name where ..`. `arguments` is not made a keyword. A doc comment may stand before it. -/
@[command_parser]
def argumentsCmd : Parser :=
  leadingNode `LeanSVM.Verify.Arguments.argumentsCmd maxPrec <| withPosition <|
    optional Command.docComment >> nonReservedSymbol "arguments " true >> ident >> symbol " where " >>
    many1 (checkColGt "an indented field" >> categoryParser `svmArgument 0)

/-- Names that a field cannot have. -/
private def taken : List String := ["len", "arg"]

private def kindOf (type : Syntax) : CommandElabM Kind :=
  match type.getId.toString with
  | "u8" => pure .u8
  | "u64" => pure .u64
  | "pubkey" => pure .pubkey
  | other => throwErrorAt type s!"arguments: a field is a u8, a u64 or a pubkey, not a `{other}`"

/-- The fields of a declaration, placed, with no two on the same byte. -/
private def parseFields (lines : Array Syntax) : CommandElabM (Array Field) := do
  let mut fields : Array Field := #[]
  let mut names : List String := []
  let mut next := 1
  for line in lines do
    let `(svmArgument| $name:ident : $type:ident $[[$count:num]]? $[@ $off:num]?) := line
      | throwUnsupportedSyntax
    let kind ← kindOf type
    let label := name.getId.toString
    unless name.getId.isAtomic do throwErrorAt name "arguments: a field has a simple name"
    let field : Field :=
      { name := name.getId, kind, off := (off.map (·.getNat)).getD next, count := (count.map (·.getNat)).getD 0 }
    if count.map (·.getNat) == some 0 then throwErrorAt line "arguments: an array has at least one element"
    let made := label :: (label ++ "Off") :: (List.range field.count).map (label ++ toString ·)
    for n in made do
      if taken.contains n || names.contains n then
        throwErrorAt name s!"arguments: the name `{n}` is used twice or is reserved"
    names := made ++ names
    for other in fields do
      if field.off < other.off + other.bytes && other.off < field.off + field.bytes then
        throwErrorAt line s!"arguments: `{label}` and `{other.name}` share a byte"
    -- Solana limits the instruction data to 10 KiB.
    if 10240 < field.off + field.bytes then throwErrorAt line "arguments: a field ends past byte 10240"
    next := field.off + field.bytes
    fields := fields.push field
  return fields

@[command_elab argumentsCmd]
def elabArguments : CommandElab := fun stx => do
  let name : Ident := ⟨stx[2]⟩
  let lines := stx[4].getArgs
  let fields ← parseFields lines
  -- Positions taken from the source, so that declaration ranges exist and `#audit_check` can count them.
  let gen (at_ : Syntax) (cmd : CommandElabM (TSyntax `command)) : CommandElabM Unit := do
    let cmd ← withRef at_ cmd
    elabCommand cmd
  let under (at_ : Syntax) (s : Name) := mkIdentFrom at_ (name.getId ++ s) (canonical := true)
  let full := (← getCurrNamespace) ++ name.getId
  let record (s : Name) : CommandElabM Unit := modifyEnv fun env => madeExt.addEntry env (full ++ s, ())
  -- not hygienic: a proof passes them by name, as it does for `Query.arg`
  let ι := mkIdent `ι
  let l := mkIdent `l
  let total := fields.foldl (fun m f => max m (f.off + f.bytes)) 0
  match (stx[0].getOptional?.map fun d => (⟨d⟩ : TSyntax ``Command.docComment)) with
  | some doc => gen stx `(command| $doc:docComment abbrev $(under stx `len):ident : UInt64 := $(quote total))
  | none => gen stx `(command| abbrev $(under stx `len):ident : UInt64 := $(quote total))
  record `len
  for f in fields, line in lines do
    let label := f.name.toString
    gen line `(command| abbrev $(under line (.mkSimple (label ++ "Off"))):ident : UInt64 := $(quote f.off))
    record (.mkSimple (label ++ "Off"))
    let elements : List (String × Nat) :=
      if f.count == 0 then [(label, f.off)]
      else (List.range f.count).map fun i => (label ++ toString i, f.off + f.kind.width * i)
    for (reader, off) in elements do
      record (.str `arg reader)
      let reader := under line (.str `arg reader)
      let o : Term := quote off
      match f.kind with
      | .u64 =>
        gen line `(command| @[reducible, inline, dsl_unroll] def $reader:ident {$ι : Type} {$l : Nat}
          (fit : ($o : UInt64).toNat + 8 ≤ $l := by decide) : LeanSVM.Verify.Query $ι $l UInt64 :=
            LeanSVM.Verify.Query.arg $o fit)
      | .pubkey =>
        gen line `(command| @[reducible, inline, dsl_unroll] def $reader:ident {$ι : Type} {$l : Nat}
          (fit : ($o : UInt64).toNat + 32 ≤ $l := by decide) (small : $l ≤ 10240 := by decide) :
            LeanSVM.Verify.Query $ι $l LeanSVM.Verify.Pubkey :=
              LeanSVM.Verify.DslPubkeyQuery.argPubkey $o fit small)
      | .u8 =>
        gen line `(command| @[reducible, inline, dsl_unroll] def $reader:ident {$ι : Type} {$l : Nat}
          (_fit : ($o : UInt64).toNat + 1 ≤ $l := by decide) : LeanSVM.Verify.Query $ι $l UInt8 :=
            LeanSVM.Verify.Query.argByteAt $o)
  modifyEnv fun env => layoutExt.addEntry env (full, fields)

end LeanSVM.Verify.Arguments
