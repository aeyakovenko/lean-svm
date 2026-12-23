import Lean
import LeanSVM.Verify.TypedStruct
import LeanSVM.Verify.DslEvent

/-!
# Records in handlers: the definitions

`svm_struct R marker "XXXX" error e where ...` and `svm_struct R unmarked where ...` declare what plain `svm_struct`
declares (`R`, `R.size`, `R.fOff`, `R.read`, `R.readBytes`, ...) and the names a declared handler uses.
This module holds only the definitions, so that a program that uses records is small to audit. The statements about
them are in `TypedRecord` (`svm_record_theorems R`).

* `R.q.f acc` reads the field `f` of the record at the start of account `acc`; a `pubkey` field gives a
  `Query.Key` for `Query.same`. `u16` fields have no reader.
* `R.qAt.f acc base` is the same for a record that starts at byte `base`.
* `R.set [.f v, ...]` and `R.setAt base [...]` are the `Writes` that store the values, in the given order.
  Stores are 8 bytes wide. So the fields that share a word with a `u8`, `u16`, `u32` field or with the marker are
  written together, by `.header ...` (the marker's word) or `.word<n> ...` (word `n`). All bytes of such a word
  (bytes 4 to 7 of the marker's word) must then be declared. `.raw<n> w` stores the given word, and
  `R.q.raw<n>`/`R.qAt.raw<n>` read it, to change one part of a word and keep the rest. The marker's word of a marked
  record has no `.raw0`, so no put can replace the marker.
* `R.init { f := v, .. }` and `R.initAt base { .. }` create a record: every declared field is given (a forgotten one
  does not compile) and the marker is stored. Bytes that no field declares and no stored word holds keep their value.
* Puts are stored in the order of the list, so of two puts to one field the last wins. A `|>.put` chain on `Writes`
  stores in the reverse of its reading order, so porting one to `R.set` with the same order of names changes the
  program (not what it leaves in the account, when the stores are disjoint).
* If two account names of a handler stand for one account, its reads still all happen before its writes.
* `R.Put.apply` says what one put does to the record. `R.readBytesAt data base` is the record at byte `base` of
  `data`; a promise speaks about this and `R.readBytes`.
* With a marker: `R.marker` (the `u32` at offset 0) and `R.account spec`, which adds to `spec` the owner (the
  program, unless `spec` names another), the exact size `R.size` and the marker check. It replaces the size and tag
  settings of `spec`. `R.accountOf n spec` is the same for an account of `n` bytes that starts with an `R`, such as
  a header followed by inner records. Without `error` a wrong marker gives `invalidAccountData`. The marker is not
  a field of `R`. Fields start at offset 8 unless `@` says otherwise.
* The types do not say which record an account holds: `R.q.f acc` compiles for any account.
* A narrow field must not cross a word boundary, a `u64` or `pubkey` field starts at a multiple of 8, and a shared
  word must lie inside the record.
-/
set_option autoImplicit false

namespace LeanSVM.Verify

syntax svmRecordKind := (&"marker " str (&"error " term:max)?) <|> &"unmarked"
syntax (name := svmRecordCmd) (docComment)? "svm_struct " ident svmRecordKind " where " (colGt svmFieldDecl)+ : command

namespace TypedRecord
open Lean Elab Command

/-- One declared field: name, type name, width in bytes and offset. -/
structure RField where
  name : Ident
  ty : Name
  width : Nat
  off : Nat
  deriving Inhabited

def typeInfo (t : Syntax) : CommandElabM (Name × Nat) :=
  match t.getId.toString with
  | "u8" | "UInt8" => pure (``UInt8, 1)
  | "u16" | "UInt16" => pure (``UInt16, 2)
  | "u32" | "UInt32" => pure (``UInt32, 4)
  | "u64" | "UInt64" => pure (``UInt64, 8)
  | "pubkey" | "Pubkey" => pure (``LeanSVM.Verify.Pubkey, 32)
  | s => throwErrorAt t s!"unknown svm_struct field type `{s}`"

/-- The `u32` whose little-endian bytes are the four ASCII characters of `s`. -/
def markerValue (s : String) : Option Nat :=
  let cs := s.toList
  if cs.length == 4 && cs.all (fun c => c.toNat < 128) then
    some (cs.foldr (fun c acc => c.toNat + 256 * acc) 0)
  else none

/-- What a record declaration keeps for `svm_record_theorems`. -/
structure RecordInfo where
  fields : Array RField
  marker : Option Nat
  deriving Inhabited

initialize recordExt : SimplePersistentEnvExtension (Name × RecordInfo) (NameMap RecordInfo) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (n, i) => m.insert n i
    addImportedFn := fun imported => imported.foldl (fun m es => es.foldl (fun m (n, i) => m.insert n i) m) {}
  }

/-- How one `Put` stores: the constructor, its arguments, the field each sets and the words it stores. -/
structure PutCase where
  ctor : Ident
  args : Array RField
  words : Array (Nat × Term)
  /-- For `.raw<n>`, the fields that the stored word sets. -/
  parts : Option (Array RField) := none

def lit (n : Nat) : Term := Syntax.mkNumLit (toString n)

/-- `base + off`, written `base` for the first byte. -/
def atOff (base : Ident) (off : Nat) : CommandElabM Term :=
  if off == 0 then pure ⟨base.raw⟩ else `($base + $(lit off))

/-- The pattern variable for a field. The field's own name would mean the constructor inside `Put`. -/
def var (f : RField) : Ident := mkIdent (Name.mkSimple ("x_" ++ f.name.getId.toString))

/-- The `Put` constructors: one for each `u64` and `pubkey` field, one for each shared word. -/
def putCases (marker : Option Term) (fields : Array RField) : CommandElabM (Array PutCase) := do
  let narrow := fields.filter (·.width < 8)
  let size := fields.foldl (fun n f => max n (f.off + f.width)) 0
  for f in narrow do
    if f.off % 8 + f.width > 8 then throwErrorAt f.name "a field must not cross a word boundary"
  for f in fields do
    if f.width ≥ 8 && f.off % 8 != 0 then
      throwErrorAt f.name "a u64 or pubkey field must start at a multiple of 8"
  let mut cases : Array PutCase := #[]
  let mut done : Array Nat := #[]
  let shared := (if marker.isSome then #[0] else #[]) ++ narrow.map (·.off / 8)
  for w in shared do
    if done.contains w then continue
    done := done.push w
    if w * 8 + 8 > size then throwError "the record must end at or after byte {w * 8 + 8}: word {w} is stored whole"
    for f in fields do
      if f.width ≥ 8 && f.off < w * 8 + 8 && w * 8 < f.off + f.width then
        throwErrorAt f.name "a u64 or pubkey field must not share a word with a narrow field or the marker"
    let args := (narrow.filter (·.off / 8 == w)).qsort (·.off < ·.off)
    -- a stored word with narrow fields is declared in full, so no stored byte is zeroed without a name
    if let some first := args[0]? then
      let start := if w == 0 && marker.isSome then 4 else 0
      let gaps := ((List.range 8).drop start).filter fun b =>
        args.all fun f => b < f.off % 8 || f.off % 8 + f.width ≤ b
      unless gaps.isEmpty do
        let bytes := ", ".intercalate (gaps.map fun b => toString (w * 8 + b))
        throwErrorAt first.name
          "bytes {bytes} are stored together with this field: declare them, for example as `reserved` fields"
    let mut val : Option Term := if w == 0 then marker else none
    for f in args do
      let v ← `($(var f).toUInt64)
      let v ← if f.off % 8 == 0 then pure v else `($v <<< $(lit (f.off % 8 * 8)))
      val ← match val with
        | none => pure (some v)
        | some acc => pure (some (← `($acc ||| $v)))
    let ctor := if w == 0 && marker.isSome then mkIdent `header else mkIdent (Name.mkSimple s!"word{w}")
    cases := cases.push { ctor, args, words := #[(w * 8, val.getD (← `(0)))] }
    let raw : RField := ⟨mkIdent (Name.mkSimple s!"word{w}"), ``UInt64, 8, w * 8⟩
    -- no `.raw0` on a marked record: it could replace the marker
    unless w == 0 && marker.isSome do
      cases := cases.push
        { ctor := mkIdent (Name.mkSimple s!"raw{w}"), args := #[raw], words := #[(w * 8, ← `($(var raw)))],
          parts := some args }
  for f in fields do
    if f.width == 8 then
      cases := cases.push { ctor := f.name, args := #[f], words := #[(f.off, ← `($(var f)))] }
    else if f.width == 32 then
      let words ← (#[``Pubkey.w0, ``Pubkey.w1, ``Pubkey.w2, ``Pubkey.w3].mapIdx fun i p => (i, p)).mapM
        fun (i, p) => return (f.off + 8 * i, ← `($(mkIdent p) $(var f)))
      cases := cases.push { ctor := f.name, args := #[f], words := words }
  return cases

/-- `R.readBytesAt data base`: the record that starts at byte `base` of `data`. -/
def emitReadBytesAt (record : Ident) (fields : Array RField) : CommandElabM Unit := do
  let data := mkIdent `data; let base := mkIdent `base
  let args ← fields.mapM fun f => do
    let readB := mkIdent (if f.width == 1 then ``byteArrayRead else if f.width == 2 then ``byteArrayReadU16
      else if f.width == 4 then ``byteArrayReadU32 else if f.width == 8 then ``byteArrayReadU64
      else ``byteArrayReadPubkey)
    let at_ ← atOff base f.off
    `($readB $data (($at_ : UInt64)).toNat)
  elabCommand (← `(command| def $(mkIdent `readBytesAt) ($data : ByteArray) ($base : UInt64) : $record := ⟨$args,*⟩))

/-- The readers `R.q.f` and `R.qAt.f`, and what each returns in terms of `R.readBytes`. -/
def emitReaders (fields : Array RField) : CommandElabM Unit := do
  for f in fields do
    let n := f.name.getId
    let off := lit f.off
    let here := mkIdent (`q ++ n); let there := mkIdent (`qAt ++ n)
    let base := mkIdent `base; let at_ ← atOff base f.off
    let l := mkIdent `l
    if f.width == 32 then
      elabCommand (← `(command| @[inline, dsl_unroll] def $here {ι : Type} (i : ι) :
        LeanSVM.Verify.Query.Key ι := .field i $off))
      elabCommand (← `(command| @[inline, dsl_unroll] def $there {ι : Type} (i : ι) ($base : UInt64) :
        LeanSVM.Verify.Query.Key ι := .field i $at_))
    else
      let read := mkIdent (if f.width == 1 then ``Query.byte else if f.width == 2 then ``Query.u16
        else if f.width == 4 then ``Query.tag else ``Query.word)
      let ty := mkIdent f.ty
      elabCommand (← `(command| @[inline] def $here {ι : Type} {$l : Nat} (i : ι) :
        LeanSVM.Verify.Query ι $l $ty := $read i $off))
      -- a `u16` is read as two bytes, so only the reader at a fixed offset has a theorem
      if f.width == 2 then continue
      elabCommand (← `(command| @[inline] def $there {ι : Type} {$l : Nat} (i : ι) ($base : UInt64) :
        LeanSVM.Verify.Query ι $l $ty := $read i $at_))

/-- `R.q.raw<n>` and `R.qAt.raw<n>`: the whole word, for `.raw<n>`. -/
def emitRawReaders (cases : Array PutCase) : CommandElabM Unit := do
  for c in cases do
    if c.parts.isSome then
      let off := c.words[0]!.1
      let base := mkIdent `base; let l := mkIdent `l; let at_ ← atOff base off
      elabCommand (← `(command| @[inline] def $(mkIdent (`q ++ c.ctor.getId)) {ι : Type} {$l : Nat} (i : ι) :
        LeanSVM.Verify.Query ι $l UInt64 := LeanSVM.Verify.Query.word i $(lit off)))
      elabCommand (← `(command| @[inline] def $(mkIdent (`qAt ++ c.ctor.getId)) {ι : Type} {$l : Nat} (i : ι)
        ($base : UInt64) : LeanSVM.Verify.Query ι $l UInt64 := LeanSVM.Verify.Query.word i $at_))

/-- `R.Put`, its meaning on the record (`R.Put.apply`), its stores, and `R.set`/`R.setAt`. -/
def emitWriters (record : Ident) (cases : Array PutCase) : CommandElabM Unit := do
  let put := mkIdent `Put
  let ctors ← cases.mapM fun c => do
    let binders ← c.args.mapM fun f => `(Lean.Parser.Term.bracketedBinderF| ($(f.name) : $(mkIdent f.ty)))
    `(Lean.Parser.Command.ctor| | $(c.ctor):ident $binders*)
  elabCommand (← `(command| inductive $put : Type where $ctors*))
  let r := mkIdent `r; let base := mkIdent `base; let next := mkIdent `next
  let pats ← cases.mapM fun c => do
    let names : Array Term := c.args.map fun f => ⟨(var f).raw⟩
    `($(mkIdent (`Put ++ c.ctor.getId)) $names*)
  let applied ← cases.mapM fun c => do
    if let some parts := c.parts then
      if parts.isEmpty then return (⟨r.raw⟩ : Term)
      let w : Ident := var c.args[0]!
      let ids := parts.map (·.name)
      let vals ← parts.mapM fun f => do
        let conv := mkIdent (Name.str ``UInt64 ("to" ++ f.ty.toString))
        if f.off % 8 == 0 then `($conv $w) else `($conv ($w >>> $(lit (f.off % 8 * 8))))
      `({ $r with $[$ids:ident := $vals],* })
    else if c.args.isEmpty then pure (⟨r.raw⟩ : Term) else
      let ids := c.args.map (·.name)
      let vals : Array Term := c.args.map fun f => ⟨(var f).raw⟩
      `({ $r with $[$ids:ident := $vals],* })
  elabCommand (← `(command| def $(mkIdent `Put.apply) (p : $put) ($r : $record) : $record :=
    match p with $[| $pats => $applied]*))
  let stores (at? : Bool) : CommandElabM (Array Term) := cases.mapM fun c => do
    let mut acc : Term := ⟨next.raw⟩
    for (off, val) in c.words.reverse do
      let off ← if at? then atOff base off else pure (lit off)
      acc ← `(LeanSVM.Writes.put $off $val $acc)
    pure acc
  let here ← stores false; let there ← stores true
  elabCommand (← `(command| @[inline] def $(mkIdent `Put.writes) (p : $put) ($next : LeanSVM.Writes) :
    LeanSVM.Writes := match p with $[| $pats => $here]*))
  elabCommand (← `(command| @[inline] def $(mkIdent `Put.writesAt) ($base : UInt64) (p : $put)
    ($next : LeanSVM.Writes) : LeanSVM.Writes := match p with $[| $pats => $there]*))
  elabCommand (← `(command| @[inline] def $(mkIdent `set) (ps : List $put) ($next : LeanSVM.Writes := .nil) :
    LeanSVM.Writes := match ps with
      | [] => $next
      | p :: rest => $(mkIdent `Put.writes) p ($(mkIdent `set) rest $next)))
  elabCommand (← `(command| @[inline] def $(mkIdent `setAt) ($base : UInt64) (ps : List $put)
    ($next : LeanSVM.Writes := .nil) : LeanSVM.Writes := match ps with
      | [] => $next
      | p :: rest => $(mkIdent `Put.writesAt) $base p ($(mkIdent `setAt) $base rest $next)))
  -- `init` stores every field, and the marker: the list has each put except `.raw<n>`
  let all ← (cases.filter (·.parts.isNone)).mapM fun c => do
    let vals : Array Term := c.args.map fun f => ⟨(mkIdent (`r ++ f.name.getId)).raw⟩
    `($(mkIdent (`Put ++ c.ctor.getId)) $vals*)
  elabCommand (← `(command| @[inline] def $(mkIdent `init) ($r : $record) ($next : LeanSVM.Writes := .nil) :
    LeanSVM.Writes := $(mkIdent `set) [$all,*] $next))
  elabCommand (← `(command| @[inline] def $(mkIdent `initAt) ($base : UInt64) ($r : $record)
    ($next : LeanSVM.Writes := .nil) : LeanSVM.Writes := $(mkIdent `setAt) $base [$all,*] $next))

@[command_elab svmRecordCmd] def elabSvmRecord : CommandElab := fun stx => do
  let record : Ident := ⟨stx[2]⟩
  -- `marker "XXXX" (error e)?` or `unmarked`
  let kind := stx[3]
  let marked := kind.getNumArgs > 1 || kind[0].getNumArgs > 1
  let flat := if kind.getNumArgs == 1 then kind[0].getArgs else kind.getArgs
  let mut marker : Option Nat := none
  let mut err : Term ← `(LeanSVM.Err.invalidAccountData)
  if marked then
    let some s := flat[1]!.isStrLit? | throwErrorAt kind "expected a marker string"
    let some v := markerValue s | throwErrorAt flat[1]! "a marker is four ASCII characters"
    marker := some v
    if flat[2]!.getNumArgs == 2 then err := ⟨flat[2]![1]⟩
  let mut fields : Array RField := #[]
  let mut cursor := if marked then 8 else 0
  let mut decls := #[]
  for d in stx[5].getArgs do
    let name : Ident := ⟨d[1]⟩
    let type : Ident := ⟨d[3]⟩
    let (ty, width) ← typeInfo type
    let off := if d[4].isNone then cursor else d[4][1].toNat
    cursor := off + width
    if marked && off < 4 then throwErrorAt name "the marker takes bytes 0 to 3"
    fields := fields.push ⟨name, ty, width, off⟩
    decls := decls.push (← `(svmFieldDecl| $name:ident : $type:ident @ $(Syntax.mkNumLit (toString off))))
  let word0 ← marker.mapM fun v => `(($(lit v) : UInt32).toUInt64)
  let cases ← putCases word0 fields
  elabCommand (← `(command| svm_struct $record:ident where $decls*))
  elabCommand (← `(command| namespace $record))
  let markerId := mkIdent `marker
  if let some v := marker then
    let size := lit (fields.foldl (fun n f => max n (f.off + f.width)) 0)
    elabCommand (← `(command| abbrev $markerId : UInt32 := $(lit v)))
    let base := mkIdent `base
    let ι := mkIdent `ι; let n := mkIdent `n
    let spec := mkIdent ``LeanSVM.Verify.VerifiedHandler.AccountSpec
    elabCommand (← `(command| @[inline] def $(mkIdent `accountOf) {$ι : Type} ($n : UInt64) ($base : $spec $ι) :
        $spec $ι :=
      { $base with
        owner := match ($base).owner with
          | .any => .program
          | o => o
        minSize := $n, exactSize := some $n
        tag := some (0, $(lit v)), errTag := $err }))
    elabCommand (← `(command| @[inline] def $(mkIdent `account) {$ι : Type} ($base : $spec $ι) : $spec $ι :=
      $(mkIdent `accountOf):ident $size $base))
  emitReadBytesAt record fields
  emitReaders fields
  emitRawReaders cases
  emitWriters record cases
  elabCommand (← `(command| end $record))
  let full := (← getCurrNamespace) ++ record.getId
  modifyEnv fun env => recordExt.addEntry env (full, { fields, marker })

end TypedRecord
end LeanSVM.Verify
