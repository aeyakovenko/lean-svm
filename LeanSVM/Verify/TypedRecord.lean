import Lean
import LeanSVM.Verify.TypedStruct
import LeanSVM.Verify.TypedRecordLemmas
import LeanSVM.Verify.DslUnrollAttr
import LeanSVM.Verify.VerifiedHandler

/-!
# Records in handlers

`svm_struct R marker "XXXX" error e where ...` and `svm_struct R unmarked where ...` declare what plain `svm_struct`
declares (`R`, `R.size`, `R.fOff`, `R.read`, `R.readBytes`, ...) and the names a declared handler uses.

Handler:
* `R.q.f acc` reads the field `f` of the record at the start of account `acc`; a `pubkey` field gives a
  `Query.Key` for `Query.same`. `u16` fields have no reader.
* `R.qAt.f acc base` is the same for a record that starts at byte `base`.
* `R.set [.f v, ...]` and `R.setAt base [...]` are the `Writes` that store the values, in the given order.
  Stores are 8 bytes wide. So the fields that share a word with a `u8`, `u16`, `u32` field or with the marker are
  written together, by `.header ...` (the marker's word) or `.word<n> ...` (word `n`); undeclared bytes of that
  word become 0. `.raw<n> w` stores the given word, and `R.q.raw<n>`/`R.qAt.raw<n>` read it, to change one part of
  a word and keep the rest.
* With a marker: `R.marker` (the `u32` at offset 0) and `R.account spec`, which adds to `spec` the owner (the
  program, unless `spec` names another), the exact size and the marker check. Without `error` a wrong marker gives
  `invalidAccountData`. The marker is not a field of `R`. Fields start at offset 8 unless `@` says otherwise.

Statements (`R.readBytesAt data base` is the record at byte `base`; a promise speaks about these):
* `R.eval_q.f`, `R.get_q.f` (and `..qAt..`): a read returns the field of `readBytes` (`readBytesAt`).
* `R.readBytes_set`: after the words of `R.set ps`, `readBytes` is the old record changed by `Put.apply` for each
  put; needs `R.size ≤ data.size`. `R.readBytesAt_setAt` also needs `data.size < 2 ^ 64`.
* `R.readBytesAt_outside`: stores that miss the record leave it unchanged. `R.setAt_miss`: the stores of
  `R.setAt base` miss every range outside the record at `base`.
* `R.account_sat`: what a passed `R.account` check says.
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

/-- How one `Put` stores: the constructor, its arguments, the field each sets and the words it stores. -/
structure PutCase where
  ctor : Ident
  args : Array RField
  words : Array (Nat × Term)
  /-- For `.raw<n>`, the fields that the stored word sets. -/
  parts : Option (Array RField) := none

private def lit (n : Nat) : Term := Syntax.mkNumLit (toString n)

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
    cases := cases.push
      { ctor := mkIdent (Name.mkSimple s!"raw{w}"), args := #[raw], words := #[(w * 8, ← `($(var raw)))], parts := some args }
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
    let x := mkIdent `x; let i := mkIdent `i; let l := mkIdent `l
    let proj := mkIdent n
    if f.width == 32 then
      elabCommand (← `(command| @[inline, dsl_unroll] def $here {ι : Type} (i : ι) :
        LeanSVM.Verify.Query.Key ι := .field i $off))
      elabCommand (← `(command| @[inline, dsl_unroll] def $there {ι : Type} (i : ι) ($base : UInt64) :
        LeanSVM.Verify.Query.Key ι := .field i $at_))
    else if f.width != 2 then
      let read := mkIdent (if f.width == 1 then ``Query.byte else if f.width == 4 then ``Query.tag else ``Query.word)
      let ty := mkIdent f.ty
      elabCommand (← `(command| @[inline] def $here {ι : Type} {$l : Nat} (i : ι) :
        LeanSVM.Verify.Query ι $l $ty := $read i $off))
      elabCommand (← `(command| @[inline] def $there {ι : Type} {$l : Nat} (i : ι) ($base : UInt64) :
        LeanSVM.Verify.Query ι $l $ty := $read i $at_))
    if f.width == 32 then
      elabCommand (← `(command| theorem $(mkIdent (`get_q ++ n)) {ι : Type} ($x : LeanSVM.Verify.Query.Inputs ι)
        ($i : ι) : ($here $i).get $x = ($(mkIdent `readBytes) (($x).acct $i).data).$proj:ident := rfl))
      elabCommand (← `(command| theorem $(mkIdent (`get_qAt ++ n)) {ι : Type} ($x : LeanSVM.Verify.Query.Inputs ι)
        ($i : ι) ($base : UInt64) :
        ($there $i $base).get $x = ($(mkIdent `readBytesAt) (($x).acct $i).data $base).$proj:ident := rfl))
    else if f.width != 2 then
      elabCommand (← `(command| theorem $(mkIdent (`eval_q ++ n)) {ι : Type} {$l : Nat}
        ($x : LeanSVM.Verify.Query.Inputs ι) ($i : ι) :
        ($here (l := $l) $i).eval $x = .ok ($(mkIdent `readBytes) (($x).acct $i).data).$proj:ident := rfl))
      elabCommand (← `(command| theorem $(mkIdent (`eval_qAt ++ n)) {ι : Type} {$l : Nat}
        ($x : LeanSVM.Verify.Query.Inputs ι) ($i : ι) ($base : UInt64) : ($there (l := $l) $i $base).eval $x =
          .ok ($(mkIdent `readBytesAt) (($x).acct $i).data $base).$proj:ident := rfl))

/-- `R.q.raw<n>` and `R.qAt.raw<n>`: the whole word, for `.raw<n>`. -/
def emitRawReaders (cases : Array PutCase) : CommandElabM Unit := do
  for c in cases do
    if c.ctor.getId.toString.startsWith "raw" then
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

/-- Where a theorem reads or stores: byte `off`, or byte `off` of the record at `base`. -/
def position (at? : Bool) (off : Nat) : CommandElabM Term := do
  let base := mkIdent `base
  if !at? then pure (lit off)
  else if off == 0 then `(($base).toNat)
  else `(($base).toNat + $(lit off))

/-- Reading `width` bytes at byte `j` after `stores` (in order) on data: pass the stores that miss these bytes and,
if a store covers them, stop there. -/
def readProof (at? : Bool) (width j : Nat) (stores : Array (Nat × Term)) : CommandElabM (TSyntax `tactic) := do
  let kind := if width == 32 then "Pubkey" else s!"{8 * width}"
  let sizeOk ← `(by (try simp only [LeanSVM.Verify.TypedRecord.store_size]); omega)
  let mut rules : Array (TSyntax ``Lean.Parser.Tactic.rwRule) := #[]
  let mut covered : Option Nat := none
  for (off, _) in stores.reverse do
    if j + width ≤ off || off + 8 ≤ j then
      let name := if width == 32 then `LeanSVM.Verify.TypedRecord.readPubkey_out
        else Name.str `LeanSVM.Verify.TypedRecord s!"read{kind}_out"
      let bound ← if at? then
          `(LeanSVM.Verify.TypedRecord.apart _ (j := $(lit j)) (w := $(lit width)) (o := $(lit off)) (by decide))
        else `(by decide)
      rules := rules.push (← `(Lean.Parser.Tactic.rwRule|
        $(mkIdent name):ident _ $(← position at? off) $(← position at? j) _ $bound))
    else
      covered := some off
      break
  if let some off := covered then
    let name := mkIdent (Name.str `LeanSVM.Verify.TypedRecord s!"read{kind}_in")
    let rule ← if width == 8 then
        `(Lean.Parser.Tactic.rwRule| $name:ident _ $(← position at? off) _ $sizeOk)
      else
        `(Lean.Parser.Tactic.rwRule| $name:ident _ $(← position at? off) $(← position at? j) _
          (by (try simp only [LeanSVM.Verify.TypedRecord.store_size]); omega))
    rules := rules.push rule
  if rules.isEmpty then `(tactic| skip) else `(tactic| rw [$rules,*])

/-- `R.readBytes_set`, `R.readBytesAt_setAt`: the stores of a `set` list change the record as `Put.apply` says. -/
def emitWriteTheorems (size : Nat) (marker : Option Nat) (fields : Array RField)
    (cases : Array PutCase) : CommandElabM Unit := do
  let put := mkIdent `Put; let p := mkIdent `p; let ps := mkIdent `ps; let next := mkIdent `next
  let data := mkIdent `data; let base := mkIdent `base; let h := mkIdent `h; let hn := mkIdent `hn
  let set := mkIdent `set; let setAt := mkIdent `setAt
  let writes := mkIdent `Put.writes; let writesAt := mkIdent `Put.writesAt; let applyId := mkIdent `Put.apply
  let apw : Ident := mkIdent ``LeanSVM.Verify.DslLifecycle.applyWordsBytes
  let apwAppend : Ident := mkIdent ``LeanSVM.Verify.DslLifecycle.applyWordsBytes_append
  let apwSize : Ident := mkIdent ``LeanSVM.Verify.DslLifecycle.applyWordsBytes_size
  let szLit := lit size
  let offsets := fields.map fun f => mkIdent (Name.mkSimple (f.name.getId.toString ++ "Off"))
  -- words of a list
  elabCommand (← `(command| theorem $(mkIdent `writes_words) ($p : $put) ($next : LeanSVM.Writes) :
    ($writes $p $next).words = ($writes $p .nil).words ++ ($next).words := by cases $p:ident <;> rfl))
  elabCommand (← `(command| theorem $(mkIdent `set_words) ($ps : List $put) ($next : LeanSVM.Writes) :
    ($set $ps $next).words = ($set $ps).words ++ ($next).words := by
    induction $ps:ident with
    | nil => rfl
    | cons q rest ih =>
      simp only [$set:ident]
      rw [$(mkIdent `writes_words):ident q ($set rest $next), $(mkIdent `writes_words):ident q ($set rest), ih,
        List.append_assoc]))
  elabCommand (← `(command| theorem $(mkIdent `writesAt_words) ($base : UInt64) ($p : $put) ($next : LeanSVM.Writes) :
    ($writesAt $base $p $next).words = ($writesAt $base $p .nil).words ++ ($next).words := by
    cases $p:ident <;> rfl))
  elabCommand (← `(command| theorem $(mkIdent `setAt_words) ($base : UInt64) ($ps : List $put)
      ($next : LeanSVM.Writes) : ($setAt $base $ps $next).words = ($setAt $base $ps).words ++ ($next).words := by
    induction $ps:ident with
    | nil => rfl
    | cons q rest ih =>
      simp only [$setAt:ident]
      rw [$(mkIdent `writesAt_words):ident $base q ($setAt $base rest $next),
        $(mkIdent `writesAt_words):ident $base q ($setAt $base rest), ih, List.append_assoc]))
  -- one theorem per constructor, so that each has its own elaboration budget
  let generalizeMarker : TSyntax `tactic ← match marker with
    | some v => `(tactic| try generalize ($(lit v) : UInt32) = m)
    | none => `(tactic| skip)
  for c in cases do
    let vars : Array Ident := c.args.map var
    let types : Array Ident := c.args.map fun f => mkIdent f.ty
    let ctor := mkIdent (`Put ++ c.ctor.getId)
    let value ← `($ctor $vars*)
    let binders ← (vars.zip types).mapM fun (v, t) => `(Lean.Parser.Term.bracketedBinderF| ($v : $t))
    for at? in [false, true] do
      let name := mkIdent ((if at? then `readBytesAt_put else `readBytes_put) ++ c.ctor.getId)
      let unfold : Array Ident := #[mkIdent (if at? then `readBytesAt else `readBytes),
        if at? then writesAt else writes, applyId, mkIdent ``LeanSVM.Writes.put, mkIdent ``LeanSVM.Writes.nil,
        mkIdent ``LeanSVM.Verify.TypedRecord.applyWordsBytes_cons,
        mkIdent ``LeanSVM.Verify.TypedRecord.applyWordsBytes_nil, mkIdent `UInt64.reduceToNat] ++ offsets
      let lemmas : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) ← unfold.mapM fun u =>
        `(Lean.Parser.Tactic.simpLemma| $u:ident)
      -- one proof for each field of the record
      let proofs : Array Term ← fields.mapM fun f => do
        let new := c.args.any (·.name.getId == f.name.getId)
        if (c.parts.getD #[]).any (·.name.getId == f.name.getId) then
          let read ← readProof at? f.width f.off c.words
          return ← `(by
            $read:tactic
            try simp [Nat.add_sub_cancel_left])
        if f.width == 32 && new then
          let words ← (#[0, 8, 16, 24] : Array Nat).mapM fun k => do
            let read ← readProof at? 8 (f.off + k) c.words
            `(by
              show byteArrayReadU64 _ $(← position at? (f.off + k)) = _
              $read:tactic)
          let w0 := words[0]!; let w1 := words[1]!; let w2 := words[2]!; let w3 := words[3]!
          `(LeanSVM.Verify.TypedRecord.pubkey_of_words $w0 $w1 $w2 $w3)
        else
          let read ← readProof at? f.width f.off c.words
          if new && f.width < 8 then
            let inj := mkIdent (Name.str (Name.mkSimple f.ty.toString) "toBitVec_inj" |>.str "mp")
            `(by
              $generalizeMarker:tactic
              $read:tactic
              record_bits $inj)
          else `(by $read:tactic)
      -- at a run-time offset, no position wraps
      let wraps : Array (TSyntax `tactic) ← if at? then pure #[← `(tactic|
          try simp (disch := decide) only [LeanSVM.Verify.TypedRecord.toNat_at (size := $szLit) h' $hn,
            UInt64.reduceToNat])]
        else pure #[]
      let inj := mkIdent `mk.injEq
      let close : TSyntax `tactic ← if proofs.size == 1 then `(tactic| (rw [$inj:ident]; exact $(proofs[0]!)))
        else `(tactic| (rw [$inj:ident]; exact ⟨$proofs,*⟩))
      let proof ← `(tacticSeq|
        have h' : $(← if at? then `(($base).toNat + $szLit) else pure szLit) ≤ ($data).size := $h
        simp only [$lemmas,*]
        $[$(wraps.push close):tactic]*)
      if at? then
        elabCommand (← `(command| theorem $name ($data : ByteArray) ($base : UInt64) $binders*
          ($h : ($base).toNat + $szLit ≤ ($data).size) ($hn : ($data).size < 2 ^ 64) :
          $(mkIdent `readBytesAt) ($apw $data ($writesAt $base $value .nil).words) $base =
            $applyId $value ($(mkIdent `readBytesAt) $data $base) := by $proof))
      else
        elabCommand (← `(command| theorem $name ($data : ByteArray) $binders* ($h : $szLit ≤ ($data).size) :
          $(mkIdent `readBytes) ($apw $data ($writes $value .nil).words) =
            $applyId $value ($(mkIdent `readBytes) $data) := by $proof))
  let alts ← cases.mapM fun c => do
    let vars : Array Term := c.args.map fun f => ⟨(var f).raw⟩
    `($(mkIdent (`Put ++ c.ctor.getId)) $vars*)
  let rhs ← cases.mapM fun c => do
    let vars : Array Term := c.args.map fun f => ⟨(var f).raw⟩
    `($(mkIdent (`readBytes_put ++ c.ctor.getId)) $data $vars* $h)
  let rhsAt ← cases.mapM fun c => do
    let vars : Array Term := c.args.map fun f => ⟨(var f).raw⟩
    `($(mkIdent (`readBytesAt_put ++ c.ctor.getId)) $data $base $vars* $h $hn)
  elabCommand (← `(command| theorem $(mkIdent `readBytes_put) ($data : ByteArray) ($p : $put)
      ($h : $szLit ≤ ($data).size) :
      $(mkIdent `readBytes) ($apw $data ($writes $p .nil).words) = $applyId $p ($(mkIdent `readBytes) $data) :=
    match $p:ident with $[| $alts => $rhs]*))
  elabCommand (← `(command| theorem $(mkIdent `readBytesAt_putAt) ($data : ByteArray) ($base : UInt64) ($p : $put)
      ($h : ($base).toNat + $szLit ≤ ($data).size) ($hn : ($data).size < 2 ^ 64) :
      $(mkIdent `readBytesAt) ($apw $data ($writesAt $base $p .nil).words) $base =
        $applyId $p ($(mkIdent `readBytesAt) $data $base) :=
    match $p:ident with $[| $alts => $rhsAt]*))
  elabCommand (← `(command| theorem $(mkIdent `readBytes_set) ($data : ByteArray) ($ps : List $put)
      ($h : $szLit ≤ ($data).size) :
      $(mkIdent `readBytes) ($apw $data ($set $ps).words) =
        ($ps).foldl (fun r q => $applyId q r) ($(mkIdent `readBytes) $data) := by
    induction $ps:ident generalizing $data:ident with
    | nil => rfl
    | cons q rest ih =>
      simp only [$set:ident, List.foldl_cons]
      rw [$(mkIdent `writes_words):ident, $apwAppend:ident, ih _ (by rw [$apwSize:ident]; exact $h),
        $(mkIdent `readBytes_put):ident $data q $h]))
  elabCommand (← `(command| theorem $(mkIdent `readBytesAt_setAt) ($data : ByteArray) ($base : UInt64)
      ($ps : List $put) ($h : ($base).toNat + $szLit ≤ ($data).size) ($hn : ($data).size < 2 ^ 64) :
      $(mkIdent `readBytesAt) ($apw $data ($setAt $base $ps).words) $base =
        ($ps).foldl (fun r q => $applyId q r) ($(mkIdent `readBytesAt) $data $base) := by
    induction $ps:ident generalizing $data:ident with
    | nil => rfl
    | cons q rest ih =>
      simp only [$setAt:ident, List.foldl_cons]
      rw [$(mkIdent `writesAt_words):ident, $apwAppend:ident,
        ih _ (by rw [$apwSize:ident]; exact $h) (by rw [$apwSize:ident]; exact $hn),
        $(mkIdent `readBytesAt_putAt):ident $data $base q $h $hn]))

/-- `R.readBytesAt_outside` and `R.setAt_miss`: a record is unchanged by stores elsewhere, and `R.setAt` stores only
into its own record. -/
def emitFrameTheorems (size : Nat) (fields : Array RField) : CommandElabM Unit := do
  let data := mkIdent `data; let base := mkIdent `base; let fs := mkIdent `fs; let h := mkIdent `h
  let hn := mkIdent `hn; let ps := mkIdent `ps; let p := mkIdent `p; let j := mkIdent `j; let n := mkIdent `n
  let put := mkIdent `Put; let writesAt := mkIdent `Put.writesAt; let setAt := mkIdent `setAt
  let apw : Ident := mkIdent ``LeanSVM.Verify.DslLifecycle.applyWordsBytes
  let miss : Ident := mkIdent ``LeanSVM.Verify.TypedRecord.Miss
  let szLit := lit size
  let proofs : Array Term ← fields.mapM fun f => do
    let kind := if f.width == 32 then "readPubkey_miss" else s!"read{8 * f.width}_miss"
    let name := mkIdent (Name.str `LeanSVM.Verify.TypedRecord kind)
    let pos ← position true f.off
    let goalFn := mkIdent (if f.width == 1 then ``byteArrayRead else if f.width == 2 then ``byteArrayReadU16
      else if f.width == 4 then ``byteArrayReadU32 else if f.width == 8 then ``byteArrayReadU64
      else ``byteArrayReadPubkey)
    `(show $goalFn _ $pos = _ from
      $name _ _ _ (($h).mono (k := $pos) (m := $(lit f.width)) (by omega) (by omega)))
  let mut used : Array Nat := #[]
  for f in fields do used := used.push f.off
  let close : TSyntax `tactic ← if proofs.size == 1 then `(tactic| (rw [$(mkIdent `mk.injEq):ident]; exact $(proofs[0]!)))
    else `(tactic| (rw [$(mkIdent `mk.injEq):ident]; exact ⟨$proofs,*⟩))
  let offsets := fields.map fun f => mkIdent (Name.mkSimple (f.name.getId.toString ++ "Off"))
  let lemmas : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) ← (#[mkIdent `readBytesAt] ++ offsets ++
    #[mkIdent `UInt64.reduceToNat]).mapM fun u => `(Lean.Parser.Tactic.simpLemma| $u:ident)
  elabCommand (← `(command| theorem $(mkIdent `readBytesAt_outside) ($data : ByteArray) ($base : UInt64)
      ($fs : LeanSVM.Verify.HandlerContract.Contract.Words) ($hn : ($base).toNat + $szLit < 2 ^ 64)
      ($h : $miss $fs ($base).toNat $szLit) :
      $(mkIdent `readBytesAt) ($apw $data $fs) $base = $(mkIdent `readBytesAt) $data $base := by
    simp only [$lemmas,*]
    try simp (disch := decide) only [LeanSVM.Verify.TypedRecord.toNat_at (size := $szLit)
      (n := ($base).toNat + $szLit) (Nat.le_refl _) $hn, UInt64.reduceToNat]
    $close:tactic))
  let writeLemmas : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) ← #[writesAt, mkIdent ``LeanSVM.Writes.put,
    mkIdent ``LeanSVM.Writes.nil, miss, mkIdent ``List.forall_mem_cons].mapM
      fun u => `(Lean.Parser.Tactic.simpLemma| $u:ident)
  elabCommand (← `(command| theorem $(mkIdent `putAt_miss) ($base : UInt64) ($p : $put) ($j $n : Nat)
      ($hn : ($base).toNat + $szLit < 2 ^ 64) ($h : $j + $n ≤ ($base).toNat ∨ ($base).toNat + $szLit ≤ $j) :
      $miss ($writesAt $base $p .nil).words $j $n := by
    cases $p:ident
    all_goals
      simp only [$writeLemmas,*]
      try simp (disch := decide) only [LeanSVM.Verify.TypedRecord.toNat_at (size := $szLit)
        (n := ($base).toNat + $szLit) (Nat.le_refl _) $hn, UInt64.reduceToNat]
      repeat' apply And.intro
      all_goals first | omega | simp))
  elabCommand (← `(command| theorem $(mkIdent `setAt_miss) ($base : UInt64) ($ps : List $put) ($j $n : Nat)
      ($hn : ($base).toNat + $szLit < 2 ^ 64) ($h : $j + $n ≤ ($base).toNat ∨ ($base).toNat + $szLit ≤ $j) :
      $miss ($setAt $base $ps).words $j $n := by
    induction $ps:ident with
    | nil => intro _ m; cases m
    | cons q rest ih =>
      intro w m
      simp only [$setAt:ident] at m
      rw [$(mkIdent `writesAt_words):ident $base q ($setAt $base rest), List.mem_append] at m
      cases m with
      | inl m => exact $(mkIdent `putAt_miss):ident $base q $j $n $hn $h w m
      | inr m => exact ih w m))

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
    let ι := mkIdent `ι
    elabCommand (← `(command| @[inline] def $(mkIdent `account) {$ι : Type}
      ($base : LeanSVM.Verify.VerifiedHandler.AccountSpec $ι) : LeanSVM.Verify.VerifiedHandler.AccountSpec $ι :=
      { $base with
        owner := match ($base).owner with
          | .any => .program
          | o => o
        minSize := $size, exactSize := some $size
        tag := some (0, $(lit v)), errTag := $err }))
    let i := mkIdent `i; let x := mkIdent `x; let h := mkIdent `h
    let spec := mkIdent ``LeanSVM.Verify.VerifiedHandler.AccountSpec
    elabCommand (← `(command| theorem $(mkIdent `account_sat) {$ι : Type} {$base : $spec $ι}
      {$x : LeanSVM.Verify.Query.Inputs $ι} {$i : $ι} ($h : ($(mkIdent `account) $base).Sat $x $i) :
      $size ≤ (($x).acct $i).data.size ∧ UInt64.ofNat (($x).acct $i).data.size = $size ∧
        byteArrayReadU32 (($x).acct $i).data 0 = $(mkIdent `marker) ∧
        (($base).owner = .any → (($x).acct $i).owner = ($x).pid) := by
      refine ⟨($h).minSize_le, ($h).exactSize _ rfl, ($h).tag 0 _ rfl, fun anyOwner => ?_⟩
      have o := ($h).owner
      simp only [$(mkIdent `account):ident, anyOwner] at o
      exact o))
  emitReadBytesAt record fields
  emitReaders fields
  emitRawReaders cases
  emitWriters record cases
  let size := fields.foldl (fun n f => max n (f.off + f.width)) 0
  emitWriteTheorems size marker fields cases
  emitFrameTheorems size fields
  elabCommand (← `(command| end $record))

end TypedRecord
end LeanSVM.Verify
