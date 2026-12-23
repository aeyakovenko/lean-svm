import LeanSVM.Verify.TypedRecordForm
import LeanSVM.Verify.TypedRecordLemmas

/-!
# Records in handlers: the statements

`svm_record_theorems R`, written once in a proof module for a record `R` of `TypedRecordForm`, proves in `R`:

* `eval_q.f`, `get_q.f` (and `..qAt..`): a read returns the field of `readBytes` (`readBytesAt`).
* `readBytes_set`: after the words of `R.set ps`, `readBytes` is the old record changed by `Put.apply` for each put;
  needs `R.size ≤ data.size`. `readBytesAt_setAt` also needs `data.size < 2 ^ 64`.
* `readBytesAt_outside`: stores that miss the record leave it unchanged. `setAt_miss`: the stores of `R.setAt base`
  miss every range outside the record at `base`.
* `set_miss`, `set_fits`, `setAt_fits`: the stores of `R.set` and `R.setAt` lie inside the record.
* `fits_q.f`, `fits_qAt.f`: a read is in bounds in an account that is long enough.
* `setAt_bytes`: `R.setAt base` leaves every byte outside the record at `base` as it was.
* `readBytes_init`, `readBytesAt_initAt`: after `init` the record is the given one, whatever the account held.
* With a marker: `account_sat`, what a passed `R.account` check says; `account_wellFormed`; `set_marker`, no put list
  changes the marker; `init_marker`, `init` stores it.
-/
set_option autoImplicit false

namespace LeanSVM.Verify

syntax (name := svmRecordThmCmd) "svm_record_theorems " ident : command

namespace TypedRecord
open Lean Elab Command

/-- `R.eval_q.f` and `R.get_q.f` (and `..qAt..`): each reader returns the field of `readBytes` (`readBytesAt`). -/
def emitReadTheorems (fields : Array RField) : CommandElabM Unit := do
  for f in fields do
    let n := f.name.getId
    let here := mkIdent (`q ++ n); let there := mkIdent (`qAt ++ n)
    let base := mkIdent `base; let x := mkIdent `x; let i := mkIdent `i; let l := mkIdent `l
    let proj := mkIdent n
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

/-- `R.fits_q.f` and `R.fits_qAt.f`: the read of a field is in bounds when the account is long enough. A passed
`R.account` check gives its length (`account_sat`). -/
def emitFitTheorems (size : Nat) (fields : Array RField) (cases : Array PutCase) : CommandElabM Unit := do
  -- the field readers, then the whole-word readers `raw<n>`
  let raws : Array RField := cases.filterMap fun c =>
    if c.parts.isSome then some ⟨mkIdent c.ctor.getId, `u64, 8, c.words[0]!.1⟩ else none
  for f in fields ++ raws do
    if f.width == 2 then continue
    let n := f.name.getId
    let base := mkIdent `base; let x := mkIdent `x; let i := mkIdent `i; let len := mkIdent `len
    let m := mkIdent `n; let room := mkIdent `room
    let fits := mkIdent ``LeanSVM.Verify.Query.Fits
    let inputs := mkIdent ``LeanSVM.Verify.Query.Inputs
    let off := lit f.off; let w := lit f.width; let size := lit size
    elabCommand (← `(command| theorem $(mkIdent (`fits_q ++ n)) {ι : Type} {$x : $inputs ι} {$i : ι} {$m : UInt64}
        ($len : UInt64.ofNat (($x).acct $i).data.size = $m) ($room : $size ≤ ($m).toNat := by decide) :
        $fits $x $i $off $w := by
      change $(lit (f.off + f.width)) ≤ (UInt64.ofNat (($x).acct $i).data.size).toNat
      rw [$len:ident]
      omega))
    let o : Term ← if f.off == 0 then `($base) else `($base + $off)
    let proof : TSyntax `tactic ← if f.off == 0 then `(tactic| omega)
      else `(tactic| (rw [LeanSVM.Verify.TypedRecord.toNat_at (size := $size) (n := ($m).toNat) $room
        ($m).toNat_lt (by decide)]; simp only [UInt64.reduceToNat]; omega))
    elabCommand (← `(command| theorem $(mkIdent (`fits_qAt ++ n)) {ι : Type} {$x : $inputs ι} {$i : ι} {$m : UInt64}
        ($len : UInt64.ofNat (($x).acct $i).data.size = $m) ($base : UInt64)
        ($room : ($base).toNat + $size ≤ ($m).toNat) : $fits $x $i $o $w := by
      change ($o).toNat + $w ≤ (UInt64.ofNat (($x).acct $i).data.size).toNat
      rw [$len:ident]
      $proof:tactic))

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
  let inj := mkIdent `mk.injEq
  let close : TSyntax `tactic ← if proofs.size == 1 then `(tactic| (rw [$inj:ident]; exact $(proofs[0]!)))
    else `(tactic| (rw [$inj:ident]; exact ⟨$proofs,*⟩))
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
  elabCommand (← `(command| theorem $(mkIdent `setAt_bytes) ($data : ByteArray) ($base : UInt64) ($ps : List $put)
      ($j : Nat) ($hn : ($base).toNat + $szLit < 2 ^ 64) ($h : $j < ($base).toNat ∨ ($base).toNat + $szLit ≤ $j) :
      byteArrayRead ($apw $data ($setAt $base $ps).words) $j = byteArrayRead $data $j :=
    LeanSVM.Verify.TypedRecord.read8_miss $data _ $j
      ($(mkIdent `setAt_miss):ident $base $ps $j 1 $hn (by omega))))

/-- `R.account_sat`, `R.account_wellFormed`. -/
def emitAccountTheorems (size : Nat) : CommandElabM Unit := do
  let ι := mkIdent `ι; let base := mkIdent `base; let n := mkIdent `n; let fit := mkIdent `fit
  let size := lit size
  let i := mkIdent `i; let x := mkIdent `x; let h := mkIdent `h
  let spec := mkIdent ``LeanSVM.Verify.VerifiedHandler.AccountSpec
  elabCommand (← `(command| theorem $(mkIdent `account_sat) {$ι : Type} {$n : UInt64} {$base : $spec $ι}
    {$x : LeanSVM.Verify.Query.Inputs $ι} {$i : $ι} ($h : ($(mkIdent `accountOf) $n $base).Sat $x $i)
    ($fit : $size ≤ ($n).toNat := by decide) :
    $size ≤ (($x).acct $i).data.size ∧ UInt64.ofNat (($x).acct $i).data.size = $n ∧
      byteArrayReadU32 (($x).acct $i).data 0 = $(mkIdent `marker) ∧
      (($base).owner = .any → (($x).acct $i).owner = ($x).pid) := by
    refine ⟨Nat.le_trans $fit ($h).minSize_le, ($h).exactSize _ rfl, ($h).tag 0 _ rfl, fun anyOwner => ?_⟩
    have o := ($h).owner
    simp only [$(mkIdent `accountOf):ident, anyOwner] at o
    exact o))
  elabCommand (← `(command| theorem $(mkIdent `accountOf_wellFormed) {$ι : Type} ($n : UInt64) ($base : $spec $ι)
    ($h : ($base).magic = none) ($fit : 4 ≤ ($n).toNat) : ($(mkIdent `accountOf) $n $base).WellFormed := by
    refine ⟨?_, $fit⟩
    simp only [$(mkIdent `accountOf):ident, $h:ident]))
  elabCommand (← `(command| theorem $(mkIdent `account_wellFormed) {$ι : Type} ($base : $spec $ι)
    ($h : ($base).magic = none := by rfl) : ($(mkIdent `account) $base).WellFormed :=
    $(mkIdent `accountOf_wellFormed):ident $size $base $h (by decide)))

/-- `R.set_miss`, `R.set_fits`, and with a marker `R.set_marker`: where the words of `R.set` go. -/
def emitSetTheorems (size : Nat) (marker : Option Nat) (cases : Array PutCase) : CommandElabM Unit := do
  let put := mkIdent `Put; let p := mkIdent `p; let ps := mkIdent `ps; let j := mkIdent `j; let n := mkIdent `n
  let h := mkIdent `h; let data := mkIdent `data; let m := mkIdent `m
  let writes := mkIdent `Put.writes; let set := mkIdent `set
  let miss : Ident := mkIdent ``LeanSVM.Verify.TypedRecord.Miss
  let apw : Ident := mkIdent ``LeanSVM.Verify.DslLifecycle.applyWordsBytes
  let fits : Ident := mkIdent `LeanSVM.Verify.HandlerContract.Contract.Fits
  let szLit := lit size
  let writeLemmas : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) ← #[writes, mkIdent ``LeanSVM.Writes.put,
    mkIdent ``LeanSVM.Writes.nil, miss, fits, mkIdent ``List.forall_mem_cons].mapM
      fun u => `(Lean.Parser.Tactic.simpLemma| $u:ident)
  -- every store of one put lies inside the record
  elabCommand (← `(command| theorem $(mkIdent `put_inside) ($p : $put) :
      ∀ w ∈ ($writes $p .nil).words, w.1.toNat + 8 ≤ $szLit := by
    cases $p:ident
    all_goals
      simp only [$writeLemmas,*]
      repeat' apply And.intro
      all_goals first | decide | simp))
  elabCommand (← `(command| theorem $(mkIdent `set_inside) ($ps : List $put) :
      ∀ w ∈ ($set $ps).words, w.1.toNat + 8 ≤ $szLit := by
    induction $ps:ident with
    | nil => intro _ m; cases m
    | cons q rest ih =>
      intro w m
      simp only [$set:ident] at m
      rw [$(mkIdent `writes_words):ident q ($set rest), List.mem_append] at m
      cases m with
      | inl m => exact $(mkIdent `put_inside):ident q w m
      | inr m => exact ih w m))
  elabCommand (← `(command| theorem $(mkIdent `set_miss) ($ps : List $put) ($j $n : Nat) ($h : $szLit ≤ $j) :
      $miss ($set $ps).words $j $n :=
    fun w $m => Or.inl (Nat.le_trans ($(mkIdent `set_inside):ident $ps w $m) $h)))
  elabCommand (← `(command| theorem $(mkIdent `set_fits) ($ps : List $put) ($n : Nat) ($h : $szLit ≤ $n) :
      $fits $n ($set $ps).words :=
    fun w $m => Nat.le_trans ($(mkIdent `set_inside):ident $ps w $m) $h))
  let base := mkIdent `base
  elabCommand (← `(command| theorem $(mkIdent `setAt_fits) ($base : UInt64) ($ps : List $put) ($n : Nat)
      ($h : ($base).toNat + $szLit ≤ $n) (small : ($base).toNat + $szLit < 2 ^ 64) :
      $fits $n ($(mkIdent `setAt) $base $ps).words := by
    intro w $m
    have miss := $(mkIdent `setAt_miss):ident $base $ps (($base).toNat + $szLit) (2 ^ 64) small
      (Or.inr (Nat.le_refl _)) w $m
    have := (Prod.fst w).toNat_lt
    omega))
  let some v := marker | return
  -- the puts keep the marker; `.header` stores it
  let header := mkIdent `header_marker
  let some first := cases.find? (·.ctor.getId == `header) | throwError "a marked record has a header put"
  let size8 := mkIdent `fit
  let headerVars : Array Term := first.args.map fun f => ⟨(var f).raw⟩
  let headerBinders ← first.args.mapM fun f => `(Lean.Parser.Term.bracketedBinderF| ($(var f) : $(mkIdent f.ty)))
  elabCommand (← `(command| theorem $header ($data : ByteArray) $headerBinders* ($size8 : $szLit ≤ ($data).size) :
      byteArrayReadU32 ($apw $data ($writes ($(mkIdent `Put.header) $headerVars*) .nil).words) 0
        = $(mkIdent `marker) := by
    simp only [$writeLemmas,*, LeanSVM.Verify.TypedRecord.applyWordsBytes_cons,
      LeanSVM.Verify.TypedRecord.applyWordsBytes_nil, UInt64.reduceToNat]
    rw [LeanSVM.Verify.TypedRecord.read32_in _ 0 0 _ (by
      have := ($data).size
      omega)]
    show _ = ($(lit v) : UInt32)
    generalize ($(lit v) : UInt32) = mk
    record_bits UInt32.toBitVec_inj.mp))
  let proofs ← cases.mapM fun c => do
    let vars : Array Term := c.args.map fun f => ⟨(var f).raw⟩
    let pat ← `($(mkIdent (`Put ++ c.ctor.getId)) $vars*)
    let body : Term ← if c.words[0]!.1 == 0 then `($header $data $vars* $size8)
      else `((LeanSVM.Verify.TypedRecord.read32_miss $data _ 0 (by
          simp only [$writeLemmas,*]
          repeat' apply And.intro
          all_goals
            first
              | exact fun _ m => nomatch m
              | (refine Or.inr ?_; simp))).trans $h)
    pure (pat, body)
  let ppats := proofs.map (·.1); let bodies := proofs.map (·.2)
  elabCommand (← `(command| theorem $(mkIdent `put_marker) ($data : ByteArray) ($p : $put)
      ($size8 : $szLit ≤ ($data).size) ($h : byteArrayReadU32 $data 0 = $(mkIdent `marker)) :
      byteArrayReadU32 ($apw $data ($writes $p .nil).words) 0 = $(mkIdent `marker) :=
    match $p:ident with $[| $ppats => $bodies]*))
  elabCommand (← `(command| theorem $(mkIdent `set_marker) ($data : ByteArray) ($ps : List $put)
      ($size8 : $szLit ≤ ($data).size) ($h : byteArrayReadU32 $data 0 = $(mkIdent `marker)) :
      byteArrayReadU32 ($apw $data ($set $ps).words) 0 = $(mkIdent `marker) := by
    induction $ps:ident generalizing $data:ident with
    | nil => exact $h
    | cons q rest ih =>
      simp only [$set:ident]
      rw [$(mkIdent `writes_words):ident q ($set rest), LeanSVM.Verify.DslLifecycle.applyWordsBytes_append]
      exact ih _ (by rw [LeanSVM.Verify.DslLifecycle.applyWordsBytes_size]; exact $size8)
        ($(mkIdent `put_marker):ident $data q $size8 $h)))

/-- `R.readBytes_init`, `R.readBytesAt_initAt`: after `init` the record is the given one, whatever the account held.
With a marker, `R.init_marker`: the account then carries it. -/
def emitInitTheorems (record : Ident) (size : Nat) (marker : Option Nat) (cases : Array PutCase) :
    CommandElabM Unit := do
  let data := mkIdent `data; let base := mkIdent `base; let r := mkIdent `r; let h := mkIdent `h
  let hn := mkIdent `hn; let apw : Ident := mkIdent ``LeanSVM.Verify.DslLifecycle.applyWordsBytes
  let szLit := lit size
  elabCommand (← `(command| theorem $(mkIdent `readBytes_init) ($data : ByteArray) ($r : $record)
      ($h : $szLit ≤ ($data).size) :
      $(mkIdent `readBytes) ($apw $data ($(mkIdent `init) $r).words) = $r := by
    cases $r:ident
    rw [$(mkIdent `init):ident, $(mkIdent `readBytes_set):ident _ _ $h]
    simp only [List.foldl_cons, List.foldl_nil, $(mkIdent `Put.apply):ident]))
  elabCommand (← `(command| theorem $(mkIdent `readBytesAt_initAt) ($data : ByteArray) ($base : UInt64) ($r : $record)
      ($h : ($base).toNat + $szLit ≤ ($data).size) ($hn : ($data).size < 2 ^ 64) :
      $(mkIdent `readBytesAt) ($apw $data ($(mkIdent `initAt) $base $r).words) $base = $r := by
    cases $r:ident
    rw [$(mkIdent `initAt):ident, $(mkIdent `readBytesAt_setAt):ident _ _ _ $h $hn]
    simp only [List.foldl_cons, List.foldl_nil, $(mkIdent `Put.apply):ident]))
  if marker.isNone then return
  let rest ← ((cases.filter (·.parts.isNone)).filter (·.ctor.getId != `header)).mapM fun c => do
    let vals : Array Term := c.args.map fun f => ⟨(mkIdent (`r ++ f.name.getId)).raw⟩
    `($(mkIdent (`Put ++ c.ctor.getId)) $vals*)
  let some first := cases.find? (·.ctor.getId == `header) | return
  let vals : Array Term := first.args.map fun f => ⟨(mkIdent (`r ++ f.name.getId)).raw⟩
  elabCommand (← `(command| theorem $(mkIdent `init_marker) ($data : ByteArray) ($r : $record)
      ($h : $szLit ≤ ($data).size) :
      byteArrayReadU32 ($apw $data ($(mkIdent `init) $r).words) 0 = $(mkIdent `marker) := by
    change byteArrayReadU32 ($apw $data ($(mkIdent `Put.writes) ($(mkIdent `Put.header) $vals*)
      ($(mkIdent `set) [$rest,*])).words) 0 = _
    rw [$(mkIdent `writes_words):ident, LeanSVM.Verify.DslLifecycle.applyWordsBytes_append]
    exact $(mkIdent `set_marker):ident _ _ (by rw [LeanSVM.Verify.DslLifecycle.applyWordsBytes_size]; exact $h)
      ($(mkIdent `header_marker):ident $data $vals* $h)))

@[command_elab svmRecordThmCmd] def elabSvmRecordTheorems : CommandElab := fun stx => do
  let name : Ident := ⟨stx[1]⟩
  let full ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo name
  let some info := (recordExt.getState (← getEnv)).find? full
    | throwErrorAt name "not a record declared with `svm_struct .. marker` or `svm_struct .. unmarked`"
  let fields := info.fields
  let size := fields.foldl (fun n f => max n (f.off + f.width)) 0
  let word0 ← info.marker.mapM fun v => `(($(lit v) : UInt32).toUInt64)
  let cases ← putCases word0 fields
  withScope (fun s => { s with currNamespace := full }) do
    if info.marker.isSome then emitAccountTheorems size
    emitReadTheorems fields
    emitFitTheorems size fields cases
    emitWriteTheorems size info.marker fields cases
    emitFrameTheorems size fields
    emitSetTheorems size info.marker cases
    emitInitTheorems name size info.marker cases

end TypedRecord
end LeanSVM.Verify
