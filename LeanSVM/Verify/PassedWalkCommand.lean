import LeanSVM.Verify.DslAuto
import LeanSVM.Verify.PassedWalkWorks

/-!
# `svm_passed_walk name := w`

Writes the compiled form of the `Walk` constant `w` and proves that it is `w.entry`:

* `name.look`, `name.write`: one passed account in pass 1 and pass 2, unrolled
* `name.loop₁`, `name.loop₂`: the two loops
* `name.entry : Ptr → SolanaM Unit`: the program
* `name.entry_eq : name.entry = w.entry getClockSlot`
* `name.wellFormed : w.WellFormed`, clause by clause as `name.wf.table`, `name.wf.passed`, ...
* `name.ran`: `Walk.ran` for `name.entry`; its hypotheses are the transaction bounds and the success
* `name.works`: `Walk.works` for `name.entry`; its hypotheses say how the instruction is run and that `w.eval`
  succeeds. Compute units and transaction size are not modelled

A clause that does not hold is reported in words. A clause that holds but that the built-in proof does not
close can be proved by hand: declare `name.wf.words : w.WordsFit` (and so on) before the command.

Nothing generated has to be read: the theorems about a walk speak about `w.entry`.

Two limits, which `lean-svm build` reports in its own words:
* A write offset must not come out of a two-way choice inside `compute` (the spill gate refuses the store).
  Let the step return the flag, and choose the offset in `accWords` or `recWords`.
* The record size and the offsets of the used byte and the id word are packed 16 bits each (checked here).
-/
namespace LeanSVM.Verify.PassedWalk
open Lean Elab Command
open LeanSVM.Verify LeanSVM.Verify.HandlerContract
open scoped LeanSVM.Verify.Query

theorem fits_nil (size : Nat) : Contract.Fits size LeanSVM.Writes.nil.words := fun _ h => nomatch h

theorem sums_of_all {n : Nat} {len : UInt64} {la lr : Nat} {α γ δ ρ : Type} (w : Walk n len la lr α γ δ ρ)
    (h : w.sums.all (fun o => decide (o.toNat + 8 ≤ w.table.size.toNat)) = true) : w.SumsFit :=
  fun off hoff => of_decide_eq_true (List.all_eq_true.mp h off hoff)

theorem fits_put {size : Nat} {off v : UInt64} {next : LeanSVM.Writes} (h : off.toNat + 8 ≤ size)
    (rest : Contract.Fits size next.words) : Contract.Fits size (LeanSVM.Writes.put off v next).words :=
  fun f hf => by
    rcases List.mem_cons.mp hf with rfl | hf
    · exact h
    · exact rest f hf

/-- The definitions an entry has to unfold: all that `root` reaches and that the user or this library wrote.
    Other modules of `LeanSVM` are not looked into, except the one that declares `root` (a fixture). -/
private partial def reached (env : Environment) (root : Name) : Array Name :=
  go #[root] {} #[]
where
  core (n : Name) : Bool :=
    match env.getModuleIdxFor? n with
    | none => false
    | some i =>
      let m := env.header.moduleNames[i.toNat]!
      [`Init, `Std, `Lean, `LeanSVM].contains m.getRoot && env.getModuleIdxFor? root != some i
  go (work : Array Name) (seen : NameSet) (out : Array Name) : Array Name :=
    match work.back? with
    | none => out
    | some n =>
      let work := work.pop
      if seen.contains n then go work seen out else
      let seen := seen.insert n
      match env.find? n with
      | some (.defnInfo d) =>
        if core n || Compiler.hasNoInlineAttribute env n then go work seen out
        else go (work ++ d.value.getUsedConstants) seen (if Meta.isInstanceCore env n then out else out.push n)
      | _ => go work seen out

/-! ## Why a clause fails, in words. Only run after its proof failed. -/

private unsafe def natsImpl (t : Term) : TermElabM (List Nat) := do
  Term.evalTerm (List Nat) (mkApp (mkConst ``List [0]) (mkConst ``Nat)) t

@[implemented_by natsImpl] private opaque nats : Term → TermElabM (List Nat)

private unsafe def natImpl (e : Expr) : MetaM Nat :=
  Meta.evalExpr Nat (mkConst ``Nat) (mkApp (mkConst ``UInt64.toNat) e)

@[implemented_by natImpl] private opaque nat : Expr → MetaM Nat

private partial def putArgs (e : Expr) (out : Array Expr) : Array Expr :=
  let out := if e.isAppOfArity ``LeanSVM.Writes.put 3 then
    let off := e.getAppArgs[0]!
    if off.hasLooseBVars || off.hasFVar then out else out.push off
  else out
  match e with
  | .app f a => putArgs a (putArgs f out)
  | .lam _ t b _ | .forallE _ t b _ => putArgs b (putArgs t out)
  | .letE _ t v b _ => putArgs b (putArgs v (putArgs t out))
  | .mdata _ b | .proj _ _ b => putArgs b out
  | _ => out

/-- The offsets written as constants anywhere in the function `t` or in what it calls. -/
private def offsets (t : Term) : TermElabM (List Nat) := do
  let e ← Term.elabTerm t none
  let e ← Meta.whnf (← instantiateMVars e)
  let env ← getEnv
  let mut all := putArgs e #[]
  for c in e.getUsedConstants do
    for d in reached env c do
      if let some (.defnInfo i) := env.find? d then all := putArgs i.value all
  all.toList.mapM fun off => nat off

private def beyond (what into : String) (width size : Nat) (offs : List Nat) : List String :=
  (offs.eraseDups.filter fun o => o + width > size).map fun o =>
    s!"{what} at {o} does not fit into {size} bytes of {into}"

private def explain (w : Ident) : Name → TermElabM (List String)
  | `table => do
    let v ← nats (← `(match ($w).specs.find? (fun q => q.1 == ($w).table.acc) with
      | none => []
      | some q => [q.2.writable.toNat, (match q.2.owner with | .program => 1 | _ => 0), q.2.minSize.toNat,
          ($w).table.first.toNat, ($w).table.count.toNat, ($w).table.size.toNat]))
    let [writable, owned, min, first, count, size] := v | return ["the table account needs a spec in `specs`"]
    let fin ← offsets (← `(($w).finish))
    return (if writable == 0 then ["the table account needs `writable := true`"] else []) ++
      (if owned == 0 then ["the table account needs `owner := .program`"] else []) ++
      (if first + count * size > min then
        [s!"the table ends at byte {first + count * size}, its account has `minSize` {min}"] else []) ++
      beyond "`finish`: field" "the table account" 8 min fin
  | `passed => do
    let [writable, owned, min, la, accId, refs] ← nats (← `([($w).passed.writable.toNat,
        (match ($w).passed.owner with | .program => 1 | _ => 0), ($w).passed.minSize.toNat,
        (fun {n len la lr α γ δ ρ} (_ : LeanSVM.Verify.PassedWalk.Walk n len la lr α γ δ ρ) => la) $w,
        ($w).table.accId.toNat, ($w).backRefs.length])) | return []
    let back ← nats (← `(($w).backRefs.map fun r => r.1.toNat))
    return (if writable == 0 then ["a passed account needs `writable := true`"] else []) ++
      (if owned == 0 then ["a passed account needs `owner := .program`"] else []) ++
      (if min != la then [s!"`passed.minSize` is {min}, the views of a passed account are over {la} bytes"] else []) ++
      beyond "the id word `table.accId`" "the passed account" 8 la [accId] ++
      beyond "the back reference" "the passed account" 32 la back ++
      (if refs > 8 then [s!"{refs} back references, at most 8"] else [])
  | `unchecked => do
    let [signer, magic] ← nats (← `([($w).passed.signer.toNat, ($w).passed.magic.isSome.toNat])) | return []
    let tag ← nats (← `((($w).passed.tag.map fun t => t.1.toNat).toList))
    let [la] ← nats (← `([(fun {n len la lr α γ δ ρ} (_ : LeanSVM.Verify.PassedWalk.Walk n len la lr α γ δ ρ) =>
      la) $w])) | return []
    return (if signer == 1 then ["a passed account cannot be asked to sign"] else []) ++
      (if magic == 1 then ["a passed account cannot be asked for a `magic`; use `tag`"] else []) ++
      beyond "the tag" "the passed account" 4 la tag
  | `record => do
    let [lr, size, used, id, key] ← nats (← `([
        (fun {n len la lr α γ δ ρ} (_ : LeanSVM.Verify.PassedWalk.Walk n len la lr α γ δ ρ) => lr) $w,
        ($w).table.size.toNat, ($w).table.used.toNat, ($w).table.id.toNat, ($w).table.key.toNat])) | return []
    return (if lr != size then [s!"the record views are over {lr} bytes, `table.size` is {size}"] else []) ++
      (if size % 8 != 0 then [s!"record size {size} is not a multiple of 8"] else []) ++
      (if size ≥ 65536 then [s!"record size {size} is not below 65536"] else []) ++
      beyond "the used byte" "a record" 1 size [used] ++ beyond "the id word" "a record" 8 size [id] ++
      beyond "the key" "a record" 32 size [key]
  | `sums => do
    let [size] ← nats (← `([($w).table.size.toNat])) | return []
    return beyond "the summed word" "a record" 8 size (← nats (← `(($w).sums.map fun o => o.toNat)))
  | `words => do
    let [la, size] ← nats (← `([
        (fun {n len la lr α γ δ ρ} (_ : LeanSVM.Verify.PassedWalk.Walk n len la lr α γ δ ρ) => la) $w,
        ($w).table.size.toNat])) | return []
    return beyond "`accWords`: field" "the passed account" 8 la (← offsets (← `(($w).step.accWords))) ++
      beyond "`recWords`: field" "the record" 8 size (← offsets (← `(($w).step.recWords)))
  | _ => return []

/-- The statement and the built-in proof of each clause of `WellFormed`. `ids` are the author's definitions. -/
private def clause (w : Ident) (ids : Array Ident) (lemmas : TSyntaxArray ``Lean.Parser.Tactic.simpLemma)
    (thm : Ident) : Name → CommandElabM Command
  | `table => `(theorem $thm : ($w).TableFits := by
      refine ⟨_, List.mem_of_find?_eq_some (p := fun q => q.1 == ($w).table.acc) rfl, rfl, rfl, by decide,
        fun a st sums => ?_⟩
      repeat' first
        | exact LeanSVM.Verify.PassedWalk.fits_nil _
        | refine LeanSVM.Verify.PassedWalk.fits_put (by decide) ?_
        | split
        | dsimp only [$lemmas,*])
  | `passed => `(theorem $thm : ($w).PassedFits := ⟨rfl, rfl, rfl, by decide, by decide, by decide⟩)
  | `unchecked => `(theorem $thm : ($w).Unchecked := ⟨rfl, rfl, fun _ _ h => by cases h <;> decide⟩)
  | `record => `(theorem $thm : ($w).RecordFits := ⟨rfl, by decide, by decide, by decide, by decide, by decide⟩)
  | `bounded => `(theorem $thm : ($w).ReadBounded := by
      refine LeanSVM.Verify.VerifiedHandler.guardedRead_bounded _ _ _ _ ?wf (fun x _ sat _ => ?read)
      case wf => dsl_each decide
      case read =>
        unfold $w:ident
        svm_query_bounds [$ids,*]
        all_goals
          show LeanSVM.Verify.Query.Fits _ _ _ _
          apply LeanSVM.Verify.fits_of_specs sat
          case mem => dsl_mem
          all_goals decide)
  | `sums => `(theorem $thm : ($w).SumsFit := LeanSVM.Verify.PassedWalk.sums_of_all _ rfl)
  | _ => `(theorem $thm : ($w).WordsFit := by
      intro v
      refine ⟨?_, ?_⟩
      all_goals
        repeat' first
          | exact LeanSVM.Verify.PassedWalk.fits_nil _
          | refine LeanSVM.Verify.PassedWalk.fits_put (by decide) ?_
          | split
          | dsimp only [$lemmas,*])

private def clauses : List (Name × Name) :=
  [(`table, ``Walk.TableFits), (`passed, ``Walk.PassedFits), (`unchecked, ``Walk.Unchecked),
   (`record, ``Walk.RecordFits), (`bounded, ``Walk.ReadBounded), (`sums, ``Walk.SumsFit),
   (`words, ``Walk.WordsFit)]

/-- Proves `name.wf.*` and `name.wellFormed`. False, with the errors logged, if a clause fails. -/
private def proveWellFormed (name w : Ident) (ids : Array Ident) : CommandElabM Bool := do
  let mut proofs : Array Term := #[]
  for (c, prop) in clauses do
    let thm := mkIdentFrom name (name.getId ++ `wf ++ c)
    proofs := proofs.push thm
    if (← getEnv).contains ((← getCurrNamespace) ++ thm.getId) then continue
    let lemmas ← ids.mapM fun i => `(Lean.Parser.Tactic.simpLemma| $i:ident)
    let cmd ← clause w ids lemmas thm c
    let before ← get
    modify fun s => { s with messages := {} }
    withScope (fun s => { s with opts := Elab.async.set s.opts false }) (elabCommand cmd)
    let new := (← get).messages
    if !new.hasErrors then
      modify fun s => { s with messages := before.messages ++ new }
      continue
    set before
    let why ← liftTermElabM <| explain w c
    if why.isEmpty then
      modify fun s => { s with messages := before.messages ++ new }
      logErrorAt name m!"the built-in proof of `{.ofConstName prop}` failed. Prove it yourself, before this \
        command, as `theorem {thm.getId} : {w.getId.replacePrefix `_root_ .anonymous}.{prop.componentsRev.head!}`"
    else
      logErrorAt name m!"{"\n".intercalate why}"
    return false
  elabCommand (← `(theorem $(mkIdentFrom name (name.getId ++ `wellFormed)) : ($w).WellFormed :=
    ⟨$(proofs[0]!), $(proofs[1]!), $(proofs[2]!), $(proofs[3]!), $(proofs[4]!), $(proofs[5]!), $(proofs[6]!)⟩))
  return true

syntax (name := passedWalkCmd) "svm_passed_walk " ident " := " ident : command

@[command_elab passedWalkCmd] def elabPassedWalk : CommandElab
  | `(svm_passed_walk $name:ident := $walk:ident) => do
    let w ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo walk
    let ids := (reached (← getEnv) w).map mkIdent
    let w := mkIdent (`_root_ ++ w)
    let part (s : Name) := mkIdent (name.getId ++ s)
    let look := part `look
    let write := part `write
    let loop₁ := part `loop₁
    let loop₂ := part `loop₂
    let entry := part `entry
    unless ← proveWellFormed name w ids do return
    elabCommand (← `(
      theorem $(part `packs) : ($w).table.size.toNat < 65536 ∧ ($w).table.used.toNat < 65536 ∧
          ($w).table.id.toNat < 65536 := by decide))
    elabCommand (← `(
      @[noinline] def $look (acc first run : LeanSVM.Ptr) : LeanSVM.SolanaM Unit :=
        unroll_entry_flat [LeanSVM.Verify.PassedWalk.lookBody, $ids,*]
          (LeanSVM.Verify.PassedWalk.lookBody $w acc first run)))
    elabCommand (← `(
      @[noinline] def $write (acc first run : LeanSVM.Ptr) : LeanSVM.SolanaM Unit :=
        unroll_entry_flat [LeanSVM.Verify.PassedWalk.writeBody, $ids,*]
          (LeanSVM.Verify.PassedWalk.writeBody $w acc first run)))
    for (loop, body, model) in [(loop₁, look, ``lookLoop), (loop₂, write, ``writeLoop)] do
      elabCommand (← `(
        def $loop (acc : LeanSVM.AccountView) (first run : LeanSVM.Ptr) (count i : UInt64) :
            LeanSVM.SolanaM Unit := do
          if h : i ≥ count then return ()
          else
            $body:ident acc first run
            $loop:ident (← LeanSVM.AccountView.nextCursor acc) first run count (i + 1)
        termination_by (count - i).toNat
        decreasing_by exact LeanSVM.Verify.PassedWalk.up h))
      let model := mkIdent model
      let bodyModel := mkIdent (if body == look then ``lookBody else ``writeBody)
      elabCommand (← `(
        theorem $(mkIdent (loop.getId.appendAfter "_eq")) : $loop = $model $w :=
          LeanSVM.Verify.PassedWalk.loop_eq ($bodyModel $w) _ _
            (fun acc first run count i => by
              rw [$loop:ident, show $body acc first run = $bodyModel $w acc first run from by
                unfold $body; exact LeanSVM.Verify.DslEvent.verifiedBody_eq _ _]
              split <;> rfl)
            (fun acc first run count i => by rw [$model:ident]; split <;> rfl)))
    elabCommand (← `(
      def $entry (input : LeanSVM.Ptr) : LeanSVM.SolanaM Unit :=
        unroll_entry_flat [LeanSVM.Verify.PassedWalk.main, $ids,*]
          (LeanSVM.Verify.PassedWalk.main $w $loop₁ $loop₂ LeanSVM.getClockSlot input)))
    elabCommand (← `(
      theorem $(part `entry_eq) : $entry = ($w).entry LeanSVM.getClockSlot := by
        funext input
        unfold $entry LeanSVM.Verify.PassedWalk.Walk.entry
        refine (LeanSVM.Verify.DslEvent.verifiedBody_eq _ _).trans ?_
        rw [$(mkIdent (loop₁.getId.appendAfter "_eq")):ident,
          $(mkIdent (loop₂.getId.appendAfter "_eq")):ident]))
    elabCommand (← `(
      theorem $(part `ran) {c c' : LeanSVM.Verify.Chain} {ms : List LeanSVM.Verify.TxAccMeta}
          {sg : List LeanSVM.Verify.Pubkey} {ix : ByteArray} {pid : LeanSVM.Verify.Pubkey}
          (bounds : LeanSVM.Verify.AgaveTxBounds c ms sg ix)
          (success : LeanSVM.Verify.Ran $entry c ms sg ix pid c') :
          type_of% (($w).ran $(part `wellFormed) bounds ($(part `entry_eq) ▸ success)) :=
        ($w).ran $(part `wellFormed) bounds ($(part `entry_eq) ▸ success)))
    elabCommand (← `(
      theorem $(part `works) :
          type_of% (($w).worksFor $entry $(part `entry_eq) $(part `wellFormed)) :=
        ($w).worksFor $entry $(part `entry_eq) $(part `wellFormed)))
  | _ => throwUnsupportedSyntax

end LeanSVM.Verify.PassedWalk
