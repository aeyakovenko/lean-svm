import LeanSVM.Verify.PassedWalkRun

/-!
# `svm_passed_walk name := w`

Writes the compiled form of the `Walk` constant `w` and proves that it is `w.entry`:

* `name.look`, `name.write`: one passed account in pass 1 and pass 2, unrolled
* `name.loop₁`, `name.loop₂`: the two loops
* `name.entry : Ptr → SolanaM Unit`: the program
* `name.entry_eq : name.entry = w.entry getClockSlot`

Nothing generated has to be read: the theorems about a walk speak about `w.entry`.

Two limits, which `lean-svm build` reports in its own words:
* A write offset must not come out of a two-way choice inside `compute` (the spill gate refuses the store).
  Let the step return the flag, and choose the offset in `accWords` or `recWords`.
* The record size and the offsets of the used byte and the id word are packed 16 bits each (checked here).
-/
namespace LeanSVM.Verify.PassedWalk
open Lean Elab Command

/-- The definitions an entry has to unfold: all that `root` reaches and that the user or this library wrote. -/
private partial def reached (env : Environment) (root : Name) : Array Name :=
  go #[root] {} #[]
where
  core (n : Name) : Bool :=
    match env.getModuleIdxFor? n with
    | none => false
    | some i =>
      let m := env.header.moduleNames[i.toNat]!
      [`Init, `Std, `Lean, `LeanSVM].contains m.getRoot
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
  | _ => throwUnsupportedSyntax

end LeanSVM.Verify.PassedWalk
