import Lean
import LeanSVM.Input

/-!
Generate fixed-arity account readers at elaboration time. The compiler still sees a
match on a natural number and a straight-line sequence of cursor advances. There is
no runtime array of accounts or loop over an arity parameter.
-/

namespace LeanSVM.Verify.DslFlatArity

open Lean Elab Command

/-- Declare the slot table and its projections. With `with_unpack`, also generate
the flat continuation reader and the bridge from nested `Fin.cases`. -/
scoped syntax (name := declareFlatArity) "declare_flat_arity " num (" with_unpack")? : command

@[command_elab declareFlatArity] private def elabFlatArity : CommandElab := fun stx => do
  let some n := stx[1].isNatLit? | throwUnsupportedSyntax
  unless 1 ≤ n && n ≤ 8 do
    throwErrorAt stx[1] "expected an account count from 1 to 8"
  let name := fun s => mkIdent (Name.mkSimple s)
  let lit := fun i : Nat => (⟨Syntax.mkNumLit (toString i)⟩ : Term)
  let width := lit n
  let slot := name s!"slot{n}"
  let args := (Array.range n).map fun i => name s!"a{i}"
  let last := args.back!
  let mut alts : Array (TSyntax ``Parser.Term.matchAlt) := #[]
  for i in [:n-1] do
    alts := alts.push (← `(Lean.Parser.Term.matchAltExpr| | $(lit i) => $(args[i]!)))
  alts := alts.push (← `(Lean.Parser.Term.matchAltExpr| | _ => $last))
  elabCommand (← `(command|
    @[inline] def $slot ($[$args:ident]* : AccountView) (i : Fin $width) : AccountView :=
      match i.val with $alts:matchAlt*))
  for i in [:n] do
    let proj := name s!"slot{n}_{i}"
    elabCommand (← `(command|
      theorem $proj ($[$args:ident]* : AccountView) :
          $slot $args* $(lit i) = $(args[i]!) := rfl))

  if stx[2].isNone then return
  let mut cases ← `(Fin.elim0)
  for a in args.reverse do
    cases ← `(Fin.cases $a $cases)
  let mut branches : Array (TSyntax ``Parser.Term.matchAlt) := #[]
  for i in [:n] do
    branches := branches.push (← `(Lean.Parser.Term.matchAltExpr| | $(lit i), _ => rfl))
  let eq := name s!"fin_cases_eq_slot{n}"
  elabCommand (← `(command|
    theorem $eq ($[$args:ident]* : AccountView) : $cases = $slot $args* := by
      funext i
      rcases i with ⟨v, hv⟩
      exact match v, hv with $branches:matchAlt*))

  let unpack := name s!"unpack{n}"
  let α := name "α"
  let input := name "input"
  let err := name "dupErr"
  let mut kType ← `(ByteSlice → Ptr → SolanaM $α)
  let mut steps : Array (TSyntax ``Parser.Term.doSeqItem) := #[]
  for i in [:n] do
    kType ← `(AccountView → $kType)
    let a := args[i]!
    if i == 0 then
      steps := steps.push (← `(Lean.Parser.Term.doSeqItem| let $a:ident := Input.firstAccount $input))
    else
      steps := steps.push (← `(Lean.Parser.Term.doSeqItem| let $a:ident ← AccountView.nextCursor $(args[i-1]!)))
    steps := steps.push (← `(Lean.Parser.Term.doSeqItem| AccountView.requireNonDup $a $err))
  elabCommand (← `(command|
    @[inline] def $unpack {$α : Type} ($input : Ptr) ($err : UInt64 := Err.invalidAccountData)
        (kont : $kType) : SolanaM $α := do
      let num ← Input.numAccounts $input
      SolanaM.require (num >= $width) Err.notEnoughAccountKeys
      $[$steps]*
      let cur ← AccountView.nextCursor $last
      let after ← Input.skipAccounts cur (num - $width)
      let ixLen ← rawLoadU64 after
      let ixPtr := after + 8
      kont $args* { ptr := ixPtr, len := ixLen } (ixPtr + ixLen)))

end LeanSVM.Verify.DslFlatArity
