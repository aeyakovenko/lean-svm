/-
  Examples.CallSeven
  Outlined calls with six, seven and nine argument words (lean-svm#173). Words six and seven travel in
  `r6` and `r7`; with more than seven, words five and up go through the argument pack. A helper that
  can fail returns its tag and word in `r0` and `r1`. `svm-runner/tests/call_seven.rs` runs the
  certified program.
-/
import LeanSVM.Compiler.CertifyDriver
import LeanSVM.Verify.Hygiene

namespace Examples.CallSeven
open LeanSVM

/-- Six argument words. The result depends on their order. -/
@[noinline] def mix6 (a b c d e f : UInt64) : UInt64 :=
  ((((a * 31 + b) * 31 + c) * 31 + d) * 31 + e) * 31 + f

/-- Seven argument words. -/
@[noinline] def mix7 (a b c d e f g : UInt64) : UInt64 :=
  (((((a * 37 + b) * 37 + c) * 37 + d) * 37 + e) * 37 + f) * 37 + g

/-- Six argument words of a helper that can fail. -/
@[noinline] def check6 (a b c d e f : UInt64) : SolanaM UInt64 := do
  SolanaM.require (a != 0) 7
  return ((((a * 41 + b) * 41 + c) * 41 + d) * 41 + e) * 41 + f

/-- Nine argument words of a helper that can fail. -/
@[noinline] def check9 (a b c d e f g h i : UInt64) : SolanaM UInt64 := do
  SolanaM.require (i != 1) 11
  return ((((((((a * 43 + b) * 43 + c) * 43 + d) * 43 + e) * 43 + f) * 43 + g) * 43 + h) * 43) + i

/-- Reads seven words and stores one result of each call. `a` and `g` live across the calls. -/
def entry (input : Ptr) : SolanaM Unit := do
  let (acc, ix, _) ← Input.parse1 input
  let a ← loadU64 ix.ptr 0
  let b ← loadU64 ix.ptr 8
  let c ← loadU64 ix.ptr 16
  let d ← loadU64 ix.ptr 24
  let e ← loadU64 ix.ptr 32
  let f ← loadU64 ix.ptr 40
  let g ← loadU64 ix.ptr 48
  let x := mix6 a b c d e f
  let y := mix7 a b c d e f g
  let z ← check6 g f e d c b
  let u ← check9 g f e d c b a g a
  storeU64 (AccountView.dataPtr acc) 0 (x + a)
  storeU64 (AccountView.dataPtr acc) 8 (y + g)
  storeU64 (AccountView.dataPtr acc) 16 (z + a)
  storeU64 (AccountView.dataPtr acc) 24 (u + a)

open Lean Elab Command in
#eval show CommandElabM Unit from do
  match Compiler.compileEntrypointCertifiedStrict (← getEnv) ``entry with
  | .error e => throwError s!"CallSeven must certify: {e}"
  | .ok res =>
    unless res.lowerValid && res.optValid && res.refinementValid do
      throwError "CallSeven is missing a certificate"
    for prog in [res.rawProg, res.optProg] do
      let sizes := (prog.entry.blocks.toList.flatMap (·.stmts.toList)).filterMap fun
        | .call _ _ args | .callTagWord _ _ _ args => some args.size
        | _ => none
      unless sizes == [6, 7, 6, 5] do
        throwError s!"CallSeven: call argument counts {sizes}, want [6, 7, 6, 5]"

end Examples.CallSeven
