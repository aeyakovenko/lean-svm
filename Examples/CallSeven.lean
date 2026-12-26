/-
  Examples.CallSeven
  Outlined calls with six and seven argument words (lean-svm#173), the most a call passes. Words six and
  seven travel in `r6` and `r7`. A helper that can fail returns its tag and word in `r0` and `r1`. A
  `@[noinline]` helper with more than seven words is refused. `svm-runner/tests/call_seven.rs` runs the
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

/-- Seven argument words of a helper that can fail. -/
@[noinline] def check7 (a b c d e f g : UInt64) : SolanaM UInt64 := do
  SolanaM.require (g != 1) 11
  return (((((a * 43 + b) * 43 + c) * 43 + d) * 43 + e) * 43 + f) * 43 + g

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
  let u ← check7 g f e d c b a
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
      unless sizes == [6, 7, 6, 7] do
        throwError s!"CallSeven: call argument counts {sizes}, want [6, 7, 6, 7]"

/-- One word more than a call passes. -/
@[noinline] def mix8 (a b c d e f g h : UInt64) : UInt64 := mix7 a b c d e f g * 37 + h

def tooWide (input : Ptr) : SolanaM Unit := do
  let (acc, ix, _) ← Input.parse1 input
  let a ← loadU64 ix.ptr 0
  storeU64 (AccountView.dataPtr acc) 0 (mix8 a a a a a a a a)

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let want := "'Examples.CallSeven.mix8' takes 8 argument words and a call passes at most seven; " ++
    "pass a pointer to a stack buffer"
  match Compiler.compileEntrypointCertifiedStrict (← getEnv) ``tooWide with
  | .ok _ => throwError "CallSeven: a call with eight argument words must be refused"
  | .error e => unless toString e == want do throwError s!"CallSeven: unexpected refusal: {e}"

end Examples.CallSeven
