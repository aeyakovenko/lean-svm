import LeanSVM.Compiler.CertifyDriver
import LeanSVM.Verify.DslEvent
import LeanSVM.Verify.HandlerForm
import LeanSVM.Verify.QueryShared

/-!
`Query.shared`: a handler that asks the same of two accounts through one compiled copy of the query. It passes the
strict certificate, and what it checks is the query itself.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.QuerySharedTest
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler

/-- The first two words of an account are the same, and the third is large enough. It carries no `dsl_unroll`, so the
handler below calls the compiled copy. -/
def balanced (least : UInt64) : Query Unit 0 Unit := do
  let a ← Query.word () 0
  let b ← Query.word () 8
  Query.check (a == b) 7
  let c ← Query.word () 16
  Query.check (c >= least) 8

@[noinline] def balancedRun (least account pid first count : UInt64) : SolanaM Unit :=
  unroll_entry_flat [balanced] ((balanced least).run ⟨fun _ => account, ⟨0, 0⟩, pid, ⟨first, count⟩⟩)

theorem balancedRun_eq (least account pid first count : UInt64) :
    balancedRun least account pid first count =
      (balanced least).run ⟨fun _ => account, ⟨0, 0⟩, pid, ⟨first, count⟩⟩ := by
  unfold balancedRun
  exact DslEvent.verifiedBody_eq _ _

@[inline, dsl_unroll] def isBalanced {ι : Type} {l : Nat} (account : ι) (least : UInt64) : Query ι l Unit :=
  shared account (balanced least) (balancedRun least) (balancedRun_eq least)

/-- Count in account 0, if both accounts are balanced. -/
@[inline] def both (_ : UInt64) : Handler 1 (Fin 2) 0 UInt64 UInt64 where
  targets := fun _ => 0
  specs := [(0, { writable := true, owner := .program, minSize := 32 }), (1, { owner := .program, minSize := 24 })]
  read := do
    isBalanced 0 100
    isBalanced 1 200
    Query.word 0 24
  compute := fun n _ => .add n 1
  fields := fun _ _ _ n => Writes.put 24 n Writes.nil
  event := fun _ slot n => ⟨1, slot, n, 0, 0⟩

def entry (input : Ptr) : SolanaM Unit :=
  unroll_entry (Handler.entry both noClock Err.invalidAccountData input)

/-- The handler accepts what the query accepts, and nothing of the compiled copy is left in the question. -/
theorem means {x : Inputs (Fin 2)} (least : UInt64) (i : Fin 2) :
    (isBalanced (l := 0) i least).eval x = (balanced least).eval (onlyInputs x i) := rfl

#eval show Lean.Elab.Command.CommandElabM Unit from do
  match LeanSVM.Compiler.compileEntrypointCertifiedStrict (← Lean.getEnv) ``entry with
  | .ok res => unless res.lowerValid && res.heapBytes == 0 do throwError "valid={res.lowerValid} heap={res.heapBytes}"
  | .error err => throwError "compileEntrypointCertifiedStrict failed: {err}"

end LeanSVM.Verify.QuerySharedTest
