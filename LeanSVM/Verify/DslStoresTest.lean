import LeanSVM.Verify.Arguments
import LeanSVM.Verify.TransactionHandler
import LeanSVM.Compiler.CertifyDriver

/-!
# Handlers with many stores (`lean-svm#212`)

`dsl_entry` once timed out on an empty `compute` and three stores, and the time doubled with each store. The entries
below elaborate within the default limits.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslStoresTest
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query

arguments AmountArgs where
  amount : u64 @ 0

@[inline] def eight (_now : UInt64) : Handler 1 (Fin 1) 8 UInt64 Unit where
  targets := fun _ => 0
  specs := [(0, { writable := true, owner := .program, minSize := 64 })]
  errAlias := Err.invalidAccountData
  read := AmountArgs.arg.amount
  compute := fun _ _ => return ()
  fields := fun _ v _ _ =>
    Writes.nil |>.put 0 v |>.put 8 v |>.put 16 v |>.put 24 v |>.put 32 v |>.put 40 v |>.put 48 v |>.put 56 v
  event := fun _ _ _ => ⟨1, 0, 0, 0, 0⟩

def eightClock (input : Ptr) : SolanaM Unit := do
  dsl_entry eight getClockSlot Err.invalidAccountData input

def eightNoClock (input : Ptr) : SolanaM Unit := do
  dsl_entry eight (pure 0 : SolanaM UInt64) Err.invalidAccountData input

@[inline] def many (_now : UInt64) : Handler 1 (Fin 1) 8 UInt64 Unit where
  targets := fun _ => 0
  specs := [(0, { writable := true, owner := .program, minSize := 272 })]
  errAlias := Err.invalidAccountData
  read := AmountArgs.arg.amount
  compute := fun _ _ => return ()
  fields := fun _ v _ _ =>
    Writes.nil |>.put 0 v |>.put 8 v |>.put 16 v |>.put 24 v |>.put 32 v |>.put 40 v |>.put 48 v |>.put 56 v
      |>.put 64 v |>.put 72 v |>.put 80 v |>.put 88 v |>.put 96 v |>.put 104 v |>.put 112 v |>.put 120 v |>.put 128 v
      |>.put 136 v |>.put 144 v |>.put 152 v |>.put 160 v |>.put 168 v |>.put 176 v |>.put 184 v |>.put 192 v
      |>.put 200 v |>.put 208 v |>.put 216 v |>.put 224 v |>.put 232 v |>.put 240 v |>.put 248 v |>.put 256 v
      |>.put 264 v
  event := fun _ _ _ => ⟨1, 0, 0, 0, 0⟩

def manyClock (input : Ptr) : SolanaM Unit := do
  dsl_entry many getClockSlot Err.invalidAccountData input

def manyNoClock (input : Ptr) : SolanaM Unit := do
  dsl_entry many (pure 0 : SolanaM UInt64) Err.invalidAccountData input

@[inline] def timed (_now : Handler.ClockNow) : Handler 1 (Fin 1) 8 UInt64 Unit where
  targets := fun _ => 0
  specs := [(0, { writable := true, owner := .program, minSize := 64 })]
  errAlias := Err.invalidAccountData
  read := AmountArgs.arg.amount
  compute := fun _ _ => return ()
  fields := fun _ v _ _ =>
    Writes.nil |>.put 0 v |>.put 8 v |>.put 16 v |>.put 24 v |>.put 32 v |>.put 40 v |>.put 48 v |>.put 56 v
  event := fun _ _ _ => ⟨1, 0, 0, 0, 0⟩

def timedEntry (input : Ptr) : SolanaM Unit := do
  dsl_entry timed Handler.getClockNow Err.invalidAccountData input

/-! `unroll_entry` written out, plain and timed. -/

def eightUnrolled (input : Ptr) : SolanaM Unit :=
  unroll_entry (Handler.entry eight getClockSlot Err.invalidAccountData input)

def timedUnrolled (input : Ptr) : SolanaM Unit :=
  unroll_entry (Handler.entryTimed timed Handler.getClockNow Err.invalidAccountData input)

open Lean Elab Command in
run_cmd do
  match LeanSVM.Compiler.compileEntrypointCertifiedStrict (← getEnv) ``manyClock with
  | .ok _ => pure ()
  | .error err => throwError "compileEntrypointCertifiedStrict failed: {err}"

end LeanSVM.Verify.DslStoresTest
