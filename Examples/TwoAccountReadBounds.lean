/-
  Examples.TwoAccountReadBounds
  Kernel-checked read-bounds VC on compiled two-account handlers with helper calls
  (`aeyakovenko/lean-svm#136`).

  * `bumpBoth` applies one `@[noinline]` helper to both accounts, so the certificate carries one
    contract per call site.
  * `copyAcross` passes account 0's data pointer to a helper that relies on the caller's
    `data_len` guard.

  The `...Oob` / `...Short` variants differ from these only in one offset or guard, and are
  rejected.

  `nestedCalls` calls helpers two deep.

  `rentTwice` writes through stack buffers (`lean-svm#265`): one of its own, and one in each call of a
  helper.

  Two existing examples are pinned too: `DslCertGate.certGatePythV2` (reads account 1 data,
  writes account 0 data) and `ClockReplay.clockEntrypoint` (reads `Clock` into a stack buffer).
-/
import Examples.ClockReplay
import Examples.DslCertGate
import LeanSVM.Compiler.CertifyDriver
import LeanSVM.Compiler.LowerTraceToExpr
import LeanSVM.Svm.ChainExt

set_option autoImplicit false

namespace Examples.TwoAccountReadBounds

open LeanSVM LeanSVM.SBPF LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.DataLenBounds LeanSVM.Svm

/-- Increment the first data word of an account holding at least 8 bytes. -/
@[noinline] def bump (acc : AccountView) : SolanaM Unit := do
  let len ← AccountView.dataLen acc
  SolanaM.require (len ≥ 8) Err.invalidAccountData
  let v ← loadU64 (AccountView.dataPtr acc) 0
  storeU64 (AccountView.dataPtr acc) 0 (v + 1)

def bumpBoth (input : Ptr) : SolanaM Unit := do
  let (a0, a1, _, _) ← Input.parse2 input
  bump a0
  bump a1

/-- `bump` writing the second word under the same 8-byte guard. -/
@[noinline] def bumpOob (acc : AccountView) : SolanaM Unit := do
  let len ← AccountView.dataLen acc
  SolanaM.require (len ≥ 8) Err.invalidAccountData
  let v ← loadU64 (AccountView.dataPtr acc) 0
  storeU64 (AccountView.dataPtr acc) 8 (v + 1)

def bumpBothOob (input : Ptr) : SolanaM Unit := do
  let (a0, a1, _, _) ← Input.parse2 input
  bumpOob a0
  bumpOob a1

/-- Read the second data word.  The bound is the caller's obligation. -/
@[noinline] def readSecond (data : Ptr) : SolanaM UInt64 := loadU64 data 8

def copyAcross (input : Ptr) : SolanaM Unit := do
  let (a0, a1, _, _) ← Input.parse2 input
  let l0 ← AccountView.dataLen a0
  SolanaM.require (l0 ≥ 16) Err.invalidAccountData
  let l1 ← AccountView.dataLen a1
  SolanaM.require (l1 ≥ 8) Err.invalidAccountData
  let x ← readSecond (AccountView.dataPtr a0)
  storeU64 (AccountView.dataPtr a1) 0 x

/-- `copyAcross` whose guard on account 0 is one byte short of the helper's read. -/
def copyAcrossShort (input : Ptr) : SolanaM Unit := do
  let (a0, a1, _, _) ← Input.parse2 input
  let l0 ← AccountView.dataLen a0
  SolanaM.require (l0 ≥ 15) Err.invalidAccountData
  let l1 ← AccountView.dataLen a1
  SolanaM.require (l1 ≥ 8) Err.invalidAccountData
  let x ← readSecond (AccountView.dataPtr a0)
  storeU64 (AccountView.dataPtr a1) 0 x

/-- Instruction data behind a runtime-count walk that starts after three accounts. -/
def ixToThird (input : Ptr) : SolanaM Unit := do
  let (_, _, a2, ix, _) ← Input.parse3 input
  SolanaM.require (ix.len ≥ 8) Err.invalidInstructionData
  let v ← loadU64 ix.ptr 0
  SolanaM.require ((← AccountView.dataLen a2) ≥ 8) Err.invalidAccountData
  storeU64 (AccountView.dataPtr a2) 0 v

/-- `ixToThird` whose instruction-data guard is one byte short. -/
def ixToThirdShort (input : Ptr) : SolanaM Unit := do
  let (_, _, a2, ix, _) ← Input.parse3 input
  SolanaM.require (ix.len ≥ 7) Err.invalidInstructionData
  let v ← loadU64 ix.ptr 0
  SolanaM.require ((← AccountView.dataLen a2) ≥ 8) Err.invalidAccountData
  storeU64 (AccountView.dataPtr a2) 0 v

@[noinline] def logValue (n : UInt64) : SolanaM Unit := log64 n 0 0 0 0

@[noinline] def logNext (n : UInt64) : SolanaM Unit := logValue (n + 1)

/-- `logValue` is called here and by the helper `logNext`. -/
def nestedCalls (input : Ptr) : SolanaM Unit := do
  let n ← rawLoadU64 input
  if n == 1 then logValue n else logNext n

/-- Read the first word of `Rent` through a stack buffer. -/
@[noinline] def rentWord : SolanaM UInt64 := do
  let buf ← stackAlloc 24
  let _ ← sysGetRent buf
  loadU64 buf 0

/-- Fill a stack buffer from two calls that take buffers of their own, then write account data. -/
def rentTwice (input : Ptr) : SolanaM Unit := do
  let (acc, _, _) ← Input.parse1 input
  let len ← AccountView.dataLen acc
  SolanaM.require (len ≥ 8) Err.invalidAccountData
  let buf ← stackAlloc 16
  storeU64 buf 0 (← rentWord)
  storeU64 buf 8 (← rentWord)
  storeU64 (AccountView.dataPtr acc) 0 ((← loadU64 buf 0) + (← loadU64 buf 8))

open Lean Elab Command in
run_cmd do
  for (src, dst) in [(``bumpBoth, `bumpBothProg), (``bumpBothOob, `bumpBothOobProg),
      (``copyAcross, `copyAcrossProg), (``copyAcrossShort, `copyAcrossShortProg),
      (``Examples.DslCertGate.certGatePythV2, `pythProg),
      (``Examples.ClockReplay.clockEntrypoint, `clockProg), (``nestedCalls, `nestedCallsProg),
      (``rentTwice, `rentTwiceProg),
      (``ixToThird, `ixToThirdProg), (``ixToThirdShort, `ixToThirdShortProg)] do
    match diagnoseStrict (← getEnv) src {} with
    | .error err => throwError "compiling {src} failed: {repr err}"
    | .ok res =>
      liftTermElabM <| addDecl <| .defnDecl
        { name := `Examples.TwoAccountReadBounds ++ dst
          levelParams := []
          type := mkConst ``LeanSVM.Compiler.Program
          value := toExpr res.optProg
          hints := .abbrev
          safety := .safe }

/-- `(minSlots, entry rank, ix parameter, contracted parameter kinds)` of a certificate. -/
def shape (c : DataLenBoundsCert) : Nat × Nat × Bool × List (Option PtrKind) :=
  (c.minSlots, c.entry.rank, usesIxParam c, c.helpers.map (fun p => p.2.paramKinds[0]?))

/-- `bump` is certified once for each account. -/
theorem bumpBoth_certified :
    (certifyReadBounds bumpBothProg).map shape =
      some (2, 8, false, [some (.slotBase 0), some (.slotBase 1)]) := by
  decide +kernel

theorem copyAcross_certified :
    (certifyReadBounds copyAcrossProg).map shape =
      some (2, 8, false, [some (.slotData 0 0)]) := by
  decide +kernel

theorem bumpBothOob_rejected : certifyReadBounds bumpBothOobProg = none := by
  decide +kernel

theorem copyAcrossShort_rejected : certifyReadBounds copyAcrossShortProg = none := by
  decide +kernel

/-- A call site needs a contract that accepts it: dropping one of the two is rejected. -/
theorem bumpBoth_needs_both_contracts :
    (certifyReadBounds bumpBothProg).map (fun c =>
      (checkDataLenBounds { c with helpers := c.helpers.take 1 } bumpBothProg,
        checkDataLenBounds { c with helpers := c.helpers.drop 1 } bumpBothProg)) =
      some (false, false) := by
  decide +kernel

/-- Every contract is checked, not only the first one of its label. -/
theorem bumpBoth_checks_every_contract :
    (certifyReadBounds bumpBothProg).map (fun c =>
      checkDataLenBounds
        { c with helpers := c.helpers ++ c.helpers.map (fun p => (p.1, { p.2 with blocks := [] })) }
        bumpBothProg) = some false := by
  decide +kernel

theorem ixToThird_certified :
    (certifyReadBounds ixToThirdProg).map (fun c => (c.minSlots, c.entry.rank, usesIxParam c)) =
      some (3, 0, false) := by
  decide +kernel

theorem ixToThirdShort_rejected : certifyReadBounds ixToThirdShortProg = none := by
  decide +kernel

theorem certGatePythV2_certified :
    (certifyReadBounds pythProg).map (fun c => (c.minSlots, c.entry.rank, usesIxParam c)) =
      some (2, 8, false) := by
  decide +kernel

/-- A helper calling a helper: the inner contract has the lower rank. -/
theorem nestedCalls_certified :
    (certifyReadBounds nestedCallsProg).map (fun c =>
        (c.entry.rank, c.helpers.map (fun p => (p.1, p.2.rank)))) =
      some (8, [("fn_1_", 7), ("fn_1_", 6), ("fn_0_", 7)]) := by
  decide +kernel

/-- The bounds on the bytes taken in buffers at the start and at the return, for the entry and the helpers. -/
def taken (c : DataLenBoundsCert) : List (Option Nat × Option Nat) :=
  (c.entry :: c.helpers.map Prod.snd).map fun f => (f.paramUsed, f.retUsed)

theorem clock_certified :
    (certifyReadBounds clockProg).map shape =
      some (0, 8, false, [some .numAccs, some .unknown, some .numAccs]) := by
  decide +kernel

theorem rentTwice_certified :
    (certifyReadBounds rentTwiceProg).map shape = some (1, 8, false, [none, none]) := by
  decide +kernel

/-- The helper gets one contract for each count of bytes taken before a call. -/
theorem rentTwice_taken :
    (certifyReadBounds rentTwiceProg).map taken =
      some [(some 0, some 64), (some 16, some 40), (some 40, some 64)] := by
  decide +kernel

/-- The program with every stack buffer 8 bytes smaller. -/
def shrinkBuffers (p : Program) : Program :=
  let shrink (f : Func) : Func := { f with
    blocks := f.blocks.map fun b => { b with
      stmts := b.stmts.map fun
        | .alloc d size => .alloc d (size - 8)
        | s => s } }
  { p with entry := shrink p.entry, helpers := p.helpers.map shrink }

theorem shrunk_buffers_rejected :
    certifyReadBounds (shrinkBuffers clockProg) = none ∧
      certifyReadBounds (shrinkBuffers rentTwiceProg) = none := by
  decide +kernel

/-- A contract may not claim fewer bytes at the return than the helper takes, or fewer at the start than the
    caller has taken. -/
theorem rentTwice_checks_taken :
    (certifyReadBounds rentTwiceProg).map (fun c =>
      (checkDataLenBounds
        { c with helpers := c.helpers.map fun p => (p.1, { p.2 with retUsed := p.2.paramUsed }) } rentTwiceProg,
      checkDataLenBounds
        { c with helpers := c.helpers.map fun p => (p.1, { p.2 with paramUsed := some 0 }) } rentTwiceProg)) =
      some (false, false) := by
  decide +kernel

theorem certGatePythV2_read_bounds_safe (rodataBytes : ByteArray) (rodataBase : UInt64)
    (cpiTcb : VerifyCpiHandler → Prop) (cert : DataLenBoundsCert)
    (h : certifyReadBounds pythProg = some cert) :
    ReadBoundsSafe rodataBytes rodataBase cpiTcb cert pythProg := by
  have hShape := certGatePythV2_certified
  rw [h] at hShape
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hShape
  exact readBoundsSafe_of_check (certifyReadBounds_checks h) (by omega) hShape.2.2

private theorem safe_of_shape {prog : Program} {n : Nat} {ks : List (Option PtrKind)}
    (hShape : (certifyReadBounds prog).map shape = some (n, 8, false, ks))
    (rodataBytes : ByteArray) (rodataBase : UInt64) (cpiTcb : VerifyCpiHandler → Prop)
    (cert : DataLenBoundsCert) (h : certifyReadBounds prog = some cert) :
    ReadBoundsSafe rodataBytes rodataBase cpiTcb cert prog := by
  rw [h] at hShape
  simp only [shape, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hShape
  exact readBoundsSafe_of_check (certifyReadBounds_checks h) (by omega) hShape.2.2.1

/-- Every memory access of compiled `bumpBoth`, including those inside `bump`, stays within live
    account data on every transaction without duplicates that has at least two accounts. -/
theorem bumpBoth_read_bounds_safe (rodataBytes : ByteArray) (rodataBase : UInt64)
    (cpiTcb : VerifyCpiHandler → Prop) (cert : DataLenBoundsCert)
    (h : certifyReadBounds bumpBothProg = some cert) :
    ReadBoundsSafe rodataBytes rodataBase cpiTcb cert bumpBothProg :=
  safe_of_shape bumpBoth_certified rodataBytes rodataBase cpiTcb cert h

theorem copyAcross_read_bounds_safe (rodataBytes : ByteArray) (rodataBase : UInt64)
    (cpiTcb : VerifyCpiHandler → Prop) (cert : DataLenBoundsCert)
    (h : certifyReadBounds copyAcrossProg = some cert) :
    ReadBoundsSafe rodataBytes rodataBase cpiTcb cert copyAcrossProg :=
  safe_of_shape copyAcross_certified rodataBytes rodataBase cpiTcb cert h

/-- Every memory access of the compiled `Clock` reader stays within bounds. -/
theorem clock_read_bounds_safe (rodataBytes : ByteArray) (rodataBase : UInt64)
    (cpiTcb : VerifyCpiHandler → Prop) (cert : DataLenBoundsCert)
    (h : certifyReadBounds clockProg = some cert) :
    ReadBoundsSafe rodataBytes rodataBase cpiTcb cert clockProg :=
  safe_of_shape clock_certified rodataBytes rodataBase cpiTcb cert h

theorem rentTwice_read_bounds_safe (rodataBytes : ByteArray) (rodataBase : UInt64)
    (cpiTcb : VerifyCpiHandler → Prop) (cert : DataLenBoundsCert)
    (h : certifyReadBounds rentTwiceProg = some cert) :
    ReadBoundsSafe rodataBytes rodataBase cpiTcb cert rentTwiceProg :=
  safe_of_shape rentTwice_certified rodataBytes rodataBase cpiTcb cert h

#eval LeanSVM.Verify.Hygiene.auditNamespace "Examples.TwoAccountReadBounds."

end Examples.TwoAccountReadBounds
