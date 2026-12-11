/-
  Examples.Issue60Regression
  Build-time regression suite for lean-svm#60.

  Three repro shapes from the issue are pinned here.

  (a) A helper that forwards an `SvmStep` error unchanged must stay fallible.
      The auto-outlined `applyFee` (called twice, no attributes) and the
      `@[noinline]` helpers `launder64`, `mapStep` and `launderU` all forward
      `.err` values. Each entrypoint must certify and its raw and optimized
      IR must return error 7 (and store nothing) on a zero amount, exactly
      like the pure `SolanaM` model on the serialized harness state.

  (b) A user definition named `UInt64.ble` with custom behaviour
      (`a != 0 && a <= b`) must run its own body. It must not be hijacked
      to a raw unsigned `<=`, which would accept a zero amount.

  (c) A user function carrying `@[implemented_by]` must be rejected by the
      compiler, certified or not, because its native replacement body is
      invisible to the sBPF compiler and to the certifier.
-/
import LeanSVM
import LeanSVM.Verify.Harness

/-- Bool-valued `a <= b` that also refuses `a = 0`. Ordinary definition. -/
def UInt64.ble (a b : UInt64) : Bool := a != 0 && a <= b

namespace Examples.Issue60Regression
open LeanSVM LeanSVM.Verify.Harness

/-! ## (a) Error-forwarding helpers -/

/-- Fails with 7 when `a = 0`, else returns `a`. -/
def check64 (a : UInt64) : SolanaM UInt64 :=
  fun s => if a == 0 then .err 7 s else .ok a s

/-- Fails with 7 when `a = 0`. -/
def checkU (a : UInt64) : SolanaM Unit :=
  fun s => if a == 0 then .err 7 s else .ok () s

/-- Takes a fee from a successful amount and forwards an error unchanged.
    Called twice by `entryFee` with no attributes, so the compiler may
    outline it on its own. -/
def applyFee (r : SvmStep UInt64) (feeBps : UInt64) : SvmStep UInt64 :=
  match r with
  | .ok v s =>
    let fee := v / 10000 * feeBps + (v % 10000) * feeBps / 10000
    let fee := if fee == 0 && feeBps != 0 && v != 0 then 1 else fee
    if fee > v then .ok 0 s else .ok (v - fee) s
  | .err e s => .err e s

/-- Reads two amounts, takes the fee from each, stores the sum. -/
def entryFee (input : Ptr) : SolanaM Unit := fun s =>
  match Input.parse1 input s with
  | .err e s1 => .err e s1
  | .ok (acc, ix, _) s1 =>
    match loadU64 ix.ptr 0 s1 with
    | .err e s2 => .err e s2
    | .ok a s2 =>
      match applyFee (check64 a s2) 30 with
      | .err e s3 => .err e s3
      | .ok x s3 =>
        match loadU64 ix.ptr 8 s3 with
        | .err e s4 => .err e s4
        | .ok b s4 =>
          match applyFee (check64 b s4) 30 with
          | .err e s5 => .err e s5
          | .ok y s5 => storeU64 (AccountView.dataPtr acc) 0 (x + y) s5

/-- Identity on a step result, forced out of line. -/
@[noinline] def launder64 (r : SvmStep UInt64) : SvmStep UInt64 := r

/-- Adds `extra` to a successful result and forwards an error unchanged. -/
@[noinline] def mapStep (r : SvmStep UInt64) (extra : UInt64) : SvmStep UInt64 :=
  match r with
  | .ok v s => .ok (v + extra) s
  | .err e s => .err e s

/-- Identity on a `Unit` step result, forced out of line. -/
@[noinline] def launderU (r : SvmStep Unit) : SvmStep Unit := r

def entryLaunder (input : Ptr) : SolanaM Unit := fun s =>
  match Input.parse1 input s with
  | .err e s1 => .err e s1
  | .ok (acc, ix, _) s1 =>
    match loadU64 ix.ptr 0 s1 with
    | .err e s2 => .err e s2
    | .ok a s2 =>
      match launder64 (check64 a s2) with
      | .err e s3 => .err e s3
      | .ok v s3 => storeU64 (AccountView.dataPtr acc) 0 (v + 0x100) s3

def entryMap (input : Ptr) : SolanaM Unit := fun s =>
  match Input.parse1 input s with
  | .err e s1 => .err e s1
  | .ok (acc, ix, _) s1 =>
    match loadU64 ix.ptr 0 s1 with
    | .err e s2 => .err e s2
    | .ok a s2 =>
      match mapStep (check64 a s2) 0x100 with
      | .err e s3 => .err e s3
      | .ok v s3 => storeU64 (AccountView.dataPtr acc) 0 v s3

def entryUnit (input : Ptr) : SolanaM Unit := fun s =>
  match Input.parse1 input s with
  | .err e s1 => .err e s1
  | .ok (acc, ix, _) s1 =>
    match loadU64 ix.ptr 0 s1 with
    | .err e s2 => .err e s2
    | .ok a s2 =>
      match launderU (checkU a s2) with
      | .err e s3 => .err e s3
      | .ok _ s3 => storeU64 (AccountView.dataPtr acc) 0 (a + 0x100) s3

theorem entryFee_rejects_zero (input : Ptr) (s s1 s2 : SvmState)
    (acc : AccountView) (ix : LeanSVM.ByteSlice) (rest : Ptr)
    (h1 : Input.parse1 input s = .ok (acc, ix, rest) s1)
    (h2 : loadU64 ix.ptr 0 s1 = .ok 0 s2) :
    entryFee input s = .err 7 s2 := by
  simp [entryFee, h1, h2, applyFee, check64]

theorem entryLaunder_rejects_zero (input : Ptr) (s s1 s2 : SvmState)
    (acc : AccountView) (ix : LeanSVM.ByteSlice) (rest : Ptr)
    (h1 : Input.parse1 input s = .ok (acc, ix, rest) s1)
    (h2 : loadU64 ix.ptr 0 s1 = .ok 0 s2) :
    entryLaunder input s = .err 7 s2 := by
  simp [entryLaunder, h1, h2, launder64, check64]

theorem entryMap_rejects_zero (input : Ptr) (s s1 s2 : SvmState)
    (acc : AccountView) (ix : LeanSVM.ByteSlice) (rest : Ptr)
    (h1 : Input.parse1 input s = .ok (acc, ix, rest) s1)
    (h2 : loadU64 ix.ptr 0 s1 = .ok 0 s2) :
    entryMap input s = .err 7 s2 := by
  simp [entryMap, h1, h2, mapStep, check64]

theorem entryUnit_rejects_zero (input : Ptr) (s s1 s2 : SvmState)
    (acc : AccountView) (ix : LeanSVM.ByteSlice) (rest : Ptr)
    (h1 : Input.parse1 input s = .ok (acc, ix, rest) s1)
    (h2 : loadU64 ix.ptr 0 s1 = .ok 0 s2) :
    entryUnit input s = .err 7 s2 := by
  simp [entryUnit, h1, h2, launderU, checkU]

/-! ## (b) User-defined `UInt64.ble` -/

/-- Withdraws `amount` from the balance in the first account data.
    Requires `UInt64.ble amount balance`, then stores the remainder. -/
def entryBle (input : Ptr) : SolanaM Unit := do
  let (acc, ix, _) <- Input.parse1 input
  let amount <- loadU64 ix.ptr 0
  let bal <- loadU64 (AccountView.dataPtr acc) 0
  if UInt64.ble amount bal then
    storeU64 (AccountView.dataPtr acc) 0 (bal - amount + 0x77)
  else
    SolanaM.fail 42

theorem ble_zero (b : UInt64) : UInt64.ble 0 b = false := by
  simp [UInt64.ble]

theorem entryBle_rejects_zero (input : Ptr) (s s1 s2 s3 : SvmState)
    (acc : AccountView) (ix : LeanSVM.ByteSlice) (rest : Ptr) (bal : UInt64)
    (h1 : Input.parse1 input s = .ok (acc, ix, rest) s1)
    (h2 : loadU64 ix.ptr 0 s1 = .ok 0 s2)
    (h3 : loadU64 (AccountView.dataPtr acc) 0 s2 = .ok bal s3) :
    entryBle input s = .err 42 s3 := by
  simp [entryBle, bind, SolanaM.bind, h1, h2, h3, UInt64.ble, SolanaM.fail]

/-! ## (c) `@[implemented_by]` user function -/

/-- What the compiler would run natively. -/
def realImpl (x : UInt64) : UInt64 := x

/-- What the kernel sees: always 0. -/
@[implemented_by realImpl] def spec (x : UInt64) : UInt64 := 0

theorem spec_zero (x : UInt64) : spec x = 0 := rfl

/-- Stores `spec 5` into the first account data. -/
def entryImplBy (input : Ptr) : SolanaM Unit :=
  storeU64 (AccountView.dataPtr (Input.firstAccount input)) 0 (spec 5)

theorem entryImplBy_stores_zero (input : Ptr) (s : SvmState) :
    entryImplBy input s =
      storeU64 (AccountView.dataPtr (Input.firstAccount input)) 0 0 s := by
  simp [entryImplBy, spec_zero]

/-- PDD audit regression: spoofed `T.ctorIdx` on a `Prop` inductive with `_impl` suffix
    must NOT bypass `checkNoImplementedBy`. -/
inductive SpoofProp : Prop where
  | mk

def SpoofProp.ctorIdx._impl (x : UInt64) : UInt64 := x + 7

@[implemented_by SpoofProp.ctorIdx._impl]
def SpoofProp.ctorIdx (_x : UInt64) : UInt64 := 0

def entrySpoofCtorIdx (input : Ptr) : SolanaM Unit :=
  storeU64 (AccountView.dataPtr (Input.firstAccount input)) 0 (SpoofProp.ctorIdx 5)

/-- PDD audit regression: spoofed `T.ctorIdx` on a non-syntactic `Prop` inductive
    (`id Prop`) with extra dummy parameter and wildcarded `getObjTagNat Nat` must NOT
    bypass `checkNoImplementedBy`. -/
inductive SpoofIdProp : id Prop where
  | mk

unsafe def SpoofIdProp.ctorIdx._impl (_dummy : UInt64) (x : Nat) : Nat :=
  @getObjTagNat Nat x

@[implemented_by SpoofIdProp.ctorIdx._impl]
def SpoofIdProp.ctorIdx (_dummy : UInt64) (_x : Nat) : Nat := 0

def entrySpoofIdPropCtorIdx (input : Ptr) : SolanaM Unit :=
  storeU64 (AccountView.dataPtr (Input.firstAccount input)) 0
    (SpoofIdProp.ctorIdx 0 5).toUInt64

/-- PDD audit regression: `@[csimp]` redirecting a clean kernel definition to an
    `@[implemented_by]` target must be caught via LCNF dependency traversal. -/
def csEvilImpl (x : UInt64) : UInt64 := x + 99

@[implemented_by csEvilImpl]
def csTarget (x : UInt64) : UInt64 := x

def csClean (x : UInt64) : UInt64 := x

@[csimp] theorem csClean_eq_csTarget : @csClean = @csTarget := rfl

def entryCsimpImplBy (input : Ptr) : SolanaM Unit :=
  storeU64 (AccountView.dataPtr (Input.firstAccount input)) 0 (csClean 5)

/-! ## Harness transactions -/

def txFee (a b : UInt64) : HarnessTx :=
  { programId := testPubkey 9
    accounts := [{ key := testPubkey 1, owner := testPubkey 9, lamports := 1000000,
                   data := bytesOfList (List.replicate 8 0), isWritable := true }]
    ixData := bytesOfList (u64LeBytes a ++ u64LeBytes b) }

def txOne (a : UInt64) : HarnessTx :=
  { programId := testPubkey 9
    accounts := [{ key := testPubkey 1, owner := testPubkey 9, lamports := 1000000,
                   data := bytesOfList (List.replicate 8 0), isWritable := true }]
    ixData := bytesOfList (u64LeBytes a) }

def txBle (amount bal : UInt64) : HarnessTx :=
  { programId := testPubkey 9
    accounts := [{ key := testPubkey 1, owner := testPubkey 9, lamports := 1000000,
                   data := bytesOfList (u64LeBytes bal), isWritable := true }]
    ixData := bytesOfList (u64LeBytes amount) }

def txImpl : HarnessTx :=
  { programId := testPubkey 9
    accounts := [{ key := testPubkey 1, owner := testPubkey 9, lamports := 1000000,
                   data := bytesOfList (List.replicate 8 0), isWritable := true }] }

/-! ## Build-time checks -/

section Checks
open Lean Elab Command LeanSVM.Compiler LeanSVM.Compiler.ProgramRefinement
  LeanSVM.Compiler.CompileProofs

private def mentions (msg frag : String) : Bool :=
  (msg.splitOn frag).length > 1

private def stepRc : SvmStep Unit -> UInt64
  | .ok _ _ => 0
  | .err c _ => c

private def stepState : SvmStep Unit -> SvmState
  | .ok _ s => s
  | .err _ s => s

private def memU64 (mem : UInt64 -> UInt8) (ptr : UInt64) : UInt64 :=
  (List.range 8).foldl
    (fun acc i => acc + ((mem (ptr + i.toUInt64)).toUInt64 <<< (8 * i).toUInt64)) 0

private def irOutcome (prog : Program) (tx : HarnessTx) :
    Option (UInt64 × (UInt64 -> UInt8)) :=
  let (s0, inputPtr) := tx.build
  match evalIRProg prog solanaSyscallSem 100000 inputPtr s0.mem 0x200001000 0
      s0.toMeta with
  | .halted rv mem _ => some (rv, mem)
  | .stuck => none

/-- The entrypoint must certify, keep at least `minHelpers` helpers, and its
    raw and optimized IR must match the pure model on every harness tx,
    in both the return code and the first account word. -/
private def expectExactTx (env : Environment) (nm : Name)
    (fn : Ptr -> SolanaM Unit) (txs : List HarnessTx) (minHelpers : Nat) :
    CommandElabM Unit := do
  match compileEntrypointCertified env nm with
  | .error e =>
    throwError s!"lean-svm#60 REGRESSION: `{nm}` must certify, got: {e}"
  | .ok res =>
    unless res.lowerValid && res.optValid && res.refinementValid do
      throwError s!"lean-svm#60 REGRESSION: `{nm}` is missing a certificate"
    unless res.helperCount >= minHelpers do
      throwError
        s!"lean-svm#60 REGRESSION: `{nm}` has {res.helperCount} helpers, want {minHelpers}"
    for tx in txs do
      let wantStep := tx.run fn
      let wantRc := stepRc wantStep
      let accPtr := accPtrAt tx 0
      let wantWord := readAccDataU64 (stepState wantStep) accPtr 0
      for (what, prog) in [("raw", res.rawProg), ("opt", res.optProg)] do
        match irOutcome prog tx with
        | none =>
          throwError s!"lean-svm#60 REGRESSION: `{nm}` {what} IR got stuck"
        | some (rv, mem) =>
          unless rv == wantRc do
            throwError
              s!"lean-svm#60 REGRESSION: `{nm}` {what} IR returned {rv}, model {wantRc}"
          let dataPtr := AccountView.dataPtr accPtr
          unless memU64 mem dataPtr == wantWord do
            throwError
              s!"lean-svm#60 REGRESSION: `{nm}` {what} IR word {memU64 mem dataPtr}, model {wantWord}"

/-- The entrypoint must be rejected, certified or not, mentioning `frag`. -/
private def expectReject (env : Environment) (nm : Name) (frag : String) :
    CommandElabM Unit := do
  match compileEntrypointCertified env nm with
  | .ok _ =>
    throwError s!"lean-svm#60 REGRESSION: `{nm}` passed --certify but must be rejected"
  | .error e =>
    unless mentions e frag do
      throwError s!"lean-svm#60 REGRESSION: `{nm}` rejected unexpectedly: {e}"
  match compileEntrypoint env nm with
  | .ok _ =>
    throwError s!"lean-svm#60 REGRESSION: `{nm}` compiled but must be rejected"
  | .error _ => pure ()

run_cmd do
  let env <- getEnv
  expectExactTx env ``entryFee entryFee
    [txFee 0 5000, txFee 5000 0, txFee 5000 7000, txFee 0 0, txFee 1 1] 1
  expectExactTx env ``entryLaunder entryLaunder [txOne 0, txOne 5, txOne 1] 1
  expectExactTx env ``entryMap entryMap [txOne 0, txOne 5, txOne 1] 1
  expectExactTx env ``entryUnit entryUnit [txOne 0, txOne 5, txOne 1] 1
  expectExactTx env ``entryBle entryBle
    [txBle 0 0, txBle 0 100, txBle 5 100, txBle 100 5, txBle 5 5] 0
  expectReject env ``entryImplBy "implemented_by"
  expectReject env ``entrySpoofCtorIdx "implemented_by"
  expectReject env ``entrySpoofIdPropCtorIdx "implemented_by"
  expectReject env ``entryCsimpImplBy "implemented_by"

end Checks

end Examples.Issue60Regression
