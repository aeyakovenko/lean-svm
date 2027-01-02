import LeanSVM.Verify.Arguments
import LeanSVM.Program
import LeanSVM.Svm.Checker

/-!
# LeanSVM.Svm.CheckerDeclTest

Focused regression test for `lean-svm#133` and `lean-svm#130`:
1. Positive `DeclProg`: an `Impl`/`Audit`/`Proofs` program written purely through
   `import LeanSVM.Program` using `AccountSpec` (with default `Err.*` fields from
   `LeanSVM.Types`), `Handler`, `Query`, `DslArith`, `Transaction`, and `Witnessed`
   passes `collectAuditReport` Rule 1-5 with 0 errors and counts `LeanSVM.Types` / `LeanSVM.Program`
   surface honestly in `SvmAud`.
2. Negative `BadForbiddenConstProg`: an `Impl` reaching a forbidden constant
   (`LeanSVM.CPI.TOKEN_2022_W0`) is still rejected by Rule 2 (`REACH RULE`), and
   `isAllowedImport` rejects forbidden `Verify`/`CPI`/`Runtime`/`Checker` imports.
-/

set_option autoImplicit false

namespace LeanSVM.Svm.CheckerDeclTest

open LeanSVM LeanSVM.Verify LeanSVM.Svm LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.DslArith LeanSVM.Verify.DslIxSysvar

/-! ### 1. Positive `DeclProg` written purely through `LeanSVM.Program` -/

namespace DeclProg

namespace Impl

def vaultSpec : AccountSpec (Fin 2) where
  writable := true
  owner := .program
  minSize := 16
  errWritable := Err.custom 101

def authSpec : AccountSpec (Fin 2) where
  signer := true
  errSigner := Err.missingRequiredSignature

arguments DepositArgs where
  amount : u64 @ 0

def depositHandler : Handler 1 (Fin 2) 8 (UInt64 × UInt64) UInt64 where
  targets := fun _ => 0
  specs := [(0, vaultSpec), (1, authSpec)]
  distinct := [(0, 1)]
  read := do
    let bal ← Query.word 0 8
    let amt ← DepositArgs.arg.amount
    return (bal, amt)
  compute := fun v _slot => do
    requirePos v.2 Err.invalidInstructionData
    checkedAdd v.1 v.2 (Err.custom 102)
  fields := fun _ _ _ newBal => Writes.put 8 newBal Writes.nil
  event := fun _ _ newBal => ⟨1, newBal, 0, 0, 0⟩

def trivialStep (a : Nat) (_ : Unit) (b : Nat) : Prop := b = a + 1

end Impl

namespace Audit

def DepositSpecSurface : Prop :=
  ∀ h : Handler 1 (Fin 2) 8 (UInt64 × UInt64) UInt64,
    h = Impl.depositHandler →
    Impl.vaultSpec.errWritable = Err.custom 101 ∧
    Impl.authSpec.errSigner = Err.missingRequiredSignature ∧
    Impl.vaultSpec.errSize = Err.invalidAccountData

def DepositSpecSurfaceNV : Prop :=
  Witnessed
    (fun h : Handler 1 (Fin 2) 8 (UInt64 × UInt64) UInt64 => h = Impl.depositHandler)
    (fun _ =>
      Impl.vaultSpec.errWritable = Err.custom 101 ∧
      Impl.authSpec.errSigner = Err.missingRequiredSignature ∧
      Impl.vaultSpec.errSize = Err.invalidAccountData)
    (fun h => h.targets 0 = 0)

def SingleStepReach : Prop :=
  ∀ n : Nat, n > 0 →
    ReachChain Impl.trivialStep n (n + 1) [()]

def SingleStepReachNV : Prop :=
  Witnessed
    (fun n : Nat => n > 0)
    (fun n => ReachChain Impl.trivialStep n (n + 1) [()])
    (fun n => n = 7)

def AllPromises : Prop :=
  DepositSpecSurface ∧ DepositSpecSurfaceNV ∧
  SingleStepReach ∧ SingleStepReachNV

end Audit

namespace Proofs

private theorem deposit_spec_surface : Audit.DepositSpecSurface := by
  intro _ _
  exact ⟨rfl, rfl, rfl⟩

private theorem single_step_reach : Audit.SingleStepReach := by
  intro n _
  exact .cons rfl (.nil (n + 1))

theorem audit_complete : Audit.AllPromises :=
  ⟨deposit_spec_surface,
   ⟨Impl.depositHandler, rfl, rfl, ⟨rfl, rfl, rfl⟩⟩,
   single_step_reach,
   ⟨7, by decide, rfl, single_step_reach 7 (by decide)⟩⟩

end Proofs

end DeclProg

/-! ### 2. Negative `BadForbiddenConstProg` reaching non-`Decl` `LeanSVM.CPI` -/

namespace BadForbiddenConstProg

namespace Impl

def forbiddenTag : UInt64 := LeanSVM.CPI.TOKEN_2022_W0

end Impl

namespace Audit

def TagMatches : Prop :=
  ∀ x : UInt64, x = Impl.forbiddenTag → x = LeanSVM.CPI.TOKEN_2022_W0

def TagMatchesNV : Prop :=
  Witnessed
    (fun x : UInt64 => x = Impl.forbiddenTag)
    (fun x => x = LeanSVM.CPI.TOKEN_2022_W0)
    (fun x => x ≠ 0)

def AllPromises : Prop := TagMatches ∧ TagMatchesNV

end Audit

namespace Proofs

theorem audit_complete : Audit.AllPromises :=
  ⟨fun _ h => h, ⟨Impl.forbiddenTag, rfl, by decide, rfl⟩⟩

end Proofs

end BadForbiddenConstProg

/-! ### 2c. Positive `PrimProg` exercising `#146` (`DslArithU128`) -/

namespace PrimProg

namespace Impl

arguments PrimArgs where
  price : u64 @ 0
  mult : u64
  expo : u64

def primHandler : Handler 1 (Fin 2) 24 (UInt64 × UInt64 × UInt32) UInt64 where
  targets := fun _ => 0
  specs := [(0, { writable := true, minSize := 48 }), (1, { minSize := 48 })]
  read := do
    let price ← PrimArgs.arg.price
    let mult ← PrimArgs.arg.mult
    let expo ← PrimArgs.arg.expo
    return (price, mult, expo.toUInt32)
  compute r _slot := do
    let hi ← Query.Scalar.mulHi r.1 r.2.1
    let lo := r.1 * r.2.1
    let q ← Query.Scalar.divU128 hi lo 100 true
    let s1 ← Query.Scalar.scaleE6 q r.2.2 false
    let s2 ← Query.Scalar.scaleU128ToE6 hi lo r.2.2 true
    let sat ← LeanSVM.Verify.DslArithU128.mulDiv64Sat s1 r.2.1 1000
    let satCeil ← LeanSVM.Verify.DslArithU128.mulDiv64CeilSat s2 r.2.1 1000
    pure (sat + satCeil)
  fields _ _ _ res := Writes.put 40 res Writes.nil
  event _ _ res := ⟨1, res, 0, 0, 0⟩

end Impl

namespace Audit

def PrimSurface : Prop :=
  ∀ h : Handler 1 (Fin 2) 24 (UInt64 × UInt64 × UInt32) UInt64, h = Impl.primHandler → h.targets 0 = 0

def PrimSurfaceNV : Prop :=
  Witnessed (fun h : Handler 1 (Fin 2) 24 (UInt64 × UInt64 × UInt32) UInt64 => h = Impl.primHandler)
    (fun h => h.targets 0 = 0) (fun h => h.targets 0 = 0)

def AllPromises : Prop := PrimSurface ∧ PrimSurfaceNV

end Audit

namespace Proofs

theorem audit_complete : Audit.AllPromises :=
  ⟨fun _ is => is ▸ rfl, ⟨Impl.primHandler, rfl, rfl, rfl⟩⟩

end Proofs

end PrimProg

/-! ### 2d. Positive `IxKeyProg` reading an account key of the running instruction -/

namespace IxKeyProg

namespace Impl

/-- Stores the first word of the key of account 0 of the running instruction. -/
def keyHandler : Handler 1 (Fin 2) 0 UInt64 UInt64 where
  targets := fun _ => 0
  specs := [(0, { writable := true, owner := .program, minSize := 8 }), (1, {})]
  read := do
    requireIxSysvar 1 Err.invalidAccountData
    let entry ← queryIxSysvarCurrentEntry 1 Err.invalidAccountData
    let key ← queryIxSysvarAccountKey (l := 0) 1 entry.2 0 Err.invalidAccountData
    return key.w0
  compute w _slot := pure w
  fields _ _ _ w := Writes.put 0 w Writes.nil
  event _ _ w := ⟨1, w, 0, 0, 0⟩

end Impl

namespace Audit

def KeySurface : Prop :=
  ∀ h : Handler 1 (Fin 2) 0 UInt64 UInt64, h = Impl.keyHandler → h.targets 0 = 0

def KeySurfaceNV : Prop :=
  Witnessed (fun h : Handler 1 (Fin 2) 0 UInt64 UInt64 => h = Impl.keyHandler) (fun h => h.targets 0 = 0)
    (fun h => h.targets 0 = 0)

def AllPromises : Prop := KeySurface ∧ KeySurfaceNV

end Audit

namespace Proofs

theorem audit_complete : Audit.AllPromises :=
  ⟨fun _ is => is ▸ rfl, ⟨Impl.keyHandler, rfl, rfl, rfl⟩⟩

end Proofs

end IxKeyProg

/-! ### 2e. The last step of a handler in `Impl` (`lean-svm#251`)

`StepProg.Impl` declares its call. Each definition of `BadStepProg.Impl` hides something from a reader of the fields. -/

namespace StepProg.Impl

open LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslPdaExt LeanSVM.Verify.VerifiedCpiHandler

/-- No field, no event of interest: only the last step differs below. -/
def quiet : Handler 0 (Fin 4) 0 UInt64 Unit where
  targets := fun i => i.elim0
  specs := []
  read := Query.pure 0
  compute := fun _ _ => Query.Scalar.pure ()
  fields := fun i => i.elim0
  event := fun _ _ _ => ⟨1, 0, 0, 0, 0⟩

/-- One token from account 1 to account 2, in the name of account 0. -/
def sendOne : BoundCpiSpecExt (Fin 4) UInt64 Unit :=
  .unsigned (.const splTokenProgId) 3 256 16
    (fun _ _ _ => IxBytes.u8 3 (IxBytes.u64 1 IxBytes.nil))
    (fun _ _ _ => BoundEntries.cons 1 true false (BoundEntries.cons 2 true false
      (BoundEntries.cons 0 false true BoundEntries.nil)))

def sends (signer : PdaSigner (Fin 4)) : Handler 0 (Fin 4) 0 UInt64 Unit :=
  { quiet with after := fun a slot b p => do
      if a != 0 then sendOne.toAfterSigned signer a slot b p }

def sendsTwice (signer : PdaSigner (Fin 4)) : Handler 0 (Fin 4) 0 UInt64 Unit :=
  { sends signer with after := fun a slot b p => do
      (sends signer).after a slot b p
      sendOne.toAfterSigned signer a slot b p }

/-- `a` tokens from account 0, which also signs. -/
def tokens : SplTransferCall (Fin 4) UInt64 Unit where
  tokProg := 3
  src := 0
  mint := 1
  dst := 2
  auth := .signer 0
  amount := fun a _ => a
  decimals := fun _ => 6

/-- The checked token call. -/
def sendsTokens : Handler 0 (Fin 4) 0 UInt64 Unit :=
  { quiet with after := fun a _ b p => do
      if a != 0 then tokens.run a b p }

/-- Clears two words, then writes the larger of two numbers and a key. -/
def writes : Handler 1 (Fin 4) 0 UInt64 UInt64 where
  targets := fun _ => 0
  specs := [(0, { writable := true, owner := .program, minSize := 64 })]
  read := Query.word 0 0
  compute := fun n _ => Query.Scalar.pure (maxU64 n 7)
  fields := fun _ _ _ n => Writes.putZeroWords 0 2 (Writes.put 16 n (Writes.putPubkey 24 nativeMintPubkey Writes.nil))
  event := fun _ _ n => ⟨2, n, 0, 0, 0⟩

end StepProg.Impl

namespace BadStepProg.Impl

open StepProg.Impl

/-- One function of the SDK as the last step. The term does not name `SolanaM`. -/
def storesKey : Handler 0 (Fin 4) 0 UInt64 Unit :=
  { quiet with after := fun _ _ _ p => storePubkeyAt (p.slot 1) 0 Pubkey.zero }

def storesWord : Handler 0 (Fin 4) 0 UInt64 Unit :=
  { quiet with after := fun _ _ _ p => storeU64 (p.slot 1) 0 1 }

def emitsWrites : Handler 0 (Fin 4) 0 UInt64 Unit :=
  { quiet with after := fun _ _ _ p => (Writes.put 0 1 Writes.nil).emit (p.slot 1) (return ()) }

def closesByHand : Handler 0 (Fin 4) 0 UInt64 Unit :=
  { quiet with after := fun _ _ _ p => Handler.closeTo (p.slot 1) (p.slot 2) }

def fails : Handler 0 (Fin 4) 0 UInt64 Unit :=
  { quiet with after := fun _ _ _ _ => SolanaM.fail 1 }

/-- The same through a helper. -/
def helper (p : Ptr) : SolanaM Unit := do
  storeU64 p 0 1

def callsHelper : Handler 0 (Fin 4) 0 UInt64 Unit :=
  { quiet with after := fun _ _ _ p => helper (p.slot 1) }

/-- The state of the run, taken by hand. -/
def takesState : Handler 0 (Fin 4) 0 UInt64 Unit :=
  { quiet with after := fun _ _ _ _ s => .ok () s }

/-- A handler without its last step. -/
def part : VerifiedHandlerN 0 (Fin 4) 0 UInt64 Unit := quiet.toVerifiedHandlerN

end BadStepProg.Impl

/-! ### 3. End-to-end `Svm.Checker` assertions -/

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let hasSubstr (s sub : String) : Bool := (s.splitOn sub).length > 1
  -- (a) Positive `DeclProg` via `LeanSVM.Program` passes all 5 rules with 0 errors
  let rep ← LeanSVM.Svm.Checker.collectAuditReport
    `LeanSVM.Svm.CheckerDeclTest.DeclProg true
  unless rep.errors.isEmpty && rep.deadImpl.isEmpty && rep.deadProofs.isEmpty &&
         rep.svmAudLoc > 0 && rep.numPromises == 2 && rep.numWitnesses == 2 do
    throwError s!"DeclProg FAILED: errs={rep.errors} deadImpl={rep.deadImpl} summary={rep.summary}"
  -- (a1b) Positive `PrimProg` exercising `#146` (`DslArithU128`)
  let repPrim ← LeanSVM.Svm.Checker.collectAuditReport
    `LeanSVM.Svm.CheckerDeclTest.PrimProg true [] true
  unless repPrim.errors.isEmpty && repPrim.deadImpl.isEmpty && repPrim.deadProofs.isEmpty &&
         repPrim.svmAudLoc > 0 && repPrim.numPromises == 1 && repPrim.numWitnesses == 1 do
    throwError s!"PrimProg FAILED: errs={repPrim.errors} deadImpl={repPrim.deadImpl} summary={repPrim.summary}"
  -- (a1c) `IxKeyProg`: a program that reads an account key of an instruction passes
  let repKey ← LeanSVM.Svm.Checker.collectAuditReport
    `LeanSVM.Svm.CheckerDeclTest.IxKeyProg true [] true
  unless repKey.errors.isEmpty && repKey.deadImpl.isEmpty && repKey.deadProofs.isEmpty &&
         repKey.numPromises == 1 && repKey.numWitnesses == 1 do
    throwError s!"IxKeyProg FAILED: errs={repKey.errors} deadImpl={repKey.deadImpl} summary={repKey.summary}"
  -- (a2) Exact `LeanSVM.Types` contribution counted honestly in `SvmAud` (8 code lines)
  let env ← getEnv
  let (declReach, declBad) := LeanSVM.Svm.Checker.walkReach env
    `LeanSVM.Svm.CheckerDeclTest.DeclProg
    [`LeanSVM.Svm.CheckerDeclTest.DeclProg.Audit.AllPromises] false
  unless declBad.isEmpty do
    throwError s!"DeclProg walkReach unexpectedly had bad edges: {declBad}"
  let mut typesRanges : List (Name × Name × Nat × Nat) := []
  for n in declReach.toList do
    if let some i := env.getModuleIdxFor? n then
      if env.header.moduleNames[i.toNat]! == `LeanSVM.Types then
        if let some r ← findDeclarationRanges? n then
          typesRanges := (n, `LeanSVM.Types, r.range.pos.line, r.range.endPos.line) :: typesRanges
  let typesSrc ← IO.FS.readFile "LeanSVM/Types.lean"
  let typesMasks : Std.HashMap Name (Array Bool) :=
    ({} : Std.HashMap Name (Array Bool)).insert `LeanSVM.Types (LeanSVM.Svm.Checker.codeMask typesSrc)
  let (typesAudLoc, typesErrs) := LeanSVM.Svm.Checker.sumAuditedRanges
    `LeanSVM.Svm.CheckerDeclTest.DeclProg typesMasks typesRanges
  unless typesErrs.isEmpty && typesAudLoc == 8 do
    throwError s!"Expected exact LeanSVM.Types SvmAud contribution = 8, got {typesAudLoc} (errs={typesErrs})"
  -- (b) Negative `BadForbiddenConstProg` fails closed on Rule 2 (`REACH RULE`)
  let badErrs ← LeanSVM.Svm.Checker.collectAuditErrors
    `LeanSVM.Svm.CheckerDeclTest.BadForbiddenConstProg true
  unless badErrs.any (fun e => hasSubstr e "REACH RULE" && hasSubstr e "TOKEN_2022_W0") do
    throwError s!"BadForbiddenConstProg expected REACH RULE on TOKEN_2022_W0, got: {badErrs}"
  -- (b2) The last step of a handler in `Impl`: declared calls pass, everything else is refused by its name
  let steps := `LeanSVM.Svm.CheckerDeclTest.StepProg
  for n in [`quiet, `sends, `sendsTwice, `sendsTokens, `writes] do
    let (_, bad) := LeanSVM.Svm.Checker.walkReach env steps [steps ++ `Impl ++ n] false
    unless bad.isEmpty do throwError s!"StepProg {n} should pass, got {bad}"
  let badSteps := `LeanSVM.Svm.CheckerDeclTest.BadStepProg
  let hidden : List (Name × Name) :=
    [(`storesKey, ``storePubkeyAt), (`storesWord, ``storeU64), (`emitsWrites, ``Writes.emit),
     (`closesByHand, ``Handler.closeTo), (`fails, ``SolanaM.fail), (`callsHelper, ``storeU64),
     (`takesState, ``SvmState), (`part, ``VerifiedHandlerN)]
  for (n, what) in hidden do
    let (_, bad) := LeanSVM.Svm.Checker.walkReach env badSteps [badSteps ++ `Impl ++ n] false
    unless bad.any (·.2 == what) do throwError s!"BadStepProg {n} should name {what}, got {bad}"
  -- (c) Import allowlist accepts `LeanSVM.Program` + `LeanSVM.Types` +
  --     `Transaction` + the other DSL modules, while rejecting `LeanSVM.CPI`,
  --     `LeanSVM.Runtime`, `LeanSVM.Verify.Hygiene`
  let pfx := `LeanSVM.Svm.CheckerDeclTest.DeclProg
  for okMod in [`LeanSVM.Program, `LeanSVM.Types,
                `LeanSVM.Verify.Transaction,
                `LeanSVM.Verify.DslFeeds, `LeanSVM.Verify.DslFeedsChainlink,
                `LeanSVM.Verify.DslCpiBind,
                `LeanSVM.Verify.DslIxSysvar, `LeanSVM.Verify.DslIxOpt,
                `LeanSVM.Verify.DslArithU128Core, `LeanSVM.Verify.DslArithU128] do
    unless LeanSVM.Svm.Checker.isAllowedImport pfx "Impl" okMod &&
           LeanSVM.Svm.Checker.isAllowedImport pfx "Audit" okMod do
      throwError s!"Expected {okMod} to be allowed in Impl and Audit"
  for badMod in [`LeanSVM.CPI, `LeanSVM.Runtime, `LeanSVM.Verify.Hygiene,
                 `LeanSVM.Verify.MemBytesCore, `LeanSVM.Verify.MemBytes,
                 `LeanSVM.Verify.QueryByte, `LeanSVM.Svm.Checker] do
    if LeanSVM.Svm.Checker.isAllowedImport pfx "Impl" badMod ||
       LeanSVM.Svm.Checker.isAllowedImport pfx "Audit" badMod then
      throwError s!"Expected {badMod} to be rejected in Impl and Audit"
  IO.println s!"[CheckerDeclTest OK] {rep.summary}"

#print axioms DeclProg.Proofs.audit_complete

end LeanSVM.Svm.CheckerDeclTest
