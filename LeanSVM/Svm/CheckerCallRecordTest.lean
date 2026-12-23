import LeanSVM.Svm.Checker
import LeanSVM.Svm.CheckerPosFixtures.DeployedDeadline
import LeanSVM.Verify.Transaction

/-!
# LeanSVM.Svm.CheckerCallRecordTest

A promise may name the calls that an instruction of the program made, as `TxEntry.ours` lists them: the type `CpiCall`
and its fields `program`, `accounts` and `data`. The rest of `LeanSVM.Runtime` stays refused, and so do these names
outside `Audit`. `CheckerPdaFixtures` is a complete program that passes the audit with such a promise.
-/

set_option autoImplicit false

namespace LeanSVM.Svm.CheckerCallRecordTest

open LeanSVM LeanSVM.Verify

namespace Program

/-! ### Allowed -/

def Audit.listsCalls (d : Deployment) : Prop :=
  ∀ (c c' : Chain) (history : List (List TxEntry)), Transactions d c c' history →
    ∀ (accounts : List TxAccMeta) (signers : List Pubkey) (data : ByteArray) (calls : List CpiCall),
      .ours accounts signers data calls ∈ history.flatten → ∀ call ∈ calls,
        ¬ call.hasAccount d.progId true true

def Audit.matchesEntry (entry : TxEntry) : Prop :=
  match entry with
  | .ours _ _ _ calls => calls = []
  | _ => True

def Audit.readsFields (call other : CpiCall) : Prop :=
  call.program.length = 32 ∧ call.data = [] ∧ [call].map CpiCall.accounts = [[]] ∧ call = other

/-! ### Refused -/

def Audit.readsSent (call : CpiCall) : Prop := call.sent.length = 0

def Audit.readsReturned (call : CpiCall) : Prop := call.returned.length = 0

def Audit.makesRecord (call : CpiCall) : Prop := call = ⟨[], [], [], [], []⟩

def Audit.updatesRecord (call : CpiCall) : Prop := call = { call with data := [] }

def Audit.opensRecord (call : CpiCall) : Prop :=
  match call with
  | ⟨program, _, _, _, _⟩ => program = []

def Audit.buildsRecord (before after : UInt64 → UInt8) (inv : CpiInvocation) (call : CpiCall) : Prop :=
  cpiCallOf before after inv = call

def Audit.readsState (s : SvmState) (call : CpiCall) : Prop := s.cpiCalls = [call]

def Audit.runsCall (s t : SvmState) (call : CpiCall) : Prop :=
  sysInvokeSignedC 0 0 0 0 0 s = .ok 0 t ∧ call.data = []

def _root_.LeanSVM.CpiCall.helper (call : CpiCall) (mem : UInt64 → UInt8) (info : CpiAccountInfo) : Prop :=
  call.data = (cpiSnapshot mem info).data

def Audit.usesHelper (call : CpiCall) (mem : UInt64 → UInt8) (info : CpiAccountInfo) : Prop := call.helper mem info

def Impl.payload (call : CpiCall) : List UInt8 := call.data

def Audit.usesImpl (call : CpiCall) : Prop := Impl.payload call = []

end Program

open Lean LeanSVM.Svm.Checker in
#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← getEnv
  let pfx := `LeanSVM.Svm.CheckerCallRecordTest.Program
  let badOf (root : Name) := (walkReach env pfx [pfx ++ root] false).2
  for root in [`Audit.listsCalls, `Audit.matchesEntry, `Audit.readsFields] do
    unless (badOf root).isEmpty do
      throwError "`{root}` must be allowed, got {badOf root}"
  for (root, source, target) in
    [(`Audit.readsSent, pfx ++ `Audit.readsSent, `LeanSVM.CpiCall.sent),
     (`Audit.readsReturned, pfx ++ `Audit.readsReturned, `LeanSVM.CpiCall.returned),
     (`Audit.makesRecord, pfx ++ `Audit.makesRecord, `LeanSVM.CpiCall.mk),
     (`Audit.updatesRecord, pfx ++ `Audit.updatesRecord, `LeanSVM.CpiCall.mk),
     (`Audit.buildsRecord, pfx ++ `Audit.buildsRecord, `LeanSVM.cpiCallOf),
     (`Audit.readsState, pfx ++ `Audit.readsState, `LeanSVM.SvmState.cpiCalls),
     (`Audit.runsCall, pfx ++ `Audit.runsCall, `LeanSVM.sysInvokeSignedC),
     (`Audit.usesHelper, `LeanSVM.CpiCall.helper, `LeanSVM.cpiSnapshot),
     (`Audit.usesHelper, `LeanSVM.CpiCall.helper, `LeanSVM.CpiCall.data),
     (`Audit.usesImpl, pfx ++ `Impl.payload, `LeanSVM.CpiCall.data)] do
    unless (badOf root).contains (source, target) do
      throwError "expected `{source}` reaches `{target}`, got {badOf root}"
  unless (badOf `Audit.opensRecord).any fun e => e.2 == `LeanSVM.CpiCall.casesOn || e.2 == `LeanSVM.CpiCall.mk do
    throwError "opening the record must be refused, got {badOf `Audit.opensRecord}"
  -- A deployed program is walked in full, also if a promise names the record: the reach is the same as without it.
  let deployed := `LeanSVM.Svm.CheckerPosFixtures.DeployedDeadline
  let entry := deployed ++ `entry
  let promise := pfx ++ `Audit.readsFields
  let alone := (walkReach env pfx [entry] false [deployed]).1
  unless alone.contains `LeanSVM.CpiCall && alone.contains `LeanSVM.CpiAccountSnapshot do
    throwError "the deployed program must reach the whole record"
  for roots in [[promise, entry], [entry, promise]] do
    let both := (walkReach env pfx roots false [deployed]).1
    for n in alone.toList do
      unless both.contains n do
        throwError "`{n}` is lost when a promise names the record"

end LeanSVM.Svm.CheckerCallRecordTest
