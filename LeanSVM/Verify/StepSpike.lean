import LeanSVM.Verify.DslBoundCpiExt
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Compiler.CertifyDriver

/-!
# Spike for step-sequence handlers (lean-svm#191)

Asks one question: does a handler written as a chain of steps, with optional calls and reads between
them, unroll to straight-line code that the strict certifier accepts? `Step` has `run` only; there are
no proofs about behaviour here.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.StepSpike

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query
open LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslGenericEntry

/-! ### Steps -/

/- One stack buffer, allocated once before the first step, holds every call: instruction bytes at `+0`,
signer seeds at `+32`, the instruction, account metas and account infos at `+120`. With a `stackAlloc`
per call inside an optional block the certifier rejects the handler ("replay stack allocation rejected"). -/
abbrev IX_OFF : UInt64 := 0
abbrev SEEDS_OFF : UInt64 := 32
abbrev CPI_OFF : UInt64 := 120
abbrev SCRATCH : UInt64 := 384     -- room for 3 accounts per call

structure Step (ι : Type) (α : Type) where
  run : Query.Cursor ι → Ptr → SolanaM α

/-- `invokeBoundExt` writing into the shared buffer; signer seeds are a tag and a bump. -/
@[inline] def invokeAt {ι : Type} (target : TargetKey ι) (program : AccountView) (ix : IxBytes)
    (entries : BoundEntries ι) (signer : Option (PdaSpecN ι)) (p : Query.Cursor ι) (sc : Ptr) :
    SolanaM Unit :=
  requireProgTarget program target p Err.incorrectProgramId >>= fun _ =>
  ix.emit (sc + IX_OFF) 0 (
    let go (groups count : Ptr) : SolanaM Unit :=
      let buf := sc + CPI_OFF
      let infos := buf + entries.infosOff
      entries.emitInfos p infos (
        entries.emitMetas p (buf + 40) (
          CPI.writeInstruction buf (AccountView.keyPtr program) (buf + 40) entries.num (sc + IX_OFF) ix.len >>= fun _ =>
          sysInvokeSignedC buf infos entries.num groups count >>= fun rc =>
          SolanaM.require (rc == 0) rc))
    match signer with
    | none => go 0 0
    | some pda => CPI.writePdaSigner2 (sc + SEEDS_OFF) pda.tag pda.bump >>= fun g => go g 1)

namespace Step
variable {ι α β : Type}

@[inline] protected def pure (a : α) : Step ι α := ⟨fun _ _ => Pure.pure a⟩
@[inline] protected def bind (m : Step ι α) (k : α → Step ι β) : Step ι β :=
  ⟨fun p sc => m.run p sc >>= fun a => (k a).run p sc⟩

@[inline] instance monad : Monad (Step ι) where
  pure := Step.pure
  bind := Step.bind

/- `do` over `Step` is removed by rewriting with these; unfolding the instance is not enough. -/
theorem run_bind (m : Step ι α) (k : α → Step ι β) (p : Query.Cursor ι) (sc : Ptr) :
    (m >>= k).run p sc = m.run p sc >>= fun a => (k a).run p sc := rfl
theorem run_pure (a : α) (p : Query.Cursor ι) (sc : Ptr) :
    (Pure.pure a : Step ι α).run p sc = Pure.pure a := rfl

@[inline] def look (q : Query ι 16 α) : Step ι α := ⟨fun p _ => q.run p⟩
@[inline] def require (q : Query ι 16 Bool) (err : UInt64) : Step ι Unit :=
  look (q >>= fun b => Query.check b err)
@[inline] def guard (b : Bool) (err : UInt64) : Step ι Unit := look (Query.check b err)
@[inline] def word (i : ι) (off : UInt64) : Step ι UInt64 := look (Query.word i off)
@[inline] def byte (i : ι) (off : UInt64) : Step ι UInt8 := look (Query.byte i off)
@[inline] def arg0 : Step ι UInt64 := look (Query.arg 0 (by decide))
@[inline] def arg8 : Step ι UInt64 := look (Query.arg 8 (by decide))
@[inline] def writable (i : ι) : Step ι Bool := look (Query.writable i)
@[inline] def write (i : ι) (ws : LeanSVM.Writes) : Step ι Unit :=
  ⟨fun p _ => ws.emit (AccountView.dataPtr (p.slot i)) (Pure.pure ())⟩
@[inline] def call (target : TargetKey ι) (prog : ι) (ix : IxBytes)
    (entries : BoundEntries ι) (signer : Option (PdaSpecN ι)) : Step ι Unit :=
  ⟨fun p sc => invokeAt target (p.slot prog) ix entries signer p sc⟩
@[inline] def onlyIf (b : Bool) (s : Step ι α) (otherwise : α) : Step ι α :=
  ⟨fun p sc => if b then s.run p sc else Pure.pure otherwise⟩

end Step

open Step

/-! `unroll_entry` only unfolds the names it is given, so the `do` blocks over `Step` are first removed
with the two rewriting equations above. -/
open Lean Meta Elab Term in
elab "step_flat " "[" ds:ident,* "]" t:term : term => do
  let e ← elabTerm t none
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let mut thms : SimpTheorems := {}
  for id in ds.getElems do
    thms ← thms.addDeclToUnfold (← realizeGlobalConstNoOverloadWithInfo id)
  thms ← thms.addConst ``Step.run_bind
  thms ← thms.addConst ``Step.run_pure
  thms ← thms.addConst ``Query.run_bind
  thms ← thms.addConst ``Query.run_pure
  let ctx ← Simp.mkContext (config := { zeta := false, beta := true, iota := true, proj := true })
    (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  let (e', _) ← dsimp e ctx
  return e'

/-! ### Handler A: check, optional call returning a value, check, optional signed call,
optional write, read again, check

Accounts: 0 state (ours, writable), 1 box (the other program's, writable), 2 the other program,
3 the signing address. State: `last u64 @0`, `count u64 @8`, `program key @16`, `bump u8 @48`.
The other program takes `[needSigner u64, value u64]` and adds `value` to the first word of box. -/

abbrev TAG : UInt32 := 0x64776172  -- "rawd"

@[inline] def target : TargetKey (Fin 4) := .field 0 16

@[inline] def plainMetas : BoundEntries (Fin 4) :=
  .cons 1 true false (.cons 3 false false .nil)
@[inline] def signedMetas : BoundEntries (Fin 4) :=
  .cons 1 true false (.cons 3 false true .nil)

@[inline] def callIx (needSigner value : UInt64) : IxBytes :=
  .u64 needSigner (.u64 value .nil)

@[inline] def bodyA : Step (Fin 4) Unit := do
  Step.require (Query.same (.owner 0) .program) Err.illegalOwner
  let amount ← arg0
  let minimum ← arg8
  let pulled ← onlyIf (amount > 0) (do
    let before ← word 1 0
    call target 2 (callIx 0 amount) plainMetas none
    let after ← word 1 0
    pure (after - before)) 0
  guard (pulled >= minimum) Err.invalidArgument
  let bump ← byte 0 48
  onlyIf (pulled > 0)
    (call target 2 (callIx 1 pulled) signedMetas (some { tag := TAG, bump := bump })) ()
  let w ← writable 0
  onlyIf w (write 0 (LeanSVM.Writes.put 0 pulled .nil)) ()
  let final ← word 1 0
  guard (final >= pulled) Err.invalidArgument

def entryA (input : Ptr) : SolanaM Unit :=
  unroll_entry [target, plainMetas, signedMetas, callIx, TAG,
      invokeAt, requireProgTarget, keyPtrExt, IxBytes.u64, IxBytes.nil,
      BoundEntries.cons, BoundEntries.nil,
      LeanSVM.Writes.put, LeanSVM.Writes.nil]
    (step_flat [bodyA, Step.look, Step.require, Step.guard, Step.word, Step.byte, Step.arg0,
        Step.arg8, Step.writable, Step.write, Step.call, Step.onlyIf, Query.arg, Query.word,
        Query.byte, Query.writable, Query.check, Query.same, Query.Key.ptr]
      (withPrefixFlat 4 input Err.invalidAccountData fun p => do
        SolanaM.require (p.ix.len >= 16) Err.invalidInstructionData
        let sc ← stackAlloc SCRATCH
        bodyA.run p sc))

/-! ### Handler B: three optional calls in a row (the create sequence in miniature)

`B1`, `B2` are the same with one and two calls, to measure how code size grows. -/

@[inline] def oneMeta : BoundEntries (Fin 4) := .cons 1 true false .nil
@[inline] def threeMetas : BoundEntries (Fin 4) :=
  .cons 1 true false (.cons 3 false false (.cons 0 false false .nil))

@[inline] def first (x : UInt64) : Step (Fin 4) Unit :=
  onlyIf (x > 0) (call target 2 (callIx 0 x) oneMeta none) ()
@[inline] def second (y : UInt64) : Step (Fin 4) Unit :=
  onlyIf (y > 0) (call target 2 (callIx 0 y) plainMetas none) ()
@[inline] def third (x y : UInt64) : Step (Fin 4) Unit :=
  onlyIf (x > y) (call target 2 (callIx 0 7) threeMetas none) ()

def bodyB1 : Step (Fin 4) Unit := do
  Step.require (Query.same (.owner 0) .program) Err.illegalOwner
  let x ← arg0
  first x
def bodyB2 : Step (Fin 4) Unit := do
  Step.require (Query.same (.owner 0) .program) Err.illegalOwner
  let x ← arg0
  let y ← arg8
  first x
  second y
def bodyB3 : Step (Fin 4) Unit := do
  Step.require (Query.same (.owner 0) .program) Err.illegalOwner
  let x ← arg0
  let y ← arg8
  first x
  second y
  third x y

def entryB1 (input : Ptr) : SolanaM Unit :=
  unroll_entry [target, plainMetas, signedMetas, oneMeta, threeMetas, callIx, TAG,
      invokeAt, requireProgTarget, keyPtrExt, IxBytes.u64, IxBytes.nil,
      BoundEntries.cons, BoundEntries.nil, LeanSVM.Writes.put, LeanSVM.Writes.nil]
    (step_flat [bodyB1, first, second, third, Step.look, Step.require, Step.guard, Step.word,
        Step.byte, Step.arg0, Step.arg8, Step.writable, Step.write, Step.call, Step.onlyIf,
        Query.arg, Query.word, Query.byte, Query.writable, Query.check, Query.same, Query.Key.ptr]
      (withPrefixFlat 4 input Err.invalidAccountData fun p => do
        SolanaM.require (p.ix.len >= 16) Err.invalidInstructionData
        let sc ← stackAlloc SCRATCH
        bodyB1.run p sc))

def entryB2 (input : Ptr) : SolanaM Unit :=
  unroll_entry [target, plainMetas, signedMetas, oneMeta, threeMetas, callIx, TAG,
      invokeAt, requireProgTarget, keyPtrExt, IxBytes.u64, IxBytes.nil,
      BoundEntries.cons, BoundEntries.nil, LeanSVM.Writes.put, LeanSVM.Writes.nil]
    (step_flat [bodyB2, first, second, third, Step.look, Step.require, Step.guard, Step.word,
        Step.byte, Step.arg0, Step.arg8, Step.writable, Step.write, Step.call, Step.onlyIf,
        Query.arg, Query.word, Query.byte, Query.writable, Query.check, Query.same, Query.Key.ptr]
      (withPrefixFlat 4 input Err.invalidAccountData fun p => do
        SolanaM.require (p.ix.len >= 16) Err.invalidInstructionData
        let sc ← stackAlloc SCRATCH
        bodyB2.run p sc))

def entryB3 (input : Ptr) : SolanaM Unit :=
  unroll_entry [target, plainMetas, signedMetas, oneMeta, threeMetas, callIx, TAG,
      invokeAt, requireProgTarget, keyPtrExt, IxBytes.u64, IxBytes.nil,
      BoundEntries.cons, BoundEntries.nil, LeanSVM.Writes.put, LeanSVM.Writes.nil]
    (step_flat [bodyB3, first, second, third, Step.look, Step.require, Step.guard, Step.word,
        Step.byte, Step.arg0, Step.arg8, Step.writable, Step.write, Step.call, Step.onlyIf,
        Query.arg, Query.word, Query.byte, Query.writable, Query.check, Query.same, Query.Key.ptr]
      (withPrefixFlat 4 input Err.invalidAccountData fun p => do
        SolanaM.require (p.ix.len >= 16) Err.invalidInstructionData
        let sc ← stackAlloc SCRATCH
        bodyB3.run p sc))

/-! ### The other layout: one `@[noinline]` frame per call

The same two calls as handler A, each in its own frame, written by hand (a macro would generate
these). -/

@[noinline] def callPlain (prog box auth : AccountView) (value : UInt64) : SolanaM Unit := do
  let ixBuf ← stackAlloc 16
  storeU64 ixBuf 0 0
  storeU64 ixBuf 8 value
  let buf ← stackAlloc 184
  CPI.writeAccountInfo (buf + 72) box
  CPI.writeAccountInfo (buf + 128) auth
  CPI.writeMeta (buf + 40) box 1 0
  CPI.writeMeta (buf + 56) auth 0 0
  CPI.writeInstruction buf (AccountView.keyPtr prog) (buf + 40) 2 ixBuf 16
  let rc ← sysInvokeSignedC buf (buf + 72) 2 0 0
  SolanaM.require (rc == 0) rc

@[noinline] def callSigned (prog box auth : AccountView) (value : UInt64) (bump : UInt8) :
    SolanaM Unit := do
  let ixBuf ← stackAlloc 16
  storeU64 ixBuf 0 1
  storeU64 ixBuf 8 value
  let sbuf ← stackAlloc 56
  let grp ← CPI.writePdaSigner2 sbuf TAG bump
  let buf ← stackAlloc 184
  CPI.writeAccountInfo (buf + 72) box
  CPI.writeAccountInfo (buf + 128) auth
  CPI.writeMeta (buf + 40) box 1 0
  CPI.writeMeta (buf + 56) auth 0 1
  CPI.writeInstruction buf (AccountView.keyPtr prog) (buf + 40) 2 ixBuf 16
  let rc ← sysInvokeSignedC buf (buf + 72) 2 grp 1
  SolanaM.require (rc == 0) rc

@[inline] def Step.plain (value : UInt64) : Step (Fin 4) Unit :=
  ⟨fun p _ => requireProgTarget (p.slot 2) target p Err.incorrectProgramId >>= fun _ =>
    callPlain (p.slot 2) (p.slot 1) (p.slot 3) value⟩
@[inline] def Step.signed (value : UInt64) (bump : UInt8) : Step (Fin 4) Unit :=
  ⟨fun p _ => requireProgTarget (p.slot 2) target p Err.incorrectProgramId >>= fun _ =>
    callSigned (p.slot 2) (p.slot 1) (p.slot 3) value bump⟩

def bodyN : Step (Fin 4) Unit := do
  Step.require (Query.same (.owner 0) .program) Err.illegalOwner
  let amount ← arg0
  let minimum ← arg8
  let pulled ← onlyIf (amount > 0) (do
    let before ← word 1 0
    Step.plain amount
    let after ← word 1 0
    pure (after - before)) 0
  guard (pulled >= minimum) Err.invalidArgument
  let bump ← byte 0 48
  onlyIf (pulled > 0) (Step.signed pulled bump) ()
  let w ← writable 0
  onlyIf w (write 0 (LeanSVM.Writes.put 0 pulled .nil)) ()
  let final ← word 1 0
  guard (final >= pulled) Err.invalidArgument

def entryN (input : Ptr) : SolanaM Unit :=
  unroll_entry [target, requireProgTarget, keyPtrExt, LeanSVM.Writes.put, LeanSVM.Writes.nil]
    (step_flat [bodyN, Step.plain, Step.signed, Step.look, Step.require, Step.guard, Step.word,
        Step.byte, Step.arg0, Step.arg8, Step.writable, Step.write, Step.onlyIf,
        Query.arg, Query.word, Query.byte, Query.writable, Query.check, Query.same, Query.Key.ptr]
      (withPrefixFlat 4 input Err.invalidAccountData fun p => do
        SolanaM.require (p.ix.len >= 16) Err.invalidInstructionData
        bodyN.run p 0))

/-! ### The other program, for the VM run

Takes `[needSigner u64, value u64]`, accounts `[box, signer?, ..]`, and adds `value` to box. -/

def calleeEntry (input : Ptr) : SolanaM Unit := do
  let num ← Input.numAccounts input
  SolanaM.require (num >= 1) Err.notEnoughAccountKeys
  let box := Input.firstAccount input
  let next ← AccountView.nextCursor box
  let after ← Input.skipAccounts next (num - 1)
  let ixLen ← rawLoadU64 after
  SolanaM.require (ixLen >= 16) Err.invalidInstructionData
  let needSigner ← loadU64 (after + 8) 0
  let value ← loadU64 (after + 8) 8
  if needSigner != 0 then
    SolanaM.require (num >= 2) Err.notEnoughAccountKeys
    let signer ← AccountView.isSigner next
    SolanaM.require signer Err.missingRequiredSignature
  let cur ← AccountView.readDataU64 box 0
  AccountView.writeDataU64 box 0 (cur + value)

/-! ### Certification -/

open Lean Elab Command in
elab "#strict " id:ident : command => do
  let nm ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  match LeanSVM.Compiler.compileEntrypointCertifiedStrict (← getEnv) nm with
  | .ok res =>
    logInfo m!"[STRICT] {nm}: insns={res.insnCount} heap={res.heapBytes} lowerValid={res.lowerValid}"
  | .error err => throwError "strict certification failed for {nm}: {err}"

#strict calleeEntry
#strict entryA
#strict entryB1
#strict entryB2
#strict entryB3
#strict entryN

end LeanSVM.Verify.StepSpike
