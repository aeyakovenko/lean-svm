import LeanSVM.Verify.DslBoundCpiExt
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Compiler.CertifyDriver
import LeanSVM.Verify.World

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

/- One stack buffer, allocated once before the first step, holds every call: account infos, account metas,
the instruction, its bytes, and the signer seeds, each in a region of its own that starts at the same place
for every call. When a call with seeds started its account infos where another call had something else, the
certifier rejected the handler ("account info lamports: a stack pointer the compiler cannot bound"). With a `stackAlloc` per call inside an
optional block the certifier rejects the handler ("replay stack allocation rejected").

No size or offset is written down. Each call is wrapped in `needs slots ixBytes seedBytes`, which follow
from the call's own shape; `step_flat` takes the largest of each over the whole handler and puts the
results in place of the four constants below. -/
def needs {α : Type} (_infos _metas _ixBytes _seedBytes : Nat) (m : SolanaM α) : SolanaM α := m
def scratchSize : UInt64 := 0
def metasAt : UInt64 := 0
def insnAt : UInt64 := 0
def ixAt : UInt64 := 0
def seedsAt : UInt64 := 0
/-- A buffer offset. `step_flat` turns it into a literal: the certifier must be able to bound every stack
pointer, and it rejects an account info whose address is left as arithmetic. -/
def off (n : Nat) : UInt64 := UInt64.ofNat n
abbrev SCRATCH_LIMIT : Nat := 4096

structure Step (ι : Type) (α : Type) where
  run : Query.Cursor ι → Ptr → SolanaM α

/-- Who the program signs for. -/
inductive Signer (ι : Type) where
  | none
  | bump (tag : UInt32) (bump : UInt8)
  | keyNum (tag : UInt32) (key : Query.Key ι) (num : UInt64) (bump : UInt8)

@[inline] def Signer.bytes {ι : Type} : Signer ι → Nat
  | .none => 0
  | .bump .. => 56
  | .keyNum .. => 96

@[inline] def Signer.write {ι : Type} (signer : Signer ι) (p : Query.Cursor ι) (at_ : Ptr)
    (k : Ptr → Ptr → SolanaM Unit) : SolanaM Unit :=
  match signer with
  | .none => k 0 0
  | .bump tag b => CPI.writePdaSigner2 at_ tag b >>= fun g => k g 1
  | .keyNum tag key num b =>
    storeU32 at_ 0 tag >>= fun _ => storeU8 at_ 4 b >>= fun _ => storeU64 at_ 8 num >>= fun _ =>
    CPI.writePdaSignerSeeds4 (at_ + 16) at_ 4 (key.ptr p) 32 (at_ + 8) 8 (at_ + 4) 1 >>= fun g => k g 1

/- Forwarding a number of accounts known only at run time. The loop Percolator writes by hand (recursive,
writing at `i * 56`) does not certify here: the certifier cannot tell what was written where
("unsafe syscall sol_invoke_signed_c: SpillVal.unknown"). So the slots are unrolled, at fixed offsets, and
every slot is first given a filler, so that no slot the certifier looks at is unwritten. -/
def writeSlot (metas infos : Ptr) (i : Nat) (acc : AccountView) : SolanaM Unit :=
  CPI.writeMeta (metas + off (16 * i)) acc 0 0 >>= fun _ => CPI.writeAccountInfo (infos + off (56 * i)) acc

def fillRest (metas infos : Ptr) (filler : AccountView) : Nat → SolanaM Unit
  | 0 => pure ()
  | i + 1 => writeSlot metas infos i filler >>= fun _ => fillRest metas infos filler i

def copyRest (metas infos : Ptr) (count : UInt64) : Nat → Nat → AccountView → SolanaM Unit
  | 0, _, _ => pure ()
  | left + 1, i, cur => do
    if off i < count then
      AccountView.requireNonDup cur Err.invalidAccountData
      writeSlot metas infos i cur
      if off (i + 1) < count then
        let next ← AccountView.nextCursor cur
        copyRest metas infos count left (i + 1) next

/-- Trailing accounts to forward: the first one, how many (run time), and the most there can be. -/
structure Rest where
  /-- Any real account: what the unused slots hold. `start` is not one when there are none. -/
  filler : AccountView
  start : AccountView
  count : UInt64
  most : Nat

@[inline] def Rest.mostOf : Option Rest → Nat
  | none => 0
  | some r => r.most

@[inline] def Rest.emit (rest : Option Rest) (metas infos : Ptr) (fixed : Nat)
    (k : UInt64 → SolanaM Unit) : SolanaM Unit :=
  match rest with
  | none => k (off fixed)
  | some r =>
    SolanaM.require (r.count <= UInt64.ofNat r.most) Err.invalidArgument >>= fun _ =>
    if r.most = 0 then k (off fixed) else
    fillRest (metas + off (16 * fixed)) (infos + off (56 * fixed)) r.filler r.most >>= fun _ =>
    copyRest (metas + off (16 * fixed)) (infos + off (56 * fixed)) r.count r.most 0 r.start >>= fun _ =>
    -- the clamp changes nothing after the `require`; the certifier needs the bound at the call
    k (off fixed + if r.count < off r.most then r.count else off r.most)

/-- `invokeBoundExt` writing into the shared buffer. -/
@[inline] def invokeAt {ι : Type} (target : TargetKey ι) (program : AccountView) (ix : IxBytes)
    (entries : BoundEntries ι) (signer : Signer ι) (rest : Option Rest) (p : Query.Cursor ι) (sc : Ptr) :
    SolanaM Unit :=
  let n : Nat := entries.list.length
  needs (n + Rest.mostOf rest) (n + Rest.mostOf rest) ix.byteLen signer.bytes (
  requireProgTarget program target p Err.incorrectProgramId >>= fun _ =>
  -- no call to this program itself: it could change our own accounts under the handler's feet
  pubkeyEq (AccountView.keyPtr program) p.pid >>= fun self =>
  SolanaM.require (!self) Err.incorrectProgramId >>= fun _ =>
  ix.emit (sc + ixAt) 0 (
    signer.write p (sc + seedsAt) fun groups count =>
      let metas := sc + metasAt
      entries.emitInfos p sc (
        entries.emitMetas p metas (
          Rest.emit rest metas sc n fun total =>
          CPI.writeInstruction (sc + insnAt) (AccountView.keyPtr program) metas total (sc + ixAt) ix.len >>= fun _ =>
          sysInvokeSignedC (sc + insnAt) sc total groups count >>= fun rc =>
          SolanaM.require (rc == 0) rc))))

/- ### One array of account infos for the whole handler

The trailing accounts are walked ONCE, before the first call: a called program may change the length of an
account it owns, so a walk after a call can land in the middle of an account. The infos of all accounts are
written then; each call writes only its metas, instruction bytes and seeds, and passes the whole array
(infos without a meta are ignored). A forwarded account's key is taken from its info. The number of infos
passed is always the maximum: unused slots hold the filler, which comes after the real entry for the same
key, and the certifier needs a constant here. -/
structure Shared where
  /-- Parsed accounts, whose infos come first. -/
  parsed : Nat
  /-- Trailing accounts: how many (run time) and the most there can be. -/
  rest : UInt64
  most : Nat

def fillInfos (infos : Ptr) (filler : AccountView) : Nat → SolanaM Unit
  | 0 => pure ()
  | i + 1 => CPI.writeAccountInfo (infos + off (56 * i)) filler >>= fun _ => fillInfos infos filler i

def copyInfos (infos : Ptr) (count : UInt64) : Nat → Nat → AccountView → SolanaM Unit
  | 0, _, _ => pure ()
  | left + 1, i, cur => do
    if off i < count then
      AccountView.requireNonDup cur Err.invalidAccountData
      CPI.writeAccountInfo (infos + off (56 * i)) cur
      if off (i + 1) < count then
        let next ← AccountView.nextCursor cur
        copyInfos infos count left (i + 1) next

def copyKeys (metas infos : Ptr) : Nat → Nat → SolanaM Unit
  | 0, _ => pure ()
  | left + 1, i =>
    rawLoadU64 (infos + off (56 * i)) >>= fun key =>
    storeU64 (metas + off (16 * i)) 0 key >>= fun _ =>
    storeU8 (metas + off (16 * i)) 8 0 >>= fun _ =>
    storeU8 (metas + off (16 * i)) 9 0 >>= fun _ =>
    copyKeys metas infos left (i + 1)

/-- A call over the shared infos, forwarding up to `fwd` of the trailing accounts. -/
@[inline] def invokeShared {ι : Type} (target : TargetKey ι) (program : AccountView) (ix : IxBytes)
    (entries : BoundEntries ι) (signer : Signer ι) (sh : Shared) (fwd : Nat) (p : Query.Cursor ι) (sc : Ptr) :
    SolanaM Unit :=
  let n : Nat := entries.list.length
  needs (sh.parsed + sh.most) (n + fwd) ix.byteLen signer.bytes (
  requireProgTarget program target p Err.incorrectProgramId >>= fun _ =>
  -- no call to this program itself: it could change our own accounts under the handler's feet
  pubkeyEq (AccountView.keyPtr program) p.pid >>= fun self =>
  SolanaM.require (!self) Err.incorrectProgramId >>= fun _ =>
  ix.emit (sc + ixAt) 0 (
    signer.write p (sc + seedsAt) fun groups num =>
      entries.emitMetas p (sc + metasAt) (
        let send := fun (total : UInt64) =>
          CPI.writeInstruction (sc + insnAt) (AccountView.keyPtr program) (sc + metasAt) total
            (sc + ixAt) ix.len >>= fun _ =>
          sysInvokeSignedC (sc + insnAt) sc (off (sh.parsed + sh.most))
            groups num >>= fun rc =>
          SolanaM.require (rc == 0) rc
        -- a `match`, not an `if`: with `fwd = 0` the kernel does not finish on the empty copy
        match fwd with
        | 0 => send (off n)
        | _ + 1 =>
          copyKeys (sc + metasAt + off (16 * n)) (sc + off (56 * sh.parsed)) fwd 0 >>= fun _ =>
          send (off n + (if sh.rest < off fwd then sh.rest else off fwd)))))

namespace Step
variable {ι α β : Type}

@[inline] protected def pure (a : α) : Step ι α := ⟨fun _ _ => Pure.pure a⟩
@[inline] protected def bind (m : Step ι α) (k : α → Step ι β) : Step ι β :=
  ⟨fun p sc => m.run p sc >>= fun a => (k a).run p sc⟩

@[inline] instance monad : Monad (Step ι) where
  pure := Step.pure
  bind := Step.bind

theorem run_bind (m : Step ι α) (k : α → Step ι β) (p : Query.Cursor ι) (sc : Ptr) :
    (m >>= k).run p sc = m.run p sc >>= fun a => (k a).run p sc := rfl
theorem run_pure (a : α) (p : Query.Cursor ι) (sc : Ptr) :
    (Pure.pure a : Step ι α).run p sc = Pure.pure a := rfl

@[inline] def look (q : Query ι 16 α) : Step ι α := ⟨fun p _ => q.run p⟩
@[inline] def require (q : Query ι 16 Bool) (err : UInt64) : Step ι Unit :=
  look (q >>= fun b => Query.check b err)
@[inline] def guard (b : Bool) (err : UInt64) : Step ι Unit := look (Query.check b err)
@[inline] def reject (err : UInt64) : Step ι Unit := ⟨fun _ _ => SolanaM.fail err⟩
@[inline] def word (i : ι) (off : UInt64) : Step ι UInt64 := look (Query.word i off)
@[inline] def byte (i : ι) (off : UInt64) : Step ι UInt8 := look (Query.byte i off)
@[inline] def arg0 : Step ι UInt64 := look (Query.arg 0 (by decide))
@[inline] def arg8 : Step ι UInt64 := look (Query.arg 8 (by decide))
@[inline] def writable (i : ι) : Step ι Bool := look (Query.writable i)
@[inline] def write (i : ι) (ws : LeanSVM.Writes) : Step ι Unit :=
  ⟨fun p _ => ws.emit (AccountView.dataPtr (p.slot i)) (Pure.pure ())⟩
@[inline] def call (target : TargetKey ι) (prog : ι) (ix : IxBytes)
    (entries : BoundEntries ι) (signer : Signer ι) (rest : Option Rest := none) : Step ι Unit :=
  ⟨fun p sc => invokeAt target (p.slot prog) ix entries signer rest p sc⟩
@[inline] def onlyIf (b : Bool) (s : Step ι α) (otherwise : α) : Step ι α :=
  ⟨fun p sc => if b then s.run p sc else Pure.pure otherwise⟩
@[inline] def choose (b : Bool) (s t : Step ι α) : Step ι α :=
  ⟨fun p sc => if b then s.run p sc else t.run p sc⟩

end Step

open Step

/-! `unroll_entry` only unfolds the names it is given, so the `do` blocks over `Step` are first removed
with the two rewriting equations. The library's own names are built in; an author gives only theirs.
Then the buffer size is filled in. -/
open Lean Meta Elab Term in
elab "step_flat " "[" ds:ident,* "]" t:term : term => do
  let e ← elabTerm t none
  synthesizeSyntheticMVarsNoPostponing
  -- unrolled slots make deep terms
  withTheReader Core.Context (fun c => { c with maxRecDepth := max c.maxRecDepth 8000 }) do
    let e ← instantiateMVars e
    let lib : Array Name := #[``Step.look, ``Step.require, ``Step.guard, ``Step.reject, ``Step.word,
      ``Step.byte, ``Step.arg0, ``Step.arg8, ``Step.writable, ``Step.write, ``Step.call,
      ``Step.onlyIf, ``Step.choose, ``Step.guard, ``invokeAt, ``Signer.write, ``Signer.bytes, ``Rest.emit,
      ``Rest.mostOf, ``writeSlot, ``fillRest, ``copyRest, `LeanSVM.Verify.StepSpike.Step.share, `LeanSVM.Verify.StepSpike.Step.callShared, ``invokeShared,
    ``fillInfos, ``copyInfos, ``copyKeys, ``requireProgTarget, ``keyPtrExt, ``IxBytes.u64, ``IxBytes.nil,
      ``BoundEntries.cons, ``BoundEntries.nil, ``LeanSVM.Writes.put, ``LeanSVM.Writes.nil,
      ``Query.arg, ``Query.word, ``Query.byte, ``Query.writable, ``Query.check, ``Query.same,
      ``Query.Key.ptr]
    let mut names := lib
    for id in ds.getElems do
      names := names.push (← realizeGlobalConstNoOverloadWithInfo id)
    let mut thms : SimpTheorems := {}
    for n in names do
      if (← getEnv).contains n then thms ← thms.addDeclToUnfold n
    for n in [``Step.run_bind, ``Step.run_pure, ``Query.run_bind, ``Query.run_pure] do
      thms ← thms.addConst n
    -- the equations of the layers above this file
    for n in [`LeanSVM.Verify.StepSpike.Body.step_bind, `LeanSVM.Verify.StepSpike.Body.step_pure] do
      if (← getEnv).contains n then
        thms ← thms.addConst n
    let ctx ← Simp.mkContext (config := { zeta := true, beta := true, iota := true, proj := true })
      (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
    -- `(if c then s else t).run p sc` is not reduced by `dsimp`: push `.run` into the branches, repeat
    let mut cur := e
    for _ in [0:8] do
      let (e'', _) ← dsimp cur ctx (simprocs := #[← Simp.getSimprocs])
      cur ← Meta.transform e'' (post := fun s => do
        let args := s.getAppArgs
        if let .const n _ := s.getAppFn then
          if n == `LeanSVM.Verify.StepSpike.Body.step && args.size == 4 && args[3]!.isAppOfArity ``ite 5 then
            let i := args[3]!.getAppArgs
            let step (x : Expr) := mkAppN s.getAppFn #[args[0]!, args[1]!, args[2]!, x]
            let ty ← inferType s
            return .done (mkApp5 (mkConst ``ite [← getLevel ty]) ty i[1]! i[2]! (step i[3]!) (step i[4]!))
        if s.getAppFn.isConstOf ``Step.run && args.size == 5 && args[2]!.isAppOfArity ``ite 5 then
          let i := args[2]!.getAppArgs
          let run (x : Expr) := mkAppN s.getAppFn #[args[0]!, args[1]!, x, args[3]!, args[4]!]
          let ty ← inferType s
          return .done (mkApp5 (mkConst ``ite [← getLevel ty]) ty i[1]! i[2]! (run i[3]!) (run i[4]!))
        return .continue)
    let e' := cur
    let nat (x : Expr) : MetaM Nat := do
      let v ← withTransparency .all <| reduce x
      let some k := v.nat? <|> v.rawNatLit? | throwError "step_flat: not a constant: {x}"
      return k
    let most ← IO.mkRef ((0, 0, 0, 0) : Nat × Nat × Nat × Nat)
    let e' ← Meta.transform e' (post := fun s => do
      if s.isAppOfArity ``needs 6 then
        let (a, m, b, c) := (← nat (s.getArg! 1), ← nat (s.getArg! 2), ← nat (s.getArg! 3), ← nat (s.getArg! 4))
        most.modify fun (x, w, y, z) => (max x a, max w m, max y b, max z c)
        return .done (s.getArg! 5)
      if s.isAppOfArity ``off 1 then
        return .done (← mkNumeral (mkConst ``UInt64) (← nat (s.getArg! 0)))
      return .continue)
    let (slots, metaSlots, ixBytes, seedBytes) ← most.get
    let metas := 56 * slots
    let insn := metas + 16 * metaSlots
    let ixBase := insn + 40
    let seeds := ixBase + (ixBytes + 7) / 8 * 8
    let size := if slots == 0 then 0 else seeds + seedBytes
    if size > SCRATCH_LIMIT then
      throwError m!"step_flat: the calls of this handler need {size} bytes of stack, the limit is {SCRATCH_LIMIT}"
    else if size > 0 then
      logInfo m!"step_flat: shared buffer of {size} bytes"
    let mut out := e'
    for (name, value) in [(``scratchSize, size), (``metasAt, metas), (``insnAt, insn), (``ixAt, ixBase),
        (``seedsAt, seeds)] do
      let lit ← mkNumeral (mkConst ``UInt64) value
      out := out.replace fun x => if x.isConstOf name then some lit else none
    if let some x := out.find? fun x => x.isConstOf ``needs || x.isConstOf ``invokeAt || x.isConstOf ``off then
      throwError "step_flat: a call was not unfolded: {x}"
    return out

/- The walk has its own frame: inlined, the certifier no longer told the cursor apart from a stack pointer
once the rest of the handler followed the nested `if`s. -/
@[noinline] def walkRest (infos : Ptr) (count : UInt64) (start : AccountView) : SolanaM Unit :=
  step_flat [copyInfos] (copyInfos infos count 16 0 start)

@[inline] def Step.share {ι : Type} (all : BoundEntries ι) (filler start : AccountView) (sh : Shared) : Step ι Unit :=
  ⟨fun p sc => all.emitInfos p sc (
    -- no trailing accounts: nothing to write (and the kernel does not finish on the empty loop)
    if sh.most = 0 then Pure.pure () else
    fillInfos (sc + off (56 * sh.parsed)) filler sh.most >>= fun _ =>
    walkRest (sc + off (56 * sh.parsed)) sh.rest start)⟩
@[inline] def Step.callShared {ι : Type} (target : TargetKey ι) (prog : ι) (ix : IxBytes) (entries : BoundEntries ι)
    (signer : Signer ι) (sh : Shared) (fwd : Nat := 0) : Step ι Unit :=
  ⟨fun p sc => invokeShared target (p.slot prog) ix entries signer sh fwd p sc⟩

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
    call target 2 (callIx 0 amount) plainMetas .none
    let after ← word 1 0
    pure (after - before)) 0
  guard (pulled >= minimum) Err.invalidArgument
  let bump ← byte 0 48
  onlyIf (pulled > 0)
    (call target 2 (callIx 1 pulled) signedMetas (.bump TAG bump)) ()
  let w ← writable 0
  onlyIf w (write 0 (LeanSVM.Writes.put 0 pulled .nil)) ()
  let final ← word 1 0
  guard (final >= pulled) Err.invalidArgument

def entryA (input : Ptr) : SolanaM Unit :=
  unroll_entry
    (step_flat [bodyA, target, plainMetas, signedMetas, callIx, TAG]
      (withPrefixFlat 4 input Err.invalidAccountData fun p => do
        SolanaM.require (p.ix.len >= 16) Err.invalidInstructionData
        let sc ← stackAlloc scratchSize
        bodyA.run p sc))

/-! ### Handler B: three optional calls in a row (the create sequence in miniature)

`B1`, `B2` are the same with one and two calls, to measure how code size grows. -/

@[inline] def oneMeta : BoundEntries (Fin 4) := .cons 1 true false .nil
@[inline] def threeMetas : BoundEntries (Fin 4) :=
  .cons 1 true false (.cons 3 false false (.cons 0 false false .nil))

@[inline] def first (x : UInt64) : Step (Fin 4) Unit :=
  onlyIf (x > 0) (call target 2 (callIx 0 x) oneMeta .none) ()
@[inline] def second (y : UInt64) : Step (Fin 4) Unit :=
  onlyIf (y > 0) (call target 2 (callIx 0 y) plainMetas .none) ()
@[inline] def third (x y : UInt64) : Step (Fin 4) Unit :=
  onlyIf (x > y) (call target 2 (callIx 0 7) threeMetas .none) ()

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
  unroll_entry
    (step_flat [bodyB1, target, oneMeta, plainMetas, threeMetas, callIx, first, second, third]
      (withPrefixFlat 4 input Err.invalidAccountData fun p => do
        SolanaM.require (p.ix.len >= 16) Err.invalidInstructionData
        let sc ← stackAlloc scratchSize
        bodyB1.run p sc))

def entryB2 (input : Ptr) : SolanaM Unit :=
  unroll_entry
    (step_flat [bodyB2, target, oneMeta, plainMetas, threeMetas, callIx, first, second, third]
      (withPrefixFlat 4 input Err.invalidAccountData fun p => do
        SolanaM.require (p.ix.len >= 16) Err.invalidInstructionData
        let sc ← stackAlloc scratchSize
        bodyB2.run p sc))

def entryB3 (input : Ptr) : SolanaM Unit :=
  unroll_entry
    (step_flat [bodyB3, target, oneMeta, plainMetas, threeMetas, callIx, first, second, third]
      (withPrefixFlat 4 input Err.invalidAccountData fun p => do
        SolanaM.require (p.ix.len >= 16) Err.invalidInstructionData
        let sc ← stackAlloc scratchSize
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
  unroll_entry
    (step_flat [bodyN, target, Step.plain, Step.signed]
      (withPrefixFlat 4 input Err.invalidAccountData fun p => do
        SolanaM.require (p.ix.len >= 16) Err.invalidInstructionData
        bodyN.run p 0))

/-! ### Shape 1: three cases, each with its own account rules, written account and calls

Incentives Op 8 in miniature. Accounts: 0 config (ours), 1 box, 2 the other program, 3 signing address,
4 target (ours). `arg0` picks the case. -/

abbrev five_target : TargetKey (Fin 5) := .field 0 16

@[inline] def cancelTarget (v : UInt64) : Step (Fin 5) Unit := do
  Step.require (Query.writable 4) Err.invalidAccountData
  Step.require (Query.same (.owner 4) .program) Err.illegalOwner
  write 4 (LeanSVM.Writes.put 0 v (LeanSVM.Writes.put 8 0 .nil))
  write 0 (LeanSVM.Writes.put 0 v .nil)
@[inline] def cancelWeight (v : UInt64) : Step (Fin 5) Unit := do
  Step.require (Query.writable 4) Err.invalidAccountData
  Step.require (Query.same (.owner 4) .program) Err.illegalOwner
  call five_target 2 (callIx 0 v) (.cons 1 true false (.cons 3 false false .nil)) .none
  write 4 (LeanSVM.Writes.put 8 v .nil)
@[inline] def cancelRate (v : UInt64) : Step (Fin 5) Unit := do
  write 0 (LeanSVM.Writes.put 8 v .nil)

def bodyC : Step (Fin 5) Unit := do
  Step.require (Query.same (.owner 0) .program) Err.illegalOwner
  let kind ← arg0
  let v ← arg8
  choose (kind == 0) (cancelTarget v)
    (choose (kind == 1) (cancelWeight v)
      (choose (kind == 2) (cancelRate v)
        (reject Err.invalidInstructionData)))

def entryC (input : Ptr) : SolanaM Unit :=
  unroll_entry
    (step_flat [bodyC, cancelTarget, cancelWeight, cancelRate, five_target, callIx]
      (withPrefixFlat 5 input Err.invalidAccountData fun p => do
        SolanaM.require (p.ix.len >= 16) Err.invalidInstructionData
        let sc ← stackAlloc scratchSize
        bodyC.run p sc))

/-! ### Shapes 2 and 3: 13 parsed accounts, two large calls, and up to 16 forwarded accounts

Vault Op 4 in miniature: 0 vault (ours), 1 amm, 2 dex, 3 market, 4 victim, 5 fee tokens, 6 mint,
7 dex vault, 8 token program, 9 portfolio, 10 vault authority, 11 Core, 12 price feed, then the markets. -/

abbrev vault_target : TargetKey (Fin 13) := .field 0 16

@[inline] def liquidateMetas : BoundEntries (Fin 13) :=
  .cons 2 true false (.cons 3 true false (.cons 4 true false (.cons 5 true false (.cons 6 false false
  (.cons 7 true false (.cons 8 false false (.cons 9 true false (.cons 10 false true .nil))))))))
@[inline] def depositMetas : BoundEntries (Fin 13) :=
  .cons 2 true false (.cons 9 true false (.cons 10 false true (.cons 5 true false (.cons 6 false false
  (.cons 7 true false (.cons 8 false false .nil))))))

def bodyV (rest : Rest) : Step (Fin 13) Unit := do
  Step.require (Query.same (.owner 0) .program) Err.illegalOwner
  let qty ← arg0
  let bump ← byte 0 48
  let before ← word 2 0
  call vault_target 11 (callIx 0 qty) liquidateMetas (.bump TAG bump) (some rest)
  let after ← word 2 0
  guard (after >= before) Err.invalidArgument
  let fee := after - before
  onlyIf (fee > 0) (call vault_target 11 (callIx 0 fee) depositMetas (.bump TAG bump)) ()
  let w ← writable 0
  onlyIf w (write 0 (LeanSVM.Writes.put 0 fee .nil)) ()
  let final ← word 2 0
  guard (final >= after) Err.invalidArgument

def entryV (input : Ptr) : SolanaM Unit :=
  unroll_entry
    (step_flat [bodyV, vault_target, liquidateMetas, depositMetas, callIx, TAG]
      (do
        let num ← Input.numAccounts input
        SolanaM.require (num >= 13) Err.notEnoughAccountKeys
        parseSlotsFlat 13 (Input.firstAccount input) Err.invalidAccountData fun slots cur => do
          let nRest := num - 13
          SolanaM.require (nRest <= 16) Err.invalidArgument
          let after ← Input.skipAccounts cur nRest
          let ixLen ← rawLoadU64 after
          let ixPtr := after + 8
          let p : Query.Cursor (Fin 13) := { slot := slots, ix := { ptr := ixPtr, len := ixLen }, pid := ixPtr + ixLen }
          SolanaM.require (p.ix.len >= 16) Err.invalidInstructionData
          let sc ← stackAlloc scratchSize
          (bodyV { filler := slots 0, start := cur, count := nRest, most := 16 }).run p sc))

def bodyV2 (rest second : Rest) : Step (Fin 13) Unit := do
  Step.require (Query.same (.owner 0) .program) Err.illegalOwner
  let qty ← arg0
  let bump ← byte 0 48
  let before ← word 2 0
  call vault_target 11 (callIx 0 qty) liquidateMetas (.bump TAG bump) (some rest)
  let after ← word 2 0
  guard (after >= before) Err.invalidArgument
  let fee := after - before
  onlyIf (fee > 0) (call vault_target 11 (callIx 0 fee) depositMetas (.bump TAG bump) (some second)) ()
  let w ← writable 0
  onlyIf w (write 0 (LeanSVM.Writes.put 0 fee .nil)) ()
  let final ← word 2 0
  guard (final >= after) Err.invalidArgument

def entryV2 (input : Ptr) : SolanaM Unit :=
  unroll_entry
    (step_flat [bodyV2, vault_target, liquidateMetas, depositMetas, callIx, TAG]
      (do
        let num ← Input.numAccounts input
        SolanaM.require (num >= 13) Err.notEnoughAccountKeys
        parseSlotsFlat 13 (Input.firstAccount input) Err.invalidAccountData fun slots cur => do
          let nRest := num - 13
          SolanaM.require (nRest <= 16) Err.invalidArgument
          let after ← Input.skipAccounts cur nRest
          let ixLen ← rawLoadU64 after
          let ixPtr := after + 8
          let p : Query.Cursor (Fin 13) := { slot := slots, ix := { ptr := ixPtr, len := ixLen }, pid := ixPtr + ixLen }
          SolanaM.require (p.ix.len >= 16) Err.invalidInstructionData
          let sc ← stackAlloc scratchSize
          (bodyV2 { filler := slots 0, start := cur, count := nRest, most := 16 }
            { filler := slots 0, start := cur, count := if nRest < 8 then nRest else 8, most := 8 }).run p sc))

/- Shape 2 alone: the same sizes with fixed account lists (16 more read-only entries, repeating the price
feed), no forwarding. -/
@[inline] def widenedMetas : BoundEntries (Fin 13) :=
  .cons 2 true false (.cons 3 true false (.cons 4 true false (.cons 5 true false (.cons 6 false false
  (.cons 7 true false (.cons 8 false false (.cons 9 true false (.cons 10 false true
  (.cons 12 false false (.cons 12 false false (.cons 12 false false (.cons 12 false false (.cons 12 false false (.cons 12 false false (.cons 12 false false (.cons 12 false false (.cons 12 false false (.cons 12 false false (.cons 12 false false (.cons 12 false false (.cons 12 false false (.cons 12 false false (.cons 12 false false (.cons 12 false false .nil))))))))))))))))))))))))

def bodyW : Step (Fin 13) Unit := do
  Step.require (Query.same (.owner 0) .program) Err.illegalOwner
  let qty ← arg0
  let bump ← byte 0 48
  let before ← word 2 0
  call vault_target 11 (callIx 0 qty) widenedMetas (.bump TAG bump)
  let after ← word 2 0
  guard (after >= before) Err.invalidArgument
  let fee := after - before
  onlyIf (fee > 0) (call vault_target 11 (callIx 0 fee) depositMetas (.bump TAG bump)) ()
  let w ← writable 0
  onlyIf w (write 0 (LeanSVM.Writes.put 0 fee .nil)) ()
  let final ← word 2 0
  guard (final >= after) Err.invalidArgument

def entryW (input : Ptr) : SolanaM Unit :=
  unroll_entry
    (step_flat [bodyW, vault_target, widenedMetas, depositMetas, callIx, TAG]
      (do
        let num ← Input.numAccounts input
        SolanaM.require (num >= 13) Err.notEnoughAccountKeys
        parseSlotsFlat 13 (Input.firstAccount input) Err.invalidAccountData fun slots cur => do
          let nRest := num - 13
          SolanaM.require (nRest <= 16) Err.invalidArgument
          let after ← Input.skipAccounts cur nRest
          let ixLen ← rawLoadU64 after
          let ixPtr := after + 8
          let p : Query.Cursor (Fin 13) := { slot := slots, ix := { ptr := ixPtr, len := ixLen }, pid := ixPtr + ixLen }
          SolanaM.require (p.ix.len >= 16) Err.invalidInstructionData
          let sc ← stackAlloc scratchSize
          bodyW.run p sc))

/- Shape 3 alone: one unsigned call that forwards the trailing accounts. -/
def bodyR (rest : Rest) : Step (Fin 4) Unit := do
  Step.require (Query.same (.owner 0) .program) Err.illegalOwner
  let x ← arg0
  call target 2 (callIx 0 x) oneMeta .none (some rest)

def entryR (input : Ptr) : SolanaM Unit :=
  unroll_entry
    (step_flat [bodyR, target, oneMeta, callIx]
      (do
        let num ← Input.numAccounts input
        SolanaM.require (num >= 4) Err.notEnoughAccountKeys
        parseSlotsFlat 4 (Input.firstAccount input) Err.invalidAccountData fun slots cur => do
          let nRest := num - 4
          SolanaM.require (nRest <= 16) Err.invalidArgument
          let after ← Input.skipAccounts cur nRest
          let ixLen ← rawLoadU64 after
          let ixPtr := after + 8
          let p : Query.Cursor (Fin 4) := { slot := slots, ix := { ptr := ixPtr, len := ixLen }, pid := ixPtr + ixLen }
          SolanaM.require (p.ix.len >= 16) Err.invalidInstructionData
          let sc ← stackAlloc scratchSize
          (bodyR { filler := slots 0, start := cur, count := nRest, most := 16 }).run p sc))

/- Probe: the forwarding call by hand in a `@[noinline]` helper with its own frame, as Percolator does. -/
@[noinline] def helperR (prog box start : AccountView) (count x : UInt64) : SolanaM Unit :=
  step_flat [fillRest, copyRest, writeSlot] (do
    let sc ← stackAlloc 1280
    let metas := sc + 952
    let insn := sc + 1224
    let data := sc + 1264
    storeU64 data 0 0
    storeU64 data 8 x
    CPI.writeMeta metas box 1 0
    CPI.writeAccountInfo sc box
    fillRest (metas + 16) (sc + 56) box 16
    copyRest (metas + 16) (sc + 56) count 16 0 start
    CPI.writeInstruction insn (AccountView.keyPtr prog) metas (1 + if count < 16 then count else 16) data 16
    let rc ← sysInvokeSignedC insn sc (1 + if count < 16 then count else 16) 0 0
    SolanaM.require (rc == 0) rc)

def entryH (input : Ptr) : SolanaM Unit :=
  unroll_entry
    (step_flat [bodyR, target, oneMeta, callIx]
      (do
        let num ← Input.numAccounts input
        SolanaM.require (num >= 4) Err.notEnoughAccountKeys
        parseSlotsFlat 4 (Input.firstAccount input) Err.invalidAccountData fun slots cur => do
          let nRest := num - 4
          SolanaM.require (nRest <= 16) Err.invalidArgument
          let after ← Input.skipAccounts cur nRest
          let ixLen ← rawLoadU64 after
          let ixPtr := after + 8
          let p : Query.Cursor (Fin 4) := { slot := slots, ix := { ptr := ixPtr, len := ixLen }, pid := ixPtr + ixLen }
          SolanaM.require (p.ix.len >= 16) Err.invalidInstructionData
          helperR (slots 2) (slots 1) cur nRest p.ix.len))

def entryR2 (input : Ptr) : SolanaM Unit :=
  unroll_entry
    (step_flat [bodyR, target, oneMeta, callIx]
      (do
        let num ← Input.numAccounts input
        SolanaM.require (num >= 4) Err.notEnoughAccountKeys
        parseSlotsFlat 4 (Input.firstAccount input) Err.invalidAccountData fun slots cur => do
          let nRest := num - 4
          SolanaM.require (nRest <= 2) Err.invalidArgument
          let after ← Input.skipAccounts cur nRest
          let ixLen ← rawLoadU64 after
          let ixPtr := after + 8
          let p : Query.Cursor (Fin 4) := { slot := slots, ix := { ptr := ixPtr, len := ixLen }, pid := ixPtr + ixLen }
          SolanaM.require (p.ix.len >= 16) Err.invalidInstructionData
          let sc ← stackAlloc scratchSize
          (bodyR { filler := slots 0, start := cur, count := nRest, most := 2 }).run p sc))

def entryR4 (input : Ptr) : SolanaM Unit :=
  unroll_entry
    (step_flat [bodyR, target, oneMeta, callIx]
      (do
        let num ← Input.numAccounts input
        SolanaM.require (num >= 4) Err.notEnoughAccountKeys
        parseSlotsFlat 4 (Input.firstAccount input) Err.invalidAccountData fun slots cur => do
          let nRest := num - 4
          SolanaM.require (nRest <= 4) Err.invalidArgument
          let after ← Input.skipAccounts cur nRest
          let ixLen ← rawLoadU64 after
          let ixPtr := after + 8
          let p : Query.Cursor (Fin 4) := { slot := slots, ix := { ptr := ixPtr, len := ixLen }, pid := ixPtr + ixLen }
          SolanaM.require (p.ix.len >= 16) Err.invalidInstructionData
          let sc ← stackAlloc scratchSize
          (bodyR { filler := slots 0, start := cur, count := nRest, most := 4 }).run p sc))

def entryR8 (input : Ptr) : SolanaM Unit :=
  unroll_entry
    (step_flat [bodyR, target, oneMeta, callIx]
      (do
        let num ← Input.numAccounts input
        SolanaM.require (num >= 4) Err.notEnoughAccountKeys
        parseSlotsFlat 4 (Input.firstAccount input) Err.invalidAccountData fun slots cur => do
          let nRest := num - 4
          SolanaM.require (nRest <= 8) Err.invalidArgument
          let after ← Input.skipAccounts cur nRest
          let ixLen ← rawLoadU64 after
          let ixPtr := after + 8
          let p : Query.Cursor (Fin 4) := { slot := slots, ix := { ptr := ixPtr, len := ixLen }, pid := ixPtr + ixLen }
          SolanaM.require (p.ix.len >= 16) Err.invalidInstructionData
          let sc ← stackAlloc scratchSize
          (bodyR { filler := slots 0, start := cur, count := nRest, most := 8 }).run p sc))

/-! ### Shape 4: a plain `if` inside `do`, and a `require` straight after a call -/

def bodyI : Step (Fin 4) Unit := do
  Step.require (Query.same (.owner 0) .program) Err.illegalOwner
  let x ← arg0
  let y ← arg8
  call target 2 (callIx 0 x) oneMeta .none
  let got ← word 1 0
  guard (got >= y) Err.invalidArgument
  if y == 0 then
    write 0 (LeanSVM.Writes.put 8 got .nil)
  if x > y then
    write 0 (LeanSVM.Writes.put 0 x .nil)
  else
    write 0 (LeanSVM.Writes.put 8 y .nil)

def entryI (input : Ptr) : SolanaM Unit :=
  unroll_entry
    (step_flat [bodyI, target, oneMeta, callIx]
      (withPrefixFlat 4 input Err.invalidAccountData fun p => do
        SolanaM.require (p.ix.len >= 16) Err.invalidInstructionData
        let sc ← stackAlloc scratchSize
        bodyI.run p sc))

/-! ### Shape 5: signer seeds `[tag, key, u64, bump]` -/

def bodyS : Step (Fin 4) Unit := do
  Step.require (Query.same (.owner 0) .program) Err.illegalOwner
  let x ← arg0
  let num ← word 0 8
  let bump ← byte 0 48
  call target 2 (callIx 1 x) signedMetas (.keyNum TAG (.account 0) num bump)

def entryS (input : Ptr) : SolanaM Unit :=
  unroll_entry
    (step_flat [bodyS, target, signedMetas, callIx, TAG]
      (withPrefixFlat 4 input Err.invalidAccountData fun p => do
        SolanaM.require (p.ix.len >= 16) Err.invalidInstructionData
        let sc ← stackAlloc scratchSize
        bodyS.run p sc))

/-! ### A handler whose calls do not fit is refused -/

/-- error: step_flat: the calls of this handler need 4448 bytes of stack, the limit is 4096 -/
#guard_msgs(error, drop info) in
set_option maxRecDepth 8000 in
def tooBig (p : Query.Cursor (Fin 4)) (sc : Ptr) : SolanaM Unit :=
  step_flat [oneMeta, callIx, target]
    ((call target 2 (callIx 0 1) oneMeta .none
      (some { filler := 0, start := Input.firstAccount 0, count := 0, most := 60 })).run p sc)

/-! ### Two forwarding calls over one array of infos (Vault Op 4) -/

@[inline] def all13 : BoundEntries (Fin 13) :=
  .cons 0 false false (.cons 1 false false (.cons 2 false false (.cons 3 false false (.cons 4 false false (.cons 5 false false (.cons 6 false false (.cons 7 false false (.cons 8 false false (.cons 9 false false (.cons 10 false false (.cons 11 false false (.cons 12 false false (.nil)))))))))))))

def bodyT (filler start : AccountView) (sh : Shared) : Step (Fin 13) Unit := do
  share all13 filler start sh
  Step.require (Query.same (.owner 0) .program) Err.illegalOwner
  let qty ← arg0
  let bump ← byte 0 48
  let before ← word 2 0
  callShared vault_target 11 (callIx 0 qty) liquidateMetas (.bump TAG bump) sh 16
  let after ← word 2 0
  guard (after >= before) Err.invalidArgument
  let fee := after - before
  onlyIf (fee > 0) (callShared vault_target 11 (callIx 0 fee) depositMetas (.bump TAG bump) sh 8) ()
  let w ← writable 0
  onlyIf w (write 0 (LeanSVM.Writes.put 0 fee .nil)) ()
  let final ← word 2 0
  guard (final >= after) Err.invalidArgument

def entryT (input : Ptr) : SolanaM Unit :=
  unroll_entry
    (step_flat [bodyT, vault_target, all13, liquidateMetas, depositMetas, callIx, TAG]
      (do
        let num ← Input.numAccounts input
        SolanaM.require (num >= 13) Err.notEnoughAccountKeys
        parseSlotsFlat 13 (Input.firstAccount input) Err.invalidAccountData fun slots cur => do
          let nRest := num - 13
          SolanaM.require (nRest <= 16) Err.invalidArgument
          let after ← Input.skipAccounts cur nRest
          let ixLen ← rawLoadU64 after
          let ixPtr := after + 8
          let p : Query.Cursor (Fin 13) := { slot := slots, ix := { ptr := ixPtr, len := ixLen }, pid := ixPtr + ixLen }
          SolanaM.require (p.ix.len >= 16) Err.invalidInstructionData
          let sc ← stackAlloc scratchSize
          (bodyT (slots 0) cur { parsed := 13, rest := nRest, most := 16 }).run p sc))

/-! ### A call that changes an account's length, then a second call with the same infos -/

@[inline] def all4 : BoundEntries (Fin 4) :=
  .cons 0 false false (.cons 1 false false (.cons 2 false false (.cons 3 false false (.nil))))

def bodyL (filler start : AccountView) (sh : Shared) : Step (Fin 4) Unit := do
  share all4 filler start sh
  Step.require (Query.same (.owner 0) .program) Err.illegalOwner
  let len ← arg0
  callShared target 2 (callIx 0 len) oneMeta .none sh 1
  callShared target 2 (callIx 1 0) oneMeta .none sh 1

def entryL (input : Ptr) : SolanaM Unit :=
  unroll_entry
    (step_flat [bodyL, target, all4, oneMeta, callIx]
      (do
        let num ← Input.numAccounts input
        SolanaM.require (num >= 4) Err.notEnoughAccountKeys
        parseSlotsFlat 4 (Input.firstAccount input) Err.invalidAccountData fun slots cur => do
          let after ← Input.skipAccounts cur (num - 4)
          let ixLen ← rawLoadU64 after
          let ixPtr := after + 8
          let p : Query.Cursor (Fin 4) := { slot := slots, ix := { ptr := ixPtr, len := ixLen }, pid := ixPtr + ixLen }
          SolanaM.require (p.ix.len >= 16) Err.invalidInstructionData
          let sc ← stackAlloc scratchSize
          (bodyL (slots 0) cur { parsed := 4, rest := 0, most := 16 }).run p sc))

/-! ### No trailing accounts to forward

A call with a maximum of 0 trailing accounts, and calls over shared infos that forward none. -/

def entryZ0 (input : Ptr) : SolanaM Unit :=
  unroll_entry
    (step_flat [bodyR, target, oneMeta, callIx]
      (withPrefixFlat 4 input Err.invalidAccountData fun p => do
        SolanaM.require (p.ix.len >= 16) Err.invalidInstructionData
        let sc ← stackAlloc scratchSize
        (bodyR { filler := p.slot 0, start := p.slot 0, count := 0, most := 0 }).run p sc))

def bodyF (sh : Shared) : Step (Fin 4) Unit := do
  share all4 (Input.firstAccount 0) (Input.firstAccount 0) sh
  Step.require (Query.same (.owner 0) .program) Err.illegalOwner
  let x ← arg0
  callShared target 2 (callIx 0 x) oneMeta .none sh 0

def entryF0 (input : Ptr) : SolanaM Unit :=
  unroll_entry
    (step_flat [bodyF, target, all4, oneMeta, callIx]
      (withPrefixFlat 4 input Err.invalidAccountData fun p => do
        SolanaM.require (p.ix.len >= 16) Err.invalidInstructionData
        let sc ← stackAlloc scratchSize
        (bodyF { parsed := 4, rest := 0, most := 0 }).run p sc))

/-- The program `entryL` calls. `[0, n]`: set the length of the first account to `n`.
`[1, _]`: write the length it sees into that account's first word. -/
def resizeEntry (input : Ptr) : SolanaM Unit := do
  let num ← Input.numAccounts input
  SolanaM.require (num >= 1) Err.notEnoughAccountKeys
  let box := Input.firstAccount input
  let next ← AccountView.nextCursor box
  let after ← Input.skipAccounts next (num - 1)
  let ixLen ← rawLoadU64 after
  SolanaM.require (ixLen >= 16) Err.invalidInstructionData
  let mode ← loadU64 (after + 8) 0
  let value ← loadU64 (after + 8) 8
  if mode == 0 then
    storeU64 box ABI.accDataLenOffset value
  else
    let len ← AccountView.dataLen box
    AccountView.writeDataU64 box 0 len

/-! ### The same in the model: the second call, given the same info, sees the new length -/

namespace LengthModel

def word64 (v : UInt64) : ByteArray :=
  ⟨(Array.range 8).map fun i => (v >>> UInt64.ofNat (8 * i)).toUInt8⟩

def pid : Pubkey := ⟨10, 0, 0, 0⟩
def stateKey : Pubkey := ⟨1, 0, 0, 0⟩
def boxKey : Pubkey := ⟨2, 0, 0, 0⟩
def calleeKey : Pubkey := ⟨3, 0, 0, 0⟩
def authKey : Pubkey := ⟨4, 0, 0, 0⟩

def zeros (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩

def chain (boxLen : Nat) : Chain where
  accts := fun k =>
    let mk (key owner : Pubkey) (data : ByteArray) (ex : Bool) : ChainAcct :=
      { key := key, owner := owner, lamports := 1000, data := data, executable := ex }
    [mk stateKey pid (zeros 16 ++ word64 3 ++ zeros 32) false, mk boxKey calleeKey (zeros boxLen) false,
     mk calleeKey pid ByteArray.empty true, mk authKey pid ByteArray.empty false].find? (fun a => decide (a.key = k))
  keysConsistent := fun _ _ h => of_decide_eq_true (List.find?_some h :)

def metas : List TxAccMeta := [⟨stateKey, true⟩, ⟨boxKey, true⟩, ⟨calleeKey, false⟩, ⟨authKey, false⟩]

/-- `resizeEntry` as a model of the callee: the box is the only account of each call. -/
def callee (mem : UInt64 → UInt8) (inv : CpiInvocation) : UInt64 × (UInt64 → UInt8) :=
  match inv.infos.find? fun i => memReadU64 mem i.keyPtr == 2 with
  | none => (1, mem)
  | some box =>
    if memReadU64 mem inv.dataPtr == 0 then
      let len := memReadU64 mem (inv.dataPtr + 8)
      (0, memWriteU64 (memWriteU64 mem (box.infoPtr + 16) len) (box.lamportsPtr + 8) len)
    else (0, memWriteU64 mem box.dataPtr box.dataLen)

def runs (before after : Nat) : Bool :=
  let c := chain before
  let s : SvmState := { serializeTx c metas [] (word64 (UInt64.ofNat after) ++ word64 0) pid with cpiHandler := callee }
  match entryL ACC_MEM_LO s with
  | .ok () post =>
    let box := accPtr ACC_MEM_LO (txAccSpecs c metas []) 1
    post.readU64 (AccountView.dataPtr box) == UInt64.ofNat after &&
    post.readU64 (box + ABI.accDataLenOffset) == UInt64.ofNat after
  | _ => false

#guard runs 8 40
#guard runs 40 8
#guard runs 8 8

end LengthModel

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
#strict entryC
#strict entryW
#strict entryR2
#strict entryR4
#strict entryR8
#strict entryR
-- rejected: #strict entryH    ("replay fuel exhausted" at the stock bound and at blocks * 8)
-- rejected: #strict entryV2   (second forwarding call: "unsafe syscall sol_invoke_signed_c: SpillVal.unknown")
#strict entryV
#strict entryI
#strict entryS
#strict entryT
#strict entryL
#strict entryZ0
#strict entryF0
#strict resizeEntry

end LeanSVM.Verify.StepSpike
