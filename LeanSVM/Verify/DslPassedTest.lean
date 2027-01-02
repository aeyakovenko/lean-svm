import LeanSVM.Verify.Arguments
import LeanSVM.Verify.SignedClosesForm
import LeanSVM.Verify.TransactionHandlerSigned
import LeanSVM.Compiler.CertifyDriver
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.HandlerMeetsSignedCloses

/-!
A call that passes on the accounts after the declared ones (`lean-svm#216`), signed for an address of the program,
with a close after it. The runtime behaviour is checked in `svm-runner/tests/passed_accounts.rs`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslPassedTest
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslPdaExt
open LeanSVM.Verify.DslMultiWrite

/-- Account 1 is the address of the record (account 0): seeds "vult" and the record's key. -/
def authority : PdaCheck (Fin 4) where
  tag     := 0x746c7576
  seed1   := .account 0
  account := 1

/-- The number 7 and the amount, to account 3, with the address signing and up to 16 further accounts. -/
def forward : BoundCpiSpecExt (Fin 4) UInt64 Unit :=
  { BoundCpiSpecExt.unsigned (.account 3) 3 1376 16
      (fun amount _ _ => IxBytes.u8 7 (IxBytes.u64 amount IxBytes.nil))
      (fun _ _ _ => BoundEntries.cons 1 false true (BoundEntries.cons 3 false false BoundEntries.nil))
    with passed := some 16 }

arguments RecordArgs where
  amount : u64 @ 0

/-- Write the amount into the record. -/
@[inline] def record (_now : UInt64) : VerifiedHandlerN 1 (Fin 4) 8 UInt64 Unit where
  targets := fun _ => 0
  specs := [(0, { writable := true, owner := .program, minSize := 32 })]
  errAlias := Err.invalidAccountData
  read := RecordArgs.arg.amount
  compute := fun _ _ => Pure.pure ()
  fields := fun _ amount _ _ => Writes.put 0 amount Writes.nil
  event := fun _ _ _ => ⟨1, 0, 0, 0, 0⟩

/-- Write, make the call, then close the record into account 2. -/
def entry (input : Ptr) : SolanaM Unit :=
  unroll_entry (Handler.signedClosesEntry authority.gate record 0 2 forward (input := input))

#eval show Lean.Elab.Command.CommandElabM Unit from do
  match LeanSVM.Compiler.compileEntrypointCertifiedStrict (← Lean.getEnv) ``entry with
  | .ok res =>
    if !res.lowerValid || res.heapBytes != 0 then throwError "{res.lowerValid} {res.heapBytes}"
    IO.println s!"[STRICT-CERT OK] passed + signed + close: insns={res.insnCount} stack={res.stackBytes}"
  | .error err => throwError "does not certify: {err}"

/-! ### The reserve that a call needs, and no more (lean-svm#221) -/

/-- `forward` for at most 8 further accounts. 40 + 72 * (2 + 8) = 760 bytes hold the call. -/
def forward8 (reserve : UInt64) : BoundCpiSpecExt (Fin 4) UInt64 Unit :=
  { forward with passed := some 8, reserve := reserve }

def entry760 (input : Ptr) : SolanaM Unit :=
  unroll_entry (Handler.signedClosesEntry authority.gate record 0 2 (forward8 760) (input := input))

/-- One word too few. -/
def entry752 (input : Ptr) : SolanaM Unit :=
  unroll_entry (Handler.signedClosesEntry authority.gate record 0 2 (forward8 752) (input := input))

#eval show Lean.Elab.Command.CommandElabM Unit from do
  match LeanSVM.Compiler.compileEntrypointCertifiedStrict (← Lean.getEnv) ``entry760 with
  | .ok res => if !res.lowerValid || res.heapBytes != 0 then throwError "{res.lowerValid} {res.heapBytes}"
  | .error err => throwError "a reserve of 760 bytes must certify: {err}"
  match LeanSVM.Compiler.compileEntrypointCertifiedStrict (← Lean.getEnv) ``entry752 with
  | .ok _ => throwError "a reserve of 752 bytes must be refused"
  | .error err =>
    unless (err.splitOn "752-byte buffer").length > 1 do throwError "the message must name the buffer: {err}"

/-! ### A maximum above 16 -/

/-- A declaration that asks for more than `maxPassed`. Such a call still refuses 17 accounts. -/
def forward20 : BoundCpiSpecExt (Fin 4) UInt64 Unit := { forward with passed := some 20, reserve := 1632 }

/-- `entry` with `forward20`. -/
def entry20 (input : Ptr) : SolanaM Unit :=
  unroll_entry (withPrefixTrailing 4 input Err.invalidAccountData fun cur =>
    runWithSigner authority.gate (fun signer p => Handler.slotNow >>= fun now =>
      (({ record now with after := fun a slot b q => forward20.toAfterSigned signer a slot b q } :
          Handler 1 (Fin 4) 8 UInt64 Unit).closes 0 2).run (pure now) p) cur rfl)

#eval show Lean.Elab.Command.CommandElabM Unit from do
  match LeanSVM.Compiler.compileEntrypointCertifiedStrict (← Lean.getEnv) ``entry20 with
  | .ok res => if !res.lowerValid || res.heapBytes != 0 then throwError "{res.lowerValid} {res.heapBytes}"
  | .error err => throwError "does not certify: {err}"

/-! ### What one successful instruction says, for the unsigned form of the same call -/

open LeanSVM.Verify.HandlerContract LeanSVM.Verify.TxForward LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.VerifiedHandler

/-- `record`, then the call. -/
@[inline] def recordAndForward (now : UInt64) : Handler 1 (Fin 4) 8 UInt64 Unit :=
  { record now with after := fun a slot b p => if a != 0 then forward.toAfter a slot b p else pure () }

theorem forward_sized : Handler.WellSized forward := by
  refine ⟨by decide, fun a slot b => ?_, by decide, fun a slot b => ?_, fun a slot b => ?_,
    fun max passing a slot b => ?_⟩
  · change 9 ≤ 16
    decide
  · change 40 + 72 * 2 ≤ 1376
    decide
  · simp only [forward, BoundCpiSpecExt.unsigned]
    decide
  · cases passing
    change 40 + 72 * (2 + 16) ≤ 1376
    decide

theorem record_safe (now : UInt64) : (recordAndForward now).toUpdateN.Safe := by
  refine (recordAndForward now).toVerifiedHandlerN.safe
    (tSpecs := fun _ => { writable := true, owner := .program, minSize := 32 })
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne) (fun _ => List.Mem.head _) (fun _ => rfl)
    (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => ?_)
  simp only [recordAndForward, record, Writes.put, Writes.nil, Contract.Fits, List.mem_singleton]
  intro f hf
  subst hf
  change 0 + 8 ≤ 32
  decide

theorem record_bounded (now : UInt64) : (recordAndForward now).toUpdateN.Bounded := by
  refine (recordAndForward now).toVerifiedHandlerN.bounded (fun p hp => ?_) (fun _ _ _ _ => trivial)
  simp only [recordAndForward, record, List.mem_singleton] at hp
  subst hp
  exact ⟨trivial, trivial⟩

def unsignedEntry (input : Ptr) : SolanaM Unit := do
  dsl_entry recordAndForward getClockSlot Err.invalidAccountData input

#eval show Lean.Elab.Command.CommandElabM Unit from do
  match LeanSVM.Compiler.compileEntrypointCertifiedStrict (← Lean.getEnv) ``unsignedEntry with
  | .ok res =>
    if !res.lowerValid || res.heapBytes != 0 then throwError "{res.lowerValid} {res.heapBytes}"
    IO.println s!"[STRICT-CERT OK] passed, unsigned: insns={res.insnCount}"
  | .error err => throwError "does not certify: {err}"

/-- When the amount is not zero, the one recorded call names the two declared accounts and then every account after
the four, read-only and not a signer. -/
theorem forwarded {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {calls : List CpiCall} (bounds : AgaveTxBounds c ms sg ix)
    (success : RanCalling (Handler.entry recordAndForward getClockSlot Err.invalidAccountData) c ms sg ix pid
      c' calls) :
    ∃ count : 4 ≤ ms.length,
      let x := Query.trailingInputs c ms sg ix pid (prefixIndex 4 count) 4
      ∃ amount : UInt64, (recordAndForward c.slot).read.eval x = .ok amount ∧ (amount ≠ 0 →
        ∃ made, calls = [made] ∧ made.Is (x.key 3)
        ([(x.key 1, false, true), (x.key 3, false, false)] ++ x.rest.map fun e => (e.key, false, false))
        (forward.data amount c.slot ()).toBytes) := by
  obtain ⟨count, amount, _, _, _, read, _, _, called, -, -⟩ :=
    Handler.ran_call (spec := forward) (when_ := fun a _ _ => a != 0) recordAndForward (record_safe _)
      (record_bounded _) forward_sized (fun _ _ _ _ => rfl) bounds success
  refine ⟨count, amount, read, fun nonzero => ?_⟩
  have yes : (amount != 0) = true := bne_iff_ne.mpr nonzero
  rw [ite_eq_left yes] at called
  exact called

/-! ### The signed call -/

def signedForward (input : Ptr) : SolanaM Unit :=
  unroll_entry (Handler.signedEntry authority.gate record forward (fun a _ _ => a != 0)
    (input := input))

#eval show Lean.Elab.Command.CommandElabM Unit from do
  match LeanSVM.Compiler.compileEntrypointCertifiedStrict (← Lean.getEnv) ``signedForward with
  | .ok res =>
    if !res.lowerValid || res.heapBytes != 0 then throwError "{res.lowerValid} {res.heapBytes}"
    IO.println s!"[STRICT-CERT OK] passed, signed: insns={res.insnCount}"
  | .error err => throwError "does not certify: {err}"

/-- The compiled entry is the one the theorem is about. -/
theorem signedForward_eq : signedForward = fun input =>
    Handler.signedEntry authority.gate record forward (fun a _ _ => a != 0) (input := input) :=
  funext fun _ => DslEvent.verifiedBody_eq _ _

/-- The same for the signed call: the address of the record is the second account, it is the only key made to sign
that had not signed the instruction, and the passed accounts are in the record of the call. -/
theorem forwarded_signed {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {calls : List CpiCall} (bounds : AgaveTxBounds c ms sg ix)
    (success : RanCalling signedForward c ms sg ix pid c' calls) :
    ∃ count : 4 ≤ ms.length,
      let x := Query.trailingInputs c ms sg ix pid (prefixIndex 4 count) 4
      authority.gate.matchesPda x = true ∧
      (∀ made ∈ calls, ∀ key writable, made.hasAccount key writable true →
        key ∈ sg ∨ key = authority.gate.key.get x) ∧
      ∃ amount : UInt64, (record c.slot).read.eval x = .ok amount ∧ (amount ≠ 0 →
        ∃ made, calls = [made] ∧ made.Is (x.key 3)
          ([(x.key 1, false, true), (x.key 3, false, false)] ++ x.rest.map fun e => (e.key, false, false))
          (forward.data amount c.slot ()).toBytes) := by
  rw [signedForward_eq] at success
  obtain ⟨count, amount, _, _, pda, _, read, _, _, called, signers, -, -⟩ :=
    Handler.ran_signed (call := forward) (when_ := fun a _ _ => a != 0) record
      (record_safe c.slot) (record_bounded c.slot)
      forward_sized bounds success
  refine ⟨count, pda, signers, amount, read, fun nonzero => ?_⟩
  have yes : (amount != 0) = true := bne_iff_ne.mpr nonzero
  rw [ite_eq_left yes] at called
  exact called

/-! ### The same behind a row that takes the further accounts -/

open LeanSVM.Verify.CheckedDispatch

/-- The signed call, refused unless the instruction names the four accounts and at most `forward.more` further ones. -/
def signedUpTo (input : Ptr) : SolanaM Unit :=
  unroll_entry (upTo 4 forward.more (fun i => Handler.signedEntry authority.gate record forward (fun a _ _ => a != 0)
    (input := i)) Err.invalidArgument input)

#eval show Lean.Elab.Command.CommandElabM Unit from do
  match LeanSVM.Compiler.compileEntrypointCertifiedStrict (← Lean.getEnv) ``signedUpTo with
  | .ok res =>
    if !res.lowerValid || res.heapBytes != 0 then throwError "{res.lowerValid} {res.heapBytes}"
    IO.println s!"[STRICT-CERT OK] passed, signed, upTo: insns={res.insnCount}"
  | .error err => throwError "does not certify: {err}"

def rows : OpcodeRows :=
  [(1, upTo 4 forward.more (Handler.signedEntry authority.gate record forward (fun a _ _ => a != 0)))]

/-- What a successful instruction met. -/
theorem signed_met (d : Attempt (dispatchRows rows Err.invalidInstructionData) 1 4) (ok : d.ok) :
    d.MeetsPassed { record d.c.slot with } forward.more ∧ authority.gate.matchesPda d.inputs = true :=
  have met := d.met_passed_signed record (call := forward) (when_ := fun a _ _ => a != 0) rfl (List.Mem.head _)
    (record_safe d.c.slot) (record_bounded d.c.slot) forward_sized ok
  ⟨met.1, met.2.1⟩

/-- And the converse: what an instruction has to meet to succeed. -/
theorem signed_meets (d : Attempt (dispatchRows rows Err.invalidInstructionData) 1 4)
    (met : d.MeetsPassed { record d.c.slot with } forward.more) (long : 8 ≤ d.ix.size)
    (bounded : authority.gate.bounded d.inputs) (pda : authority.gate.matchesPda d.inputs = true)
    (calls : ∀ v new, (record d.c.slot).read.eval d.inputs = .ok v →
      ((record d.c.slot).compute v d.c.slot).eval = .ok new → (v != 0) = true →
        Handler.CanCall d.inputs (authority.gate.key.get d.inputs :: d.sg) (forward.target.eval d.inputs) forward v
          d.c.slot new ∧
        Handler.PassedFits d.inputs forward ∧ d.CalleeAccepts { record d.c.slot with } forward v new) : d.ok :=
  d.meets_passed_signed record rfl (List.Mem.head _) (record_safe d.c.slot) (record_bounded d.c.slot) forward_sized
    (fun _ listed => nomatch listed) long met bounded pda calls

/-! ### With the close of the record after the call -/

/-- `record`, asking also that the account the lamports go to is writable. -/
@[inline] def recordToClose (now : UInt64) : VerifiedHandlerN 1 (Fin 4) 8 UInt64 Unit :=
  { record now with
    specs := [(0, { writable := true, owner := .program, minSize := 32 }), (2, { writable := true })] }

/-- The record (account 0) is closed into account 2 after the call. -/
def signedClosesUpTo (input : Ptr) : SolanaM Unit :=
  unroll_entry (upTo 4 forward.more (fun i => Handler.signedClosesEntry authority.gate recordToClose 0 2 forward
    (fun a _ _ => a != 0) (input := i)) Err.invalidArgument input)

#eval show Lean.Elab.Command.CommandElabM Unit from do
  match LeanSVM.Compiler.compileEntrypointCertifiedStrict (← Lean.getEnv) ``signedClosesUpTo with
  | .ok res =>
    if !res.lowerValid || res.heapBytes != 0 then throwError "{res.lowerValid} {res.heapBytes}"
    IO.println s!"[STRICT-CERT OK] passed, signed, closes, upTo: insns={res.insnCount}"
  | .error err => throwError "does not certify: {err}"

def closingRows : OpcodeRows :=
  [(1, upTo 4 forward.more (Handler.signedClosesEntry authority.gate recordToClose 0 2 forward (fun a _ _ => a != 0)))]

theorem recordToClose_safe (now : UInt64) : (recordToClose now).toUpdateN.Safe := by
  refine (recordToClose now).safe (tSpecs := fun _ => { writable := true, owner := .program, minSize := 32 })
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne) (fun _ => List.Mem.head _) (fun _ => rfl)
    (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => ?_)
  simp only [recordToClose, record, Writes.put, Writes.nil, Contract.Fits, List.mem_singleton]
  intro f hf
  subst hf
  change 0 + 8 ≤ 32
  decide

theorem recordToClose_bounded (now : UInt64) : (recordToClose now).toUpdateN.Bounded := by
  refine (recordToClose now).bounded (fun p hp => ?_) (fun _ _ _ _ => trivial)
  simp only [recordToClose, List.mem_cons, List.not_mem_nil, or_false] at hp
  obtain rfl | rfl := hp <;> exact ⟨trivial, trivial⟩

/-- What a successful instruction of the closing form met, and that the record ends closed into account 2. -/
theorem closes_met (d : Attempt (dispatchRows closingRows Err.invalidInstructionData) 1 4) (ok : d.ok) :
    d.MeetsPassed { recordToClose d.c.slot with } forward.more ∧
      ∃ c₁, Handler.ClosedInto d.c c₁ d.committed (d.key 0) (d.key 2) :=
  have met := d.met_signed_closes recordToClose (call := forward) (when_ := fun a _ _ => a != 0) 0 2 rfl
    (List.Mem.head _) (recordToClose_safe d.c.slot) (recordToClose_bounded d.c.slot) forward_sized
    ⟨_, List.Mem.head _, rfl, rfl⟩ ⟨_, List.Mem.tail _ (List.Mem.head _), rfl, rfl⟩ (show (0 : Fin 4) ≠ 2 by decide) ok
  have ⟨c₁, shut, _⟩ := met.2.2
  ⟨met.1, c₁, shut⟩

/-- And the converse. -/
theorem closes_meets (d : Attempt (dispatchRows closingRows Err.invalidInstructionData) 1 4)
    (met : d.MeetsPassed { recordToClose d.c.slot with } forward.more) (long : 8 ≤ d.ix.size)
    (bounded : authority.gate.bounded d.inputs) (pda : authority.gate.matchesPda d.inputs = true)
    (calls : ∀ v new, (recordToClose d.c.slot).read.eval d.inputs = .ok v →
      ((recordToClose d.c.slot).compute v d.c.slot).eval = .ok new → (v != 0) = true →
        Handler.CanCall d.inputs (authority.gate.key.get d.inputs :: d.sg) (forward.target.eval d.inputs) forward v
          d.c.slot new ∧
        Handler.PassedFits d.inputs forward ∧ d.CalleeAccepts { recordToClose d.c.slot with } forward v new)
    (other : d.inputs.key forward.progSlot ≠ d.pid) (funds : d.LamportsFit) : d.ok :=
  d.meets_signed_closes recordToClose 0 2 rfl (List.Mem.head _) (recordToClose_safe d.c.slot)
    (recordToClose_bounded d.c.slot) forward_sized ⟨_, List.Mem.head _, rfl, rfl⟩
    ⟨_, List.Mem.tail _ (List.Mem.head _), rfl, rfl⟩ (show (0 : Fin 4) ≠ 2 by decide) (fun _ listed => nomatch listed)
    long met bounded
    pda calls other funds

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslPassedTest."

end LeanSVM.Verify.DslPassedTest
