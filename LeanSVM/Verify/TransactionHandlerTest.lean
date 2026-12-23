import LeanSVM.Verify.TransactionHandler
import LeanSVM.Compiler.CertifyDriver
import LeanSVM.Verify.DslGenericEntry

/-!
The general handler form on a shortened pause: it writes the slot into a vault and, unless the context says that the
matcher never quotes, asks the matcher to stop.
-/

namespace LeanSVM.Verify.TransactionHandlerTest
open LeanSVM LeanSVM.Verify ConstructiveChainAuto TxForward
open LeanSVM.Verify.Query LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslBoundCpiExt.TargetKey
open LeanSVM.Verify.CallRecord
open LeanSVM.Verify.VerifiedHandler (AccountSpec prefixIndex guardedRead checkSpecs checkDistinct)
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslGenericEntry

structure Pause where
  pending : UInt64
  stopped : Bool

/-- Accounts: vault, portfolio, authority, matcher program, matcher context. -/
@[inline] def pauseRead : Query (Fin 5) 1 Pause := do
  let pending ← word 0 40
  let flag ← byte 4 8
  return ⟨pending, flag == 1⟩

/-- `[context writable, portfolio read-only, authority signs]`, one byte, to the program the vault names. -/
def stopQuoting : BoundCpiSpecExt (Fin 5) Pause Unit :=
  .signed (field 0 8) 3 256 16
    (fun _ _ _ => IxBytes.u8 3 IxBytes.nil)
    (fun _ _ _ => BoundEntries.cons 4 false true (BoundEntries.cons 1 false false
      (BoundEntries.cons 2 true false BoundEntries.nil)))
    (fun _ _ _ => { tag := 0x746c7576, seed1 := some (.account 0), bump := 255 })

@[inline] def pause (now : UInt64) : Handler 1 (Fin 5) 1 Pause Unit where
  targets := fun _ => 0
  specs := [(0, { writable := true, owner := .program, minSize := 56 }), (1, { minSize := 8 }),
    (2, { signer := true }), (4, { writable := true, owner := .account 3, minSize := 16 })]
  errAlias := Err.invalidAccountData
  read := pauseRead
  compute := fun a _ => Scalar.require (a.pending != 0) Err.insufficientFunds
  fields := fun _ _ _ _ => Writes.put 48 now Writes.nil
  event := fun a slot _ => ⟨7, a.pending, slot, 0, 0⟩
  after := fun a slot b p => if !a.stopped then stopQuoting.toAfter a slot b p else Pure.pure ()

def pauseEntry (input : Ptr) : SolanaM Unit := do
  dsl_entry pause getClockSlot 1 input

#eval show Lean.Elab.Command.CommandElabM Unit from do
  match LeanSVM.Compiler.compileEntrypointCertifiedStrict (← Lean.getEnv) ``pauseEntry with
  | .ok res =>
    if !res.lowerValid || res.heapBytes != 0 then throwError "pauseEntry: {res.lowerValid} {res.heapBytes}"
    IO.println s!"[STRICT-CERT OK] pauseEntry: insns={res.insnCount}"
  | .error err => throwError "pauseEntry does not certify: {err}"

theorem pause_safe (now : UInt64) : (pause now).toUpdateN.Safe := by
  refine (pause now).toVerifiedHandlerN.safe
    (tSpecs := fun _ => { writable := true, owner := .program, minSize := 56 })
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne) (fun _ => List.Mem.head _) (fun _ => rfl)
    (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => ?_)
  simp only [pause, Writes.put, Writes.nil, HandlerContract.Contract.Fits, List.mem_singleton]
  intro f hf
  subst hf
  change 48 + 8 ≤ 56
  decide

theorem pause_bounded (now : UInt64) : (pause now).toUpdateN.Bounded := by
  refine (pause now).toVerifiedHandlerN.bounded (fun p hp => ?_) (fun x _ sat _ => ?_)
  · simp only [pause, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    all_goals exact ⟨trivial, trivial⟩
  have vault := sat _ (List.Mem.head _)
  have ctx := sat _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  exact ⟨vault.fits (by decide) (by decide), fun _ _ =>
    ⟨ctx.fits (off := 8) (w := 1) (by decide) (by decide), fun _ _ => trivial⟩⟩

theorem stopQuoting_sized : Handler.WellSized stopQuoting := by
  refine ⟨by decide, fun a slot b => ?_, by decide, fun a slot b => ?_, fun a slot b => ?_, fun _ h => nomatch h⟩
  all_goals
    simp only [stopQuoting, BoundCpiSpecExt.signed]
    decide

/-- One successful pause: what was checked, the call (none for a matcher that never quotes), and the write. -/
theorem pause_sound {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {calls : List CpiCall} (bounds : AgaveTxBounds c ms sg ix)
    (success : RanCalling (Handler.entry pause getClockSlot 1) c ms sg ix pid c' calls) :
    ∃ count : 5 ≤ ms.length,
      let x := trailingInputs c ms sg ix pid (prefixIndex 5 count) 5
      ∃ v, (∀ p ∈ (pause c.slot).specs, p.2.Sat x p.1) ∧
        Handler.Called x (if !v.stopped then some stopQuoting else none) v c.slot () calls ∧
        WroteBut c c' pid [(x.key 0, [(48, c.slot)])]
          (Handler.passedTo x (if !v.stopped then some stopQuoting else none) v c.slot ()) := by
  obtain ⟨count, v, new, _, sat, _, _, _, called, wrote, -⟩ := Handler.ran_call pause (pause_safe _)
    (pause_bounded _) (when_ := fun a _ _ => !a.stopped) stopQuoting_sized (fun _ _ _ _ => rfl) bounds success
  exact ⟨count, v, sat, called, wrote⟩

theorem pauseEntry_eq : pauseEntry = Handler.entry pause getClockSlot 1 := rfl

/-! A concrete run against a matcher that never quotes (byte 8 of its context is 1): the slot is written. -/

private def key (n : UInt64) : Pubkey := ⟨n, 0, 0, 0⟩

private def bytes (size : Nat) (set : List (Nat × UInt8)) : ByteArray :=
  set.foldl (fun b p => b.set! p.1 p.2) ⟨Array.replicate size 0⟩

private def chain : Chain :=
  let acct (k o : Pubkey) (data : ByteArray) : ChainAcct := { key := k, lamports := 1, owner := o, data }
  let accounts := [acct (key 1) (key 9) (bytes 56 [(40, 2)]), acct (key 2) (key 9) (bytes 8 []),
    acct (key 3) (key 9) (bytes 0 []), acct (key 4) (key 9) (bytes 0 []),
    acct (key 5) (key 4) (bytes 16 [(8, 1)])]
  { slot := 100
    accts := fun k => accounts.find? (·.key == k)
    keysConsistent := fun k a found => by simpa using List.find?_some found }

private def after : Chain :=
  executeChainTxn chain (key 9) (fun p s => pauseEntry p s)
    [⟨key 1, true⟩, ⟨key 2, false⟩, ⟨key 3, false⟩, ⟨key 4, false⟩, ⟨key 5, true⟩] [key 3] ⟨#[0]⟩

theorem paused : byteArrayReadU64 (after.acctOrEmpty (key 1)).data 48 = 100 := by decide +kernel

/-! A handler whose check needs the time of day: it writes the unix time, if that is after `after_`. -/

def stamp (now : Handler.ClockNow) : Handler 1 (Fin 1) 1 UInt64 Unit where
  targets := fun _ => 0
  specs := [(0, { writable := true, owner := .program, minSize := 8 })]
  errAlias := Err.invalidAccountData
  read := Query.pure 50
  compute := fun after_ _ => Scalar.require (after_ < now.unixTime) Err.invalidArgument
  fields := fun _ _ _ _ => Writes.put 0 now.unixTime Writes.nil
  event := fun _ slot _ => ⟨8, slot, now.unixTime, 0, 0⟩

def stampEntry (input : Ptr) : SolanaM Unit := do
  dsl_entry stamp Handler.getClockNow Err.invalidAccountData input

#eval show Lean.Elab.Command.CommandElabM Unit from do
  match LeanSVM.Compiler.compileEntrypointCertifiedStrict (← Lean.getEnv) ``stampEntry with
  | .ok result => Lean.logInfo m!"[STRICT-CERT OK] stampEntry: insns={result.insnCount}"
  | .error e => throwError "stampEntry does not certify: {e}"

private def stamped (time : UInt64) : Chain :=
  let account : ChainAcct := { key := key 1, lamports := 1, owner := key 9, data := bytes 8 [] }
  let c : Chain :=
    { slot := 100
      unixTimestamp := time
      accts := fun k => [account].find? (·.key == k)
      keysConsistent := fun k a found => by simpa using List.find?_some found }
  executeChainTxn c (key 9) (fun p s => stampEntry p s) [⟨key 1, true⟩] [] ⟨#[0]⟩

theorem stamped_time : byteArrayReadU64 ((stamped 77).acctOrEmpty (key 1)).data 0 = 77 ∧
    byteArrayReadU64 ((stamped 3).acctOrEmpty (key 1)).data 0 = 0 := by decide +kernel

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.TransactionHandlerTest."

end LeanSVM.Verify.TransactionHandlerTest
