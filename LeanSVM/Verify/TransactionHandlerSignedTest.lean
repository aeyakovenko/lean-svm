import LeanSVM.Verify.TransactionHandlerSigned
import LeanSVM.Verify.SignedClosesForm
import LeanSVM.Verify.DslPdaStoredBump
import LeanSVM.Compiler.CertifyDriver
import LeanSVM.Verify.DslGenericEntry

/-!
A pool that pays its rewards out of a token account of its own address (`lean-svm#137`). Anyone may start an epoch. If
rewards are due, the program sends them, signed for the pool's address, and it writes down the slot in either case.
The address has the pool's key and a number from the pool's data as seeds. The handler writes to the same data.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.TransactionHandlerSignedTest
open LeanSVM LeanSVM.Verify ConstructiveChainAuto TxForward
open LeanSVM.Verify.Query LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslPdaExt
open LeanSVM.Verify.CallRecord LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.DslGenericEntry

/-- Account 1 is at the address of the pool (account 0): seeds "vult", the pool's key, its number. -/
def authority : PdaCheck (Fin 5) where
  tag     := 0x746c7576
  seed1   := .account 0
  seed2   := .u64Field 0 0
  account := 1

/-- The amount due, from the vault (2) to the staking account (3), signed for account 1. -/
def sendRewards : BoundCpiSpecExt (Fin 5) UInt64 Unit :=
  .unsigned (.const splTokenProgId) 4 256 16
    (fun due _ _ => IxBytes.u8 3 (IxBytes.u64 due IxBytes.nil))
    (fun _ _ _ => BoundEntries.cons 2 true false (BoundEntries.cons 3 true false
      (BoundEntries.cons 1 false true BoundEntries.nil)))

/-- Pool: the number at 0, the rewards due at 8, the slot of the last epoch at 16, the bump of the address at 24. -/
@[inline] def startEpoch (now : UInt64) : VerifiedHandlerN 1 (Fin 5) 1 UInt64 Unit where
  targets := fun _ => 0
  specs := [(0, { writable := true, owner := .program, minSize := 32 })]
  errAlias := Err.invalidAccountData
  read := word 0 8
  compute := fun _ _ => Pure.pure ()
  fields := fun _ _ _ _ => Writes.put 8 0 (Writes.put 16 now Writes.nil)
  event := fun due slot _ => ⟨9, due, slot, 0, 0⟩

def startEpochEntry (input : Ptr) : SolanaM Unit :=
  unroll_entry (Handler.signedEntry authority startEpoch sendRewards (fun due _ _ => due != 0)
    (input := input))

/-- The same with the stored bump: no search. -/
def storedBumpEntry (input : Ptr) : SolanaM Unit :=
  unroll_entry (Handler.signedEntry (authority.storedBump 0 24) startEpoch sendRewards
    (fun due _ _ => due != 0)
    (input := input))

/-- The last epoch: the same, and then the pool is closed into the staking account. -/
def lastEpochEntry (input : Ptr) : SolanaM Unit :=
  unroll_entry (Handler.signedClosesEntry authority startEpoch 0 3 sendRewards (fun due _ _ => due != 0)
    (input := input))

#eval show Lean.Elab.Command.CommandElabM Unit from do
  for name in [``startEpochEntry, ``storedBumpEntry, ``lastEpochEntry] do
    match LeanSVM.Compiler.compileEntrypointCertifiedStrict (← Lean.getEnv) name with
    | .ok res =>
      if !res.lowerValid || res.heapBytes != 0 then throwError "{name}: {res.lowerValid} {res.heapBytes}"
      IO.println s!"[STRICT-CERT OK] {name}: insns={res.insnCount}"
    | .error err => throwError "{name} does not certify: {err}"

/-! ### What an epoch did, for every transaction -/

theorem safe (now : UInt64) : (startEpoch now).toUpdateN.Safe := by
  refine (startEpoch now).safe (tSpecs := fun _ => { writable := true, owner := .program, minSize := 32 })
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne) (fun _ => List.Mem.head _) (fun _ => rfl)
    (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => ?_)
  simp only [startEpoch, Writes.put, Writes.nil, HandlerContract.Contract.Fits, List.mem_cons, List.not_mem_nil,
    or_false]
  rintro f (rfl | rfl)
  · change 8 + 8 ≤ 32
    decide
  · change 16 + 8 ≤ 32
    decide

theorem bounded (now : UInt64) : (startEpoch now).toUpdateN.Bounded := by
  refine (startEpoch now).bounded (fun p hp => ?_) (fun x _ sat _ => ?_)
  · simp only [startEpoch, List.mem_singleton] at hp
    subst hp
    exact ⟨trivial, trivial⟩
  exact (sat _ (List.Mem.head _)).fits (off := 8) (w := 8) (by decide) (by decide)

private theorem sized : Handler.WellSized sendRewards := by
  refine ⟨by decide, fun _ _ _ => ?_, by decide, fun _ _ _ => ?_, fun _ _ _ => ?_, fun _ h => nomatch h⟩
  · change 9 ≤ 16
    decide
  all_goals
    simp only [sendRewards, BoundCpiSpecExt.unsigned]
    decide

/-- An address of another program: the runtime signs with the id of the running one. -/
def foreign : PdaCheck (Fin 5) := { authority with prog := .owner 2 }

/--
error: could not synthesize default value for parameter '_owned' using tactics
---
error: Tactic `rfl` failed: The left-hand side
  foreign.gate.seeds.prog
is not definitionally equal to the right-hand side
  Key.program

input : Ptr
⊢ foreign.gate.seeds.prog = Key.program
-/
#guard_msgs in
example (input : Ptr) : SolanaM Unit :=
  Handler.signedEntry foreign startEpoch sendRewards (input := input)

/-- A call that names seeds of its own, which nobody checked. -/
def ownSeeds : BoundCpiSpecExt (Fin 5) UInt64 Unit :=
  { sendRewards with signer := fun _ _ _ => some { tag := 0, bump := 1 } }

theorem ownSeeds_not_unsigned : ¬ ∀ a slot b, ownSeeds.signer a slot b = none := fun h => nomatch h 0 0 ()

variable {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} {calls : List CpiCall}

private theorem startEpochEntry_eq : startEpochEntry = fun input =>
    Handler.signedEntry authority startEpoch sendRewards (fun due _ _ => due != 0) (input := input) :=
  funext fun _ => DslEvent.verifiedBody_eq _ _

private theorem storedBumpEntry_eq : storedBumpEntry = fun input =>
    Handler.signedEntry (authority.storedBump 0 24) startEpoch sendRewards (fun due _ _ => due != 0)
      (input := input) :=
  funext fun _ => DslEvent.verifiedBody_eq _ _

/-- Account 1 was the pool's one address, and no call was signed for any other address. No call: nothing was due. -/
theorem epoch_did (bounds : AgaveTxBounds c ms sg ix) (ran : RanCalling startEpochEntry c ms sg ix pid c' calls) :
    ∃ (x : Query.Inputs (Fin 5)) (due : UInt64), Saw x c ms sg ix pid ∧ authority.matchesPda x = true ∧
      (startEpoch c.slot).read.eval x = .ok due ∧ (calls = [] ↔ due = 0) ∧
      ∀ made ∈ calls, ∀ key writable, made.hasAccount key writable true → key ∈ sg ∨ key = x.key 1 := by
  rw [startEpochEntry_eq] at ran
  obtain ⟨_, due, _, saw, checked, -, read, -, -, called, signs, -⟩ :=
    Handler.ran_signed startEpoch (safe _) (bounded _) sized bounds ran
  refine ⟨_, due, saw, checked, read, ?_, signs⟩
  by_cases none : due = 0
  · subst none
    exact ⟨fun _ => rfl, fun _ => called⟩
  · have some : (due != 0) = true := bne_iff_ne.mpr none
    simp only [some, ↓reduceIte, Handler.Called] at called
    obtain ⟨made, rfl, -⟩ := called
    exact ⟨fun empty => (List.cons_ne_nil _ _ empty).elim, fun zero => absurd zero none⟩

/-- The same with the stored bump. Account 1 is at a valid address of the pool, for the bump in the pool. -/
theorem stored_did (bounds : AgaveTxBounds c ms sg ix) (ran : RanCalling storedBumpEntry c ms sg ix pid c' calls) :
    ∃ x : Query.Inputs (Fin 5), Saw x c ms sg ix pid ∧ (x.acct 0).owner = x.pid ∧
      IsProgramAddress (authority.flatBytes x) (byteArrayRead (x.acct 0).data 24) x.pid (x.key 1) ∧
      ∀ made ∈ calls, ∀ key writable, made.hasAccount key writable true → key ∈ sg ∨ key = x.key 1 := by
  rw [storedBumpEntry_eq] at ran
  obtain ⟨_, _, _, saw, checked, -, -, -, -, -, signs, -⟩ :=
    Handler.ran_signed startEpoch (safe _) (bounded _) sized bounds ran
  obtain ⟨owner, address⟩ := authority.storedBump_says 0 24 checked
  exact ⟨_, saw, owner, address, signs⟩

/-! ### Not accepted -/

/-- A handler that writes over the number, a seed of the address, does not have `apart`: the call would sign with the
new number. -/
def renumber (now : UInt64) : VerifiedHandlerN 1 (Fin 5) 1 UInt64 Unit :=
  { startEpoch now with fields := fun _ _ _ _ => Writes.put 0 now Writes.nil }

theorem renumber_not_apart : ¬ ∀ i a slot b, authority.apartFrom ((renumber 0).targets i)
    (((renumber 0).fields i a slot b).words.map Prod.fst) = true :=
  fun apart => absurd (apart 0 0 0 ()) (by decide)

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.TransactionHandlerSignedTest."

end LeanSVM.Verify.TransactionHandlerSignedTest
