import LeanSVM.Verify.DslPdaAlso
import LeanSVM.Verify.TransactionHandlerSigned
import LeanSVM.Verify.SignedClosesForm
import LeanSVM.Verify.ChecksInside
import LeanSVM.Verify.DslAuto
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Svm.WitnessKit
import LeanSVM.Compiler.CertifyDriver

/-!
A market that pays traders out of its vault (`lean-svm#301`). The vault belongs to an address of the program, which
signs the transfer. That address has the market as its seed, and every position names its market. So the market must be
checked too: it is the one market of its mint.
1. `payOutEntry` passes the strict certificate gate with 0 heap. With the two checks swapped, and with the close of the
   position behind the call, it does too.
2. `payOut_did`: what a successful payment did, for every transaction.
3. The entry point on concrete transactions: the right two addresses pass. A wrong first one, a wrong second one, the
   two swapped and the same one twice are refused. With one check, the wrong second one passes.
What the compiled program does with a real token account: `svm-runner/tests/two_addresses.rs`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslPdaAlsoTest
open LeanSVM LeanSVM.Verify ConstructiveChainAuto TxForward TxCommitFrame
open LeanSVM.Verify.Query LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslPdaExt
open LeanSVM.Verify.CallRecord LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.DslGenericEntry LeanSVM.Svm.WitnessKit

/-! ### 1. The program

Accounts: 0 the position, 1 the address that signs, 2 the market, 3 the vault, 4 the token account of the trader, 5 the
mint of the market, 6 the token program. Position: the market at 0, the token account of the trader at 32, the amount
due at 64. -/

/-- Account 1 signs for the vault of the market (account 2): seeds "vult" and the market's key. -/
def authority : PdaCheck (Fin 7) where
  tag     := 0x746c7576
  seed1   := .account 2
  account := 1

/-- Account 2 is the one market of the mint (account 5): seeds "mrkt" and the mint's key. -/
def market : PdaCheck (Fin 7) where
  tag     := 0x746b726d
  seed1   := .account 5
  account := 2

/-- The amount due, from the vault to the trader, signed for account 1. -/
def sendDue : BoundCpiSpecExt (Fin 7) UInt64 Unit :=
  .unsigned (.const splTokenProgId) 6 256 16
    (fun due _ _ => IxBytes.u8 3 (IxBytes.u64 due IxBytes.nil))
    (fun _ _ _ => BoundEntries.cons 3 true false (BoundEntries.cons 4 true false
      (BoundEntries.cons 1 false true BoundEntries.nil)))

/-- Anyone may ask. The position names the market and the token account that gets the tokens. -/
@[inline] def payOut (_now : UInt64) : VerifiedHandlerN 1 (Fin 7) 1 UInt64 Unit where
  targets := fun _ => 0
  specs := [(0, { writable := true, owner := .program, minSize := 72 })]
  errAlias := Err.invalidAccountData
  read := do
    Query.check (← Query.same (.field 0 0) (.account 2)) Err.invalidAccountData
    Query.check (← Query.same (.field 0 32) (.account 4)) Err.invalidAccountData
    word 0 64
  compute := fun _ _ => Pure.pure ()
  fields := fun _ _ _ _ => Writes.put 64 0 Writes.nil
  event := fun due slot _ => ⟨1, due, slot, 0, 0⟩

def payOutEntry (input : Ptr) : SolanaM Unit :=
  unroll_entry (Handler.signedEntry (authority.also market) payOut sendDue (fun due _ _ => due != 0) (input := input))

/-- The checks swapped: the same two addresses, and now the market signs. -/
def marketSignsEntry (input : Ptr) : SolanaM Unit :=
  unroll_entry (Handler.signedEntry (market.also authority) payOut sendDue (fun due _ _ => due != 0) (input := input))

/-- The last payment: the position is closed into account 4 after the call. -/
def lastPayOutEntry (input : Ptr) : SolanaM Unit :=
  unroll_entry (Handler.signedClosesEntry (authority.also market) payOut 0 4 sendDue (fun due _ _ => due != 0)
    (input := input))

#eval show Lean.Elab.Command.CommandElabM Unit from do
  for name in [``payOutEntry, ``marketSignsEntry, ``lastPayOutEntry] do
    match LeanSVM.Compiler.compileEntrypointCertifiedStrict (← Lean.getEnv) name with
    | .ok res =>
      if !res.lowerValid || res.heapBytes != 0 then throwError "{name}: {res.lowerValid} {res.heapBytes}"
      IO.println s!"[STRICT-CERT OK] {name}: insns={res.insnCount} stack={res.stackBytes}"
    | .error err => throwError "{name} does not certify: {err}"

/-- The first check signs. -/
example : (authority.also market).key = .account 1 ∧ (market.also authority).key = .account 2 := ⟨rfl, rfl⟩

/-! Two checks of one account, and two errors. -/

/--
error: could not synthesize default value for parameter '_apart' using tactics
-/
#guard_msgs (substring := true) in
example : PdaGate (Fin 7) := market.also { authority with account := 2 }

/--
error: could not synthesize default value for parameter '_err' using tactics
-/
#guard_msgs (substring := true) in
example : PdaGate (Fin 7) := authority.also { market with err := 7 }

/-! ### 2. What a payment did, for every transaction -/

theorem safe (now : UInt64) : (payOut now).toUpdateN.Safe := by
  dsl_safe payOut now

theorem bounded (now : UInt64) : (payOut now).toUpdateN.Bounded := by
  dsl_bounded payOut now

/-- The checks of the handler read inside the accounts. -/
theorem inside : ChecksInside fun input =>
    Handler.signedEntry (authority.also market) payOut sendDue (fun due _ _ => due != 0) (input := input) :=
  .signed (authority.also market) _ _ rfl fun _ now => bounded now

private theorem sized : Handler.WellSized sendDue := by
  refine ⟨by decide, fun _ _ _ => ?_, by decide, fun _ _ _ => ?_, fun _ _ _ => ?_, fun _ h => nomatch h⟩
  · change 9 ≤ 16
    decide
  all_goals
    simp only [sendDue, BoundCpiSpecExt.unsigned]
    decide

variable {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} {calls : List CpiCall}

private theorem payOutEntry_eq : payOutEntry = fun input =>
    Handler.signedEntry (authority.also market) payOut sendDue (fun due _ _ => due != 0) (input := input) :=
  funext fun _ => DslEvent.verifiedBody_eq _ _

/-- Account 1 was the one address of the market, and account 2 the one market of its mint. No call was signed for any
address but account 1. -/
theorem payOut_did (bounds : AgaveTxBounds c ms sg ix) (ran : RanCalling payOutEntry c ms sg ix pid c' calls) :
    ∃ x : Query.Inputs (Fin 7), Saw x c ms sg ix pid ∧
      authority.canonical x = some (pubkeyToBytes (x.key 1), authority.bump x) ∧
      market.canonical x = some (pubkeyToBytes (x.key 2), market.bump x) ∧
      ∀ made ∈ calls, ∀ key writable, made.hasAccount key writable true → key ∈ sg ∨ key = x.key 1 := by
  rw [payOutEntry_eq] at ran
  obtain ⟨_, _, _, saw, checked, -, -, -, -, -, signs, -⟩ :=
    Handler.ran_signed payOut (safe _) (bounded _) sized bounds ran
  obtain ⟨first, second⟩ := authority.also_says market _ _ checked
  exact ⟨_, saw, first, second, signs⟩

/-! ### 3. Concrete transactions: the kernel runs the entry point, with its two searches

Nothing is due, so there is no call. -/

private def key (n : UInt64) : Pubkey := ⟨n, 0x1112131415161718, 0x2122232425262728, 0x3132333435363738⟩

private def progId : Pubkey := key 1
private def position : Pubkey := key 2
private def vault : Pubkey := key 3
private def trader : Pubkey := key 4
private def mint : Pubkey := key 5

/-- The address that the search finds for a tag and a key. -/
private def found (tag : UInt32) (seed : Pubkey) : Pubkey :=
  let seeds := u32ToLeBytes tag ++ pubkeyToBytes seed
  createProgramAddress (seeds ++ [((tryFindPda seeds (pubkeyToBytes progId)).map Prod.snd).getD 0]) progId

private def theMarket : Pubkey := found 0x746b726d mint
private def theAuthority : Pubkey := found 0x746c7576 theMarket

/-- A market of another mint, and the address that signs for it. -/
private def otherMarket : Pubkey := found 0x746b726d (key 6)
private def otherAuthority : Pubkey := found 0x746c7576 otherMarket

private def chain (names : Pubkey) : Chain :=
  mkChain [(position, ⟨position, progId, 1000,
    ByteArray.mk (pubkeyToBytes names ++ pubkeyToBytes trader ++ u64ToLeBytes 0).toArray, false⟩)]

/-- The result of a payment with `first` as the address that signs and `second` as the market. The position names
`second`. -/
private def paid (first second : Pubkey) (entry : Ptr → SolanaM Unit := payOutEntry) : Except UInt64 Unit :=
  match entry ACC_MEM_LO (serializeTx (chain second)
      [⟨position, true⟩, ⟨first, false⟩, ⟨second, false⟩, ⟨vault, false⟩, ⟨trader, false⟩, ⟨mint, false⟩,
       ⟨splTokenProgId, false⟩] [] ⟨#[0]⟩ progId) with
  | .ok _ _ => .ok ()
  | .err e _ => .error e

deriving instance DecidableEq for Except

theorem right_accepted : paid theAuthority theMarket = .ok () := by decide +kernel

theorem wrong_first_refused : paid otherAuthority theMarket = .error Err.invalidSeeds := by decide +kernel

/-- The market of another mint, with the address that signs for it. -/
theorem wrong_second_refused : paid otherAuthority otherMarket = .error Err.invalidSeeds := by decide +kernel

/-- With the first check alone, the handler takes that market. -/
theorem one_check_accepts : paid otherAuthority otherMarket (fun input =>
    Handler.signedEntry authority payOut sendDue (fun due _ _ => due != 0) (input := input)) = .ok () := by
  decide +kernel

theorem swapped_refused : paid theMarket theAuthority = .error Err.invalidSeeds := by decide +kernel

theorem same_twice_refused : paid theMarket theMarket = .error Err.invalidAccountData := by decide +kernel

end LeanSVM.Verify.DslPdaAlsoTest

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslPdaAlsoTest."
