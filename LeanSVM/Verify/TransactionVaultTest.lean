import LeanSVM.Verify.DslAuto
import LeanSVM.Verify.TransactionKept
import LeanSVM.Verify.TransactionDsl

/-!
A vault, and the promise that the program signs in the name of the vault's address for nobody but the owner
(`lean-svm#196`). The vault is an SPL Token account whose owner field is that address, so whatever the program does
with it (a transfer, an approval, a new authority) is a call signed in that name. `deposit` pays in with the
payer's signature, `withdraw` pays out. `TransactionVaultRunTest` runs it, and shows that a variant whose `deposit`
signs with the vault's address breaks the promise.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.TransactionVaultTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.CheckedDispatch

def programId : Pubkey := ⟨1, 0, 0, 0⟩
def owner : Pubkey := ⟨3, 0, 0, 0⟩

def cell : AccountSpec (Fin 7) := { writable := true, owner := .program, minSize := 8 }

/-- The token transfer of the amount in the instruction, from account 2 to account 3, in the name of account 4. -/
def transfer : BoundCpiSpecExt (Fin 7) UInt64 Unit :=
  .unsigned (.const splTokenProgId) 5 256 16
    (fun amount _ _ => IxBytes.u8 3 (IxBytes.u64 amount IxBytes.nil))
    (fun _ _ _ => BoundEntries.cons 2 true false (BoundEntries.cons 3 true false
      (BoundEntries.cons 4 false true BoundEntries.nil)))

/-- Anyone pays in, from a token account that they sign for. -/
def deposit : VerifiedCpiHandler2 (Fin 7) 9 UInt64 Unit where
  first    := 0
  second   := 1
  specs    := [(0, cell), (1, cell), (2, {}), (3, {}), (4, { signer := true })]
  distinct := [(0, 1)]
  read     := Query.arg 1
  compute  := fun _ _ => Pure.pure ()
  fields₁  := fun _ _ _ => Writes.nil
  fields₂  := fun _ _ _ => Writes.nil
  after    := fun a s r p => transfer.toAfter a s r p >>= fun _ => Pure.pure ()

/-- The owner takes out: the same transfer, signed with the vault's address. 253 is the canonical bump of these
    seeds ("vult" under `programId`: 255 and 254 give points on the curve). A real program uses the checked signer
    (`lean-svm#137`) once it lands, not a constant. -/
def payOut : BoundCpiSpecExt (Fin 7) UInt64 Unit :=
  .signed (.const splTokenProgId) 5 256 16
    (fun amount _ _ => IxBytes.u8 3 (IxBytes.u64 amount IxBytes.nil))
    (fun _ _ _ => BoundEntries.cons 2 true false (BoundEntries.cons 3 true false
      (BoundEntries.cons 4 false true BoundEntries.nil)))
    (fun _ _ _ => { tag := 0x746c7576, bump := 253 })

def withdraw : VerifiedCpiHandler2 (Fin 7) 9 UInt64 Unit where
  first    := 0
  second   := 1
  specs    := [(0, cell), (1, cell), (2, {}), (3, {}), (6, { signer := true })]
  distinct := [(0, 1)]
  read     := do
    let who ← DslPubkeyQuery.readKey 6
    Query.check (who == owner) 1
    Query.arg 1
  compute  := fun _ _ => Pure.pure ()
  fields₁  := fun _ _ _ => Writes.nil
  fields₂  := fun _ _ _ => Writes.nil
  after    := fun a s r p => payOut.toAfter a s r p >>= fun _ => Pure.pure ()

def depositEntry (input : Ptr) : SolanaM Unit :=
  unroll_entry [transfer, BoundCpiSpecExt.unsigned, BoundCpiSpecExt.toAfter, invokeBoundExt,
    requireProgTarget, keyPtrExt, IxBytes.u8, IxBytes.u64, IxBytes.nil, BoundEntries.cons, BoundEntries.nil,
    PdaSpecN.withOpt]
    (deposit.entry getClockSlot Err.invalidAccountData input)
def withdrawEntry (input : Ptr) : SolanaM Unit :=
  unroll_entry [payOut, BoundCpiSpecExt.signed, PdaSpecN.write, BoundCpiSpecExt.toAfter, invokeBoundExt,
    requireProgTarget, keyPtrExt, IxBytes.u8, IxBytes.u64, IxBytes.nil, BoundEntries.cons, BoundEntries.nil,
    PdaSpecN.withOpt]
    (withdraw.entry getClockSlot Err.invalidAccountData input)

def rows : OpcodeRows := [(0, depositEntry), (1, withdrawEntry)]

def entry (input : Ptr) : SolanaM Unit := unroll_entry (dispatchRows rows Err.invalidInstructionData input)

/-- Anyone may sign, but not in the name of `authority`, the owner of the vault's token account: it is an address
    without a private key. -/
def deployment (authority : Pubkey) : Deployment :=
  { progId := programId, entrypoint := entry, isOffCurve := fun k => k = authority, isProgPda := fun k => k = authority,
    userSigns := fun k => k ≠ authority, pdaSigns := fun k => k ≠ authority }

/-! ### The promise -/

/-- Every call that the program makes in the name of the vault's address is made by a `withdraw` that the owner
    signed. A history lists the calls of each instruction that succeeded. ASSUMED: no transaction is signed as
    `authority` (`deployment`), which is what it means for an address to have no private key. Nothing is assumed
    about any account. This speaks of the calls the program signs for, not of the token balance. Tokens leave a
    token account only by a call signed by its owner or by a delegate that the owner approved. So this promise
    protects a vault that had no delegate and no other close authority at the start. -/
def SignsOnlyForOwner : Prop :=
  ∀ (authority : Pubkey) (c c' : Chain) (history : List (List TxEntry)),
  Transactions (deployment authority) c c' history →
  ∀ (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (calls : List CpiCall),
    .ours ms sg ix calls ∈ history.flatten → ∀ call ∈ calls, ∀ writable, call.hasAccount authority writable true →
      byteArrayRead ix 0 = 1 ∧ owner ∈ sg

/-! ### The proof -/

private theorem entry_eq : entry = dispatchRows rows Err.invalidInstructionData :=
  funext fun _ => DslEvent.verifiedBody_eq _ _

private theorem depositEntry_eq : depositEntry = deposit.entry getClockSlot :=
  funext fun _ => DslEvent.verifiedBody_eq _ _

private theorem withdrawEntry_eq : withdrawEntry = withdraw.entry getClockSlot :=
  funext fun _ => DslEvent.verifiedBody_eq _ _

private theorem deposit_safe : deposit.toCpiUpdate2.Safe := by dsl_safe deposit
private theorem deposit_bounded : deposit.toCpiUpdate2.Bounded := by dsl_bounded deposit
private theorem withdraw_safe : withdraw.toCpiUpdate2.Safe := by dsl_safe withdraw
private theorem withdraw_bounded : withdraw.toCpiUpdate2.Bounded := by dsl_bounded withdraw

private theorem deposit_after (a : UInt64) (slot : UInt64) (r : Unit) (p : Cursor (Fin 7)) :
    deposit.after a slot r p = transfer.toAfter a slot r p >>= fun _ => Pure.pure () := rfl

private theorem withdraw_after (a : UInt64) (slot : UInt64) (r : Unit) (p : Cursor (Fin 7)) :
    withdraw.after a slot r p = payOut.toAfter a slot r p >>= fun _ => Pure.pure () := rfl

/-- The scratch space of a call fits below the clock. -/
private theorem room (signer : Nat) (small : signer ≤ 56) :
    STACK_MEM_LO.toNat + 16 + signer + 256 ≤ (STACK_MEM_HI - 40).toNat := by
  have : STACK_MEM_LO.toNat + 16 + 56 + 256 ≤ (STACK_MEM_HI - 40).toNat := by decide
  omega

/-- The one call of an instruction does not pass the authority as a signer unless the instruction is the owner's
    `withdraw`. -/
private theorem each {authority : Pubkey} {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {calls : List CpiCall}
    (step : EntryStep (deployment authority) c (.ours ms sg ix calls) c') (call : CpiCall) (made : call ∈ calls)
    (writable : Bool)
    (signs : call.hasAccount authority writable true) : byteArrayRead ix 0 = 1 ∧ owner ∈ sg := by
  cases step with
  | ours _ signed bounds _ run recorded =>
    have outside : authority ∉ sg := fun member => by
      rcases signed _ member with ⟨no, -⟩ | ⟨no, -⟩
      all_goals exact no rfl
    rw [show (deployment authority).entrypoint = entry from rfl, entry_eq] at run
    obtain ⟨_, handler, member, done⟩ := dispatchRows_row bounds (by exact rfl) run
    simp only [rows, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at member
    subst recorded
    rcases member with ⟨_, rfl⟩ | ⟨tag, rfl⟩
    · rw [depositEntry_eq] at done
      obtain ⟨count, amount, r, one, sat, read, computed, only, is⟩ :=
        VerifiedCpiHandler.VerifiedCpiHandler2.call_of_entry deposit (spec := transfer)
          (rest := fun _ _ _ => Pure.pure ()) deposit_after (fun _ _ _ => CallRecord.KeepsCalls.pure ())
          deposit_bounded deposit_safe rfl (fun _ _ _ => Nat.le_of_ble_eq_true rfl) rfl
          (fun _ _ _ => Nat.le_of_ble_eq_true rfl) (fun _ _ _ => room 0 (by decide)) _ bounds done
      rw [only, List.mem_singleton] at made
      subst made
      have listed := signs
      unfold CpiCall.hasAccount at listed
      rw [is.2.1] at listed
      simp only [transfer, BoundCpiSpecExt.unsigned, BoundEntries.cons, BoundEntries.nil, List.map_cons,
        List.map_nil, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false, Bool.true_eq_false,
        Bool.false_eq_true, and_false, false_or] at listed
      obtain ⟨same, -⟩ := listed
      have held := (sat (4, { signer := true }) (by simp [deposit])).signer rfl
      change decide ((inputs c ms sg ix (deployment authority).progId (prefixIndex 7 count)).key 4 ∈ sg) = true at held
      rw [← pubkeyToBytes_injective same] at held
      exact absurd (of_decide_eq_true held) outside
    · rw [withdrawEntry_eq] at done
      obtain ⟨count, amount, r, one, sat, read, -, -, -⟩ :=
        VerifiedCpiHandler.VerifiedCpiHandler2.call_of_entry withdraw (spec := payOut)
          (rest := fun _ _ _ => Pure.pure ()) withdraw_after (fun _ _ _ => CallRecord.KeepsCalls.pure ())
          withdraw_bounded withdraw_safe rfl (fun _ _ _ => Nat.le_of_ble_eq_true rfl) rfl
          (fun _ _ _ => Nat.le_of_ble_eq_true rfl) (fun _ _ _ => room 56 (by decide)) _ bounds done
      refine ⟨tag, ?_⟩
      have held := (sat (6, { signer := true }) (by simp [withdraw])).signer rfl
      change decide ((inputs c ms sg ix (deployment authority).progId (prefixIndex 7 count)).key 6 ∈ sg) = true at held
      dsl_unpack withdraw at read
      exact read.1 ▸ of_decide_eq_true held

theorem signsOnlyForOwner : SignsOnlyForOwner := by
  intro authority c c' history run ms sg ix calls member call made writable signs
  have all : ∀ e ∈ history.flatten, ∀ ms sg ix calls, e = .ours ms sg ix calls →
      ∃ a b, EntryStep (deployment authority) a (.ours ms sg ix calls) b := by
    refine Transactions.induct (fun done _ => ∀ e ∈ done, ∀ ms sg ix calls, e = .ours ms sg ix calls →
      ∃ a b, EntryStep (deployment authority) a (.ours ms sg ix calls) b) ?_ (fun _ _ h => h) (fun _ _ _ _ _ h => h) run
      (fun _ none => nomatch none)
    intro done a e b old step found listed ms sg ix calls is
    rcases List.mem_append.mp listed with listed | listed
    · exact old found listed ms sg ix calls is
    · obtain rfl := List.mem_singleton.mp listed
      subst is
      exact ⟨a, b, step⟩
  obtain ⟨a, b, step⟩ := all _ member ms sg ix calls rfl
  exact each step call made writable signs

#eval show Lean.Elab.Command.CommandElabM Unit from do
  match LeanSVM.Compiler.compileEntrypointCertifiedStrict (← Lean.getEnv) ``entry with
  | .ok res =>
    if !res.lowerValid || res.heapBytes != 0 then
      throwError "entry: valid={res.lowerValid} heap={res.heapBytes}"
  | .error err => throwError "compileEntrypointCertifiedStrict failed: {err}"

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.TransactionVaultTest."

end LeanSVM.Verify.TransactionVaultTest
