import LeanSVM.Verify.CalleeDeployed
import LeanSVM.Verify.TransactionHandlerCall

/-!
# A call to a program that would succeed does succeed (lean-svm#235)

`Deployed` says what a successful call means. `AnswersIfRuns` is the other direction: it is assumed, and with it
`Accepts` follows from a proof that the program's entrypoint succeeds (`Runs`).
-/

set_option autoImplicit false

namespace LeanSVM.Verify

/-- What Solana lets `program` itself do to an account that it was passed: a read-only account stays as it is, of an
account of another program it changes neither the data nor the owner and takes no lamports, and an account that changes
its owner holds only zeros. -/
def OwnChange (program : Pubkey) (writable : Bool) (old new : CpiAccountSnapshot) : Prop :=
  (writable = false → new = old) ∧
  (old.owner ≠ pubkeyToBytes program → new.owner = old.owner ∧ new.data = old.data ∧ old.lamports ≤ new.lamports) ∧
  (new.owner ≠ old.owner → ∀ b ∈ new.data, b = 0)

/-- The account `key` from `now` to `last`, where `calls` are the calls in between: each change that `program` made
itself, before a call that was given the account or after the last one, is an `OwnChange`. What a call did to it
(`sent` to `returned`) is the business of the called program. -/
def OwnChanges (program : Pubkey) (writable : Bool) (key : List UInt8) :
    CpiAccountSnapshot → List CpiCall → CpiAccountSnapshot → Prop
  | now, [], last => OwnChange program writable now last
  | now, call :: rest, last =>
    match call.sent.find? (·.key == key), call.returned.find? (·.key == key) with
    | some sent, some returned =>
      OwnChange program writable now sent ∧ OwnChanges program writable key returned rest last
    | _, _ => OwnChanges program writable key now rest last

/-- `entry`, run as one instruction of `program` on the chain `c` with these accounts and this data, succeeds, whatever
the programs that it calls do within the rules of a step, and Solana accepts what it did: what the program did
itself is an `OwnChange` of each account (`OwnChanges`), the lamports add up to what they were, no account changes
its length, and it does not itself call `caller`. That is enough: a failed call ends the run, and the run has to
succeed for every `inner` within the rules, also for one that fails every call that the rules do not describe. So a
successful run makes only the described calls, to the System program and SPL Token, and those call nobody. The keys
are distinct, and signers and writable accounts are exactly those that `accounts` flags. -/
def Runs (caller program : Pubkey) (entry : Ptr → SolanaM Unit) (data : List UInt8)
    (accounts : List (Pubkey × Bool × Bool)) (c : Chain) : Prop :=
  ∃ signers ix, ix.data.toList = data ∧ (∀ k, k ∈ signers ↔ ∃ w, (k, w, true) ∈ accounts) ∧
    (accounts.map (·.1)).Nodup ∧ AgaveTxBounds c (metasOf accounts) signers ix ∧
    ∀ inner linked returns, CpiPolicyNested program inner → PinnedUnlinked linked →
      ∃ post, entry ACC_MEM_LO { serializeTxWithCpi c (metasOf accounts) signers ix program inner with
          linkedCalleeProgs := linked, cpiReturnDataHandler := returns } = .ok () post ∧
        -- every account as the run left it, also the read-only ones, which `commitIx` would not read back
        let last := commitIx c ((metasOf accounts).map ({ · with isWritable := true })) signers post
        let old := fun k => CpiAccountSnapshot.of (c.acctOrEmpty k)
        let new := fun k => CpiAccountSnapshot.of (last.acctOrEmpty k)
        (∀ a ∈ accounts, OwnChanges program a.2.1 (pubkeyToBytes a.1) (old a.1) post.cpiCalls (new a.1) ∧
          (new a.1).data.length = (old a.1).data.length) ∧
        (accounts.map fun a => (new a.1).lamports.toNat).sum =
          (accounts.map fun a => (old a.1).lamports.toNat).sum ∧
        ∀ call ∈ post.cpiCalls, call.program ≠ pubkeyToBytes caller

/-- ASSUMED about Solana and about what is deployed: if `program` runs `entry` and one instruction of it on the accounts
as they are at the call would succeed (`Runs`), then the call of `caller` that `cpi` stands for succeeds too, within
the limits that `Accepts` names.

Why nothing else can refuse the call:
* a caller that asks for a writable account or a signer that it does not have is refused by the runtime before `cpi` is
  asked (`cpiPrivilegesValid`), so `Accepts` never speaks of such a call;
* Solana refuses a call of a program that is already running, except a program calling itself. So `program ≠ caller`,
  and by `Runs` the called program does not call `caller`. Taken for granted: `caller` was not itself called by
  `program`;
* the model has no compute budget, and `Runs` does not count the depth of calls. Taken for granted: the budget that is
  left suffices for the called program, and the depth of calls allows the call and the calls that it makes. -/
def AnswersIfRuns (cpi : VerifyCpiHandler) (caller program : Pubkey) (entry : Ptr → SolanaM Unit) (data : List UInt8)
    (accounts : List (Pubkey × Bool × Bool)) (c : Chain) : Prop :=
  program ≠ caller → Runs caller program entry data accounts c → Accepts cpi program data accounts c

namespace CalleeAnswers

/-- The same transaction with every account passed writable. -/
abbrev opened (ms : List TxAccMeta) : List TxAccMeta := ms.map ({ · with isWritable := true })

theorem offsets_of_opened {c : Chain} {sg : List Pubkey} (all all' : List TxAccMeta) :
    ∀ (rest : List TxAccMeta) (seen : List Pubkey) (k : Nat),
    accOffsetNat (txAccSpecsAux c all' sg seen (opened rest)) k = accOffsetNat (txAccSpecsAux c all sg seen rest) k
  | [], _, _ => rfl
  | _ :: _, _, 0 => rfl
  | m :: rest, seen, k + 1 => by
    have later := offsets_of_opened (c := c) (sg := sg) all all' rest (m.key :: seen) k
    simp only [opened, List.map_cons, txAccSpecsAux, accOffsetNat] at later ⊢
    rw [later]
    congr 1
    cases findKeyIdx m.key seen.reverse with
    | some _ => rfl
    | none => rfl

theorem ownChange_refl (program : Pubkey) (writable : Bool) (a : CpiAccountSnapshot) :
    OwnChange program writable a a :=
  ⟨fun _ => rfl, fun _ => ⟨rfl, rfl, UInt64.le_refl _⟩, fun changed => absurd rfl changed⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CalleeAnswers."

end CalleeAnswers

end LeanSVM.Verify
