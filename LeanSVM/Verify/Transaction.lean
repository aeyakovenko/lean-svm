import LeanSVM.Verify.CpiPolicyNested
import LeanSVM.Verify.MessageLayer
import LeanSVM.Verify.EndAccepted

/-!
# Sequences of whole transactions (`lean-svm#185`)

The relation that promises about "any sequence of transactions" are stated with: `Transactions d c c' history`.
A transaction holds several instructions, of this program and of others, succeeds or fails as a whole, and
removes accounts with 0 lamports only at its end.
-/

set_option autoImplicit false

namespace LeanSVM.Verify

/-- `Step` taken any number of times, with the event of each step in order. -/
inductive ReachChain {S E : Type} (Step : S → E → S → Prop) : S → S → List E → Prop where
  | nil (s : S) : ReachChain Step s s []
  | cons {s0 s1 s2 : S} {ev : E} {rest : List E}
      (hStep : Step s0 ev s1) (hRest : ReachChain Step s1 s2 rest) :
      ReachChain Step s0 s2 (ev :: rest)

namespace ReachChain
variable {S E : Type} {Step : S → E → S → Prop}

theorem single {s0 s1 : S} {ev : E} (h : Step s0 ev s1) : ReachChain Step s0 s1 [ev] :=
  .cons h (.nil s1)

theorem trans {s0 s1 s2 : S} {tr1 tr2 : List E}
    (h1 : ReachChain Step s0 s1 tr1) (h2 : ReachChain Step s1 s2 tr2) :
    ReachChain Step s0 s2 (tr1 ++ tr2) := by
  induction h1 with
  | nil => exact h2
  | cons hs _ ih => exact .cons hs (ih h2)

/-- What every step keeps, the whole chain keeps. -/
theorem preserves {Inv : S → Prop} (hInv : ∀ s0 ev s1, Inv s0 → Step s0 ev s1 → Inv s1)
    {s0 sN : S} {tr : List E} (hR : ReachChain Step s0 sN tr) (h0 : Inv s0) : Inv sN := by
  induction hR with
  | nil => exact h0
  | cons hs _ ih => exact ih (hInv _ _ _ h0 hs)

end ReachChain

/-- The program a promise is about, and who can sign. Check the last four fields: the fewer keys can sign,
    the less a promise says, and an `isOffCurve` that holds of wallet keys stops every wallet from signing. Nothing here
    ties them to the seeds of an address: `Deployment.AgreesWithSeeds` (`PromiseSigner`) does. -/
structure Deployment where
  progId     : Pubkey
  entrypoint : Ptr → SolanaM Unit
  isOffCurve : IsOffCurvePda   -- addresses with no private key (program-derived addresses)
  isProgPda  : Pubkey → Prop   -- addresses that only `progId` can sign for
  userSigns  : Pubkey → Prop   -- wallet keys that may sign
  pdaSigns   : Pubkey → Prop   -- program-derived addresses that may sign a call into `progId`

/-- The usual case: anyone may sign, except for addresses that only the program can sign for. -/
def Deployment.anyone (progId : Pubkey) (entrypoint : Ptr → SolanaM Unit) (isOffCurve : IsOffCurvePda)
    (isProgPda : Pubkey → Prop) : Deployment :=
  { progId, entrypoint, isOffCurve, isProgPda, userSigns := fun _ => True, pdaSigns := fun k => ¬ isProgPda k }

/-- One entry of a history: one instruction, or one call made by an instruction.

    `calls` of an instruction of `progId` are the calls it made that the model let succeed, in order, with their
    contents as they were at the time of each call (`CpiCall`). Growth of an account by `realloc` is not shown. A
    failed instruction has no entry, since it changes nothing. Read them with `CpiCall.programIs`,
    `CpiCall.hasAccount` and `CpiCall.Is`. -/
inductive TxEntry where
  | ours (accounts : List TxAccMeta) (signers : List Pubkey) (data : ByteArray) (calls : List CpiCall)
  | other (programId : Pubkey)

/-- The call is to program `p`. -/
def _root_.LeanSVM.CpiCall.programIs (call : CpiCall) (p : Pubkey) : Prop :=
  call.program = pubkeyToBytes p

/-- The call passes `key` with these flags. A signer here that did not sign the transaction is an address that
    `progId` signed for. -/
def _root_.LeanSVM.CpiCall.hasAccount (call : CpiCall) (key : Pubkey) (writable signer : Bool) : Prop :=
  (pubkeyToBytes key, writable, signer) ∈ call.accounts

/-- What the call asked for: the program, every account as `(key, writable, signer)` in order, and the data. It says
    nothing about the contents of the accounts. -/
def _root_.LeanSVM.CpiCall.Is (call : CpiCall) (program : Pubkey) (accounts : List (Pubkey × Bool × Bool))
    (data : List UInt8) : Prop :=
  call.programIs program ∧ call.accounts = accounts.map (fun a => (pubkeyToBytes a.1, a.2)) ∧ call.data = data

/-- One entry that succeeds. Accounts with 0 lamports stay, with their data. The `bounds` (at most 255 accounts,
    sizes that fit the input region) are guaranteed by the runtime and exclude no real transaction.

    Assumed about another program `p`: what it changes obeys the Solana runtime rules (`AgaveExternalIxStep`:
    it keeps the data and owner of accounts it does not own and takes no lamports from them, and an account
    changes owner only zeroed), the SPL Token authority rule when `p` is SPL Token, and it cannot change
    the clock or rent that programs read by syscall. The data of a sysvar ACCOUNT, such as the Instructions
    account, may change between entries to anything, as an entry of its owner. Nothing ties it to the
    instructions that run (`InstructionsAccount`).

    Calls of `progId` into other programs are inside `ours`. What they may change is `CpiPolicyNested`, and
    `linked` and `returns` are arbitrary: which callees have their writes to the owner and data of other owners'
    accounts copied back (never SPL Token or System, `PinnedUnlinked`), and what each call returns. `call_keeps_bytes` and
    `call_keeps_lamports` say what a call leaves of the accounts of `progId`.

    A call tree is written as consecutive entries: an instruction of `p` that calls `q` and then `progId` is
    `p`'s changes, `q`'s, ours, `p`'s again, since Solana checks a program's changes at each call and at return.

    Not covered:
    * `progId` calling itself does not run its code again: such a call leaves the accounts of `progId`
      unconstrained, and may change anything the runtime lets `progId` change. A promise that needs records
      unchanged by a call has to show that the called program is not `progId`.
    * A called program that calls back into `progId`, which Solana refuses except for direct self-calls.
    * An upgrade of the program: `progId` always runs `entrypoint`.
    * SPL Token `FreezeAccount`: the token rule keeps an initialized account unfrozen.
    * The rent check at the end of a transaction is not applied, so some transactions that Solana rejects are
      steps here.
    * A call that the runtime accepts and the model refuses, so that no transaction with it is covered: an account
      info resizes an account that the caller hands to another owner in the same call; an account info that is not
      among the metas states a length more than 10240 bytes over the recorded one; the called program adds lamports
      to a program account passed writable. The DSL makes none of these calls (`lean-svm#267`).

    Also not covered (`lean-svm#197`):
    * Programs that make the same call twice with identical memory: here they get the same answer twice.
    * SPL Token transfers authorized by the members of a multisig.
    * Programs that use secp256k1 recovery: it always fails here.
    * Programs that read the rent-epoch bytes of a serialized account: they are 0 here. -/
inductive EntryStep (d : Deployment) : Chain → TxEntry → Chain → Prop where
  | ours {c accounts signers data calls cpi linked returns post}
      (policy : CpiPolicyNested d.progId cpi)
      (signed : ExtendedSignerOk d.isOffCurve d.userSigns d.pdaSigns signers)
      (bounds : AgaveTxBounds c accounts signers data)
      (unlinked : PinnedUnlinked linked)
      (ok : d.entrypoint ACC_MEM_LO { serializeTxWithCpi c accounts signers data d.progId cpi with
        linkedCalleeProgs := linked, cpiReturnDataHandler := returns } = .ok () post)
      (recorded : post.cpiCalls = calls)
      (accepted : EndAccepted c accounts signers d.progId post) :
      EntryStep d c (.ours accounts signers data calls) (commitIx c accounts signers post)
  | other {c c' p} (notOurs : p ≠ d.progId)
      (rules : AgaveExternalIxStep p d.isOffCurve d.isProgPda d.userSigns c c')
      (sameClock : c' = { c with accts := c'.accts, keysConsistent := c'.keysConsistent }) :
      EntryStep d c (.other p) c'

/-- One whole transaction (every entry succeeds, then accounts with 0 lamports are removed), or time passing.
    A failed transaction changes nothing except its fee and a durable nonce, so it is no step and does not
    appear in the history. Both changes, like the fee of a successful one, are changes to System accounts that an
    `other` entry allows. What is not covered is listed at `EntryStep`. -/
inductive TransactionStep (d : Deployment) : Chain → List TxEntry → Chain → Prop where
  | transaction {c mid entries} (run : ReachChain (EntryStep d) c mid entries) :
      TransactionStep d c entries (reapZeroLamportAccounts mid)
  | timePasses {c c'} (slot : c.slot.toNat ≤ c'.slot.toNat) (accts : c'.accts = c.accts) :
      TransactionStep d c [] c'

/-- Any sequence of transactions from `c` to `c'`. `history` lists the entries of each one. `EntryStep.ranCalling`
    leads from a step to the theorems about a `Handler`. -/
abbrev Transactions (d : Deployment) (c c' : Chain) (history : List (List TxEntry)) : Prop :=
  ReachChain (TransactionStep d) c c' history

/-! ### Proof rules -/

variable {d : Deployment}

private theorem entries_induct (Inv : List TxEntry → Chain → Prop)
    (entry : ∀ done c e c', Inv done c → EntryStep d c e c' → Inv (done ++ [e]) c')
    {c c' : Chain} {entries : List TxEntry} (run : ReachChain (EntryStep d) c c' entries)
    (done : List TxEntry) (start : Inv done c) : Inv (done ++ entries) c' := by
  induction run generalizing done with
  | nil => rwa [List.append_nil]
  | @cons _ _ _ e rest step _ ih =>
    have h := ih (done ++ [e]) (entry _ _ _ _ start step)
    rwa [List.append_assoc] at h

/-- Main rule. `Inv done c`: `done` lists the entries run so far, and `c` may be in the middle of a transaction,
    where accounts with 0 lamports still exist. -/
theorem Transactions.induct (Inv : List TxEntry → Chain → Prop)
    (entry : ∀ done c e c', Inv done c → EntryStep d c e c' → Inv (done ++ [e]) c')
    (removeEmpty : ∀ done c, Inv done c → Inv done (reapZeroLamportAccounts c))
    (time : ∀ done c c', c.slot.toNat ≤ c'.slot.toNat → c'.accts = c.accts → Inv done c → Inv done c')
    {c c' : Chain} {history : List (List TxEntry)} (run : Transactions d c c' history)
    (start : Inv [] c) : Inv history.flatten c' := by
  have go : ∀ {c c' history}, Transactions d c c' history → ∀ done, Inv done c →
      Inv (done ++ history.flatten) c' := by
    intro c c' history run
    induction run with
    | nil =>
      intro done h
      simpa using h
    | cons step _ ih =>
      intro done h
      cases step with
      | transaction tx =>
        rw [List.flatten_cons, ← List.append_assoc]
        exact ih _ (removeEmpty _ _ (entries_induct Inv entry tx done h))
      | timePasses slot accts =>
        rw [List.flatten_cons, List.nil_append]
        exact ih done (time _ _ _ slot accts h)
  simpa using go run [] start

/-- Rule for facts that hold only between transactions (`Between`), using `Within` during one. -/
theorem Transactions.preserves (Between Within : Chain → Prop)
    (enter : ∀ c, Between c → Within c)
    (entry : ∀ c e c', Within c → EntryStep d c e c' → Within c')
    (finish : ∀ c, Within c → Between (reapZeroLamportAccounts c))
    (time : ∀ c c', c.slot.toNat ≤ c'.slot.toNat → c'.accts = c.accts → Between c → Between c')
    {c c' : Chain} {history : List (List TxEntry)} (run : Transactions d c c' history)
    (start : Between c) : Between c' := by
  refine ReachChain.preserves (Inv := Between) (fun s _ s' h step => ?_) run start
  cases step with
  | transaction tx =>
    exact finish _ (ReachChain.preserves (Inv := Within) (fun _ _ _ hw hs => entry _ _ _ hw hs) tx (enter _ h))
  | timePasses slot accts => exact time _ _ slot accts h

/-- A run of entries can be cut anywhere, for instance right after one instruction of a transaction. -/
theorem EntryStep.split (first rest : List TxEntry) {c c' : Chain}
    (run : ReachChain (EntryStep d) c c' (first ++ rest)) :
    ∃ mid, ReachChain (EntryStep d) c mid first ∧ ReachChain (EntryStep d) mid c' rest := by
  induction first generalizing c with
  | nil => exact ⟨c, .nil c, run⟩
  | cons e first ih =>
    cases run with
    | cons step run =>
      obtain ⟨mid, head, tail⟩ := ih run
      exact ⟨mid, .cons step head, tail⟩

/-- Rule starting inside a transaction: `c` may be followed by more entries `rest` of the same transaction,
    then the removal of empty accounts, then any transactions. -/
theorem Transactions.fromInside (Inv : Chain → Prop)
    (entry : ∀ c e c', Inv c → EntryStep d c e c' → Inv c')
    (removeEmpty : ∀ c, Inv c → Inv (reapZeroLamportAccounts c))
    (time : ∀ c c', c.slot.toNat ≤ c'.slot.toNat → c'.accts = c.accts → Inv c → Inv c')
    {c mid c' : Chain} {entries : List TxEntry} {history : List (List TxEntry)}
    (rest : ReachChain (EntryStep d) c mid entries)
    (later : Transactions d (reapZeroLamportAccounts mid) c' history) (start : Inv c) : Inv c' :=
  Transactions.preserves Inv Inv (fun _ h => h) entry removeEmpty time later
    (removeEmpty _ (ReachChain.preserves (Inv := Inv) (fun _ _ _ h step => entry _ _ _ h step) rest start))

/-- Between transactions no account has 0 lamports. -/
theorem Transactions.live {c c' : Chain} {history : List (List TxEntry)}
    (run : Transactions d c c' history) (start : LiveChain c) : LiveChain c' :=
  run.preserves LiveChain (fun _ => True) (fun _ _ => trivial) (fun _ _ _ _ _ => trivial)
    (fun c _ => reapZeroLamportAccounts_live c)
    (fun _ _ _ accts h k a ha => h k a (accts ▸ ha)) start

end LeanSVM.Verify
