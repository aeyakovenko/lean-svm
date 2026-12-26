import LeanSVM.Verify.Transaction

/-!
# Words for promises about one instruction (`lean-svm#192`)

Definitions only. `svm_call` (`PromiseSyntax`) gives them names from an `accounts` declaration.

## One attempted call

`Attempt entry op n` is any chain, program id, signers and data whose first byte is `op`, any list of at least `n`
accounts, which may repeat, and any behaviour of called programs that the Solana rules allow (the same as
`EntryStep.ours`).

Not covered, here and nowhere repeated: a call that another program makes into this one, and what the other
instructions of the same transaction do, before or after.

## After the call: two chains

A refused call changes nothing: the Solana runtime does this and the model builds it in (`d.after = d.c`). No program
is proved to do it, and a promise need not say it.

Solana removes an account without lamports when the transaction ends, not before. So there are two chains.

* `d.committed`: right after the instruction, accounts without lamports still there. A later instruction of the same
  transaction starts here, and can put lamports back. Use it for what a program must have done before that: that a
  record is closed (`Closed`), and that other accounts are unchanged (`OnlyChanges`).
* `d.after`: the same without the accounts that the call changed and left without lamports, as the transaction leaves
  them if nothing else touches them. Use it for what a record says (`.after`, `OnlyDataChanges`), so that a promise
  cannot be true of data that disappears.
-/

set_option autoImplicit false

namespace LeanSVM.Verify
open LeanSVM

/-- Two accounts hold the same. -/
def SameAcct (a b : ChainAcct) : Prop :=
  a.key = b.key ∧ a.owner = b.owner ∧ a.lamports = b.lamports ∧ a.data = b.data ∧ a.executable = b.executable

instance (a b : ChainAcct) : Decidable (SameAcct a b) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

/-- One attempted call of the program `entry` whose data starts with `op`, with at least `n` accounts. -/
structure Attempt (entry : Ptr → SolanaM Unit) (op : UInt8) (n : Nat) where
  c : Chain
  pid : Pubkey
  sg : List Pubkey
  ix : ByteArray
  metas : List TxAccMeta
  /-- What the called programs do, which of them have their writes copied back, and what they return. -/
  cpi : VerifyCpiHandler
  linked : List (List UInt8)
  returns : (UInt64 → UInt8) → CpiInvocation → Option (List UInt8 × List UInt8)
  enough : n ≤ metas.length
  /-- The size limits of Solana. -/
  fits : AgaveTxBounds c metas sg ix
  opcode : 0 < ix.size ∧ byteArrayRead ix 0 = op
  /-- Called programs obey the Solana rules. -/
  policy : CpiPolicyNested pid cpi
  unlinked : PinnedUnlinked linked

/-- `new`, without the accounts that differ from `old` and have no lamports: Solana removes them when the transaction
ends. -/
def removeEmptied (old new : Chain) : Chain :=
  { new with
    accts := fun k => match new.accts k with
      | some a => if a.lamports = 0 ∧ ¬ SameAcct (new.acctOrEmpty k) (old.acctOrEmpty k) then none else some a
      | none => none
    keysConsistent := fun k a found => by
      split at found
      · next b get =>
        split at found
        · cases found
        · cases found
          exact new.keysConsistent k _ get
      · cases found }

/-- One account of an attempted call, before and after it. `R` is the record type its data is read as. -/
structure AttemptAccount (R : Type) where
  key : Pubkey
  signed : Prop
  writable : Prop
  old : ChainAcct
  new : ChainAcct
  committed : ChainAcct
  read : ByteArray → R

namespace AttemptAccount
variable {R : Type} (a : AttemptAccount R)

/-- The record before and after the call. -/
def before : R := a.read a.old.data
def after : R := a.read a.new.data

/-- The account is still there when the transaction ends, unless later instructions remove it: it has lamports
after the call. -/
def Survives : Prop := a.new.lamports ≠ 0

/-- The program closed the account: right after the instruction it has no lamports, no data and belongs to the System
program. Lamports sent to it later in the transaction bring back an empty account, never the old record. -/
def Closed : Prop := a.committed.lamports = 0 ∧ a.committed.data.size = 0 ∧ a.committed.owner = systemProgId

/-- The account exists, and only its data changes, not the length: same owner, same lamports. -/
def OnlyDataChanges : Prop :=
  a.old.lamports ≠ 0 ∧ a.new = { a.old with data := a.new.data } ∧ a.new.data.size = a.old.data.size

end AttemptAccount

/-- A token transfer of `amount` from `src` to `dst`, as they are before the call, leaves both with lamports: each has
some now, and of wrapped SOL the source has more than the amount. A promise about tokens asks for this, since an account without lamports is gone after the transaction. -/
def FundedTransfer (src dst : ChainAcct) (amount : UInt64) : Prop :=
  src.lamports ≠ 0 ∧ dst.lamports ≠ 0 ∧ (src.splIsNative ≠ 0 → amount.toNat < src.lamports.toNat)

namespace Attempt
variable {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n)

/-- The state of the machine when the program starts. -/
def start : SvmState :=
  { serializeTxWithCpi d.c d.metas d.sg d.ix d.pid d.cpi with
    linkedCalleeProgs := d.linked, cpiReturnDataHandler := d.returns }

/-- The call succeeds: the program returns success, and Solana accepts what it did with owners and lengths
(`EndAccepted`). -/
def ok : Prop := ∃ post, entry ACC_MEM_LO d.start = .ok () post ∧ EndAccepted d.c d.metas d.sg d.pid post

/-- The state in which a call that succeeds ends; `none` for a call that does not (`ok_iff_result`). -/
def result : Option SvmState :=
  match entry ACC_MEM_LO d.start with
  | .ok _ post => if EndAccepted d.c d.metas d.sg d.pid post then some post else none
  | .err _ _ => none

theorem result_of_run {post : SvmState} (run : entry ACC_MEM_LO d.start = .ok () post)
    (accepted : EndAccepted d.c d.metas d.sg d.pid post) : d.result = some post := by
  simp [result, run, accepted]

theorem of_result {post : SvmState} (is : d.result = some post) :
    entry ACC_MEM_LO d.start = .ok () post ∧ EndAccepted d.c d.metas d.sg d.pid post := by
  unfold result at is
  split at is
  · next run =>
    split at is
    · next accepted =>
      cases is
      exact ⟨run, accepted⟩
    · cases is
  · cases is

theorem ok_iff_result : d.ok ↔ ∃ post, d.result = some post :=
  ⟨fun ⟨post, run, accepted⟩ => ⟨post, d.result_of_run run accepted⟩, fun ⟨post, is⟩ => ⟨post, d.of_result is⟩⟩

theorem ok.run {d : Attempt entry op n} (ok : d.ok) : ∃ post, entry ACC_MEM_LO d.start = .ok () post :=
  have ⟨post, run, _⟩ := ok
  ⟨post, run⟩

theorem ok.accepted {d : Attempt entry op n} (ok : d.ok) {post : SvmState}
    (run : entry ACC_MEM_LO d.start = .ok () post) : EndAccepted d.c d.metas d.sg d.pid post := by
  obtain ⟨post', run', accepted⟩ := ok
  cases run.symm.trans run'
  exact accepted

/-- A run in which the program showed every owner and length as Solana last saw them succeeds. -/
theorem ok_of_run {post : SvmState} (run : entry ACC_MEM_LO d.start = .ok () post)
    (synced : Synced d.c d.metas d.sg post) : d.ok :=
  ⟨post, run, synced.endAccepted⟩

/-- For a call on given accounts: evaluate it. -/
theorem ok_of_check (check : acceptedAfter d.c d.metas d.sg d.pid (entry ACC_MEM_LO d.start) = true) : d.ok := by
  unfold acceptedAfter at check
  split at check
  · next post run => exact ⟨post, run, of_decide_eq_true check⟩
  · cases check

/-- The chain right after the instruction, with the accounts without lamports still there. A refused call changes
nothing, as the Solana runtime ensures. -/
def committed : Chain :=
  match d.result with
  | some post => commitIx d.c d.metas d.sg post
  | none => d.c

/-- `committed` without the accounts that the call changed and left without lamports. -/
def after : Chain :=
  match d.result with
  | some _ => removeEmptied d.c d.committed
  | none => d.c

/-- The calls of other programs that a successful call made, in order. -/
def calls : List CpiCall :=
  match d.result with
  | some post => post.cpiCalls
  | none => []

/-- The account that `m` names, as this call leaves it. -/
def accountAt {R : Type} (m : TxAccMeta) (read : ByteArray → R) : AttemptAccount R :=
  { key := m.key, signed := m.key ∈ d.sg, writable := metaIsWritable d.metas m.key = true,
    old := d.c.acctOrEmpty m.key, new := d.after.acctOrEmpty m.key,
    committed := d.committed.acctOrEmpty m.key, read }

/-- The account in position `i`. -/
def account {R : Type} (i : Fin n) (read : ByteArray → R) : AttemptAccount R :=
  d.accountAt (d.metas[i.val]'(Nat.lt_of_lt_of_le i.isLt d.enough)) read

/-- The accounts after the first `n`, in order, for an instruction that takes a list of them. One of them may be the
same account as another, or as one of the first `n`. -/
def passed {R : Type} (read : ByteArray → R) : List (AttemptAccount R) :=
  (d.metas.drop n).map fun m => d.accountAt m read

/-- Every address that is not in `keys` holds what it held, with an account or without, also before accounts without
lamports are removed. So it holds in `after` too. -/
def OnlyChanges (keys : List Pubkey) : Prop := ∀ k, k ∉ keys → d.committed.acctOrEmpty k = d.c.acctOrEmpty k

/-- No account is passed twice. A program that refuses repeated accounts says so with this in its conditions. -/
def Distinct : Prop := (d.metas.map (·.key)).Nodup

/-- A refused call changes nothing. This is how `after` is defined, after what the Solana runtime does: it says
nothing about the program. -/
theorem refused (no : ¬ d.ok) : d.after = d.c := by
  unfold after
  split
  · next post is => exact absurd (d.ok_iff_result.mpr ⟨post, is⟩) no
  · rfl

/-- A call with fewer than `n` accounts is refused. -/
def AtLeast (entry : Ptr → SolanaM Unit) (op : UInt8) (n : Nat) : Prop :=
  ∀ d : Attempt entry op 0, d.ok → n ≤ d.metas.length

/-- A call with another number of accounts than `n` is refused. -/
def Exactly (entry : Ptr → SolanaM Unit) (op : UInt8) (n : Nat) : Prop :=
  ∀ d : Attempt entry op 0, d.ok → d.metas.length = n

end Attempt

/-! ## Creating a record

`rent` is the rent in force, `d.c.rent`. -/

/-- `addr` is the program's address for `seeds` (all seeds in one row of bytes), and `bump` its bump: the first that
works. For a record that stores the bump, to sign with it later. -/
def CanonicalBump (seeds : List UInt8) (pid addr : Pubkey) (bump : UInt8) : Prop :=
  tryFindPda seeds (pubkeyToBytes pid) = some (pubkeyToBytes addr, bump)

/-- `addr` is the program's address for `seeds`. -/
def AtCanonical (seeds : List UInt8) (pid addr : Pubkey) : Prop := ∃ bump, CanonicalBump seeds pid addr bump

/-- No account yet: owned by the System program, no data. It may already hold lamports. -/
def Unused {R : Type} (a : AttemptAccount R) : Prop := a.old.owner = systemProgId ∧ a.old.data.size = 0

/-- What is missing for `a` to be rent exempt with `size` bytes. -/
def missing {R : Type} (rent : RentSysvar) (a : AttemptAccount R) (size : UInt64) : Nat :=
  rentExemptMinBalance rent size.toNat - a.old.lamports.toNat

/-- `payer` can pay `amount`. If that leaves it with some lamports but fewer than its own rent minimum, the instruction
still succeeds, but the runtime then refuses the transaction. -/
def CanPay {P : Type} (payer : AttemptAccount P) (amount : Nat) : Prop :=
  payer.signed ∧ payer.writable ∧ (0 < amount → Unused payer ∧ amount ≤ payer.old.lamports.toNat)

/-- The call made this account: it was unused, and now belongs to the program and has this size and the lamports for
its rent. What is in it, and who paid, are separate sentences. -/
def New {R : Type} (rent : RentSysvar) (pid : Pubkey) (size : UInt64) (a : AttemptAccount R) : Prop :=
  Unused a ∧ a.committed.owner = pid ∧ a.committed.data.size = size.toNat ∧
  a.committed.lamports.toNat = a.old.lamports.toNat + missing rent a size

/-- `payer` gave exactly `amount` lamports and nothing else of it changed. It speaks of `committed`, so it also
holds of a payer who spends the last lamport. -/
def Paid {P : Type} (payer : AttemptAccount P) (amount : Nat) : Prop :=
  payer.committed.lamports.toNat + amount = payer.old.lamports.toNat ∧
  payer.committed = { payer.old with lamports := payer.committed.lamports }

/-- `a` is a record of the program: there, owned by it, of this size, with this tag in its first four bytes. -/
def IsRecord (a : ChainAcct) (pid : Pubkey) (size : UInt64) (tag : UInt32) : Prop :=
  a.lamports ≠ 0 ∧ a.owner = pid ∧ a.data.size = size.toNat ∧ byteArrayReadU32 a.data 0 = tag

/-- A rent rate that programs can compute with: thresholds 1.0 or 2.0, a rate from 1 to `2 ^ 39`. Solana's has
always been one. -/
def UsualRent (r : RentSysvar) : Prop :=
  0 < r.lamportsPerByteYear.toNat ∧ r.lamportsPerByteYear.toNat ≤ 2 ^ 39 ∧
  (r.exemptionThresholdBits = 0x3ff0000000000000 ∨ r.exemptionThresholdBits = 0x4000000000000000)

/-! ## Premises about called programs

A sentence that says when a call is accepted needs to know that the called program accepts its part. -/

/-- When the program calls the System program, it answers as Solana's does. Nothing is assumed here about any other
program. -/
def SystemRuns (cpi : VerifyCpiHandler) : Prop := ∀ mem inv,
  memReadBytes mem inv.progKeyPtr 32 = pubkeyToBytes systemProgId → cpi mem inv = defaultCpiHandler mem inv

end LeanSVM.Verify
