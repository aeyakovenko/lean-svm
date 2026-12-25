import LeanSVM.Verify.CpiPolicyNested
import LeanSVM.Verify.TransactionHandlerAccepted

/-!
# Calling a program whose entrypoint is known

`Deployed` says that the calls of a handler to `program` run `entry`, as a successful instruction of it. From
`AcceptedAll` (`accepted_all`, `accepted_signed_all`) it then follows that one instruction of `entry` ran and left
what the calling chain holds afterwards, also in accounts of other owners (`AcceptedAll.ran`).
`CalleeDeployedTest` shows that `Deployed` can hold together with `CpiPolicyNested`.
A use with every premise proved: Percolator's `ClaimArrives` (a claim through its Core program).
-/

set_option autoImplicit false

namespace LeanSVM.Verify

/-- The accounts of a call, as the accounts of an instruction. -/
def metasOf (accounts : List (Pubkey × Bool × Bool)) : List TxAccMeta :=
  accounts.map fun a => { key := a.1, isWritable := a.2.1 }

/-- The two chains hold the same key, lamports, owner and data in the accounts of the call. -/
def SameContents (accounts : List (Pubkey × Bool × Bool)) (c₀ c₁ : Chain) : Prop :=
  ∀ a ∈ accounts, CpiAccountSnapshot.of (c₀.acctOrEmpty a.1) = CpiAccountSnapshot.of (c₁.acctOrEmpty a.1)

/-- One successful instruction of `entry` at `program`, on the chain `c`, with these accounts and data, leaving `c'`.
What it calls obeys the rules of a step (`CpiPolicyNested`, `PinnedUnlinked`), and Solana accepts what it left
(`EndAccepted`), as it does at the end of a called instruction. -/
def CalleeRan (program : Pubkey) (entry : Ptr → SolanaM Unit) (data : List UInt8)
    (accounts : List (Pubkey × Bool × Bool)) (c c' : Chain) : Prop :=
  ∃ inner linked returns signers ix post,
    CpiPolicyNested program inner ∧ PinnedUnlinked linked ∧ ix.data.toList = data ∧
    (∀ k, k ∈ signers ↔ ∃ w, (k, w, true) ∈ accounts) ∧
    AgaveTxBounds c (metasOf accounts) signers ix ∧
    entry ACC_MEM_LO { serializeTxWithCpi c (metasOf accounts) signers ix program inner with
      linkedCalleeProgs := linked, cpiReturnDataHandler := returns } = .ok () post ∧
    EndAccepted c (metasOf accounts) signers program post ∧
    c' = commitIx c (metasOf accounts) signers post

/-- ASSUMED about Solana and about what is deployed: `program` runs `entry`, and the calls of `cpi` go to it as calls
do there. `linked` is the list of programs whose changes to accounts of other owners come back to the caller (a token
account that the called program moved), and `program` is in it. A call that `cpi` answers with success is a successful
instruction of `entry` on a chain that holds in these accounts what the chain at the call holds, with the same slot,
unix time and rent, and the caller gets its result. Nothing is said about the epoch fields of the clock. -/
def Deployed (program : Pubkey) (entry : Ptr → SolanaM Unit) (cpi : VerifyCpiHandler)
    (linked : List (List UInt8)) : Prop :=
  pubkeyToBytes program ∈ linked ∧
  ∀ mem inv mem' data accounts c₁, Presents mem inv program data accounts c₁ → cpi mem inv = (0, mem') →
    ∃ c₀ c', SameContents accounts c₀ c₁ ∧ c₀.sysvars = c₁.sysvars ∧
      CalleeRan program entry data accounts c₀ c' ∧ WrittenBack mem' inv accounts c' ∧
      -- the lengths that the caller gets back are the length that the account has
      ∀ (i : Nat) a info, accounts[i]? = some a → inv.infos[i]? = some info → a.2.1 = true →
        (memReadU64 mem' (info.lamportsPtr + 8)).toNat = (c'.acctOrEmpty a.1).data.size ∧
        ∀ other ∈ inv.infos, other.lamportsPtr = info.lamportsPtr →
          memReadU64 mem' (other.infoPtr + 16) = memReadU64 mem' (info.lamportsPtr + 8)

/-- A call to a deployed program ran one instruction of it, and the chain `c'` of the caller holds what that
instruction left in every writable account that it did not resize, whoever owns the account. `c₁` is the chain at the
call, after the caller's own writes. The callee's chain `c₀` has the slot, unix time and rent of the caller's `c`. -/
theorem AcceptedAll.ran {program : Pubkey} {entry : Ptr → SolanaM Unit} {cpi : VerifyCpiHandler}
    {linked : List (List UInt8)} {data : List UInt8} {accounts : List (Pubkey × Bool × Bool)} {pid : Pubkey}
    {writes : List (Pubkey × HandlerContract.Contract.Words)} {c c' : Chain}
    (deployed : Deployed program entry cpi linked) (call : AcceptedAll cpi program data accounts pid writes c c') :
    ∃ c₁ c₀ after, Wrote c c₁ pid writes ∧ SameContents accounts c₀ c₁ ∧ c₀.sysvars = c.sysvars ∧
      CalleeRan program entry data accounts c₀ after ∧
      ∀ k signer, (k, true, signer) ∈ accounts → (after.acctOrEmpty k).data.size = (c₁.acctOrEmpty k).data.size →
        (c₁.acctOrEmpty k).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat →
          CpiAccountSnapshot.of (c'.acctOrEmpty k) = CpiAccountSnapshot.of (after.acctOrEmpty k) := by
  obtain ⟨c₁, mem, inv, mem', wrote, shown, answered, holds⟩ := call
  obtain ⟨c₀, after, same, clock, run, held, lengths⟩ := deployed.2 mem inv mem' data accounts c₁ shown answered
  refine ⟨c₁, c₀, after, wrote, same, clock.trans wrote.sysvars, run, fun k signer declared unresized small => ?_⟩
  obtain ⟨i, at_⟩ := List.getElem?_of_mem declared
  have each := congrArg (fun l => l[i]?) shown.infos
  simp only [List.getElem?_map, at_, Option.map_some, Option.map_eq_some_iff] at each
  obtain ⟨info, here, snapshot⟩ := each
  have length := congrArg (fun a => a.data.length) snapshot
  simp only [cpiSnapshot, CpiAccountSnapshot.of, Array.length_toList] at length
  have read : ∀ (n : Nat) (p : UInt64), (memReadBytes mem p n).length = n := by
    intro n
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih => exact fun p => congrArg Nat.succ (ih (p + 1))
  have size : (c₁.acctOrEmpty k).data.size = info.dataLen.toNat := length.symm.trans (read _ _)
  obtain ⟨lamportsWord, infoWords⟩ := lengths i _ info at_ here rfl
  have word : memReadU64 mem' (info.lamportsPtr + 8) = info.dataLen :=
    UInt64.toNat_inj.mp (lamportsWord.trans (unresized.trans size))
  have kept : KeptLength mem' inv info :=
    ⟨UInt64.le_iff_toNat_le.mpr (size ▸ small), word, fun other member shared =>
      (infoWords other member shared).trans word⟩
  exact (holds i _ info at_ here rfl kept).trans (held i _ info at_ here rfl kept).symm

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.AcceptedAll."

end LeanSVM.Verify
