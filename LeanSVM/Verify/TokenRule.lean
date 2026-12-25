import LeanSVM.Verify.World

/-!
# What the token program leaves of an account that nobody signed for

The one statement of it. `AgaveExternalIxStep` assumes it of an instruction of the token program, and
`CalleeKeepsTokenRule` of a called program that is nowhere described, with all that it calls.

Read from p-token (`solana-program/token`, tag `p-token@v1.0.0`, commit a94dd19), which is what runs at the address of
SPL Token. Without a signature it only adds tokens and lamports to a token account, sets the balance of wrapped SOL to
what the lamports say (`SyncNative`), and, signed by the freeze authority of the mint, freezes and thaws.

A mint has lamports from the start: `InitializeMint` and `InitializeMint2` ask for the rent minimum (which is not zero),
and the only instruction that takes lamports of a mint, `WithdrawExcessLamports`, leaves that minimum.

Where the rule asks less than the program does (so it allows more): an authority that is a multisig may sign by
anything, and nothing is said of the number of members that sign.
-/
set_option autoImplicit false

namespace LeanSVM.Verify
open LeanSVM

/-- The address that nobody has a key for, and that the token program treats as burned:
`1nc1nerator11111111111111111111111111111111`. -/
def incineratorId : Pubkey := ⟨0x6011348d72903300, 0xdb00ffbf11c9bd79, 0xa69cf7cccd2e4dd4, 0xe13800e1⟩

/-- A token account of SPL Token that is there: initialized (1) or frozen (2). -/
def IsLiveSplAccount (a : ChainAcct) : Prop :=
  a.owner = splTokenProgId ∧ a.data.size = 165 ∧ (a.splState = 1 ∨ a.splState = 2)

/-- An initialized mint of SPL Token. -/
def IsLiveSplMint (a : ChainAcct) : Prop :=
  a.owner = splTokenProgId ∧ a.data.size = 82 ∧ byteArrayRead a.data 45 = 1

/-- An account that the token program can take for a multisig: 355 bytes, its own or of Token-2022. -/
def MultisigShaped (a : ChainAcct) : Prop :=
  (a.owner = splTokenProgId ∨ a.owner = splToken2022ProgId) ∧ a.data.size = 355

/-- The token program can accept `k` as an authority: `k` signs, or `k` is a multisig, whose members sign for it.
`look` gives the account at an address. -/
def Authorizes (look : Pubkey → ChainAcct) (signers : List Pubkey) (k : Pubkey) : Prop :=
  k ∈ signers ∨ MultisigShaped (look k)

/-- `mint` is a mint with a freeze authority, and that is authorized. -/
def FreezeSigned (look : Pubkey → ChainAcct) (signers : List Pubkey) (mint : Pubkey) : Prop :=
  IsLiveSplMint (look mint) ∧ byteArrayReadU32 (look mint).data 46 ≠ 0 ∧
    Authorizes look signers (byteArrayReadPubkey (look mint).data 50)

/-- What stays of a token account `a`, as `b`, when none of its authorities signed. `rentMin` is the rent minimum of a
token account now. -/
structure TokenKept (look : Pubkey → ChainAcct) (rentMin : Nat) (signers : List Pubkey) (a b : ChainAcct) : Prop where
  still : IsLiveSplAccount b
  mint : b.splMint = a.splMint
  owner : b.splOwner = a.splOwner
  delegateOpt : b.splDelegateOpt = a.splDelegateOpt
  delegate : b.splDelegate = a.splDelegate
  closeOpt : b.splCloseAuthOpt = a.splCloseAuthOpt
  close : b.splCloseAuth = a.splCloseAuth
  native : b.splIsNative = a.splIsNative
  lamports : a.lamports.toNat ≤ b.lamports.toNat
  /-- Only the freeze authority freezes and thaws, and never wrapped SOL. -/
  state : b.splState = a.splState ∨ a.splIsNative = 0 ∧ FreezeSigned look signers a.splMint
  /-- The balance does not fall, except that of wrapped SOL, which `SyncNative` sets to the lamports less the rent
  minimum: it falls if the rent minimum has risen. -/
  amount : a.splAmount.toNat ≤ b.splAmount.toNat ∨
    a.splIsNative ≠ 0 ∧ min a.splAmount.toNat (a.lamports.toNat - rentMin) ≤ b.splAmount.toNat
  /-- Wrapped SOL whose lamports cover the balance and the rent minimum stays so. -/
  backed : a.splIsNative ≠ 0 → a.splAmount.toNat + rentMin ≤ a.lamports.toNat →
    b.splAmount.toNat + rentMin ≤ b.lamports.toNat

/-- A token account after an instruction: kept, or one of those signed that it has. Anybody can burn and close what
belongs to the System program or the incinerator. -/
def TokenAccountRule (look : Pubkey → ChainAcct) (rentMin : Nat) (signers : List Pubkey) (a : ChainAcct)
    (post : Option ChainAcct) : Prop :=
  (∃ b, post = some b ∧ TokenKept look rentMin signers a b) ∨
  Authorizes look signers a.splOwner ∨
  (a.splDelegateOpt ≠ 0 ∧ Authorizes look signers a.splDelegate) ∨
  (a.splCloseAuthOpt ≠ 0 ∧ Authorizes look signers a.splCloseAuth) ∨
  a.splOwner = systemProgId ∨ a.splOwner = incineratorId

/-- A mint stays a mint and is not emptied of lamports, and one without a freeze authority never gets one. -/
structure TokenMintKept (a b : ChainAcct) : Prop where
  still : IsLiveSplMint b
  live : a.lamports ≠ 0 → b.lamports ≠ 0
  noFreeze : byteArrayReadU32 a.data 46 = 0 → byteArrayReadU32 b.data 46 = 0

/-- The rule of the token program for one account: a token account, a mint, or neither. An account that does not exist
is `Chain.acctOrEmpty`, which is neither. -/
structure TokenProgramRule (look : Pubkey → ChainAcct) (rentMin : Nat) (signers : List Pubkey) (a : ChainAcct)
    (post : Option ChainAcct) : Prop where
  account : IsLiveSplAccount a → TokenAccountRule look rentMin signers a post
  mint : IsLiveSplMint a → ∃ b, post = some b ∧ TokenMintKept a b
  /-- A mint that was made has lamports. -/
  newMint : ¬ IsLiveSplMint a → ∀ b, post = some b → IsLiveSplMint b → b.lamports ≠ 0

/-- What is kept of an account depends on its owner, data and lamports. -/
theorem TokenKept.congr {look : Pubkey → ChainAcct} {rentMin : Nat} {signers : List Pubkey} {a a' b b' : ChainAcct}
    (kept : TokenKept look rentMin signers a b)
    (aOwner : a'.owner = a.owner) (aData : a'.data = a.data) (aLamports : a'.lamports = a.lamports)
    (bOwner : b'.owner = b.owner) (bData : b'.data = b.data) (bLamports : b'.lamports = b.lamports) :
    TokenKept look rentMin signers a' b' := by
  cases a; cases a'; cases b; cases b'
  cases aOwner; cases aData; cases aLamports; cases bOwner; cases bData; cases bLamports
  exact ⟨kept.still, kept.mint, kept.owner, kept.delegateOpt, kept.delegate, kept.closeOpt, kept.close, kept.native,
    kept.lamports, kept.state, kept.amount, kept.backed⟩

/-- The rule holds for another view of the accounts that shows no multisig and no mint less. -/
theorem TokenProgramRule.look {one two : Pubkey → ChainAcct} {rentMin : Nat} {signers : List Pubkey}
    {a : ChainAcct} {post : Option ChainAcct} (rule : TokenProgramRule one rentMin signers a post)
    (multi : ∀ k, MultisigShaped (one k) → MultisigShaped (two k))
    (mints : ∀ k, IsLiveSplMint (one k) → IsLiveSplMint (two k) ∧ (two k).data = (one k).data) :
    TokenProgramRule two rentMin signers a post := by
  have authorized (k : Pubkey) : Authorizes one signers k → Authorizes two signers k := Or.imp_right (multi k)
  refine ⟨fun token => ?_, rule.mint, rule.newMint⟩
  rcases rule.account token with ⟨b, after, kept⟩ | owner | ⟨set, delegate⟩ | ⟨set, close⟩ | burnt
  · refine .inl ⟨b, after, { kept with state := kept.state.imp_right fun ⟨plain, mint, option, signed⟩ => ?_ }⟩
    obtain ⟨still, data⟩ := mints _ mint
    refine ⟨plain, still, ?_, ?_⟩
    · rw [data]
      exact option
    · rw [data]
      exact authorized _ signed
  · exact .inr (.inl (authorized _ owner))
  · exact .inr (.inr (.inl ⟨set, authorized _ delegate⟩))
  · exact .inr (.inr (.inr (.inl ⟨set, authorized _ close⟩)))
  · exact .inr (.inr (.inr (.inr burnt)))

/-- An account that stays as it is, or with more lamports. -/
theorem TokenKept.same_data {look : Pubkey → ChainAcct} {rentMin : Nat} {signers : List Pubkey} {a b : ChainAcct}
    (token : IsLiveSplAccount a) (owner : b.owner = a.owner) (more : a.lamports.toNat ≤ b.lamports.toNat)
    (data : b.data = a.data) : TokenKept look rentMin signers a b := by
  have field : ∀ {β : Type} (f : ByteArray → β), f b.data = f a.data := fun f => congrArg f data
  refine ⟨?_, field (byteArrayReadPubkey · 0), field (byteArrayReadPubkey · 32), field (byteArrayReadU32 · 72),
    field (byteArrayReadPubkey · 76), field (byteArrayReadU32 · 129), field (byteArrayReadPubkey · 133),
    field (byteArrayReadU32 · 109), more, .inl (field (byteArrayRead · 108)), ?_, ?_⟩
  · unfold IsLiveSplAccount ChainAcct.splState at token ⊢
    rw [owner, data]
    exact token
  · exact .inl (Nat.le_of_eq (congrArg UInt64.toNat (field (byteArrayReadU64 · 64)).symm))
  · intro _ covered
    have amount : b.splAmount = a.splAmount := field (byteArrayReadU64 · 64)
    rw [amount]
    exact Nat.le_trans covered more

/-- The same of the rule. -/
theorem TokenProgramRule.same_data {look : Pubkey → ChainAcct} {rentMin : Nat} {signers : List Pubkey}
    {a b : ChainAcct} (owner : b.owner = a.owner) (more : a.lamports.toNat ≤ b.lamports.toNat)
    (data : b.data = a.data) : TokenProgramRule look rentMin signers a (some b) := by
  constructor
  · exact fun token => .inl ⟨b, rfl, .same_data token owner more data⟩
  · intro mint
    refine ⟨b, rfl, ?_, fun live zero => live ?_, fun free => ?_⟩
    · unfold IsLiveSplMint at mint ⊢
      rw [owner, data]
      exact mint
    · rw [zero] at more
      exact UInt64.toNat_inj.mp (Nat.le_zero.mp more)
    · rw [data]; exact free
  · intro none_ b' after mint
    cases after
    refine absurd ?_ none_
    unfold IsLiveSplMint at mint ⊢
    rwa [owner, data] at mint

end LeanSVM.Verify
