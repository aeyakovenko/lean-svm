import LeanSVM.Verify.TokenRule

/-!
# Words for what happened to a token account (`lean-svm#206`)

For promises about token transfers, burns and mints: which bytes of an account changed, and what a transfer, a burn or
a mint of an amount did. Accounts are read on the chain before and after, so no word here speaks of memory.
-/
set_option autoImplicit false

namespace LeanSVM.Verify
open LeanSVM

/-- From `a` to `b` only the data bytes `lo` to `hi - 1` change. The lamports change only for wrapped SOL. -/
def OnlyBytes (lo hi : Nat) (a b : ChainAcct) : Prop :=
  b.owner = a.owner ∧ b.data.size = a.data.size ∧ (a.splIsNative = 0 → b.lamports = a.lamports) ∧
  ∀ i, i < lo ∨ hi ≤ i → byteArrayRead b.data i = byteArrayRead a.data i

/-- Of a token account only the balance changes (data bytes 64 to 71): same mint, same owner, and nobody new may spend
    from it. -/
def OnlyBalance (a b : ChainAcct) : Prop := OnlyBytes 64 72 a b

/-- An account of SPL Token that holds tokens of this mint. -/
def IsTokenAccount (c : Chain) (mint k : Pubkey) : Prop :=
  (c.acctOrEmpty k).owner = splTokenProgId ∧ (c.acctOrEmpty k).data.size = 165 ∧ (c.acctOrEmpty k).splMint = mint

/-- Who the delegate of a token account is, if `splDelegateOpt` is 1. -/
def ChainAcct.splDelegateKey (a : ChainAcct) : Pubkey := byteArrayReadPubkey a.data 76

/-- How many tokens the delegate may still move. -/
def ChainAcct.splAllowance (a : ChainAcct) : UInt64 := byteArrayReadU64 a.data 121

/-- How many tokens of a mint exist. -/
def ChainAcct.splSupply (a : ChainAcct) : UInt64 := byteArrayReadU64 a.data 36

/-- An initialized mint of SPL Token without a freeze authority: nobody can ever freeze an account of this coin. -/
def NobodyCanFreeze (mint : ChainAcct) : Prop :=
  mint.owner = splTokenProgId ∧ mint.data.size = 82 ∧ byteArrayRead mint.data 45 = 1 ∧
  byteArrayReadU32 mint.data 46 = 0

/-- What a transfer of `amount` tokens of `mint` from `src` to `dst`, signed by `auth`, did from `c` to `c'`. Both
accounts are of SPL Token, unless `Holds` says which accounts of another token program they are. -/
structure Transferred (c c' : Chain) (mint src dst auth : Pubkey) (amount : UInt64)
    (Holds : Chain → Pubkey → Pubkey → Prop := IsTokenAccount) : Prop where
  source : Holds c mint src
  destination : Holds c mint dst
  /-- `auth` owned the source, or was its delegate with an allowance that covered the amount. -/
  allowed : (c.acctOrEmpty src).splOwner = auth ∨
    ((c.acctOrEmpty src).splDelegateOpt = 1 ∧ (c.acctOrEmpty src).splDelegateKey = auth ∧
      amount.toNat ≤ (c.acctOrEmpty src).splAllowance.toNat)
  left : (c'.acctOrEmpty src).splAmount.toNat + amount.toNat = (c.acctOrEmpty src).splAmount.toNat
  arrived : (c'.acctOrEmpty dst).splAmount.toNat = (c.acctOrEmpty dst).splAmount.toNat + amount.toNat
  /-- The balance, and the allowance of a delegate. -/
  sourceBytes : OnlyBytes 64 129 (c.acctOrEmpty src) (c'.acctOrEmpty src)
  sourceByOwner : (c.acctOrEmpty src).splDelegateOpt = 0 → OnlyBalance (c.acctOrEmpty src) (c'.acctOrEmpty src)
  destinationBytes : OnlyBalance (c.acctOrEmpty dst) (c'.acctOrEmpty dst)
  /-- A wrapped SOL account moves as many lamports as tokens. -/
  wrapped : (c.acctOrEmpty src).splIsNative ≠ 0 →
    (c'.acctOrEmpty src).lamports.toNat + amount.toNat = (c.acctOrEmpty src).lamports.toNat ∧
    (c'.acctOrEmpty dst).lamports.toNat = (c.acctOrEmpty dst).lamports.toNat + amount.toNat
  /-- If the source is not wrapped SOL, the destination's lamports stay, whatever it is marked as. -/
  unwrapped : (c.acctOrEmpty src).splIsNative = 0 → (c'.acctOrEmpty dst).lamports = (c.acctOrEmpty dst).lamports

/-- Anyone can burn tokens whose owner is the incinerator or the System program. The token program asks for no
signature and no permission. -/
def FreeToBurn (a : ChainAcct) : Prop := a.splOwner = systemProgId ∨ a.splOwner = incineratorId

/-- What a burn of `amount` tokens of `mint` from `src`, signed by `auth`, did from `c` to `c'`. -/
structure Burned (c c' : Chain) (mint src auth : Pubkey) (amount : UInt64) : Prop where
  source : IsTokenAccount c mint src
  mintAccount : (c.acctOrEmpty mint).owner = splTokenProgId ∧ (c.acctOrEmpty mint).data.size = 82
  /-- `auth` owned the source, or was its delegate with an allowance that covered the amount. Or `FreeToBurn`:
  anyone can burn tokens whose owner is the incinerator or the System program. -/
  allowed : (c.acctOrEmpty src).splOwner = auth ∨
    ((c.acctOrEmpty src).splDelegateOpt = 1 ∧ (c.acctOrEmpty src).splDelegateKey = auth ∧
      amount.toNat ≤ (c.acctOrEmpty src).splAllowance.toNat) ∨
    FreeToBurn (c.acctOrEmpty src)
  left : (c'.acctOrEmpty src).splAmount.toNat + amount.toNat = (c.acctOrEmpty src).splAmount.toNat
  supply : (c'.acctOrEmpty mint).splSupply.toNat + amount.toNat = (c.acctOrEmpty mint).splSupply.toNat
  /-- The balance, and the allowance of a delegate. -/
  sourceBytes : OnlyBytes 64 129 (c.acctOrEmpty src) (c'.acctOrEmpty src)
  /-- Within them the delegate's key, the state and the wrapped SOL field (bytes 76 to 120) stay: a burn neither
      freezes nor thaws. -/
  sourceKept : ∀ i, 76 ≤ i → i < 121 →
    byteArrayRead (c'.acctOrEmpty src).data i = byteArrayRead (c.acctOrEmpty src).data i
  sourceByOwner : (c.acctOrEmpty src).splDelegateOpt = 0 → OnlyBalance (c.acctOrEmpty src) (c'.acctOrEmpty src)
  /-- Of the mint only the supply changes. -/
  mintBytes : OnlyBytes 36 44 (c.acctOrEmpty mint) (c'.acctOrEmpty mint)
  lamports : (c'.acctOrEmpty src).lamports = (c.acctOrEmpty src).lamports ∧
    (c'.acctOrEmpty mint).lamports = (c.acctOrEmpty mint).lamports

/-- What a mint of `amount` new tokens of `mint` into `dst`, signed by the mint authority `auth`, did from `c` to
`c'`. -/
structure Minted (c c' : Chain) (mint dst auth : Pubkey) (amount : UInt64) : Prop where
  destination : IsTokenAccount c mint dst
  mintAccount : (c.acctOrEmpty mint).owner = splTokenProgId ∧ (c.acctOrEmpty mint).data.size = 82
  /-- `auth` is the mint's authority. -/
  allowed : byteArrayReadU32 (c.acctOrEmpty mint).data 0 = 1 ∧
    byteArrayReadPubkey (c.acctOrEmpty mint).data 4 = auth
  arrived : (c'.acctOrEmpty dst).splAmount.toNat = (c.acctOrEmpty dst).splAmount.toNat + amount.toNat
  supply : (c'.acctOrEmpty mint).splSupply.toNat = (c.acctOrEmpty mint).splSupply.toNat + amount.toNat
  destinationBytes : OnlyBalance (c.acctOrEmpty dst) (c'.acctOrEmpty dst)
  /-- Of the mint only the supply changes. -/
  mintBytes : OnlyBytes 36 44 (c.acctOrEmpty mint) (c'.acctOrEmpty mint)
  lamports : (c'.acctOrEmpty dst).lamports = (c.acctOrEmpty dst).lamports ∧
    (c'.acctOrEmpty mint).lamports = (c.acctOrEmpty mint).lamports

end LeanSVM.Verify
