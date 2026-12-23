import LeanSVM.Verify.DslPdaQuery
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslPdaSeeds

The seed description of a program address (`lean-svm#137`): `PdaSeeds`, with up to three `PdaSeedItem`s. It has no
bump: `PdaCheck` (`DslPdaCanonical`) searches for it.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslPdaExt

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward TxCommitFrame
open LeanSVM.Verify.DslPdaQuery

/-- A single PDA seed item: empty, 32-byte `Query.Key`, or 8-byte LE `u64`
    from instruction data, an account data field, or a literal constant. -/
inductive PdaSeedItem (ι : Type) where
  | none
  | key (k : Query.Key ι)
  | u64Ix (off : UInt64)
  | u64Field (i : ι) (off : UInt64)
  | u64Const (v : UInt64)

/-- **Give every kind of record its own tag. Two descriptions that produce the same bytes describe the same address.**
    Only the bytes count: a constant and an account field with the same value are the same seed.

    The seeds of a program address, without the bump: a 4-byte little-endian tag and up to 3 seeds
    (32-byte keys or 8-byte little-endian `u64`s), and the program id `prog` that the address is derived from.
    `prog` says nothing about the owner of the account: require that in its `AccountSpec`. A `u64Field` seed is
    read when the check runs, so it describes the record only as long as the handler does not change that field. -/
structure PdaSeeds (ι : Type) where
  tag   : UInt32
  seed1 : PdaSeedItem ι := .none
  seed2 : PdaSeedItem ι := .none
  seed3 : PdaSeedItem ι := .none
  prog  : Query.Key ι := .program

namespace PdaSeedItem
variable {ι : Type}

/-- The key of account `i` as a seed. -/
@[reducible, inline] def account (i : ι) : PdaSeedItem ι := .key (.account i)

def bytes (x : Query.Inputs ι) : PdaSeedItem ι → List UInt8
  | .none => []
  | .key k => pubkeyToBytes (k.get x)
  | .u64Ix off => u64ToLeBytes (byteArrayReadU64 x.ix off.toNat)
  | .u64Field i off => u64ToLeBytes (byteArrayReadU64 (x.acct i).data off.toNat)
  | .u64Const v => u64ToLeBytes v

def seedList (x : Query.Inputs ι) : PdaSeedItem ι → List ByteArray
  | .none => []
  | item => [ByteArray.mk (item.bytes x).toArray]

theorem flattenSeedBytes_seedList (item : PdaSeedItem ι) (x : Query.Inputs ι) :
    flattenSeedBytes (item.seedList x) = item.bytes x := by
  cases item with
  | none => rfl
  | key _ => simp [seedList, flattenSeedBytes]
  | u64Ix _ => simp [seedList, flattenSeedBytes]
  | u64Field _ _ => simp [seedList, flattenSeedBytes]
  | u64Const _ => simp [seedList, flattenSeedBytes]

def fits (x : Query.Inputs ι) : PdaSeedItem ι → Prop
  | .none => True
  | .key k => k.fits x
  | .u64Ix off => off.toNat + 8 ≤ (UInt64.ofNat x.ix.size).toNat
  | .u64Field i off => Query.Fits x i off 8
  | .u64Const _ => True

def ptrAbove (p : Query.Cursor ι) (sp : UInt64) : PdaSeedItem ι → Prop
  | .none => True
  | .key k => sp.toNat ≤ (k.ptr p).toNat ∧ (k.ptr p).toNat + 32 ≤ 2 ^ 64
  | .u64Ix off => sp.toNat ≤ (p.ix.ptr + off).toNat ∧ (p.ix.ptr + off).toNat + 8 ≤ 2 ^ 64
  | .u64Field i off =>
    sp.toNat ≤ (AccountView.dataPtr (p.slot i) + off).toNat ∧
    (AccountView.dataPtr (p.slot i) + off).toNat + 8 ≤ 2 ^ 64
  | .u64Const _ => True

@[inline] def pair (p : Query.Cursor ι) (emptyPtr constSlot : Ptr) : PdaSeedItem ι → Ptr × UInt64
  | .none => (emptyPtr, 0)
  | .key k => (k.ptr p, 32)
  | .u64Ix off => (p.ix.ptr + off, 8)
  | .u64Field i off => (AccountView.dataPtr (p.slot i) + off, 8)
  | .u64Const _ => (constSlot, 8)

@[inline] def constVal : PdaSeedItem ι → UInt64
  | .u64Const v => v
  | _ => 0

end PdaSeedItem

namespace PdaSeeds
variable {ι : Type}

/-- The concatenated seed bytes, without a bump. -/
def flatBytes (seeds : PdaSeeds ι) (x : Query.Inputs ι) : List UInt8 :=
  u32ToLeBytes seeds.tag ++ seeds.seed1.bytes x ++ seeds.seed2.bytes x ++ seeds.seed3.bytes x

def fits (seeds : PdaSeeds ι) (x : Query.Inputs ι) : Prop :=
  seeds.prog.fits x ∧ seeds.seed1.fits x ∧ seeds.seed2.fits x ∧ seeds.seed3.fits x

def ptrsAbove (seeds : PdaSeeds ι) (p : Query.Cursor ι) (sp : UInt64) : Prop :=
  (sp.toNat ≤ (seeds.prog.ptr p).toNat ∧ (seeds.prog.ptr p).toNat + 32 ≤ 2 ^ 64) ∧
  seeds.seed1.ptrAbove p sp ∧ seeds.seed2.ptrAbove p sp ∧ seeds.seed3.ptrAbove p sp

end PdaSeeds

/-- The canonical address bytes and bump of the seeds: the first valid address in the search over the bumps 255 down
    to 1. `none` means that this search found nothing. The runtime does not try bump 0, so `none` says nothing
    about it. -/
@[irreducible] def PdaSeeds.canonical {ι : Type} (seeds : PdaSeeds ι) (x : Query.Inputs ι) :
    Option (List UInt8 × UInt8) :=
  tryFindPda (seeds.flatBytes x) (pubkeyToBytes (seeds.prog.get x))

/-- An 8-byte write to account `i` at `off` does not overlap the seed. -/
def PdaSeedItem.apartFrom {ι : Type} [DecidableEq ι] (i : ι) (off : UInt64) : PdaSeedItem ι → Bool
  | .u64Field j o => j != i || o.toNat + 8 <= off.toNat || off.toNat + 8 <= o.toNat
  | .key (.field j o) => j != i || o.toNat + 32 <= off.toNat || off.toNat + 8 <= o.toNat
  | _ => true

/-- 8-byte writes to account `i` at the offsets `offs` do not overlap a seed.
    `rfl` proves this for constant offsets. -/
def PdaSeeds.apartFrom {ι : Type} [DecidableEq ι] (seeds : PdaSeeds ι) (i : ι) (offs : List UInt64) : Bool :=
  offs.all fun off => seeds.seed1.apartFrom i off && seeds.seed2.apartFrom i off && seeds.seed3.apartFrom i off

end LeanSVM.Verify.DslPdaExt

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslPdaExt."
