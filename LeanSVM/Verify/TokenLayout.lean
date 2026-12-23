import LeanSVM.Verify.MintToAccepted

/-!
How the runtime lays out the accounts of a call, as `Presents` says it, in the form the proofs about a token program
use: where the key, owner and data of an account are, that two accounts do not overlap, and with that
`SplMintTo.Separate`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify

open LeanSVM

/-- Where the fields of an account that a call passes are, from its lamports. -/
structure Placed (info : CpiAccountInfo) : Prop where
  low : 64 ≤ info.lamportsPtr.toNat
  key : info.keyPtr.toNat = info.lamportsPtr.toNat - 64
  owner : info.ownerPtr.toNat = info.lamportsPtr.toNat - 32
  data : info.dataPtr.toNat = info.lamportsPtr.toNat + 16
  high : info.lamportsPtr.toNat + 16 + info.dataLen.toNat < 2 ^ 64

variable {mem : Ptr → UInt8} {inv : CpiInvocation} {program : Pubkey} {bytes : List UInt8}
  {accounts : List (Pubkey × Bool × Bool)} {c : Chain}

theorem Presents.placed (shown : Presents mem inv program bytes accounts c) {info : CpiAccountInfo}
    (member : info ∈ inv.infos) : Placed info := by
  have slot := shown.slots info member
  have low := slot.low
  have high := slot.high
  have floor : 0 ≤ ACC_MEM_LO.toNat := Nat.zero_le _
  have far : 64 ≤ ACC_MEM_LO.toNat := by decide
  have back : ∀ off : UInt64, off.toNat ≤ 64 → (info.lamportsPtr - off).toNat = info.lamportsPtr.toNat - off.toNat :=
    fun off small => UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
  have sixteen : (16 : UInt64).toNat = 16 := rfl
  refine ⟨by omega, ?_, ?_, ?_, high⟩
  · rw [slot.key, back 64 (by decide)]
    rfl
  · rw [slot.owner, back 32 (by decide)]
    rfl
  · rw [slot.data, u64_add_toNat_noWrap (by omega), sixteen]

/-- Two accounts of a call with different addresses do not overlap. -/
theorem Presents.disjoint (shown : Presents mem inv program bytes accounts c) {a b : CpiAccountInfo}
    (first : a ∈ inv.infos) (second : b ∈ inv.infos)
    (differ : memReadPubkey mem a.keyPtr ≠ memReadPubkey mem b.keyPtr) :
    a.lamportsPtr.toNat + 16 + a.dataLen.toNat + 72 ≤ b.lamportsPtr.toNat ∨
      b.lamportsPtr.toNat + 16 + b.dataLen.toNat + 72 ≤ a.lamportsPtr.toNat := by
  refine shown.apart a first b second fun same => differ ?_
  rw [(shown.slots a first).key, (shown.slots b second).key, same]

/-- What `SplMintTo.minted` asks about the layout of the mint and the destination. -/
theorem SplMintTo.separate (shown : Presents mem inv program bytes accounts c) {m d : CpiAccountInfo}
    (mint : m ∈ inv.infos) (dst : d ∈ inv.infos) (differ : memReadPubkey mem m.keyPtr ≠ memReadPubkey mem d.keyPtr)
    (mintLen : m.dataLen.toNat = 82) (dstLen : d.dataLen.toNat = 165) : SplMintTo.Separate m d := by
  have pm := shown.placed mint
  have pd := shown.placed dst
  have between := shown.disjoint mint dst differ
  have mLow := pm.low
  have dLow := pd.low
  have mHigh := pm.high
  have dHigh := pd.high
  have mData := pm.data
  have dData := pd.data
  have mKey := pm.key
  have dKey := pd.key
  have mOwner := pm.owner
  have dOwner := pd.owner
  have supplyAt : (m.dataPtr + 36).toNat = m.lamportsPtr.toNat + 52 := by
    have : (36 : UInt64).toNat = 36 := rfl
    rw [u64_add_toNat_noWrap (by omega)]
    omega
  have balanceAt : (d.dataPtr + 64).toNat = d.lamportsPtr.toNat + 80 := by
    have : (64 : UInt64).toNat = 64 := rfl
    rw [u64_add_toNat_noWrap (by omega)]
    omega
  have disjoint : ∀ (p len q other : UInt64), p.toNat + len.toNat ≤ q.toNat ∨ q.toNat + other.toNat ≤ p.toNat →
      spansDisjoint p len q other := fun _ _ _ _ held => held
  have eight : (8 : UInt64).toNat = 8 := rfl
  have thirtytwo : (32 : UInt64).toNat = 32 := rfl
  have mintData : (82 : UInt64).toNat = 82 := rfl
  have dstData : (165 : UInt64).toNat = 165 := rfl
  refine ⟨by omega, by omega, ⟨by omega, by omega⟩, ⟨disjoint _ _ _ _ (by omega), ?_, ?_⟩,
    ⟨disjoint _ _ _ _ (by omega), ?_, ?_⟩⟩
  all_goals
    exact ⟨disjoint _ _ _ _ (by omega), disjoint _ _ _ _ (by omega), disjoint _ _ _ _ (by omega)⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.Placed."
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.Presents."
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.SplMintTo."

end LeanSVM.Verify
