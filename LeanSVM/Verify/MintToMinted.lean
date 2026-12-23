import LeanSVM.Verify.TokenLayout
import LeanSVM.Verify.TransactionHandlerAccepted

/-!
# What an accepted `MintTo` did, from what a successful call says

`minted_of_answered`: the token program accepted and the chain holds what it left (`Answered`), so the tokens are
there (`Minted`). `of_accepted_call` takes the form that `Handler.accepted_call` and `Handler.accepted_signed` give.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.SplMintTo
open LeanSVM LeanSVM.CPI LeanSVM.Verify

/-- The token program accepted a `MintTo` and the chain `c'` holds what it left, so the tokens are there. -/
theorem minted_of_answered {c c' : Chain} {mem mem' : UInt64 → UInt8} {inv : CpiInvocation} {mint dst auth : Pubkey}
    {amount : UInt64} (presents : Presents mem inv splTokenProgId (data amount) (accounts mint dst auth) c)
    (apart : [mint, dst, auth].Nodup) (accepted : defaultCpiHandler mem inv = (0, mem'))
    (answered : Answered mem' inv splTokenProgId (accounts mint dst auth) c c') :
    Minted c c' mint dst auth amount := by
  obtain ⟨m, d, a, s⟩ := shown presents
  obtain ⟨-, ready, writes⟩ := inverted s apart accepted
  have mMember : m ∈ inv.infos := by
    rw [s.infos]
    exact List.mem_cons_self
  have dMember : d ∈ inv.infos := by
    rw [s.infos]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  have mintLen : m.dataLen.toNat = 82 := s.mintAt.size.trans ready.mintAccount.2
  have dstLen : d.dataLen.toNat = 165 := s.dstAt.size.trans ready.destination.2.1
  have differKeys : memReadPubkey mem m.keyPtr ≠ memReadPubkey mem d.keyPtr := by
    rw [s.mintAt.key, s.dstAt.key]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at apart
    exact apart.1.1
  have mPlaced := presents.placed mMember
  have dPlaced := presents.placed dMember
  have between := presents.disjoint mMember dMember differKeys
  have sixteen : (16 : UInt64).toNat = 16 := rfl
  have eight : (8 : UInt64).toNat = 8 := rfl
  have thirtytwo : (32 : UInt64).toNat = 32 := rfl
  have sixtyfour : (64 : UInt64).toNat = 64 := rfl
  have thirtysix : (36 : UInt64).toNat = 36 := rfl
  have floor : 64 ≤ ACC_MEM_LO.toNat := by decide
  have mSlot := presents.slots m mMember
  have dSlot := presents.slots d dMember
  have mHigh := mSlot.high
  have dHigh := dSlot.high
  have mLow := mSlot.low
  have dLow := dSlot.low
  have mData : m.dataPtr.toNat = m.lamportsPtr.toNat + 16 := by
    rw [mSlot.data, u64_add_toNat_noWrap (by omega), sixteen]
  have dData : d.dataPtr.toNat = d.lamportsPtr.toNat + 16 := by
    rw [dSlot.data, u64_add_toNat_noWrap (by omega), sixteen]
  have supplyAt : (m.dataPtr + 36).toNat = m.lamportsPtr.toNat + 52 := by
    rw [u64_add_toNat_noWrap (by omega), mData, thirtysix]
  have balanceAt : (d.dataPtr + 64).toNat = d.lamportsPtr.toNat + 80 := by
    rw [u64_add_toNat_noWrap (by omega), dData, sixtyfour]
  have untouched : ∀ x : Ptr,
      (x.toNat < m.lamportsPtr.toNat + 52 ∨ m.lamportsPtr.toNat + 60 ≤ x.toNat) →
      (x.toNat < d.lamportsPtr.toNat + 80 ∨ d.lamportsPtr.toNat + 88 ≤ x.toNat) → mem' x = mem x := by
    intro x first second
    have one : ¬ inSpan (m.dataPtr + 36) 8 x := fun within => by
      unfold inSpan at within
      omega
    have two : ¬ inSpan (d.dataPtr + 64) 8 x := fun within => by
      unfold inSpan at within
      omega
    rw [writes, memWriteU64_outside _ _ _ _ (by omega) two, memWriteU64_outside _ _ _ _ (by omega) one]
  have mKey : m.keyPtr.toNat = m.lamportsPtr.toNat - 64 := by
    rw [mSlot.key, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), sixtyfour]
  have dKey : d.keyPtr.toNat = d.lamportsPtr.toNat - 64 := by
    rw [dSlot.key, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), sixtyfour]
  have separate := separate presents mMember dMember differKeys mintLen dstLen
  have left : ∀ (i : Nat) (k : Pubkey) (info : CpiAccountInfo),
      (SplMintTo.accounts mint dst auth)[i]? = some (k, true, false) → inv.infos[i]? = some info →
      (c.acctOrEmpty k).owner = splTokenProgId → info ∈ inv.infos →
      (∀ x : Ptr, inSpan (info.lamportsPtr + 8) 8 x → mem' x = mem x) → (info.lamportsPtr + 8).toNat + 8 ≤ 2 ^ 64 →
      CpiAccountSnapshot.of (c'.acctOrEmpty k) = { cpiSnapshot mem' info with key := pubkeyToBytes k } :=
    fun i k info declared here owned member same fits => by
      refine answered i _ info declared here rfl owned ?_
      exact (SplTokenSpecs.memReadU64_eq_of_span fits same).trans (presents.lengths info member).symm
  have lenAt : ∀ info : CpiAccountInfo, info.lamportsPtr.toNat + 16 + info.dataLen.toNat < 2 ^ 64 →
      (info.lamportsPtr + 8).toNat = info.lamportsPtr.toNat + 8 := fun info high => by
    rw [u64_add_toNat_noWrap (by omega), eight]
  have mLen := lenAt m mHigh
  have dLen := lenAt d dHigh
  have mintNow := left 0 mint m rfl (s.infos ▸ rfl)
    ready.mintAccount.1 mMember
    (fun x within => by
      unfold inSpan at within
      exact untouched x (by omega) (by omega)) (by omega)
  have dstNow := left 1 dst d rfl (s.infos ▸ rfl)
    ready.destination.1 dMember
    (fun x within => by
      unfold inSpan at within
      exact untouched x (by omega) (by omega)) (by omega)
  have keyKept : ∀ (info : CpiAccountInfo) (k : Pubkey), memReadPubkey mem info.keyPtr = k →
      info.keyPtr.toNat + 32 ≤ 2 ^ 64 →
      (∀ x : Ptr, inSpan info.keyPtr 32 x → mem' x = mem x) →
      memReadBytes mem' info.keyPtr 32 = pubkeyToBytes k := fun info k is fits same => by
    rw [← is, ← memReadBytes_32_eq_pubkeyToBytes_mem]
    refine DslPdaExt.memReadBytes_congr 32 fun i lt => same _ ?_
    have offset : (UInt64.ofNat i).toNat = i := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    unfold inSpan
    rw [u64_add_toNat_noWrap (by omega), offset, thirtytwo]
    omega
  have mintKey := keyKept m mint s.mintAt.key (by omega) fun x within => by
    unfold inSpan at within
    exact untouched x (by omega) (by omega)
  have dstKey := keyKept d dst s.dstAt.key (by omega) fun x within => by
    unfold inSpan at within
    exact untouched x (by omega) (by omega)
  refine SplMintTo.minted presents apart accepted s.infos separate (mintNow.trans ?_) (dstNow.trans ?_)
  · unfold cpiSnapshot
    rw [mintKey]
  · unfold cpiSnapshot
    rw [dstKey]

/-- A call of a handler that minted: what `Handler.accepted_call` and `Handler.accepted_signed` give, for a `MintTo`.
`c₁` is the chain at the time of the call, after the handler's writes. -/
theorem of_accepted_call {pid mint dst auth : Pubkey} {amount : UInt64}
    {writes : List (Pubkey × HandlerContract.Contract.Words)} {c c' : Chain} (apart : [mint, dst, auth].Nodup)
    (call : AcceptedCall defaultCpiHandler splTokenProgId (data amount) (accounts mint dst auth) pid writes c c') :
    ∃ c₁, Wrote c c₁ pid writes ∧ Minted c₁ c' mint dst auth amount := by
  obtain ⟨c₁, mem, inv, mem', wrote, presents, accepted, answered⟩ := call
  exact ⟨c₁, wrote, minted_of_answered presents apart accepted answered⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.SplMintTo."

end LeanSVM.Verify.SplMintTo
