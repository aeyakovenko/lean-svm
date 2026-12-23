import LeanSVM.Verify.MintToAccepted
import LeanSVM.Verify.TransactionHandlerAccepted
import LeanSVM.Verify.TransactionHandlerSignedWorksTest

/-!
`Handler.works_signed` with a real called program: the classic token program as `defaultCpiHandler` models it. The pool
of `TransactionHandlerSignedTest` mints its rewards, with the pool's address as the mint authority. All premises hold
on a concrete chain: the instruction is a step of the transaction model and it made the `MintTo`.
`Handler.accepted_signed` then reads the other way: the step succeeded, so the token program accepted and the tokens
are there.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.TransactionHandlerMintWorksTest

open LeanSVM LeanSVM.CPI LeanSVM.Verify ConstructiveChainAuto TxForward HandlerContract
open LeanSVM.Verify.Query LeanSVM.Verify.CallRecord LeanSVM.Verify.DslBoundCpiExt
open LeanSVM.Verify.VerifiedHandler (prefixIndex)
open LeanSVM.Verify.TransactionHandlerSignedTest LeanSVM.Verify.TransactionHandlerSignedWorksTest
open LeanSVM.Verify.DslPdaExt LeanSVM.Verify.VerifiedHandler

private def programId : Pubkey := ⟨1, 0, 0, 0⟩
private def pool : Pubkey := ⟨11, 0, 0, 0⟩
private def mint : Pubkey := ⟨13, 0, 0, 0⟩
private def dst : Pubkey := ⟨14, 0, 0, 0⟩

/-- The address of `pool` with number 5, at bump 255. -/
private def pda : Pubkey := ⟨5734459557553534251, 5184284971611924122, 13982338523880286995, 17409046322433086968⟩

/-- The amount due, minted from the mint (2) to the staking account (3), signed for account 1. -/
def mintRewards : BoundCpiSpecExt (Fin 5) UInt64 Unit :=
  .unsigned (.const splTokenProgId) 4 256 16
    (fun due _ _ => IxBytes.u8 7 (IxBytes.u64 due IxBytes.nil))
    (fun _ _ _ => BoundEntries.cons 2 true false (BoundEntries.cons 3 true false
      (BoundEntries.cons 1 false true BoundEntries.nil)))

private def account (key holder : Pubkey) (data : List UInt8) (executable : Bool := false) : ChainAcct :=
  { key, owner := holder, lamports := 1, data := ByteArray.mk data.toArray, executable }

/-- A mint whose authority is `pda`, with supply 100. -/
private def mintData : List UInt8 :=
  [1, 0, 0, 0] ++ pubkeyToBytes pda ++ u64ToLeBytes 100 ++ [6, 1] ++ List.replicate 36 0

/-- A token account of `mint` with 3 tokens. -/
private def dstData : List UInt8 :=
  pubkeyToBytes mint ++ pubkeyToBytes pool ++ u64ToLeBytes 3 ++ List.replicate 36 0 ++ [1] ++ List.replicate 56 0

private def holdings : List ChainAcct :=
  [account pool programId (u64ToLeBytes 5 ++ u64ToLeBytes 40 ++ u64ToLeBytes 0 ++ [255] ++ List.replicate 7 0),
   account pda ⟨0, 0, 0, 0⟩ [], account mint splTokenProgId mintData, account dst splTokenProgId dstData,
   account splTokenProgId ⟨2, 0, 0, 0⟩ [] true]

private def chain : Chain :=
  { slot := 100
    accts := fun k => holdings.find? (·.key == k)
    keysConsistent := fun k a found => by
      have := List.find?_some found
      exact beq_iff_eq.mp this }

private def metas : List TxAccMeta :=
  [{ key := pool, isWritable := true }, { key := pda, isWritable := false }, { key := mint, isWritable := true },
   { key := dst, isWritable := true }, { key := splTokenProgId, isWritable := false }]

private def packet : ByteArray := ByteArray.mk #[2]

private def entrypoint : Ptr → SolanaM Unit :=
  Handler.signedEntry gate startEpoch mintRewards getClockSlot (fun due _ _ => due != 0)

private def deployment : Deployment :=
  { progId := programId, entrypoint, isOffCurve := fun _ => False, isProgPda := fun _ => False,
    userSigns := fun _ => True, pdaSigns := fun _ => False }

private theorem sized : Handler.WellSized mintRewards := by
  refine ⟨by decide, fun _ _ _ => ?_, by decide, fun _ _ _ => ?_, fun _ _ _ => ?_, rfl⟩
  · change 9 ≤ 16
    decide
  all_goals
    simp only [mintRewards, BoundCpiSpecExt.unsigned]
    decide

/-- The token program accepts the `MintTo` of the rewards on any chain that has the mint and the account as here. -/
private theorem token_accepts (c : Chain) (mintSame : c.acctOrEmpty mint = chain.acctOrEmpty mint)
    (dstSame : c.acctOrEmpty dst = chain.acctOrEmpty dst) (authSame : c.acctOrEmpty pda = chain.acctOrEmpty pda) :
    Accepts defaultCpiHandler splTokenProgId (SplMintTo.data 40) (SplMintTo.accounts mint dst pda) c := by
  intro mem inv shown
  have apart : [mint, dst, pda].Nodup := by decide
  have ready : SplMintTo.MintReady c mint dst pda 40 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold IsTokenAccount
      rw [dstSame]
      decide +kernel
    all_goals
      simp only [mintSame, dstSame]
      decide +kernel
  obtain ⟨m, d, a, s⟩ := SplMintTo.shown shown
  obtain ⟨mem', accepted⟩ := SplMintTo.accepted_of_ready shown apart ready fun m' d' a' infos => by
    have declared := shown.privileges
    refine ⟨?_, ?_, ?_⟩
    · refine (declared 0 _ m' rfl ?_).1 rfl
      rw [infos]
      rfl
    · refine (declared 1 _ d' rfl ?_).1 rfl
      rw [infos]
      rfl
    · refine (declared 2 _ a' rfl ?_).2 rfl
      rw [infos]
      rfl
  have writes := (SplMintTo.inverted s apart accepted).2.2
  have member : m ∈ inv.infos ∧ d ∈ inv.infos := by
    rw [s.infos]
    exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
  have mintLen : m.dataLen.toNat = 82 := by
    rw [s.mintAt.size, mintSame]
    decide +kernel
  have dstLen : d.dataLen.toNat = 165 := by
    rw [s.dstAt.size, dstSame]
    decide +kernel
  have small : ∀ info ∈ inv.infos, info.dataLen ≤ MAX_ACCOUNT_DATA_LEN := fun info listed => by
    rw [s.infos] at listed
    have max : MAX_ACCOUNT_DATA_LEN.toNat = 10485760 := rfl
    refine UInt64.le_iff_toNat_le.mpr ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl
    · omega
    · omega
    have empty : info.dataLen.toNat = 0 := by
      rw [s.authAt.size, authSame]
      decide +kernel
    omega
  refine ⟨mem', accepted, shown.within_limits small fun x outside => ?_⟩
  have off : ∀ (info : CpiAccountInfo), info ∈ inv.infos → ∀ (k : Nat), k + 8 ≤ info.dataLen.toNat →
      ¬ inSpan (info.dataPtr + UInt64.ofNat k) 8 x ∧ (info.dataPtr + UInt64.ofNat k).toNat + 8 ≤ 2 ^ 64 :=
    fun info listed k inside => by
      have slot := shown.slots info listed
      have sixteen : (16 : UInt64).toNat = 16 := rfl
      have eight : (8 : UInt64).toNat = 8 := rfl
      have high := slot.high
      have data : info.dataPtr.toNat = info.lamportsPtr.toNat + 16 := by
        rw [slot.data, u64_add_toNat_noWrap (by omega), sixteen]
      have size : k < 2 ^ 64 := by omega
      have at_ : (info.dataPtr + UInt64.ofNat k).toNat = info.dataPtr.toNat + k := by
        have offset : (UInt64.ofNat k).toNat = k := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt size]
        rw [u64_add_toNat_noWrap (by omega), offset]
      refine ⟨fun within => outside info listed ?_, by omega⟩
      unfold inSpan at within
      unfold inSpanNat
      omega
  obtain ⟨one, oneFits⟩ := off m member.1 36 (by omega)
  obtain ⟨two, twoFits⟩ := off d member.2 64 (by omega)
  rw [show UInt64.ofNat 36 = 36 from rfl] at one oneFits
  rw [show UInt64.ofNat 64 = 64 from rfl] at two twoFits
  rw [writes, memWriteU64_outside _ _ _ _ twoFits two, memWriteU64_outside _ _ _ _ oneFits one]

/-- The same run as `mints`, keeping the handler of the calls. -/
private theorem mints_ran : ∃ made c', EntryStep deployment chain (.ours metas [] packet [made]) c' ∧
    RanWith defaultCpiHandler entrypoint chain metas [] packet programId c' [made] := by
  have signed : ExtendedSignerOk deployment.isOffCurve deployment.userSigns deployment.pdaSigns [] :=
    fun _ no => nomatch no
  have bounds : AgaveTxBounds chain metas [] packet := by
    unfold AgaveTxBounds
    decide +kernel
  have key : gate.key.get (trailingInputs chain metas [] packet programId (prefixIndex 5 (by decide)) 5) = pda := by
    decide +kernel
  have signerKey : (trailingInputs chain metas [] packet programId (prefixIndex 5 (by decide)) 5).key 1 = pda := by
    decide +kernel
  have done := Handler.works_signed (c := chain) (ms := metas) (sg := []) (ix := packet) (authority := gate)
    startEpoch (call := mintRewards) (when_ := fun due _ _ => due != 0) (dupErr := Err.invalidAccountData)
    (owned := rfl) (unsigned := fun _ _ _ => rfl) (safe _) (bounded _) sized deployment
    (cpi := defaultCpiHandler) (linked := []) (returns := fun _ _ => none)
    (defaultCpiHandler_satisfies_cpiPolicyNested _) unlinked_nil rfl signed bounds
    (by decide) (by decide) (by decide) (v := (40 : UInt64)) (new := ())
    (bounded_pool _ (by decide +kernel)) (by decide +kernel)
    (sat_pool _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (fun _ no => nomatch no) rfl rfl
    (fun _ => by
      change Handler.CanCall (trailingInputs chain metas [] packet programId (prefixIndex 5 (by decide)) 5)
        [gate.key.get (trailingInputs chain metas [] packet programId (prefixIndex 5 (by decide)) 5)]
        splTokenProgId mintRewards 40 100 ()
      rw [key]
      refine ⟨by decide +kernel, by decide +kernel, fun e member wants => ?_, fun e member wants => ?_⟩
      all_goals
        change e ∈ [(2, true, false), (3, true, false), (1, false, true)] at member
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl | rfl
      all_goals
        first
          | exact absurd wants (by decide)
          | decide +kernel)
    (fun _ c₁ wrote => by
      have accounts : ((mintRewards.entries 40 chain.slot ()).list.map fun e =>
          ((trailingInputs chain metas [] packet deployment.progId (prefixIndex 5 (by decide)) 5).key e.1, e.2)) =
            SplMintTo.accounts mint dst pda := by decide +kernel
      rw [accounts]
      have kept : ∀ k, k ≠ pool → c₁.acctOrEmpty k = chain.acctOrEmpty k := fun k other =>
        wrote.others k fun listed => other (by
          have same : (List.ofFn fun i => ((trailingInputs chain metas [] packet deployment.progId
              (prefixIndex 5 (by decide)) 5).key ((startEpoch chain.slot).targets i),
              ((startEpoch chain.slot).fields i 40 chain.slot ()).words)).map Prod.fst = [pool] := by decide +kernel
          rw [same] at listed
          exact List.mem_singleton.mp listed)
      exact token_accepts c₁ (kept _ (by decide)) (kept _ (by decide)) (kept _ (by decide)))
  obtain ⟨calls, c', step, called, -, post, run, recorded, held⟩ := done
  obtain ⟨made, one, -⟩ := called
  subst one
  refine ⟨made, c', step, _, post, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    defaultCpiHandler_satisfies_cpiPolicyNested _, unlinked_nil, run, held, recorded⟩

/-- Rewards are due: the instruction is a step of the transaction model, and it made the `MintTo`, signed for the
pool's address, under `defaultCpiHandler`. -/
theorem mints : ∃ made c', EntryStep deployment chain (.ours metas [] packet [made]) c' := by
  obtain ⟨made, c', step, -⟩ := mints_ran
  exact ⟨made, c', step⟩

/-- The token program accepted a `MintTo` of 40 and the chain holds what it left, so the tokens are there. -/
private theorem tokens {c₁ c' : Chain} {mem mem' : Ptr → UInt8} {inv : CpiInvocation}
    (mintSame : c₁.acctOrEmpty mint = chain.acctOrEmpty mint) (dstSame : c₁.acctOrEmpty dst = chain.acctOrEmpty dst)
    (presents : Presents mem inv splTokenProgId (SplMintTo.data 40) (SplMintTo.accounts mint dst pda) c₁)
    (accepted : defaultCpiHandler mem inv = (0, mem'))
    (answered : Answered mem' inv splTokenProgId (SplMintTo.accounts mint dst pda) c₁ c') :
    Minted c₁ c' mint dst pda 40 := by
  have apart : [mint, dst, pda].Nodup := by decide
  obtain ⟨m, d, a, s⟩ := SplMintTo.shown presents
  have writes := (SplMintTo.inverted s apart accepted).2.2
  have mMember : m ∈ inv.infos := by
    rw [s.infos]
    exact List.mem_cons_self
  have dMember : d ∈ inv.infos := by
    rw [s.infos]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  have mintLen : m.dataLen.toNat = 82 := by
    rw [s.mintAt.size, mintSame]
    decide +kernel
  have dstLen : d.dataLen.toNat = 165 := by
    rw [s.dstAt.size, dstSame]
    decide +kernel
  have mSlot := presents.slots m mMember
  have dSlot := presents.slots d dMember
  have differ : m.lamportsPtr ≠ d.lamportsPtr := fun same => by
    have keys : m.keyPtr = d.keyPtr := by rw [mSlot.key, dSlot.key, same]
    have equal : mint = dst := by rw [← s.mintAt.key, ← s.dstAt.key, keys]
    exact absurd equal (by decide)
  have between := presents.apart m mMember d dMember differ
  have sixteen : (16 : UInt64).toNat = 16 := rfl
  have eight : (8 : UInt64).toNat = 8 := rfl
  have thirtytwo : (32 : UInt64).toNat = 32 := rfl
  have sixtyfour : (64 : UInt64).toNat = 64 := rfl
  have thirtysix : (36 : UInt64).toNat = 36 := rfl
  have floor : 64 ≤ ACC_MEM_LO.toNat := by decide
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
  have disjoint : ∀ (p len q other : UInt64), p.toNat + len.toNat ≤ q.toNat ∨ q.toNat + other.toNat ≤ p.toNat →
      spansDisjoint p len q other := fun _ _ _ _ held => held
  have mKey : m.keyPtr.toNat = m.lamportsPtr.toNat - 64 := by
    rw [mSlot.key, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), sixtyfour]
  have dKey : d.keyPtr.toNat = d.lamportsPtr.toNat - 64 := by
    rw [dSlot.key, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), sixtyfour]
  have mOwner : m.ownerPtr.toNat = m.lamportsPtr.toNat - 32 := by
    rw [mSlot.owner, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), thirtytwo]
  have dOwner : d.ownerPtr.toNat = d.lamportsPtr.toNat - 32 := by
    rw [dSlot.owner, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), thirtytwo]
  have mintData_ : (82 : UInt64).toNat = 82 := rfl
  have dstData_ : (165 : UInt64).toNat = 165 := rfl
  have separate : SplMintTo.Separate m d := by
    refine ⟨by omega, by omega, ⟨by omega, by omega⟩, ⟨disjoint _ _ _ _ (by omega), ?_, ?_⟩,
      ⟨disjoint _ _ _ _ (by omega), ?_, ?_⟩⟩
    all_goals
      exact ⟨disjoint _ _ _ _ (by omega), disjoint _ _ _ _ (by omega), disjoint _ _ _ _ (by omega)⟩
  have left : ∀ (i : Nat) (k : Pubkey) (info : CpiAccountInfo),
      (SplMintTo.accounts mint dst pda)[i]? = some (k, true, false) → inv.infos[i]? = some info →
      (∀ (j : Nat) b, (SplMintTo.accounts mint dst pda)[j]? = some b → b.1 = k → j = i) →
      (c₁.acctOrEmpty k).owner = splTokenProgId → info ∈ inv.infos →
      CpiAccountSnapshot.of (c'.acctOrEmpty k) = { cpiSnapshot mem' info with key := pubkeyToBytes k } :=
    fun i k info declared here once owned member => by
      refine answered i _ info declared here rfl once owned ?_
      have slot := presents.slots info member
      have entry := slot.entry
      have top : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      have at16 : (info.infoPtr + 16).toNat = info.infoPtr.toNat + 16 := by
        rw [u64_add_toNat_noWrap (by omega), sixteen]
      refine (SplTokenSpecs.memReadU64_eq_of_span (by omega) fun x within => ?_).trans (presents.stored info member)
      unfold inSpan at within
      exact untouched x (by omega) (by omega)
  have mintNow := left 0 mint m rfl (s.infos ▸ rfl) (fun j b held same => by
      match j, held with
      | 0, _ => rfl
      | 1, held =>
        obtain rfl := Option.some.inj held
        exact absurd same (by decide)
      | 2, held =>
        obtain rfl := Option.some.inj held
        exact absurd same (by decide))
    (by
      rw [mintSame]
      decide +kernel) mMember
  have dstNow := left 1 dst d rfl (s.infos ▸ rfl) (fun j b held same => by
      match j, held with
      | 0, held =>
        obtain rfl := Option.some.inj held
        exact absurd same (by decide)
      | 1, _ => rfl
      | 2, held =>
        obtain rfl := Option.some.inj held
        exact absurd same (by decide))
    (by
      rw [dstSame]
      decide +kernel) dMember
  have keyKept : ∀ (info : CpiAccountInfo) (k : Pubkey), memReadPubkey mem info.keyPtr = k →
      info.keyPtr.toNat + 32 ≤ 2 ^ 64 →
      (∀ x : Ptr, inSpan info.keyPtr 32 x → mem' x = mem x) →
      memReadBytes mem' info.keyPtr 32 = pubkeyToBytes k := fun info k is fits same => by
    rw [← is, ← memReadBytes_32_eq_pubkeyToBytes_mem]
    refine memReadBytes_congr 32 fun i lt => same _ ?_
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

/-- The pool's rewards arrive: the instruction is a step of the transaction model, under `defaultCpiHandler`, and after
it the mint's supply and the destination's balance are 40 higher. -/
theorem mints_tokens : ∃ made c', EntryStep deployment chain (.ours metas [] packet [made]) c' ∧
    Minted chain c' mint dst pda 40 := by
  obtain ⟨made, c', step, ran⟩ := mints_ran
  refine ⟨made, c', step, ?_⟩
  obtain ⟨_, v, new, -, -, -, read, computed, -, -, -, -, -, took⟩ :=
    Handler.accepted_signed (c := chain) (ms := metas) (sg := []) (ix := packet) (authority := gate)
      startEpoch (call := mintRewards) (when_ := fun due _ _ => due != 0) (dupErr := Err.invalidAccountData)
      (owned := rfl) (unsigned := fun _ _ _ => rfl) (safe _) (bounded _) sized
      (by
        unfold AgaveTxBounds
        decide +kernel)
      ran
  have due : v = 40 := by
    have held : (startEpoch chain.slot).read.eval
        (trailingInputs chain metas [] packet programId (prefixIndex 5 (by decide)) 5) = .ok 40 := by rfl
    exact Except.ok.inj (read.symm.trans held)
  subst due
  cases new
  obtain ⟨c₁, mem, inv, mem', wrote, presents, accepted, answered⟩ := took (by decide)
  have accounts : ((mintRewards.entries 40 chain.slot ()).list.map fun e =>
      ((trailingInputs chain metas [] packet programId (prefixIndex 5 (by decide)) 5).key e.1, e.2)) =
        SplMintTo.accounts mint dst pda := by decide +kernel
  have program : (trailingInputs chain metas [] packet programId (prefixIndex 5 (by decide)) 5).key
      mintRewards.progSlot = splTokenProgId := by decide +kernel
  have bytes : (mintRewards.data 40 chain.slot ()).toBytes = SplMintTo.data 40 := by decide +kernel
  rw [accounts, program] at answered
  rw [accounts, program, bytes] at presents
  have kept : ∀ k, k ≠ pool → c₁.acctOrEmpty k = chain.acctOrEmpty k := fun k other =>
    wrote.others k fun listed => other (by
      have same : (List.ofFn fun i => ((trailingInputs chain metas [] packet programId
          (prefixIndex 5 (by decide)) 5).key ((startEpoch chain.slot).targets i),
          ((startEpoch chain.slot).fields i 40 chain.slot ()).words)).map Prod.fst = [pool] := by decide +kernel
      rw [same] at listed
      exact List.mem_singleton.mp listed)
  have minted := tokens (kept _ (by decide)) (kept _ (by decide)) presents accepted answered
  have mintSame := kept mint (by decide)
  have dstSame := kept dst (by decide)
  obtain ⟨destination, mintAccount, allowed, arrived, supply, destinationBytes, mintBytes, lamports⟩ := minted
  unfold IsTokenAccount at destination
  rw [dstSame] at destination arrived destinationBytes lamports
  rw [mintSame] at mintAccount allowed supply mintBytes lamports
  exact ⟨destination, mintAccount, allowed, arrived, supply, destinationBytes, mintBytes, lamports⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.TransactionHandlerMintWorksTest."

end LeanSVM.Verify.TransactionHandlerMintWorksTest
