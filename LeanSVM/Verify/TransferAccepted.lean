import LeanSVM.Verify.SplTransferAuto
import LeanSVM.Verify.TokenLayout
import LeanSVM.Verify.TransactionHandlerAccepted
import LeanSVM.Verify.PromiseWords

/-!
# When the classic token program accepts `Transfer`, and what it then did

For a call that shows the token program a source, a destination and an authority (`Presents`), in that order, the three
distinct. For what an accepted call implies (`ready_of_accepted` and what it did) the source may also be its own
authority.

- `ready_of_accepted`: if `defaultCpiHandler` accepts, the chain had what `TransferReady` asks.
- `accepted_of_ready`: with `TransferReady` and the privileges, it accepts.
- `accepts_of_ready`: with the CPI policy and `TransferReady`, for a source that is not wrapped SOL, the call is
  `Accepts`ed, as `meets_calls` asks.
  Wrapped SOL too: `accepts_of_ready_any` in `TransferWrapped`.
- `transferred`: if it accepts and a chain shows the two token accounts as the program left them, that chain has
  `Transferred`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.SplTransfer
open LeanSVM LeanSVM.CPI LeanSVM.Verify
open LeanSVM.Verify.SplTransferAuto LeanSVM.Verify.SplTokenSpecs ConstructiveTokenOpsAuto
open LeanSVM.Verify.DslPdaExt (memReadBytes_congr)
open LeanSVM.Verify.SplMintTo (Of of_snapshot Shows shows_of_bytes pubkey_of_bytes bytes_length bytes_get)

/-- The data of `Transfer`. -/
def data (amount : UInt64) : List UInt8 := 3 :: u64ToLeBytes amount

/-- The accounts of `Transfer`: source and destination writable, the authority signing. -/
def accounts (src dst auth : Pubkey) : List (Pubkey × Bool × Bool) :=
  [(src, true, false), (dst, true, false), (auth, false, true)]

/-- What the token program asks of the accounts before a `Transfer` of `amount`. The mint is the one of the source.
`initialized` also excludes a frozen account, whose state byte is 2. -/
structure TransferReady (c : Chain) (src dst auth : Pubkey) (amount : UInt64) : Prop where
  source : IsTokenAccount c (c.acctOrEmpty src).splMint src
  destination : IsTokenAccount c (c.acctOrEmpty src).splMint dst
  initialized : byteArrayRead (c.acctOrEmpty src).data 108 = 1 ∧ byteArrayRead (c.acctOrEmpty dst).data 108 = 1
  /-- Both wrapped SOL or neither. -/
  native : (c.acctOrEmpty src).splIsNative = 0 ↔ (c.acctOrEmpty dst).splIsNative = 0
  /-- `auth` is the delegate and the allowance covers the amount, or `auth` is not the delegate and owns the source. -/
  allowed : if (c.acctOrEmpty src).splDelegateOpt = 1 ∧ (c.acctOrEmpty src).splDelegate = auth then
    amount ≤ (c.acctOrEmpty src).splDelegatedAmount else (c.acctOrEmpty src).splOwner = auth
  balance : amount ≤ (c.acctOrEmpty src).splAmount
  room : (c.acctOrEmpty dst).splAmount.toNat + amount.toNat < 2 ^ 64
  lamports : (c.acctOrEmpty src).splIsNative ≠ 0 → amount ≤ (c.acctOrEmpty src).lamports ∧
    (c.acctOrEmpty dst).lamports.toNat + amount.toNat < 2 ^ 64

/-- The three accounts of the call, in order. -/
structure Shown (mem : UInt64 → UInt8) (inv : CpiInvocation) (c : Chain) (src dst auth : Pubkey) (amount : UInt64)
    (s d a : CpiAccountInfo) : Prop where
  infos : inv.infos = [s, d, a]
  srcAt : Of mem s c src
  dstAt : Of mem d c dst
  authAt : Of mem a c auth
  token : isSplTokenV1Inv mem inv
  length : inv.dataLen.toNat = 9
  op : mem inv.dataPtr = 3
  amount : memReadU64 mem (inv.dataPtr + 1) = amount
  metas : ∃ m₀ m₁ m₂, decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat = [m₀, m₁, m₂] ∧
    memReadPubkey mem m₀.pubkeyPtr = src ∧ memReadPubkey mem m₁.pubkeyPtr = dst ∧
    memReadPubkey mem m₂.pubkeyPtr = auth
  count : inv.metasLen = 3

theorem shown {mem : UInt64 → UInt8} {inv : CpiInvocation} {c : Chain} {src dst auth : Pubkey} {amount : UInt64}
    (at_ : Presents mem inv splTokenProgId (data amount) (accounts src dst auth) c) :
    ∃ s d a, Shown mem inv c src dst auth amount s d a := by
  have infos := at_.infos
  unfold accounts at infos
  have three_ : inv.infos.length = 3 := by
    have := congrArg List.length infos
    rwa [List.length_map] at this
  obtain ⟨s, d, a, h⟩ : ∃ s d a, inv.infos = [s, d, a] :=
    ⟨_, _, _, List.eq_getElem_of_length_eq_three _ three_⟩
  · rw [h] at infos
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at infos
    have length : inv.dataLen.toNat = 9 := by
      have := congrArg List.length at_.data
      rwa [bytes_length] at this
    have bytes := at_.data
    rw [length] at bytes
    change mem inv.dataPtr :: memReadBytes mem (inv.dataPtr + 1) 8 = 3 :: u64ToLeBytes amount at bytes
    injection bytes with op rest
    have value : memReadU64 mem (inv.dataPtr + 1) = amount := by
      rw [memReadBytes_8_eq_u64ToLeBytes] at rest
      have both : pubkeyToBytes ⟨memReadU64 mem (inv.dataPtr + 1), 0, 0, 0⟩ = pubkeyToBytes ⟨amount, 0, 0, 0⟩ := by
        unfold pubkeyToBytes
        dsimp only
        rw [rest]
      exact congrArg Pubkey.w0 (pubkeyToBytes_injective both)
    have program : memReadPubkey mem inv.progKeyPtr = splTokenProgId := pubkey_of_bytes at_.program
    have token : isSplTokenV1Inv mem inv :=
      ⟨congrArg Pubkey.w0 program, congrArg Pubkey.w1 program, congrArg Pubkey.w2 program,
        congrArg Pubkey.w3 program⟩
    have metas := at_.metas
    unfold accounts at metas
    have metas_ : (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat).length = 3 := by
      have := congrArg List.length metas
      rwa [List.length_map] at this
    obtain ⟨m₀, m₁, m₂, e⟩ : ∃ m₀ m₁ m₂, decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat = [m₀, m₁, m₂] :=
      ⟨_, _, _, List.eq_getElem_of_length_eq_three _ metas_⟩
    · rw [e] at metas
      simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at metas
      have three : inv.metasLen = 3 := by
        have size : ∀ (n : Nat) (p : UInt64), (decodeCpiMetas mem p n).length = n := fun n => by
          induction n with
          | zero => exact fun _ => rfl
          | succ n ih => exact fun p => congrArg (· + 1) (ih (p + 16))
        have := size inv.metasLen.toNat inv.metasPtr
        rw [e] at this
        exact UInt64.toNat_inj.mp this.symm
      exact ⟨s, d, a, h, of_snapshot infos.1, of_snapshot infos.2.1, of_snapshot infos.2.2, token, length, op, value,
        ⟨m₀, m₁, m₂, e, pubkey_of_bytes metas.1.1, pubkey_of_bytes metas.2.1.1, pubkey_of_bytes metas.2.2.1⟩, three⟩

/-- Each account of the instruction is found by its key. The source may be its own authority: the third one found is
then the source. -/
theorem resolved {mem : UInt64 → UInt8} {inv : CpiInvocation} {c : Chain} {src dst auth : Pubkey} {amount : UInt64}
    {s d a : CpiAccountInfo} (h : Shown mem inv c src dst auth amount s d a) (differ : src ≠ dst) (other : dst ≠ auth)
    (pointer : inv.metasPtr ≠ 0) :
      ∃ r, resolveDefaultCpiInfos mem inv = some [s, d, r] ∧ memReadPubkey mem r.keyPtr = auth ∧
      (src ≠ auth → r = a) := by
  obtain ⟨m₀, m₁, m₂, metas, k₀, k₁, k₂⟩ := h.metas
  have eq (p q : UInt64) (j k : Pubkey) (hp : memReadPubkey mem p = j) (hq : memReadPubkey mem q = k) :
      memEq32 mem p q = decide (j = k) := by
    rw [Bool.eq_iff_iff, memEq32_iff_memReadPubkey, hp, hq, decide_eq_true_iff]
  by_cases own : src = auth
  · have mine : memReadPubkey mem s.keyPtr = auth := h.srcAt.key.trans own
    refine ⟨s, ?_, mine, fun not => absurd own not⟩
    unfold resolveDefaultCpiInfos
    rw [metas, h.infos, h.count]
    have no : (((3 : UInt64) != 0 && inv.metasPtr == 0) || decide ((3 : UInt64) > 255)) = false := by
      rw [beq_eq_false_iff_ne.mpr pointer]
      decide
    rw [no]
    simp only [Bool.false_eq_true, ↓reduceIte, resolveCpiMetaInfos, List.find?_cons,
      eq _ _ _ _ h.srcAt.key k₀, eq _ _ _ _ h.srcAt.key k₁, eq _ _ _ _ h.dstAt.key k₁, eq _ _ _ _ h.srcAt.key k₂,
      decide_true, decide_eq_false differ, decide_eq_true own]
  · refine ⟨a, ?_, h.authAt.key, fun _ => rfl⟩
    unfold resolveDefaultCpiInfos
    rw [metas, h.infos, h.count]
    have no : (((3 : UInt64) != 0 && inv.metasPtr == 0) || decide ((3 : UInt64) > 255)) = false := by
      rw [beq_eq_false_iff_ne.mpr pointer]
      decide
    rw [no]
    simp only [Bool.false_eq_true, ↓reduceIte, resolveCpiMetaInfos, List.find?_cons,
      eq _ _ _ _ h.srcAt.key k₀, eq _ _ _ _ h.srcAt.key k₁, eq _ _ _ _ h.dstAt.key k₁, eq _ _ _ _ h.srcAt.key k₂,
      eq _ _ _ _ h.dstAt.key k₂, eq _ _ _ _ h.authAt.key k₂, decide_true, decide_eq_false differ,
      decide_eq_false own, decide_eq_false other]

/-! ### Accepted and ready -/

/-- The fields of a token account, read from memory. -/
structure Words (mem : UInt64 → UInt8) (info : CpiAccountInfo) (a : ChainAcct) : Prop where
  mint : memReadPubkey mem info.dataPtr = a.splMint
  owner : memReadPubkey mem (info.dataPtr + 32) = a.splOwner
  amount : memReadU64 mem (info.dataPtr + 64) = a.splAmount
  delegateOpt : memReadU32 mem (info.dataPtr + 72) = a.splDelegateOpt
  delegate : memReadPubkey mem (info.dataPtr + 76) = a.splDelegate
  state : mem (info.dataPtr + 108) = byteArrayRead a.data 108
  native : memReadU32 mem (info.dataPtr + 109) = a.splIsNative
  allowance : memReadU64 mem (info.dataPtr + 121) = a.splDelegatedAmount

/-- A token account of 165 bytes shows its fields. -/
theorem words {mem : UInt64 → UInt8} {c : Chain} {k : Pubkey} {info : CpiAccountInfo}
    (of_ : Of mem info c k) (size : (c.acctOrEmpty k).data.size = 165) : Words mem info (c.acctOrEmpty k) := by
  have zero := of_.bytes.readPubkey 0 (by omega)
  rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] at zero
  exact ⟨zero, of_.bytes.readPubkey 32 (by omega), of_.bytes.read64 64 (by omega), of_.bytes.read32 72 (by omega),
    of_.bytes.readPubkey 76 (by omega), of_.bytes.read 108 (by omega), of_.bytes.read32 109 (by omega),
    of_.bytes.read64 121 (by omega)⟩

/-- Comparing two keys in memory is comparing the keys that are there. -/
theorem pubkey_eq {mem : UInt64 → UInt8} {p q : UInt64} {j k : Pubkey} (first : memReadPubkey mem p = j)
    (second : memReadPubkey mem q = k) : memEq32 mem p q = decide (j = k) := by
  rw [Bool.eq_iff_iff, memEq32_iff_memReadPubkey, first, second, decide_eq_true_iff]

/-- The destination's balance is not among the bytes that the debit of the source writes. -/
private theorem dst_after_debit {mem : UInt64 → UInt8} {s d a : CpiAccountInfo} {amount value : UInt64}
    (g : SplHandlerGeom s d) :
    memReadU64 (memWriteU64 (splDelegateMem mem s a amount) (s.dataPtr + 64) value) (d.dataPtr + 64) =
      memReadU64 mem (d.dataPtr + 64) := by
  have eight : (8 : UInt64).toNat = 8 := rfl
  have wide : (65 : UInt64).toNat = 65 := rfl
  have src := g.srcData
  have first : (s.dataPtr + 64).toNat + 8 ≤ 2 ^ 64 := by omega
  have apart : spansDisjoint (s.dataPtr + 64) 8 (d.dataPtr + 64) 8 := by
    have := g.sd
    unfold spansDisjoint at this ⊢
    omega
  rw [memReadU64_writeU64_disjoint _ _ _ _ first g.dstData apart]
  refine memReadU64_eq_of_span g.dstData fun x hx => splDelegateMem_frame g.srcData x (fun inside => ?_)
    (fun inside => ?_)
  all_goals
    refine not_inSpan_of_spansDisjoint g.sd hx ?_
    have at72 : (s.dataPtr + 72).toNat = (s.dataPtr + 64).toNat + 8 := by
      have split : s.dataPtr + 72 = s.dataPtr + 64 + 8 := by
        rw [u64_add_assoc]
        rfl
      rw [split, u64_add_toNat_noWrap (by omega), eight]
    have at121 : (s.dataPtr + 121).toNat = (s.dataPtr + 64).toNat + 57 := by
      have : (57 : UInt64).toNat = 57 := rfl
      have split : s.dataPtr + 121 = s.dataPtr + 64 + 57 := by
        rw [u64_add_assoc]
        rfl
      rw [split, u64_add_toNat_noWrap (by omega), this]
    unfold inSpan at inside ⊢
    try unfold inSpanNat at inside
    omega

/-- The source and the destination do not overlap, as `Presents` lays them out. -/
theorem geometry {mem : UInt64 → UInt8} {inv : CpiInvocation} {c : Chain} {src dst auth : Pubkey} {amount : UInt64}
    {s d a : CpiAccountInfo} (at_ : Presents mem inv splTokenProgId (data amount) (accounts src dst auth) c)
    (h : Shown mem inv c src dst auth amount s d a) (differ : src ≠ dst)
    (srcLen : s.dataLen.toNat = 165) (dstLen : d.dataLen.toNat = 165) : SplHandlerGeom s d := by
  have srcMember : s ∈ inv.infos := h.infos ▸ List.mem_cons_self
  have dstMember : d ∈ inv.infos := h.infos ▸ List.mem_cons_of_mem _ List.mem_cons_self
  have keys : memReadPubkey mem s.keyPtr ≠ memReadPubkey mem d.keyPtr := by
    rw [h.srcAt.key, h.dstAt.key]
    exact differ
  have ps := at_.placed srcMember
  have pd := at_.placed dstMember
  have between := at_.disjoint srcMember dstMember keys
  have sHigh := ps.high
  have dHigh := pd.high
  have sData := ps.data
  have dData := pd.data
  have at64 : ∀ p : UInt64, p.toNat + 64 < 2 ^ 64 → (p + 64).toNat = p.toNat + 64 := fun p fits => by
    have : (64 : UInt64).toNat = 64 := rfl
    rw [u64_add_toNat_noWrap (by omega), this]
  have srcAt := at64 s.dataPtr (by omega)
  have dstAt := at64 d.dataPtr (by omega)
  have eight : (8 : UInt64).toNat = 8 := rfl
  have wide : (65 : UInt64).toNat = 65 := rfl
  refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    unfold spansDisjoint
    omega

/-- What an accepted call passed, at the level of the memory, and what it wrote. -/
theorem inverted {mem mem' : UInt64 → UInt8} {inv : CpiInvocation} {c : Chain} {src dst auth : Pubkey}
    {amount : UInt64} {s d a : CpiAccountInfo} (at_ : Presents mem inv splTokenProgId (data amount)
      (accounts src dst auth) c) (h : Shown mem inv c src dst auth amount s d a) (differ : src ≠ dst)
      (other : dst ≠ auth)
    (accepted : defaultCpiHandler mem inv = (0, mem')) :
    TransferReady c src dst auth amount ∧ mem' = splTransferResultMem mem s d a amount := by
  have long : inv.dataLen ≥ 9 := UInt64.le_iff_toNat_le.mpr (by
    rw [h.length]
    decide)
  obtain ⟨notSystem, isToken⟩ := isSplTokenV1Inv_flags h.token
  have one : ¬ inv.dataLen < 1 := fun less => by
    have := UInt64.lt_iff_toNat_lt.mp less
    rw [h.length] at this
    exact absurd this (by decide)
  have nine : ¬ inv.dataLen < 9 := UInt64.not_lt.mpr long
  have pointer : inv.metasPtr ≠ 0 := fun zero => by
    have none_ : resolveDefaultCpiInfos mem inv = none := by
      unfold resolveDefaultCpiInfos
      rw [zero, h.count]
      rfl
    unfold defaultCpiHandler at accepted
    rw [none_] at accepted
    exact absurd (Prod.mk.inj accepted).1 (by decide)
  obtain ⟨r, found, keyR, -⟩ := resolved h differ other pointer
  have delegateSame : splDelegateMem mem s r amount = splDelegateMem mem s a amount := by
    unfold splDelegateMem
    rw [pubkey_eq rfl keyR, pubkey_eq rfl h.authAt.key]
  have notSelf : memEq32 mem s.keyPtr d.keyPtr = false := by
    rw [pubkey_eq h.srcAt.key h.dstAt.key]
    exact decide_eq_false differ
  unfold defaultCpiHandler at accepted
  simp only [notSystem, isToken, one, nine, h.op, h.amount, found, Bool.false_eq_true, ↓reduceIte,
    show ((3 : UInt8) == 3) = true by decide] at accepted
  by_cases invalid : (!(cpiCalleeIsWritable mem inv 0 s && cpiCalleeIsWritable mem inv 1 d &&
      cpiCalleeIsSigner mem inv 2 r && memEq32 mem s.ownerPtr inv.progKeyPtr &&
      memEq32 mem d.ownerPtr inv.progKeyPtr && (s.dataLen == 165) && (d.dataLen == 165) &&
      (mem (s.dataPtr + 108) == 1) && (mem (d.dataPtr + 108) == 1) && memEq32 mem s.dataPtr d.dataPtr)) = true
  · simp only [invalid, ↓reduceIte] at accepted
    exact absurd (Prod.mk.inj accepted).1 (show (1 : UInt64) ≠ 0 by decide)
  simp only [invalid, Bool.false_eq_true, ↓reduceIte] at accepted
  have valid := Bool.eq_false_iff.mpr invalid
  simp only [Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq] at valid
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, srcOwner⟩, dstOwner⟩, srcLen⟩, dstLen⟩, srcState⟩, dstState⟩, sameMint⟩ := valid
  have program : memReadPubkey mem inv.progKeyPtr = splTokenProgId := by
    obtain ⟨w0, w1, w2, w3⟩ := h.token
    unfold memReadPubkey
    rw [w0, w1, w2, w3]
    rfl
  have srcOwned : (c.acctOrEmpty src).owner = splTokenProgId := by
    rw [← h.srcAt.owner, ← program]
    exact (memEq32_iff_memReadPubkey ..).mp srcOwner
  have dstOwned : (c.acctOrEmpty dst).owner = splTokenProgId := by
    rw [← h.dstAt.owner, ← program]
    exact (memEq32_iff_memReadPubkey ..).mp dstOwner
  have srcSize : (c.acctOrEmpty src).data.size = 165 := by
    rw [← h.srcAt.size, srcLen]
    rfl
  have dstSize : (c.acctOrEmpty dst).data.size = 165 := by
    rw [← h.dstAt.size, dstLen]
    rfl
  have g := geometry at_ h differ (congrArg UInt64.toNat srcLen) (congrArg UInt64.toNat dstLen)
  have srcWords := words h.srcAt srcSize
  have dstWords := words h.dstAt dstSize
  by_cases mismatch : ((memReadU32 mem (s.dataPtr + 109) != 0) != (memReadU32 mem (d.dataPtr + 109) != 0)) = true
  · simp only [mismatch, ↓reduceIte] at accepted
    exact absurd (Prod.mk.inj accepted).1 (show (1 : UInt64) ≠ 0 by decide)
  simp only [mismatch, Bool.false_eq_true, ↓reduceIte] at accepted
  by_cases refused : (!(if memReadU32 mem (s.dataPtr + 72) == 1 && memEq32 mem (s.dataPtr + 76) r.keyPtr then
      decide (memReadU64 mem (s.dataPtr + 121) ≥ amount) else memEq32 mem (s.dataPtr + 32) r.keyPtr)) = true
  · simp only [refused, ↓reduceIte] at accepted
    exact absurd (Prod.mk.inj accepted).1 (show (1 : UInt64) ≠ 0 by decide)
  simp only [refused, Bool.false_eq_true, ↓reduceIte] at accepted
  by_cases short : memReadU64 mem (s.dataPtr + 64) < amount
  · simp only [short, ↓reduceIte] at accepted
    exact absurd (Prod.mk.inj accepted).1 (show (1 : UInt64) ≠ 0 by decide)
  simp only [short, notSelf, Bool.false_eq_true, ↓reduceIte] at accepted
  have allowed : if (c.acctOrEmpty src).splDelegateOpt = 1 ∧ (c.acctOrEmpty src).splDelegate = auth then
      amount ≤ (c.acctOrEmpty src).splDelegatedAmount else (c.acctOrEmpty src).splOwner = auth := by
    have granted := Bool.eq_false_iff.mpr refused
    rw [Bool.not_eq_false'] at granted
    rw [pubkey_eq srcWords.delegate keyR, pubkey_eq srcWords.owner keyR, srcWords.delegateOpt,
      srcWords.allowance] at granted
    by_cases delegated : (c.acctOrEmpty src).splDelegateOpt = 1 ∧ (c.acctOrEmpty src).splDelegate = auth
    · rw [ite_eq_left delegated]
      rw [ite_eq_left (by simp [delegated.1, delegated.2])] at granted
      exact of_decide_eq_true granted
    · rw [ite_eq_right delegated]
      rw [ite_eq_right (by simpa using delegated)] at granted
      exact of_decide_eq_true granted
  have enough : amount ≤ (c.acctOrEmpty src).splAmount := srcWords.amount ▸ UInt64.not_lt.mp short
  have native : (c.acctOrEmpty src).splIsNative = 0 ↔ (c.acctOrEmpty dst).splIsNative = 0 := by
    have same := Bool.eq_false_iff.mpr mismatch
    rw [bne_eq_false_iff_eq, srcWords.native, dstWords.native] at same
    rw [Bool.eq_iff_iff] at same
    simp only [bne_iff_ne, ne_eq] at same
    exact Decidable.not_iff_not.mp same
  have credit := dst_after_debit (mem := mem) (a := r) (amount := amount)
    (value := memReadU64 mem (s.dataPtr + 64) - amount) g
  change (if memReadU64 (memWriteU64 (splDelegateMem mem s r amount) (s.dataPtr + 64)
        (memReadU64 mem (s.dataPtr + 64) - amount)) (d.dataPtr + 64) + amount <
      memReadU64 (memWriteU64 (splDelegateMem mem s r amount) (s.dataPtr + 64)
        (memReadU64 mem (s.dataPtr + 64) - amount)) (d.dataPtr + 64) then (1, mem)
    else if (memReadU32 mem (s.dataPtr + 109) != 0) = true then
      if (decide (memReadU64 (splBalanceMem mem s d r amount) s.lamportsPtr < amount) ||
          decide (memReadU64 (splBalanceMem mem s d r amount) d.lamportsPtr + amount <
            memReadU64 (splBalanceMem mem s d r amount) d.lamportsPtr)) = true then (1, mem)
      else (0, memWriteU64 (memWriteU64 (splBalanceMem mem s d r amount) s.lamportsPtr
          (memReadU64 (splBalanceMem mem s d r amount) s.lamportsPtr - amount)) d.lamportsPtr
          (memReadU64 (splBalanceMem mem s d r amount) d.lamportsPtr + amount))
    else (0, splBalanceMem mem s d r amount)) = (0, mem') at accepted
  rw [credit] at accepted
  by_cases over : memReadU64 mem (d.dataPtr + 64) + amount < memReadU64 mem (d.dataPtr + 64)
  · rw [ite_eq_left over] at accepted
    exact absurd (Prod.mk.inj accepted).1 (show (1 : UInt64) ≠ 0 by decide)
  rw [ite_eq_right over] at accepted
  have room : (c.acctOrEmpty dst).splAmount.toNat + amount.toNat < 2 ^ 64 := by
    rw [← dstWords.amount]
    exact (u64_add_ge_self_iff _ _).mp (UInt64.not_lt.mp over)
  have source : IsTokenAccount c (c.acctOrEmpty src).splMint src := ⟨srcOwned, srcSize, rfl⟩
  have destination : IsTokenAccount c (c.acctOrEmpty src).splMint dst :=
    ⟨dstOwned, dstSize, dstWords.mint.symm.trans (((memEq32_iff_memReadPubkey ..).mp sameMint).symm.trans
      srcWords.mint)⟩
  have initialized : byteArrayRead (c.acctOrEmpty src).data 108 = 1 ∧ byteArrayRead (c.acctOrEmpty dst).data 108 = 1 :=
    ⟨srcWords.state ▸ srcState, dstWords.state ▸ dstState⟩
  have sameResult : splTransferResultMem mem s d r amount = splTransferResultMem mem s d a amount := by
    unfold splTransferResultMem splBalanceMem
    rw [delegateSame]
  rw [← sameResult]
  have kept : ∀ x, inSpan s.lamportsPtr 8 x ∨ inSpan d.lamportsPtr 8 x → splBalanceMem mem s d r amount x = mem x :=
    splBalanceMem_lamports g
  have srcLam : memReadU64 (splBalanceMem mem s d r amount) s.lamportsPtr = (c.acctOrEmpty src).lamports :=
    (memReadU64_eq_of_span g.srcLam fun x hx => kept x (Or.inl hx)).trans h.srcAt.lamports
  have dstLam : memReadU64 (splBalanceMem mem s d r amount) d.lamportsPtr = (c.acctOrEmpty dst).lamports :=
    (memReadU64_eq_of_span g.dstLam fun x hx => kept x (Or.inr hx)).trans h.dstAt.lamports
  by_cases wrapped : (memReadU32 mem (s.dataPtr + 109) != 0) = true
  · rw [ite_eq_left wrapped] at accepted
    by_cases lacking : (decide (memReadU64 (splBalanceMem mem s d r amount) s.lamportsPtr < amount) ||
        decide (memReadU64 (splBalanceMem mem s d r amount) d.lamportsPtr + amount <
          memReadU64 (splBalanceMem mem s d r amount) d.lamportsPtr)) = true
    · rw [ite_eq_left lacking] at accepted
      exact absurd (Prod.mk.inj accepted).1 (show (1 : UInt64) ≠ 0 by decide)
    rw [ite_eq_right lacking] at accepted
    have both := Bool.eq_false_iff.mpr lacking
    rw [Bool.or_eq_false_iff, srcLam, dstLam] at both
    refine ⟨⟨source, destination, initialized, native, allowed, enough, room, fun _ =>
      ⟨UInt64.not_lt.mp (of_decide_eq_false both.1),
        (u64_add_ge_self_iff _ _).mp (UInt64.not_lt.mp (of_decide_eq_false both.2))⟩⟩, ?_⟩
    rw [← (Prod.mk.inj accepted).2]
    unfold splTransferResultMem
    rw [ite_eq_left wrapped]
  · rw [ite_eq_right wrapped] at accepted
    refine ⟨⟨source, destination, initialized, native, allowed, enough, room, fun is => absurd ?_ wrapped⟩, ?_⟩
    · rw [srcWords.native]
      exact bne_iff_ne.mpr is
    rw [← (Prod.mk.inj accepted).2]
    unfold splTransferResultMem
    rw [ite_eq_right wrapped]

/-- If the token program accepts, the accounts were as it asks. -/
theorem ready_of_accepted {mem mem' : UInt64 → UInt8} {inv : CpiInvocation} {c : Chain} {src dst auth : Pubkey}
    {amount : UInt64} (at_ : Presents mem inv splTokenProgId (data amount) (accounts src dst auth) c)
    (differ : src ≠ dst) (other : dst ≠ auth) (accepted : defaultCpiHandler mem inv = (0, mem')) :
    TransferReady c src dst auth amount := by
  obtain ⟨s, d, a, h⟩ := shown at_
  exact (inverted at_ h differ other accepted).1

/-- With the accounts ready and the privileges of the instruction, the token program accepts. -/
theorem accepted_of_ready {mem : UInt64 → UInt8} {inv : CpiInvocation} {c : Chain} {src dst auth : Pubkey}
    {amount : UInt64} (at_ : Presents mem inv splTokenProgId (data amount) (accounts src dst auth) c)
    (apart : [src, dst, auth].Nodup) (ready : TransferReady c src dst auth amount)
    (privileges : ∀ s d a, inv.infos = [s, d, a] → cpiCalleeIsWritable mem inv 0 s = true ∧
      cpiCalleeIsWritable mem inv 1 d = true ∧ cpiCalleeIsSigner mem inv 2 a = true) :
    ∃ mem', defaultCpiHandler mem inv = (0, mem') := by
  obtain ⟨differ, other, own⟩ : src ≠ dst ∧ dst ≠ auth ∧ src ≠ auth := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at apart
    exact ⟨apart.1.1, apart.2.1, apart.1.2⟩
  obtain ⟨s, d, a, h⟩ := shown at_
  obtain ⟨writeSrc, writeDst, signs⟩ := privileges s d a h.infos
  have pointer : inv.metasPtr ≠ 0 := fun zero => by
    unfold cpiCalleeIsWritable at writeSrc
    rw [zero] at writeSrc
    simp at writeSrc
  have program : memReadPubkey mem inv.progKeyPtr = splTokenProgId := pubkey_of_bytes at_.program
  obtain ⟨⟨srcOwned, srcSize, -⟩, ⟨dstOwned, dstSize, dstMint⟩, ⟨srcState, dstState⟩, native, allowed, enough, room,
    lamports⟩ := ready
  have srcLen : s.dataLen = 165 := UInt64.toNat_inj.mp (h.srcAt.size.trans srcSize)
  have dstLen : d.dataLen = 165 := UInt64.toNat_inj.mp (h.dstAt.size.trans dstSize)
  have g := geometry at_ h differ (congrArg UInt64.toNat srcLen) (congrArg UInt64.toNat dstLen)
  have srcWords := words h.srcAt srcSize
  have dstWords := words h.dstAt dstSize
  have long : inv.dataLen ≥ 9 := UInt64.le_iff_toNat_le.mpr (by
    rw [h.length]
    decide)
  obtain ⟨notSystem, isToken⟩ := isSplTokenV1Inv_flags h.token
  have one : ¬ inv.dataLen < 1 := fun less => by
    have := UInt64.lt_iff_toNat_lt.mp less
    rw [h.length] at this
    exact absurd this (by decide)
  have nine : ¬ inv.dataLen < 9 := UInt64.not_lt.mpr long
  obtain ⟨r, found, -, same⟩ := resolved h differ other pointer
  rw [same own] at found
  have notSelf : memEq32 mem s.keyPtr d.keyPtr = false := by
    rw [pubkey_eq h.srcAt.key h.dstAt.key]
    exact decide_eq_false differ
  have valid : (!(cpiCalleeIsWritable mem inv 0 s && cpiCalleeIsWritable mem inv 1 d &&
      cpiCalleeIsSigner mem inv 2 a && memEq32 mem s.ownerPtr inv.progKeyPtr &&
      memEq32 mem d.ownerPtr inv.progKeyPtr && (s.dataLen == 165) && (d.dataLen == 165) &&
      (mem (s.dataPtr + 108) == 1) && (mem (d.dataPtr + 108) == 1) && memEq32 mem s.dataPtr d.dataPtr)) = false := by
    have one_ : memEq32 mem s.ownerPtr inv.progKeyPtr = true :=
      (memEq32_iff_memReadPubkey ..).mpr (by rw [h.srcAt.owner, program, srcOwned])
    have two : memEq32 mem d.ownerPtr inv.progKeyPtr = true :=
      (memEq32_iff_memReadPubkey ..).mpr (by rw [h.dstAt.owner, program, dstOwned])
    have mints : memEq32 mem s.dataPtr d.dataPtr = true :=
      (memEq32_iff_memReadPubkey ..).mpr (by rw [srcWords.mint, dstWords.mint, dstMint])
    rw [writeSrc, writeDst, signs, one_, two, mints, srcLen, dstLen, srcWords.state, dstWords.state, srcState,
      dstState]
    decide
  have mismatch : ((memReadU32 mem (s.dataPtr + 109) != 0) != (memReadU32 mem (d.dataPtr + 109) != 0)) = false := by
    rw [bne_eq_false_iff_eq, srcWords.native, dstWords.native, Bool.eq_iff_iff]
    simp only [bne_iff_ne, ne_eq]
    exact not_congr native
  have granted : (!(if memReadU32 mem (s.dataPtr + 72) == 1 && memEq32 mem (s.dataPtr + 76) a.keyPtr then
      decide (memReadU64 mem (s.dataPtr + 121) ≥ amount) else memEq32 mem (s.dataPtr + 32) a.keyPtr)) = false := by
    rw [Bool.not_eq_false', pubkey_eq srcWords.delegate h.authAt.key, pubkey_eq srcWords.owner h.authAt.key,
      srcWords.delegateOpt, srcWords.allowance]
    by_cases delegated : (c.acctOrEmpty src).splDelegateOpt = 1 ∧ (c.acctOrEmpty src).splDelegate = auth
    · rw [ite_eq_left delegated] at allowed
      rw [ite_eq_left (by simp [delegated.1, delegated.2])]
      exact decide_eq_true allowed
    · rw [ite_eq_right delegated] at allowed
      rw [ite_eq_right (by simpa using delegated)]
      exact decide_eq_true allowed
  have covered : ¬ memReadU64 mem (s.dataPtr + 64) < amount := by
    rw [srcWords.amount]
    exact UInt64.not_lt.mpr enough
  have credit := dst_after_debit (mem := mem) (a := a) (amount := amount)
    (value := memReadU64 mem (s.dataPtr + 64) - amount) g
  have over : ¬ memReadU64 mem (d.dataPtr + 64) + amount < memReadU64 mem (d.dataPtr + 64) :=
    UInt64.not_lt.mpr ((u64_add_ge_self_iff _ _).mpr (by simpa only [dstWords.amount] using room))
  have kept : ∀ x, inSpan s.lamportsPtr 8 x ∨ inSpan d.lamportsPtr 8 x → splBalanceMem mem s d a amount x = mem x :=
    splBalanceMem_lamports g
  have srcLam : memReadU64 (splBalanceMem mem s d a amount) s.lamportsPtr = (c.acctOrEmpty src).lamports :=
    (memReadU64_eq_of_span g.srcLam fun x hx => kept x (Or.inl hx)).trans h.srcAt.lamports
  have dstLam : memReadU64 (splBalanceMem mem s d a amount) d.lamportsPtr = (c.acctOrEmpty dst).lamports :=
    (memReadU64_eq_of_span g.dstLam fun x hx => kept x (Or.inr hx)).trans h.dstAt.lamports
  unfold defaultCpiHandler
  simp only [notSystem, isToken, one, nine, h.op, h.amount, found, Bool.false_eq_true, ↓reduceIte,
    show ((3 : UInt8) == 3) = true by decide]
  simp only [valid, mismatch, granted, covered, notSelf, Bool.false_eq_true, ↓reduceIte]
  change ∃ mem', (if memReadU64 (memWriteU64 (splDelegateMem mem s a amount) (s.dataPtr + 64)
        (memReadU64 mem (s.dataPtr + 64) - amount)) (d.dataPtr + 64) + amount <
      memReadU64 (memWriteU64 (splDelegateMem mem s a amount) (s.dataPtr + 64)
        (memReadU64 mem (s.dataPtr + 64) - amount)) (d.dataPtr + 64) then (1, mem)
    else if (memReadU32 mem (s.dataPtr + 109) != 0) = true then
      if (decide (memReadU64 (splBalanceMem mem s d a amount) s.lamportsPtr < amount) ||
          decide (memReadU64 (splBalanceMem mem s d a amount) d.lamportsPtr + amount <
            memReadU64 (splBalanceMem mem s d a amount) d.lamportsPtr)) = true then (1, mem)
      else (0, memWriteU64 (memWriteU64 (splBalanceMem mem s d a amount) s.lamportsPtr
          (memReadU64 (splBalanceMem mem s d a amount) s.lamportsPtr - amount)) d.lamportsPtr
          (memReadU64 (splBalanceMem mem s d a amount) d.lamportsPtr + amount))
    else (0, splBalanceMem mem s d a amount)) = (0, mem')
  rw [credit, ite_eq_right over]
  by_cases wrapped : (memReadU32 mem (s.dataPtr + 109) != 0) = true
  · have is : (c.acctOrEmpty src).splIsNative ≠ 0 := by
      rw [← srcWords.native]
      exact bne_iff_ne.mp wrapped
    have fine : (decide (memReadU64 (splBalanceMem mem s d a amount) s.lamportsPtr < amount) ||
        decide (memReadU64 (splBalanceMem mem s d a amount) d.lamportsPtr + amount <
          memReadU64 (splBalanceMem mem s d a amount) d.lamportsPtr)) = false := by
      rw [srcLam, dstLam, Bool.or_eq_false_iff]
      exact ⟨decide_eq_false (UInt64.not_lt.mpr (lamports is).1),
        decide_eq_false (UInt64.not_lt.mpr ((u64_add_ge_self_iff _ _).mpr (lamports is).2))⟩
    rw [ite_eq_left wrapped, ite_eq_right (Bool.eq_false_iff.mp fine)]
    exact ⟨_, rfl⟩
  · rw [ite_eq_right wrapped]
    exact ⟨_, rfl⟩

/-- Only the source and the destination can be written: the authority is passed read-only. -/
theorem written {mem : UInt64 → UInt8} {inv : CpiInvocation} {c : Chain} {src dst auth : Pubkey}
    {amount : UInt64} {s d a info : CpiAccountInfo}
    (at_ : Presents mem inv splTokenProgId (data amount) (accounts src dst auth) c)
    (h : Shown mem inv c src dst auth amount s d a) (apart : [src, dst, auth].Nodup) (listed : info ∈ inv.infos)
    (allows : cpiMetaAllowsWrite mem inv info = true) : info = s ∨ info = d := by
  rw [h.infos] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with e | e | rfl
  · exact .inl e
  · exact .inr e
  refine absurd allows (Bool.eq_false_iff.mp ?_)
  refine cpiMetaAllowsWrite_false_of_metas_not_writable mem inv info fun one member writable => ?_
  have shown_ : (memReadBytes mem one.pubkeyPtr 32, one.isWritable, one.isSigner) ∈
      (accounts src dst auth).map fun x => (pubkeyToBytes x.1, x.2) :=
    at_.metas ▸ List.mem_map.mpr ⟨one, member, rfl⟩
  simp only [accounts, List.map_cons, List.map_nil, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false,
    writable, Bool.true_eq_false, false_and, and_false] at shown_
  refine Bool.eq_false_iff.mpr fun same => ?_
  have keys := (memEq32_iff_memReadPubkey ..).mp same
  rw [h.authAt.key] at keys
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at apart
  rcases shown_ with ⟨key, -⟩ | ⟨key, -⟩
  · exact apart.1.2 (keys.trans (pubkey_of_bytes key)).symm
  · exact apart.2.1 (keys.trans (pubkey_of_bytes key)).symm

/-- Where the program answers as Solana's token program does, a `Transfer` from accounts that are ready, of tokens
other than wrapped SOL, is accepted with the limits that `Accepts` asks for: the called program changes only bytes of
the two accounts' data.
For any mint, wrapped SOL included, use `accepts_of_ready_any` in `TransferWrapped`. -/
theorem accepts_of_ready {pid : Pubkey} {cpi : VerifyCpiHandler} {c : Chain} {src dst auth : Pubkey} {amount : UInt64}
    (policy : CpiPolicyNested pid cpi) (apart : [src, dst, auth].Nodup) (ready : TransferReady c src dst auth amount)
    (unwrapped : (c.acctOrEmpty src).splIsNative = 0) :
    Accepts cpi splTokenProgId (data amount) (accounts src dst auth) c := by
  intro mem inv shown_
  obtain ⟨differ, other, own⟩ : src ≠ dst ∧ dst ≠ auth ∧ src ≠ auth := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at apart
    exact ⟨apart.1.1, apart.2.1, apart.1.2⟩
  obtain ⟨s, d, a, h⟩ := shown shown_
  obtain ⟨mem', accepted⟩ := accepted_of_ready shown_ apart ready fun s' d' a' infos => by
    have declared := shown_.privileges
    refine ⟨?_, ?_, ?_⟩
    · refine (declared 0 _ s' rfl ?_).1 rfl
      rw [infos]
      rfl
    · refine (declared 1 _ d' rfl ?_).1 rfl
      rw [infos]
      rfl
    · refine (declared 2 _ a' rfl ?_).2 rfl
      rw [infos]
      rfl
  have writes := (inverted shown_ h differ other accepted).2
  have member : s ∈ inv.infos ∧ d ∈ inv.infos := by
    rw [h.infos]
    exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
  have srcLen : s.dataLen.toNat = 165 := h.srcAt.size.trans ready.source.2.1
  have dstLen : d.dataLen.toNat = 165 := h.dstAt.size.trans ready.destination.2.1
  have small : ∀ info ∈ inv.infos, cpiMetaAllowsWrite mem inv info = true → info.dataLen ≤ MAX_ACCOUNT_DATA_LEN :=
      fun info listed allows => by
    have max : MAX_ACCOUNT_DATA_LEN.toNat = 10485760 := rfl
    refine UInt64.le_iff_toNat_le.mpr ?_
    rcases written shown_ h apart listed allows with rfl | rfl
    · omega
    · omega
  refine ⟨mem', (policy.token_call shown_.program (h.op ▸ by decide)) ▸ accepted,
    shown_.within_limits small fun x outside => ?_⟩
  have g := geometry shown_ h differ srcLen dstLen
  have srcData : Words mem s (c.acctOrEmpty src) := words h.srcAt ready.source.2.1
  have plain : (memReadU32 mem (s.dataPtr + 109) != 0) = false := by
    rw [srcData.native, unwrapped]
    rfl
  have at_ : ∀ (info : CpiAccountInfo), info ∈ inv.infos → info.dataLen.toNat = 165 → ∀ (k : Nat), k < 165 →
      (info.dataPtr + UInt64.ofNat k).toNat = info.dataPtr.toNat + k := fun info listed len k lt => by
    have placed := shown_.placed listed
    have high := placed.high
    have data_ := placed.data
    have : (UInt64.ofNat k).toNat = k := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    rw [u64_add_toNat_noWrap (by omega), this]
  have off : ∀ (info : CpiAccountInfo), info ∈ inv.infos → info.dataLen.toNat = 165 → ∀ (k len : Nat), k < 165 →
      k + len ≤ 165 → ¬ (info.dataPtr.toNat + k ≤ x.toNat ∧ x.toNat < info.dataPtr.toNat + k + len) :=
    fun info listed len k width _ fits within => by
      refine outside info listed ?_
      unfold inSpanNat
      omega
  have amountOff : ∀ (info : CpiAccountInfo), info ∈ inv.infos → info.dataLen.toNat = 165 →
      ¬ inSpan (info.dataPtr + 64) 8 x ∧ (info.dataPtr + 64).toNat + 8 ≤ 2 ^ 64 := fun info listed len => by
    have where_ := at_ info listed len 64 (by omega)
    rw [show UInt64.ofNat 64 = 64 from rfl] at where_
    have high := (shown_.placed listed).high
    have data_ := (shown_.placed listed).data
    refine ⟨fun within => off info listed len 64 8 (by omega) (by omega) ?_, by omega⟩
    unfold inSpan at within
    rw [where_, show (8 : UInt64).toNat = 8 from rfl] at within
    exact within
  have delegate : splDelegateMem mem s a amount x = mem x := by
    have at72 := at_ s member.1 srcLen 72 (by omega)
    have at121 := at_ s member.1 srcLen 121 (by omega)
    rw [show UInt64.ofNat 72 = 72 from rfl] at at72
    rw [show UInt64.ofNat 121 = 121 from rfl] at at121
    refine splDelegateMem_frame g.srcData x (fun inside => ?_) (fun inside => ?_)
    · unfold inSpan at inside
      rw [at121, show (8 : UInt64).toNat = 8 from rfl] at inside
      exact off s member.1 srcLen 121 8 (by omega) (by omega) inside
    · unfold inSpanNat at inside
      rw [at72] at inside
      exact off s member.1 srcLen 72 36 (by omega) (by omega) inside
  obtain ⟨one, oneFits⟩ := amountOff s member.1 srcLen
  obtain ⟨two, twoFits⟩ := amountOff d member.2 dstLen
  rw [writes]
  unfold splTransferResultMem
  rw [ite_eq_right (Bool.eq_false_iff.mp plain)]
  unfold splBalanceMem
  rw [memWriteU64_outside _ _ _ _ twoFits two, memWriteU64_outside _ _ _ _ oneFits one]
  exact delegate

/-! ### What it did -/

/-- If the token program accepts a `Transfer` and `c'` holds what it left in the accounts it owns, then the tokens
moved from `c` to `c'`. `answered` is what `Handler.accepted_call` and `Handler.accepted_signed` give. -/
theorem transferred {mem mem' : UInt64 → UInt8} {inv : CpiInvocation} {c c' : Chain} {src dst auth : Pubkey}
    {amount : UInt64} (at_ : Presents mem inv splTokenProgId (data amount) (accounts src dst auth) c)
    (differ : src ≠ dst) (other : dst ≠ auth) (accepted : defaultCpiHandler mem inv = (0, mem'))
    (answered : Answered mem' inv splTokenProgId (accounts src dst auth) c c') :
    Transferred c c' (c.acctOrEmpty src).splMint src dst auth amount := by
  obtain ⟨s, d, a, h⟩ := shown at_
  obtain ⟨ready, writes⟩ := inverted at_ h differ other accepted
  have srcSize : (c.acctOrEmpty src).data.size = 165 := ready.source.2.1
  have dstSize : (c.acctOrEmpty dst).data.size = 165 := ready.destination.2.1
  have srcLen : s.dataLen.toNat = 165 := h.srcAt.size.trans srcSize
  have dstLen : d.dataLen.toNat = 165 := h.dstAt.size.trans dstSize
  have g := geometry at_ h differ srcLen dstLen
  have srcMember : s ∈ inv.infos := h.infos ▸ List.mem_cons_self
  have dstMember : d ∈ inv.infos := h.infos ▸ List.mem_cons_of_mem _ List.mem_cons_self
  have keys : memReadPubkey mem s.keyPtr ≠ memReadPubkey mem d.keyPtr := by
    rw [h.srcAt.key, h.dstAt.key]
    exact differ
  have ps := at_.placed srcMember
  have pd := at_.placed dstMember
  have between := at_.disjoint srcMember dstMember keys
  have sHigh := ps.high
  have dHigh := pd.high
  have sData := ps.data
  have dData := pd.data
  have sOwner := ps.owner
  have dOwner := pd.owner
  have sLow := ps.low
  have dLow := pd.low
  have offset : ∀ (p : UInt64) (k : Nat), p.toNat + k < 2 ^ 64 → (p + UInt64.ofNat k).toNat = p.toNat + k :=
    fun p k fits => by
      have : (UInt64.ofNat k).toNat = k := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      rw [u64_add_toNat_noWrap (by omega), this]
  have eight : (8 : UInt64).toNat = 8 := rfl
  have at64 := offset s.dataPtr 64 (by omega)
  have at72 := offset s.dataPtr 72 (by omega)
  have at121 := offset s.dataPtr 121 (by omega)
  have to64 := offset d.dataPtr 64 (by omega)
  rw [show UInt64.ofNat 64 = 64 from rfl] at at64 to64
  rw [show UInt64.ofNat 72 = 72 from rfl] at at72
  rw [show UInt64.ofNat 121 = 121 from rfl] at at121
  have delegateFrame : ∀ x : UInt64, (x.toNat < s.lamportsPtr.toNat + 88 ∨ s.lamportsPtr.toNat + 145 ≤ x.toNat) →
      splDelegateMem mem s a amount x = mem x := fun x out => by
    refine splDelegateMem_frame g.srcData x (fun inside => ?_) (fun inside => ?_)
    · unfold inSpan at inside
      omega
    · unfold inSpanNat at inside
      omega
  have frame : ∀ x : UInt64, (x.toNat < s.lamportsPtr.toNat + 80 ∨ s.lamportsPtr.toNat + 88 ≤ x.toNat) →
      (x.toNat < d.lamportsPtr.toNat + 80 ∨ d.lamportsPtr.toNat + 88 ≤ x.toNat) →
      (x.toNat < s.lamportsPtr.toNat ∨ s.lamportsPtr.toNat + 8 ≤ x.toNat) →
      (x.toNat < d.lamportsPtr.toNat ∨ d.lamportsPtr.toNat + 8 ≤ x.toNat) →
      mem' x = splDelegateMem mem s a amount x := fun x one two three four => by
    rw [writes]
    refine splTransferResultMem_agrees g x (fun inside => ?_) (fun inside => ?_) (fun inside => ?_) (fun inside => ?_)
    all_goals
      unfold inSpan at inside
      omega
  have untouched : ∀ x : UInt64, (x.toNat < s.lamportsPtr.toNat + 80 ∨ s.lamportsPtr.toNat + 145 ≤ x.toNat) →
      (x.toNat < d.lamportsPtr.toNat + 80 ∨ d.lamportsPtr.toNat + 88 ≤ x.toNat) →
      (x.toNat < s.lamportsPtr.toNat ∨ s.lamportsPtr.toNat + 8 ≤ x.toNat) →
      (x.toNat < d.lamportsPtr.toNat ∨ d.lamportsPtr.toNat + 8 ≤ x.toNat) → mem' x = mem x :=
    fun x one two three four => (frame x (by omega) two three four).trans (delegateFrame x (by omega))
  have held : ∀ (info : CpiAccountInfo) (k : Pubkey), info ∈ inv.infos → (c.acctOrEmpty k).owner = splTokenProgId →
      (∃ i : Nat, (accounts src dst auth)[i]? = some (k, true, false) ∧ inv.infos[i]? = some info) →
      (∀ x : UInt64, inSpan (info.lamportsPtr + 8) 8 x → mem' x = mem x) → (info.lamportsPtr + 8).toNat + 8 ≤ 2 ^ 64 →
      CpiAccountSnapshot.of (c'.acctOrEmpty k) = { cpiSnapshot mem' info with key := pubkeyToBytes k } :=
    fun info k member owned ⟨i, declared, here⟩ same fits => by
      refine answered i _ info declared here rfl owned ?_
      exact (memReadU64_eq_of_span fits same).trans (at_.lengths info member).symm
  have lenAt : ∀ info : CpiAccountInfo, info.lamportsPtr.toNat + 16 + info.dataLen.toNat < 2 ^ 64 →
      (info.lamportsPtr + 8).toNat = info.lamportsPtr.toNat + 8 := fun info high => by
    rw [u64_add_toNat_noWrap (by omega), eight]
  have sLen := lenAt s sHigh
  have dLen := lenAt d dHigh
  have srcNow := held s src srcMember ready.source.1 ⟨0, rfl, h.infos ▸ rfl⟩ (fun x inside => by
    unfold inSpan at inside
    exact untouched x (by omega) (by omega) (by omega) (by omega)) (by omega)
  have dstNow := held d dst dstMember ready.destination.1 ⟨1, rfl, h.infos ▸ rfl⟩ (fun x inside => by
    unfold inSpan at inside
    exact untouched x (by omega) (by omega) (by omega) (by omega)) (by omega)
  unfold CpiAccountSnapshot.of cpiSnapshot at srcNow dstNow
  injection srcNow with _ srcLamports srcOwnerNow srcData
  injection dstNow with _ dstLamports dstOwnerNow dstData
  have owner : ∀ (info : CpiAccountInfo) (k : Pubkey) (now : ChainAcct), Of mem info c k →
      info.ownerPtr.toNat + 32 ≤ 2 ^ 64 → (∀ x : UInt64, inSpan info.ownerPtr 32 x → mem' x = mem x) →
      pubkeyToBytes now.owner = memReadBytes mem' info.ownerPtr 32 → now.owner = (c.acctOrEmpty k).owner :=
    fun info k now of_ fits same is => by
      refine pubkeyToBytes_injective (is.trans ?_)
      rw [← of_.owner, ← memReadBytes_32_eq_pubkeyToBytes_mem]
      refine memReadBytes_congr 32 fun j lt => same _ ?_
      unfold inSpan
      rw [offset _ j (by omega), show (32 : UInt64).toNat = 32 from rfl]
      omega
  have srcOwnerKept := owner s src _ h.srcAt (by omega) (fun x inside => by
    unfold inSpan at inside
    rw [show (32 : UInt64).toNat = 32 from rfl] at inside
    exact untouched x (by omega) (by omega) (by omega) (by omega)) srcOwnerNow
  have dstOwnerKept := owner d dst _ h.dstAt (by omega) (fun x inside => by
    unfold inSpan at inside
    rw [show (32 : UInt64).toNat = 32 from rfl] at inside
    exact untouched x (by omega) (by omega) (by omega) (by omega)) dstOwnerNow
  have srcShows := shows_of_bytes srcData.symm
  have dstShows := shows_of_bytes dstData.symm
  have srcSizeNow : (c'.acctOrEmpty src).data.size = 165 := srcShows.1.symm.trans srcLen
  have dstSizeNow : (c'.acctOrEmpty dst).data.size = 165 := dstShows.1.symm.trans dstLen
  -- the balances
  have srcAmount : (c'.acctOrEmpty src).splAmount = (c.acctOrEmpty src).splAmount - amount := by
    change byteArrayReadU64 (c'.acctOrEmpty src).data 64 = byteArrayReadU64 (c.acctOrEmpty src).data 64 - amount
    rw [← srcShows.2.read64 64 (by omega), ← h.srcAt.bytes.read64 64 (by omega),
      show UInt64.ofNat 64 = 64 from rfl, writes]
    exact splTransferResultMem_srcAmount g
  have dstAmount : (c'.acctOrEmpty dst).splAmount = (c.acctOrEmpty dst).splAmount + amount := by
    change byteArrayReadU64 (c'.acctOrEmpty dst).data 64 = byteArrayReadU64 (c.acctOrEmpty dst).data 64 + amount
    rw [← dstShows.2.read64 64 (by omega), ← h.dstAt.bytes.read64 64 (by omega),
      show UInt64.ofNat 64 = 64 from rfl, writes]
    exact splTransferResultMem_dstAmount g
  -- the other bytes
  have same : ∀ (info : CpiAccountInfo) (k : Pubkey), Of mem info c k → (c.acctOrEmpty k).data.size = 165 →
      (c'.acctOrEmpty k).data.size = 165 → Shows mem' info.dataPtr (c'.acctOrEmpty k).data →
      ∀ j, (j < 165 → mem' (info.dataPtr + UInt64.ofNat j) = mem (info.dataPtr + UInt64.ofNat j)) →
      byteArrayRead (c'.acctOrEmpty k).data j = byteArrayRead (c.acctOrEmpty k).data j :=
    fun info k of_ was now shows j kept => by
      by_cases lt : j < 165
      · rw [← shows.read j (by omega), ← of_.bytes.read j (by omega)]
        exact kept lt
      · unfold byteArrayRead
        rw [dite_eq_right (by omega), dite_eq_right (by omega)]
  have srcByte : ∀ j, j < 165 → (j < 64 ∨ 129 ≤ j) →
      mem' (s.dataPtr + UInt64.ofNat j) = mem (s.dataPtr + UInt64.ofNat j) := fun j lt out => by
    have := offset s.dataPtr j (by omega)
    exact untouched _ (by omega) (by omega) (by omega) (by omega)
  have srcPlain : (c.acctOrEmpty src).splDelegateOpt = 0 → ∀ j, j < 165 → (j < 64 ∨ 72 ≤ j) →
      mem' (s.dataPtr + UInt64.ofNat j) = mem (s.dataPtr + UInt64.ofNat j) := fun none j lt out => by
    have := offset s.dataPtr j (by omega)
    have noSpend : ¬ DelegateSpend mem s a amount := fun spend => by
      have opt := spend.1
      have read := h.srcAt.bytes.read32 72 (by omega)
      rw [show UInt64.ofNat 72 = 72 from rfl] at read
      rw [read] at opt
      exact absurd (none.symm.trans opt) (by decide)
    rw [frame _ (by omega) (by omega) (by omega) (by omega), splDelegateMem_noDelegate noSpend]
  have dstByte : ∀ j, j < 165 → (j < 64 ∨ 72 ≤ j) →
      mem' (d.dataPtr + UInt64.ofNat j) = mem (d.dataPtr + UInt64.ofNat j) := fun j lt out => by
    have := offset d.dataPtr j (by omega)
    exact untouched _ (by omega) (by omega) (by omega) (by omega)
  -- the lamports
  have native : (c.acctOrEmpty src).splIsNative = memReadU32 mem (s.dataPtr + 109) := by
    change byteArrayReadU32 (c.acctOrEmpty src).data 109 = _
    exact (h.srcAt.bytes.read32 109 (by omega)).symm
  have plainLamports : (c.acctOrEmpty src).splIsNative = 0 →
      (c'.acctOrEmpty src).lamports = (c.acctOrEmpty src).lamports ∧
        (c'.acctOrEmpty dst).lamports = (c.acctOrEmpty dst).lamports := fun plain => by
    have no : (memReadU32 mem (s.dataPtr + 109) != 0) = false := by
      rw [← native, plain]
      rfl
    have kept := splTransferResultMem_lamportsKept (auth := a) (amt := amount) g no
    refine ⟨?_, ?_⟩
    · rw [srcLamports, ← h.srcAt.lamports, writes]
      exact memReadU64_eq_of_span g.srcLam fun x hx => kept x (Or.inl hx)
    · rw [dstLamports, ← h.dstAt.lamports, writes]
      exact memReadU64_eq_of_span g.dstLam fun x hx => kept x (Or.inr hx)
  have enough := UInt64.le_iff_toNat_le.mp ready.balance
  refine ⟨ready.source, ready.destination, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun plain => (plainLamports plain).2⟩
  · have allowed := ready.allowed
    by_cases delegated : (c.acctOrEmpty src).splDelegateOpt = 1 ∧ (c.acctOrEmpty src).splDelegate = auth
    · rw [ite_eq_left delegated] at allowed
      exact Or.inr ⟨delegated.1, delegated.2, UInt64.le_iff_toNat_le.mp allowed⟩
    · rw [ite_eq_right delegated] at allowed
      exact Or.inl allowed
  · rw [srcAmount, UInt64.toNat_sub_of_le _ _ ready.balance]
    exact Nat.sub_add_cancel enough
  · rw [dstAmount, UInt64.toNat_add, Nat.mod_eq_of_lt ready.room]
  · exact ⟨srcOwnerKept, srcSizeNow.trans srcSize.symm, fun plain => (plainLamports plain).1, fun j out =>
      same s src h.srcAt srcSize srcSizeNow srcShows.2 j fun lt => srcByte j lt out⟩
  · intro none
    exact ⟨srcOwnerKept, srcSizeNow.trans srcSize.symm, fun plain => (plainLamports plain).1, fun j out =>
      same s src h.srcAt srcSize srcSizeNow srcShows.2 j fun lt => srcPlain none j lt out⟩
  · refine ⟨dstOwnerKept, dstSizeNow.trans dstSize.symm, fun plain => ?_, fun j out =>
      same d dst h.dstAt dstSize dstSizeNow dstShows.2 j fun lt => dstByte j lt out⟩
    by_cases wrapped : (c.acctOrEmpty src).splIsNative = 0
    · exact (plainLamports wrapped).2
    · exact absurd (ready.native.mpr plain) wrapped
  · intro wrapped
    have yes : (memReadU32 mem (s.dataPtr + 109) != 0) = true := by
      rw [← native]
      exact bne_iff_ne.mpr wrapped
    have funds := ready.lamports wrapped
    have srcNowLam : (c'.acctOrEmpty src).lamports = (c.acctOrEmpty src).lamports - amount := by
      rw [srcLamports, writes, splTransferResultMem_srcLamports g yes, h.srcAt.lamports]
    have dstNowLam : (c'.acctOrEmpty dst).lamports = (c.acctOrEmpty dst).lamports + amount := by
      rw [dstLamports, writes, splTransferResultMem_dstLamports g yes, h.dstAt.lamports]
    have covered := UInt64.le_iff_toNat_le.mp funds.1
    refine ⟨?_, ?_⟩
    · rw [srcNowLam, UInt64.toNat_sub_of_le _ _ funds.1]
      exact Nat.sub_add_cancel covered
    · rw [dstNowLam, UInt64.toNat_add, Nat.mod_eq_of_lt funds.2]

/-- A call of a handler that moved tokens: what `Handler.accepted_call` and `Handler.accepted_signed` give, for a
`Transfer`. `c₁` is the chain at the time of the call, after the handler's writes. -/
theorem of_accepted_call {pid src dst auth : Pubkey} {amount : UInt64}
    {writes : List (Pubkey × HandlerContract.Contract.Words)} {c c' : Chain} (differ : src ≠ dst) (other : dst ≠ auth)
    (call : AcceptedCall defaultCpiHandler splTokenProgId (data amount) (accounts src dst auth) pid writes c c') :
    ∃ c₁, Wrote c c₁ pid writes ∧ Transferred c₁ c' (c₁.acctOrEmpty src).splMint src dst auth amount := by
  obtain ⟨c₁, mem, inv, mem', wrote, presents, accepted, answered⟩ := call
  exact ⟨c₁, wrote, transferred presents differ other accepted answered⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.SplTransfer."

end LeanSVM.Verify.SplTransfer
