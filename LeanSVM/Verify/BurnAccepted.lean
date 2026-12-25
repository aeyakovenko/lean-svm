import LeanSVM.Verify.TransferAccepted

/-!
# When the classic token program accepts `Burn`, and what it then did

For a call that shows the token program a token account, its mint and an authority (`Presents`), in that order, the
three distinct. For what an accepted call implies (`ready_of_accepted` and what it did) the source may also be its own
authority.

- `ready_of_accepted`: if `defaultCpiHandler` accepts, the chain had what `BurnReady` asks.
- `accepted_of_ready`: with `BurnReady` and the privileges, it accepts.
- `accepts_of_ready`: with the CPI policy and `BurnReady`, the call is `Accepts`ed, as `meets_calls` asks.
- `burned`: if it accepts and a chain shows the two accounts as the program left them, that chain has `Burned`.

The token program ignores bytes after the amount. The `_trailing` forms take the data with any such bytes `rest`, for
a program that sends one call site with different instructions of one length.

`Examples/BurnTally.lean` shows it end to end.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.SplBurn
open LeanSVM LeanSVM.CPI LeanSVM.Verify
open LeanSVM.Verify.SplTransferAuto LeanSVM.Verify.SplTokenSpecs ConstructiveTokenOpsAuto
open LeanSVM.Verify.DslPdaExt (memReadBytes_congr)
open LeanSVM.Verify.SplMintTo (Of of_snapshot Shows shows_of_bytes pubkey_of_bytes bytes_length bytes_get)
open LeanSVM.Verify.SplTransfer (Words words pubkey_eq)

/-- The data of `Burn`. -/
def data (amount : UInt64) : List UInt8 := 8 :: u64ToLeBytes amount

/-- The accounts of `Burn`: the token account and its mint writable, the authority signing. -/
def accounts (src mint auth : Pubkey) : List (Pubkey × Bool × Bool) :=
  [(src, true, false), (mint, true, false), (auth, false, true)]

/-- What the token program asks of the accounts before a `Burn` of `amount`. `initialized` also excludes a frozen
account. Wrapped SOL cannot be burned. -/
structure BurnReady (c : Chain) (src mint auth : Pubkey) (amount : UInt64) : Prop where
  source : IsTokenAccount c mint src
  mintAccount : (c.acctOrEmpty mint).owner = splTokenProgId ∧ (c.acctOrEmpty mint).data.size = 82
  initialized : byteArrayRead (c.acctOrEmpty mint).data 45 = 1 ∧ byteArrayRead (c.acctOrEmpty src).data 108 = 1
  native : (c.acctOrEmpty src).splIsNative = 0
  /-- `auth` is the delegate and the allowance covers the amount, or `auth` is not the delegate and owns the source. -/
  allowed : if (c.acctOrEmpty src).splDelegateOpt = 1 ∧ (c.acctOrEmpty src).splDelegate = auth then
    amount ≤ (c.acctOrEmpty src).splDelegatedAmount else (c.acctOrEmpty src).splOwner = auth
  balance : amount ≤ (c.acctOrEmpty src).splAmount
  supply : amount ≤ (c.acctOrEmpty mint).splSupply

/-- The three accounts of the call, in order. -/
structure Shown (mem : UInt64 → UInt8) (inv : CpiInvocation) (c : Chain) (src mint auth : Pubkey) (amount : UInt64)
    (s m a : CpiAccountInfo) : Prop where
  infos : inv.infos = [s, m, a]
  srcAt : Of mem s c src
  mintAt : Of mem m c mint
  authAt : Of mem a c auth
  token : isSplTokenV1Inv mem inv
  length : 9 ≤ inv.dataLen.toNat
  op : mem inv.dataPtr = 8
  amount : memReadU64 mem (inv.dataPtr + 1) = amount
  metas : ∃ m₀ m₁ m₂, decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat = [m₀, m₁, m₂] ∧
    memReadPubkey mem m₀.pubkeyPtr = src ∧ memReadPubkey mem m₁.pubkeyPtr = mint ∧
    memReadPubkey mem m₂.pubkeyPtr = auth
  count : inv.metasLen = 3

theorem shown_trailing {mem : UInt64 → UInt8} {inv : CpiInvocation} {c : Chain} {src mint auth : Pubkey}
    {amount : UInt64} {rest : List UInt8}
    (at_ : Presents mem inv splTokenProgId (data amount ++ rest) (accounts src mint auth) c) :
    ∃ s m a, Shown mem inv c src mint auth amount s m a := by
  have infos := at_.infos
  unfold accounts at infos
  have three_ : inv.infos.length = 3 := by
    have := congrArg List.length infos
    rwa [List.length_map] at this
  obtain ⟨s, m, a, h⟩ : ∃ s m a, inv.infos = [s, m, a] :=
    ⟨_, _, _, List.eq_getElem_of_length_eq_three _ three_⟩
  · rw [h] at infos
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at infos
    have length : inv.dataLen.toNat = 9 + rest.length := by
      have := congrArg List.length at_.data
      rw [bytes_length, List.length_append] at this
      exact this
    have first : ∀ (n k : Nat) (p : UInt64), (memReadBytes mem p (n + k)).take n = memReadBytes mem p n := by
      intro n k
      induction n with
      | zero => exact fun _ => rfl
      | succ n ih =>
        intro p
        rw [Nat.add_right_comm]
        exact congrArg (mem p :: ·) (ih (p + 1))
    have bytes := congrArg (List.take 9) at_.data
    rw [length, first] at bytes
    change mem inv.dataPtr :: memReadBytes mem (inv.dataPtr + 1) 8 = 8 :: u64ToLeBytes amount at bytes
    injection bytes with op tail
    have value : memReadU64 mem (inv.dataPtr + 1) = amount := by
      rw [memReadBytes_8_eq_u64ToLeBytes] at tail
      have both : pubkeyToBytes ⟨memReadU64 mem (inv.dataPtr + 1), 0, 0, 0⟩ = pubkeyToBytes ⟨amount, 0, 0, 0⟩ := by
        unfold pubkeyToBytes
        dsimp only
        rw [tail]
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
      exact ⟨s, m, a, h, of_snapshot infos.1, of_snapshot infos.2.1, of_snapshot infos.2.2, token,
        length ▸ Nat.le_add_right _ _, op, value,
        ⟨m₀, m₁, m₂, e, pubkey_of_bytes metas.1.1, pubkey_of_bytes metas.2.1.1, pubkey_of_bytes metas.2.2.1⟩, three⟩

/-- Each account of the instruction is found by its key. The source may be its own authority: the third one found is
then the source. -/
theorem resolved {mem : UInt64 → UInt8} {inv : CpiInvocation} {c : Chain} {src mint auth : Pubkey} {amount : UInt64}
    {s m a : CpiAccountInfo} (h : Shown mem inv c src mint auth amount s m a) (differ : src ≠ mint)
      (other : mint ≠ auth)
    (pointer : inv.metasPtr ≠ 0) :
      ∃ r, resolveDefaultCpiInfos mem inv = some [s, m, r] ∧ memReadPubkey mem r.keyPtr = auth ∧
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
      eq _ _ _ _ h.srcAt.key k₀, eq _ _ _ _ h.srcAt.key k₁, eq _ _ _ _ h.mintAt.key k₁, eq _ _ _ _ h.srcAt.key k₂,
      decide_true, decide_eq_false differ, decide_eq_true own]
  · refine ⟨a, ?_, h.authAt.key, fun _ => rfl⟩
    unfold resolveDefaultCpiInfos
    rw [metas, h.infos, h.count]
    have no : (((3 : UInt64) != 0 && inv.metasPtr == 0) || decide ((3 : UInt64) > 255)) = false := by
      rw [beq_eq_false_iff_ne.mpr pointer]
      decide
    rw [no]
    simp only [Bool.false_eq_true, ↓reduceIte, resolveCpiMetaInfos, List.find?_cons,
      eq _ _ _ _ h.srcAt.key k₀, eq _ _ _ _ h.srcAt.key k₁, eq _ _ _ _ h.mintAt.key k₁, eq _ _ _ _ h.srcAt.key k₂,
      eq _ _ _ _ h.mintAt.key k₂, eq _ _ _ _ h.authAt.key k₂, decide_true, decide_eq_false differ,
      decide_eq_false own, decide_eq_false other]

/-! ### Accepted and ready -/

/-- The mint's supply, read from memory. -/
private theorem mint_words {mem : UInt64 → UInt8} {c : Chain} {k : Pubkey} {info : CpiAccountInfo}
    (of_ : Of mem info c k) (size : (c.acctOrEmpty k).data.size = 82) :
    mem (info.dataPtr + 45) = byteArrayRead (c.acctOrEmpty k).data 45 ∧
      memReadU64 mem (info.dataPtr + 36) = (c.acctOrEmpty k).splSupply :=
  ⟨of_.bytes.read 45 (by omega), of_.bytes.read64 36 (by omega)⟩

/-- The source and the mint do not overlap, as `Presents` lays them out. -/
private structure Apart (s m : CpiAccountInfo) : Prop where
  srcData : (s.dataPtr + 64).toNat + 65 ≤ 2 ^ 64
  amount : (s.dataPtr + 64).toNat + 8 ≤ 2 ^ 64
  supply : (m.dataPtr + 36).toNat + 8 ≤ 2 ^ 64
  words : spansDisjoint (s.dataPtr + 64) 8 (m.dataPtr + 36) 8

private theorem offset (p : UInt64) (k : Nat) (fits : p.toNat + k < 2 ^ 64) :
    (p + UInt64.ofNat k).toNat = p.toNat + k := by
  have : (UInt64.ofNat k).toNat = k := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  rw [u64_add_toNat_noWrap (by omega), this]

private theorem geometry {mem : UInt64 → UInt8} {inv : CpiInvocation} {c : Chain} {src mint auth : Pubkey}
    {amount : UInt64} {rest : List UInt8} {s m a : CpiAccountInfo}
    (at_ : Presents mem inv splTokenProgId (data amount ++ rest) (accounts src mint auth) c)
    (h : Shown mem inv c src mint auth amount s m a) (differ : src ≠ mint)
    (srcLen : s.dataLen.toNat = 165) (mintLen : m.dataLen.toNat = 82) : Apart s m := by
  have srcMember : s ∈ inv.infos := h.infos ▸ List.mem_cons_self
  have mintMember : m ∈ inv.infos := h.infos ▸ List.mem_cons_of_mem _ List.mem_cons_self
  have keys : memReadPubkey mem s.keyPtr ≠ memReadPubkey mem m.keyPtr := by
    rw [h.srcAt.key, h.mintAt.key]
    exact differ
  have ps := at_.placed srcMember
  have pm := at_.placed mintMember
  have between := at_.disjoint srcMember mintMember keys
  have sHigh := ps.high
  have mHigh := pm.high
  have sData := ps.data
  have mData := pm.data
  have at64 := offset s.dataPtr 64 (by omega)
  have at36 := offset m.dataPtr 36 (by omega)
  rw [show UInt64.ofNat 64 = 64 from rfl] at at64
  rw [show UInt64.ofNat 36 = 36 from rfl] at at36
  have eight : (8 : UInt64).toNat = 8 := rfl
  refine ⟨by omega, by omega, by omega, ?_⟩
  unfold spansDisjoint
  omega

/-- What an accepted call passed, at the level of the memory, and what it wrote. -/
theorem inverted {mem mem' : UInt64 → UInt8} {inv : CpiInvocation} {c : Chain} {src mint auth : Pubkey}
    {amount : UInt64} {s m a : CpiAccountInfo} (h : Shown mem inv c src mint auth amount s m a)
    (differ : src ≠ mint) (other : mint ≠ auth) (accepted : defaultCpiHandler mem inv = (0, mem')) :
    BurnReady c src mint auth amount ∧
      mem' = memWriteU64 (memWriteU64 (splDelegateMem mem s a amount) (s.dataPtr + 64)
        (memReadU64 mem (s.dataPtr + 64) - amount)) (m.dataPtr + 36) (memReadU64 mem (m.dataPtr + 36) - amount) := by
  have long : inv.dataLen ≥ 9 := UInt64.le_iff_toNat_le.mpr h.length
  obtain ⟨notSystem, isToken⟩ := isSplTokenV1Inv_flags h.token
  have one : ¬ inv.dataLen < 1 := fun less => by
    have := UInt64.lt_iff_toNat_lt.mp less
    exact absurd (Nat.lt_of_le_of_lt h.length this) (by decide)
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
  unfold defaultCpiHandler at accepted
  simp only [notSystem, isToken, one, nine, h.op, h.amount, found, Bool.false_eq_true, ↓reduceIte,
    show ((8 : UInt8) == 3) = false by decide, show ((8 : UInt8) == 12) = false by decide,
    show ((8 : UInt8) == 7) = false by decide, show ((8 : UInt8) == 8) = true by decide] at accepted
  by_cases invalid : (!cpiCalleeIsWritable mem inv 0 s || !cpiCalleeIsWritable mem inv 1 m ||
      !cpiCalleeIsSigner mem inv 2 r || !memEq32 mem s.ownerPtr inv.progKeyPtr ||
      !memEq32 mem m.ownerPtr inv.progKeyPtr || !(s.dataLen == 165) || !(m.dataLen == 82) ||
      mem (m.dataPtr + 45) != 1 || mem (s.dataPtr + 108) != 1 || memReadU32 mem (s.dataPtr + 109) != 0 ||
      !memEq32 mem s.dataPtr m.keyPtr) = true
  · simp only [invalid, ↓reduceIte] at accepted
    exact absurd (Prod.mk.inj accepted).1 (show (1 : UInt64) ≠ 0 by decide)
  simp only [invalid, Bool.false_eq_true, ↓reduceIte] at accepted
  by_cases refused : (!(if memReadU32 mem (s.dataPtr + 72) == 1 && memEq32 mem (s.dataPtr + 76) r.keyPtr then
      decide (memReadU64 mem (s.dataPtr + 121) ≥ amount) else memEq32 mem (s.dataPtr + 32) r.keyPtr)) = true
  · simp only [refused, ↓reduceIte] at accepted
    exact absurd (Prod.mk.inj accepted).1 (show (1 : UInt64) ≠ 0 by decide)
  simp only [refused, Bool.false_eq_true, ↓reduceIte] at accepted
  by_cases short : (decide (memReadU64 mem (s.dataPtr + 64) < amount) ||
      decide (memReadU64 mem (m.dataPtr + 36) < amount)) = true
  · simp only [short, ↓reduceIte] at accepted
    exact absurd (Prod.mk.inj accepted).1 (show (1 : UInt64) ≠ 0 by decide)
  simp only [short, Bool.false_eq_true, ↓reduceIte] at accepted
  have checked := Bool.eq_false_iff.mpr invalid
  simp only [Bool.or_eq_false_iff, Bool.not_eq_false', bne_eq_false_iff_eq, beq_iff_eq] at checked
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, srcOwner⟩, mintOwner⟩, srcLen⟩, mintLen⟩, mintInit⟩, srcInit⟩, unwrapped⟩,
    sameMint⟩ := checked
  have program : memReadPubkey mem inv.progKeyPtr = splTokenProgId := by
    obtain ⟨w0, w1, w2, w3⟩ := h.token
    unfold memReadPubkey
    rw [w0, w1, w2, w3]
    rfl
  have srcOwned : (c.acctOrEmpty src).owner = splTokenProgId := by
    rw [← h.srcAt.owner, ← program]
    exact (memEq32_iff_memReadPubkey ..).mp srcOwner
  have mintOwned : (c.acctOrEmpty mint).owner = splTokenProgId := by
    rw [← h.mintAt.owner, ← program]
    exact (memEq32_iff_memReadPubkey ..).mp mintOwner
  have srcSize : (c.acctOrEmpty src).data.size = 165 := by
    rw [← h.srcAt.size, srcLen]
    rfl
  have mintSize : (c.acctOrEmpty mint).data.size = 82 := by
    rw [← h.mintAt.size, mintLen]
    rfl
  have srcWords := words h.srcAt srcSize
  obtain ⟨w45, w36⟩ := mint_words h.mintAt mintSize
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
  have over := Bool.eq_false_iff.mpr short
  rw [Bool.or_eq_false_iff] at over
  have enough : amount ≤ (c.acctOrEmpty src).splAmount :=
    srcWords.amount ▸ UInt64.not_lt.mp (of_decide_eq_false over.1)
  have supplied : amount ≤ (c.acctOrEmpty mint).splSupply :=
    w36 ▸ UInt64.not_lt.mp (of_decide_eq_false over.2)
  refine ⟨⟨⟨srcOwned, srcSize, ?_⟩, ⟨mintOwned, mintSize⟩, ⟨w45 ▸ mintInit, srcWords.state ▸ srcInit⟩,
    srcWords.native ▸ unwrapped, allowed, enough, supplied⟩, delegateSame ▸ (Prod.mk.inj accepted).2.symm⟩
  exact srcWords.mint.symm.trans (((memEq32_iff_memReadPubkey ..).mp sameMint).trans h.mintAt.key)

/-- If the token program accepts, the accounts were as it asks. -/
theorem ready_of_accepted_trailing {mem mem' : UInt64 → UInt8} {inv : CpiInvocation} {c : Chain}
    {src mint auth : Pubkey} {amount : UInt64} {rest : List UInt8}
    (at_ : Presents mem inv splTokenProgId (data amount ++ rest) (accounts src mint auth) c)
    (differ : src ≠ mint) (other : mint ≠ auth) (accepted : defaultCpiHandler mem inv = (0, mem')) :
    BurnReady c src mint auth amount := by
  obtain ⟨s, m, a, h⟩ := shown_trailing at_
  exact (inverted h differ other accepted).1

/-- With the accounts ready and the privileges of the instruction, the token program accepts. -/
theorem accepted_of_ready_trailing {mem : UInt64 → UInt8} {inv : CpiInvocation} {c : Chain} {src mint auth : Pubkey}
    {amount : UInt64} {rest : List UInt8}
    (at_ : Presents mem inv splTokenProgId (data amount ++ rest) (accounts src mint auth) c)
    (apart : [src, mint, auth].Nodup) (ready : BurnReady c src mint auth amount)
    (privileges : ∀ s m a, inv.infos = [s, m, a] → cpiCalleeIsWritable mem inv 0 s = true ∧
      cpiCalleeIsWritable mem inv 1 m = true ∧ cpiCalleeIsSigner mem inv 2 a = true) :
    ∃ mem', defaultCpiHandler mem inv = (0, mem') := by
  obtain ⟨differ, other, own⟩ : src ≠ mint ∧ mint ≠ auth ∧ src ≠ auth := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at apart
    exact ⟨apart.1.1, apart.2.1, apart.1.2⟩
  obtain ⟨s, m, a, h⟩ := shown_trailing at_
  obtain ⟨writeSrc, writeMint, signs⟩ := privileges s m a h.infos
  have pointer : inv.metasPtr ≠ 0 := fun zero => by
    unfold cpiCalleeIsWritable at writeSrc
    rw [zero] at writeSrc
    simp at writeSrc
  have program : memReadPubkey mem inv.progKeyPtr = splTokenProgId := pubkey_of_bytes at_.program
  obtain ⟨⟨srcOwned, srcSize, srcMint⟩, ⟨mintOwned, mintSize⟩, ⟨mintInit, srcInit⟩, unwrapped, allowed, enough,
    supplied⟩ := ready
  have srcLen : s.dataLen = 165 := UInt64.toNat_inj.mp (h.srcAt.size.trans srcSize)
  have mintLen : m.dataLen = 82 := UInt64.toNat_inj.mp (h.mintAt.size.trans mintSize)
  have srcWords := words h.srcAt srcSize
  obtain ⟨w45, w36⟩ := mint_words h.mintAt mintSize
  have long : inv.dataLen ≥ 9 := UInt64.le_iff_toNat_le.mpr h.length
  obtain ⟨notSystem, isToken⟩ := isSplTokenV1Inv_flags h.token
  have one : ¬ inv.dataLen < 1 := fun less => by
    have := UInt64.lt_iff_toNat_lt.mp less
    exact absurd (Nat.lt_of_le_of_lt h.length this) (by decide)
  have nine : ¬ inv.dataLen < 9 := UInt64.not_lt.mpr long
  obtain ⟨r, found, -, same⟩ := resolved h differ other pointer
  rw [same own] at found
  have one_ : memEq32 mem s.ownerPtr inv.progKeyPtr = true :=
    (memEq32_iff_memReadPubkey ..).mpr (by rw [h.srcAt.owner, program, srcOwned])
  have two : memEq32 mem m.ownerPtr inv.progKeyPtr = true :=
    (memEq32_iff_memReadPubkey ..).mpr (by rw [h.mintAt.owner, program, mintOwned])
  have mints : memEq32 mem s.dataPtr m.keyPtr = true :=
    (memEq32_iff_memReadPubkey ..).mpr (by rw [srcWords.mint, h.mintAt.key, srcMint])
  have plain : memReadU32 mem (s.dataPtr + 109) = 0 := srcWords.native.trans unwrapped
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
  have covered : (decide (memReadU64 mem (s.dataPtr + 64) < amount) ||
      decide (memReadU64 mem (m.dataPtr + 36) < amount)) = false := by
    rw [srcWords.amount, w36, Bool.or_eq_false_iff]
    exact ⟨decide_eq_false (UInt64.not_lt.mpr enough), decide_eq_false (UInt64.not_lt.mpr supplied)⟩
  unfold defaultCpiHandler
  simp only [notSystem, isToken, one, nine, h.op, h.amount, found, Bool.false_eq_true, ↓reduceIte,
    show ((8 : UInt8) == 3) = false by decide, show ((8 : UInt8) == 12) = false by decide,
    show ((8 : UInt8) == 7) = false by decide, show ((8 : UInt8) == 8) = true by decide]
  simp only [writeSrc, writeMint, signs, one_, two, mints, srcLen, mintLen, w45, mintInit, srcWords.state, srcInit,
    plain, granted, covered, Bool.not_true, Bool.or_self, bne_self_eq_false, beq_self_eq_true, Bool.false_eq_true,
    ↓reduceIte]
  exact ⟨_, rfl⟩

/-- Only the source and the mint can be written: the authority is passed read-only. -/
private theorem written {mem : UInt64 → UInt8} {inv : CpiInvocation} {c : Chain} {src mint auth : Pubkey}
    {amount : UInt64} {rest : List UInt8} {s m a info : CpiAccountInfo}
    (at_ : Presents mem inv splTokenProgId (data amount ++ rest) (accounts src mint auth) c)
    (h : Shown mem inv c src mint auth amount s m a) (apart : [src, mint, auth].Nodup) (listed : info ∈ inv.infos)
    (allows : cpiMetaAllowsWrite mem inv info = true) : info = s ∨ info = m := by
  rw [h.infos] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with e | e | rfl
  · exact .inl e
  · exact .inr e
  refine absurd allows (Bool.eq_false_iff.mp ?_)
  refine cpiMetaAllowsWrite_false_of_metas_not_writable mem inv info fun one member writable => ?_
  have shown_ : (memReadBytes mem one.pubkeyPtr 32, one.isWritable, one.isSigner) ∈
      (accounts src mint auth).map fun x => (pubkeyToBytes x.1, x.2) :=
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

/-- Where the program answers as Solana's token program does, a `Burn` from accounts that are ready is accepted, with
the limits that `Accepts` asks for: the called program changes only bytes of the two accounts' data. -/
theorem accepts_of_ready_trailing {pid : Pubkey} {cpi : VerifyCpiHandler} {c : Chain} {src mint auth : Pubkey}
    {amount : UInt64} (rest : List UInt8) (policy : CpiPolicyNested pid cpi) (apart : [src, mint, auth].Nodup)
    (ready : BurnReady c src mint auth amount) :
    Accepts cpi splTokenProgId (data amount ++ rest) (accounts src mint auth) c := by
  intro mem inv shown_
  obtain ⟨differ, other, own⟩ : src ≠ mint ∧ mint ≠ auth ∧ src ≠ auth := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at apart
    exact ⟨apart.1.1, apart.2.1, apart.1.2⟩
  obtain ⟨s, m, a, h⟩ := shown_trailing shown_
  obtain ⟨mem', accepted⟩ := accepted_of_ready_trailing shown_ apart ready fun s' m' a' infos => by
    have declared := shown_.privileges
    refine ⟨?_, ?_, ?_⟩
    · refine (declared 0 _ s' rfl ?_).1 rfl
      rw [infos]
      rfl
    · refine (declared 1 _ m' rfl ?_).1 rfl
      rw [infos]
      rfl
    · refine (declared 2 _ a' rfl ?_).2 rfl
      rw [infos]
      rfl
  have writes := (inverted h differ other accepted).2
  have member : s ∈ inv.infos ∧ m ∈ inv.infos := by
    rw [h.infos]
    exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
  have srcLen : s.dataLen.toNat = 165 := h.srcAt.size.trans ready.source.2.1
  have mintLen : m.dataLen.toNat = 82 := h.mintAt.size.trans ready.mintAccount.2
  have small : ∀ info ∈ inv.infos, cpiMetaAllowsWrite mem inv info = true → info.dataLen ≤ MAX_ACCOUNT_DATA_LEN :=
      fun info listed allows => by
    have max : MAX_ACCOUNT_DATA_LEN.toNat = 10485760 := rfl
    refine UInt64.le_iff_toNat_le.mpr ?_
    rcases written shown_ h apart listed allows with rfl | rfl
    · omega
    · omega
  refine ⟨mem', (policy.token_call shown_.program (h.op ▸ by decide)) ▸ accepted,
    shown_.within_limits small fun x outside => ?_⟩
  have g := geometry shown_ h differ srcLen mintLen
  have off : ∀ (info : CpiAccountInfo), info ∈ inv.infos → ∀ (k len : Nat), k + len ≤ info.dataLen.toNat →
      ¬ (info.dataPtr.toNat + k ≤ x.toNat ∧ x.toNat < info.dataPtr.toNat + k + len) :=
    fun info listed k len fits within => by
      refine outside info listed ?_
      unfold inSpanNat
      omega
  have srcHigh := (shown_.placed member.1).high
  have srcData := (shown_.placed member.1).data
  have mintHigh := (shown_.placed member.2).high
  have mintData := (shown_.placed member.2).data
  have at64 := offset s.dataPtr 64 (by omega)
  have at72 := offset s.dataPtr 72 (by omega)
  have at121 := offset s.dataPtr 121 (by omega)
  have at36 := offset m.dataPtr 36 (by omega)
  rw [show UInt64.ofNat 64 = 64 from rfl] at at64
  rw [show UInt64.ofNat 72 = 72 from rfl] at at72
  rw [show UInt64.ofNat 121 = 121 from rfl] at at121
  rw [show UInt64.ofNat 36 = 36 from rfl] at at36
  have eight : (8 : UInt64).toNat = 8 := rfl
  have delegate : splDelegateMem mem s a amount x = mem x := by
    refine splDelegateMem_frame g.srcData x (fun inside => ?_) (fun inside => ?_)
    · unfold inSpan at inside
      rw [at121, eight] at inside
      exact off s member.1 121 8 (by omega) inside
    · unfold inSpanNat at inside
      rw [at72] at inside
      exact off s member.1 72 36 (by omega) inside
  rw [writes, memWriteU64_outside _ _ _ _ g.supply fun inside => ?_,
    memWriteU64_outside _ _ _ _ g.amount fun inside => ?_]
  · exact delegate
  · unfold inSpan at inside
    rw [at64, eight] at inside
    exact off s member.1 64 8 (by omega) inside
  · unfold inSpan at inside
    rw [at36, eight] at inside
    exact off m member.2 36 8 (by omega) inside

/-! ### What it did -/

/-- If the token program accepts a `Burn` and `c'` holds what it left in the accounts it owns, then the tokens are
gone from `c` to `c'`. `answered` is what `Handler.accepted_call` and `Handler.accepted_signed` give. -/
theorem burned_trailing {mem mem' : UInt64 → UInt8} {inv : CpiInvocation} {c c' : Chain} {src mint auth : Pubkey}
    {amount : UInt64} {rest : List UInt8}
    (at_ : Presents mem inv splTokenProgId (data amount ++ rest) (accounts src mint auth) c)
    (differ : src ≠ mint) (other : mint ≠ auth) (accepted : defaultCpiHandler mem inv = (0, mem'))
    (answered : Answered mem' inv splTokenProgId (accounts src mint auth) c c') :
    Burned c c' mint src auth amount := by
  obtain ⟨s, m, a, h⟩ := shown_trailing at_
  obtain ⟨ready, writes⟩ := inverted h differ other accepted
  have srcSize : (c.acctOrEmpty src).data.size = 165 := ready.source.2.1
  have mintSize : (c.acctOrEmpty mint).data.size = 82 := ready.mintAccount.2
  have srcLen : s.dataLen.toNat = 165 := h.srcAt.size.trans srcSize
  have mintLen : m.dataLen.toNat = 82 := h.mintAt.size.trans mintSize
  have g := geometry at_ h differ srcLen mintLen
  have srcMember : s ∈ inv.infos := h.infos ▸ List.mem_cons_self
  have mintMember : m ∈ inv.infos := h.infos ▸ List.mem_cons_of_mem _ List.mem_cons_self
  have keys : memReadPubkey mem s.keyPtr ≠ memReadPubkey mem m.keyPtr := by
    rw [h.srcAt.key, h.mintAt.key]
    exact differ
  have ps := at_.placed srcMember
  have pm := at_.placed mintMember
  have between := at_.disjoint srcMember mintMember keys
  have sHigh := ps.high
  have mHigh := pm.high
  have sData := ps.data
  have mData := pm.data
  have sOwner := ps.owner
  have mOwner := pm.owner
  have sLow := ps.low
  have mLow := pm.low
  have eight : (8 : UInt64).toNat = 8 := rfl
  have at64 := offset s.dataPtr 64 (by omega)
  have at72 := offset s.dataPtr 72 (by omega)
  have at121 := offset s.dataPtr 121 (by omega)
  have at36 := offset m.dataPtr 36 (by omega)
  rw [show UInt64.ofNat 64 = 64 from rfl] at at64
  rw [show UInt64.ofNat 72 = 72 from rfl] at at72
  rw [show UInt64.ofNat 121 = 121 from rfl] at at121
  rw [show UInt64.ofNat 36 = 36 from rfl] at at36
  have two := twoWords (mem := splDelegateMem mem s a amount) (memReadU64 mem (s.dataPtr + 64) - amount)
    (memReadU64 mem (m.dataPtr + 36) - amount) g.amount g.supply g.words
  rw [← writes] at two
  obtain ⟨newAmount, newSupply, frame_⟩ := two
  have frame : ∀ x : UInt64, (x.toNat < s.lamportsPtr.toNat + 80 ∨ s.lamportsPtr.toNat + 88 ≤ x.toNat) →
      (x.toNat < m.lamportsPtr.toNat + 52 ∨ m.lamportsPtr.toNat + 60 ≤ x.toNat) →
      mem' x = splDelegateMem mem s a amount x := fun x one two => by
    refine frame_ x (fun inside => ?_) (fun inside => ?_)
    all_goals
      unfold inSpan at inside
      omega
  have delegateFrame : ∀ x : UInt64, (x.toNat < s.lamportsPtr.toNat + 88 ∨ s.lamportsPtr.toNat + 145 ≤ x.toNat) →
      splDelegateMem mem s a amount x = mem x := fun x out => by
    refine splDelegateMem_frame g.srcData x (fun inside => ?_) (fun inside => ?_)
    · unfold inSpan at inside
      omega
    · unfold inSpanNat at inside
      omega
  have untouched : ∀ x : UInt64, (x.toNat < s.lamportsPtr.toNat + 80 ∨ s.lamportsPtr.toNat + 145 ≤ x.toNat) →
      (x.toNat < m.lamportsPtr.toNat + 52 ∨ m.lamportsPtr.toNat + 60 ≤ x.toNat) → mem' x = mem x :=
    fun x one two => (frame x (by omega) two).trans (delegateFrame x (by omega))
  have held : ∀ (info : CpiAccountInfo) (k : Pubkey), info ∈ inv.infos → (c.acctOrEmpty k).owner = splTokenProgId →
      (∃ i : Nat, (accounts src mint auth)[i]? = some (k, true, false) ∧ inv.infos[i]? = some info) →
      (∀ x : UInt64, inSpan (info.lamportsPtr + 8) 8 x → mem' x = mem x) → (info.lamportsPtr + 8).toNat + 8 ≤ 2 ^ 64 →
      CpiAccountSnapshot.of (c'.acctOrEmpty k) = { cpiSnapshot mem' info with key := pubkeyToBytes k } :=
    fun info k member owned ⟨i, declared, here⟩ same fits => by
      refine answered i _ info declared here rfl owned ?_
      exact (memReadU64_eq_of_span fits same).trans (at_.lengths info member).symm
  have lenAt : ∀ info : CpiAccountInfo, info.lamportsPtr.toNat + 16 + info.dataLen.toNat < 2 ^ 64 →
      (info.lamportsPtr + 8).toNat = info.lamportsPtr.toNat + 8 := fun info high => by
    rw [u64_add_toNat_noWrap (by omega), eight]
  have sLen := lenAt s sHigh
  have mLen := lenAt m mHigh
  have srcNow := held s src srcMember ready.source.1 ⟨0, rfl, h.infos ▸ rfl⟩ (fun x inside => by
    unfold inSpan at inside
    exact untouched x (by omega) (by omega)) (by omega)
  have mintNow := held m mint mintMember ready.mintAccount.1 ⟨1, rfl, h.infos ▸ rfl⟩ (fun x inside => by
    unfold inSpan at inside
    exact untouched x (by omega) (by omega)) (by omega)
  unfold CpiAccountSnapshot.of cpiSnapshot at srcNow mintNow
  injection srcNow with _ srcLamports srcOwnerNow srcData
  injection mintNow with _ mintLamports mintOwnerNow mintData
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
    exact untouched x (by omega) (by omega)) srcOwnerNow
  have mintOwnerKept := owner m mint _ h.mintAt (by omega) (fun x inside => by
    unfold inSpan at inside
    rw [show (32 : UInt64).toNat = 32 from rfl] at inside
    exact untouched x (by omega) (by omega)) mintOwnerNow
  have srcShows := shows_of_bytes srcData.symm
  have mintShows := shows_of_bytes mintData.symm
  have srcSizeNow : (c'.acctOrEmpty src).data.size = 165 := srcShows.1.symm.trans srcLen
  have mintSizeNow : (c'.acctOrEmpty mint).data.size = 82 := mintShows.1.symm.trans mintLen
  have srcAmount : (c'.acctOrEmpty src).splAmount = (c.acctOrEmpty src).splAmount - amount := by
    change byteArrayReadU64 (c'.acctOrEmpty src).data 64 = byteArrayReadU64 (c.acctOrEmpty src).data 64 - amount
    rw [← srcShows.2.read64 64 (by omega), ← h.srcAt.bytes.read64 64 (by omega),
      show UInt64.ofNat 64 = 64 from rfl]
    exact newAmount
  have supplyNow : (c'.acctOrEmpty mint).splSupply = (c.acctOrEmpty mint).splSupply - amount := by
    change byteArrayReadU64 (c'.acctOrEmpty mint).data 36 = byteArrayReadU64 (c.acctOrEmpty mint).data 36 - amount
    rw [← mintShows.2.read64 36 (by omega), ← h.mintAt.bytes.read64 36 (by omega),
      show UInt64.ofNat 36 = 36 from rfl]
    exact newSupply
  have same : ∀ (info : CpiAccountInfo) (k : Pubkey) (size : Nat), Of mem info c k →
      (c.acctOrEmpty k).data.size = size → (c'.acctOrEmpty k).data.size = size →
      Shows mem' info.dataPtr (c'.acctOrEmpty k).data →
      ∀ j, (j < size → mem' (info.dataPtr + UInt64.ofNat j) = mem (info.dataPtr + UInt64.ofNat j)) →
      byteArrayRead (c'.acctOrEmpty k).data j = byteArrayRead (c.acctOrEmpty k).data j :=
    fun info k size of_ was now shows j kept => by
      by_cases lt : j < size
      · rw [← shows.read j (by omega), ← of_.bytes.read j (by omega)]
        exact kept lt
      · unfold byteArrayRead
        rw [dite_eq_right (by omega), dite_eq_right (by omega)]
  have srcByte : ∀ j, j < 165 → (j < 64 ∨ 129 ≤ j) →
      mem' (s.dataPtr + UInt64.ofNat j) = mem (s.dataPtr + UInt64.ofNat j) := fun j lt out => by
    have := offset s.dataPtr j (by omega)
    exact untouched _ (by omega) (by omega)
  have delegateKept : ∀ j, 76 ≤ j → j < 121 →
      splDelegateMem mem s a amount (s.dataPtr + UInt64.ofNat j) = mem (s.dataPtr + UInt64.ofNat j) :=
    fun j low high => by
      have where_ := offset s.dataPtr j (by omega)
      by_cases spend : DelegateSpend mem s a amount
      · by_cases zero : memReadU64 mem (s.dataPtr + 121) - amount = 0
        · by_cases inKey : j < 108
          · refine (splDelegateMem_clears g.srcData spend zero).2 _ ?_
            unfold inSpanNat
            have at76 := offset s.dataPtr 76 (by omega)
            rw [show UInt64.ofNat 76 = 76 from rfl] at at76
            rw [where_, at76]
            omega
          · refine splDelegateMem_frame g.srcData _ (fun inside => ?_) (fun inside => ?_)
            · unfold inSpan at inside
              omega
            · unfold inSpanNat at inside
              omega
        · by_cases inKey : j < 108
          · refine splDelegateMem_keeps g.srcData spend zero _ ?_
            unfold inSpanNat
            rw [where_, at72]
            omega
          · refine splDelegateMem_frame g.srcData _ (fun inside => ?_) (fun inside => ?_)
            · unfold inSpan at inside
              omega
            · unfold inSpanNat at inside
              omega
      · rw [splDelegateMem_noDelegate spend]
  have keptByte : ∀ j, 76 ≤ j → j < 121 →
      mem' (s.dataPtr + UInt64.ofNat j) = mem (s.dataPtr + UInt64.ofNat j) := fun j low high => by
    have := offset s.dataPtr j (by omega)
    exact (frame _ (by omega) (by omega)).trans (delegateKept j low high)
  have srcPlain : (c.acctOrEmpty src).splDelegateOpt = 0 → ∀ j, j < 165 → (j < 64 ∨ 72 ≤ j) →
      mem' (s.dataPtr + UInt64.ofNat j) = mem (s.dataPtr + UInt64.ofNat j) := fun none j lt out => by
    have := offset s.dataPtr j (by omega)
    have noSpend : ¬ DelegateSpend mem s a amount := fun spend => by
      have opt := spend.1
      have read := h.srcAt.bytes.read32 72 (by omega)
      rw [show UInt64.ofNat 72 = 72 from rfl] at read
      rw [read] at opt
      exact absurd (none.symm.trans opt) (by decide)
    rw [frame _ (by omega) (by omega), splDelegateMem_noDelegate noSpend]
  have mintByte : ∀ j, j < 82 → (j < 36 ∨ 44 ≤ j) →
      mem' (m.dataPtr + UInt64.ofNat j) = mem (m.dataPtr + UInt64.ofNat j) := fun j lt out => by
    have := offset m.dataPtr j (by omega)
    exact untouched _ (by omega) (by omega)
  have srcLam : (c'.acctOrEmpty src).lamports = (c.acctOrEmpty src).lamports := by
    rw [srcLamports, ← h.srcAt.lamports]
    exact memReadU64_eq_of_span (by omega) fun x inside => by
      unfold inSpan at inside
      rw [eight] at inside
      exact untouched x (by omega) (by omega)
  have mintLam : (c'.acctOrEmpty mint).lamports = (c.acctOrEmpty mint).lamports := by
    rw [mintLamports, ← h.mintAt.lamports]
    exact memReadU64_eq_of_span (by omega) fun x inside => by
      unfold inSpan at inside
      rw [eight] at inside
      exact untouched x (by omega) (by omega)
  have enough := UInt64.le_iff_toNat_le.mp ready.balance
  have supplied := UInt64.le_iff_toNat_le.mp ready.supply
  refine ⟨ready.source, ready.mintAccount, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨srcLam, mintLam⟩⟩
  · have allowed := ready.allowed
    by_cases delegated : (c.acctOrEmpty src).splDelegateOpt = 1 ∧ (c.acctOrEmpty src).splDelegate = auth
    · rw [ite_eq_left delegated] at allowed
      exact Or.inr ⟨delegated.1, delegated.2, UInt64.le_iff_toNat_le.mp allowed⟩
    · rw [ite_eq_right delegated] at allowed
      exact Or.inl allowed
  · rw [srcAmount, UInt64.toNat_sub_of_le _ _ ready.balance]
    exact Nat.sub_add_cancel enough
  · rw [supplyNow, UInt64.toNat_sub_of_le _ _ ready.supply]
    exact Nat.sub_add_cancel supplied
  · exact ⟨srcOwnerKept, srcSizeNow.trans srcSize.symm, fun _ => srcLam, fun j out =>
      same s src 165 h.srcAt srcSize srcSizeNow srcShows.2 j fun lt => srcByte j lt out⟩
  · exact fun j low high => same s src 165 h.srcAt srcSize srcSizeNow srcShows.2 j fun _ => keptByte j low high
  · intro none
    exact ⟨srcOwnerKept, srcSizeNow.trans srcSize.symm, fun _ => srcLam, fun j out =>
      same s src 165 h.srcAt srcSize srcSizeNow srcShows.2 j fun lt => srcPlain none j lt out⟩
  · exact ⟨mintOwnerKept, mintSizeNow.trans mintSize.symm, fun _ => mintLam, fun j out =>
      same m mint 82 h.mintAt mintSize mintSizeNow mintShows.2 j fun lt => mintByte j lt out⟩

/-! ### Without trailing bytes -/

theorem shown {mem : UInt64 → UInt8} {inv : CpiInvocation} {c : Chain} {src mint auth : Pubkey} {amount : UInt64}
    (at_ : Presents mem inv splTokenProgId (data amount) (accounts src mint auth) c) :
    ∃ s m a, Shown mem inv c src mint auth amount s m a :=
  shown_trailing (rest := []) ((List.append_nil (data amount)).symm ▸ at_)

theorem ready_of_accepted {mem mem' : UInt64 → UInt8} {inv : CpiInvocation} {c : Chain} {src mint auth : Pubkey}
    {amount : UInt64} (at_ : Presents mem inv splTokenProgId (data amount) (accounts src mint auth) c)
    (differ : src ≠ mint) (other : mint ≠ auth) (accepted : defaultCpiHandler mem inv = (0, mem')) :
    BurnReady c src mint auth amount :=
  ready_of_accepted_trailing (rest := []) ((List.append_nil (data amount)).symm ▸ at_) differ other accepted

theorem accepted_of_ready {mem : UInt64 → UInt8} {inv : CpiInvocation} {c : Chain} {src mint auth : Pubkey}
    {amount : UInt64} (at_ : Presents mem inv splTokenProgId (data amount) (accounts src mint auth) c)
    (apart : [src, mint, auth].Nodup) (ready : BurnReady c src mint auth amount)
    (privileges : ∀ s m a, inv.infos = [s, m, a] → cpiCalleeIsWritable mem inv 0 s = true ∧
      cpiCalleeIsWritable mem inv 1 m = true ∧ cpiCalleeIsSigner mem inv 2 a = true) :
    ∃ mem', defaultCpiHandler mem inv = (0, mem') :=
  accepted_of_ready_trailing (rest := []) ((List.append_nil (data amount)).symm ▸ at_) apart ready privileges

theorem accepts_of_ready {pid : Pubkey} {cpi : VerifyCpiHandler} {c : Chain} {src mint auth : Pubkey} {amount : UInt64}
    (policy : CpiPolicyNested pid cpi) (apart : [src, mint, auth].Nodup) (ready : BurnReady c src mint auth amount) :
    Accepts cpi splTokenProgId (data amount) (accounts src mint auth) c :=
  List.append_nil (data amount) ▸ accepts_of_ready_trailing [] policy apart ready

theorem burned {mem mem' : UInt64 → UInt8} {inv : CpiInvocation} {c c' : Chain} {src mint auth : Pubkey}
    {amount : UInt64} (at_ : Presents mem inv splTokenProgId (data amount) (accounts src mint auth) c)
    (differ : src ≠ mint) (other : mint ≠ auth) (accepted : defaultCpiHandler mem inv = (0, mem'))
    (answered : Answered mem' inv splTokenProgId (accounts src mint auth) c c') :
    Burned c c' mint src auth amount :=
  burned_trailing (rest := []) ((List.append_nil (data amount)).symm ▸ at_) differ other accepted answered

/-- A call of a handler that burned tokens: what `Handler.accepted_call` and `Handler.accepted_signed` give, for a
`Burn`. `c₁` is the chain at the time of the call, after the handler's writes. -/
theorem of_accepted_call {pid src mint auth : Pubkey} {amount : UInt64}
    {writes : List (Pubkey × HandlerContract.Contract.Words)} {c c' : Chain} (differ : src ≠ mint) (other : mint ≠ auth)
    (call : AcceptedCall defaultCpiHandler splTokenProgId (data amount) (accounts src mint auth) pid writes c c') :
    ∃ c₁, Wrote c c₁ pid writes ∧ Burned c₁ c' mint src auth amount := by
  obtain ⟨c₁, mem, inv, mem', wrote, presents, accepted, answered⟩ := call
  exact ⟨c₁, wrote, burned presents differ other accepted answered⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.SplBurn."

end LeanSVM.Verify.SplBurn
