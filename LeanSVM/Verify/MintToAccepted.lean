import LeanSVM.Verify.ConstructiveTokenOpsAuto
import LeanSVM.Verify.HandlerCpiWriteback
import LeanSVM.Verify.TokenWords
import LeanSVM.Verify.TransactionHandlerCall
import LeanSVM.Verify.PromiseWords

/-!
# When the classic token program accepts `MintTo`, and what it then did

For a call that shows the token program a mint, a destination and an authority (`Presents`), in that order:

- `ready_of_accepted`: if `defaultCpiHandler` accepts, the chain had what `MintReady` asks.
- `accepted_of_ready`: with `MintReady` and the privileges, it accepts.
- `accepts_of_ready`: with the CPI policy and `MintReady`, the call is `Accepts`ed, as `meets_calls` asks.
- `minted`: if it accepts and a chain shows the two accounts as the program left them, that chain has `Minted`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.SplMintTo
open LeanSVM LeanSVM.CPI LeanSVM.Verify

/-- The data of `MintTo`. -/
def data (amount : UInt64) : List UInt8 := 7 :: u64ToLeBytes amount

/-- The accounts of `MintTo`: mint and destination writable, the authority signing. -/
def accounts (mint dst auth : Pubkey) : List (Pubkey × Bool × Bool) :=
  [(mint, true, false), (dst, true, false), (auth, false, true)]

/-- What the token program asks of the accounts before a `MintTo` of `amount`. `initialized` also excludes a frozen
destination, whose state byte is 2. -/
structure MintReady (c : Chain) (mint dst auth : Pubkey) (amount : UInt64) : Prop where
  destination : IsTokenAccount c mint dst
  mintAccount : (c.acctOrEmpty mint).owner = splTokenProgId ∧ (c.acctOrEmpty mint).data.size = 82
  allowed : byteArrayReadU32 (c.acctOrEmpty mint).data 0 = 1 ∧
    byteArrayReadPubkey (c.acctOrEmpty mint).data 4 = auth
  initialized : byteArrayRead (c.acctOrEmpty mint).data 45 = 1 ∧ byteArrayRead (c.acctOrEmpty dst).data 108 = 1
  room : (c.acctOrEmpty mint).splSupply.toNat + amount.toNat < 2 ^ 64 ∧
    (c.acctOrEmpty dst).splAmount.toNat + amount.toNat < 2 ^ 64

/-- The 8 bytes at `w` are not in the key, owner or lamports of the account of `info`. -/
def OffHeader (w : UInt64) (info : CpiAccountInfo) : Prop :=
  spansDisjoint w 8 info.keyPtr 32 ∧ spansDisjoint w 8 info.ownerPtr 32 ∧ spansDisjoint w 8 info.lamportsPtr 8

/-- The two balances that `MintTo` writes overlap nothing else of the two accounts. This is a fact of how the runtime
lays accounts out; `Presents` does not say it. -/
structure Separate (mint dst : CpiAccountInfo) : Prop where
  mintFits : mint.dataPtr.toNat + 82 ≤ 2 ^ 64
  dstFits : dst.dataPtr.toNat + 165 ≤ 2 ^ 64
  headerFits : mint.lamportsPtr.toNat + 8 ≤ 2 ^ 64 ∧ dst.lamportsPtr.toNat + 8 ≤ 2 ^ 64
  supply : spansDisjoint (mint.dataPtr + 36) 8 dst.dataPtr 165 ∧ OffHeader (mint.dataPtr + 36) mint ∧
    OffHeader (mint.dataPtr + 36) dst
  balance : spansDisjoint (dst.dataPtr + 64) 8 mint.dataPtr 82 ∧ OffHeader (dst.dataPtr + 64) mint ∧
    OffHeader (dst.dataPtr + 64) dst

/-! ### Reading what a snapshot shows -/

theorem bytes_length (mem : UInt64 → UInt8) : ∀ (n : Nat) (p : UInt64), (memReadBytes mem p n).length = n
  | 0, _ => rfl
  | n + 1, p => congrArg (· + 1) (bytes_length mem n (p + 1))

theorem bytes_get (mem : UInt64 → UInt8) : ∀ (n : Nat) (p : UInt64) (k : Nat), k < n →
    (memReadBytes mem p n)[k]? = some (mem (p + UInt64.ofNat k))
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, p, 0, _ => by
    change some (mem p) = some (mem (p + 0))
    rw [UInt64.add_zero]
  | n + 1, p, k + 1, h => by
    change (memReadBytes mem (p + 1) n)[k]? = _
    rw [bytes_get mem n (p + 1) k (by omega), UInt64.add_assoc]
    rw [UInt64.add_comm 1, show UInt64.ofNat (k + 1) = UInt64.ofNat k + 1 from UInt64.ofNat_add k 1]

/-- The `size` bytes at `p` are the bytes of `ba`. -/
def Shows (mem : UInt64 → UInt8) (p : UInt64) (ba : ByteArray) : Prop :=
  ∀ k, k < ba.size → mem (p + UInt64.ofNat k) = byteArrayRead ba k

theorem shows_of_bytes {mem : UInt64 → UInt8} {p len : UInt64} {ba : ByteArray}
    (same : memReadBytes mem p len.toNat = ba.data.toList) : len.toNat = ba.size ∧ Shows mem p ba := by
  have size : len.toNat = ba.size := by
    have := congrArg List.length same
    rwa [bytes_length, Array.length_toList] at this
  refine ⟨size, fun k lt => ?_⟩
  have here := bytes_get mem len.toNat p k (by omega)
  rw [same, Array.getElem?_toList, Array.getElem?_eq_getElem (show k < ba.data.size from lt)] at here
  have value := Option.some.inj here
  unfold byteArrayRead
  rw [dite_eq_left lt, ← value]
  rfl

private theorem step (p : UInt64) (off k : Nat) :
    p + UInt64.ofNat off + UInt64.ofNat k = p + UInt64.ofNat (off + k) := by
  rw [UInt64.add_assoc, UInt64.ofNat_add]

theorem Shows.read {mem : UInt64 → UInt8} {p : UInt64} {ba : ByteArray} (at_ : Shows mem p ba) (off : Nat)
    (lt : off < ba.size) : mem (p + UInt64.ofNat off) = byteArrayRead ba off := at_ off lt

theorem Shows.read32 {mem : UInt64 → UInt8} {p : UInt64} {ba : ByteArray} (at_ : Shows mem p ba) (off : Nat)
    (lt : off + 4 ≤ ba.size) : memReadU32 mem (p + UInt64.ofNat off) = byteArrayReadU32 ba off := by
  have one : p + UInt64.ofNat off + 1 = p + UInt64.ofNat (off + 1) := step p off 1
  have two : p + UInt64.ofNat off + 2 = p + UInt64.ofNat (off + 2) := step p off 2
  have three : p + UInt64.ofNat off + 3 = p + UInt64.ofNat (off + 3) := step p off 3
  unfold memReadU32 byteArrayReadU32
  rw [one, two, three, at_ off (by omega), at_ (off + 1) (by omega), at_ (off + 2) (by omega),
    at_ (off + 3) (by omega)]

theorem Shows.read64 {mem : UInt64 → UInt8} {p : UInt64} {ba : ByteArray} (at_ : Shows mem p ba) (off : Nat)
    (lt : off + 8 ≤ ba.size) : memReadU64 mem (p + UInt64.ofNat off) = byteArrayReadU64 ba off := by
  have four : p + UInt64.ofNat off + 4 = p + UInt64.ofNat (off + 4) := step p off 4
  unfold memReadU64 byteArrayReadU64
  rw [four, at_.read32 off (by omega), at_.read32 (off + 4) (by omega)]

theorem Shows.readPubkey {mem : UInt64 → UInt8} {p : UInt64} {ba : ByteArray} (at_ : Shows mem p ba) (off : Nat)
    (lt : off + 32 ≤ ba.size) : memReadPubkey mem (p + UInt64.ofNat off) = byteArrayReadPubkey ba off := by
  have a : p + UInt64.ofNat off + 8 = p + UInt64.ofNat (off + 8) := step p off 8
  have b : p + UInt64.ofNat off + 16 = p + UInt64.ofNat (off + 16) := step p off 16
  have d : p + UInt64.ofNat off + 24 = p + UInt64.ofNat (off + 24) := step p off 24
  unfold memReadPubkey byteArrayReadPubkey
  rw [a, b, d, at_.read64 off (by omega), at_.read64 (off + 8) (by omega), at_.read64 (off + 16) (by omega),
    at_.read64 (off + 24) (by omega)]

theorem pubkey_of_bytes {mem : UInt64 → UInt8} {p : UInt64} {k : Pubkey}
    (same : memReadBytes mem p 32 = pubkeyToBytes k) : memReadPubkey mem p = k := by
  rw [memReadBytes_32_eq_pubkeyToBytes_mem] at same
  exact pubkeyToBytes_injective same

/-! ### What the call shows -/

/-- The account `info` shows the account at `k` of `c`. -/
structure Of (mem : UInt64 → UInt8) (info : CpiAccountInfo) (c : Chain) (k : Pubkey) : Prop where
  key : memReadPubkey mem info.keyPtr = k
  lamports : memReadU64 mem info.lamportsPtr = (c.acctOrEmpty k).lamports
  owner : memReadPubkey mem info.ownerPtr = (c.acctOrEmpty k).owner
  size : info.dataLen.toNat = (c.acctOrEmpty k).data.size
  bytes : Shows mem info.dataPtr (c.acctOrEmpty k).data

theorem of_snapshot {mem : UInt64 → UInt8} {info : CpiAccountInfo} {c : Chain} {k : Pubkey}
    (same : cpiSnapshot mem info = CpiAccountSnapshot.of (c.acctOrEmpty k)) : Of mem info c k := by
  unfold cpiSnapshot CpiAccountSnapshot.of at same
  injection same with key lamports owner bytes
  rw [HandlerCpiWriteback.acctOrEmpty_key] at key
  have both := shows_of_bytes bytes
  exact ⟨pubkey_of_bytes key, lamports, pubkey_of_bytes owner, both.1, both.2⟩

/-- The three accounts of the call, in order. -/
structure Shown (mem : UInt64 → UInt8) (inv : CpiInvocation) (c : Chain) (mint dst auth : Pubkey) (amount : UInt64)
    (m d a : CpiAccountInfo) : Prop where
  infos : inv.infos = [m, d, a]
  mintAt : Of mem m c mint
  dstAt : Of mem d c dst
  authAt : Of mem a c auth
  token : isSplTokenV1Inv mem inv
  length : inv.dataLen.toNat = 9
  op : mem inv.dataPtr = 7
  amount : memReadU64 mem (inv.dataPtr + 1) = amount
  metas : ∃ m₀ m₁ m₂, decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat = [m₀, m₁, m₂] ∧
    memReadPubkey mem m₀.pubkeyPtr = mint ∧ memReadPubkey mem m₁.pubkeyPtr = dst ∧
    memReadPubkey mem m₂.pubkeyPtr = auth
  count : inv.metasLen = 3

theorem shown {mem : UInt64 → UInt8} {inv : CpiInvocation} {c : Chain} {mint dst auth : Pubkey} {amount : UInt64}
    (at_ : Presents mem inv splTokenProgId (data amount) (accounts mint dst auth) c) :
    ∃ m d a, Shown mem inv c mint dst auth amount m d a := by
  have infos := at_.infos
  unfold accounts at infos
  have three_ : inv.infos.length = 3 := by
    have := congrArg List.length infos
    rwa [List.length_map] at this
  obtain ⟨m, d, a, h⟩ : ∃ m d a, inv.infos = [m, d, a] :=
    ⟨_, _, _, List.eq_getElem_of_length_eq_three _ three_⟩
  · rw [h] at infos
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at infos
    have length : inv.dataLen.toNat = 9 := by
      have := congrArg List.length at_.data
      rwa [bytes_length] at this
    have bytes := at_.data
    rw [length] at bytes
    change mem inv.dataPtr :: memReadBytes mem (inv.dataPtr + 1) 8 = 7 :: u64ToLeBytes amount at bytes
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
      exact ⟨m, d, a, h, of_snapshot infos.1, of_snapshot infos.2.1, of_snapshot infos.2.2, token, length, op, value,
        ⟨m₀, m₁, m₂, e, pubkey_of_bytes metas.1.1, pubkey_of_bytes metas.2.1.1, pubkey_of_bytes metas.2.2.1⟩, three⟩

/-- Each account of the instruction is found by its key. -/
theorem resolved {mem : UInt64 → UInt8} {inv : CpiInvocation} {c : Chain} {mint dst auth : Pubkey} {amount : UInt64}
    {m d a : CpiAccountInfo} (s : Shown mem inv c mint dst auth amount m d a) (apart : [mint, dst, auth].Nodup)
    (pointer : inv.metasPtr ≠ 0) : resolveDefaultCpiInfos mem inv = some [m, d, a] := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil,
    and_true] at apart
  obtain ⟨⟨md, ma⟩, da⟩ := apart
  obtain ⟨m₀, m₁, m₂, metas, k₀, k₁, k₂⟩ := s.metas
  have eq (p q : UInt64) (j k : Pubkey) (hp : memReadPubkey mem p = j) (hq : memReadPubkey mem q = k) :
      memEq32 mem p q = decide (j = k) := by
    rw [Bool.eq_iff_iff, memEq32_iff_memReadPubkey, hp, hq, decide_eq_true_iff]
  unfold resolveDefaultCpiInfos
  rw [metas, s.infos, s.count]
  have no : (((3 : UInt64) != 0 && inv.metasPtr == 0) || decide ((3 : UInt64) > 255)) = false := by
    rw [beq_eq_false_iff_ne.mpr pointer]
    decide
  rw [no]
  simp only [Bool.false_eq_true, ↓reduceIte, resolveCpiMetaInfos, List.find?_cons,
    eq _ _ _ _ s.mintAt.key k₀, eq _ _ _ _ s.mintAt.key k₁, eq _ _ _ _ s.dstAt.key k₁, eq _ _ _ _ s.mintAt.key k₂,
    eq _ _ _ _ s.dstAt.key k₂, eq _ _ _ _ s.authAt.key k₂, decide_true, decide_eq_false md, decide_eq_false ma,
    decide_eq_false da]

/-! ### Accepted and ready -/

private theorem ready_words {mem : UInt64 → UInt8} {c : Chain} {mint dst : Pubkey} {m d : CpiAccountInfo}
    (mintOf : Of mem m c mint) (dstOf : Of mem d c dst) (mintSize : (c.acctOrEmpty mint).data.size = 82)
    (dstSize : (c.acctOrEmpty dst).data.size = 165) :
    mem (m.dataPtr + 45) = byteArrayRead (c.acctOrEmpty mint).data 45 ∧
    memReadU32 mem m.dataPtr = byteArrayReadU32 (c.acctOrEmpty mint).data 0 ∧
    memReadPubkey mem (m.dataPtr + 4) = byteArrayReadPubkey (c.acctOrEmpty mint).data 4 ∧
    memReadU64 mem (m.dataPtr + 36) = (c.acctOrEmpty mint).splSupply ∧
    mem (d.dataPtr + 108) = byteArrayRead (c.acctOrEmpty dst).data 108 ∧
    memReadPubkey mem d.dataPtr = byteArrayReadPubkey (c.acctOrEmpty dst).data 0 ∧
    memReadU64 mem (d.dataPtr + 64) = (c.acctOrEmpty dst).splAmount := by
  have mintZero := mintOf.bytes.read32 0 (by omega)
  have dstZero := dstOf.bytes.readPubkey 0 (by omega)
  rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] at mintZero dstZero
  exact ⟨mintOf.bytes.read 45 (by omega), mintZero, mintOf.bytes.readPubkey 4 (by omega),
    mintOf.bytes.read64 36 (by omega), dstOf.bytes.read 108 (by omega), dstZero,
    dstOf.bytes.read64 64 (by omega)⟩

private theorem room {a b : UInt64} (h : decide (a + b < a) = false) : a.toNat + b.toNat < 2 ^ 64 :=
  (u64_add_ge_self_iff a b).mp (UInt64.not_lt.mp (of_decide_eq_false h))

/-- What an accepted call passed, at the level of the memory, and what it wrote. -/
theorem inverted {mem mem' : UInt64 → UInt8} {inv : CpiInvocation} {c : Chain} {mint dst auth : Pubkey}
    {amount : UInt64} {m d a : CpiAccountInfo} (s : Shown mem inv c mint dst auth amount m d a)
    (apart : [mint, dst, auth].Nodup) (accepted : defaultCpiHandler mem inv = (0, mem')) :
    resolveDefaultCpiInfos mem inv = some [m, d, a] ∧ MintReady c mint dst auth amount ∧
    mem' = memWriteU64 (memWriteU64 mem (m.dataPtr + 36) (memReadU64 mem (m.dataPtr + 36) + amount))
      (d.dataPtr + 64) (memReadU64 mem (d.dataPtr + 64) + amount) := by
  have long : inv.dataLen ≥ 9 := UInt64.le_iff_toNat_le.mpr (by
    rw [s.length]
    decide)
  obtain ⟨notSystem, isToken⟩ := isSplTokenV1Inv_flags s.token
  have one : ¬ inv.dataLen < 1 := fun h => by
    have := UInt64.lt_iff_toNat_lt.mp h
    rw [s.length] at this
    exact absurd this (by decide)
  have nine : ¬ inv.dataLen < 9 := UInt64.not_lt.mpr long
  have pointer : inv.metasPtr ≠ 0 := fun zero => by
    have none_ : resolveDefaultCpiInfos mem inv = none := by
      unfold resolveDefaultCpiInfos
      rw [zero, s.count]
      rfl
    unfold defaultCpiHandler at accepted
    rw [none_] at accepted
    exact absurd (Prod.mk.inj accepted).1 (by decide)
  have found := resolved s apart pointer
  refine ⟨found, ?_⟩
  unfold defaultCpiHandler at accepted
  simp only [notSystem, isToken, one, nine, s.op, s.amount, found, Bool.false_eq_true, ↓reduceIte,
    show ((7 : UInt8) == 3) = false by decide, show ((7 : UInt8) == 12) = false by decide,
    show ((7 : UInt8) == 7) = true by decide] at accepted
  split at accepted
  · exact absurd (Prod.mk.inj accepted).1 (show (1 : UInt64) ≠ 0 by decide)
  next checks =>
    split at accepted
    · exact absurd (Prod.mk.inj accepted).1 (show (1 : UInt64) ≠ 0 by decide)
    next fits =>
      have checked := Bool.eq_false_iff.mpr checks
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false', bne_eq_false_iff_eq, beq_iff_eq] at checked
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, mintOwner⟩, dstOwner⟩, mintLen⟩, dstLen⟩, mintInit⟩, authSome⟩, authKey⟩,
        dstInit⟩, dstMint⟩ := checked
      have program : memReadPubkey mem inv.progKeyPtr = splTokenProgId := by
        obtain ⟨w0, w1, w2, w3⟩ := s.token
        unfold memReadPubkey
        rw [w0, w1, w2, w3]
        rfl
      have mintOwned : (c.acctOrEmpty mint).owner = splTokenProgId := by
        rw [← s.mintAt.owner, ← program]
        exact (memEq32_iff_memReadPubkey ..).mp mintOwner
      have dstOwned : (c.acctOrEmpty dst).owner = splTokenProgId := by
        rw [← s.dstAt.owner, ← program]
        exact (memEq32_iff_memReadPubkey ..).mp dstOwner
      have mintSize : (c.acctOrEmpty mint).data.size = 82 := by
        rw [← s.mintAt.size, mintLen]
        rfl
      have dstSize : (c.acctOrEmpty dst).data.size = 165 := by
        rw [← s.dstAt.size, dstLen]
        rfl
      obtain ⟨w45, w0, w4, w36, w108, wmint, w64⟩ := ready_words s.mintAt s.dstAt mintSize dstSize
      have over := Bool.eq_false_iff.mpr fits
      rw [Bool.or_eq_false_iff] at over
      refine ⟨⟨⟨dstOwned, dstSize, ?_⟩, ⟨mintOwned, mintSize⟩, ⟨w0 ▸ authSome, ?_⟩,
        ⟨w45 ▸ mintInit, w108 ▸ dstInit⟩, ⟨w36 ▸ room over.1, w64 ▸ room over.2⟩⟩, (Prod.mk.inj accepted).2.symm⟩
      · unfold ChainAcct.splMint
        rw [← wmint, (memEq32_iff_memReadPubkey ..).mp dstMint]
        exact s.mintAt.key
      · rw [← w4, (memEq32_iff_memReadPubkey ..).mp authKey]
        exact s.authAt.key

/-- If the token program accepts, the mint and the destination were as it asks. -/
theorem ready_of_accepted {mem mem' : UInt64 → UInt8} {inv : CpiInvocation} {c : Chain} {mint dst auth : Pubkey}
    {amount : UInt64} (at_ : Presents mem inv splTokenProgId (data amount) (accounts mint dst auth) c)
    (apart : [mint, dst, auth].Nodup) (accepted : defaultCpiHandler mem inv = (0, mem')) :
    MintReady c mint dst auth amount := by
  obtain ⟨m, d, a, s⟩ := shown at_
  exact (inverted s apart accepted).2.1

/-- With the accounts ready and the privileges of the instruction, the token program accepts. -/
theorem accepted_of_ready {mem : UInt64 → UInt8} {inv : CpiInvocation} {c : Chain} {mint dst auth : Pubkey}
    {amount : UInt64} (at_ : Presents mem inv splTokenProgId (data amount) (accounts mint dst auth) c)
    (apart : [mint, dst, auth].Nodup) (ready : MintReady c mint dst auth amount)
    (privileges : ∀ m d a, inv.infos = [m, d, a] → cpiCalleeIsWritable mem inv 0 m = true ∧
      cpiCalleeIsWritable mem inv 1 d = true ∧ cpiCalleeIsSigner mem inv 2 a = true) :
    ∃ mem', defaultCpiHandler mem inv = (0, mem') := by
  obtain ⟨m, d, a, s⟩ := shown at_
  obtain ⟨writeMint, writeDst, signs⟩ := privileges m d a s.infos
  have pointer : inv.metasPtr ≠ 0 := fun zero => by
    unfold cpiCalleeIsWritable at writeMint
    rw [zero] at writeMint
    simp at writeMint
  have program : memReadPubkey mem inv.progKeyPtr = splTokenProgId := pubkey_of_bytes at_.program
  obtain ⟨⟨dstOwned, dstSize, dstMint⟩, ⟨mintOwned, mintSize⟩, ⟨authSome, authIs⟩, ⟨mintInit, dstInit⟩,
    ⟨supply, credit⟩⟩ := ready
  obtain ⟨w45, w0, w4, w36, w108, wmint, w64⟩ := ready_words s.mintAt s.dstAt mintSize dstSize
  exact ⟨_, ConstructiveTokenOpsAuto.mintTo_handler_succeeds s.token (UInt64.le_iff_toNat_le.mpr (by
      rw [s.length]
      decide)) s.op (resolved s apart pointer) writeMint writeDst signs
    ((memEq32_iff_memReadPubkey ..).mpr (by rw [s.mintAt.owner, program, mintOwned]))
    ((memEq32_iff_memReadPubkey ..).mpr (by rw [s.dstAt.owner, program, dstOwned]))
    (UInt64.toNat_inj.mp (by rw [s.mintAt.size, mintSize]; rfl))
    (UInt64.toNat_inj.mp (by rw [s.dstAt.size, dstSize]; rfl))
    (w45.trans mintInit) (w0.trans authSome)
    ((memEq32_iff_memReadPubkey ..).mpr (by rw [w4, authIs, s.authAt.key]))
    (w108.trans dstInit)
    ((memEq32_iff_memReadPubkey ..).mpr (by
      rw [wmint, s.mintAt.key]
      exact dstMint))
    (by rw [w36, s.amount]; exact supply) (by rw [w64, s.amount]; exact credit)⟩

/-! ### What it did -/

private theorem toNat_at (p : UInt64) (k : Nat) (fits : p.toNat + k < 2 ^ 64) :
    (p + UInt64.ofNat k).toNat = p.toNat + k := by
  rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega), Nat.mod_eq_of_lt fits]

/-- Only the mint and the destination can be written: the authority is passed read-only. -/
private theorem written {mem : UInt64 → UInt8} {inv : CpiInvocation} {c : Chain} {mint dst auth : Pubkey}
    {amount : UInt64} {m d a info : CpiAccountInfo}
    (at_ : Presents mem inv splTokenProgId (data amount) (accounts mint dst auth) c)
    (s : Shown mem inv c mint dst auth amount m d a) (apart : [mint, dst, auth].Nodup)
    (listed : info ∈ inv.infos) (allows : cpiMetaAllowsWrite mem inv info = true) : info = m ∨ info = d := by
  rw [s.infos] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with h | h | rfl
  · exact .inl h
  · exact .inr h
  refine absurd allows (Bool.eq_false_iff.mp ?_)
  refine cpiMetaAllowsWrite_false_of_metas_not_writable mem inv info fun one member writable => ?_
  have shown_ : (memReadBytes mem one.pubkeyPtr 32, one.isWritable, one.isSigner) ∈
      (accounts mint dst auth).map fun x => (pubkeyToBytes x.1, x.2) :=
    at_.metas ▸ List.mem_map.mpr ⟨one, member, rfl⟩
  simp only [accounts, List.map_cons, List.map_nil, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false,
    writable, Bool.true_eq_false, false_and, and_false] at shown_
  refine Bool.eq_false_iff.mpr fun same => ?_
  have keys := (memEq32_iff_memReadPubkey ..).mp same
  rw [s.authAt.key] at keys
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at apart
  rcases shown_ with ⟨key, -⟩ | ⟨key, -⟩
  · exact apart.1.2 (keys.trans (pubkey_of_bytes key)).symm
  · exact apart.2.1 (keys.trans (pubkey_of_bytes key)).symm

/-- Where the program answers as Solana's token program does, a `MintTo` from accounts that are ready is accepted,
with the limits that `Accepts` asks for: the called program changes only the two balances. -/
theorem accepts_of_ready {pid : Pubkey} {cpi : VerifyCpiHandler} {c : Chain} {mint dst auth : Pubkey} {amount : UInt64}
    (policy : CpiPolicyNested pid cpi) (apart : [mint, dst, auth].Nodup) (ready : MintReady c mint dst auth amount) :
    Accepts cpi splTokenProgId (data amount) (accounts mint dst auth) c := by
  intro mem inv shown_
  obtain ⟨m, d, a, s⟩ := shown shown_
  obtain ⟨mem', accepted⟩ := accepted_of_ready shown_ apart ready fun m' d' a' infos => by
    have declared := shown_.privileges
    refine ⟨?_, ?_, ?_⟩
    · exact (declared 0 _ m' rfl (by rw [infos]; rfl)).1 rfl
    · exact (declared 1 _ d' rfl (by rw [infos]; rfl)).1 rfl
    · exact (declared 2 _ a' rfl (by rw [infos]; rfl)).2 rfl
  have writes := (inverted s apart accepted).2.2
  have member : m ∈ inv.infos ∧ d ∈ inv.infos := by
    rw [s.infos]
    exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
  have mintLen : m.dataLen.toNat = 82 := s.mintAt.size.trans ready.mintAccount.2
  have dstLen : d.dataLen.toNat = 165 := s.dstAt.size.trans ready.destination.2.1
  have small : ∀ info ∈ inv.infos, cpiMetaAllowsWrite mem inv info = true → info.dataLen ≤ MAX_ACCOUNT_DATA_LEN :=
      fun info listed allows => by
    have max : MAX_ACCOUNT_DATA_LEN.toNat = 10485760 := rfl
    refine UInt64.le_iff_toNat_le.mpr ?_
    rcases written shown_ s apart listed allows with rfl | rfl <;> omega
  refine ⟨mem', (policy.token_call shown_.program (s.op ▸ by decide)) ▸ accepted,
    shown_.within_limits small fun x outside => ?_⟩
  have off : ∀ (info : CpiAccountInfo), info ∈ inv.infos → ∀ (k : Nat), k + 8 ≤ info.dataLen.toNat →
      ¬ inSpan (info.dataPtr + UInt64.ofNat k) 8 x ∧ (info.dataPtr + UInt64.ofNat k).toNat + 8 ≤ 2 ^ 64 :=
    fun info listed k inside => by
      have slot := shown_.slots info listed
      have sixteen : (16 : UInt64).toNat = 16 := rfl
      have eight : (8 : UInt64).toNat = 8 := rfl
      have high := slot.high
      have data : info.dataPtr.toNat = info.lamportsPtr.toNat + 16 := by
        rw [slot.data, u64_add_toNat_noWrap (by omega), sixteen]
      have at_ := toNat_at info.dataPtr k (by omega)
      refine ⟨fun within => outside info listed ?_, by omega⟩
      unfold inSpan at within
      unfold inSpanNat
      omega
  obtain ⟨one, oneFits⟩ := off m member.1 36 (by omega)
  obtain ⟨two, twoFits⟩ := off d member.2 64 (by omega)
  rw [show UInt64.ofNat 36 = 36 from rfl] at one oneFits
  rw [show UInt64.ofNat 64 = 64 from rfl] at two twoFits
  rw [writes, memWriteU64_outside _ _ _ _ twoFits two, memWriteU64_outside _ _ _ _ oneFits one]

/-- A byte of a span that does not meet the 8 bytes at `w` is not one of them. -/
private theorem off_span {w p x : UInt64} {len : UInt64} (apart : spansDisjoint w 8 p len)
    (low : p.toNat ≤ x.toNat) (high : x.toNat < p.toNat + len.toNat) : ¬ inSpan w 8 x := fun inside => by
  unfold inSpan at inside
  unfold spansDisjoint at apart
  omega

/-- The snapshot of an account after writes that stay off its header: only its data can differ. -/
private theorem after_header {mem mem' : UInt64 → UInt8} {info : CpiAccountInfo} {s t : UInt64}
    (frame : ∀ x, ¬ inSpan s 8 x → ¬ inSpan t 8 x → mem' x = mem x) (hs : OffHeader s info)
    (ht : OffHeader t info)
    (ownerFits : info.ownerPtr.toNat + 32 ≤ 2 ^ 64) (lamportsFits : info.lamportsPtr.toNat + 8 ≤ 2 ^ 64) :
    memReadU64 mem' info.lamportsPtr = memReadU64 mem info.lamportsPtr ∧
    memReadBytes mem' info.ownerPtr 32 = memReadBytes mem info.ownerPtr 32 := by
  have same (p : UInt64) (len : UInt64) (n : Nat) (is : len.toNat = n) (fits : p.toNat + n ≤ 2 ^ 64)
      (a : spansDisjoint s 8 p len) (b : spansDisjoint t 8 p len) (k : Nat) (lt : k < n) :
      mem' (p + UInt64.ofNat k) = mem (p + UInt64.ofNat k) := by
    have at_ := toNat_at p k (by omega)
    exact frame _ (off_span a (by omega) (by omega)) (off_span b (by omega) (by omega))
  have list (p : UInt64) (n : Nat) (all : ∀ k < n, mem' (p + UInt64.ofNat k) = mem (p + UInt64.ofNat k)) :
      memReadBytes mem' p n = memReadBytes mem p n := by
    apply List.ext_getElem?
    intro k
    by_cases lt : k < n
    · rw [bytes_get mem' n p k lt, bytes_get mem n p k lt, all k lt]
    · rw [List.getElem?_eq_none (by rw [bytes_length]; omega),
        List.getElem?_eq_none (by rw [bytes_length]; omega)]
  refine ⟨?_, list _ _ (same _ 32 32 rfl ownerFits hs.2.1 ht.2.1)⟩
  have eight := list info.lamportsPtr 8 (same _ 8 8 rfl lamportsFits hs.2.2 ht.2.2)
  rw [memReadBytes_8_eq_u64ToLeBytes, memReadBytes_8_eq_u64ToLeBytes] at eight
  have both : pubkeyToBytes ⟨memReadU64 mem' info.lamportsPtr, 0, 0, 0⟩ =
      pubkeyToBytes ⟨memReadU64 mem info.lamportsPtr, 0, 0, 0⟩ := by
    unfold pubkeyToBytes
    dsimp only
    rw [eight]
  exact congrArg Pubkey.w0 (pubkeyToBytes_injective both)

/-- The chain account that shows what `mem'` holds, when `mem'` differs from the memory of `a`'s data only in the
8 bytes at offset `at_`. -/
private theorem changed_data {mem mem' : UInt64 → UInt8} {p other : UInt64} {ba ba' : ByteArray} {len : UInt64}
    (size : len.toNat = ba.size) (was : Shows mem p ba) (now : memReadBytes mem' p len.toNat = ba'.data.toList)
    (off : Nat) (inside : off + 8 ≤ ba.size) (fits : p.toNat + ba.size ≤ 2 ^ 64)
    (apart : ∀ x, p.toNat ≤ x.toNat → x.toNat < p.toNat + ba.size → ¬ inSpan other 8 x)
    (frame : ∀ x, ¬ inSpan (p + UInt64.ofNat off) 8 x → ¬ inSpan other 8 x → mem' x = mem x)
    {value : UInt64} (written : memReadU64 mem' (p + UInt64.ofNat off) = value) :
    ba'.size = ba.size ∧ byteArrayReadU64 ba' off = value ∧
      ∀ k, k < off ∨ off + 8 ≤ k → byteArrayRead ba' k = byteArrayRead ba k := by
  have both := shows_of_bytes now
  have same : ba'.size = ba.size := both.1.symm.trans size
  refine ⟨same, ?_, fun k out => ?_⟩
  · rw [← both.2.read64 off (by omega)]
    exact written
  · by_cases lt : k < ba.size
    · have at_ := toNat_at p k (by omega)
      have start := toNat_at p off (by omega)
      rw [← both.2.read k (by omega), ← was.read k lt]
      refine frame _ (fun inside_ => ?_) (apart _ (by omega) (by omega))
      unfold inSpan at inside_
      rw [show (8 : UInt64).toNat = 8 from rfl] at inside_
      omega
    · unfold byteArrayRead
      rw [dite_eq_right lt, dite_eq_right (by omega)]

/-- If the token program accepts a `MintTo`, then a chain `c'` that shows the two writable accounts as the program
left them has the tokens: the supply and the destination balance rose by `amount`, and nothing else of either
changed. -/
theorem minted {mem mem' : UInt64 → UInt8} {inv : CpiInvocation} {c c' : Chain} {mint dst auth : Pubkey}
    {amount : UInt64} {m d a : CpiAccountInfo}
    (at_ : Presents mem inv splTokenProgId (data amount) (accounts mint dst auth) c)
    (apart : [mint, dst, auth].Nodup) (accepted : defaultCpiHandler mem inv = (0, mem'))
    (infos : inv.infos = [m, d, a]) (separate : Separate m d)
    (mintNow : CpiAccountSnapshot.of (c'.acctOrEmpty mint) = cpiSnapshot mem' m)
    (dstNow : CpiAccountSnapshot.of (c'.acctOrEmpty dst) = cpiSnapshot mem' d) :
    Minted c c' mint dst auth amount := by
  obtain ⟨m', d', a', s⟩ := shown at_
  obtain ⟨rfl, rfl, rfl⟩ : m' = m ∧ d' = d ∧ a' = a := by
    have := s.infos.symm.trans infos
    simpa using this
  obtain ⟨-, ready, writes⟩ := inverted s apart accepted
  have pinned (info : CpiAccountInfo) (member : info ∈ inv.infos) (high : info.lamportsPtr.toNat + 8 ≤ 2 ^ 64) :
      info.ownerPtr.toNat + 32 ≤ 2 ^ 64 := by
    have p := at_.pinned info member
    unfold cpiAccountInfoPinned at p
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at p
    obtain ⟨⟨⟨low, -⟩, owner⟩, -⟩ := p
    have at_least : 64 ≤ info.lamportsPtr.toNat := by
      have := UInt64.le_iff_toNat_le.mp low
      have : 64 ≤ ACC_MEM_LO.toNat := by decide
      omega
    have o : info.ownerPtr.toNat = info.lamportsPtr.toNat - 32 := by
      rw [owner, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (show (32 : UInt64).toNat ≤ _ by
        rw [show (32 : UInt64).toNat = 32 from rfl]
        omega))]
      rfl
    omega
  have mintMember : m' ∈ inv.infos := s.infos ▸ List.mem_cons_self
  have dstMember : d' ∈ inv.infos := s.infos ▸ List.mem_cons_of_mem _ List.mem_cons_self
  have mintSize : (c.acctOrEmpty mint).data.size = 82 := ready.mintAccount.2
  have dstSize : (c.acctOrEmpty dst).data.size = 165 := ready.destination.2.1
  have mintLen : m'.dataLen.toNat = 82 := s.mintAt.size.trans mintSize
  have dstLen : d'.dataLen.toNat = 165 := s.dstAt.size.trans dstSize
  have supplyAt := toNat_at m'.dataPtr 36 (by have := separate.mintFits; omega)
  have balanceAt := toNat_at d'.dataPtr 64 (by have := separate.dstFits; omega)
  rw [show UInt64.ofNat 36 = 36 from rfl] at supplyAt
  rw [show UInt64.ofNat 64 = 64 from rfl] at balanceAt
  have between : spansDisjoint (m'.dataPtr + 36) 8 (d'.dataPtr + 64) 8 := by
    have h := separate.supply.1
    unfold spansDisjoint at h ⊢
    rw [show (165 : UInt64).toNat = 165 from rfl] at h
    rw [show (8 : UInt64).toNat = 8 from rfl] at h ⊢
    omega
  have frame : ∀ x, ¬ inSpan (m'.dataPtr + 36) 8 x → ¬ inSpan (d'.dataPtr + 64) 8 x → mem' x = mem x := by
    intro x one two
    rw [writes, memWriteU64_outside _ _ _ _ (by have := separate.dstFits; omega) two,
      memWriteU64_outside _ _ _ _ (by have := separate.mintFits; omega) one]
  have supplyNow : memReadU64 mem' (m'.dataPtr + 36) = memReadU64 mem (m'.dataPtr + 36) + amount := by
    rw [writes, memReadU64_writeU64_disjoint _ _ _ _ (by have := separate.dstFits; omega)
      (by have := separate.mintFits; omega) (spansDisjoint_symm between), memReadU64_writeU64_same]
  have balanceNow : memReadU64 mem' (d'.dataPtr + 64) = memReadU64 mem (d'.dataPtr + 64) + amount := by
    rw [writes, memReadU64_writeU64_same]
  unfold CpiAccountSnapshot.of cpiSnapshot at mintNow dstNow
  injection mintNow with _ mintLamports mintOwner mintData
  injection dstNow with _ dstLamports dstOwner dstData
  obtain ⟨ml, dl⟩ := separate.headerFits
  have mo := pinned m' mintMember ml
  have do_ := pinned d' dstMember dl
  have mintHead := after_header frame separate.supply.2.1 separate.balance.2.1 mo ml
  have dstHead := after_header frame separate.supply.2.2 separate.balance.2.2 do_ dl
  obtain ⟨w45, w0, w4, w36, w108, wmint, w64⟩ := ready_words s.mintAt s.dstAt mintSize dstSize
  have mintBytes := changed_data (other := d'.dataPtr + 64) s.mintAt.size s.mintAt.bytes mintData.symm 36
    (by omega) (by rw [mintSize]; exact separate.mintFits)
    (fun x low high => off_span separate.balance.1 low (by
      rw [show (82 : UInt64).toNat = 82 from rfl, ← mintSize]
      exact high))
    frame supplyNow
  have dstBytes := changed_data (other := m'.dataPtr + 36) s.dstAt.size s.dstAt.bytes dstData.symm 64
    (by omega) (by rw [dstSize]; exact separate.dstFits)
    (fun x low high => off_span separate.supply.1 low (by
      rw [show (165 : UInt64).toNat = 165 from rfl, ← dstSize]
      exact high))
    (fun x one two => frame x two one) balanceNow
  have mintLamportsNow : (c'.acctOrEmpty mint).lamports = (c.acctOrEmpty mint).lamports := by
    rw [mintLamports, mintHead.1, s.mintAt.lamports]
  have dstLamportsNow : (c'.acctOrEmpty dst).lamports = (c.acctOrEmpty dst).lamports := by
    rw [dstLamports, dstHead.1, s.dstAt.lamports]
  have mintOwnerNow : (c'.acctOrEmpty mint).owner = (c.acctOrEmpty mint).owner := by
    rw [mintHead.2, memReadBytes_32_eq_pubkeyToBytes_mem, s.mintAt.owner] at mintOwner
    exact pubkeyToBytes_injective mintOwner
  have dstOwnerNow : (c'.acctOrEmpty dst).owner = (c.acctOrEmpty dst).owner := by
    rw [dstHead.2, memReadBytes_32_eq_pubkeyToBytes_mem, s.dstAt.owner] at dstOwner
    exact pubkeyToBytes_injective dstOwner
  refine ⟨ready.destination, ready.mintAccount, ready.allowed, ?_, ?_,
    ⟨dstOwnerNow, dstBytes.1, fun _ => dstLamportsNow, fun i out => dstBytes.2.2 i out⟩,
    ⟨mintOwnerNow, mintBytes.1, fun _ => mintLamportsNow, fun i out => mintBytes.2.2 i out⟩,
    dstLamportsNow, mintLamportsNow⟩
  · unfold ChainAcct.splAmount
    rw [dstBytes.2.1, w64, UInt64.toNat_add]
    exact Nat.mod_eq_of_lt ready.room.2
  · unfold ChainAcct.splSupply
    rw [mintBytes.2.1, w36, UInt64.toNat_add]
    exact Nat.mod_eq_of_lt ready.room.1

end LeanSVM.Verify.SplMintTo
