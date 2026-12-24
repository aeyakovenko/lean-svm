import LeanSVM.Verify.TransferWrapped

/-!
# When the classic token program accepts `UnwrapLamports`, and what it then did

p-token@v1.0.0 (`solana-program/token`, `pinocchio/program/src/processor/unwrap_lamports.rs`): `amount` tokens and as
many lamports leave a wrapped SOL account, and the lamports go to any account. spl-token 3.5.0 does not have it.

For a call that shows the token program the source, the destination and an authority (`Presents`), in that order, the
three distinct. The form of the instruction with an amount.

- `ready_of_accepted`: if `defaultCpiHandler` accepts, the chain had what `UnwrapReady` asks.
- `accepted_of_ready`: with `UnwrapReady` and the privileges, it accepts.
- `accepts_of_ready`: with the CPI policy and `UnwrapReady`, the call is `Accepts`ed.
- `unwrapped`: if it accepts and a chain shows the accounts as the program left them, that chain has `Unwrapped`.

Of a destination that the token program does not own (the incinerator), nothing is said after the call: `Answered`
covers the accounts that the called program owns.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.SplUnwrap
open LeanSVM LeanSVM.CPI LeanSVM.Verify
open LeanSVM.Verify.SplTransferAuto LeanSVM.Verify.SplTokenSpecs ConstructiveTokenOpsAuto
open LeanSVM.Verify.DslPdaExt (memReadBytes_congr)
open LeanSVM.Verify.SplMintTo (Of of_snapshot Shows shows_of_bytes pubkey_of_bytes bytes_length bytes_get)
open LeanSVM.Verify.SplTransfer (Words words pubkey_eq)

/-- The data of `UnwrapLamports` with an amount. -/
def data (amount : UInt64) : List UInt8 := 45 :: 1 :: u64ToLeBytes amount

/-- The accounts of `UnwrapLamports`: source and destination writable, the authority signing. -/
def accounts (src dst auth : Pubkey) : List (Pubkey × Bool × Bool) :=
  [(src, true, false), (dst, true, false), (auth, false, true)]

/-- What the token program asks before an `UnwrapLamports` of `amount`. The source is a wrapped SOL account that is
initialized; a frozen one may unwrap too. Nothing is asked of the destination but room for the lamports. -/
structure UnwrapReady (c : Chain) (src dst auth : Pubkey) (amount : UInt64) : Prop where
  source : IsTokenAccount c (c.acctOrEmpty src).splMint src
  initialized : byteArrayRead (c.acctOrEmpty src).data 108 ≠ 0
  native : (c.acctOrEmpty src).splIsNative ≠ 0
  /-- `auth` is the delegate and the allowance covers the amount, or `auth` is not the delegate and owns the source. -/
  allowed : if (c.acctOrEmpty src).splDelegateOpt = 1 ∧ (c.acctOrEmpty src).splDelegate = auth then
    amount ≤ (c.acctOrEmpty src).splDelegatedAmount else (c.acctOrEmpty src).splOwner = auth
  balance : amount ≤ (c.acctOrEmpty src).splAmount
  lamports : amount ≤ (c.acctOrEmpty src).lamports ∧ (c.acctOrEmpty dst).lamports.toNat + amount.toNat < 2 ^ 64

/-- What an `UnwrapLamports` of `amount` from `src` to `dst`, signed by `auth`, did from `c` to `c'`. -/
structure Unwrapped (c c' : Chain) (src dst auth : Pubkey) (amount : UInt64) : Prop where
  source : IsTokenAccount c (c.acctOrEmpty src).splMint src
  native : (c.acctOrEmpty src).splIsNative ≠ 0
  /-- `auth` owned the source, or was its delegate with an allowance that covered the amount. -/
  allowed : (c.acctOrEmpty src).splOwner = auth ∨
    ((c.acctOrEmpty src).splDelegateOpt = 1 ∧ (c.acctOrEmpty src).splDelegateKey = auth ∧
      amount.toNat ≤ (c.acctOrEmpty src).splAllowance.toNat)
  left : (c'.acctOrEmpty src).splAmount.toNat + amount.toNat = (c.acctOrEmpty src).splAmount.toNat
  spent : (c'.acctOrEmpty src).lamports.toNat + amount.toNat = (c.acctOrEmpty src).lamports.toNat
  /-- The balance, and the allowance of a delegate. -/
  sourceBytes : OnlyBytes 64 129 (c.acctOrEmpty src) (c'.acctOrEmpty src)
  sourceByOwner : (c.acctOrEmpty src).splDelegateOpt = 0 → OnlyBytes 64 72 (c.acctOrEmpty src) (c'.acctOrEmpty src)
  /-- Said only of a destination that the token program owns. -/
  arrived : (c.acctOrEmpty dst).owner = splTokenProgId →
    (c'.acctOrEmpty dst).lamports.toNat = (c.acctOrEmpty dst).lamports.toNat + amount.toNat
  /-- A destination that the token program owns stays its own. -/
  stays : (c.acctOrEmpty dst).owner = splTokenProgId → (c'.acctOrEmpty dst).owner = splTokenProgId

/-- The three accounts of the call, in order. -/
structure Shown (mem : UInt64 → UInt8) (inv : CpiInvocation) (c : Chain) (src dst auth : Pubkey) (amount : UInt64)
    (s d a : CpiAccountInfo) : Prop where
  infos : inv.infos = [s, d, a]
  srcAt : Of mem s c src
  dstAt : Of mem d c dst
  authAt : Of mem a c auth
  token : isSplTokenV1Inv mem inv
  length : inv.dataLen.toNat = 10
  op : mem inv.dataPtr = 45
  given : mem (inv.dataPtr + 1) = 1
  amount : memReadU64 mem (inv.dataPtr + 2) = amount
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
    have length : inv.dataLen.toNat = 10 := by
      have := congrArg List.length at_.data
      rwa [bytes_length] at this
    have bytes := at_.data
    rw [length] at bytes
    change mem inv.dataPtr :: mem (inv.dataPtr + 1) :: memReadBytes mem (inv.dataPtr + 1 + 1) 8 =
      45 :: 1 :: u64ToLeBytes amount at bytes
    rw [show inv.dataPtr + 1 + 1 = inv.dataPtr + 2 by rw [UInt64.add_assoc]; rfl] at bytes
    injection bytes with op rest
    injection rest with given rest
    have value : memReadU64 mem (inv.dataPtr + 2) = amount := by
      rw [memReadBytes_8_eq_u64ToLeBytes] at rest
      have both : pubkeyToBytes ⟨memReadU64 mem (inv.dataPtr + 2), 0, 0, 0⟩ = pubkeyToBytes ⟨amount, 0, 0, 0⟩ := by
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
      exact ⟨s, d, a, h, of_snapshot infos.1, of_snapshot infos.2.1, of_snapshot infos.2.2, token, length, op, given, value,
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

/-! ### Where the words are -/

private theorem offset (p : UInt64) (k : Nat) (fits : p.toNat + k < 2 ^ 64) :
    (p + UInt64.ofNat k).toNat = p.toNat + k := by
  have : (UInt64.ofNat k).toNat = k := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  rw [u64_add_toNat_noWrap (by omega), this]

/-- The source and the destination do not overlap, as `Presents` lays them out. -/
private structure Apart (s d : CpiAccountInfo) : Prop where
  data : (s.dataPtr + 64).toNat + 65 ≤ 2 ^ 64
  amountAt : (s.dataPtr + 64).toNat = s.lamportsPtr.toNat + 80
  amountFits : (s.dataPtr + 64).toNat + 8 ≤ 2 ^ 64
  srcLam : s.lamportsPtr.toNat + 8 ≤ 2 ^ 64
  dstLam : d.lamportsPtr.toNat + 8 ≤ 2 ^ 64
  dst : d.lamportsPtr.toNat + 8 ≤ s.lamportsPtr.toNat ∨ s.lamportsPtr.toNat + 16 + 165 + 72 ≤ d.lamportsPtr.toNat
  at72 : (s.dataPtr + 72).toNat = s.lamportsPtr.toNat + 88
  at121 : (s.dataPtr + 121).toNat = s.lamportsPtr.toNat + 137

private theorem geometry {mem : UInt64 → UInt8} {inv : CpiInvocation} {c : Chain} {src dst auth : Pubkey}
    {amount : UInt64} {s d a : CpiAccountInfo}
    (at_ : Presents mem inv splTokenProgId (data amount) (accounts src dst auth) c)
    (h : Shown mem inv c src dst auth amount s d a) (differ : src ≠ dst) (srcLen : s.dataLen.toNat = 165) :
    Apart s d := by
  have srcMember : s ∈ inv.infos := h.infos ▸ List.mem_cons_self
  have dstMember : d ∈ inv.infos := h.infos ▸ List.mem_cons_of_mem _ List.mem_cons_self
  have keys : memReadPubkey mem s.keyPtr ≠ memReadPubkey mem d.keyPtr := by
    rw [h.srcAt.key, h.dstAt.key]
    exact differ
  have ss := at_.slots s srcMember
  have sd := at_.slots d dstMember
  have between := at_.disjoint srcMember dstMember keys
  have sHigh := ss.high
  have dHigh := sd.high
  have sixteen : (16 : UInt64).toNat = 16 := rfl
  have sData : s.dataPtr.toNat = s.lamportsPtr.toNat + 16 := by
    rw [ss.data, u64_add_toNat_noWrap (by omega), sixteen]
  have at64 := offset s.dataPtr 64 (by omega)
  have at72 := offset s.dataPtr 72 (by omega)
  have at121 := offset s.dataPtr 121 (by omega)
  rw [show UInt64.ofNat 64 = 64 from rfl] at at64
  rw [show UInt64.ofNat 72 = 72 from rfl] at at72
  rw [show UInt64.ofNat 121 = 121 from rfl] at at121
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- What the program left in memory: the delegate's allowance, the balance and the two lamport words. -/
structure Left (mem mem' : UInt64 → UInt8) (s d a : CpiAccountInfo) (amount : UInt64) : Prop where
  frame : ∀ x : UInt64, ¬ inSpan (s.dataPtr + 64) 8 x → ¬ inSpan s.lamportsPtr 8 x → ¬ inSpan d.lamportsPtr 8 x →
    mem' x = splDelegateMem mem s a amount x
  balance : memReadU64 mem' (s.dataPtr + 64) = memReadU64 mem (s.dataPtr + 64) - amount
  source : memReadU64 mem' s.lamportsPtr = memReadU64 mem s.lamportsPtr - amount
  destination : memReadU64 mem' d.lamportsPtr = memReadU64 mem d.lamportsPtr + amount

/-- The delegate's bytes are not where the balance and the lamports are. -/
private theorem delegate_off {mem : UInt64 → UInt8} {s d a : CpiAccountInfo} {amount : UInt64} (g : Apart s d)
    {p x : UInt64} (inside : inSpan p 8 x)
    (where_ : p = s.dataPtr + 64 ∨ p = s.lamportsPtr ∨ p = d.lamportsPtr) :
    splDelegateMem mem s a amount x = mem x := by
  have eight : (8 : UInt64).toNat = 8 := rfl
  have h64 := g.amountAt
  have h72 := g.at72
  have h121 := g.at121
  have apart := g.dst
  unfold inSpan at inside
  refine splDelegateMem_frame g.data x (fun other => ?_) (fun other => ?_)
  · unfold inSpan at other
    rcases where_ with rfl | rfl | rfl <;> omega
  · unfold inSpanNat at other
    rcases where_ with rfl | rfl | rfl <;> omega

/-- What an accepted call passed, at the level of the memory, and what it wrote. -/
theorem inverted {mem mem' : UInt64 → UInt8} {inv : CpiInvocation} {c : Chain} {src dst auth : Pubkey}
    {amount : UInt64} {s d a : CpiAccountInfo}
    (at_ : Presents mem inv splTokenProgId (data amount) (accounts src dst auth) c)
    (h : Shown mem inv c src dst auth amount s d a) (differ : src ≠ dst) (other : dst ≠ auth)
    (accepted : defaultCpiHandler mem inv = (0, mem')) :
    UnwrapReady c src dst auth amount ∧ Left mem mem' s d a amount := by
  obtain ⟨notSystem, isToken⟩ := isSplTokenV1Inv_flags h.token
  have one : ¬ inv.dataLen < 1 := fun less => by
    have := UInt64.lt_iff_toNat_lt.mp less
    rw [h.length] at this
    exact absurd this (by decide)
  have two : ¬ inv.dataLen < 2 := fun less => by
    have := UInt64.lt_iff_toNat_lt.mp less
    rw [h.length] at this
    exact absurd this (by decide)
  have ten : ¬ inv.dataLen < 10 := fun less => by
    have := UInt64.lt_iff_toNat_lt.mp less
    rw [h.length] at this
    exact absurd this (by decide)
  have pointer : inv.metasPtr ≠ 0 := fun zero => by
    have none_ : resolveDefaultCpiInfos mem inv = none := by
      unfold resolveDefaultCpiInfos
      rw [zero, h.count]
      rfl
    unfold defaultCpiHandler at accepted
    rw [none_] at accepted
    exact absurd (Prod.mk.inj accepted).1 (by decide)
  obtain ⟨r, found, keyR, -⟩ := resolved h differ other pointer
  have notSelf : memEq32 mem s.keyPtr d.keyPtr = false := by
    rw [pubkey_eq h.srcAt.key h.dstAt.key]
    exact decide_eq_false differ
  unfold defaultCpiHandler at accepted
  simp only [notSystem, isToken, one, two, ten, h.op, h.given, h.amount, found, Bool.false_eq_true, ↓reduceIte,
    show ((45 : UInt8) == 3) = false by decide, show ((45 : UInt8) == 12) = false by decide,
    show ((45 : UInt8) == 7) = false by decide, show ((45 : UInt8) == 8) = false by decide,
    show ((45 : UInt8) == 6) = false by decide, show ((45 : UInt8) == 18) = false by decide,
    show ((45 : UInt8) == 45) = true by decide, show ((1 : UInt8) != 0) = true by decide,
    show ((1 : UInt8) != 1) = false by decide, show ((1 : UInt8) == 0) = false by decide, decide_false,
    Bool.or_false, Bool.and_false] at accepted
  by_cases invalid : (!cpiCalleeIsWritable mem inv 0 s || !cpiCalleeIsWritable mem inv 1 d ||
      !cpiCalleeIsSigner mem inv 2 r || !memEq32 mem s.ownerPtr inv.progKeyPtr || !(s.dataLen == 165) ||
      mem (s.dataPtr + 108) == 0 || memReadU32 mem (s.dataPtr + 109) == 0 ||
      decide (memReadU64 mem (s.dataPtr + 64) < amount)) = true
  · simp only [invalid, ↓reduceIte] at accepted
    exact absurd (Prod.mk.inj accepted).1 (show (1 : UInt64) ≠ 0 by decide)
  simp only [invalid, Bool.false_eq_true, ↓reduceIte] at accepted
  have valid := Bool.eq_false_iff.mpr invalid
  simp only [Bool.or_eq_false_iff, Bool.not_eq_false', beq_iff_eq, beq_eq_false_iff_ne,
    decide_eq_false_iff_not] at valid
  obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, srcOwner⟩, srcLen⟩, initialized⟩, native⟩, short⟩ := valid
  have program : memReadPubkey mem inv.progKeyPtr = splTokenProgId := by
    obtain ⟨w0, w1, w2, w3⟩ := h.token
    unfold memReadPubkey
    rw [w0, w1, w2, w3]
    rfl
  have srcOwned : (c.acctOrEmpty src).owner = splTokenProgId := by
    rw [← h.srcAt.owner, ← program]
    exact (memEq32_iff_memReadPubkey ..).mp srcOwner
  have srcSize : (c.acctOrEmpty src).data.size = 165 := by
    rw [← h.srcAt.size, srcLen]
    rfl
  have g := geometry at_ h differ (congrArg UInt64.toNat srcLen)
  have width : (8 : UInt64).toNat = 8 := rfl
  have srcWords := words h.srcAt srcSize
  have delegateSame : splDelegateMem mem s r amount = splDelegateMem mem s a amount := by
    unfold splDelegateMem
    rw [pubkey_eq rfl keyR, pubkey_eq rfl h.authAt.key]
  by_cases refused : (!(if memReadU32 mem (s.dataPtr + 72) == 1 && memEq32 mem (s.dataPtr + 76) r.keyPtr then
      decide (memReadU64 mem (s.dataPtr + 121) ≥ amount) else memEq32 mem (s.dataPtr + 32) r.keyPtr)) = true
  · simp only [refused, ↓reduceIte] at accepted
    exact absurd (Prod.mk.inj accepted).1 (show (1 : UInt64) ≠ 0 by decide)
  simp only [refused, Bool.false_eq_true, ↓reduceIte] at accepted
  have granted := Bool.eq_false_iff.mpr refused
  rw [Bool.not_eq_false'] at granted
  have allowed : if (c.acctOrEmpty src).splDelegateOpt = 1 ∧ (c.acctOrEmpty src).splDelegate = auth then
      amount ≤ (c.acctOrEmpty src).splDelegatedAmount else (c.acctOrEmpty src).splOwner = auth := by
    have granted := granted
    rw [pubkey_eq srcWords.delegate keyR, pubkey_eq srcWords.owner keyR, srcWords.delegateOpt,
      srcWords.allowance] at granted
    by_cases delegated : (c.acctOrEmpty src).splDelegateOpt = 1 ∧ (c.acctOrEmpty src).splDelegate = auth
    · rw [ite_eq_left delegated]
      rw [ite_eq_left (by simp [delegated.1, delegated.2])] at granted
      exact of_decide_eq_true granted
    · rw [ite_eq_right delegated]
      rw [ite_eq_right (by simpa using delegated)] at granted
      exact of_decide_eq_true granted
  -- the delegate's bookkeeping, as the other instructions write it
  have m0 : (if (memReadU32 mem (s.dataPtr + 72) == 1 && memEq32 mem (s.dataPtr + 76) r.keyPtr) = true then
      if (memReadU64 mem (s.dataPtr + 121) - amount == 0) = true then
        memWriteU32 (memWriteU64 mem (s.dataPtr + 121) (memReadU64 mem (s.dataPtr + 121) - amount))
          (s.dataPtr + 72) 0
      else memWriteU64 mem (s.dataPtr + 121) (memReadU64 mem (s.dataPtr + 121) - amount)
      else mem) = splDelegateMem mem s a amount := by
    rw [← delegateSame]
    unfold splDelegateMem
    dsimp only
    by_cases spends : (memReadU32 mem (s.dataPtr + 72) == 1 && memEq32 mem (s.dataPtr + 76) r.keyPtr) = true
    · rw [ite_eq_left spends] at granted
      have full : (memReadU32 mem (s.dataPtr + 72) == 1 && memEq32 mem (s.dataPtr + 76) r.keyPtr &&
          decide (memReadU64 mem (s.dataPtr + 121) ≥ amount)) = true := by
        rw [Bool.and_eq_true]
        exact ⟨spends, granted⟩
      rw [ite_eq_left spends]
      exact (ite_eq_left full).symm
    · have none_ : ¬ (memReadU32 mem (s.dataPtr + 72) == 1 && memEq32 mem (s.dataPtr + 76) r.keyPtr &&
          decide (memReadU64 mem (s.dataPtr + 121) ≥ amount)) = true :=
        fun both => spends (Bool.and_eq_true _ _ ▸ both).1
      rw [ite_eq_right spends]
      exact (ite_eq_right none_).symm
  rw [m0] at accepted
  have eight : (8 : UInt64).toNat = 8 := rfl
  have kept : ∀ p : UInt64, p = s.dataPtr + 64 ∨ p = s.lamportsPtr ∨ p = d.lamportsPtr → p.toNat + 8 ≤ 2 ^ 64 →
      memReadU64 (splDelegateMem mem s a amount) p = memReadU64 mem p := fun p where_ fits =>
    memReadU64_eq_of_span fits fun x inside => delegate_off g inside where_
  have balanceKept := kept _ (.inl rfl) g.amountFits
  have srcKept := kept _ (.inr (.inl rfl)) g.srcLam
  have dstKept := kept _ (.inr (.inr rfl)) g.dstLam
  have enough : amount ≤ (c.acctOrEmpty src).splAmount := srcWords.amount ▸ UInt64.not_lt.mp short
  have amountSrc : spansDisjoint (s.dataPtr + 64) 8 s.lamportsPtr 8 := by
    have := g.amountAt
    unfold spansDisjoint
    omega
  have amountDst : spansDisjoint (s.dataPtr + 64) 8 d.lamportsPtr 8 := by
    have := g.amountAt
    have := g.dst
    unfold spansDisjoint
    omega
  have lams : spansDisjoint s.lamportsPtr 8 d.lamportsPtr 8 := by
    have := g.dst
    unfold spansDisjoint
    omega
  have srcNowC : memReadU64 mem s.lamportsPtr = (c.acctOrEmpty src).lamports := h.srcAt.lamports
  have dstNowC : memReadU64 mem d.lamportsPtr = (c.acctOrEmpty dst).lamports := h.dstAt.lamports
  suffices done : (amount ≤ (c.acctOrEmpty src).lamports ∧
      (c.acctOrEmpty dst).lamports.toNat + amount.toNat < 2 ^ 64) ∧ Left mem mem' s d a amount by
    refine ⟨⟨⟨srcOwned, srcSize, rfl⟩, srcWords.state ▸ initialized, srcWords.native ▸ native, allowed, enough,
      done.1⟩, done.2⟩
  by_cases nothing : (amount == 0) = true
  · simp only [nothing, ↓reduceIte] at accepted
    have zero : amount = 0 := beq_iff_eq.mp nothing
    have writes := (Prod.mk.inj accepted).2.symm
    refine ⟨⟨?_, ?_⟩, ⟨fun x _ _ _ => congrFun writes x, ?_, ?_, ?_⟩⟩
    · rw [zero]
      exact UInt64.le_iff_toNat_le.mpr (Nat.zero_le _)
    · rw [zero]
      exact (c.acctOrEmpty dst).lamports.toNat_lt
    · rw [writes, balanceKept, zero, UInt64.sub_zero]
    · rw [writes, srcKept, zero, UInt64.sub_zero]
    · rw [writes, dstKept, zero, UInt64.add_zero]
  simp only [nothing, notSelf, Bool.false_eq_true, ↓reduceIte] at accepted
  have first := g.amountFits
  have srcAfter : memReadU64 (memWriteU64 (splDelegateMem mem s a amount) (s.dataPtr + 64)
      (memReadU64 mem (s.dataPtr + 64) - amount)) s.lamportsPtr = memReadU64 mem s.lamportsPtr := by
    rw [memReadU64_writeU64_disjoint _ _ _ _ first g.srcLam amountSrc, srcKept]
  have dstAfter : memReadU64 (memWriteU64 (splDelegateMem mem s a amount) (s.dataPtr + 64)
      (memReadU64 mem (s.dataPtr + 64) - amount)) d.lamportsPtr = memReadU64 mem d.lamportsPtr := by
    rw [memReadU64_writeU64_disjoint _ _ _ _ first g.dstLam amountDst, dstKept]
  rw [srcAfter, dstAfter] at accepted
  by_cases lacking : (decide (memReadU64 mem s.lamportsPtr < amount) ||
      decide (memReadU64 mem d.lamportsPtr + amount < memReadU64 mem d.lamportsPtr)) = true
  · rw [ite_eq_left lacking] at accepted
    exact absurd (Prod.mk.inj accepted).1 (show (1 : UInt64) ≠ 0 by decide)
  rw [ite_eq_right lacking] at accepted
  have fine := Bool.eq_false_iff.mpr lacking
  rw [Bool.or_eq_false_iff] at fine
  have writes := (Prod.mk.inj accepted).2.symm
  refine ⟨⟨srcNowC ▸ UInt64.not_lt.mp (of_decide_eq_false fine.1), ?_⟩, ⟨fun x one' two' three => ?_, ?_, ?_, ?_⟩⟩
  · rw [← dstNowC]
    exact (u64_add_ge_self_iff _ _).mp (UInt64.not_lt.mp (of_decide_eq_false fine.2))
  · rw [writes, memWriteU64_outside _ _ _ _ g.dstLam three, memWriteU64_outside _ _ _ _ g.srcLam two',
      memWriteU64_outside _ _ _ _ first one']
  · rw [writes, memReadU64_writeU64_disjoint _ _ _ _ g.dstLam first (spansDisjoint_symm amountDst),
      memReadU64_writeU64_disjoint _ _ _ _ g.srcLam first (spansDisjoint_symm amountSrc), memReadU64_writeU64_same]
  · rw [writes, memReadU64_writeU64_disjoint _ _ _ _ g.dstLam g.srcLam (spansDisjoint_symm lams),
      memReadU64_writeU64_same]
  · rw [writes, memReadU64_writeU64_same]

/-- If the token program accepts, the accounts were as it asks. -/
theorem ready_of_accepted {mem mem' : UInt64 → UInt8} {inv : CpiInvocation} {c : Chain} {src dst auth : Pubkey}
    {amount : UInt64} (at_ : Presents mem inv splTokenProgId (data amount) (accounts src dst auth) c)
    (differ : src ≠ dst) (other : dst ≠ auth) (accepted : defaultCpiHandler mem inv = (0, mem')) :
    UnwrapReady c src dst auth amount := by
  obtain ⟨s, d, a, h⟩ := shown at_
  exact (inverted at_ h differ other accepted).1

/-- With the accounts ready and the privileges of the instruction, the token program accepts. -/
theorem accepted_of_ready {mem : UInt64 → UInt8} {inv : CpiInvocation} {c : Chain} {src dst auth : Pubkey}
    {amount : UInt64} (at_ : Presents mem inv splTokenProgId (data amount) (accounts src dst auth) c)
    (apart : [src, dst, auth].Nodup) (ready : UnwrapReady c src dst auth amount)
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
  obtain ⟨⟨srcOwned, srcSize, -⟩, initialized, native, allowed, enough, lamports, room⟩ := ready
  have srcLen : s.dataLen = 165 := UInt64.toNat_inj.mp (h.srcAt.size.trans srcSize)
  have srcWords := words h.srcAt srcSize
  obtain ⟨notSystem, isToken⟩ := isSplTokenV1Inv_flags h.token
  have one : ¬ inv.dataLen < 1 := fun less => by
    have := UInt64.lt_iff_toNat_lt.mp less
    rw [h.length] at this
    exact absurd this (by decide)
  have two : ¬ inv.dataLen < 2 := fun less => by
    have := UInt64.lt_iff_toNat_lt.mp less
    rw [h.length] at this
    exact absurd this (by decide)
  have ten : ¬ inv.dataLen < 10 := fun less => by
    have := UInt64.lt_iff_toNat_lt.mp less
    rw [h.length] at this
    exact absurd this (by decide)
  obtain ⟨r, found, -, same⟩ := resolved h differ other pointer
  rw [same own] at found
  have notSelf : memEq32 mem s.keyPtr d.keyPtr = false := by
    rw [pubkey_eq h.srcAt.key h.dstAt.key]
    exact decide_eq_false differ
  have owned : memEq32 mem s.ownerPtr inv.progKeyPtr = true :=
    (memEq32_iff_memReadPubkey ..).mpr (by rw [h.srcAt.owner, program, srcOwned])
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
  have valid : (!cpiCalleeIsWritable mem inv 0 s || !cpiCalleeIsWritable mem inv 1 d ||
      !cpiCalleeIsSigner mem inv 2 a || !memEq32 mem s.ownerPtr inv.progKeyPtr || !(s.dataLen == 165) ||
      mem (s.dataPtr + 108) == 0 || memReadU32 mem (s.dataPtr + 109) == 0 ||
      decide (memReadU64 mem (s.dataPtr + 64) < amount)) = false := by
    have state : (mem (s.dataPtr + 108) == 0) = false := by
      rw [srcWords.state]
      exact beq_eq_false_iff_ne.mpr initialized
    have wrapped : (memReadU32 mem (s.dataPtr + 109) == 0) = false := by
      rw [srcWords.native]
      exact beq_eq_false_iff_ne.mpr native
    have covered : decide (memReadU64 mem (s.dataPtr + 64) < amount) = false := by
      rw [srcWords.amount]
      exact decide_eq_false (UInt64.not_lt.mpr enough)
    simp only [writeSrc, writeDst, signs, owned, srcLen, state, wrapped, covered, beq_self_eq_true, Bool.not_true,
      Bool.or_self]
  unfold defaultCpiHandler
  simp only [notSystem, isToken, one, two, ten, h.op, h.given, h.amount, found, Bool.false_eq_true, ↓reduceIte,
    show ((45 : UInt8) == 3) = false by decide, show ((45 : UInt8) == 12) = false by decide,
    show ((45 : UInt8) == 7) = false by decide, show ((45 : UInt8) == 8) = false by decide,
    show ((45 : UInt8) == 6) = false by decide, show ((45 : UInt8) == 18) = false by decide,
    show ((45 : UInt8) == 45) = true by decide, show ((1 : UInt8) != 0) = true by decide,
    show ((1 : UInt8) != 1) = false by decide, show ((1 : UInt8) == 0) = false by decide, decide_false,
    Bool.or_false, Bool.and_false, valid, granted, notSelf]
  by_cases nothing : (amount == 0) = true
  · simp only [nothing, ↓reduceIte]
    exact ⟨_, rfl⟩
  simp only [nothing, Bool.false_eq_true, ↓reduceIte]
  have g := geometry at_ h differ (congrArg UInt64.toNat srcLen)
  have width : (8 : UInt64).toNat = 8 := rfl
  have amountSrc : spansDisjoint (s.dataPtr + 64) 8 s.lamportsPtr 8 := by
    have := g.amountAt
    unfold spansDisjoint
    omega
  have amountDst : spansDisjoint (s.dataPtr + 64) 8 d.lamportsPtr 8 := by
    have := g.amountAt
    have := g.dst
    unfold spansDisjoint
    omega
  have first := g.amountFits
  -- the two lamport words are read as they were
  have after : ∀ (m : UInt64 → UInt8), (∀ x, inSpan s.lamportsPtr 8 x ∨ inSpan d.lamportsPtr 8 x → m x = mem x) →
      memReadU64 (memWriteU64 m (s.dataPtr + 64) (memReadU64 mem (s.dataPtr + 64) - amount)) s.lamportsPtr =
        (c.acctOrEmpty src).lamports ∧
      memReadU64 (memWriteU64 m (s.dataPtr + 64) (memReadU64 mem (s.dataPtr + 64) - amount)) d.lamportsPtr =
        (c.acctOrEmpty dst).lamports := fun m keeps => by
    rw [memReadU64_writeU64_disjoint _ _ _ _ first g.srcLam amountSrc,
      memReadU64_writeU64_disjoint _ _ _ _ first g.dstLam amountDst]
    exact ⟨(memReadU64_eq_of_span g.srcLam fun x hx => keeps x (.inl hx)).trans h.srcAt.lamports,
      (memReadU64_eq_of_span g.dstLam fun x hx => keeps x (.inr hx)).trans h.dstAt.lamports⟩
  have eight : (8 : UInt64).toNat = 8 := rfl
  have delegate : ∀ x, inSpan s.lamportsPtr 8 x ∨ inSpan d.lamportsPtr 8 x →
      splDelegateMem mem s a amount x = mem x := fun x inside => by
    rcases inside with inside | inside
    · exact delegate_off g inside (.inr (.inl rfl))
    · exact delegate_off g inside (.inr (.inr rfl))
  have m0 : (if (memReadU32 mem (s.dataPtr + 72) == 1 && memEq32 mem (s.dataPtr + 76) a.keyPtr) = true then
      if (memReadU64 mem (s.dataPtr + 121) - amount == 0) = true then
        memWriteU32 (memWriteU64 mem (s.dataPtr + 121) (memReadU64 mem (s.dataPtr + 121) - amount))
          (s.dataPtr + 72) 0
      else memWriteU64 mem (s.dataPtr + 121) (memReadU64 mem (s.dataPtr + 121) - amount)
      else mem) = splDelegateMem mem s a amount := by
    unfold splDelegateMem
    dsimp only
    have granted := granted
    rw [Bool.not_eq_false'] at granted
    by_cases spends : (memReadU32 mem (s.dataPtr + 72) == 1 && memEq32 mem (s.dataPtr + 76) a.keyPtr) = true
    · rw [ite_eq_left spends] at granted
      have full : (memReadU32 mem (s.dataPtr + 72) == 1 && memEq32 mem (s.dataPtr + 76) a.keyPtr &&
          decide (memReadU64 mem (s.dataPtr + 121) ≥ amount)) = true := by
        rw [Bool.and_eq_true]
        exact ⟨spends, granted⟩
      rw [ite_eq_left spends]
      exact (ite_eq_left full).symm
    · have none_ : ¬ (memReadU32 mem (s.dataPtr + 72) == 1 && memEq32 mem (s.dataPtr + 76) a.keyPtr &&
          decide (memReadU64 mem (s.dataPtr + 121) ≥ amount)) = true :=
        fun both => spends (Bool.and_eq_true _ _ ▸ both).1
      rw [ite_eq_right spends]
      exact (ite_eq_right none_).symm
  rw [m0]
  obtain ⟨srcNow, dstNow⟩ := after _ delegate
  rw [srcNow, dstNow]
  have fine : (decide ((c.acctOrEmpty src).lamports < amount) ||
      decide ((c.acctOrEmpty dst).lamports + amount < (c.acctOrEmpty dst).lamports)) = false := by
    rw [Bool.or_eq_false_iff]
    exact ⟨decide_eq_false (UInt64.not_lt.mpr lamports),
      decide_eq_false (UInt64.not_lt.mpr ((u64_add_ge_self_iff _ _).mpr room))⟩
  rw [ite_eq_right (Bool.eq_false_iff.mp fine)]
  exact ⟨_, rfl⟩

/-- Only the source and the destination can be written: the authority is passed read-only. -/
private theorem written {mem : UInt64 → UInt8} {inv : CpiInvocation} {c : Chain} {src dst auth : Pubkey}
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

/-- Where the program answers as p-token does, an `UnwrapLamports` with the accounts ready is accepted, with the limits
that `Accepts` asks for. Neither token account nor destination is a program. -/
theorem accepts_of_ready {pid : Pubkey} {cpi : VerifyCpiHandler} {c : Chain} {src dst auth : Pubkey} {amount : UInt64}
    (policy : CpiPolicyNested pid cpi) (apart : [src, dst, auth].Nodup) (ready : UnwrapReady c src dst auth amount)
    (plain : (c.acctOrEmpty src).executable = false ∧ (c.acctOrEmpty dst).executable = false)
    (sized : (c.acctOrEmpty dst).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat) :
    Accepts cpi splTokenProgId (data amount) (accounts src dst auth) c := by
  intro mem inv shown_
  obtain ⟨differ, other, own⟩ : src ≠ dst ∧ dst ≠ auth ∧ src ≠ auth := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at apart
    exact ⟨apart.1.1, apart.2.1, apart.1.2⟩
  obtain ⟨s, d, a, h⟩ := shown shown_
  have declared := shown_.privileges
  have writeSrc : cpiCalleeIsWritable mem inv 0 s = true := by
    refine (declared 0 _ s rfl ?_).1 rfl
    rw [h.infos]
    rfl
  have writeDst : cpiCalleeIsWritable mem inv 1 d = true := by
    refine (declared 1 _ d rfl ?_).1 rfl
    rw [h.infos]
    rfl
  have signs : cpiCalleeIsSigner mem inv 2 a = true := by
    refine (declared 2 _ a rfl ?_).2 rfl
    rw [h.infos]
    rfl
  obtain ⟨mem', accepted⟩ := accepted_of_ready shown_ apart ready fun s' d' a' infos => by
    rw [h.infos] at infos
    simp only [List.cons.injEq, and_true] at infos
    obtain ⟨rfl, rfl, rfl⟩ := infos
    exact ⟨writeSrc, writeDst, signs⟩
  have writes := (inverted shown_ h differ other accepted).2
  have srcMember : s ∈ inv.infos := h.infos ▸ List.mem_cons_self
  have dstMember : d ∈ inv.infos := h.infos ▸ List.mem_cons_of_mem _ List.mem_cons_self
  have srcLen : s.dataLen.toNat = 165 := h.srcAt.size.trans ready.source.2.1
  have small : ∀ info ∈ inv.infos, cpiMetaAllowsWrite mem inv info = true → info.dataLen ≤ MAX_ACCOUNT_DATA_LEN :=
      fun info listed allows => by
    have max : MAX_ACCOUNT_DATA_LEN.toNat = 10485760 := rfl
    refine UInt64.le_iff_toNat_le.mpr ?_
    rcases written shown_ h apart listed allows with rfl | rfl
    · omega
    · rw [h.dstAt.size]
      exact sized
  have g := geometry shown_ h differ srcLen
  have only : ∀ x : Ptr, (∀ info ∈ inv.infos, ¬ inSpanNat info.dataPtr info.dataLen.toNat x ∧
      ¬ inSpan info.lamportsPtr 8 x) → mem' x = mem x := fun x outside => by
    have off : ∀ (k len : Nat), k + len ≤ 165 →
        ¬ (s.dataPtr.toNat + k ≤ x.toNat ∧ x.toNat < s.dataPtr.toNat + k + len) := fun k len fits within => by
      refine (outside s srcMember).1 ?_
      unfold inSpanNat
      omega
    have placed := shown_.placed srcMember
    have high := placed.high
    have data_ := placed.data
    have at64 := offset s.dataPtr 64 (by omega)
    have at72 := offset s.dataPtr 72 (by omega)
    have at121 := offset s.dataPtr 121 (by omega)
    rw [show UInt64.ofNat 64 = 64 from rfl] at at64
    rw [show UInt64.ofNat 72 = 72 from rfl] at at72
    rw [show UInt64.ofNat 121 = 121 from rfl] at at121
    have eight : (8 : UInt64).toNat = 8 := rfl
    rw [writes.frame x (fun inside => ?_) (outside s srcMember).2 (outside d dstMember).2]
    · refine splDelegateMem_frame g.data x (fun inside => ?_) (fun inside => ?_)
      · unfold inSpan at inside
        rw [at121, eight] at inside
        exact off 121 8 (by omega) inside
      · unfold inSpanNat at inside
        rw [at72] at inside
        exact off 72 36 (by omega) inside
    · unfold inSpan at inside
      rw [at64, eight] at inside
      exact off 64 8 (by omega) inside
  -- the lamports that the call may write have the same sum before and after
  have allows : ∀ (i : Nat) (info : CpiAccountInfo), cpiCalleeIsWritable mem inv i info = true →
      cpiMetaAllowsWrite mem inv info = true := fun i info writable_ => by
    unfold cpiCalleeIsWritable at writable_
    unfold cpiMetaAllowsWrite
    split at writable_
    · exact absurd writable_ Bool.false_ne_true
    next fine =>
      rw [ite_eq_right fine]
      dsimp only at writable_
      split at writable_
      · exact (Bool.and_eq_true _ _ ▸ writable_).2
      · exact absurd writable_ Bool.false_ne_true
  have allowsSrc := allows 0 s writeSrc
  have allowsDst := allows 1 d writeDst
  have allowsAuth : cpiMetaAllowsWrite mem inv a = false := by
    refine Bool.eq_false_iff.mpr fun yes => ?_
    have member : a ∈ inv.infos := by
      rw [h.infos]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    rcases written shown_ h apart member yes with same | same
    · exact own (by rw [← h.srcAt.key, ← h.authAt.key, same])
    · exact other (by rw [← h.dstAt.key, ← h.authAt.key, same])
  have lamportsApart : s.lamportsPtr ≠ d.lamportsPtr := fun same => by
    refine differ ?_
    rw [← h.srcAt.key, ← h.dstAt.key, (shown_.slots s srcMember).key, (shown_.slots d dstMember).key, same]
  have pointer : inv.metasPtr ≠ 0 := fun zero => by
    unfold cpiCalleeIsWritable at writeSrc
    rw [zero] at writeSrc
    simp at writeSrc
  obtain ⟨m₀, m₁, m₂, metas, k₀, k₁, -⟩ := h.metas
  have active : ∃ rest, cpiActiveInfos mem inv = s :: d :: rest ∧ (rest = [] ∨ rest = [a]) := by
    have byKey : ∀ (p q : UInt64), memReadPubkey mem p = memReadPubkey mem q →
        cpiIsExecutableKey mem inv p = cpiIsExecutableKey mem inv q := fun p q same => by
      unfold cpiIsExecutableKey cpiCallerSlotLookup
      have each : (fun slot : CpiCallerSlot => memEq32 mem slot.info.keyPtr p) =
          fun slot => memEq32 mem slot.info.keyPtr q := funext fun slot => by
        rw [pubkey_eq rfl same, pubkey_eq rfl rfl]
      rw [each]
    have srcFree := shown_.executable 0 _ s rfl (by
      rw [h.infos]
      rfl) plain.1
    have dstFree := shown_.executable 1 _ d rfl (by
      rw [h.infos]
      rfl) plain.2
    rw [byKey s.keyPtr m₀.pubkeyPtr (h.srcAt.key.trans k₀.symm)] at srcFree
    rw [byKey d.keyPtr m₁.pubkeyPtr (h.dstAt.key.trans k₁.symm)] at dstFree
    have nonExec : cpiNonExecMetas mem inv = m₀ :: m₁ :: [m₂].filter fun m =>
        !cpiIsExecutableKey mem inv m.pubkeyPtr := by
      unfold cpiNonExecMetas
      have no : (inv.metasLen == 0 || inv.metasPtr == 0 || decide (inv.metasLen > 255)) = false := by
        rw [h.count, beq_eq_false_iff_ne.mpr pointer]
        decide
      rw [ite_eq_right (Bool.eq_false_iff.mp no), metas]
      simp only [List.filter_cons, srcFree, dstFree, Bool.not_false, ↓reduceIte]
    have eq : ∀ (p q : UInt64) (j k : Pubkey), memReadPubkey mem p = j → memReadPubkey mem q = k →
        memEq32 mem p q = decide (j = k) := fun p q j k hp hq => pubkey_eq hp hq
    have first : inv.infos.findIdx? (fun j => memEq32 mem j.keyPtr m₀.pubkeyPtr) = some 0 := by
      rw [h.infos]
      simp only [List.findIdx?_cons, eq _ _ _ _ h.srcAt.key k₀, decide_true, ↓reduceIte]
    have second : inv.infos.findIdx? (fun j => memEq32 mem j.keyPtr m₁.pubkeyPtr) = some 1 := by
      rw [h.infos]
      simp only [List.findIdx?_cons, eq _ _ _ _ h.srcAt.key k₁, eq _ _ _ _ h.dstAt.key k₁, decide_true,
        decide_eq_false differ, Bool.false_eq_true, ↓reduceIte, Option.map_some, Nat.zero_add]
    unfold cpiActiveInfos
    rw [nonExec]
    dsimp only
    generalize hrest : [m₂].filter (fun m => !cpiIsExecutableKey mem inv m.pubkeyPtr) = tail
    have zero : (m₀ :: m₁ :: tail).any (fun m =>
        inv.infos.findIdx? (fun j => memEq32 mem j.keyPtr m.pubkeyPtr) == some 0) = true := by
      rw [List.any_cons, first]
      rfl
    have one : (m₀ :: m₁ :: tail).any (fun m =>
        inv.infos.findIdx? (fun j => memEq32 mem j.keyPtr m.pubkeyPtr) == some 1) = true := by
      rw [List.any_cons, List.any_cons, second]
      simp
    have listed : inv.infos.zipIdx = [(s, 0), (d, 1), (a, 2)] := by
      rw [h.infos]
      rfl
    rw [listed]
    simp only [List.filterMap_cons, List.filterMap_nil, zero, one, ↓reduceIte]
    split
    · exact ⟨[], rfl, .inl rfl⟩
    next info found =>
      refine ⟨[info], rfl, .inr ?_⟩
      split at found
      · rw [Option.some.inj found]
      · cases found
  obtain ⟨rest, activeIs, restIs⟩ := active
  have eight : (8 : UInt64).toNat = 8 := rfl
  have funds := ready.lamports
  have srcNow : memReadU64 mem' s.lamportsPtr = (c.acctOrEmpty src).lamports - amount := by
    rw [writes.source, h.srcAt.lamports]
  have dstNow : memReadU64 mem' d.lamportsPtr = (c.acctOrEmpty dst).lamports + amount := by
    rw [writes.destination, h.dstAt.lamports]
  have total : ∀ now : UInt64 → UInt8, cpiLamportsSumDedup mem mem' inv now (s :: d :: rest) =
      (memReadU64 now s.lamportsPtr).toNat + (memReadU64 now d.lamportsPtr).toNat := fun now => by
    rcases restIs with rfl | rfl
    all_goals
      simp only [cpiLamportsSumDedup, allowsSrc, allowsDst, allowsAuth, List.any_cons, List.any_nil,
        Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and, Bool.or_false, Bool.false_eq_true,
        ↓reduceIte, beq_eq_false_iff_ne.mpr lamportsApart.symm, Nat.add_zero]
  have sum : cpiLamportsSumDedup mem mem' inv mem (cpiActiveInfos mem inv) =
      cpiLamportsSumDedup mem mem' inv mem' (cpiActiveInfos mem inv) := by
    rw [activeIs, total, total, h.srcAt.lamports, h.dstAt.lamports, srcNow, dstNow,
      UInt64.toNat_sub_of_le _ _ funds.1, UInt64.toNat_add, Nat.mod_eq_of_lt funds.2]
    have := UInt64.le_iff_toNat_le.mp funds.1
    omega
  exact ⟨mem', (policy.token_call shown_.program (h.op ▸ by decide)) ▸ accepted,
    shown_.within_limits_moving small only sum⟩

/-! ### What it did -/

/-- If the token program accepts an `UnwrapLamports` and `c'` holds what it left in the accounts it owns, then the
tokens and as many lamports are gone from the source. `answered` is what `Handler.accepted_call` and
`Handler.accepted_signed` give. -/
theorem unwrapped {mem mem' : UInt64 → UInt8} {inv : CpiInvocation} {c c' : Chain} {src dst auth : Pubkey}
    {amount : UInt64} (at_ : Presents mem inv splTokenProgId (data amount) (accounts src dst auth) c)
    (differ : src ≠ dst) (other : dst ≠ auth) (accepted : defaultCpiHandler mem inv = (0, mem'))
    (answered : Answered mem' inv splTokenProgId (accounts src dst auth) c c') :
    Unwrapped c c' src dst auth amount := by
  obtain ⟨s, d, a, h⟩ := shown at_
  obtain ⟨ready, writes⟩ := inverted at_ h differ other accepted
  have srcSize : (c.acctOrEmpty src).data.size = 165 := ready.source.2.1
  have srcLen : s.dataLen.toNat = 165 := h.srcAt.size.trans srcSize
  have g := geometry at_ h differ srcLen
  have srcMember : s ∈ inv.infos := h.infos ▸ List.mem_cons_self
  have dstMember : d ∈ inv.infos := h.infos ▸ List.mem_cons_of_mem _ List.mem_cons_self
  have ps := at_.placed srcMember
  have pd := at_.placed dstMember
  have sHigh := ps.high
  have dHigh := pd.high
  have sData := ps.data
  have sOwner := ps.owner
  have dOwner := pd.owner
  have sLow := ps.low
  have dLow := pd.low
  have keys : memReadPubkey mem s.keyPtr ≠ memReadPubkey mem d.keyPtr := by
    rw [h.srcAt.key, h.dstAt.key]
    exact differ
  have between := at_.disjoint srcMember dstMember keys
  have eight : (8 : UInt64).toNat = 8 := rfl
  have h64 := g.amountAt
  have h72 := g.at72
  have h121 := g.at121
  have apart := g.dst
  have frame : ∀ x : UInt64, (x.toNat < s.lamportsPtr.toNat + 80 ∨ s.lamportsPtr.toNat + 88 ≤ x.toNat) →
      (x.toNat < s.lamportsPtr.toNat ∨ s.lamportsPtr.toNat + 8 ≤ x.toNat) →
      (x.toNat < d.lamportsPtr.toNat ∨ d.lamportsPtr.toNat + 8 ≤ x.toNat) →
      mem' x = splDelegateMem mem s a amount x := fun x one two three => by
    refine writes.frame x (fun inside => ?_) (fun inside => ?_) (fun inside => ?_)
    all_goals
      unfold inSpan at inside
      omega
  have delegateFrame : ∀ x : UInt64, (x.toNat < s.lamportsPtr.toNat + 88 ∨ s.lamportsPtr.toNat + 145 ≤ x.toNat) →
      splDelegateMem mem s a amount x = mem x := fun x out => by
    refine splDelegateMem_frame g.data x (fun inside => ?_) (fun inside => ?_)
    · unfold inSpan at inside
      omega
    · unfold inSpanNat at inside
      omega
  have untouched : ∀ x : UInt64, (x.toNat < s.lamportsPtr.toNat + 80 ∨ s.lamportsPtr.toNat + 145 ≤ x.toNat) →
      (x.toNat < s.lamportsPtr.toNat ∨ s.lamportsPtr.toNat + 8 ≤ x.toNat) →
      (x.toNat < d.lamportsPtr.toNat ∨ d.lamportsPtr.toNat + 8 ≤ x.toNat) → mem' x = mem x :=
    fun x one two three => (frame x (by omega) two three).trans (delegateFrame x (by omega))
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
    exact untouched x (by omega) (by omega) (by omega)) (by omega)
  unfold CpiAccountSnapshot.of cpiSnapshot at srcNow
  injection srcNow with _ srcLamports srcOwnerNow srcData
  have srcOwnerKept : (c'.acctOrEmpty src).owner = (c.acctOrEmpty src).owner := by
    refine pubkeyToBytes_injective (srcOwnerNow.trans ?_)
    rw [← h.srcAt.owner, ← memReadBytes_32_eq_pubkeyToBytes_mem]
    refine memReadBytes_congr 32 fun j lt => ?_
    have at_ := offset s.ownerPtr j (by omega)
    exact untouched _ (by omega) (by omega) (by omega)
  have srcShows := shows_of_bytes srcData.symm
  have srcSizeNow : (c'.acctOrEmpty src).data.size = 165 := srcShows.1.symm.trans srcLen
  have srcAmount : (c'.acctOrEmpty src).splAmount = (c.acctOrEmpty src).splAmount - amount := by
    change byteArrayReadU64 (c'.acctOrEmpty src).data 64 = byteArrayReadU64 (c.acctOrEmpty src).data 64 - amount
    rw [← srcShows.2.read64 64 (by omega), ← h.srcAt.bytes.read64 64 (by omega),
      show UInt64.ofNat 64 = 64 from rfl]
    exact writes.balance
  have srcLam : (c'.acctOrEmpty src).lamports = (c.acctOrEmpty src).lamports - amount := by
    rw [srcLamports, writes.source, h.srcAt.lamports]
  have same : ∀ j, (j < 165 → mem' (s.dataPtr + UInt64.ofNat j) = mem (s.dataPtr + UInt64.ofNat j)) →
      byteArrayRead (c'.acctOrEmpty src).data j = byteArrayRead (c.acctOrEmpty src).data j := fun j kept => by
    by_cases lt : j < 165
    · rw [← srcShows.2.read j (by omega), ← h.srcAt.bytes.read j (by omega)]
      exact kept lt
    · unfold byteArrayRead
      rw [dite_eq_right (by omega), dite_eq_right (by omega)]
  have srcByte : ∀ j, j < 165 → (j < 64 ∨ 129 ≤ j) →
      mem' (s.dataPtr + UInt64.ofNat j) = mem (s.dataPtr + UInt64.ofNat j) := fun j lt out => by
    have := offset s.dataPtr j (by omega)
    exact untouched _ (by omega) (by omega) (by omega)
  have srcPlain : (c.acctOrEmpty src).splDelegateOpt = 0 → ∀ j, j < 165 → (j < 64 ∨ 72 ≤ j) →
      mem' (s.dataPtr + UInt64.ofNat j) = mem (s.dataPtr + UInt64.ofNat j) := fun none j lt out => by
    have := offset s.dataPtr j (by omega)
    have noSpend : ¬ DelegateSpend mem s a amount := fun spend => by
      have opt := spend.1
      have read := h.srcAt.bytes.read32 72 (by omega)
      rw [show UInt64.ofNat 72 = 72 from rfl] at read
      rw [read] at opt
      exact absurd (none.symm.trans opt) (by decide)
    rw [frame _ (by omega) (by omega) (by omega), splDelegateMem_noDelegate noSpend]
  have enough := UInt64.le_iff_toNat_le.mp ready.balance
  have paid := UInt64.le_iff_toNat_le.mp ready.lamports.1
  -- the wrapped SOL mark keeps the lamports clause of `OnlyBytes` empty
  have marked : ¬ (c.acctOrEmpty src).splIsNative = 0 := ready.native
  refine ⟨ready.source, ready.native, ?_, ?_, ?_,
    ⟨srcOwnerKept, srcSizeNow.trans srcSize.symm, fun plain => absurd plain marked, fun j out =>
      same j fun lt => srcByte j lt out⟩,
    fun none => ⟨srcOwnerKept, srcSizeNow.trans srcSize.symm, fun plain => absurd plain marked, fun j out =>
      same j fun lt => srcPlain none j lt out⟩, fun owned => ?_, fun owned => ?_⟩
  · have allowed := ready.allowed
    by_cases delegated : (c.acctOrEmpty src).splDelegateOpt = 1 ∧ (c.acctOrEmpty src).splDelegate = auth
    · rw [ite_eq_left delegated] at allowed
      exact Or.inr ⟨delegated.1, delegated.2, UInt64.le_iff_toNat_le.mp allowed⟩
    · rw [ite_eq_right delegated] at allowed
      exact Or.inl allowed
  · rw [srcAmount, UInt64.toNat_sub_of_le _ _ ready.balance]
    exact Nat.sub_add_cancel enough
  · rw [srcLam, UInt64.toNat_sub_of_le _ _ ready.lamports.1]
    exact Nat.sub_add_cancel paid
  · have dstNow := held d dst dstMember owned ⟨1, rfl, h.infos ▸ rfl⟩ (fun x inside => by
      unfold inSpan at inside
      exact untouched x (by omega) (by omega) (by omega)) (by omega)
    unfold CpiAccountSnapshot.of cpiSnapshot at dstNow
    injection dstNow with _ dstLamports _ _
    rw [dstLamports, writes.destination, h.dstAt.lamports, UInt64.toNat_add, Nat.mod_eq_of_lt ready.lamports.2]
  · have dstNow := held d dst dstMember owned ⟨1, rfl, h.infos ▸ rfl⟩ (fun x inside => by
      unfold inSpan at inside
      exact untouched x (by omega) (by omega) (by omega)) (by omega)
    unfold CpiAccountSnapshot.of cpiSnapshot at dstNow
    injection dstNow with _ _ dstOwnerNow _
    refine Eq.trans (pubkeyToBytes_injective (dstOwnerNow.trans ?_)) owned
    rw [← h.dstAt.owner, ← memReadBytes_32_eq_pubkeyToBytes_mem]
    refine memReadBytes_congr 32 fun j lt => ?_
    have at_ := offset d.ownerPtr j (by omega)
    exact untouched _ (by omega) (by omega) (by omega)

/-- A call of a handler that unwrapped lamports: what `Handler.accepted_call` and `Handler.accepted_signed` give, for an
`UnwrapLamports`. `c₁` is the chain at the time of the call, after the handler's writes. -/
theorem of_accepted_call {pid src dst auth : Pubkey} {amount : UInt64}
    {writes : List (Pubkey × HandlerContract.Contract.Words)} {c c' : Chain} (differ : src ≠ dst) (other : dst ≠ auth)
    (call : AcceptedCall defaultCpiHandler splTokenProgId (data amount) (accounts src dst auth) pid writes c c') :
    ∃ c₁, Wrote c c₁ pid writes ∧ Unwrapped c₁ c' src dst auth amount := by
  obtain ⟨c₁, mem, inv, mem', wrote, presents, accepted, answered⟩ := call
  exact ⟨c₁, wrote, unwrapped presents differ other accepted answered⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.SplUnwrap."

end LeanSVM.Verify.SplUnwrap
