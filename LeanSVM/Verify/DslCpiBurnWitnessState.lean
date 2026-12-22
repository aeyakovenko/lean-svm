import LeanSVM.Verify.DslCpiBurnSignedTest

/-!
# LeanSVM.Verify.DslCpiBurnWitnessState

Concrete fixture for the nonzero PDA-signed SPL `Burn` execution witness
(`SplBurnSignedCall.fwd_ok`), plus the memory facts used to run it:
1. a five-account input image (`wBurnMem`, `wBurnState`) whose burn authority `wPda` is a real
   off-curve PDA of `wPid`,
2. generic agreement lemmas transporting reads between two states that agree at and above
   `STACK_MEM_HI`,
3. the byte, key, and owner facts of the image, stated for any state agreeing with `wBurnState`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslCpiMintBurnTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.DslCpiMintBurn

/-! ### 1. Fixture -/

def wPid     : Pubkey := ⟨0x1001, 0, 0, 1⟩
def wSeed    : Pubkey := ⟨0x2001, 0, 0, 2⟩
def wPda     : Pubkey :=
  ⟨0xdf07fd93572a8cf3, 0xe7f1f39b6629642b, 0xefc10147cba6829e, 0x07c0fd4022749d0f⟩
def wPdaTag  : UInt32 := 0x5641554C
def wPdaBump : UInt8  := 254

theorem wPda_valid :
    let seedBytes := u32ToLeBytes wPdaTag ++ pubkeyToBytes wSeed ++ [wPdaBump]
    let digest := Sha256.hash (seedBytes ++ pubkeyToBytes wPid ++ pdaMarkerBytes)
    digest = pubkeyToBytes wPda ∧ Ed25519.isOffCurveBytes digest = true :=
  ⟨by decide +kernel, by decide +kernel⟩

abbrev wBurnCall : SplBurnSignedCall Slot6 (UInt64 × UInt64 × UInt64) where
  tokProg  := sProg
  account  := sTok
  mint     := sMint
  auth     := sAuth
  tag      := wPdaTag
  seedAcct := sCfg
  bump     := fun _ => wPdaBump
  amount   := fun a => a.2.2

def vCfg  : AccountView := ACC_MEM_LO + 8
def vTok  : AccountView := ACC_MEM_LO + 0x200
def vMint : AccountView := ACC_MEM_LO + 0x400
def vAuth : AccountView := ACC_MEM_LO + 0x600
def vProg : AccountView := ACC_MEM_LO + 0x800

def mkSlotImage (isSigner isWritable isExec : UInt8) (key owner : Pubkey)
    (lamports : UInt64) (data : ByteArray) : ByteArray :=
  let total := 88 + data.size
  let b0 := ByteArray.mk (Array.replicate total 0)
  let b1 := patch b0 0 [ABI.nonDupMarker, isSigner, isWritable, isExec]
  let b2 := patch b1 8 (pubkeyToBytes key)
  let b3 := patch b2 40 (pubkeyToBytes owner)
  let b4 := patch b3 72 (u64ToLeBytes lamports)
  let b5 := patch b4 80 (u64ToLeBytes (UInt64.ofNat data.size))
  patch b5 88 data.data.toList

def wTokData : ByteArray :=
  let d0 := ByteArray.mk (Array.replicate 165 0)
  let d1 := patch d0 0 (pubkeyToBytes kMint)
  let d2 := patch d1 32 (pubkeyToBytes wPda)
  let d3 := patch d2 64 (u64ToLeBytes 250)
  patch d3 108 [1]

def wMintData : ByteArray :=
  let d0 := ByteArray.mk (Array.replicate 82 0)
  let d1 := patch d0 36 (u64ToLeBytes 1000)
  patch d1 45 [1]

def wCfgImg  : ByteArray := mkSlotImage 0 1 0 wSeed wPid 1000 (ByteArray.mk (Array.replicate 16 0))
def wTokImg  : ByteArray := mkSlotImage 0 1 0 kTok splTokenProgId 1000 wTokData
def wMintImg : ByteArray := mkSlotImage 0 1 0 kMint splTokenProgId 1000 wMintData
def wAuthImg : ByteArray := mkSlotImage 0 0 0 wPda Pubkey.zero 1000 ByteArray.empty
def wProgImg : ByteArray := mkSlotImage 0 0 1 splTokenProgId Pubkey.zero 1 ByteArray.empty

def readRegion (base : Ptr) (img : ByteArray) (addr : Ptr) : UInt8 :=
  let off := (addr - base).toNat
  if h : off < img.size then img.data[off]'h else 0

def wBurnMem (addr : Ptr) : UInt8 :=
  if addr >= vProg && addr < vProg + 88 then readRegion vProg wProgImg addr
  else if addr >= vAuth && addr < vAuth + 88 then readRegion vAuth wAuthImg addr
  else if addr >= vMint && addr < vMint + 170 then readRegion vMint wMintImg addr
  else if addr >= vTok && addr < vTok + 253 then readRegion vTok wTokImg addr
  else if addr >= vCfg && addr < vCfg + 104 then readRegion vCfg wCfgImg addr
  else 0

def wBurnState : SvmState :=
  { SvmState.empty with
    mem := wBurnMem
    stackSp := STACK_MEM_HI
    cpiHandler := defaultCpiHandler
    cpiBaselineMem := none
    callerProgramId := pubkeyToBytes wPid
    callerSlotPrivileges := fun p =>
      if p == vTok + 72 then some (false, true)
      else if p == vMint + 72 then some (false, true)
      else if p == vAuth + 72 then some (false, false)
      else none
    callerSlotOrigDataLens := fun p =>
      if p == vTok + 80 then some 165
      else if p == vMint + 80 then some 82
      else if p == vAuth + 80 then some 0
      else none
    txDataAllocated := 0
    linkedCalleeProgs := [] }

def wBurnCur : Query.Cursor Slot6 where
  slot := fun i => match i.val with
    | 0 => vCfg | 1 => vCfg | 2 => vMint | 3 => vTok | 4 => vAuth | _ => vProg
  ix := ⟨ACC_MEM_LO + 0x1000, 8⟩
  pid := vCfg + 40

def wBase : Ptr := STACK_MEM_HI - 96
def wInfosPtr : Ptr := wBase - 272 + 88

def wSrcInfo : CpiAccountInfo :=
  { infoPtr := wInfosPtr
    keyPtr := vTok + 8, lamportsPtr := vTok + 72,
    dataPtr := vTok + 88, dataLen := 165, ownerPtr := vTok + 40,
    isSigner := false, isWritable := true }

def wMintInfo : CpiAccountInfo :=
  { infoPtr := wInfosPtr + 56
    keyPtr := vMint + 8, lamportsPtr := vMint + 72,
    dataPtr := vMint + 88, dataLen := 82, ownerPtr := vMint + 40,
    isSigner := false, isWritable := true }

def wAuthInfo : CpiAccountInfo :=
  { infoPtr := wInfosPtr + 112
    keyPtr := vAuth + 8, lamportsPtr := vAuth + 72,
    dataPtr := vAuth + 88, dataLen := 0, ownerPtr := vAuth + 40,
    isSigner := false, isWritable := false }

/-- The instruction, account-info, and signer-group pointers staged by `wBurnCall` on `wBurnState`. -/
def wCall : CpiCallArgs := ⟨wBase - 272, wInfosPtr, 3, wBase + 80, 1⟩

/-! ### 2. Reads Above the Stack -/

/-- `u` and `w` hold the same bytes at and above `STACK_MEM_HI`. -/
def AgreeAbove (u w : SvmState) : Prop :=
  ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → u.mem x = w.mem x

namespace AgreeAbove
variable {u w : SvmState}

theorem u64 (h : AgreeAbove u w) (p : Ptr) (lo : STACK_MEM_HI.toNat ≤ p.toNat)
    (hi : p.toNat + 8 ≤ 2 ^ 64) : memReadU64 u.mem p = memReadU64 w.mem p := by
  change u.readU64 p = w.readU64 p
  exact readU64_eq_of_memEqRange hi fun x hx => by
    unfold inSpan at hx
    exact h x (by omega)

theorem u32 (h : AgreeAbove u w) (p : Ptr) (lo : STACK_MEM_HI.toNat ≤ p.toNat)
    (hi : p.toNat + 4 ≤ 2 ^ 64) : memReadU32 u.mem p = memReadU32 w.mem p := by
  change u.readU32 p = w.readU32 p
  exact readU32_eq_of_memEqRange hi fun x hx => by
    unfold inSpan at hx
    exact h x (by omega)

theorem bytes (h : AgreeAbove u w) (p : Ptr) (n : Nat) (lo : STACK_MEM_HI.toNat ≤ p.toNat)
    (hi : p.toNat + n < 2 ^ 64) : memReadBytes u.mem p n = memReadBytes w.mem p n := by
  induction n generalizing p with
  | zero => rfl
  | succ k ih =>
    simp only [memReadBytes]
    have h1 : (1 : Ptr).toNat = 1 := rfl
    have hP : (p + 1).toNat = p.toNat + 1 := u64_add_toNat_noWrap (by omega)
    rw [h p lo, ih (p + 1) (by omega) (by omega)]

theorem pubkey (h : AgreeAbove u w) (p : Ptr) (lo : STACK_MEM_HI.toNat ≤ p.toNat)
    (hi : p.toNat + 32 < 2 ^ 64) : readPubkey u p = readPubkey w p := by
  have word (off : Ptr) (hOff : off.toNat ≤ 24) : u.readU64 (p + off) = w.readU64 (p + off) := by
    have e : (p + off).toNat = p.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    exact h.u64 (p + off) (by omega) (by omega)
  have zero : u.readU64 p = w.readU64 p := h.u64 p lo (by omega)
  unfold readPubkey
  rw [zero, word 8 (by decide), word 16 (by decide), word 24 (by decide)]

end AgreeAbove

/-! ### 3. Facts of the Image -/

/-- Transport of a decoded key from `wBurnState`. -/
theorem AgreeAbove.key {u : SvmState} (h : AgreeAbove u wBurnState) {p : Ptr} {k : Pubkey}
    (e : readPubkey wBurnState p = k) (lo : STACK_MEM_HI.toNat ≤ p.toNat) (hi : p.toNat + 32 < 2 ^ 64) :
    readPubkey u p = k := by
  rw [← e]
  exact h.pubkey p lo hi

/-- Token-account key and owner. -/
theorem wTokKeys : readPubkey wBurnState (vTok + 8) = kTok ∧
    readPubkey wBurnState (vTok + 40) = splTokenProgId := by
  constructor
  all_goals decide +kernel

/-- Mint key and owner. -/
theorem wMintKeys : readPubkey wBurnState (vMint + 8) = kMint ∧
    readPubkey wBurnState (vMint + 40) = splTokenProgId := by
  constructor
  all_goals decide +kernel

/-- Burn-authority and token-program keys. -/
theorem wAuthProgKeys : readPubkey wBurnState (vAuth + 8) = wPda ∧
    readPubkey wBurnState (vProg + 8) = splTokenProgId := by
  constructor
  all_goals decide +kernel

/-- PDA seed account key. -/
theorem wSeedKey : readPubkey wBurnState (vCfg + 8) = wSeed := by
  decide +kernel

/-- Mint and owner fields stored in the token account's data. -/
theorem wTokDataKeys : readPubkey wBurnState (vTok + 88) = kMint ∧
    readPubkey wBurnState (vTok + 88 + 32) = wPda := by
  constructor
  all_goals decide +kernel

/-- `memEq32` computed from the two decoded keys. -/
theorem memEq32_of_keys {u : SvmState} {p r : Ptr} {j k : Pubkey}
    (hp : readPubkey u p = j) (hr : readPubkey u r = k) : memEq32 u.mem p r = decide (j = k) := by
  apply Bool.eq_iff_iff.mpr
  rw [memEq32_iff_readPubkey, hp, hr, decide_eq_true_iff]

/-- Pairwise key comparisons between the three CPI accounts, and their owner comparisons with the
    invoked program key. -/
theorem wKeys {u : SvmState} (h : AgreeAbove u wBurnState) :
    (memEq32 u.mem (vTok + 8) (vTok + 8) = true ∧ memEq32 u.mem (vTok + 8) (vMint + 8) = false ∧
      memEq32 u.mem (vTok + 8) (vAuth + 8) = false) ∧
    (memEq32 u.mem (vMint + 8) (vTok + 8) = false ∧ memEq32 u.mem (vMint + 8) (vMint + 8) = true ∧
      memEq32 u.mem (vMint + 8) (vAuth + 8) = false) ∧
    (memEq32 u.mem (vAuth + 8) (vTok + 8) = false ∧ memEq32 u.mem (vAuth + 8) (vMint + 8) = false ∧
      memEq32 u.mem (vAuth + 8) (vAuth + 8) = true) ∧
    memEq32 u.mem (vTok + 40) (vProg + 8) = true ∧ memEq32 u.mem (vMint + 40) (vProg + 8) = true := by
  have t := h.key wTokKeys.1 (by decide) (by decide)
  have m := h.key wMintKeys.1 (by decide) (by decide)
  have a := h.key wAuthProgKeys.1 (by decide) (by decide)
  have p := h.key wAuthProgKeys.2 (by decide) (by decide)
  have ot := h.key wTokKeys.2 (by decide) (by decide)
  have om := h.key wMintKeys.2 (by decide) (by decide)
  rw [memEq32_of_keys t t, memEq32_of_keys t m, memEq32_of_keys t a, memEq32_of_keys m t,
    memEq32_of_keys m m, memEq32_of_keys m a, memEq32_of_keys a t, memEq32_of_keys a m,
    memEq32_of_keys a a, memEq32_of_keys ot p, memEq32_of_keys om p]
  decide

/-- The serialized data-length words of the three CPI accounts. -/
theorem wSlotLens {u : SvmState} (h : AgreeAbove u wBurnState) :
    memReadU64 u.mem (vTok + 80) = 165 ∧ memReadU64 u.mem (vMint + 80) = 82 ∧
      memReadU64 u.mem (vAuth + 80) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  all_goals rw [h.u64 _ (by decide) (by decide)]
  all_goals decide +kernel

/-- The balance, supply, and seed-key words read by the witness. -/
theorem wAmounts {u : SvmState} (h : AgreeAbove u wBurnState) :
    memReadU64 u.mem (vTok + 88 + 64) = 250 ∧ memReadU64 u.mem (vMint + 88 + 36) = 1000 ∧
      memReadU64 u.mem (vCfg + 8) = wSeed.w0 := by
  refine ⟨?_, ?_, congrArg Pubkey.w0 (h.key wSeedKey (by decide) (by decide))⟩
  all_goals rw [h.u64 _ (by decide) (by decide)]
  all_goals decide +kernel

/-- The PDA seed key and the burn authority, as the bytes hashed and compared by the runtime. -/
theorem wKeyBytes {u : SvmState} (h : AgreeAbove u wBurnState) :
    memReadBytes u.mem (vCfg + 8) 32 = pubkeyToBytes wSeed ∧
      memReadBytes u.mem (vAuth + 8) 32 = pubkeyToBytes wPda := by
  rw [memReadBytes_32_eq_pubkeyToBytes, memReadBytes_32_eq_pubkeyToBytes,
    h.key wSeedKey (by decide) (by decide), h.key wAuthProgKeys.1 (by decide) (by decide)]
  exact ⟨rfl, rfl⟩

/-- The account infos that `writeAccountInfo` decodes from any state agreeing with `wBurnState`. -/
theorem wInfos {p : SvmState} (h : AgreeAbove p wBurnState) :
    expectedCpiInfosList p wInfosPtr [vTok, vMint, vAuth] = [wSrcInfo, wMintInfo, wAuthInfo] := by
  obtain ⟨lt, lm, la⟩ := wSlotLens h
  have flag (x : Ptr) (lo : STACK_MEM_HI.toNat ≤ x.toNat) (b : UInt8) (e : wBurnState.mem x = b) :
      p.mem x = b := (h x lo).trans e
  have st := flag (vTok + 1) (by decide) 0 (by decide +kernel)
  have wt := flag (vTok + 2) (by decide) 1 (by decide +kernel)
  have sm := flag (vMint + 1) (by decide) 0 (by decide +kernel)
  have wm := flag (vMint + 2) (by decide) 1 (by decide +kernel)
  have sa := flag (vAuth + 1) (by decide) 0 (by decide +kernel)
  have wa := flag (vAuth + 2) (by decide) 0 (by decide +kernel)
  rw [memReadU64_eq_readU64] at lt lm la
  simp only [expectedCpiInfosList, expectedCpiInfo, AccountView.keyPtr, AccountView.ownerPtr,
    AccountView.dataPtr, ABI.accKeyOffset, ABI.accOwnerOffset, ABI.accLamportsOffset,
    ABI.accDataLenOffset, ABI.accDataOffset, ABI.accIsSignerOffset, ABI.accIsWritableOffset,
    lt, lm, la, st, wt, sm, wm, sa, wa]
  rfl

end LeanSVM.Verify.DslCpiMintBurnTest

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslCpiMintBurnTest."
