/-
  LeanSVM.Verify.ChainExtFreeAssignTest
  Non-vacuity and separation witnesses for `CpiPolicyAgaveFreeAssign` and `SplNativeMintPolicy`:
    - a handler reassigning a callee-owned account with nonzero data satisfies
      `CpiPolicyAgaveFreeAssign` but not `CpiPolicyAgave`,
    - handlers rewriting the owner or data of a foreign-owned account violate
      `CpiPolicyAgaveFreeAssign`,
    - reassigning a forged "native" account to SPL Token violates `SplNativeMintPolicy`,
    - a mint-checking handler reassigns a genuine native-mint account to SPL Token and
      satisfies both policies.
-/
import LeanSVM.Verify.ChainExtFreeAssign
import LeanSVM.Verify.Hygiene

namespace LeanSVM.Verify.ChainExtFreeAssignTest

open LeanSVM LeanSVM.Verify

private abbrev sysOrSpl (mem : UInt64 → UInt8) (inv : CpiInvocation) : Bool :=
  memIsZero32 mem inv.progKeyPtr ||
    (memReadU64 mem inv.progKeyPtr == CPI.TOKEN_PROG_W0 &&
     memReadU64 mem (inv.progKeyPtr + 8) == CPI.TOKEN_PROG_W1 &&
     memReadU64 mem (inv.progKeyPtr + 16) == CPI.TOKEN_PROG_W2 &&
     memReadU64 mem (inv.progKeyPtr + 24) == CPI.TOKEN_PROG_W3)

private theorem sysOrSpl_true {mem : UInt64 → UInt8} {inv : CpiInvocation}
    (h : isSplTokenV1Inv mem inv ∨ isSystemProgInv mem inv) : sysOrSpl mem inv = true := by
  rcases h with hSpl | hSys
  · obtain ⟨h0, h1, h2, h3⟩ := hSpl
    simp [sysOrSpl, h0, h1, h2, h3]
  · unfold isSystemProgInv at hSys
    simp [sysOrSpl, hSys]

private theorem sysOrSpl_false {mem : UInt64 → UInt8} {inv : CpiInvocation}
    (hNotSpl : ¬ isSplTokenV1Inv mem inv) (hNotSys : ¬ isSystemProgInv mem inv) :
    sysOrSpl mem inv = false := by
  refine Bool.eq_false_iff.mpr (fun h => ?_)
  simp only [sysOrSpl, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with hSys | hSpl
  · exact hNotSys hSys
  · exact hNotSpl ⟨hSpl.1.1.1, hSpl.1.1.2, hSpl.1.2, hSpl.2⟩

def writeKey (mem : UInt64 → UInt8) (p : UInt64) (k : Pubkey) : UInt64 → UInt8 :=
  memWriteU64 (memWriteU64 (memWriteU64 (memWriteU64 mem p k.w0) (p + 8) k.w1)
    (p + 16) k.w2) (p + 24) k.w3

/-- External callee that `assign`s its single writable account to `newOwner`, with no data check. -/
def assignCpi (newOwner : Pubkey) : VerifyCpiHandler := fun mem inv =>
  if sysOrSpl mem inv then defaultCpiHandler mem inv
  else
    match inv.infos with
    | [info0] =>
      if cpiMetaAllowsWrite mem inv info0 && memEq32 mem info0.ownerPtr inv.progKeyPtr &&
          decide (info0.ownerPtr.toNat + 32 < 2 ^ 64) then
        (0, writeKey mem info0.ownerPtr newOwner)
      else (1, mem)
    | _ => (1, mem)

private theorem offs {p : UInt64} (h : p.toNat + 32 < 2 ^ 64) :
    (p + 8).toNat = p.toNat + 8 ∧ (p + 16).toNat = p.toNat + 16 ∧
    (p + 24).toNat = p.toNat + 24 :=
  ⟨u64_add_ofNat_toNat_noWrap (k := 8) (by omega),
   u64_add_ofNat_toNat_noWrap (k := 16) (by omega),
   u64_add_ofNat_toNat_noWrap (k := 24) (by omega)⟩

private theorem writeKey_outside (mem : UInt64 → UInt8) (p x : UInt64) (k : Pubkey)
    (hNW : p.toNat + 32 < 2 ^ 64) (hx : ¬ inSpan p 32 x) : writeKey mem p k x = mem x := by
  obtain ⟨h8, h16, h24⟩ := offs hNW
  have e8 : (8 : UInt64).toNat = 8 := rfl
  have e32 : (32 : UInt64).toNat = 32 := rfl
  unfold inSpan at hx
  have hOut : ∀ q : UInt64, p.toNat ≤ q.toNat → q.toNat + 8 ≤ p.toNat + 32 → ¬ inSpan q 8 x := by
    intro q h1 h2 h
    unfold inSpan at h
    omega
  unfold writeKey
  rw [memWriteU64_outside _ _ x _ (by omega) (hOut _ (by omega) (by omega)),
    memWriteU64_outside _ _ x _ (by omega) (hOut _ (by omega) (by omega)),
    memWriteU64_outside _ _ x _ (by omega) (hOut _ (by omega) (by omega)),
    memWriteU64_outside _ _ x _ (by omega) (hOut _ (by omega) (by omega))]

private theorem writeKey_read (mem : UInt64 → UInt8) (p : UInt64) (k : Pubkey)
    (hNW : p.toNat + 32 < 2 ^ 64) : memReadPubkey (writeKey mem p k) p = k := by
  obtain ⟨h8, h16, h24⟩ := offs hNW
  have e8 : (8 : UInt64).toNat = 8 := rfl
  have skip : ∀ (m : UInt64 → UInt8) (a b v : UInt64), a.toNat + 8 ≤ 2 ^ 64 →
      b.toNat + 8 ≤ 2 ^ 64 → (a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat) →
      memReadU64 (memWriteU64 m a v) b = memReadU64 m b :=
    fun m a b v ha hb hd => memReadU64_writeU64_disjoint m a b v ha hb hd
  unfold memReadPubkey writeKey
  have r0 : memReadU64 (writeKey mem p k) p = k.w0 := by
    unfold writeKey
    rw [skip _ (p + 24) p _ (by omega) (by omega) (by omega),
      skip _ (p + 16) p _ (by omega) (by omega) (by omega),
      skip _ (p + 8) p _ (by omega) (by omega) (by omega), memReadU64_writeU64_same]
  have r1 : memReadU64 (writeKey mem p k) (p + 8) = k.w1 := by
    unfold writeKey
    rw [skip _ (p + 24) (p + 8) _ (by omega) (by omega) (by omega),
      skip _ (p + 16) (p + 8) _ (by omega) (by omega) (by omega), memReadU64_writeU64_same]
  have r2 : memReadU64 (writeKey mem p k) (p + 16) = k.w2 := by
    unfold writeKey
    rw [skip _ (p + 24) (p + 16) _ (by omega) (by omega) (by omega), memReadU64_writeU64_same]
  have r3 : memReadU64 (writeKey mem p k) (p + 24) = k.w3 := by
    unfold writeKey
    rw [memReadU64_writeU64_same]
  unfold writeKey at r0 r1 r2 r3
  rw [r0, r1, r2, r3]

private theorem memReadU64_congr8 {m m' : UInt64 → UInt8} {p : UInt64}
    (h : ∀ k : Nat, k < 8 → m' (p + UInt64.ofNat k) = m (p + UInt64.ofNat k)) :
    memReadU64 m' p = memReadU64 m p := by
  have h0 : m' p = m p := by simpa [u64_add_0] using h 0 (by decide)
  have h1 : m' (p + 1) = m (p + 1) := h 1 (by decide)
  have h2 : m' (p + 2) = m (p + 2) := h 2 (by decide)
  have h3 : m' (p + 3) = m (p + 3) := h 3 (by decide)
  have h4 : m' (p + 4) = m (p + 4) := h 4 (by decide)
  have h5 : m' (p + 4 + 1) = m (p + 4 + 1) := by
    rw [u64_add_assoc]
    exact h 5 (by decide)
  have h6 : m' (p + 4 + 2) = m (p + 4 + 2) := by
    rw [u64_add_assoc]
    exact h 6 (by decide)
  have h7 : m' (p + 4 + 3) = m (p + 4 + 3) := by
    rw [u64_add_assoc]
    exact h 7 (by decide)
  unfold memReadU64 memReadU32
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

private theorem assignCpi_external {newOwner : Pubkey} {mem mem' : UInt64 → UInt8}
    {inv : CpiInvocation} (hNotSpl : ¬ isSplTokenV1Inv mem inv)
    (hNotSys : ¬ isSystemProgInv mem inv) (hOk : assignCpi newOwner mem inv = (0, mem')) :
    ∃ info0, inv.infos = [info0] ∧ cpiMetaAllowsWrite mem inv info0 = true ∧
      memEq32 mem info0.ownerPtr inv.progKeyPtr = true ∧
      info0.ownerPtr.toNat + 32 < 2 ^ 64 ∧ mem' = writeKey mem info0.ownerPtr newOwner := by
  unfold assignCpi at hOk
  simp only [sysOrSpl_false hNotSpl hNotSys, Bool.false_eq_true, ↓reduceIte] at hOk
  cases hInfos : inv.infos with
  | nil =>
    rw [hInfos] at hOk
    cases hOk
  | cons info0 rest =>
    rw [hInfos] at hOk
    cases rest with
    | cons _ _ => cases hOk
    | nil =>
      dsimp only at hOk
      split at hOk
      · rename_i hC
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hC
        cases hOk
        exact ⟨info0, rfl, hC.1.1, hC.1.2, hC.2, rfl⟩
      · cases hOk

/-- The reassigning callee satisfies `CpiPolicyAgaveFreeAssign` for any new owner. -/
theorem assignCpi_freeAssign (progId newOwner : Pubkey) :
    CpiPolicyAgaveFreeAssign progId (assignCpi newOwner) := by
  refine ⟨fun mem inv h => ?_, fun mem mem' inv hNotSpl hNotSys _ hOk => ?_⟩
  · unfold assignCpi
    simp only [sysOrSpl_true h, ↓reduceIte]
  obtain ⟨info0, hInfos, hW, hO, hNW, rfl⟩ := assignCpi_external hNotSpl hNotSys hOk
  have hIn : info0 ∈ inv.infos := hInfos ▸ List.mem_cons_self
  refine ⟨fun x _ _ _ hNO => ?_, fun info _ _ _ hDisj _ _ => ?_, fun hAccLo x hxLt _ => ?_⟩
  · exact writeKey_outside _ _ _ _ hNW (hNO info0 hIn hW hO)
  · rw [memReadU64_congr8 (m := mem) (p := info.lamportsPtr) (fun k hk =>
      writeKey_outside _ _ _ _ hNW (hDisj info0 hIn hW hO k hk).2.2.2)]
    exact Nat.le_refl _
  · refine writeKey_outside _ _ _ _ hNW (fun h => ?_)
    have := (hAccLo info0 hIn).2.2
    unfold inSpan at h
    omega

/-- Reassigning to any owner other than SPL Token keeps the native-mint fact. -/
theorem assignCpi_splNativeMint (progId newOwner : Pubkey) (hNe : newOwner ≠ splTokenProgId) :
    SplNativeMintPolicy progId (assignCpi newOwner) := by
  intro mem mem' inv hNotSpl hNotSys _ hOk info hIn _ _ hSpl _ _
  obtain ⟨info0, hInfos, _, _, hNW, rfl⟩ := assignCpi_external hNotSpl hNotSys hOk
  rw [hInfos, List.mem_singleton] at hIn
  rw [hIn, writeKey_read _ _ _ hNW] at hSpl
  exact absurd hSpl hNe

/-- Callee that overwrites 8 bytes at `target` of its first account, ignoring ownership. -/
def rogueCpi (target : CpiAccountInfo → UInt64) : VerifyCpiHandler := fun mem inv =>
  if sysOrSpl mem inv then defaultCpiHandler mem inv
  else
    match inv.infos with
    | info0 :: _ => (0, memWriteU64 mem (target info0) 6)
    | [] => (1, mem)

/-! ### Concrete memory
    Callee key `⟨5,0,0,0⟩` at `1000`, account owner at `2000`, foreign owner `⟨9,..⟩` at `2100`,
    account key at `3000`, one writable meta at `4000`, lamports/dataLen at `5000`, and 165 data
    bytes at `6000` with `isNative = 1` (offset 109) and an all-zero (non-native) mint. -/

def mem0 : UInt64 → UInt8 := fun a =>
  if a == 1000 then 5 else if a == 2000 then 5 else if a == 2100 then 9
  else if a == 4000 then 0xB8 else if a == 4001 then 0x0B else if a == 4008 then 1
  else if a == 5008 then 165 else if a == 6109 then 1 else 0

def acct (ownerPtr : UInt64) : CpiAccountInfo :=
  { infoPtr := 7000, keyPtr := 3000, lamportsPtr := 5000, dataLen := 165, dataPtr := 6000,
    ownerPtr := ownerPtr, isSigner := false, isWritable := true }

def inv0 (ownerPtr : UInt64) : CpiInvocation :=
  { progKeyPtr := 1000, metasPtr := 4000, metasLen := 1, dataPtr := 0, dataLen := 0,
    infos := [acct ownerPtr], seedsPtr := 0, seedsLen := 0,
    callerSlotPrivileges := fun _ => some (false, true) }

def pid : Pubkey := ⟨7, 0, 0, 0⟩
def other : Pubkey := ⟨11, 0, 0, 0⟩

private theorem notSpl (p : UInt64) : ¬ isSplTokenV1Inv mem0 (inv0 p) := by
  intro h
  exact absurd h.1 (by decide : ¬ memReadU64 mem0 1000 = CPI.TOKEN_PROG_W0)

private theorem notSys (p : UInt64) : ¬ isSystemProgInv mem0 (inv0 p) :=
  (by decide : ¬ memIsZero32 mem0 1000 = true)

private theorem notSelf (p : UInt64) : ¬ isProgInv pid mem0 (inv0 p) := by
  intro h
  exact absurd h.1 (by decide : ¬ memReadU64 mem0 1000 = pid.w0)

private theorem assign_ok (k : Pubkey) :
    assignCpi k mem0 (inv0 2000) = (0, writeKey mem0 2000 k) := by
  have h1 : sysOrSpl mem0 (inv0 2000) = false := by decide
  have h2 : (cpiMetaAllowsWrite mem0 (inv0 2000) (acct 2000) &&
      memEq32 mem0 (acct 2000).ownerPtr (inv0 2000).progKeyPtr &&
      decide ((acct 2000).ownerPtr.toNat + 32 < 2 ^ 64)) = true := by decide
  unfold assignCpi
  rw [h1]
  change (if (cpiMetaAllowsWrite mem0 (inv0 2000) (acct 2000) &&
      memEq32 mem0 (acct 2000).ownerPtr (inv0 2000).progKeyPtr &&
      decide ((acct 2000).ownerPtr.toNat + 32 < 2 ^ 64)) = true
    then ((0 : UInt64), writeKey mem0 2000 k) else (1, mem0)) = _
  rw [ite_eq_left h2]

/-- The data is nonzero at CPI entry, yet the owner really does change. -/
example : memAllZero mem0 6000 165 = false ∧
    memReadPubkey (writeKey mem0 2000 other) 2000 = other ∧
    memReadPubkey mem0 2000 = ⟨5, 0, 0, 0⟩ := by decide

/-- **Separation**: the reassignment is rejected by `CpiPolicyAgave` ... -/
theorem assignCpi_not_cpiPolicyAgave : ¬ CpiPolicyAgave pid (assignCpi other) := by
  intro hp
  have hF := (hp.2 mem0 _ (inv0 2000) (notSpl _) (notSys _) (notSelf _) (assign_ok other)).1 2000
  have hOne : ∀ info ∈ (inv0 2000).infos, info = acct 2000 := fun _ h => List.mem_singleton.mp h
  have hBad : writeKey mem0 2000 other 2000 = mem0 2000 := by
    refine hF (fun i hi _ _ => ?_) (fun i hi _ => ?_) (fun i hi _ _ => ?_) (fun i hi _ _ hz => ?_)
    · rw [hOne i hi]
      unfold inSpanNat
      decide
    · rw [hOne i hi]
      unfold inSpan
      decide
    · rw [hOne i hi]
      unfold inSpan
      decide
    · rw [hOne i hi] at hz
      exact absurd hz (by decide : ¬ memAllZero mem0 6000 165 = true)
  exact absurd hBad (by decide)

/-- ... and accepted by `CpiPolicyAgaveFreeAssign`. -/
theorem assignCpi_accepted : CpiPolicyAgaveFreeAssign pid (assignCpi other) ∧
    SplNativeMintPolicy pid (assignCpi other) ∧
    assignCpi other mem0 (inv0 2000) = (0, writeKey mem0 2000 other) :=
  ⟨assignCpi_freeAssign _ _, assignCpi_splNativeMint _ _ (by decide), assign_ok _⟩

theorem default_accepted : CpiPolicyAgaveFreeAssign pid defaultCpiHandler ∧
    SplNativeMintPolicy pid defaultCpiHandler :=
  ⟨defaultCpiHandler_satisfies_cpiPolicyAgaveFreeAssign _,
   defaultCpiHandler_satisfies_splNativeMintPolicy _⟩

private theorem rogue_ok (target : CpiAccountInfo → UInt64) :
    rogueCpi target mem0 (inv0 2100) = (0, memWriteU64 mem0 (target (acct 2100)) 6) := by
  have h1 : sysOrSpl mem0 (inv0 2100) = false := by decide
  unfold rogueCpi
  rw [h1]
  rfl

private theorem rogue_rejected (target : CpiAccountInfo → UInt64) (x : UInt64)
    (hChanged : memWriteU64 mem0 (target (acct 2100)) 6 x ≠ mem0 x)
    (hLam : ¬ inSpan 5000 8 x) :
    ¬ CpiPolicyAgaveFreeAssign pid (rogueCpi target) := by
  intro hp
  have hF := (hp.2 mem0 _ (inv0 2100) (notSpl _) (notSys _) (notSelf _) (rogue_ok target)).1 x
  have hOne : ∀ info ∈ (inv0 2100).infos, info = acct 2100 := fun _ h => List.mem_singleton.mp h
  have hForeign : ¬ memEq32 mem0 (acct 2100).ownerPtr (inv0 2100).progKeyPtr = true := by decide
  refine hChanged (hF (fun i hi _ hO => ?_) (fun i hi _ => ?_) (fun i hi _ hO => ?_)
    (fun i hi _ hO => ?_))
  · rw [hOne i hi] at hO
    exact absurd hO hForeign
  · rw [hOne i hi]
    exact hLam
  · rw [hOne i hi] at hO
    exact absurd hO hForeign
  · rw [hOne i hi] at hO
    exact absurd hO hForeign

/-- A callee cannot change the owner of an account owned by a non-invoked program. -/
theorem foreign_owner_write_rejected :
    ¬ CpiPolicyAgaveFreeAssign pid (rogueCpi (·.ownerPtr)) :=
  rogue_rejected _ 2100 (by decide) (show ¬ (_ ∧ _) by decide)

/-- A callee cannot change the data of an account owned by a non-invoked program. -/
theorem foreign_data_write_rejected :
    ¬ CpiPolicyAgaveFreeAssign pid (rogueCpi (·.dataPtr)) :=
  rogue_rejected _ 6000 (by decide) (show ¬ (_ ∧ _) by decide)

/-- `SplNativeMintPolicy` is a real restriction: handing a forged "native" account with a
    non-native mint to SPL Token satisfies the frame policy but violates it. -/
theorem assignCpi_spl_forged_rejected :
    CpiPolicyAgaveFreeAssign pid (assignCpi splTokenProgId) ∧
    ¬ SplNativeMintPolicy pid (assignCpi splTokenProgId) := by
  refine ⟨assignCpi_freeAssign _ _, fun hp => ?_⟩
  have h := hp mem0 _ (inv0 2000) (notSpl _) (notSys _) (notSelf _) (assign_ok splTokenProgId)
    (acct 2000) List.mem_cons_self (by decide) (by decide) (by decide) (by decide) (by decide)
  exact absurd h (by decide)

/-- Reassigns to SPL Token only if the resulting account data names the native mint. -/
def nativeAssignCpi : VerifyCpiHandler := fun mem inv =>
  if sysOrSpl mem inv then defaultCpiHandler mem inv
  else
    match inv.infos with
    | [info0] =>
      if memReadPubkey (assignCpi splTokenProgId mem inv).2 info0.dataPtr = nativeMintPubkey then
        assignCpi splTokenProgId mem inv
      else (1, mem)
    | _ => (1, mem)

private theorem nativeAssignCpi_external {mem mem' : UInt64 → UInt8} {inv : CpiInvocation}
    (hNotSpl : ¬ isSplTokenV1Inv mem inv) (hNotSys : ¬ isSystemProgInv mem inv)
    (hOk : nativeAssignCpi mem inv = (0, mem')) :
    assignCpi splTokenProgId mem inv = (0, mem') ∧
      ∀ info ∈ inv.infos, memReadPubkey mem' info.dataPtr = nativeMintPubkey := by
  unfold nativeAssignCpi at hOk
  simp only [sysOrSpl_false hNotSpl hNotSys, Bool.false_eq_true, ↓reduceIte] at hOk
  cases hInfos : inv.infos with
  | nil =>
    rw [hInfos] at hOk
    cases hOk
  | cons info0 rest =>
    rw [hInfos] at hOk
    cases rest with
    | cons _ _ => cases hOk
    | nil =>
      dsimp only at hOk
      split at hOk
      · rename_i hMint
        refine ⟨hOk, fun info hIn => ?_⟩
        rw [List.mem_singleton.mp hIn]
        rw [hOk] at hMint
        exact hMint
      · cases hOk

theorem nativeAssignCpi_freeAssign (progId : Pubkey) :
    CpiPolicyAgaveFreeAssign progId nativeAssignCpi := by
  have hA := assignCpi_freeAssign progId splTokenProgId
  refine ⟨fun mem inv h => ?_, fun mem mem' inv hNotSpl hNotSys hNotSelf hOk =>
    hA.2 mem mem' inv hNotSpl hNotSys hNotSelf (nativeAssignCpi_external hNotSpl hNotSys hOk).1⟩
  unfold nativeAssignCpi
  simp only [sysOrSpl_true h, ↓reduceIte]

theorem nativeAssignCpi_splNativeMint (progId : Pubkey) :
    SplNativeMintPolicy progId nativeAssignCpi := by
  intro mem mem' inv hNotSpl hNotSys _ hOk info hIn _ _ _ _ _
  exact (nativeAssignCpi_external hNotSpl hNotSys hOk).2 info hIn

/-- `mem0` with a genuine native mint in the account data. -/
def memNative : UInt64 → UInt8 := writeKey mem0 6000 nativeMintPubkey

/-- **Positive native-mint witness**: a successful reassignment to SPL Token of a 165-byte account
    with nonzero `isNative` and the native mint, by a handler satisfying both policies. -/
theorem nativeAssignCpi_accepted :
    CpiPolicyAgaveFreeAssign pid nativeAssignCpi ∧
    SplNativeMintPolicy pid nativeAssignCpi ∧
    nativeAssignCpi memNative (inv0 2000) = (0, writeKey memNative 2000 splTokenProgId) ∧
    memReadPubkey (writeKey memNative 2000 splTokenProgId) 2000 = splTokenProgId ∧
    memReadU64 (writeKey memNative 2000 splTokenProgId) (5000 + 8) = SPL_TOKEN_SIZE ∧
    memReadU32 (writeKey memNative 2000 splTokenProgId) (6000 + SPL_TOKEN_IS_NATIVE_OFF) ≠ 0 ∧
    memReadPubkey (writeKey memNative 2000 splTokenProgId) 6000 = nativeMintPubkey := by
  have h1 : sysOrSpl memNative (inv0 2000) = false := by decide
  have h2 : (cpiMetaAllowsWrite memNative (inv0 2000) (acct 2000) &&
      memEq32 memNative (acct 2000).ownerPtr (inv0 2000).progKeyPtr &&
      decide ((acct 2000).ownerPtr.toNat + 32 < 2 ^ 64)) = true := by decide
  have hA : assignCpi splTokenProgId memNative (inv0 2000) =
      (0, writeKey memNative 2000 splTokenProgId) := by
    unfold assignCpi
    rw [h1]
    change (if (cpiMetaAllowsWrite memNative (inv0 2000) (acct 2000) &&
        memEq32 memNative (acct 2000).ownerPtr (inv0 2000).progKeyPtr &&
        decide ((acct 2000).ownerPtr.toNat + 32 < 2 ^ 64)) = true
      then ((0 : UInt64), writeKey memNative 2000 splTokenProgId) else (1, memNative)) = _
    rw [ite_eq_left h2]
  have hMint : memReadPubkey (writeKey memNative 2000 splTokenProgId) 6000 = nativeMintPubkey := by
    decide
  refine ⟨nativeAssignCpi_freeAssign _, nativeAssignCpi_splNativeMint _, ?_, by decide, by decide,
    by decide, hMint⟩
  unfold nativeAssignCpi
  rw [h1]
  change (if memReadPubkey (assignCpi splTokenProgId memNative (inv0 2000)).2 6000 = nativeMintPubkey
    then assignCpi splTokenProgId memNative (inv0 2000) else (1, memNative)) = _
  rw [hA]
  exact ite_eq_left hMint

end LeanSVM.Verify.ChainExtFreeAssignTest

#eval LeanSVM.Verify.Hygiene.auditCurrentModule "LeanSVM.Verify.ChainExtFreeAssignTest."
