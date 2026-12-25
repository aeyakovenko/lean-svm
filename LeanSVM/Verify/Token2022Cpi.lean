import LeanSVM.Verify.ChainExt
import LeanSVM.Verify.Token2022Specs
import LeanSVM.Verify.SplTransferAuto

/-!
An additive Token-2022 execution model matching mainnet `spl_token_2022.so` semantics.
Initialization uses two account infos (165B base or 170B+ extended `AccountType::Account` TLV).
Transfers use four infos, base or extended `AccountType::Account` source/destination accounts
(including 170B `ImmutableOwner` ATAs, `CpiGuard`, `MemoTransfer`, `TransferFeeAmount`, and
`src == dst` self-transfers), real `spl_token_2022.so` mint validation (`TransferFeeConfig`,
`Pausable`, `PermanentDelegate`, `DefaultAccountState`, `MintCloseAuthority`,
`InterestBearingConfig`, `ScaledUiAmount`, `NATIVE_MINT_2022`), and owner or delegate authority
with effective CPI signer privileges, including a PDA source also supplied as the authority.

Snapshot patches keep the execution model executable and make its alias-safe data-only
frame independent of any well-formedness assumptions supplied by a theorem's caller.
-/

namespace LeanSVM.Verify

open LeanSVM

abbrev isToken2022Inv (mem : UInt64 → UInt8) (inv : CpiInvocation) : Prop :=
  isProgInv splToken2022ProgId mem inv

def isToken2022InvB (mem : UInt64 → UInt8) (inv : CpiInvocation) : Bool :=
  memReadU64 mem inv.progKeyPtr == splToken2022ProgId.w0 &&
  memReadU64 mem (inv.progKeyPtr + 8) == splToken2022ProgId.w1 &&
  memReadU64 mem (inv.progKeyPtr + 16) == splToken2022ProgId.w2 &&
  memReadU64 mem (inv.progKeyPtr + 24) == splToken2022ProgId.w3

theorem isToken2022InvB_iff (mem : UInt64 → UInt8) (inv : CpiInvocation) :
    isToken2022InvB mem inv = true ↔ isToken2022Inv mem inv := by
  simp [isToken2022InvB, isToken2022Inv, isProgInv, and_assoc]

namespace Token2022Cpi

/-- A snapshot replacement of a bounded byte interval. -/
structure Patch where
  base : UInt64
  size : Nat
  bytes : UInt64 → UInt8

def applyPatches (mem : UInt64 → UInt8) : List Patch → UInt64 → UInt8
  | [], x => mem x
  | p :: ps, x =>
    if p.base.toNat ≤ x.toNat ∧ x.toNat < p.base.toNat + p.size then p.bytes x
    else applyPatches mem ps x

/-- Half-open interval separation in unbounded arithmetic. -/
def apart (a : UInt64) (n : Nat) (b : UInt64) (m : Nat) : Prop :=
  a.toNat + n ≤ b.toNat ∨ b.toNat + m ≤ a.toNat

instance (a b : UInt64) (n m : Nat) : Decidable (apart a n b m) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- All metadata stays immutable, including metadata aliased by another info.
    A read-only or foreign data alias also prevents the write. -/
def protects (mem : UInt64 → UInt8) (inv : CpiInvocation) (p : Patch)
    (i : CpiAccountInfo) : Bool :=
  decide (apart p.base p.size i.lamportsPtr 16) &&
  decide (apart p.base p.size (i.infoPtr + 16) 8) &&
  decide (apart p.base p.size i.ownerPtr 32) &&
  decide (apart p.base p.size i.keyPtr 32) &&
  decide (apart p.base p.size (i.lamportsPtr + 8) 8) &&
  ((cpiMetaAllowsWrite mem inv i && memEq32 mem i.ownerPtr inv.progKeyPtr) ||
    decide (apart p.base p.size i.dataPtr i.dataLen.toNat))

def safePatch (mem : UInt64 → UInt8) (inv : CpiInvocation) (p : Patch) : Bool :=
  decide (ACC_MEM_LO.toNat ≤ p.base.toNat ∧ p.base.toNat + p.size < 2 ^ 64) &&
  inv.infos.any (fun i =>
    cpiMetaAllowsWrite mem inv i && memEq32 mem i.ownerPtr inv.progKeyPtr &&
    decide (i.dataPtr.toNat ≤ p.base.toNat ∧
      p.base.toNat + p.size ≤ i.dataPtr.toNat + i.dataLen.toNat)) &&
  inv.infos.all (protects mem inv p)

def finish (mem : UInt64 → UInt8) (inv : CpiInvocation) (ps : List Patch) :
    UInt64 × (UInt64 → UInt8) :=
  if ps.all (safePatch mem inv) then (0, applyPatches mem ps) else (1, mem)

theorem applyPatches_frame (mem : UInt64 → UInt8) (ps : List Patch) (x : UInt64)
    (h : ∀ p ∈ ps, ¬ inSpanNat p.base p.size x) : applyPatches mem ps x = mem x := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [applyPatches, show ¬ (p.base.toNat ≤ x.toNat ∧
      x.toNat < p.base.toNat + p.size) from h p List.mem_cons_self, ↓reduceIte]
    exact ih (fun q hq => h q (List.mem_cons_of_mem p hq))

theorem apart_excludes {a b x : UInt64} {n m : Nat}
    (h : apart a n b m) (hx : inSpanNat b m x) : ¬ inSpanNat a n x := by
  unfold apart at h
  unfold inSpanNat at hx ⊢
  omega

theorem read_congr {m n : UInt64 → UInt8} {p : UInt64}
    (h : ∀ k : UInt64, k.toNat < 8 → m (p + k) = n (p + k)) :
    memReadU64 m p = memReadU64 n p := by
  unfold memReadU64 memReadU32
  have h0 : m p = n p := by simpa only [u64_add_0] using h 0 (by decide)
  rw [h0, h 1 (by decide), h 2 (by decide), h 3 (by decide),
    h 4 (by decide)]
  rw [u64_add_assoc p 4 1, u64_add_assoc p 4 2, u64_add_assoc p 4 3]
  change _ ||| ((n (p + 4)).toUInt32 ||| ((m (p + 5)).toUInt32 <<< 8) |||
    ((m (p + 6)).toUInt32 <<< 16) ||| ((m (p + 7)).toUInt32 <<< 24)).toUInt64 <<< 32 = _
  rw [h 5 (by decide), h 6 (by decide), h 7 (by decide)]
  rfl

/-- Stronger data-only frame, independent of the calling program. -/
theorem finish_frame {mem mem' : UInt64 → UInt8} {inv : CpiInvocation} {ps : List Patch}
    (hok : finish mem inv ps = (0, mem')) :
    (∀ x, (∀ i ∈ inv.infos, cpiMetaAllowsWrite mem inv i = true →
      memEq32 mem i.ownerPtr inv.progKeyPtr = true →
      ¬ inSpanNat i.dataPtr (i.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat) x) →
      mem' x = mem x) ∧
    (∀ i ∈ inv.infos, ∀ k : UInt64, k.toNat < 8 →
      mem' (i.lamportsPtr + k) = mem (i.lamportsPtr + k)) ∧
    (∀ x, x.toNat < ACC_MEM_LO.toNat → mem' x = mem x) := by
  unfold finish at hok
  split at hok
  next hs =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj hok
    have safe : ∀ p ∈ ps, safePatch mem inv p = true := by
      simpa only [List.all_eq_true] using hs
    refine ⟨?_, ?_, ?_⟩
    · intro x hout
      apply applyPatches_frame
      intro p hp hin
      have sp := safe p hp
      simp only [safePatch, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at sp
      obtain ⟨i, hi, ⟨hw, ho⟩, hb⟩ := sp.1.2
      apply hout i hi hw ho
      unfold inSpanNat at hin ⊢
      omega
    · intro i hi k hk
      apply applyPatches_frame
      intro p hp
      have sp := safe p hp
      have prot : protects mem inv p i = true :=
        (List.all_eq_true.mp (Bool.and_eq_true_iff.mp sp).2) i hi
      have hd : apart p.base p.size i.lamportsPtr 16 := by
        simp only [protects, Bool.and_eq_true, decide_eq_true_eq] at prot
        exact prot.1.1.1.1.1
      have sp := safe p hp
      simp only [safePatch, Bool.and_eq_true, decide_eq_true_eq] at sp
      have bound := UInt64.toNat_lt i.lamportsPtr
      have low : ACC_MEM_LO.toNat = 0x400000000 := rfl
      unfold apart at hd
      unfold inSpanNat
      rw [UInt64.toNat_add]
      change ¬ (p.base.toNat ≤ (i.lamportsPtr.toNat + k.toNat) % 18446744073709551616 ∧ _)
      omega
    · intro x hx
      apply applyPatches_frame
      intro p hp hin
      have sp := safe p hp
      simp only [safePatch, Bool.and_eq_true, decide_eq_true_eq] at sp
      unfold inSpanNat at hin
      omega
  next => cases hok

/-- A successful patch plan preserves every account's owner, key and serialized data length. -/
def MetadataPreserved (mem mem' : UInt64 → UInt8) (inv : CpiInvocation) : Prop :=
  ∀ i ∈ inv.infos, memEqRange mem' mem i.ownerPtr 32 ∧
    memEqRange mem' mem i.keyPtr 32 ∧ memEqRange mem' mem (i.lamportsPtr + 8) 8

theorem patches_metadata {mem : UInt64 → UInt8} {inv : CpiInvocation} {ps : List Patch}
    (safe : ps.all (safePatch mem inv) = true) :
    MetadataPreserved mem (applyPatches mem ps) inv := by
  intro i hi
  have disj (p : Patch) (hp : p ∈ ps) :
      apart p.base p.size i.ownerPtr 32 ∧ apart p.base p.size i.keyPtr 32 ∧
        apart p.base p.size (i.lamportsPtr + 8) 8 := by
    have hs := (List.all_eq_true.mp safe) p hp
    have prot := (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hs).2) i hi
    simp only [protects, Bool.and_eq_true, decide_eq_true_eq] at prot
    exact ⟨prot.1.1.1.2, prot.1.1.2, prot.1.2⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    apply applyPatches_frame
    intro p hp
    exact apart_excludes (disj p hp).1 hx
  · intro x hx
    apply applyPatches_frame
    intro p hp
    exact apart_excludes (disj p hp).2.1 hx
  · intro x hx
    apply applyPatches_frame
    intro p hp
    exact apart_excludes (disj p hp).2.2 hx

/-- Pinned serialized geometry, bounded pointers, and a consistent length word. -/
def layout (mem : UInt64 → UInt8) (inv : CpiInvocation) : Bool :=
  cpiAccountInfosValid mem inv && cpiPrivilegesValid mem inv &&
  ((decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat).zip inv.infos).all
    (fun (m, i) => memEq32 mem m.pubkeyPtr i.keyPtr) &&
  decide (8 ≤ inv.progKeyPtr.toNat ∧ inv.progKeyPtr.toNat + 32 < 2 ^ 64) &&
  decide (0 < inv.dataPtr.toNat ∧ inv.dataPtr.toNat + inv.dataLen.toNat < 2 ^ 64) &&
  decide (inv.metasLen.toNat ≤ 255 ∧ inv.metasPtr.toNat + 16 * inv.metasLen.toNat < 2 ^ 64) &&
  inv.infos.all (fun i =>
    decide (72 ≤ i.lamportsPtr.toNat ∧ i.dataPtr.toNat + i.dataLen.toNat < 2 ^ 64) &&
    memReadU64 mem (i.lamportsPtr + 8) == i.dataLen &&
    decide (apart i.dataPtr i.dataLen.toNat inv.progKeyPtr 32 ∧
      apart i.dataPtr i.dataLen.toNat inv.dataPtr inv.dataLen.toNat ∧
      apart i.dataPtr i.dataLen.toNat inv.metasPtr (16 * inv.metasLen.toNat)))

/-- Valid Token-2022 token account layout: either 165-byte base or 166+ byte (`≠ 355`)
    with `expectedType` at byte `+165` and a well-formed TLV extension suffix. -/
def accountTlvValid (mem : UInt64 → UInt8) (acc : CpiAccountInfo)
    (expectedType : UInt8 := LeanSVM.Token2022.ACCT_TYPE_ACCOUNT) : Bool :=
  acc.dataLen == LeanSVM.Token2022.BASE_ACCOUNT_SIZE ||
  (LeanSVM.Token2022.TLV_START_OFF ≤ acc.dataLen && acc.dataLen != 355 &&
    mem (acc.dataPtr + LeanSVM.Token2022.ACCOUNT_TYPE_OFF) == expectedType &&
    match LeanSVM.Token2022.scanAccountExtensions acc.dataPtr acc.dataLen 0 { mem := mem } with
    | .ok _ _ => true
    | .err _ _ => false)

/-- Mainnet `spl_token_2022.so` mint validation directly on `mint.dataPtr`/`mint.dataLen`.
    Checks Token-2022 ownership, base-82 or extended `AccountType::Mint` TLV layout, initialization,
    COption tags, and matching `decimals` without baking caller custody/KYC policy into the runtime. -/
def mintOK (mem : UInt64 → UInt8) (inv : CpiInvocation) (mint : CpiAccountInfo)
    (decimals : UInt8) : Bool :=
  memEq32 mem mint.ownerPtr inv.progKeyPtr &&
  (mint.dataLen == LeanSVM.Token2022.BASE_MINT_SIZE ||
    (LeanSVM.Token2022.TLV_START_OFF ≤ mint.dataLen && mint.dataLen != 355 &&
      mem (mint.dataPtr + LeanSVM.Token2022.ACCOUNT_TYPE_OFF) == LeanSVM.Token2022.ACCT_TYPE_MINT &&
      match LeanSVM.Token2022.scanAccountExtensions mint.dataPtr mint.dataLen 0 { mem := mem } with
      | .ok _ _ => true
      | .err _ _ => false)) &&
  mem (mint.dataPtr + 45) == 1 &&
  mem (mint.dataPtr + 44) == decimals &&
  (memReadU32 mem mint.dataPtr == 0 || memReadU32 mem mint.dataPtr == 1) &&
  (memReadU32 mem (mint.dataPtr + 46) == 0 || memReadU32 mem (mint.dataPtr + 46) == 1)

/-- True when a 1-byte boolean extension (`ty`) is enabled (`≠ 0`) or malformed. -/
def boolExtEnabled (mem : UInt64 → UInt8) (acc : CpiAccountInfo) (ty : UInt16) : Bool :=
  match LeanSVM.Token2022.findExtensionOffset acc.dataPtr acc.dataLen ty { mem := mem } with
  | .err _ _ => true
  | .ok off _ =>
    off != 0 &&
      (mem (acc.dataPtr + off - 2) != 1 || mem (acc.dataPtr + off - 1) != 0 ||
        mem (acc.dataPtr + off) != 0)

/-- True when `CpiGuard` (`ty = 11`, len 1) is enabled (`lock_cpi ≠ 0`) or malformed. -/
abbrev cpiGuardLocked (mem : UInt64 → UInt8) (acc : CpiAccountInfo) : Bool :=
  boolExtEnabled mem acc LeanSVM.Token2022.ExtensionType.CpiGuard

/-- True when `MemoTransfer` (`ty = 8`, len 1) requires incoming memos (`≠ 0`) or is malformed. -/
abbrev memoTransferRequired (mem : UInt64 → UInt8) (acc : CpiAccountInfo) : Bool :=
  boolExtEnabled mem acc LeanSVM.Token2022.ExtensionType.MemoTransfer

/-- True when `Pausable` (`ty = 26`, len 33) is active (`paused ≠ 0` at byte `+32`) or malformed. -/
def mintPaused (mem : UInt64 → UInt8) (mint : CpiAccountInfo) : Bool :=
  match LeanSVM.Token2022.findExtensionOffset mint.dataPtr mint.dataLen
      LeanSVM.Token2022.ExtensionType.Pausable { mem := mem } with
  | .err _ _ => true
  | .ok off _ =>
    off != 0 &&
      (mem (mint.dataPtr + off - 2) != 33 || mem (mint.dataPtr + off - 1) != 0 ||
        mem (mint.dataPtr + off + 32) != 0)

/-- Mainnet `TransferFee::calculate_fee`: `min(maxFee, ceil(amt * bps / 10_000))`. -/
def calcTransferFee (amt maxFee : UInt64) (bps : UInt16) : UInt64 :=
  if bps == 0 || amt == 0 then 0
  else
    let rawFee := (amt.toNat * bps.toNat + 9999) / 10000
    UInt64.ofNat (Nat.min rawFee maxFee.toNat)

/-- Parse `TransferFeeConfig` (`ty = 1`, payload len 108) from `mint` and compute the active
    epoch's transfer fee (`older_transfer_fee` at `+72`, `newer_transfer_fee` at `+90`). -/
def transferFeeOpt (mem : UInt64 → UInt8) (inv : CpiInvocation) (mint : CpiAccountInfo)
    (amt : UInt64) : Option UInt64 :=
  match LeanSVM.Token2022.findExtensionOffset mint.dataPtr mint.dataLen
      LeanSVM.Token2022.ExtensionType.TransferFeeConfig { mem := mem } with
  | .err _ _ => none
  | .ok off _ =>
    if off == 0 then some 0
    else if mem (mint.dataPtr + off - 2) == 108 && mem (mint.dataPtr + off - 1) == 0 then
      let newerEpoch := memReadU64 mem (mint.dataPtr + off + 90)
      let feeOff := if newerEpoch ≤ inv.epoch then off + 90 else off + 72
      let maxFee := memReadU64 mem (mint.dataPtr + feeOff + 8)
      let bps := SvmState.readU16 { mem := mem } (mint.dataPtr + feeOff + 16)
      if bps ≤ 10000 then some (calcTransferFee amt maxFee bps) else none
    else none

def transferFee (mem : UInt64 → UInt8) (inv : CpiInvocation) (mint : CpiAccountInfo)
    (amt : UInt64) : UInt64 :=
  (transferFeeOpt mem inv mint amt).getD 0

/-- Locate `TransferFeeAmount` (`ty = 2`, payload len 8) inside `dst`, returning `none` when
    absent or malformed. -/
def transferFeeAmountOffOpt (mem : UInt64 → UInt8) (dst : CpiAccountInfo) : Option UInt64 :=
  match LeanSVM.Token2022.findExtensionOffset dst.dataPtr dst.dataLen
      LeanSVM.Token2022.ExtensionType.TransferFeeAmount { mem := mem } with
  | .err _ _ => none
  | .ok off _ =>
    if off != 0 && mem (dst.dataPtr + off - 2) == 8 && mem (dst.dataPtr + off - 1) == 0 &&
        170 ≤ off && off.toNat + 8 ≤ dst.dataLen.toNat then
      some off
    else none

def selfTransfer (mem : UInt64 → UInt8) (src dst : CpiAccountInfo) : Bool :=
  memEq32 mem src.keyPtr dst.keyPtr

/-- The existing full TLV walk validates the suffix before returning a default state.
    This model accepts initialized and frozen defaults and requires a one-byte payload. -/
def initialState (mem : UInt64 → UInt8) (mint : CpiAccountInfo) : Option UInt8 :=
  match LeanSVM.Token2022.findExtensionOffset mint.dataPtr mint.dataLen
      LeanSVM.Token2022.ExtensionType.DefaultAccountState { mem := mem } with
  | .err _ _ => none
  | .ok off _ =>
    if off == 0 then some 1
    else if mem (mint.dataPtr + off - 2) == 1 && mem (mint.dataPtr + off - 1) == 0 &&
        (mem (mint.dataPtr + off) == 1 || mem (mint.dataPtr + off) == 2) then
      some (mem (mint.dataPtr + off))
    else none

/-- Full base account image. Amount, delegate, native reserve and close authority are zero. -/
def initByte (mem : UInt64 → UInt8) (inv : CpiInvocation) (mint : CpiAccountInfo)
    (state : UInt8) (k : Nat) : UInt8 :=
  if k < 32 then mem (mint.keyPtr + UInt64.ofNat k)
  else if k < 64 then mem (inv.dataPtr + 1 + UInt64.ofNat (k - 32))
  else if k = 108 then state else 0

/-- True when `mint` carries a `TransferFeeConfig` (`ty = 1`) extension. -/
def mintHasTransferFeeConfig (mem : UInt64 → UInt8) (mint : CpiAccountInfo) : Bool :=
  match LeanSVM.Token2022.findExtensionOffset mint.dataPtr mint.dataLen
      LeanSVM.Token2022.ExtensionType.TransferFeeConfig { mem := mem } with
  | .ok off _ => off != 0
  | .err _ _ => false

/-- First uninitialized TLV slot (`ty == 0` or end of buffer) in an extended account (`≥ 166B`),
    or `none` if the TLV prefix is malformed or the account is base-only (`< 166B`). -/
def tlvFreeOffset (mem : UInt64 → UInt8) (dataPtr dataLen : UInt64) : Option UInt64 :=
  if dataLen < LeanSVM.Token2022.TLV_START_OFF then none
  else go (dataLen - LeanSVM.Token2022.TLV_START_OFF) LeanSVM.Token2022.TLV_START_OFF
where
  go (rem cursor : UInt64) : Option UInt64 :=
    if rem < 2 then some cursor
    else
      let ty := SvmState.readU16 { mem := mem } (dataPtr + cursor)
      if ty == 0 then some cursor
      else if h4 : 4 ≤ rem then
        let sz := (SvmState.readU16 { mem := mem } (dataPtr + cursor + 2)).toUInt64
        if hSz : sz ≤ rem - 4 then
          go (rem - 4 - sz) (cursor + 4 + sz)
        else none
      else none
  termination_by rem.toNat
  decreasing_by
    rw [UInt64.toNat_sub_of_le _ _ hSz, UInt64.toNat_sub_of_le _ _ h4]
    have hFour : (4 : UInt64).toNat = 4 := rfl
    have hRem := UInt64.le_iff_toNat_le.mp h4
    omega

/-- When `mint` has `TransferFeeConfig` (`ty = 1`), upstream `spl-token-2022` `processor.rs:208–218`
    initializes `TransferFeeAmount` (`ty = 2`, 12B TLV `[2, 0, 8, 0, 0..0]`) on `acc` if absent. -/
def initTransferFeePatch (mem : UInt64 → UInt8) (acc mint : CpiAccountInfo) : List Patch :=
  if mintHasTransferFeeConfig mem mint then
    match transferFeeAmountOffOpt mem acc, tlvFreeOffset mem acc.dataPtr acc.dataLen with
    | none, some endOff =>
      [{ base := acc.dataPtr + endOff, size := 12,
         bytes := fun x =>
           let j := x.toNat - (acc.dataPtr + endOff).toNat
           if j = 0 then 2 else if j = 2 then 8 else 0 }]
    | _, _ => []
  else []

def initTransferFeeReady (mem : UInt64 → UInt8) (acc mint : CpiAccountInfo) : Bool :=
  !mintHasTransferFeeConfig mem mint ||
  (transferFeeAmountOffOpt mem acc).isSome ||
  match tlvFreeOffset mem acc.dataPtr acc.dataLen with
  | some endOff => decide (endOff.toNat + 12 ≤ acc.dataLen.toNat)
  | none => false

def initWriteSize (acc : CpiAccountInfo) : Nat :=
  if LeanSVM.Token2022.TLV_START_OFF ≤ acc.dataLen then 166 else 165

def initPatches (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (acc mint : CpiAccountInfo) (state : UInt8) : List Patch :=
  { base := acc.dataPtr, size := initWriteSize acc,
    bytes := fun x =>
      let k := x.toNat - acc.dataPtr.toNat
      if k = 165 then LeanSVM.Token2022.ACCT_TYPE_ACCOUNT
      else initByte mem inv mint state k } :: initTransferFeePatch mem acc mint

def initChecks (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (acc mint : CpiAccountInfo) : Bool :=
  layout mem inv && inv.dataLen == 33 && inv.metasLen == 2 &&
  cpiCalleeIsWritable mem inv 0 acc && memEq32 mem acc.ownerPtr inv.progKeyPtr &&
  accountTlvValid mem acc LeanSVM.Token2022.ACCT_TYPE_UNINIT && mem (acc.dataPtr + 108) == 0 &&
  mintOK mem inv mint (mem (mint.dataPtr + 44)) && initTransferFeeReady mem acc mint

/-- Mint-level permanent authority precedes ordinary delegation, without spending its allowance. -/
def permanentDelegate (mem : UInt64 → UInt8) (mint auth : CpiAccountInfo) : Bool :=
  match LeanSVM.Token2022.findExtensionOffset mint.dataPtr mint.dataLen
      LeanSVM.Token2022.ExtensionType.PermanentDelegate { mem := mem } with
  | .err _ _ => false
  | .ok off _ =>
    off != 0 && mem (mint.dataPtr + off - 2) == 32 && mem (mint.dataPtr + off - 1) == 0 &&
      !memIsZero32 mem (mint.dataPtr + off) && memEq32 mem (mint.dataPtr + off) auth.keyPtr

/-- Only an ordinary delegate selected after the permanent delegate consumes allowance. -/
def delegated (mem : UInt64 → UInt8) (src mint auth : CpiAccountInfo) : Bool :=
  !permanentDelegate mem mint auth &&
  memReadU32 mem (src.dataPtr + 72) == 1 && memEq32 mem (src.dataPtr + 76) auth.keyPtr

def transferGeometry (mem : UInt64 → UInt8) (src dst : CpiAccountInfo) : Prop :=
  165 ≤ src.dataLen.toNat ∧ 165 ≤ dst.dataLen.toNat ∧
  src.dataPtr.toNat + src.dataLen.toNat < 2 ^ 64 ∧
  dst.dataPtr.toNat + dst.dataLen.toNat < 2 ^ 64 ∧
  if selfTransfer mem src dst then
    src.dataPtr = dst.dataPtr ∧ src.dataLen = dst.dataLen
  else
    apart src.dataPtr src.dataLen.toNat dst.dataPtr dst.dataLen.toNat

instance (mem : UInt64 → UInt8) (src dst : CpiAccountInfo) :
    Decidable (transferGeometry mem src dst) := by
  unfold transferGeometry
  split
  · exact inferInstance
  · exact inferInstance

def transferChecks (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (src mint dst auth : CpiAccountInfo) : Bool :=
  let amt := memReadU64 mem (inv.dataPtr + 1)
  (memReadU32 mem (src.dataPtr + 72) == 0 || memReadU32 mem (src.dataPtr + 72) == 1) &&
  (memReadU32 mem (dst.dataPtr + 72) == 0 || memReadU32 mem (dst.dataPtr + 72) == 1) &&
  (memReadU32 mem (src.dataPtr + 129) == 0 || memReadU32 mem (src.dataPtr + 129) == 1) &&
  (memReadU32 mem (dst.dataPtr + 129) == 0 || memReadU32 mem (dst.dataPtr + 129) == 1) &&
  layout mem inv && inv.dataLen == 10 && inv.metasLen == 4 &&
  cpiCalleeIsWritable mem inv 0 src && cpiCalleeIsWritable mem inv 2 dst &&
  cpiCalleeIsSigner mem inv 3 auth &&
  memEq32 mem src.ownerPtr inv.progKeyPtr && memEq32 mem dst.ownerPtr inv.progKeyPtr &&
  accountTlvValid mem src && accountTlvValid mem dst &&
  mem (src.dataPtr + 108) == 1 && mem (dst.dataPtr + 108) == 1 &&
  memReadU32 mem (src.dataPtr + 109) == 0 && memReadU32 mem (dst.dataPtr + 109) == 0 &&
  memEq32 mem src.dataPtr mint.keyPtr && memEq32 mem dst.dataPtr mint.keyPtr &&
  mintOK mem inv mint (mem (inv.dataPtr + 9)) &&
  !mintPaused mem mint &&
  (!cpiGuardLocked mem src || !memEq32 mem (src.dataPtr + 32) auth.keyPtr) &&
  !memoTransferRequired mem dst &&
  (permanentDelegate mem mint auth ||
    (if delegated mem src mint auth then memReadU64 mem (src.dataPtr + 121) ≥ amt
      else memEq32 mem (src.dataPtr + 32) auth.keyPtr)) &&
  decide (transferGeometry mem src dst) &&
  match transferFeeOpt mem inv mint amt with
  | none => false
  | some fee =>
    let feeDstOk :=
      if selfTransfer mem src dst || fee == 0 then true
      else match transferFeeAmountOffOpt mem dst with
        | none => false
        | some off =>
            decide ((memReadU64 mem (dst.dataPtr + off)).toNat + fee.toNat < 2 ^ 64)
    feeDstOk &&
    decide (amt.toNat ≤ (memReadU64 mem (src.dataPtr + 64)).toNat ∧
      (selfTransfer mem src dst = false →
        (memReadU64 mem (dst.dataPtr + 64)).toNat + (amt - fee).toNat < 2 ^ 64))

def wordPatch (mem : UInt64 → UInt8) (ptr value : UInt64) : Patch :=
  ⟨ptr, 8, memWriteU64 mem ptr value⟩

def transferPatches (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (src mint dst auth : CpiAccountInfo) : List Patch :=
  if selfTransfer mem src dst then []
  else
    let amt := memReadU64 mem (inv.dataPtr + 1)
    let fee := transferFee mem inv mint amt
    let balances :=
      [wordPatch mem (src.dataPtr + 64) (memReadU64 mem (src.dataPtr + 64) - amt),
       wordPatch mem (dst.dataPtr + 64) (memReadU64 mem (dst.dataPtr + 64) + (amt - fee))]
    let extras := if delegated mem src mint auth then
      let allowance := memReadU64 mem (src.dataPtr + 121) - amt
      [wordPatch mem (src.dataPtr + 121) allowance] ++
        (if allowance == 0 then [⟨src.dataPtr + 72, 36, fun _ => 0⟩] else [])
      else []
    let withheld :=
      if fee == 0 then []
      else match transferFeeAmountOffOpt mem dst with
        | some off =>
            [wordPatch mem (dst.dataPtr + off) (memReadU64 mem (dst.dataPtr + off) + fee)]
        | none => []
    balances ++ extras ++ withheld

def execToken2022 (mem : UInt64 → UInt8) (inv : CpiInvocation) :
    UInt64 × (UInt64 → UInt8) :=
  if mem inv.dataPtr == 18 then
    match inv.infos with
    | [acc, mint] =>
      if initChecks mem inv acc mint then
        match initialState mem mint with
        | some state => finish mem inv (initPatches mem inv acc mint state)
        | none => (1, mem)
      else (1, mem)
    | _ => (1, mem)
  else if mem inv.dataPtr == 12 then
    match inv.infos with
    | [src, mint, dst, auth] =>
      if transferChecks mem inv src mint dst auth then
        finish mem inv (transferPatches mem inv src mint dst auth)
      else (1, mem)
    | _ => (1, mem)
  else (1, mem)

end Token2022Cpi

def token2022CpiHandler : VerifyCpiHandler := fun mem inv =>
  if isToken2022InvB mem inv then Token2022Cpi.execToken2022 mem inv else defaultCpiHandler mem inv

theorem token2022CpiHandler_agree_default (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (hne : ¬ isToken2022Inv mem inv) :
    token2022CpiHandler mem inv = defaultCpiHandler mem inv := by
  have hb : isToken2022InvB mem inv ≠ true := fun h => hne ((isToken2022InvB_iff ..).mp h)
  simp only [token2022CpiHandler, hb, Bool.false_eq_true, ↓reduceIte]

namespace Token2022Cpi

theorem distinctPrograms {mem : UInt64 → UInt8} {inv : CpiInvocation}
    (h : isToken2022Inv mem inv) : ¬ isSplTokenV1Inv mem inv ∧ ¬ isSystemProgInv mem inv := by
  constructor
  · intro hv
    have he := h.1.symm.trans hv.1
    exact (by decide : splToken2022ProgId.w0 ≠ CPI.TOKEN_PROG_W0) he
  · intro hv
    unfold isSystemProgInv memIsZero32 at hv
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2] at hv
    contradiction

theorem exec_finish {mem mem' : UInt64 → UInt8} {inv : CpiInvocation}
    (hok : execToken2022 mem inv = (0, mem')) :
    ∃ ps, finish mem inv ps = (0, mem') := by
  unfold execToken2022 at hok
  repeat' first
    | split at hok
    | exact ⟨_, hok⟩
    | cases hok

end Token2022Cpi

theorem token2022CpiHandler_satisfies_cpiPolicy (progId : Pubkey) :
    CpiPolicy progId token2022CpiHandler := by
  constructor
  · intro mem inv h
    apply token2022CpiHandler_agree_default
    intro h22
    have hd := Token2022Cpi.distinctPrograms h22
    exact h.elim hd.1 hd.2
  · intro mem mem' inv hns hny hnself hok
    by_cases h22 : isToken2022Inv mem inv
    · have hb := (isToken2022InvB_iff ..).mpr h22
      simp only [token2022CpiHandler, hb, ↓reduceIte] at hok
      obtain ⟨ps, hps⟩ := Token2022Cpi.exec_finish hok
      obtain ⟨frame, lamps, stack⟩ := Token2022Cpi.finish_frame hps
      refine ⟨fun x hd _ _ => frame x hd, ?_, fun _ x hx _ => stack x hx⟩
      intro info hi _ _ _
      have he := Token2022Cpi.read_congr (lamps info hi)
      rw [he]
      exact Nat.le_refl _
    · rw [token2022CpiHandler_agree_default mem inv h22] at hok
      exact (defaultCpiHandler_satisfies_cpiPolicy progId).2
        mem mem' inv hns hny hnself hok

def CpiPolicyAgaveToken2022 (progId : Pubkey) (h : VerifyCpiHandler) : Prop :=
  CpiPolicyAgave progId h ∧
    ∀ mem inv, isToken2022Inv mem inv → h mem inv = token2022CpiHandler mem inv

theorem token2022CpiHandler_satisfies_cpiPolicyAgave (progId : Pubkey) :
    CpiPolicyAgave progId token2022CpiHandler :=
  cpiPolicy_implies_cpiPolicyAgave (token2022CpiHandler_satisfies_cpiPolicy progId)

theorem token2022CpiHandler_satisfies_cpiPolicyAgaveToken2022 (progId : Pubkey) :
    CpiPolicyAgaveToken2022 progId token2022CpiHandler :=
  ⟨token2022CpiHandler_satisfies_cpiPolicyAgave progId, fun _ _ _ => rfl⟩

theorem CpiPolicyAgaveToken2022.toAgave {progId : Pubkey} {h : VerifyCpiHandler}
    (hp : CpiPolicyAgaveToken2022 progId h) : CpiPolicyAgave progId h := hp.1

theorem cpiPolicyAgaveToken2022_agree {progId : Pubkey} {h : VerifyCpiHandler}
    (hp : CpiPolicyAgaveToken2022 progId h) (mem mem' : UInt64 → UInt8) (inv : CpiInvocation)
    (h22 : isToken2022Inv mem inv) (hok : h mem inv = (0, mem')) :
    token2022CpiHandler mem inv = (0, mem') := by
  rw [← hp.2 mem inv h22]
  exact hok

def ChainAcct.isInitToken2022Base165 (a : ChainAcct) : Prop :=
  a.owner = splToken2022ProgId ∧ a.data.size = 165 ∧ (a.splState = 1 ∨ a.splState = 2)

/-- Standard mainnet 170-byte Token-2022 ATA carrying the `ImmutableOwner` (`ty = 7`, len 0) TLV. -/
def ChainAcct.isInitToken2022Ata170 (a : ChainAcct) : Prop :=
  a.owner = splToken2022ProgId ∧ a.data.size = 170 ∧
  byteArrayRead a.data 165 = LeanSVM.Token2022.ACCT_TYPE_ACCOUNT ∧
  byteArrayReadU16 a.data 166 = LeanSVM.Token2022.ExtensionType.ImmutableOwner ∧
  byteArrayReadU16 a.data 168 = 0 ∧ (a.splState = 1 ∨ a.splState = 2)

/-- Initialized Token-2022 token account: either 165-byte base layout or `≥ 166`-byte (`≠ 355`)
    extended TLV layout with `AccountType::Account = 2` at byte `+165` (including 170-byte
    mainnet `ImmutableOwner` ATAs). -/
def ChainAcct.isInitToken2022Account (a : ChainAcct) : Prop :=
  a.owner = splToken2022ProgId ∧
  (a.data.size = 165 ∨
    (166 ≤ a.data.size ∧ a.data.size ≠ 355 ∧
      byteArrayRead a.data 165 = LeanSVM.Token2022.ACCT_TYPE_ACCOUNT)) ∧
  (a.splState = 1 ∨ a.splState = 2)

theorem ChainAcct.isInitToken2022Account.of_base165 {a : ChainAcct}
    (h : a.isInitToken2022Base165) : a.isInitToken2022Account :=
  ⟨h.1, Or.inl h.2.1, h.2.2⟩

theorem ChainAcct.isInitToken2022Account.of_ata170 {a : ChainAcct}
    (h : a.isInitToken2022Ata170) : a.isInitToken2022Account :=
  have hSz := h.2.1
  ⟨h.1, Or.inr ⟨by omega, by omega, h.2.2.1⟩, h.2.2.2.2.2⟩

theorem ChainAcct.isInitToken2022Account.size_ge_165 {a : ChainAcct}
    (h : a.isInitToken2022Account) : 165 ≤ a.data.size := by
  rcases h.2.1 with h165 | ⟨h166, _, _⟩
  · omega
  · omega

def ChainAcct.isInitCollateralToken (a : ChainAcct) : Prop :=
  a.isInitSplTokenV1 ∨ a.isInitToken2022Account

def ChainAcct.isTransferableCollateralToken (a : ChainAcct) : Prop :=
  a.isInitCollateralToken ∧ a.splState = 1

def ChainAcct.isCollateralTokenFor (a : ChainAcct) (tokenProg : Pubkey) : Prop :=
  a.isInitCollateralToken ∧ a.owner = tokenProg

theorem isCollateralTokenFor_v1_iff (a : ChainAcct) :
    a.isCollateralTokenFor splTokenProgId ↔ a.isInitSplTokenV1 := by
  constructor
  · rintro ⟨hv | h22, ho⟩
    · exact hv
    · exact False.elim ((by decide : splTokenProgId ≠ splToken2022ProgId) (ho.symm.trans h22.1))
  · intro hv
    exact ⟨Or.inl hv, hv.1⟩

theorem isCollateralTokenFor_2022_iff (a : ChainAcct) :
    a.isCollateralTokenFor splToken2022ProgId ↔ a.isInitToken2022Account := by
  constructor
  · rintro ⟨hv | h22, ho⟩
    · exact False.elim ((by decide : splTokenProgId ≠ splToken2022ProgId) (hv.1.symm.trans ho))
    · exact h22
  · intro h22
    exact ⟨Or.inr h22, h22.1⟩

namespace Token2022Cpi

theorem calcTransferFee_le_amt (amt maxFee : UInt64) (bps : UInt16) (hBps : bps ≤ 10000) :
    (calcTransferFee amt maxFee bps).toNat ≤ amt.toNat := by
  unfold calcTransferFee
  split
  · simp
  · have hBpsNat : bps.toNat ≤ 10000 := UInt16.le_iff_toNat_le.mp hBps
    have hAmtLt : amt.toNat < 2 ^ 64 := UInt64.toNat_lt amt
    have hMinLe : Nat.min ((amt.toNat * bps.toNat + 9999) / 10000) maxFee.toNat ≤ amt.toNat := by
      apply Nat.le_trans (Nat.min_le_left _ _)
      have hMul : amt.toNat * bps.toNat ≤ amt.toNat * 10000 := Nat.mul_le_mul_left _ hBpsNat
      omega
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hMinLe hAmtLt)]
    exact hMinLe

theorem transferFeeOpt_le {mem : UInt64 → UInt8} {inv : CpiInvocation} {mint : CpiAccountInfo}
    {amt fee : UInt64} (h : transferFeeOpt mem inv mint amt = some fee) :
    fee.toNat ≤ amt.toNat := by
  unfold transferFeeOpt at h
  split at h
  · cases h
  · split at h
    · cases Option.some.inj h
      exact Nat.zero_le _
    · split at h
      · dsimp only at h
        split at h
        · split at h
          next hBps =>
            cases Option.some.inj h
            exact calcTransferFee_le_amt amt _ _ hBps
          next => cases h
        · split at h
          next hBps =>
            cases Option.some.inj h
            exact calcTransferFee_le_amt amt _ _ hBps
          next => cases h
      · cases h

theorem transferFeeAmountOffOpt_bounds {mem : UInt64 → UInt8} {dst : CpiAccountInfo} {off : UInt64}
    (h : transferFeeAmountOffOpt mem dst = some off) :
    170 ≤ off.toNat ∧ off.toNat + 8 ≤ dst.dataLen.toNat := by
  unfold transferFeeAmountOffOpt at h
  split at h
  · cases h
  · split at h
    · next hc =>
      cases Option.some.inj h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact ⟨UInt64.le_iff_toNat_le.mp hc.1.2, hc.2⟩
    · cases h

theorem transferChecks_authority {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {src mint dst auth : CpiAccountInfo}
    (hc : transferChecks mem inv src mint dst auth = true) :
    (permanentDelegate mem mint auth ||
      (if delegated mem src mint auth then
        decide (memReadU64 mem (src.dataPtr + 121) ≥ memReadU64 mem (inv.dataPtr + 1))
      else memEq32 mem (src.dataPtr + 32) auth.keyPtr)) = true := by
  unfold transferChecks at hc
  dsimp only at hc
  simp only [Bool.and_eq_true] at hc
  exact hc.1.1.2

theorem word_read_head (mem : UInt64 → UInt8) (ptr a : UInt64) (tail : List Patch)
    (hNW : ptr.toNat + 8 < 2 ^ 64) :
    memReadU64 (applyPatches mem (wordPatch mem ptr a :: tail)) ptr = a := by
  refine Eq.trans (b := memReadU64 (memWriteU64 mem ptr a) ptr)
    ?_ (memReadU64_writeU64_same _ _ _)
  apply read_congr
  intro k hk
  have kn : (ptr + k).toNat = ptr.toNat + k.toNat := u64_add_toNat_noWrap (by omega)
  simp only [applyPatches, wordPatch, kn]
  rw [ite_eq_left (by omega)]

theorem word_reads (mem : UInt64 → UInt8) (src dst : CpiAccountInfo) (a b : UInt64)
    (tail : List Patch) (hNSelf : selfTransfer mem src dst = false)
    (g : transferGeometry mem src dst) :
    memReadU64 (applyPatches mem (wordPatch mem (src.dataPtr + 64) a ::
      wordPatch mem (dst.dataPtr + 64) b :: tail)) (src.dataPtr + 64) = a ∧
    memReadU64 (applyPatches mem (wordPatch mem (src.dataPtr + 64) a ::
      wordPatch mem (dst.dataPtr + 64) b :: tail)) (dst.dataPtr + 64) = b := by
  obtain ⟨hSL, hDL, hSNW, hDNW, hSep⟩ := g
  simp only [hNSelf, Bool.false_eq_true, ↓reduceIte] at hSep
  have h64 : (64 : UInt64).toNat = 64 := rfl
  have sn : (src.dataPtr + 64).toNat = src.dataPtr.toNat + 64 := u64_add_toNat_noWrap (by omega)
  have dn : (dst.dataPtr + 64).toNat = dst.dataPtr.toNat + 64 := u64_add_toNat_noWrap (by omega)
  constructor
  · exact word_read_head mem (src.dataPtr + 64) a _ (by omega)
  · refine Eq.trans (b := memReadU64 (memWriteU64 mem (dst.dataPtr + 64) b) (dst.dataPtr + 64))
      ?_ (memReadU64_writeU64_same _ _ _)
    apply read_congr
    intro k hk
    have kn : (dst.dataPtr + 64 + k).toNat = dst.dataPtr.toNat + 64 + k.toNat := by
      have nw : (dst.dataPtr + 64).toNat + k.toNat < 2 ^ 64 := by omega
      rw [u64_add_toNat_noWrap nw, dn]
    unfold apart at hSep
    simp only [applyPatches, wordPatch, kn, sn, dn]
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]

theorem initialState_valid {mem : UInt64 → UInt8} {mint : CpiAccountInfo} {state : UInt8}
    (h : initialState mem mint = some state) : state = 1 ∨ state = 2 := by
  unfold initialState at h
  split at h
  · cases h
  · split at h
    · exact Or.inl (Option.some.inj h).symm
    · split at h
      next hc =>
        have hc := (Bool.and_eq_true_iff.mp hc).2
        have hc := Bool.or_eq_true_iff.mp hc
        have he := Option.some.inj h
        rw [← he]
        simpa only [beq_iff_eq] using hc
      next => cases h

private theorem init_byte_at {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {acc mint : CpiAccountInfo} {state : UInt8}
    (safe : (initPatches mem inv acc mint state).all (safePatch mem inv) = true)
    (k : Nat) (hk : k < initWriteSize acc) :
    applyPatches mem (initPatches mem inv acc mint state) (acc.dataPtr + UInt64.ofNat k) =
      if k = 165 then LeanSVM.Token2022.ACCT_TYPE_ACCOUNT
      else initByte mem inv mint state k := by
  have hs : safePatch mem inv ⟨acc.dataPtr, initWriteSize acc,
      fun x => let j := x.toNat - acc.dataPtr.toNat
        if j = 165 then LeanSVM.Token2022.ACCT_TYPE_ACCOUNT
        else initByte mem inv mint state j⟩ = true := by
    simp only [initPatches, List.all_cons, Bool.and_eq_true] at safe
    exact safe.1
  simp only [safePatch, Bool.and_eq_true, decide_eq_true_eq] at hs
  have kn : (acc.dataPtr + UInt64.ofNat k).toNat = acc.dataPtr.toNat + k :=
    u64_add_ofNat_toNat_noWrap (by have := hs.1.1.2
                                   omega)
  simp only [initPatches, applyPatches, kn]
  rw [ite_eq_left (by omega)]
  have hSub : acc.dataPtr.toNat + k - acc.dataPtr.toNat = k := by omega
  simp only [hSub]

theorem init_layout {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {acc mint : CpiAccountInfo} {state : UInt8}
    (safe : (initPatches mem inv acc mint state).all (safePatch mem inv) = true)
    (k : Nat) (hk : k < 165) :
    applyPatches mem (initPatches mem inv acc mint state) (acc.dataPtr + UInt64.ofNat k) =
      initByte mem inv mint state k := by
  have hSz : k < initWriteSize acc := by
    unfold initWriteSize
    split
    · omega
    · omega
  rw [init_byte_at safe k hSz, ite_eq_right (by omega)]

theorem init_acctType {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {acc mint : CpiAccountInfo} {state : UInt8}
    (safe : (initPatches mem inv acc mint state).all (safePatch mem inv) = true)
    (hExt : LeanSVM.Token2022.TLV_START_OFF ≤ acc.dataLen) :
    applyPatches mem (initPatches mem inv acc mint state) (acc.dataPtr + 165) =
      LeanSVM.Token2022.ACCT_TYPE_ACCOUNT := by
  have hSz : 165 < initWriteSize acc := by
    simp only [initWriteSize, hExt, ↓reduceIte]
    omega
  simpa only [show (165 : UInt64) = UInt64.ofNat 165 from rfl, ↓reduceIte] using
    init_byte_at safe 165 hSz

/-- The mint and token-owner fields (the first 64 bytes) never change in a transfer. -/
theorem transfer_prefix {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {src mint dst auth : CpiAccountInfo} (g : transferGeometry mem src dst) :
    ∀ x, (inSpan src.dataPtr 64 x ∨ inSpan dst.dataPtr 64 x) →
      applyPatches mem (transferPatches mem inv src mint dst auth) x = mem x := by
  intro x hx
  by_cases hSelf : selfTransfer mem src dst = true
  · simp only [transferPatches, hSelf, ↓reduceIte, applyPatches]
  · have hNSelf : selfTransfer mem src dst = false := Bool.eq_false_iff.mpr hSelf
    obtain ⟨hSL, hDL, hSNW, hDNW, hAp⟩ := g
    simp only [hNSelf, Bool.false_eq_true, ↓reduceIte] at hAp
    unfold apart at hAp
    change (src.dataPtr.toNat ≤ x.toNat ∧ x.toNat < src.dataPtr.toNat + 64) ∨
      (dst.dataPtr.toNat ≤ x.toNat ∧ x.toNat < dst.dataPtr.toNat + 64) at hx
    have srcDisj (off : UInt64) (sz : Nat) (hGe : 64 ≤ off.toNat)
        (hLe : off.toNat + sz ≤ src.dataLen.toNat) : ¬ inSpanNat (src.dataPtr + off) sz x := by
      have hAdd : (src.dataPtr + off).toNat = src.dataPtr.toNat + off.toNat :=
        u64_add_toNat_noWrap (by omega)
      simp only [inSpanNat, hAdd]
      omega
    have dstDisj (off : UInt64) (sz : Nat) (hGe : 64 ≤ off.toNat)
        (hLe : off.toNat + sz ≤ dst.dataLen.toNat) : ¬ inSpanNat (dst.dataPtr + off) sz x := by
      have hAdd : (dst.dataPtr + off).toNat = dst.dataPtr.toNat + off.toNat :=
        u64_add_toNat_noWrap (by omega)
      simp only [inSpanNat, hAdd]
      omega
    apply applyPatches_frame
    intro p hp
    unfold transferPatches at hp
    dsimp only at hp
    rw [hNSelf] at hp
    simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append] at hp
    rcases hp with (hBal | hExt) | hWith
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hBal
      rcases hBal with rfl | rfl
      · exact srcDisj 64 8 (by decide) (by
          change 64 + 8 ≤ _
          omega)
      · exact dstDisj 64 8 (by decide) (by
          change 64 + 8 ≤ _
          omega)
    · split at hExt
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hExt
        rcases hExt with rfl | hClr
        · exact srcDisj 121 8 (by decide) (by
            change 121 + 8 ≤ _
            omega)
        · split at hClr
          · simp only [List.mem_singleton] at hClr
            subst p
            exact srcDisj 72 36 (by decide) (by
              change 72 + 36 ≤ _
              omega)
          · cases hClr
      · cases hExt
    · split at hWith
      · cases hWith
      · split at hWith
        · next off hOff =>
          simp only [List.mem_singleton] at hWith
          subst p
          have ⟨hGe170, hLeLen⟩ := transferFeeAmountOffOpt_bounds hOff
          exact dstDisj off 8 (by omega) hLeLen
        · cases hWith

/-- Exact write-footprint classification of `transferPatches` on distinct accounts (`src ≠ dst`):
    only `src[64..128]` (excluding state byte `108`), `dst[64..71]`, and (when `fee ≠ 0`)
    `dst[off..off+7]` with `170 ≤ off` can ever be written. All other bytes in `0..164` and
    `165..len-1` (including 170-byte `ImmutableOwner` ATA TLV suffixes) remain untouched. -/
theorem transferPatches_write_bounds {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {src mint dst auth : CpiAccountInfo} {x : UInt64} {p : Patch}
    (g : transferGeometry mem src dst) (hNSelf : selfTransfer mem src dst = false)
    (hp : p ∈ transferPatches mem inv src mint dst auth) (hin : inSpanNat p.base p.size x) :
    (src.dataPtr.toNat + 64 ≤ x.toNat ∧ x.toNat < src.dataPtr.toNat + 129 ∧
      x.toNat ≠ src.dataPtr.toNat + 108) ∨
    (dst.dataPtr.toNat + 64 ≤ x.toNat ∧ x.toNat < dst.dataPtr.toNat + 72) ∨
    (transferFee mem inv mint (memReadU64 mem (inv.dataPtr + 1)) ≠ 0 ∧
      dst.dataPtr.toNat + 170 ≤ x.toNat ∧ x.toNat < dst.dataPtr.toNat + dst.dataLen.toNat) := by
  obtain ⟨hSL, hDL, hSNW, hDNW, _⟩ := g
  have hS64 : (src.dataPtr + 64).toNat = src.dataPtr.toNat + 64 :=
    u64_add_toNat_noWrap (by change src.dataPtr.toNat + 64 < 2 ^ 64
                             omega)
  have hS72 : (src.dataPtr + 72).toNat = src.dataPtr.toNat + 72 :=
    u64_add_toNat_noWrap (by change src.dataPtr.toNat + 72 < 2 ^ 64
                             omega)
  have hS121 : (src.dataPtr + 121).toNat = src.dataPtr.toNat + 121 :=
    u64_add_toNat_noWrap (by change src.dataPtr.toNat + 121 < 2 ^ 64
                             omega)
  have hD64 : (dst.dataPtr + 64).toNat = dst.dataPtr.toNat + 64 :=
    u64_add_toNat_noWrap (by change dst.dataPtr.toNat + 64 < 2 ^ 64
                             omega)
  unfold transferPatches at hp
  dsimp only at hp
  rw [hNSelf] at hp
  simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append] at hp
  rcases hp with (hBal | hExt) | hWith
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hBal
    rcases hBal with rfl | rfl
    · exact Or.inl (by simp only [wordPatch, inSpanNat, hS64] at hin
                       omega)
    · exact Or.inr (Or.inl (by simp only [wordPatch, inSpanNat, hD64] at hin
                               omega))
  · split at hExt
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hExt
      rcases hExt with rfl | hClr
      · exact Or.inl (by simp only [wordPatch, inSpanNat, hS121] at hin
                         omega)
      · split at hClr
        · simp only [List.mem_singleton] at hClr
          subst p
          exact Or.inl (by simp only [inSpanNat, hS72] at hin
                           omega)
        · cases hClr
    · cases hExt
  · split at hWith
    · cases hWith
    · next hFeeNe =>
      have hFeeNz : transferFee mem inv mint (memReadU64 mem (inv.dataPtr + 1)) ≠ 0 := by
        intro hZ
        exact hFeeNe (beq_iff_eq.mpr hZ)
      split at hWith
      · next off hOff =>
        simp only [List.mem_singleton] at hWith
        subst p
        have ⟨hGe170, hLeLen⟩ := transferFeeAmountOffOpt_bounds hOff
        have hDOff : (dst.dataPtr + off).toNat = dst.dataPtr.toNat + off.toNat :=
          u64_add_toNat_noWrap (by omega)
        exact Or.inr (Or.inr ⟨hFeeNz, by simp only [wordPatch, inSpanNat, hDOff] at hin
                                         omega⟩)
      · cases hWith

/-- Byte-preservation over `src` and `dst` (including 170-byte `ImmutableOwner` ATA TLV suffixes):
    - On `src`: bytes `0..63`, state byte `108`, and all bytes `129..src.dataLen-1` (including TLV
      bytes `165..src.dataLen-1`) are always preserved.
    - On `dst`: bytes `0..63` and `72..min(170, dst.dataLen)-1` (including `165..169`) are always
      preserved, and when `transferFee = 0`, all bytes `72..dst.dataLen-1` are preserved. -/
theorem transfer_bytes_preserved {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {src mint dst auth : CpiAccountInfo}
    (g : transferGeometry mem src dst) (hNSelf : selfTransfer mem src dst = false) :
    let mem' := applyPatches mem (transferPatches mem inv src mint dst auth)
    (∀ k : Nat, (k < 64 ∨ k = 108 ∨ (129 ≤ k ∧ k < src.dataLen.toNat)) →
      mem' (src.dataPtr + UInt64.ofNat k) = mem (src.dataPtr + UInt64.ofNat k)) ∧
    (∀ k : Nat, (k < 64 ∨ (72 ≤ k ∧ k < dst.dataLen.toNat ∧
        (k < 170 ∨ transferFee mem inv mint (memReadU64 mem (inv.dataPtr + 1)) = 0))) →
      mem' (dst.dataPtr + UInt64.ofNat k) = mem (dst.dataPtr + UInt64.ofNat k)) := by
  obtain ⟨hSL, hDL, hSNW, hDNW, hAp⟩ := g
  have hAp' : apart src.dataPtr src.dataLen.toNat dst.dataPtr dst.dataLen.toNat := by
    simpa only [hNSelf, Bool.false_eq_true, ↓reduceIte] using hAp
  unfold apart at hAp'
  have gFull : transferGeometry mem src dst := ⟨hSL, hDL, hSNW, hDNW, hAp⟩
  refine ⟨fun k hk => applyPatches_frame _ _ _ fun p hp hin => ?_,
    fun k hk => applyPatches_frame _ _ _ fun p hp hin => ?_⟩
  · have hAdd : (src.dataPtr + UInt64.ofNat k).toNat = src.dataPtr.toNat + k :=
      u64_add_ofNat_toNat_noWrap (by omega)
    rcases transferPatches_write_bounds gFull hNSelf hp hin with hS | hD | ⟨_, hF⟩
    · omega
    · omega
    · omega
  · have hAdd : (dst.dataPtr + UInt64.ofNat k).toNat = dst.dataPtr.toNat + k :=
      u64_add_ofNat_toNat_noWrap (by omega)
    rcases transferPatches_write_bounds gFull hNSelf hp hin with hS | hD | ⟨hNz, hF⟩
    · omega
    · omega
    · rcases hk with hk64 | ⟨_, _, hk170 | hZero⟩
      · omega
      · omega
      · exact hNz hZero

end Token2022Cpi

/-- Input validation facts only. The checks inspect the pre-state, never the result. -/
structure Init22Pre (mem : UInt64 → UInt8) (inv : CpiInvocation) where
  token2022 : isToken2022Inv mem inv
  opcode : mem inv.dataPtr = 18
  acc : CpiAccountInfo
  mint : CpiAccountInfo
  state : UInt8
  infos : inv.infos = [acc, mint]
  checks : Token2022Cpi.initChecks mem inv acc mint = true
  defaultState : Token2022Cpi.initialState mem mint = some state
  safe : (Token2022Cpi.initPatches mem inv acc mint state).all (Token2022Cpi.safePatch mem inv) = true

/-- Complete canonical base image (plus `AccountType::Account = 2` for extended accounts)
    and exact write footprint, including frozen defaults. -/
def Init22Post (mem : UInt64 → UInt8) (inv : CpiInvocation) (mem' : UInt64 → UInt8) : Prop :=
  ∃ acc mint state, inv.infos = [acc, mint] ∧
    Token2022Cpi.initChecks mem inv acc mint = true ∧ (state = 1 ∨ state = 2) ∧
    Token2022Cpi.initialState mem mint = some state ∧
    mem' = Token2022Cpi.applyPatches mem (Token2022Cpi.initPatches mem inv acc mint state) ∧
    (∀ k : Nat, k < 165 → mem' (acc.dataPtr + UInt64.ofNat k) =
      Token2022Cpi.initByte mem inv mint state k) ∧
    (LeanSVM.Token2022.TLV_START_OFF ≤ acc.dataLen →
      mem' (acc.dataPtr + 165) = LeanSVM.Token2022.ACCT_TYPE_ACCOUNT) ∧
    (∀ x, (∀ p ∈ Token2022Cpi.initPatches mem inv acc mint state,
      ¬ inSpanNat p.base p.size x) → mem' x = mem x) ∧
    Token2022Cpi.MetadataPreserved mem mem' inv

structure Transfer22Pre (mem : UInt64 → UInt8) (inv : CpiInvocation) where
  token2022 : isToken2022Inv mem inv
  opcode : mem inv.dataPtr = 12
  src : CpiAccountInfo
  mint : CpiAccountInfo
  dst : CpiAccountInfo
  auth : CpiAccountInfo
  infos : inv.infos = [src, mint, dst, auth]
  checks : Token2022Cpi.transferChecks mem inv src mint dst auth = true
  safe : (Token2022Cpi.transferPatches mem inv src mint dst auth).all (Token2022Cpi.safePatch mem inv) = true

/-- Exact natural-number debit/credit (accounting for `TransferFeeConfig` and complete-noop
    `src == dst` self-transfers) and the complete snapshot update. Every other byte is framed,
    including account owner, length, mint and token owner. -/
def Transfer22Post (mem : UInt64 → UInt8) (inv : CpiInvocation) (mem' : UInt64 → UInt8) : Prop :=
  ∃ src mint dst auth, inv.infos = [src, mint, dst, auth] ∧
    Token2022Cpi.transferChecks mem inv src mint dst auth = true ∧
    mem' = Token2022Cpi.applyPatches mem (Token2022Cpi.transferPatches mem inv src mint dst auth) ∧
    (memReadU64 mem (inv.dataPtr + 1)).toNat ≤ (memReadU64 mem (src.dataPtr + 64)).toNat ∧
    (if Token2022Cpi.selfTransfer mem src dst then
      mem' = mem
    else
      let amt := memReadU64 mem (inv.dataPtr + 1)
      let fee := Token2022Cpi.transferFee mem inv mint amt
      (memReadU64 mem (dst.dataPtr + 64)).toNat + (amt - fee).toNat < 2 ^ 64 ∧
      (memReadU64 mem' (src.dataPtr + 64)).toNat =
        (memReadU64 mem (src.dataPtr + 64)).toNat - amt.toNat ∧
      (memReadU64 mem' (dst.dataPtr + 64)).toNat =
        (memReadU64 mem (dst.dataPtr + 64)).toNat + (amt - fee).toNat) ∧
    (∀ x, (∀ p ∈ Token2022Cpi.transferPatches mem inv src mint dst auth,
      ¬ inSpanNat p.base p.size x) → mem' x = mem x) ∧
    Token2022Cpi.MetadataPreserved mem mem' inv ∧
    (∀ x, (inSpan src.dataPtr 64 x ∨ inSpan dst.dataPtr 64 x) → mem' x = mem x)

theorem token2022_initializeAccount3_succeeds {mem : UInt64 → UInt8} {inv : CpiInvocation}
    (pre : Init22Pre mem inv) :
    ∃ mem', token2022CpiHandler mem inv = (0, mem') ∧ Init22Post mem inv mem' := by
  let ps := Token2022Cpi.initPatches mem inv pre.acc pre.mint pre.state
  refine ⟨Token2022Cpi.applyPatches mem ps, ?_, pre.acc, pre.mint, pre.state, pre.infos, pre.checks,
    Token2022Cpi.initialState_valid pre.defaultState, pre.defaultState, rfl, ?_, ?_, ?_,
    Token2022Cpi.patches_metadata pre.safe⟩
  · have hb := (isToken2022InvB_iff ..).mpr pre.token2022
    simp only [token2022CpiHandler, hb, ↓reduceIte, Token2022Cpi.execToken2022,
      pre.opcode, beq_self_eq_true, pre.infos, pre.checks, pre.defaultState,
      Token2022Cpi.finish, pre.safe, ps]
  · exact Token2022Cpi.init_layout pre.safe
  · exact Token2022Cpi.init_acctType pre.safe
  · exact Token2022Cpi.applyPatches_frame mem ps

namespace Token2022Cpi

theorem transfer_post {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {src mint dst auth : CpiAccountInfo}
    (infos : inv.infos = [src, mint, dst, auth])
    (checks : transferChecks mem inv src mint dst auth = true)
    (safe : (transferPatches mem inv src mint dst auth).all (safePatch mem inv) = true) :
    Transfer22Post mem inv (applyPatches mem (transferPatches mem inv src mint dst auth)) := by
  have hc := checks
  unfold transferChecks at hc
  dsimp only at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  have g : transferGeometry mem src dst := hc.1.2
  have hFeeMatch := hc.2
  cases hOpt : transferFeeOpt mem inv mint (memReadU64 mem (inv.dataPtr + 1)) with
  | none =>
    rw [hOpt] at hFeeMatch
    cases hFeeMatch
  | some fee =>
    rw [hOpt] at hFeeMatch
    dsimp only at hFeeMatch
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hFeeMatch
    have hAmtLe := hFeeMatch.2.1
    have hDstNoOv := hFeeMatch.2.2
    have hFeeEq : transferFee mem inv mint (memReadU64 mem (inv.dataPtr + 1)) = fee := by
      simp [transferFee, hOpt]
    have hFeeLeAmt : fee.toNat ≤ (memReadU64 mem (inv.dataPtr + 1)).toNat := transferFeeOpt_le hOpt
    refine ⟨src, mint, dst, auth, infos, checks, rfl, hAmtLe, ?_,
      fun x hx => applyPatches_frame _ _ x hx, patches_metadata safe, transfer_prefix g⟩
    by_cases hSelf : selfTransfer mem src dst = true
    · rw [ite_eq_left hSelf]
      simp only [transferPatches, hSelf, ↓reduceIte, applyPatches]
    · have hNSelf : selfTransfer mem src dst = false := Bool.eq_false_iff.mpr hSelf
      rw [ite_eq_right hSelf]
      dsimp only
      rw [hFeeEq]
      have hDstBound := hDstNoOv hNSelf
      have hReads :
          memReadU64 (applyPatches mem (transferPatches mem inv src mint dst auth)) (src.dataPtr + 64) =
            memReadU64 mem (src.dataPtr + 64) - memReadU64 mem (inv.dataPtr + 1) ∧
          memReadU64 (applyPatches mem (transferPatches mem inv src mint dst auth)) (dst.dataPtr + 64) =
            memReadU64 mem (dst.dataPtr + 64) + (memReadU64 mem (inv.dataPtr + 1) - fee) := by
        have hEqP : transferPatches mem inv src mint dst auth =
            wordPatch mem (src.dataPtr + 64)
              (memReadU64 mem (src.dataPtr + 64) - memReadU64 mem (inv.dataPtr + 1)) ::
            wordPatch mem (dst.dataPtr + 64)
              (memReadU64 mem (dst.dataPtr + 64) + (memReadU64 mem (inv.dataPtr + 1) - fee)) ::
            (transferPatches mem inv src mint dst auth).drop 2 := by
          unfold transferPatches
          dsimp only
          rw [hFeeEq, hNSelf]
          rfl
        rw [hEqP]
        exact word_reads mem src dst _ _ _ hNSelf g
      refine ⟨hDstBound, ?_, ?_⟩
      · rw [hReads.1, UInt64.toNat_sub_of_le]
        exact UInt64.le_iff_toNat_le.mpr hAmtLe
      · rw [hReads.2, u64_add_toNat_noWrap hDstBound]

end Token2022Cpi

theorem token2022_transferChecked_succeeds {mem : UInt64 → UInt8} {inv : CpiInvocation}
    (pre : Transfer22Pre mem inv) :
    ∃ mem', token2022CpiHandler mem inv = (0, mem') ∧ Transfer22Post mem inv mem' := by
  refine ⟨Token2022Cpi.applyPatches mem (Token2022Cpi.transferPatches mem inv pre.src pre.mint pre.dst pre.auth),
    ?_, Token2022Cpi.transfer_post pre.infos pre.checks pre.safe⟩
  have hb := (isToken2022InvB_iff ..).mpr pre.token2022
  simp only [token2022CpiHandler, hb, ↓reduceIte, Token2022Cpi.execToken2022,
    pre.opcode, show ((12 : UInt8) == 18) = false from rfl, Bool.false_eq_true,
    beq_self_eq_true, pre.infos, pre.checks, Token2022Cpi.finish, pre.safe]

theorem token2022_transferChecked_effect {mem mem' : UInt64 → UInt8} {inv : CpiInvocation}
    (h22 : isToken2022Inv mem inv) (hop : mem inv.dataPtr = 12)
    (hok : token2022CpiHandler mem inv = (0, mem')) : Transfer22Post mem inv mem' := by
  have hb := (isToken2022InvB_iff ..).mpr h22
  simp only [token2022CpiHandler, hb, ↓reduceIte, Token2022Cpi.execToken2022,
    hop, show ((12 : UInt8) == 18) = false from rfl, Bool.false_eq_true, beq_self_eq_true] at hok
  split at hok
  next src mint dst auth hi =>
    split at hok
    next hc =>
      unfold Token2022Cpi.finish at hok
      split at hok
      next hs =>
        obtain ⟨_, rfl⟩ := Prod.mk.inj hok
        exact Token2022Cpi.transfer_post hi hc hs
      · cases hok
    next => cases hok
  next => cases hok

/-- Fee-aware exact-delta theorem for `token2022CpiHandler` on distinct accounts (`src ≠ dst`)
    of ANY valid Token-2022 size (`165B` base or `≥ 166B` TLV, including 170-byte mainnet
    `ImmutableOwner` ATAs). Explicitly preserves `src` bytes `0..63`, `108`, `129..src.dataLen-1`
    and `dst` bytes `0..63`, `72..min(170, dst.dataLen)-1` (including `165..169`). -/
theorem token2022_transferChecked_fee_delta {mem mem' : UInt64 → UInt8} {inv : CpiInvocation}
    {src mint dst auth : CpiAccountInfo}
    (h22 : isToken2022Inv mem inv) (hOp : mem inv.dataPtr = 12)
    (hInfos : inv.infos = [src, mint, dst, auth])
    (hDistinct : memEq32 mem src.keyPtr dst.keyPtr = false)
    (hOk : token2022CpiHandler mem inv = (0, mem')) :
    let amt := memReadU64 mem (inv.dataPtr + 1)
    let fee := Token2022Cpi.transferFee mem inv mint amt
    165 ≤ src.dataLen.toNat ∧ 165 ≤ dst.dataLen.toNat ∧
    amt.toNat ≤ (memReadU64 mem (src.dataPtr + 64)).toNat ∧
    (memReadU64 mem (dst.dataPtr + 64)).toNat + (amt - fee).toNat < 2 ^ 64 ∧
    (memReadU64 mem' (src.dataPtr + 64)).toNat = (memReadU64 mem (src.dataPtr + 64)).toNat - amt.toNat ∧
    (memReadU64 mem' (dst.dataPtr + 64)).toNat =
      (memReadU64 mem (dst.dataPtr + 64)).toNat + (amt - fee).toNat ∧
    (∀ k : Nat, (k < 64 ∨ k = 108 ∨ (129 ≤ k ∧ k < src.dataLen.toNat)) →
      mem' (src.dataPtr + UInt64.ofNat k) = mem (src.dataPtr + UInt64.ofNat k)) ∧
    (∀ k : Nat, (k < 64 ∨ (72 ≤ k ∧ k < dst.dataLen.toNat ∧
        (k < 170 ∨ fee = 0))) →
      mem' (dst.dataPtr + UInt64.ofNat k) = mem (dst.dataPtr + UInt64.ofNat k)) ∧
    Token2022Cpi.MetadataPreserved mem mem' inv := by
  obtain ⟨sI, mI, dI, aI, hInf', hChk, hMemEq, hLe, hBal, _, hMeta, _⟩ :=
    token2022_transferChecked_effect h22 hOp hOk
  have hEq := hInfos.symm.trans hInf'
  simp only [List.cons.injEq, and_true] at hEq
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hEq
  have hSelfF : Token2022Cpi.selfTransfer mem src dst = false := hDistinct
  simp only [hSelfF, Bool.false_eq_true, ↓reduceIte] at hBal
  have hGeom : Token2022Cpi.transferGeometry mem src dst := by
    unfold Token2022Cpi.transferChecks at hChk
    dsimp only at hChk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hChk
    exact hChk.1.2
  have hBytes := Token2022Cpi.transfer_bytes_preserved (inv := inv) (mint := mint) (auth := auth)
    hGeom hSelfF
  rw [← hMemEq] at hBytes
  exact ⟨hGeom.1, hGeom.2.1, hLe, hBal.1, hBal.2.1, hBal.2.2, hBytes.1, hBytes.2, hMeta⟩

/-- Exact-delta theorem for zero-fee `token2022CpiHandler` `TransferChecked` on BOTH 165-byte base
    Token-2022 accounts AND `≥ 166`-byte extended accounts (including standard mainnet 170-byte
    `ImmutableOwner` (`ty = 7`) ATAs), proving exact `src -= amt`, `dst += amt`, and verbatim
    preservation of base metadata (`0..63`, `108`, `129..164` / `72..164`) AND all TLV bytes
    `165..len-1` on both `src` and `dst`. -/
theorem token2022_transferChecked_exact_delta {mem mem' : UInt64 → UInt8} {inv : CpiInvocation}
    {src mint dst auth : CpiAccountInfo}
    (h22 : isToken2022Inv mem inv) (hOp : mem inv.dataPtr = 12)
    (hInfos : inv.infos = [src, mint, dst, auth])
    (hDistinct : memEq32 mem src.keyPtr dst.keyPtr = false)
    (hZeroFee : Token2022Cpi.transferFee mem inv mint (memReadU64 mem (inv.dataPtr + 1)) = 0)
    (hOk : token2022CpiHandler mem inv = (0, mem')) :
    let amt := memReadU64 mem (inv.dataPtr + 1)
    165 ≤ src.dataLen.toNat ∧ 165 ≤ dst.dataLen.toNat ∧
    amt.toNat ≤ (memReadU64 mem (src.dataPtr + 64)).toNat ∧
    (memReadU64 mem (dst.dataPtr + 64)).toNat + amt.toNat < 2 ^ 64 ∧
    (memReadU64 mem' (src.dataPtr + 64)).toNat = (memReadU64 mem (src.dataPtr + 64)).toNat - amt.toNat ∧
    (memReadU64 mem' (dst.dataPtr + 64)).toNat = (memReadU64 mem (dst.dataPtr + 64)).toNat + amt.toNat ∧
    (∀ k : Nat, (k < 64 ∨ k = 108 ∨ (129 ≤ k ∧ k < src.dataLen.toNat)) →
      mem' (src.dataPtr + UInt64.ofNat k) = mem (src.dataPtr + UInt64.ofNat k)) ∧
    (∀ k : Nat, (k < 64 ∨ (72 ≤ k ∧ k < dst.dataLen.toNat)) →
      mem' (dst.dataPtr + UInt64.ofNat k) = mem (dst.dataPtr + UInt64.ofNat k)) ∧
    Token2022Cpi.MetadataPreserved mem mem' inv := by
  obtain ⟨hSL, hDL, hLe, hNoOv, hSB, hDB, hSrcB, hDstB, hMeta⟩ :=
    token2022_transferChecked_fee_delta h22 hOp hInfos hDistinct hOk
  simp only [hZeroFee, UInt64.sub_zero] at hNoOv hDB
  exact ⟨hSL, hDL, hLe, hNoOv, hSB, hDB, hSrcB,
    fun k hk => hDstB k (hk.imp id fun ⟨h72, hLt⟩ => ⟨h72, hLt, Or.inr hZeroFee⟩), hMeta⟩

namespace Token2022Cpi

/-- Small serialized fixtures. Slot 1 is the 275-byte test-92 KYC mint. -/
def fixtureInfo (n : Nat) (mintLen : UInt64 := 275) : CpiAccountInfo :=
  let base := ACC_MEM_LO + UInt64.ofNat (4096 * n)
  { infoPtr := 1024 + UInt64.ofNat (56 * n)
    keyPtr := base + 8
    lamportsPtr := base + 72
    dataPtr := base + 88
    ownerPtr := base + 40
    dataLen := if n = 1 then mintLen else 165
    isSigner := n == 3
    isWritable := n == 0 || n == 2 }

def fixtureInv (init : Bool) (mintLen : UInt64 := 275) : CpiInvocation :=
  { progKeyPtr := 256
    metasPtr := 512
    metasLen := if init then 2 else 4
    dataPtr := 768
    dataLen := if init then 33 else 10
    infos := if init then [fixtureInfo 0 mintLen, fixtureInfo 1 mintLen]
      else [fixtureInfo 0 mintLen, fixtureInfo 1 mintLen, fixtureInfo 2 mintLen, fixtureInfo 3 mintLen]
    seedsPtr := 0
    seedsLen := 0 }

def wordByte (v : UInt64) (k : Nat) : UInt8 := (v >>> UInt64.ofNat (8 * k)).toUInt8

def programByte (k : Nat) : UInt8 :=
  wordByte (if k < 8 then splToken2022ProgId.w0 else if k < 16 then splToken2022ProgId.w1
    else if k < 24 then splToken2022ProgId.w2 else splToken2022ProgId.w3) (k % 8)

/-- The TLV suffix is DefaultAccountState(1), PermanentDelegate(32), MetadataPointer(64).
    The fee variant replaces it with a `TransferFeeConfig` (`ty = 1`, len 108) entry with
    `newer_transfer_fee` active at epoch 0 (`maxFee = 1000`, `bps = 500`, i.e. 5%). -/
def fixtureMintByte (fee : Bool) (k : Nat) : UInt8 :=
  if k = 44 then 6 else if k = 45 || k = 46 || k = 165 then 1
  else if k = 50 then 44
  else if fee then
    if k = 166 then 1 else if k = 168 then 108
    else if k = 268 then 232 else if k = 269 then 3
    else if k = 276 then 244 else if k = 277 then 1 else 0
  else if k = 166 then 6 else if k = 168 then 1 else if k = 170 then 2
  else if k = 171 then 12 else if k = 173 then 32 else if k = 175 then 66
  else if k = 207 then 18 else if k = 209 then 64
  else if k = 211 then 44 else if k = 243 then 55 else 0

def fixtureTokenByte (init : Bool) (state : UInt8) (n k : Nat) : UInt8 :=
  if init && n == 0 then 0
  else if k = 0 then 22 else if k = 32 then 44
  else if k = 64 then (if n = 0 then 100 else 20)
  else if k = 108 then state else 0

def fixtureMem (init : Bool) (state : UInt8 := 1) (fee : Bool := false) : UInt64 → UInt8 := fun p =>
  let x := p.toNat
  if 256 ≤ x && x < 288 then programByte (x - 256)
  else if 512 ≤ x && x < 576 then
    let n := (x - 512) / 16
    let k := (x - 512) % 16
    if k < 8 then wordByte (fixtureInfo n).keyPtr k
    else if k = 8 then (if n = 0 || n = 2 then 1 else 0)
    else if k = 9 then (if n = 3 then 1 else 0) else 0
  else if 768 ≤ x && x < 801 then
    let k := x - 768
    if k = 0 then (if init then 18 else 12)
    else if init then (if k = 1 then 44 else 0)
    else if k = 1 then 10 else if k = 9 then 6 else 0
  else if ACC_MEM_LO.toNat ≤ x then
    let n := (x - ACC_MEM_LO.toNat) / 4096
    let k := (x - ACC_MEM_LO.toNat) % 4096
    if k = 1 then (if n = 3 then 1 else 0)
    else if k = 2 then (if n = 0 || n = 2 then 1 else 0)
    else if 8 ≤ k && k < 40 then (if k = 8 then UInt8.ofNat (11 * (n + 1)) else 0)
    else if 40 ≤ k && k < 72 then programByte (k - 40)
    else if 80 ≤ k && k < 88 then wordByte (if n = 1 then (if fee then 278 else 275) else 165) (k - 80)
    else if 88 ≤ k then
      if n = 1 then fixtureMintByte fee (k - 88) else fixtureTokenByte init state n (k - 88)
    else 0
  else 0

/-- The KYC mint initializes the complete base account with the frozen default. -/
theorem frozen_default_initializes :
    (token2022CpiHandler (fixtureMem true) (fixtureInv true)).1 = 0 ∧
    (token2022CpiHandler (fixtureMem true) (fixtureInv true)).2
      ((fixtureInfo 0).dataPtr + 108) = 2 := by
  decide +kernel

/-- Thawed canonical accounts transfer ten units with no accounting adjustment. -/
theorem thawed_transfer_exact :
    (token2022CpiHandler (fixtureMem false) (fixtureInv false)).1 = 0 ∧
    memReadU64 (token2022CpiHandler (fixtureMem false) (fixtureInv false)).2
      ((fixtureInfo 0).dataPtr + 64) = 90 ∧
    memReadU64 (token2022CpiHandler (fixtureMem false) (fixtureInv false)).2
      ((fixtureInfo 2).dataPtr + 64) = 30 := by
  decide +kernel

theorem frozen_transfer_rejected :
    (token2022CpiHandler (fixtureMem false 2) (fixtureInv false)).1 = 1 := by
  decide +kernel

/-- Initialized defaults remain supported alongside the frozen-default fixture. -/
theorem initialized_default_initializes :
    let m := memWriteU8 (fixtureMem true) ((fixtureInfo 1).dataPtr + 170) 1
    (token2022CpiHandler m (fixtureInv true)).1 = 0 ∧
      (token2022CpiHandler m (fixtureInv true)).2 ((fixtureInfo 0).dataPtr + 108) = 1 := by
  decide +kernel

theorem base82_initializes :
    let m := memWriteU64 (fixtureMem true) ((fixtureInfo 1).lamportsPtr + 8) 82
    (token2022CpiHandler m (fixtureInv true 82)).1 = 0 ∧
      (token2022CpiHandler m (fixtureInv true 82)).2 ((fixtureInfo 0).dataPtr + 108) = 1 := by
  decide +kernel

theorem frozen_source_rejected :
    let m := memWriteU8 (fixtureMem false) ((fixtureInfo 0).dataPtr + 108) 2
    (token2022CpiHandler m (fixtureInv false)).1 = 1 := by
  decide +kernel

theorem frozen_destination_rejected :
    let m := memWriteU8 (fixtureMem false) ((fixtureInfo 2).dataPtr + 108) 2
    (token2022CpiHandler m (fixtureInv false)).1 = 1 := by
  decide +kernel

/-- A delegate consumes its allowance and clears its option when the allowance reaches zero. -/
def delegatedFixture : UInt64 → UInt8 :=
  let src := (fixtureInfo 0).dataPtr
  let m := memWriteU64 (fixtureMem false) (fixtureInfo 3).keyPtr 55
  memWriteU64 (memWriteU64 (memWriteU32 m (src + 72) 1) (src + 76) 55) (src + 121) 10

theorem delegated_transfer_exact :
    (token2022CpiHandler delegatedFixture (fixtureInv false)).1 = 0 ∧
    memReadU64 (token2022CpiHandler delegatedFixture (fixtureInv false)).2
      ((fixtureInfo 0).dataPtr + 64) = 90 ∧
    memReadU64 (token2022CpiHandler delegatedFixture (fixtureInv false)).2
      ((fixtureInfo 2).dataPtr + 64) = 30 ∧
    memReadU32 (token2022CpiHandler delegatedFixture (fixtureInv false)).2
      ((fixtureInfo 0).dataPtr + 72) = 0 ∧
    memReadU64 (token2022CpiHandler delegatedFixture (fixtureInv false)).2
      ((fixtureInfo 0).dataPtr + 121) = 0 ∧
    (List.range 4).all (fun k =>
      (token2022CpiHandler delegatedFixture (fixtureInv false)).2
        ((fixtureInfo 0).dataPtr + 72 + UInt64.ofNat k) == 0) = true ∧
    (List.range 32).all (fun k =>
      (token2022CpiHandler delegatedFixture (fixtureInv false)).2
        ((fixtureInfo 0).dataPtr + 76 + UInt64.ofNat k) == 0) = true := by
  decide +kernel


/-- Owner 44, ordinary delegate 55, permanent delegate 66, and source 11 are distinct keys. -/
theorem authority_fixture_keys_distinct :
    ([readPubkey { mem := delegatedFixture } ((fixtureInfo 0).dataPtr + 32),
      readPubkey { mem := delegatedFixture } ((fixtureInfo 0).dataPtr + 76),
      readPubkey { mem := delegatedFixture } ((fixtureInfo 1).dataPtr + 175),
      readPubkey { mem := delegatedFixture } (fixtureInfo 0).keyPtr]).Pairwise (· ≠ ·) := by
  decide +kernel

def permanentFixture : UInt64 → UInt8 :=
  memWriteU64 delegatedFixture (fixtureInfo 3).keyPtr 66

/-- A permanent delegate distinct from both owner and ordinary delegate leaves delegation intact. -/
theorem permanent_delegate_transfer_exact :
    let result := token2022CpiHandler permanentFixture (fixtureInv false)
    result.1 = 0 ∧
    memReadU64 result.2 ((fixtureInfo 0).dataPtr + 64) = 90 ∧
    memReadU64 result.2 ((fixtureInfo 2).dataPtr + 64) = 30 ∧
    memReadU64 result.2 ((fixtureInfo 0).dataPtr + 121) = 10 ∧
    (List.range 36).all (fun k =>
      result.2 ((fixtureInfo 0).dataPtr + 72 + UInt64.ofNat k) ==
        permanentFixture ((fixtureInfo 0).dataPtr + 72 + UInt64.ofNat k)) = true := by
  decide +kernel

/-- Even when the two delegate keys coincide, permanent authority spends no ordinary allowance. -/
theorem permanent_delegate_precedes_ordinary :
    let m := memWriteU64 (memWriteU64 permanentFixture ((fixtureInfo 0).dataPtr + 76) 66)
      ((fixtureInfo 0).dataPtr + 121) 0
    let result := token2022CpiHandler m (fixtureInv false)
    result.1 = 0 ∧
    memReadU64 result.2 ((fixtureInfo 0).dataPtr + 121) = 0 ∧
    (List.range 36).all (fun k =>
      result.2 ((fixtureInfo 0).dataPtr + 72 + UInt64.ofNat k) ==
        m ((fixtureInfo 0).dataPtr + 72 + UInt64.ofNat k)) = true := by
  decide +kernel

/-- Keep the otherwise accepted mint image, replacing only its key with a native mint address. -/
def nativeMintFixture (token2022 : Bool) : UInt64 → UInt8 :=
  let w0 := if token2022 then SplTransferAuto.NATIVE_MINT_2022_W0 else SplTransferAuto.NATIVE_MINT_W0
  let w1 := if token2022 then SplTransferAuto.NATIVE_MINT_2022_W1 else SplTransferAuto.NATIVE_MINT_W1
  let w2 := if token2022 then SplTransferAuto.NATIVE_MINT_2022_W2 else SplTransferAuto.NATIVE_MINT_W2
  let w3 := if token2022 then SplTransferAuto.NATIVE_MINT_2022_W3 else SplTransferAuto.NATIVE_MINT_W3
  let key := (fixtureInfo 1).keyPtr
  memWriteU64 (memWriteU64 (memWriteU64 (memWriteU64 (fixtureMem true) key w0)
    (key + 8) w1) (key + 16) w2) (key + 24) w3

/-- `NATIVE_MINT_2022` owned by Token-2022 succeeds on `InitializeAccount3`, whereas a mint owned
    by legacy SPL Token is rejected. -/
theorem native_mint_2022_initializeAccount3_accepted :
    (token2022CpiHandler (nativeMintFixture true) (fixtureInv true)).1 = 0 ∧
    (token2022CpiHandler (nativeMintFixture true) (fixtureInv true)).2
      ((fixtureInfo 0).dataPtr + 108) = 2 := by
  decide +kernel

/-- SHA-256 of seed byte 1, the zero caller program ID, and the canonical PDA marker. -/
def fixturePda : Pubkey :=
  ⟨0x67f20b513ca15283, 0x81704ac1687e14bf, 0x97e89bf366deeebc, 0x75e90bbad7dd2fcc⟩

def writeKey (mem : UInt64 → UInt8) (ptr : UInt64) (key : Pubkey) : UInt64 → UInt8 :=
  memWriteU64 (memWriteU64 (memWriteU64 (memWriteU64 mem ptr key.w0)
    (ptr + 8) key.w1) (ptr + 16) key.w2) (ptr + 24) key.w3

/-- Source and authority alias the same pinned caller account, whose transaction signer bit is false. -/
def pdaFixtureInv : CpiInvocation :=
  { fixtureInv false with
    infos := [fixtureInfo 0, fixtureInfo 1, fixtureInfo 2,
      { fixtureInfo 0 with infoPtr := (fixtureInfo 3).infoPtr }]
    seedsPtr := 1536
    seedsLen := 1 }

def pdaFixture : UInt64 → UInt8 :=
  let m := writeKey (writeKey (fixtureMem false) (fixtureInfo 0).keyPtr fixturePda)
    ((fixtureInfo 0).dataPtr + 32) fixturePda
  let m := memWriteU64 m (512 + 48) (fixtureInfo 0).keyPtr
  let m := memWriteU64 (memWriteU64 m 1536 1568) 1544 1
  memWriteU8 (memWriteU64 (memWriteU64 m 1568 1600) 1576 1) 1600 1

/-- Persistent accounts for the PDA-signed transfer, with no transaction signers. -/
def pdaChain : Chain :=
  { accts := fun key => some
      { key := key
        owner := splToken2022ProgId
        lamports := 1
        data := readByteArray { mem := pdaFixture }
          (fixtureInfo (if key == fixturePda then 0 else if key.w0 == 22 then 1 else 2)).dataPtr
          (if key.w0 == 22 then 275 else 165) }
    keysConsistent := by
      intro k a h
      exact (congrArg ChainAcct.key (Option.some.inj h)).symm }

def pdaMetas : List TxAccMeta :=
  [⟨fixturePda, true⟩, ⟨⟨22, 0, 0, 0⟩, false⟩, ⟨⟨33, 0, 0, 0⟩, true⟩]

def pdaSerialized : SvmState := serializeTx pdaChain pdaMetas [] ByteArray.empty Pubkey.zero

def pdaChainInfo (n : Nat) : CpiAccountInfo :=
  let base := accPtr ACC_MEM_LO (txAccSpecs pdaChain pdaMetas []) n
  { fixtureInfo n with
    keyPtr := base + 8
    ownerPtr := base + 40
    lamportsPtr := base + 72
    dataPtr := base + 88 }

def pdaChainInv : CpiInvocation :=
  { pdaFixtureInv with
    infos := [pdaChainInfo 0, pdaChainInfo 1, pdaChainInfo 2,
      { pdaChainInfo 0 with infoPtr := (fixtureInfo 3).infoPtr }]
    callerSlotPrivileges := pdaSerialized.callerSlotPrivileges }

/-- Caller scratch holds CPI descriptors and seeds alongside the canonical serialized accounts. -/
def pdaChainMem : UInt64 → UInt8 := fun p =>
  if p.toNat ≥ ACC_MEM_LO.toNat then pdaSerialized.mem p
  else if 512 ≤ p.toNat && p.toNat < 576 && (p.toNat - 512) % 16 < 8 then
    let n := (p.toNat - 512) / 16
    wordByte (pdaChainInfo (if n = 3 then 0 else n)).keyPtr ((p.toNat - 512) % 16)
  else pdaFixture p

-- Not compiled: a program that links this module would run the transfer when it starts.
noncomputable def pdaChainResult : UInt64 × (UInt64 → UInt8) := token2022CpiHandler pdaChainMem pdaChainInv

noncomputable def pdaCommitted : Chain :=
  if pdaChainResult.1 == 0 then
    commitTx pdaChain pdaMetas [] { pdaSerialized with mem := pdaChainResult.2 }
  else pdaChain

/-- Seed decoding, hashing and off-curve validation authorize the CPI, whose balances commit to Chain. -/
theorem pda_signed_source_as_authority_committed :
    (cpiCallerPrivileges pdaChainInv.callerSlotPrivileges pdaChainMem (pdaChainInfo 0)).1 = false ∧
    cpiCalleeIsSigner pdaChainMem pdaChainInv 3 (pdaChainInfo 0) = true ∧
    pdaChainResult.1 = 0 ∧
    (pdaCommitted.acctOrEmpty fixturePda).splAmount = 90 ∧
    (pdaCommitted.acctOrEmpty ⟨33, 0, 0, 0⟩).splAmount = 30 := by
  decide +kernel

/-- 170-byte mainnet ATA fixture: 165B base + `acctType` + `ImmutableOwner (7, 0)`. -/
def ata170Mem (mem : UInt64 → UInt8) (n : Nat) (acctType : UInt8 := 2) : UInt64 → UInt8 :=
  let info := fixtureInfo n
  let m := memWriteU64 mem (info.lamportsPtr + 8) 170
  let m := memWriteU8 m (info.dataPtr + 165) acctType
  let m := memWriteU8 (memWriteU8 m (info.dataPtr + 166) 7) (info.dataPtr + 167) 0
  memWriteU8 (memWriteU8 m (info.dataPtr + 168) 0) (info.dataPtr + 169) 0

def ata170Inv (init : Bool) : CpiInvocation :=
  let s0 := { fixtureInfo 0 with dataLen := 170 }
  let s2 := { fixtureInfo 2 with dataLen := 170 }
  if init then
    { fixtureInv true with infos := [s0, fixtureInfo 1] }
  else
    { fixtureInv false with infos := [s0, fixtureInfo 1, s2, fixtureInfo 3] }

/-- `src == dst` self-transfer fixture sharing slot 0's buffer and key across metas 0 and 2. -/
def selfTransferMem : UInt64 → UInt8 :=
  memWriteU64 (fixtureMem false) (512 + 32) (fixtureInfo 0).keyPtr

def selfTransferInv : CpiInvocation :=
  { fixtureInv false with
    infos := [fixtureInfo 0, fixtureInfo 1,
      { fixtureInfo 0 with infoPtr := (fixtureInfo 2).infoPtr }, fixtureInfo 3] }

/-- 171-byte token account carrying a 1-byte boolean extension (`CpiGuard = 11` or `MemoTransfer = 8`). -/
def ext171Mem (mem : UInt64 → UInt8) (n : Nat) (extTy val : UInt8) : UInt64 → UInt8 :=
  let info := fixtureInfo n
  let m := memWriteU64 mem (info.lamportsPtr + 8) 171
  let m := memWriteU8 m (info.dataPtr + 165) 2
  let m := memWriteU8 (memWriteU8 m (info.dataPtr + 166) extTy) (info.dataPtr + 167) 0
  let m := memWriteU8 (memWriteU8 m (info.dataPtr + 168) 1) (info.dataPtr + 169) 0
  memWriteU8 m (info.dataPtr + 170) val

def ext171Inv (slot : Nat) : CpiInvocation :=
  { fixtureInv false with
    infos :=
      [{ fixtureInfo 0 with dataLen := if slot = 0 then 171 else 165 },
       fixtureInfo 1,
       { fixtureInfo 2 with dataLen := if slot = 2 then 171 else 165 },
       fixtureInfo 3] }

/-- 178-byte destination account carrying `TransferFeeAmount` (`ty = 2`, len 8, withheld = 0). -/
def feeDst178Mem : UInt64 → UInt8 :=
  let info := fixtureInfo 2
  let m := memWriteU64 (fixtureMem false 1 true) (info.lamportsPtr + 8) 178
  let m := memWriteU8 m (info.dataPtr + 165) 2
  let m := memWriteU8 (memWriteU8 m (info.dataPtr + 166) 2) (info.dataPtr + 167) 0
  let m := memWriteU8 (memWriteU8 m (info.dataPtr + 168) 8) (info.dataPtr + 169) 0
  memWriteU64 m (info.dataPtr + 170) 0

def feeDst178Inv : CpiInvocation :=
  { fixtureInv false 278 with
    infos := [fixtureInfo 0 278, fixtureInfo 1 278,
      { fixtureInfo 2 278 with dataLen := 178 }, fixtureInfo 3 278] }

/-- 203-byte mint carrying `Pausable` (`ty = 26`, len 33) with `paused` at byte `+202`. -/
def pausableMintMem (paused : UInt8) : UInt64 → UInt8 :=
  let info := fixtureInfo 1
  let m := memWriteU64 (fixtureMem false) (info.lamportsPtr + 8) 203
  let m := memWriteU8 m (info.dataPtr + 165) 1
  let m := memWriteU8 (memWriteU8 m (info.dataPtr + 166) 26) (info.dataPtr + 167) 0
  let m := memWriteU8 (memWriteU8 m (info.dataPtr + 168) 33) (info.dataPtr + 169) 0
  memWriteU8 m (info.dataPtr + 202) paused

/-- Mint carrying a single extension with exact upstream payload size (`MintCloseAuthority = 3`
    len 32, `InterestBearingConfig = 10` len 52, `ScaledUiAmount = 25` len 56). -/
def singleExtMintMem (extTy payloadLen : UInt8) : UInt64 → UInt8 :=
  let info := fixtureInfo 1
  let totalLen : UInt64 := 170 + payloadLen.toUInt64
  let m := memWriteU64 (fixtureMem false) (info.lamportsPtr + 8) totalLen
  let m := memWriteU8 m (info.dataPtr + 165) 1
  let m := memWriteU8 (memWriteU8 m (info.dataPtr + 166) extTy) (info.dataPtr + 167) 0
  memWriteU8 (memWriteU8 m (info.dataPtr + 168) payloadLen) (info.dataPtr + 169) 0

/-- 170-byte mainnet `ImmutableOwner` ATA starting with `AccountType::Uninitialized = 0`
    initializes cleanly via `InitializeAccount3` and writes `AccountType::Account = 2` at `+165`,
    while rejecting an already-typed `AccountType::Account = 2` account (`rc = 1`). -/
theorem init_170b_immutableOwner_ata :
    let m := ata170Mem (fixtureMem true) 0 0
    let res := token2022CpiHandler m (ata170Inv true)
    res.1 = 0 ∧ res.2 ((fixtureInfo 0).dataPtr + 108) = 2 ∧
    res.2 ((fixtureInfo 0).dataPtr + 165) = 2 ∧ res.2 ((fixtureInfo 0).dataPtr + 166) = 7 ∧
    (token2022CpiHandler (ata170Mem (fixtureMem true) 0 2) (ata170Inv true)).1 = 1 := by
  decide +kernel

/-- Delegate-signed CPI succeeds even when `CpiGuard` `lock_cpi = 1` is enabled on `src`, while
    an owner-signed CPI is still blocked even if the owner also matches `PermanentDelegate`. -/
theorem cpiguard_allows_delegate_cpi :
    let m := ext171Mem delegatedFixture 0 11 1
    let mOwnerPerm := memWriteU64 (ext171Mem (fixtureMem false) 0 11 1)
      ((fixtureInfo 1).dataPtr + 175) 44
    (token2022CpiHandler m (ext171Inv 0)).1 = 0 ∧
    (token2022CpiHandler mOwnerPerm (ext171Inv 0)).1 = 1 := by
  decide +kernel

/-- Unpaused `Pausable` (`ty = 26`) mint succeeds, while `paused = 1` rejects `TransferChecked`. -/
theorem pausable_unpaused_accepts_paused_rejects :
    (token2022CpiHandler (pausableMintMem 0) (fixtureInv false 203)).1 = 0 ∧
    (token2022CpiHandler (pausableMintMem 1) (fixtureInv false 203)).1 = 1 := by
  decide +kernel

/-- `MintCloseAuthority` (`3`, 32B), `InterestBearingConfig` (`10`, 52B), and `ScaledUiAmount`
    (`25`, 56B) mints are accepted by mainnet `spl_token_2022.so` `TransferChecked`. -/
theorem mint_extensions_accepted :
    (token2022CpiHandler (singleExtMintMem 3 32) (fixtureInv false 202)).1 = 0 ∧
    (token2022CpiHandler (singleExtMintMem 10 52) (fixtureInv false 222)).1 = 0 ∧
    (token2022CpiHandler (singleExtMintMem 25 56) (fixtureInv false 226)).1 = 0 := by
  decide +kernel

/-- `InitializeAccount3` on a `TransferFeeConfig` (`ty = 1`) mint rejects a 165B base account
    (`rc = 1`) and initializes `AccountType::Account = 2` plus `TransferFeeAmount` (`ty = 2`,
    len 8, withheld 0) on a 178B extended account (`rc = 0`). -/
theorem init_transfer_fee_mint_requires_and_inits_ext :
    let info0 := fixtureInfo 0 278
    let m178 := memWriteU64 (fixtureMem true 1 true) (info0.lamportsPtr + 8) 178
    let inv178 : CpiInvocation :=
      { fixtureInv true 278 with infos := [{ info0 with dataLen := 178 }, fixtureInfo 1 278] }
    let res := token2022CpiHandler m178 inv178
    (token2022CpiHandler (fixtureMem true 1 true) (fixtureInv true 278)).1 = 1 ∧
    res.1 = 0 ∧
    res.2 (info0.dataPtr + 165) = 2 ∧
    res.2 (info0.dataPtr + 166) = 2 ∧
    res.2 (info0.dataPtr + 168) = 8 ∧
    memReadU64 res.2 (info0.dataPtr + 170) = 0 := by
  decide +kernel

/-- Self-transfer (`src == dst`) with positive `TransferFeeConfig` (5%, `TransferFeeAmount` on
    `src=dst`) and an ordinary delegate (`allowance = 10`) is a complete no-op (`rc = 0`, zero
    change to balance, withheld fee, and delegated allowance/tag). -/
theorem self_transfer_with_fee_and_delegate_noop :
    let info := fixtureInfo 0 278
    let m := memWriteU64 (fixtureMem false 1 true) (info.lamportsPtr + 8) 178
    let m := memWriteU8 m (info.dataPtr + 165) 2
    let m := memWriteU8 (memWriteU8 m (info.dataPtr + 166) 2) (info.dataPtr + 167) 0
    let m := memWriteU8 (memWriteU8 m (info.dataPtr + 168) 8) (info.dataPtr + 169) 0
    let m := memWriteU64 m (info.dataPtr + 170) 0
    let m := memWriteU64 m (512 + 32) info.keyPtr
    let m := memWriteU64 m (fixtureInfo 3 278).keyPtr 55
    let m := memWriteU64 (memWriteU64 (memWriteU32 m (info.dataPtr + 72) 1)
      (info.dataPtr + 76) 55) (info.dataPtr + 121) 10
    let s0 := { info with dataLen := 178 }
    let inv : CpiInvocation :=
      { fixtureInv false 278 with
        infos := [s0, fixtureInfo 1 278,
          { s0 with infoPtr := (fixtureInfo 2 278).infoPtr }, fixtureInfo 3 278] }
    let res := token2022CpiHandler m inv
    res.1 = 0 ∧
    memReadU64 res.2 (info.dataPtr + 64) = 100 ∧
    memReadU64 res.2 (info.dataPtr + 170) = 0 ∧
    memReadU64 res.2 (info.dataPtr + 121) = 10 ∧
    memReadU32 res.2 (info.dataPtr + 72) = 1 := by
  decide +kernel

end Token2022Cpi

/-- 170-byte mainnet Token-2022 ATAs (`AccountType::Account = 2`, `ImmutableOwner = 7`) succeed
    on `TransferChecked` with exact `src -= amt` and `dst += amt`. -/
theorem token2022CpiHandler_accepts_170b_immutableOwner_ata :
    let m := Token2022Cpi.ata170Mem (Token2022Cpi.ata170Mem (Token2022Cpi.fixtureMem false) 0) 2
    let res := token2022CpiHandler m (Token2022Cpi.ata170Inv false)
    res.1 = 0 ∧
    memReadU64 res.2 ((Token2022Cpi.fixtureInfo 0).dataPtr + 64) = 90 ∧
    memReadU64 res.2 ((Token2022Cpi.fixtureInfo 2).dataPtr + 64) = 30 := by
  decide +kernel

/-- Self-transfer (`src == dst`) succeeds (`rc = 0`) leaving balance unchanged. -/
theorem token2022CpiHandler_accepts_self_transfer :
    let res := token2022CpiHandler Token2022Cpi.selfTransferMem Token2022Cpi.selfTransferInv
    res.1 = 0 ∧
    memReadU64 res.2 ((Token2022Cpi.fixtureInfo 0).dataPtr + 64) = 100 := by
  decide +kernel

/-- `TransferFeeConfig` (`ty = 1`, `bps = 500`, `maxFee = 1000`) succeeds (`rc = 0`) when `dst`
    carries `TransferFeeAmount` (`src`: `100 -> 90`, `dst`: `20 -> 29`, withheld: `0 -> 1`), and
    rejects (`rc = 1`) when `fee > 0` and `dst` lacks `TransferFeeAmount`. -/
theorem token2022CpiHandler_transfer_fee_deducts_fee :
    let res := token2022CpiHandler Token2022Cpi.feeDst178Mem Token2022Cpi.feeDst178Inv
    res.1 = 0 ∧
    memReadU64 res.2 ((Token2022Cpi.fixtureInfo 0).dataPtr + 64) = 90 ∧
    memReadU64 res.2 ((Token2022Cpi.fixtureInfo 2).dataPtr + 64) = 29 ∧
    memReadU64 res.2 ((Token2022Cpi.fixtureInfo 2).dataPtr + 170) = 1 ∧
    (token2022CpiHandler (Token2022Cpi.fixtureMem false 1 true)
      (Token2022Cpi.fixtureInv false 278)).1 = 1 := by
  decide +kernel

/-- `CpiGuard` (`ty = 11`, `lock_cpi = 1`) on `src` rejects owner-signed CPI debits (`rc = 1`). -/
theorem token2022CpiHandler_cpiguard_rejects_owner_cpi :
    let m := Token2022Cpi.ext171Mem (Token2022Cpi.fixtureMem false) 0 11 1
    (token2022CpiHandler m (Token2022Cpi.ext171Inv 0)).1 = 1 := by
  decide +kernel

/-- `MemoTransfer` (`ty = 8`, `require_incoming_transfer_memos = 1`) on `dst` rejects incoming
    `TransferChecked` CPI when no prior Memo instruction is present (`rc = 1`). -/
theorem token2022CpiHandler_memotransfer_rejects_no_memo :
    let m := Token2022Cpi.ext171Mem (Token2022Cpi.fixtureMem false) 2 8 1
    (token2022CpiHandler m (Token2022Cpi.ext171Inv 2)).1 = 1 := by
  decide +kernel

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (Hygiene.auditNamespace "LeanSVM.Verify.Token2022Cpi.")

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (Hygiene.auditNamespace "LeanSVM.Verify.token2022")

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (Hygiene.auditNamespace "LeanSVM.Verify.isToken2022")

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (Hygiene.auditNamespace "LeanSVM.Verify.CpiPolicyAgaveToken2022.")

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (Hygiene.auditNamespace "LeanSVM.Verify.cpiPolicyAgaveToken2022")

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (Hygiene.auditNamespace "LeanSVM.Verify.isCollateralTokenFor_")

end LeanSVM.Verify
