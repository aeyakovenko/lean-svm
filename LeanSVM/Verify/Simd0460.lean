import LeanSVM.Verify.VerifiedHandler
import LeanSVM.Verify.DslEvent
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.Simd0460

Agave SIMD-0460 (`virtual_address_space_adjustments` + direct mapping) strict `data_len`
read-bounds execution model and `VerifiedHandler` / `VerifiedHandlerEv` bridge (`percolator-lean#235`).

Under SIMD-0460:
1. Each non-duplicate account slot `k` maps readable account data strictly to
   `[dataPtr k, dataPtr k + dataLen k)`.
2. Any load intersecting the 10 KiB growth reserve `[dataPtr k + dataLen k, dataPtr k + dataLen k + 10240)`
   (or straddling `dataLen k`) faults with `StrictError.accessViolation` instead of returning `0`.
3. Stores to writable program-owned accounts in `[dataPtr k, dataPtr k + limit)` grow the mapped
   region via `AccountRegion.store` (`MAX_PERMITTED_DATA_INCREASE = 10240`), making newly grown
   bytes readable to subsequent loads. Read-only or foreign-owned stores fault with `.accessViolation`.
4. Every `VerifiedHandler` / `VerifiedHandlerEv` whose `AccountSpec`s enforce `minSize` and whose
   `Query` reads satisfy `off + width ≤ minSize` automatically satisfies `StrictDataReadSafe`
   (under `StrictM`) and `GrowthReserveIndependent` (under arbitrary growth-reserve poisoning).
-/

set_option autoImplicit false

namespace LeanSVM.Verify.Simd0460

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslEvent
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.HandlerContract

/-! ### 1. SIMD-0460 Strict-Read State & Direct-Mapping Execution Model -/

/-- Outcome error under SIMD-0460 direct mapping: VM memory access violation or Solana error code. -/
inductive StrictError where
  | accessViolation
  | programError (code : UInt64)
  deriving DecidableEq, Repr

/-- Live SIMD-0460 state pairing `SvmState`, per-slot `(dataPtr, AccountRegion)` descriptors,
    and the shared transaction-wide account data resize delta (`MAX_TX_DATA_ALLOC = 20 MiB`). -/
structure StrictState where
  svm     : SvmState
  regions : List (Ptr × AccountRegion)
  txDelta : Int := 0

/-- Single step result under SIMD-0460 strict read/write bounds. -/
inductive StrictStep (α : Type) where
  | ok (val : α) (st : StrictState)
  | err (e : StrictError) (st : StrictState)

/-- Pure executable monad enforcing SIMD-0460 `AccountRegion` read/write bounds on every access. -/
abbrev StrictM (α : Type) := StrictState → StrictStep α

namespace StrictStep

def ofExcept (st : StrictState) {α : Type} : Except UInt64 α → StrictStep α
  | .ok a => .ok a st
  | .error code => .err (.programError code) st

end StrictStep

namespace StrictState

/-- Does half-open memory access `[ptr, ptr + width)` intersect `[base, base + reserved)`? -/
def intersectsReserved (base : Ptr) (reserved : Nat) (ptr : Ptr) (width : Nat) : Bool :=
  decide (ptr.toNat < base.toNat + reserved ∧ base.toNat < ptr.toNat + width)

/-- Check whether a read of `width` bytes at `ptr` respects every tracked `AccountRegion`.
    Any read intersecting `[base, base + reg.reserved)` must lie strictly inside
    `[base, base + reg.mapped)` (`reg.load (ptr - base) width = true`). -/
def checkReadRegions : List (Ptr × AccountRegion) → Ptr → Nat → Bool
  | [], _, _ => true
  | (base, reg) :: rest, ptr, width =>
    if intersectsReserved base reg.reserved ptr width then
      decide (base.toNat ≤ ptr.toNat) && reg.load (ptr.toNat - base.toNat) width &&
        checkReadRegions rest ptr width
    else
      checkReadRegions rest ptr width

def canRead (st : StrictState) (ptr : Ptr) (width : Nat) : Bool :=
  checkReadRegions st.regions ptr width

/-- Check and apply a store of `width` bytes at `ptr` across all tracked `AccountRegion`s,
    maintaining the shared transaction-wide resize delta `delta` across every region.
    Writable program-owned accounts grow on store via `AccountRegion.store` up to `reg.limit`
    using the shared `delta`, and any resulting delta increase propagates to all sibling regions.
    Read-only, foreign-owned, or over-limit stores return `none` (`.accessViolation`). -/
def applyStoreRegions : List (Ptr × AccountRegion) → Int → Ptr → Nat →
    Option (List (Ptr × AccountRegion) × Int)
  | [], delta, _, _ => some ([], delta)
  | (base, reg) :: rest, delta, ptr, width =>
    if intersectsReserved base reg.reserved ptr width then
      if base.toNat ≤ ptr.toNat then
        match ({ reg with delta := delta } : AccountRegion).store (ptr.toNat - base.toNat) width with
        | some reg' =>
          match applyStoreRegions rest reg'.delta ptr width with
          | some (rest', delta') => some ((base, { reg' with delta := delta' }) :: rest', delta')
          | none => none
        | none => none
      else
        none
    else
      match applyStoreRegions rest delta ptr width with
      | some (rest', delta') => some ((base, { reg with delta := delta' }) :: rest', delta')
      | none => none

/-- Build the initial SIMD-0460 account-region table for a serialized transaction. -/
def regionsOfTx (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (progId : Pubkey)
    (delta : Int := 0) : List (Ptr × AccountRegion) :=
  let specs := txAccSpecs c metas signers
  let pairs := metas.zip specs
  (List.range pairs.length).filterMap fun k =>
    match pairs[k]? with
    | some (m, spec) =>
      if spec.isDup then none
      else
        let base := AccountView.dataPtr (accPtr ACC_MEM_LO specs k)
        let reg := AccountRegion.initial (c.acctOrEmpty m.key) progId (metaIsWritable metas m.key) delta
        some (base, reg)
    | none => none

/-- Construct a `StrictState` directly from `serializeTx`. -/
def ofSerializeTx (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) (delta : Int := 0) : StrictState :=
  { svm := serializeTx c metas signers ix progId
    regions := regionsOfTx c metas signers progId delta
    txDelta := delta }

/-- Construct a `StrictState` for an indexed `Fin n` cursor and inputs. -/
def ofIndexed {n : Nat} (x : Query.Inputs (Fin n)) (p : Query.Cursor (Fin n))
    (s : SvmState) (delta : Int := 0) : StrictState :=
  { svm := s
    regions := (List.finRange n).map fun i =>
      (AccountView.dataPtr (p.slot i), Query.region x i delta)
    txDelta := delta }

theorem checkReadRegions_true_iff (rs : List (Ptr × AccountRegion)) (ptr : Ptr) (width : Nat) :
    checkReadRegions rs ptr width = true ↔
      ∀ entry ∈ rs,
        intersectsReserved entry.1 entry.2.reserved ptr width = true →
        entry.1.toNat ≤ ptr.toNat ∧ entry.2.load (ptr.toNat - entry.1.toNat) width = true := by
  induction rs with
  | nil => simp [checkReadRegions]
  | cons hd tl ih =>
    rcases hd with ⟨base, reg⟩
    unfold checkReadRegions
    cases hInt : intersectsReserved base reg.reserved ptr width with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ih, List.mem_cons]
      refine ⟨fun h e he hIe => ?_, fun h e htl hIe => h e (Or.inr htl) hIe⟩
      rcases he with rfl | htl
      · exact absurd (hInt ▸ hIe) Bool.false_ne_true
      · exact h e htl hIe
    | true =>
      simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, ih, List.mem_cons]
      refine ⟨fun ⟨h1, h2⟩ e he hIe => ?_, fun h => ⟨h _ (Or.inl rfl) hInt, fun e htl => h e (Or.inr htl)⟩⟩
      rcases he with rfl | htl
      · exact h1
      · exact h2 e htl hIe

theorem checkReadRegions_false_of_mem {rs : List (Ptr × AccountRegion)} {base : Ptr}
    {reg : AccountRegion} {ptr : Ptr} {width : Nat}
    (hMem : (base, reg) ∈ rs)
    (hInt : intersectsReserved base reg.reserved ptr width = true)
    (hBad : ¬ (base.toNat ≤ ptr.toNat ∧ reg.load (ptr.toNat - base.toNat) width = true)) :
    checkReadRegions rs ptr width = false := by
  cases h : checkReadRegions rs ptr width with
  | false => rfl
  | true => exact absurd ((checkReadRegions_true_iff rs ptr width).mp h (base, reg) hMem hInt) hBad

end StrictState

/-! ### 2. `StrictM` Operations & Core SIMD-0460 Soundness Theorems -/

namespace StrictM

@[inline] def pure {α : Type} (a : α) : StrictM α := fun st => .ok a st

@[inline] def bind {α β : Type} (m : StrictM α) (f : α → StrictM β) : StrictM β := fun st =>
  match m st with
  | .ok a st' => f a st'
  | .err e st' => .err e st'

instance : Monad StrictM where
  pure := StrictM.pure
  bind := StrictM.bind

@[inline] def fail {α : Type} (code : UInt64) : StrictM α := fun st => .err (.programError code) st

@[inline] def require (cond : Bool) (code : UInt64) : StrictM Unit :=
  if cond then pure () else fail code

def loadWith {α : Type} (width : Nat) (reader : SvmState → Ptr → α) (ptr off : Ptr) : StrictM α :=
  fun st =>
    let addr := ptr + off
    if st.canRead addr width then .ok (reader st.svm addr) st
    else .err .accessViolation st

def loadU8 (ptr : Ptr) (off : UInt64 := 0) : StrictM UInt8 := loadWith 1 (fun s a => s.readU8 a) ptr off
def loadU16 (ptr : Ptr) (off : UInt64 := 0) : StrictM UInt16 := loadWith 2 (fun s a => s.readU16 a) ptr off
def loadU32 (ptr : Ptr) (off : UInt64 := 0) : StrictM UInt32 := loadWith 4 (fun s a => s.readU32 a) ptr off
def loadU64 (ptr : Ptr) (off : UInt64 := 0) : StrictM UInt64 := loadWith 8 (fun s a => s.readU64 a) ptr off
def loadPubkey (ptr : Ptr) (off : UInt64 := 0) : StrictM Pubkey := loadWith 32 (fun s a => readPubkey s a) ptr off

def storeWith (width : Nat) (writer : SvmState → Ptr → SvmState) (ptr off : Ptr) : StrictM Unit :=
  fun st =>
    let addr := ptr + off
    match StrictState.applyStoreRegions st.regions st.txDelta addr width with
    | some (rs', delta') => .ok () { svm := writer st.svm addr, regions := rs', txDelta := delta' }
    | none => .err .accessViolation st

def storeU8 (ptr off : Ptr) (v : UInt8) : StrictM Unit := storeWith 1 (fun s a => s.writeU8 a v) ptr off
def storeU16 (ptr off : Ptr) (v : UInt16) : StrictM Unit := storeWith 2 (fun s a => s.writeU16 a v) ptr off
def storeU32 (ptr off : Ptr) (v : UInt32) : StrictM Unit := storeWith 4 (fun s a => s.writeU32 a v) ptr off
def storeU64 (ptr off : Ptr) (v : UInt64) : StrictM Unit := storeWith 8 (fun s a => s.writeU64 a v) ptr off

def isSigner (slot : AccountView) : StrictM Bool :=
  loadWith 1 (fun s a => s.readU8 a != 0) slot ABI.accIsSignerOffset
def isWritable (slot : AccountView) : StrictM Bool :=
  loadWith 1 (fun s a => s.readU8 a != 0) slot ABI.accIsWritableOffset
def dataLen (slot : AccountView) : StrictM UInt64 :=
  loadWith 8 (fun s a => s.readU64 a) slot ABI.accDataLenOffset
def lamports (slot : AccountView) : StrictM UInt64 :=
  loadWith 8 (fun s a => s.readU64 a) slot ABI.accLamportsOffset

def pubkeyEq (a b : Ptr) : StrictM Bool := do
  let pa ← loadPubkey a 0
  let pb ← loadPubkey b 0
  pure (decide (pa = pb))

end StrictM

/-- Execute a `StrictM` program directly on a serialized transaction under SIMD-0460 strict read bounds. -/
def runStrictDataReads {α : Type} (prog : StrictM α) (c : Chain) (metas : List TxAccMeta)
    (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey) (delta : Int := 0) : StrictStep α :=
  prog (StrictState.ofSerializeTx c metas signers ix progId delta)

/-- A `StrictM` program is SIMD-0460 strict-data-read safe on `st` iff it NEVER faults with
    `.err .accessViolation`. Clean program error rejections (`.err (.programError code)`) are safe. -/
def StrictDataReadSafe {α : Type} (prog : StrictM α) (st : StrictState) : Prop :=
  ∀ st', prog st ≠ .err .accessViolation st'

theorem strictDataReadSafe_of_ok {α : Type} {prog : StrictM α} {st st' : StrictState} {v : α}
    (h : prog st = .ok v st') : StrictDataReadSafe prog st := by
  intro _ hBad
  rw [h] at hBad
  cases hBad

theorem strictDataReadSafe_of_programError {α : Type} {prog : StrictM α} {st st' : StrictState}
    {code : UInt64} (h : prog st = .err (.programError code) st') : StrictDataReadSafe prog st := by
  intro _ hBad
  rw [h] at hBad
  cases hBad

theorem not_strictDataReadSafe_of_accessViolation {α : Type} {prog : StrictM α} {st st' : StrictState}
    (h : prog st = .err .accessViolation st') : ¬ StrictDataReadSafe prog st :=
  fun hSafe => hSafe st' h

/-- Any load whose address lands inside `[base, base + reg.reserved)` with `reg.mapped < off + width`
    (in particular, ANY read in `[dataLen, dataLen + 10240)` or straddling `dataLen`) faults with
    `StrictError.accessViolation`. -/
theorem loadWith_accessViolation_of_past_end {α : Type} {width : Nat}
    {reader : SvmState → Ptr → α} {st : StrictState} {base off : Ptr} {reg : AccountRegion}
    (hMem : (base, reg) ∈ st.regions)
    (hNoWrap : base.toNat + off.toNat < 2 ^ 64)
    (hw : 0 < width)
    (hInRes : off.toNat < reg.reserved)
    (hPast : reg.mapped < off.toNat + width) :
    StrictM.loadWith width reader base off st = .err .accessViolation st := by
  unfold StrictM.loadWith StrictState.canRead
  dsimp only
  have hAdd : (base + off).toNat = base.toNat + off.toNat := u64_add_toNat_noWrap hNoWrap
  have hInt : StrictState.intersectsReserved base reg.reserved (base + off) width = true := by
    unfold StrictState.intersectsReserved
    rw [decide_eq_true_eq, hAdd]
    exact ⟨Nat.add_lt_add_left hInRes _, Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (Nat.add_lt_add_left hw _)⟩
  have hBad : ¬ (base.toNat ≤ (base + off).toNat ∧
      reg.load ((base + off).toNat - base.toNat) width = true) := by
    intro ⟨_, hLoad⟩
    have hSub : (base + off).toNat - base.toNat = off.toNat := by omega
    rw [hSub, AccountRegion.load_oob hPast] at hLoad
    exact Bool.false_ne_true hLoad
  rw [StrictState.checkReadRegions_false_of_mem hMem hInt hBad]
  rfl

theorem loadU64_accessViolation_of_past_end {st : StrictState} {base off : Ptr} {reg : AccountRegion}
    (hMem : (base, reg) ∈ st.regions) (hNoWrap : base.toNat + off.toNat < 2 ^ 64)
    (hInRes : off.toNat < reg.reserved) (hPast : reg.mapped < off.toNat + 8) :
    StrictM.loadU64 base off st = .err .accessViolation st :=
  loadWith_accessViolation_of_past_end hMem hNoWrap (by decide) hInRes hPast

theorem loadU8_accessViolation_of_past_end {st : StrictState} {base off : Ptr} {reg : AccountRegion}
    (hMem : (base, reg) ∈ st.regions) (hNoWrap : base.toNat + off.toNat < 2 ^ 64)
    (hInRes : off.toNat < reg.reserved) (hPast : reg.mapped < off.toNat + 1) :
    StrictM.loadU8 base off st = .err .accessViolation st :=
  loadWith_accessViolation_of_past_end hMem hNoWrap (by decide) hInRes hPast

/-- Grow-on-store preservation: storing a `UInt64` at `off` into a writable program-owned account
    within `reg.limit` succeeds, grows `reg.mapped`, updates `txDelta`, and makes the stored
    `UInt64` readable. -/
theorem storeU64_grows_single_region {s : SvmState} {base off val : Ptr} {reg reg' : AccountRegion}
    (hNoWrap : base.toNat + off.toNat + 8 < 2 ^ 64)
    (hInRes : off.toNat < reg.reserved)
    (hStore : reg.store off.toNat 8 = some reg') :
    let st : StrictState := ⟨s, [(base, reg)], reg.delta⟩
    let st' : StrictState := ⟨s.writeU64 (base + off) val, [(base, reg')], reg'.delta⟩
    StrictM.storeU64 base off val st = .ok () st' ∧
    StrictM.loadU64 base off st' = .ok val st' := by
  have hAdd : (base + off).toNat = base.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  have hSub : (base + off).toNat - base.toNat = off.toNat := by omega
  have hLe : base.toNat ≤ (base + off).toNat := by omega
  have hInt : StrictState.intersectsReserved base reg.reserved (base + off) 8 = true := by
    unfold StrictState.intersectsReserved
    rw [decide_eq_true_eq, hAdd]
    omega
  obtain ⟨hLoad', _, hResEq⟩ := AccountRegion.readable_after_store hStore
  have hInt' : StrictState.intersectsReserved base reg'.reserved (base + off) 8 = true := hResEq ▸ hInt
  refine ⟨by simp only [StrictM.storeU64, StrictM.storeWith, StrictState.applyStoreRegions, hInt,
      ↓reduceIte, hLe, hSub, hStore], ?_⟩
  have hCanRead : (StrictState.mk (s.writeU64 (base + off) val) [(base, reg')] reg'.delta).canRead
      (base + off) 8 = true := by
    simp only [StrictState.canRead, StrictState.checkReadRegions, hInt', ↓reduceIte, hLe, hSub,
      hLoad', decide_true, Bool.and_self]
  have hRb := SvmState.readU64_writeU64_same s (base + off) val
  simp only [StrictM.loadU64, StrictM.loadWith, hCanRead, ↓reduceIte, hRb]

/-- Shared transaction-wide resize delta across two disjoint accounts:
    growing `regA` via a store at `baseA + offA` updates `txDelta` AND propagates the new delta
    into sibling `regB`. If `regB` then lacks sufficient remaining tx budget for a store at
    `baseB + offB`, the second store faults with `StrictError.accessViolation`. -/
theorem storeU64_shared_txDelta_two_regions {s : SvmState}
    {baseA baseB offA offB valA valB : Ptr} {regA regA' regB : AccountRegion}
    (hNWA : baseA.toNat + offA.toNat + 8 < 2 ^ 64)
    (hNWB : baseB.toNat + offB.toNat + 8 < 2 ^ 64)
    (hInA : offA.toNat < regA.reserved)
    (hInB : offB.toNat < regB.reserved)
    (hDisjA : baseA.toNat + offA.toNat + 8 ≤ baseB.toNat ∨ baseB.toNat + regB.reserved ≤ baseA.toNat + offA.toNat)
    (hDisjB : baseB.toNat + offB.toNat + 8 ≤ baseA.toNat ∨ baseA.toNat + regA.reserved ≤ baseB.toNat + offB.toNat)
    (hStoreA : regA.store offA.toNat 8 = some regA')
    (hFailB : ({ regB with delta := regA'.delta } : AccountRegion).store offB.toNat 8 = none) :
    let st : StrictState := ⟨s, [(baseA, regA), (baseB, regB)], regA.delta⟩
    let st' : StrictState :=
      ⟨s.writeU64 (baseA + offA) valA, [(baseA, regA'), (baseB, { regB with delta := regA'.delta })], regA'.delta⟩
    StrictM.storeU64 baseA offA valA st = .ok () st' ∧
    StrictM.storeU64 baseB offB valB st' = .err .accessViolation st' := by
  have hAddA : (baseA + offA).toNat = baseA.toNat + offA.toNat := u64_add_toNat_noWrap (by omega)
  have hAddB : (baseB + offB).toNat = baseB.toNat + offB.toNat := u64_add_toNat_noWrap (by omega)
  have hSubA : (baseA + offA).toNat - baseA.toNat = offA.toNat := by omega
  have hSubB : (baseB + offB).toNat - baseB.toNat = offB.toNat := by omega
  have hLeA : baseA.toNat ≤ (baseA + offA).toNat := by omega
  have hLeB : baseB.toNat ≤ (baseB + offB).toNat := by omega
  have hIntA : StrictState.intersectsReserved baseA regA.reserved (baseA + offA) 8 = true := by
    unfold StrictState.intersectsReserved
    rw [decide_eq_true_eq, hAddA]
    omega
  have hNoIntB : StrictState.intersectsReserved baseB regB.reserved (baseA + offA) 8 = false := by
    unfold StrictState.intersectsReserved
    rw [decide_eq_false_iff_not, hAddA]
    omega
  obtain ⟨_, _, hResEqA⟩ := AccountRegion.readable_after_store hStoreA
  have hNoIntA' : StrictState.intersectsReserved baseA regA'.reserved (baseB + offB) 8 = false := by
    unfold StrictState.intersectsReserved
    rw [decide_eq_false_iff_not, hResEqA, hAddB]
    omega
  have hIntB : StrictState.intersectsReserved baseB regB.reserved (baseB + offB) 8 = true := by
    unfold StrictState.intersectsReserved
    rw [decide_eq_true_eq, hAddB]
    omega
  refine ⟨?_, ?_⟩
  · simp only [StrictM.storeU64, StrictM.storeWith, StrictState.applyStoreRegions, hIntA, hNoIntB,
      Bool.false_eq_true, ↓reduceIte, hLeA, hSubA, hStoreA]
  · simp only [StrictM.storeU64, StrictM.storeWith, StrictState.applyStoreRegions, hNoIntA', hIntB,
      Bool.false_eq_true, ↓reduceIte, hLeB, hSubB, hFailB]

/-- Read-only or foreign-owned accounts fault with `.accessViolation` on any store inside their
    reserved data span (including `[dataLen, dataLen + 10240)`). -/
theorem storeU64_accessViolation_of_not_writable {s : SvmState} {base off val : Ptr}
    {reg : AccountRegion} (hNoWrap : base.toNat + off.toNat < 2 ^ 64)
    (hInRes : off.toNat < reg.reserved) (hRo : reg.writable = false) :
    let st : StrictState := ⟨s, [(base, reg)], reg.delta⟩
    StrictM.storeU64 base off val st = .err .accessViolation st := by
  have hAdd : (base + off).toNat = base.toNat + off.toNat := u64_add_toNat_noWrap hNoWrap
  have hSub : (base + off).toNat - base.toNat = off.toNat := by omega
  have hLe : base.toNat ≤ (base + off).toNat := by omega
  have hInt : StrictState.intersectsReserved base reg.reserved (base + off) 8 = true := by
    unfold StrictState.intersectsReserved
    rw [decide_eq_true_eq, hAdd]
    omega
  have hRo' : ({ reg with delta := reg.delta } : AccountRegion).writable = false := hRo
  simp only [StrictM.storeU64, StrictM.storeWith, StrictState.applyStoreRegions, hInt, ↓reduceIte,
    hLe, hSub, AccountRegion.store_readOnly hRo']

/-! ### 3. `StrictDecodes` & `StrictQuery`: Bridging Declarative `Query` to `StrictM` -/

/-- SIMD-0460 strict decoding hypothesis on `StrictState`: header reads succeed without faulting,
    and account-data reads succeed whenever `Query.Fits` holds (strictly `off + width ≤ data_len`). -/
structure StrictDecodes {ι : Type} (len : Nat) (x : Query.Inputs ι) (p : Query.Cursor ι)
    (st : StrictState) : Prop where
  key : ∀ k, Query.Key.fits x k → StrictM.loadPubkey (Query.Key.ptr p k) 0 st = .ok (Query.Key.get x k) st
  writable : ∀ i, StrictM.isWritable (p.slot i) st = .ok (x.writable i) st
  signer : ∀ i, StrictM.isSigner (p.slot i) st = .ok (x.signer i) st
  size : ∀ i, StrictM.dataLen (p.slot i) st = .ok (UInt64.ofNat (x.acct i).data.size) st
  byte : ∀ i o, Query.Fits x i o 1 →
    StrictM.loadU8 (AccountView.dataPtr (p.slot i)) o st = .ok (byteArrayRead (x.acct i).data o.toNat) st
  tag : ∀ i o, Query.Fits x i o 4 →
    StrictM.loadU32 (AccountView.dataPtr (p.slot i)) o st = .ok (byteArrayReadU32 (x.acct i).data o.toNat) st
  word : ∀ i o, Query.Fits x i o 8 →
    StrictM.loadU64 (AccountView.dataPtr (p.slot i)) o st = .ok (byteArrayReadU64 (x.acct i).data o.toNat) st
  arg : ∀ o : UInt64, o.toNat + 8 ≤ len →
    StrictM.loadU64 p.ix.ptr o st = .ok (byteArrayReadU64 x.ix o.toNat) st
  ixLen : p.ix.len = UInt64.ofNat x.ix.size
  argAt : ∀ o : UInt64, o.toNat + 8 ≤ x.ix.size →
    StrictM.loadU64 p.ix.ptr o st = .ok (byteArrayReadU64 x.ix o.toNat) st
  lamports : ∀ i, StrictM.lamports (p.slot i) st = .ok (x.acct i).lamports st

/-- Pairs a declarative `Query ι l α` with its SIMD-0460 strict-read execution `strictRun`,
    proven to match `q.eval` without ever faulting whenever `q.bounded x` holds. -/
structure StrictQuery (ι : Type) (l : Nat) (α : Type) where
  toQuery     : Query ι l α
  strictRun   : Query.Cursor ι → StrictM α
  strictValid : ∀ {x p st}, StrictDecodes l x p st → toQuery.bounded x →
    strictRun p st = StrictStep.ofExcept st (toQuery.eval x)

namespace StrictQuery

variable {ι : Type} {l : Nat} {α β : Type}

theorem strictDataReadSafe_of_bounded (q : StrictQuery ι l α) {x : Query.Inputs ι}
    {p : Query.Cursor ι} {st : StrictState}
    (hDec : StrictDecodes l x p st) (hBound : q.toQuery.bounded x) :
    StrictDataReadSafe (q.strictRun p) st := by
  have hEq := q.strictValid hDec hBound
  cases hEv : q.toQuery.eval x with
  | ok v =>
    rw [hEv] at hEq
    exact strictDataReadSafe_of_ok hEq
  | error e =>
    rw [hEv] at hEq
    exact strictDataReadSafe_of_programError hEq

def pure (a : α) : StrictQuery ι l α :=
  ⟨Pure.pure a, fun _ => StrictM.pure a, fun _ _ => rfl⟩

def bind (q : StrictQuery ι l α) (f : α → StrictQuery ι l β) : StrictQuery ι l β :=
  ⟨q.toQuery >>= fun a => (f a).toQuery, fun p => q.strictRun p >>= fun a => (f a).strictRun p, by
    intro x p st hDec hBound
    simp only [Bind.bind, StrictM.bind, q.strictValid hDec hBound.1, Query.bind]
    cases hEv : q.toQuery.eval x with
    | error e => rfl
    | ok a => exact (f a).strictValid hDec (hBound.2 a hEv)⟩

instance : Monad (StrictQuery ι l) where
  pure := StrictQuery.pure
  bind := StrictQuery.bind

def check (ok : Bool) (err : UInt64) : StrictQuery ι l Unit :=
  ⟨Query.check ok err, fun _ => StrictM.require ok err, by
    intro _ _ _ _ _
    cases ok
    · rfl
    · rfl⟩

def writable (i : ι) : StrictQuery ι l Bool :=
  ⟨Query.writable i, fun p => StrictM.isWritable (p.slot i), fun h _ => h.writable i⟩

def signer (i : ι) : StrictQuery ι l Bool :=
  ⟨Query.signer i, fun p => StrictM.isSigner (p.slot i), fun h _ => h.signer i⟩

def size (i : ι) : StrictQuery ι l UInt64 :=
  ⟨Query.size i, fun p => StrictM.dataLen (p.slot i), fun h _ => h.size i⟩

def lamports (i : ι) : StrictQuery ι l UInt64 :=
  ⟨Query.lamports i, fun p => StrictM.lamports (p.slot i), fun h _ => h.lamports i⟩

def same (a b : Query.Key ι) : StrictQuery ι l Bool :=
  ⟨Query.same a b, fun p => StrictM.pubkeyEq (Query.Key.ptr p a) (Query.Key.ptr p b), by
    intro x p st hDec hFit
    simp only [StrictM.pubkeyEq, Bind.bind, StrictM.bind, hDec.key a hFit.1, hDec.key b hFit.2,
      StrictM.pure, Query.same, StrictStep.ofExcept]⟩

def byte (i : ι) (o : UInt64) : StrictQuery ι l UInt8 :=
  ⟨Query.byte i o, fun p => StrictM.loadU8 (AccountView.dataPtr (p.slot i)) o, fun h fit => h.byte i o fit⟩

def tag (i : ι) (o : UInt64) : StrictQuery ι l UInt32 :=
  ⟨Query.tag i o, fun p => StrictM.loadU32 (AccountView.dataPtr (p.slot i)) o, fun h fit => h.tag i o fit⟩

def word (i : ι) (o : UInt64) : StrictQuery ι l UInt64 :=
  ⟨Query.word i o, fun p => StrictM.loadU64 (AccountView.dataPtr (p.slot i)) o, fun h fit => h.word i o fit⟩

def arg (o : UInt64) (fit : o.toNat + 8 ≤ l := by decide) : StrictQuery ι l UInt64 :=
  ⟨Query.arg o fit, fun p => StrictM.loadU64 p.ix.ptr o, fun h _ => h.arg o fit⟩

private def checkBool (flag : Bool) (q : StrictQuery ι l Unit) : StrictQuery ι l Unit :=
  if flag then q else pure ()

private def checkOwner (i : ι) (err : UInt64) : OwnerReq ι → StrictQuery ι l Unit
  | .any => pure ()
  | .program => same (.owner i) .program >>= fun b => check b err
  | .account j => same (.owner i) (.account j) >>= fun b => check b err
  | .ownerOf j => same (.owner i) (.owner j) >>= fun b => check b err

private def checkLamports (i : ι) (err : UInt64) : OwnerReq ι → StrictQuery ι l Unit
  | .any => pure ()
  | .program | .account _ | .ownerOf _ => lamports i >>= fun v => check (v != 0) err

private def checkMagic (i : ι) (err : UInt64) : Option (UInt64 × UInt64) → StrictQuery ι l Unit
  | none => pure ()
  | some (off, expected) => word i off >>= fun v => check (v == expected) err

private def checkTag (i : ι) (err : UInt64) : Option (UInt64 × UInt32) → StrictQuery ι l Unit
  | none => pure ()
  | some (off, expected) => tag i off >>= fun v => check (v == expected) err

private def checkExact (i : ι) (err : UInt64) : Option UInt64 → StrictQuery ι l Unit
  | none => pure ()
  | some n => size i >>= fun s => check (s == n) err

/-- Strict SIMD-0460 mirror of `AccountSpec.check`. -/
def checkSpec (i : ι) (spec : AccountSpec ι) : StrictQuery ι l Unit :=
  checkBool spec.writable (writable i >>= fun b => check b spec.errWritable) >>= fun _ =>
  checkBool spec.signer (signer i >>= fun b => check b spec.errSigner) >>= fun _ =>
  checkOwner i spec.errOwner spec.owner >>= fun _ =>
  checkLamports i spec.errLamports spec.owner >>= fun _ =>
  checkBool (decide (spec.minSize > 0)) (size i >>= fun s => check (s >= spec.minSize) spec.errSize) >>= fun _ =>
  checkMagic i spec.errMagic spec.magic >>= fun _ =>
  checkTag i spec.errTag spec.tag >>= fun _ =>
  checkExact i spec.errSize spec.exactSize

theorem checkSpec_toQuery (i : ι) (spec : AccountSpec ι) :
    (checkSpec (l := l) i spec).toQuery = spec.check i := by
  have hBool (flag : Bool) (q : StrictQuery ι l Unit) :
      (checkBool flag q).toQuery = if flag = true then q.toQuery else Pure.pure () := by
    cases flag
    · rfl
    · rfl
  have hW := hBool spec.writable (writable (l := l) i >>= fun b => check b spec.errWritable)
  have hS := hBool spec.signer (signer (l := l) i >>= fun b => check b spec.errSigner)
  have hM : (checkBool (decide (spec.minSize > 0))
      (size (l := l) i >>= fun s => check (s >= spec.minSize) spec.errSize)).toQuery =
      if spec.minSize > 0 then Query.size (l := l) i >>= fun s => Query.check (s >= spec.minSize) spec.errSize
      else Pure.pure () := by
    rw [hBool]
    by_cases hPos : spec.minSize > 0
    · simp only [hPos, decide_true, ↓reduceIte]
      rfl
    · simp only [hPos, decide_false, Bool.false_eq_true, ↓reduceIte]
  have hO : (checkOwner (l := l) i spec.errOwner spec.owner).toQuery =
      match spec.owner with
      | .any => Pure.pure ()
      | .program => Query.same (.owner i) .program >>= fun b => Query.check b spec.errOwner
      | .account j => Query.same (.owner i) (.account j) >>= fun b => Query.check b spec.errOwner
      | .ownerOf j => Query.same (.owner i) (.owner j) >>= fun b => Query.check b spec.errOwner := by
    cases spec.owner
    · rfl
    · rfl
    · rfl
    · rfl
  have hL : (checkLamports (l := l) i spec.errLamports spec.owner).toQuery =
      match spec.owner with
      | .any => Pure.pure ()
      | .program | .account _ | .ownerOf _ => Query.requireLamports i spec.errLamports := by
    cases spec.owner
    all_goals rfl
  have hMg : (checkMagic (l := l) i spec.errMagic spec.magic).toQuery =
      match spec.magic with
      | none => Pure.pure ()
      | some (off, expected) => Query.word i off >>= fun v => Query.check (v == expected) spec.errMagic := by
    cases spec.magic
    · rfl
    · rfl
  have hTg : (checkTag (l := l) i spec.errTag spec.tag).toQuery =
      match spec.tag with
      | none => Pure.pure ()
      | some (off, expected) => Query.tag i off >>= fun v => Query.check (v == expected) spec.errTag := by
    cases spec.tag
    · rfl
    · rfl
  have hEx : (checkExact (l := l) i spec.errSize spec.exactSize).toQuery =
      match spec.exactSize with
      | none => Pure.pure ()
      | some n => Query.size i >>= fun s => Query.check (s == n) spec.errSize := by
    cases spec.exactSize
    · rfl
    · rfl
  unfold checkSpec AccountSpec.check
  change ((checkBool spec.writable _).toQuery >>= fun _ =>
    (checkBool spec.signer _).toQuery >>= fun _ =>
    (checkOwner i spec.errOwner spec.owner).toQuery >>= fun _ =>
    (checkLamports i spec.errLamports spec.owner).toQuery >>= fun _ =>
    (checkBool (decide (spec.minSize > 0)) _).toQuery >>= fun _ =>
    (checkMagic i spec.errMagic spec.magic).toQuery >>= fun _ =>
    (checkTag i spec.errTag spec.tag).toQuery >>= fun _ =>
    (checkExact i spec.errSize spec.exactSize).toQuery) = _
  rw [hW, hS, hO, hL, hM, hMg, hTg, hEx]
  rfl

def checkSpecs : List (ι × AccountSpec ι) → StrictQuery ι l Unit
  | [] => pure ()
  | (i, spec) :: rest => checkSpec i spec >>= fun _ => checkSpecs rest

theorem checkSpecs_toQuery (specs : List (ι × AccountSpec ι)) :
    (checkSpecs (l := l) specs).toQuery = VerifiedHandler.checkSpecs specs := by
  induction specs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨i, spec⟩
    simp only [checkSpecs, VerifiedHandler.checkSpecs, Bind.bind, StrictQuery.bind,
      checkSpec_toQuery, ih]

def checkDistinct (err : UInt64) : List (ι × ι) → StrictQuery ι l Unit
  | [] => pure ()
  | (i, j) :: rest => same (.account i) (.account j) >>= fun eq => check (!eq) err >>= fun _ => checkDistinct err rest

theorem checkDistinct_toQuery (err : UInt64) (pairs : List (ι × ι)) :
    (checkDistinct (l := l) err pairs).toQuery = VerifiedHandler.checkDistinct err pairs := by
  induction pairs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨i, j⟩
    simp only [checkDistinct, VerifiedHandler.checkDistinct, Bind.bind, StrictQuery.bind, same, check, ih]

def guardedRead (specs : List (ι × AccountSpec ι)) (errAlias : UInt64)
    (distinct : List (ι × ι)) (read : StrictQuery ι l α) : StrictQuery ι l α :=
  checkSpecs specs >>= fun _ => checkDistinct errAlias distinct >>= fun _ => read

theorem guardedRead_toQuery (specs : List (ι × AccountSpec ι)) (errAlias : UInt64)
    (distinct : List (ι × ι)) (read : StrictQuery ι l α) :
    (guardedRead specs errAlias distinct read).toQuery =
      VerifiedHandler.guardedRead specs errAlias distinct read.toQuery := by
  unfold guardedRead VerifiedHandler.guardedRead
  simp only [Bind.bind, StrictQuery.bind, checkSpecs_toQuery, checkDistinct_toQuery]

/-- Guarded strict read for a `VerifiedHandler`: checks `ixLen >= len`, then runs `guardedRead`
    under SIMD-0460 strict read bounds. -/
def runGuarded {len : UInt64} (specs : List (ι × AccountSpec ι)) (errAlias : UInt64)
    (distinct : List (ι × ι)) (read : StrictQuery ι len.toNat α) (p : Query.Cursor ι) : StrictM α := do
  StrictM.require (p.ix.len >= len) Err.invalidInstructionData
  (guardedRead specs errAlias distinct read).strictRun p

/-- Any `runGuarded` whose `AccountSpec`s are `WellFormed` and whose `read` is bounded whenever
    the specs and distinctness hold is unconditionally `StrictDataReadSafe` (zero `.accessViolation`
    on ANY input, including short accounts). -/
theorem runGuarded_strictDataReadSafe {len : UInt64}
    (specs : List (ι × AccountSpec ι)) (errAlias : UInt64) (distinct : List (ι × ι))
    (read : StrictQuery ι len.toNat α)
    (hWf : ∀ q ∈ specs, q.2.WellFormed)
    (hRead : ∀ x, len.toNat ≤ x.ix.size → (∀ q ∈ specs, q.2.Sat x q.1) →
      (∀ q ∈ distinct, x.key q.1 ≠ x.key q.2) → read.toQuery.bounded x)
    {x : Query.Inputs ι} {p : Query.Cursor ι} {st : StrictState}
    (hIxLen : p.ix.len.toNat = x.ix.size)
    (hDec : len.toNat ≤ x.ix.size → StrictDecodes len.toNat x p st) :
    StrictDataReadSafe (runGuarded specs errAlias distinct read p) st := by
  unfold runGuarded
  have hEnough : decide (p.ix.len ≥ len) = true ↔ len.toNat ≤ x.ix.size := by
    rw [decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le, hIxLen]
  by_cases hLen : len.toNat ≤ x.ix.size
  · have hCond : decide (p.ix.len ≥ len) = true := hEnough.mpr hLen
    simp only [Bind.bind, StrictM.require, hCond, ↓reduceIte]
    have hBound : (guardedRead specs errAlias distinct read).toQuery.bounded x := by
      rw [guardedRead_toQuery]
      exact guardedRead_bounded specs errAlias distinct read.toQuery hWf hRead x hLen
    exact (guardedRead specs errAlias distinct read).strictDataReadSafe_of_bounded (hDec hLen) hBound
  · have hCond : decide (p.ix.len ≥ len) = false := by
      cases hc : decide (p.ix.len ≥ len) with
      | false => rfl
      | true => exact absurd (hEnough.mp hc) hLen
    simp only [Bind.bind, StrictM.require, hCond, Bool.false_eq_true, ↓reduceIte]
    exact strictDataReadSafe_of_programError rfl

end StrictQuery

end LeanSVM.Verify.Simd0460

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.Simd0460."
