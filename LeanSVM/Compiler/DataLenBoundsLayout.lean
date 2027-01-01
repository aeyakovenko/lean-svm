/-
  LeanSVM.Compiler.DataLenBoundsLayout
  Dynamic SIMD-0460 account-region layout (`SlotLayout.curDataLen`, `liveRegion`, `liveRegions`),
  `AccountDataAccessInBounds` / `StmtAccessInBounds` (covering direct IR loads/stores AND
  memory-reading/stack-writing syscalls), and the meaning of walk facts
  (`aeyakovenko/lean-svm#136`).
-/
import LeanSVM.Compiler.DataLenBoundsVC
import LeanSVM.Compiler.LowerIRBridge
import LeanSVM.Verify.Simd0460

set_option autoImplicit false

namespace LeanSVM.Compiler.DataLenBounds

open LeanSVM LeanSVM.SBPF LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.Proofs LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.LowerIRBridge

/-! ### 1. SIMD-0460 Account-Data Bounds Predicate -/

/-- An access `[addr, addr + width)` is SIMD-0460 account-data in-bounds iff whenever it
    intersects any account region's reserved span `[dataPtr, dataPtr + reg.reserved)`, it lies
    strictly within `[dataPtr, dataPtr + reg.mapped)`, never touching the 10 KiB growth reserve. -/
def AccountDataAccessInBounds (regions : List (Ptr × AccountRegion)) (addr : Ptr)
    (width : Nat) : Prop :=
  ∀ entry ∈ regions,
    Simd0460.StrictState.intersectsReserved entry.1 entry.2.reserved addr width = true →
    entry.1.toNat ≤ addr.toNat ∧
    addr.toNat + width ≤ entry.1.toNat + entry.2.mapped

theorem accountDataAccessInBounds_iff_checkReadRegions
    (regions : List (Ptr × AccountRegion)) (addr : Ptr) (width : Nat) :
    AccountDataAccessInBounds regions addr width ↔
      Simd0460.StrictState.checkReadRegions regions addr width = true := by
  rw [Simd0460.StrictState.checkReadRegions_true_iff]
  constructor
  · intro h entry hMem hInt
    have ⟨hLo, hHi⟩ := h entry hMem hInt
    refine ⟨hLo, (AccountRegion.load_iff ..).mpr ?_⟩
    omega
  · intro h entry hMem hInt
    have ⟨hLo, hLoad⟩ := h entry hMem hInt
    have hFit := (AccountRegion.load_iff ..).mp hLoad
    exact ⟨hLo, by omega⟩

/-- Memory-access safety predicate for a single IR statement executed at `st`.
    Covers all 6 direct IR memory instructions AND memory-reading (`sol_log_`,
    `sol_set_return_data`) / stack-writing (`sol_get_clock_sysvar`, `sol_get_rent_sysvar`)
    syscalls. Pure scalar syscalls read/write no memory, and CPI memory safety is enforced by
    Agave `sysInvokeSignedC` and post-CPI re-validation after `scrubDataLen`. -/
def StmtAccessInBounds (regions : List (Ptr × AccountRegion)) (st : IRState) : Stmt → Prop
  | .load sz _ base off =>
    AccountDataAccessInBounds regions (st.vregs base + signExt16 off) (rodataStride sz)
  | .store sz base off _ =>
    AccountDataAccessInBounds regions (st.vregs base + signExt16 off) (rodataStride sz)
  | .storeImm sz base off _ =>
    AccountDataAccessInBounds regions (st.vregs base + signExt16 off) (rodataStride sz)
  | .loadStack sz _ off =>
    AccountDataAccessInBounds regions (st.stackPtr + signExt16 off) (rodataStride sz)
  | .storeStack sz off _ =>
    AccountDataAccessInBounds regions (st.stackPtr + signExt16 off) (rodataStride sz)
  | .storeStackImm sz off _ =>
    AccountDataAccessInBounds regions (st.stackPtr + signExt16 off) (rodataStride sz)
  | .syscall _ sym args =>
    if isMemReadSyscall sym then
      ∃ (h1 : 1 < args.size),
        AccountDataAccessInBounds regions (st.vregs args[0]) (st.vregs args[1]).toNat
    else if isStackOutSyscall sym then
      ∃ (h0 : 0 < args.size),
        AccountDataAccessInBounds regions (st.vregs args[0])
          (if sym == "sol_get_clock_sysvar" then 40 else 24)
    else True
  | _ => True

/-! ### 2. Concrete Account-Slot Layout & Dynamic Live Data-Length -/

/-- Immutable serialized geometry of one non-duplicate account slot. Its runtime data length
    `curDataLen mem` is read dynamically from live memory `[basePtr + 80..88)`. -/
structure SlotLayout where
  basePtr     : Ptr
  initDataLen : Nat
  reserved    : Nat
  writable    : Bool := true
  delta       : Int := 0
  hLeRes      : initDataLen ≤ reserved
  hGeLo       : ACC_MEM_LO.toNat ≤ basePtr.toNat
  hNoWrap     : basePtr.toNat + 88 + max reserved maxTrackedDataOff.toNat + 1024 < 2 ^ 64

def SlotLayout.dataPtr (s : SlotLayout) : Ptr := s.basePtr + ABI.accDataOffset

/-- Dynamic runtime account data length read from `[s.basePtr + 80..88)` in live memory `mem`. -/
def SlotLayout.curDataLen (s : SlotLayout) (mem : UInt64 → UInt8) : Nat :=
  (loadBytes mem (s.basePtr + ABI.accDataLenOffset) .b8).toNat

/-- Live SIMD-0460 `AccountRegion` for slot `s` under current memory `mem`. -/
def SlotLayout.liveRegion (s : SlotLayout) (mem : UInt64 → UInt8) : AccountRegion :=
  { mapped := s.curDataLen mem
    reserved := s.reserved
    writable := s.writable
    delta := s.delta }

theorem SlotLayout.dataPtr_toNat (s : SlotLayout) :
    s.dataPtr.toNat = s.basePtr.toNat + 88 := by
  unfold SlotLayout.dataPtr
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hNw := s.hNoWrap
  rw [UInt64.toNat_add, h88, Nat.mod_eq_of_lt (by omega)]

/-- Complete concrete memory layout of a serialized Solana transaction input.  Every stack frame ends
    below `stackTop`; a certificate that bounds the bytes of `alloc` needs it at or below `stackCell`. -/
structure DataLenLayout where
  inputBase  : Ptr
  slots      : List SlotLayout
  ixBase     : Ptr
  rodataBase : Ptr
  hInputGe   : ACC_MEM_LO.toNat ≤ inputBase.toNat
  hInputNW   : inputBase.toNat + 16 < 2 ^ 64
  hSlot0     : ∀ (s0 : SlotLayout), slots[0]? = some s0 → s0.basePtr = inputBase + 8
  hSlotStep  : ∀ (k : Nat) (sk sn : SlotLayout), slots[k]? = some sk → slots[k + 1]? = some sn →
    sn.basePtr = sk.basePtr + ((UInt64.ofNat sk.initDataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask)
  hDisjSlots : ∀ (i j : Nat) (si sj : SlotLayout),
    slots[i]? = some si → slots[j]? = some sj → i ≠ j →
    si.basePtr.toNat + 88 + si.reserved ≤ sj.basePtr.toNat ∨
    sj.basePtr.toNat + 88 + sj.reserved ≤ si.basePtr.toNat
  hInputDisj : ∀ (s : SlotLayout), s ∈ slots → inputBase.toNat + 8 ≤ s.basePtr.toNat
  ixLen      : Nat
  hIxLen     : ixLen < 2 ^ 64
  hNumLt     : slots.length < 2 ^ 64
  hIxGe      : inputBase.toNat + 16 ≤ ixBase.toNat
  hIxEnd     : ixBase = match slots.getLast? with
    | none => inputBase + 16
    | some s => s.basePtr +
        ((UInt64.ofNat s.initDataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask) + 8
  hIxNW      : ixBase.toNat + maxTrackedIxOff.toNat + 65536 < 2 ^ 64
  hIxDisj    : ∀ (s : SlotLayout), s ∈ slots → s.basePtr.toNat + 88 + s.reserved + 8 ≤ ixBase.toNat
  hProgNW    : ixBase.toNat + ixLen + 1024 < 2 ^ 64
  hRodataLo  : rodataBase.toNat + 2 ^ 32 + maxTrackedRodataOff.toNat + 1024 ≤ ACC_MEM_LO.toNat
  stackTop   : Nat := ACC_MEM_LO.toNat
  hStackTop  : stackTop ≤ ACC_MEM_LO.toNat := by decide

/-- A certificate that bounds the bytes of `alloc` has at most 32 nested calls. -/
theorem checkDataLenBounds_rank {cert : DataLenBoundsCert} {prog : Program} {n : Nat}
    (h : checkDataLenBounds cert prog = true) (hUsed : cert.entry.paramUsed = some n) :
    cert.entry.rank ≤ 32 := by
  simp only [checkDataLenBounds, checkEntryAbi, hUsed, Bool.and_eq_true] at h
  exact of_decide_eq_true h.1.1.1.2

/-- The count in `stackCell` of the bytes `alloc` has taken is at most `n`, and no frame reaches the cell. -/
def DataLenLayout.UsedBound (layout : DataLenLayout) (mem : UInt64 → UInt8) (n : Nat) : Prop :=
  layout.stackTop ≤ stackCell.toNat ∧ (loadBytes mem stackCell .b8).toNat ≤ n

/-- With no accounts, instruction data follows the account count and `ix_len`. -/
theorem DataLenLayout.ixBase_of_empty (layout : DataLenLayout) (h : layout.slots.length = 0) :
    layout.ixBase = layout.inputBase + 16 := by
  have hNil : layout.slots = [] := List.eq_nil_of_length_eq_zero h
  rw [layout.hIxEnd, hNil]
  rfl

/-- `ix_len` sits one stride past the last account slot. -/
theorem DataLenLayout.ixBase_of_last (layout : DataLenLayout) {k : Nat} {sk : SlotLayout}
    (hk : layout.slots[k]? = some sk) (hLast : k + 1 = layout.slots.length) :
    layout.ixBase = sk.basePtr +
      ((UInt64.ofNat sk.initDataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask) + 8 := by
  have hL : layout.slots.getLast? = some sk := by
    rw [List.getLast?_eq_getElem?, ← hLast, Nat.add_sub_cancel]
    exact hk
  rw [layout.hIxEnd, hL]

/-- Live SIMD-0460 `(dataPtr, AccountRegion)` table derived from `layout` and live memory `mem`. -/
def DataLenLayout.liveRegions (layout : DataLenLayout) (mem : UInt64 → UInt8) :
    List (Ptr × AccountRegion) :=
  layout.slots.map fun s => (s.dataPtr, s.liveRegion mem)

/-- Every slot's dynamic `curDataLen mem` lies within its reserved buffer capacity `s.reserved`.
    Preserved by Solana CPI (`cpiDataLensValid`: `newLen ≤ origLen + 10240`). -/
def DataLenLayout.LiveBoundsIntact (layout : DataLenLayout) (mem : UInt64 → UInt8) : Prop :=
  ∀ s ∈ layout.slots, s.curDataLen mem ≤ s.reserved

/-- Before any CPI runs, every slot's duplicate-marker byte is `0xff` (no duplicate accounts) and
    its serialized `data_len` field equals `s.initDataLen`. -/
def DataLenLayout.InitHeadersIntact (layout : DataLenLayout) (mem : UInt64 → UInt8) : Prop :=
  ∀ s ∈ layout.slots,
    loadBytes mem (s.basePtr + ABI.accDataLenOffset) .b8 = UInt64.ofNat s.initDataLen ∧
    loadBytes mem s.basePtr .b1 = 255

/-- The serialized account count at `[input]` and `ix_len` at `[ixBase - 8]` are as serialized. -/
def DataLenLayout.IxHeadersIntact (layout : DataLenLayout) (mem : UInt64 → UInt8) : Prop :=
  loadBytes mem layout.inputBase .b8 = UInt64.ofNat layout.slots.length ∧
  loadBytes mem (layout.ixBase - 8) .b8 = UInt64.ofNat layout.ixLen

/-- Two memories agree on every slot's serialized `data_len` header `[s.basePtr + 80..88)` and
    duplicate-marker byte, on the account count and on `ix_len`. -/
def DataLenLayout.HeadersAgree (layout : DataLenLayout) (m1 m2 : UInt64 → UInt8) : Prop :=
  (∀ s ∈ layout.slots,
    loadBytes m2 (s.basePtr + ABI.accDataLenOffset) .b8 =
      loadBytes m1 (s.basePtr + ABI.accDataLenOffset) .b8 ∧
    loadBytes m2 s.basePtr .b1 = loadBytes m1 s.basePtr .b1) ∧
  loadBytes m2 layout.inputBase .b8 = loadBytes m1 layout.inputBase .b8 ∧
  loadBytes m2 (layout.ixBase - 8) .b8 = loadBytes m1 (layout.ixBase - 8) .b8

theorem DataLenLayout.HeadersAgree.refl (layout : DataLenLayout) (m : UInt64 → UInt8) :
    layout.HeadersAgree m m :=
  ⟨fun _ _ => ⟨rfl, rfl⟩, rfl, rfl⟩

theorem DataLenLayout.ixHeaders_of_agree {layout : DataLenLayout} {m1 m2 : UInt64 → UInt8}
    (hAg : layout.HeadersAgree m1 m2) (h : layout.IxHeadersIntact m1) : layout.IxHeadersIntact m2 :=
  ⟨hAg.2.1.trans h.1, hAg.2.2.trans h.2⟩

theorem DataLenLayout.ixBase_sub_toNat (layout : DataLenLayout) :
    (layout.ixBase - 8).toNat = layout.ixBase.toNat - 8 := by
  have h := layout.hIxGe
  have h8 : (8 : UInt64).toNat = 8 := rfl
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h8]

theorem DataLenLayout.liveBounds_of_init {layout : DataLenLayout} {mem : UInt64 → UInt8}
    (hInit : layout.InitHeadersIntact mem) : layout.LiveBoundsIntact mem := by
  intro s hs
  unfold SlotLayout.curDataLen
  rw [(hInit s hs).1]
  have hNW := s.hNoWrap
  have hLe := s.hLeRes
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  exact hLe

/-- Per-host CPI boundedness contract: any `sol_invoke_signed_c` invocation running with the
    initial host's `cpiHandler` keeps every slot's resized `curDataLen` within `s.reserved`
    (allowing legitimate account resizes such as `165 -> 100` or `165 -> 200`). Not needed at all
    for CPI-free programs (`checkDataLenBounds_sound_no_cpi`). -/
def CpiHostBounded (layout : DataLenLayout) (h0 : SvmMeta) : Prop :=
  ∀ args mem (md : SvmMeta) rv mem' md',
    md.cpiHandler = h0.cpiHandler →
    solanaSyscallSem.call "sol_invoke_signed_c" args mem md = some (rv, mem', md') →
    layout.LiveBoundsIntact mem →
    layout.LiveBoundsIntact mem'

/-- Valid initial memory and stack matching `serializeTx` and `cert`. -/
structure ValidDataLenMemState (cert : DataLenBoundsCert) (layout : DataLenLayout)
    (prog : Program) (x : Input) : Prop where
  hMinSlots  : cert.minSlots ≤ layout.slots.length
  hHeaders   : layout.InitHeadersIntact x.initMem
  hIxHeaders : layout.IxHeadersIntact x.initMem
  hInputPtr  : x.ptr = layout.inputBase
  hRodata    : x.rodataBase = layout.rodataBase
  hStackLo   : 65536 ≤ x.initStackSp.toNat
  hStackHi   : x.initStackSp.toNat + 4096 * cert.entry.rank + 66560 ≤ layout.stackTop
  hUsed      : ∀ n, cert.entry.paramUsed = some n → layout.UsedBound x.initMem n := by
    exact fun _ h => nomatch h

/-- Entry state for certificates that only take the input pointer (`initCursor`). -/
structure ValidDataLenEntryState (cert : DataLenBoundsCert) (layout : DataLenLayout)
    (prog : Program) (x : Input) : Prop extends ValidDataLenMemState cert layout prog x where
  hStdAbi    : usesIxParam cert = false := by rfl

/-! ### 3. Walk-Fact Semantics -/

/-- `v` is boundary `i` of the walk: the header of slot `i`, or `ix_len` when `i` is the account
    count. -/
def AtBoundary (layout : DataLenLayout) (i : Nat) (v : UInt64) : Prop :=
  (∃ s, layout.slots[i]? = some s ∧ v = s.basePtr) ∨
  (i = layout.slots.length ∧ v = layout.ixBase - 8)

/-- Meaning of a walk fact about a register holding `v`, with `vr` the register file. -/
def WalkHolds (layout : DataLenLayout) (vr : VReg → UInt64) (v : UInt64) : WalkFact → Prop
  | .first k => AtBoundary layout k v
  | .numDec k => v.toNat + k = layout.slots.length
  | .cur r => (vr r).toNat ≤ layout.slots.length ∧
      AtBoundary layout (layout.slots.length - (vr r).toNat) v
  | .slot r => 0 < (vr r).toNat ∧ (vr r).toNat ≤ layout.slots.length ∧
      ∃ s, layout.slots[layout.slots.length - (vr r).toNat]? = some s ∧ v = s.basePtr
  | .len r => 0 < (vr r).toNat ∧ (vr r).toNat ≤ layout.slots.length ∧
      ∃ s, layout.slots[layout.slots.length - (vr r).toNat]? = some s ∧
        v = UInt64.ofNat s.initDataLen
  | .strideU r => 0 < (vr r).toNat ∧ (vr r).toNat ≤ layout.slots.length ∧
      ∃ s, layout.slots[layout.slots.length - (vr r).toNat]? = some s ∧
        v = UInt64.ofNat s.initDataLen + ABI.accStrideRoundAdd
  | .stride r => 0 < (vr r).toNat ∧ (vr r).toNat ≤ layout.slots.length ∧
      ∃ s, layout.slots[layout.slots.length - (vr r).toNat]? = some s ∧
        v = (UInt64.ofNat s.initDataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask
  | .next r => 0 < (vr r).toNat ∧ (vr r).toNat ≤ layout.slots.length ∧
      AtBoundary layout (layout.slots.length - (vr r).toNat + 1) v
  | .dec r => v = vr r - 1

end LeanSVM.Compiler.DataLenBounds
