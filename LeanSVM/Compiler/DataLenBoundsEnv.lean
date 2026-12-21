/-
  LeanSVM.Compiler.DataLenBoundsEnv
  Dynamic SIMD-0460 account-region layout (`SlotLayout.curDataLen`, `liveRegion`, `liveRegions`),
  `AccountDataAccessInBounds` / `StmtAccessInBounds` (covering direct IR loads/stores AND
  memory-reading/stack-writing syscalls), and abstract environment semantics (`PtrKindHolds`,
  `DataLenEnvHolds`) for `checkDataLenBounds` (`aeyakovenko/lean-svm#136`).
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

/-- Complete concrete memory layout of a serialized Solana transaction input. -/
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
  hRodataLo  : rodataBase.toNat + 2 ^ 32 + maxTrackedRodataOff.toNat + 1024 ≤ ACC_MEM_LO.toNat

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

/-- Before any CPI runs, every slot's serialized `data_len` field equals `s.initDataLen`. -/
def DataLenLayout.InitHeadersIntact (layout : DataLenLayout) (mem : UInt64 → UInt8) : Prop :=
  ∀ s ∈ layout.slots, loadBytes mem (s.basePtr + ABI.accDataLenOffset) .b8 = UInt64.ofNat s.initDataLen

/-- The serialized account count at `[input]` and `ix_len` at `[ixBase - 8]` are as serialized. -/
def DataLenLayout.IxHeadersIntact (layout : DataLenLayout) (mem : UInt64 → UInt8) : Prop :=
  loadBytes mem layout.inputBase .b8 = UInt64.ofNat layout.slots.length ∧
  loadBytes mem (layout.ixBase - 8) .b8 = UInt64.ofNat layout.ixLen

/-- Two memories agree on every slot's serialized `data_len` header `[s.basePtr + 80..88)`, on the
    account count and on `ix_len`. -/
def DataLenLayout.HeadersAgree (layout : DataLenLayout) (m1 m2 : UInt64 → UInt8) : Prop :=
  (∀ s ∈ layout.slots,
    loadBytes m2 (s.basePtr + ABI.accDataLenOffset) .b8 =
      loadBytes m1 (s.basePtr + ABI.accDataLenOffset) .b8) ∧
  loadBytes m2 layout.inputBase .b8 = loadBytes m1 layout.inputBase .b8 ∧
  loadBytes m2 (layout.ixBase - 8) .b8 = loadBytes m1 (layout.ixBase - 8) .b8

theorem DataLenLayout.HeadersAgree.refl (layout : DataLenLayout) (m : UInt64 → UInt8) :
    layout.HeadersAgree m m :=
  ⟨fun _ _ => rfl, rfl, rfl⟩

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
  rw [hInit s hs]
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
  hStackHi   : x.initStackSp.toNat + 4096 * cert.entry.rank + 66560 ≤ ACC_MEM_LO.toNat

/-- Entry state for certificates that only take the input pointer (`initCursor`). -/
structure ValidDataLenEntryState (cert : DataLenBoundsCert) (layout : DataLenLayout)
    (prog : Program) (x : Input) : Prop extends ValidDataLenMemState cert layout prog x where
  hStdAbi    : usesIxParam cert = false := by rfl

/-! ### 3. Association-List & Environment Semantics -/

theorem assocGet_set_same {α β : Type} [BEq α] [LawfulBEq α]
    (xs : List (α × β)) (k : α) (v : β) : assocGet (assocSet xs k v) k = some v := by
  simp [assocSet, assocGet]

private theorem assocGet_filter_key {α β : Type} [BEq α] [LawfulBEq α]
    (xs : List (α × β)) (k k' : α) :
    assocGet (xs.filter (fun p => !(p.1 == k))) k' =
      if k' == k then none else assocGet xs k' := by
  induction xs with
  | nil =>
    split
    all_goals rfl
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    by_cases hak : a = k
    · subst hak
      simp only [List.filter, beq_self_eq_true, Bool.not_true, ih]
      by_cases hk : k' = a
      · subst hk
        simp
      · have hfk : (k' == a) = false := beq_eq_false_iff_ne.mpr hk
        have hfa : (a == k') = false := beq_eq_false_iff_ne.mpr (Ne.symm hk)
        simp [assocGet, hfk, hfa]
    · have h1 : (a == k) = false := beq_eq_false_iff_ne.mpr hak
      simp only [List.filter, h1, Bool.not_false, assocGet]
      by_cases hak' : a = k'
      · subst hak'
        simp [h1]
      · have h2 : (a == k') = false := beq_eq_false_iff_ne.mpr hak'
        simp [h2, ih]

theorem assocGet_set_ne {α β : Type} [BEq α] [LawfulBEq α]
    (xs : List (α × β)) (k k' : α) (v : β) (hne : k' ≠ k) :
    assocGet (assocSet xs k v) k' = assocGet xs k' := by
  have h1 : (k == k') = false := beq_eq_false_iff_ne.mpr (Ne.symm hne)
  have h2 : (k' == k) = false := beq_eq_false_iff_ne.mpr hne
  simp [assocSet, assocGet, h1, assocGet_filter_key, h2]

theorem assocGet_erase_same {α β : Type} [BEq α] [LawfulBEq α]
    (xs : List (α × β)) (k : α) : assocGet (assocErase xs k) k = none := by
  simp [assocErase, assocGet_filter_key]

theorem assocGet_erase_ne {α β : Type} [BEq α] [LawfulBEq α]
    (xs : List (α × β)) (k k' : α) (hne : k' ≠ k) :
    assocGet (assocErase xs k) k' = assocGet xs k' := by
  have h2 : (k' == k) = false := beq_eq_false_iff_ne.mpr hne
  simp [assocErase, assocGet_filter_key, h2]

theorem assocGet_some_mem {α β : Type} [BEq α] [LawfulBEq α]
    {xs : List (α × β)} {k : α} {v : β} (h : assocGet xs k = some v) : (k, v) ∈ xs := by
  induction xs with
  | nil => simp [assocGet] at h
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [assocGet] at h
    split at h
    · rename_i heq
      have ha : a = k := eq_of_beq heq
      cases h
      subst ha
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem assocGet_map_same_key {α β : Type} [BEq α] [LawfulBEq α]
    (xs : List (α × β)) (f : β → β) (k : α) :
    assocGet (xs.map fun p => (p.1, f p.2)) k = (assocGet xs k).map f := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [List.map_cons, assocGet]
    by_cases h : (a == k) = true
    · simp [h]
    · simp [h, ih]

theorem getReg_setReg_same (env : DataLenEnv) (r : VReg) (k : PtrKind) :
    (env.setReg r k).getReg r = k := by
  cases k
  all_goals simp [DataLenEnv.setReg, DataLenEnv.getReg, assocGet_set_same, assocGet_erase_same]

theorem getReg_setReg_ne (env : DataLenEnv) (r r' : VReg) (k : PtrKind) (h : r' ≠ r) :
    (env.setReg r k).getReg r' = env.getReg r' := by
  cases k
  all_goals simp [DataLenEnv.setReg, DataLenEnv.getReg, assocGet_set_ne _ _ _ _ h,
    assocGet_erase_ne _ _ _ h]

theorem getMinLen_setReg (env : DataLenEnv) (r : VReg) (k : PtrKind) (s : Nat) :
    (env.setReg r k).getMinLen s = env.getMinLen s := by
  cases k
  all_goals rfl

theorem ixMin_setReg (env : DataLenEnv) (r : VReg) (k : PtrKind) :
    (env.setReg r k).ixMin = env.ixMin := by
  cases k
  all_goals rfl

theorem numAccs_setReg (env : DataLenEnv) (r : VReg) (k : PtrKind) :
    (env.setReg r k).numAccs = env.numAccs := by
  cases k
  all_goals rfl

theorem preCpi_setReg (env : DataLenEnv) (r : VReg) (k : PtrKind) :
    (env.setReg r k).preCpi = env.preCpi := by
  cases k
  all_goals rfl

/-- Concrete semantics of a `PtrKind` relative to `layout` and live memory `mem`. -/
def PtrKindHolds (layout : DataLenLayout) (mem : UInt64 → UInt8) (v : UInt64) : PtrKind → Prop
  | .inputPtr => v = layout.inputBase
  | .slotBase slot => ∃ s, layout.slots[slot]? = some s ∧ v = s.basePtr
  | .slotData slot off =>
    ∃ s, layout.slots[slot]? = some s ∧ -88 ≤ off ∧ off ≤ maxTrackedDataOff ∧
      (v.toNat : Int) = (s.basePtr.toNat : Int) + 88 + off
  | .slotDataLen slot =>
    ∃ s, layout.slots[slot]? = some s ∧ v = loadBytes mem (s.basePtr + ABI.accDataLenOffset) .b8
  | .slotStrideUnaligned slot =>
    ∃ s, layout.slots[slot]? = some s ∧ v = UInt64.ofNat s.initDataLen + ABI.accStrideRoundAdd
  | .slotStride slot =>
    ∃ s, layout.slots[slot]? = some s ∧
      v = (UInt64.ofNat s.initDataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask
  | .ixData off =>
    -8 ≤ off ∧ off ≤ maxTrackedIxOff ∧ (v.toNat : Int) = (layout.ixBase.toNat : Int) + off
  | .ixLen => v = UInt64.ofNat layout.ixLen
  | .numAccs => v = UInt64.ofNat layout.slots.length
  | .stackPtr =>
    32768 ≤ v.toNat ∧ v.toNat + 33792 ≤ ACC_MEM_LO.toNat
  | .rodataPtr =>
    v.toNat + maxTrackedRodataOff.toNat + 1024 ≤ ACC_MEM_LO.toNat
  | .constVal c => v = c
  | .cmpLen op slot bound =>
    ∃ s, layout.slots[slot]? = some s ∧
      v = (if op.evalU64 (loadBytes mem (s.basePtr + ABI.accDataLenOffset) .b8) bound then 1 else 0)
  | .unknown => True

theorem ptrKindLe_sound {layout : DataLenLayout} {mem : UInt64 → UInt8} {v : UInt64}
    {a b : PtrKind} (hle : PtrKind.le a b = true) (ha : PtrKindHolds layout mem v a) :
    PtrKindHolds layout mem v b := by
  cases b with
  | unknown => trivial
  | _ =>
    simp only [PtrKind.le, decide_eq_true_eq] at hle
    subst hle
    exact ha

theorem ptrKindHolds_of_not_depends {layout : DataLenLayout} {m1 m2 : UInt64 → UInt8}
    {v : UInt64} {k : PtrKind} (hnd : k.dependsOnDataLen = false)
    (h : PtrKindHolds layout m1 v k) : PtrKindHolds layout m2 v k := by
  cases k
  all_goals first | exact h | cases hnd

theorem ptrKindHolds_of_headersAgree {layout : DataLenLayout} {m1 m2 : UInt64 → UInt8}
    {v : UInt64} {k : PtrKind} (hAg : layout.HeadersAgree m1 m2)
    (h : PtrKindHolds layout m1 v k) : PtrKindHolds layout m2 v k := by
  cases k with
  | slotDataLen slot =>
    rcases h with ⟨s, hs, hv⟩
    exact ⟨s, hs, by rw [hAg.1 s (List.mem_of_getElem? hs), hv]⟩
  | cmpLen op slot bound =>
    rcases h with ⟨s, hs, hv⟩
    exact ⟨s, hs, by rw [hAg.1 s (List.mem_of_getElem? hs), hv]⟩
  | inputPtr | slotBase _ | slotData _ _ | slotStrideUnaligned _ | slotStride _
  | ixData _ | ixLen | numAccs | stackPtr | rodataPtr | constVal _ | unknown => exact h

/-- Concrete `IRState` models abstract `DataLenEnv` under `layout`. -/
structure DataLenEnvHolds (layout : DataLenLayout) (env : DataLenEnv) (st : IRState) : Prop where
  hLive   : layout.LiveBoundsIntact st.mem
  hPreCpi : env.preCpi = true → layout.InitHeadersIntact st.mem
  hRegs   : ∀ r, PtrKindHolds layout st.mem (st.vregs r) (env.getReg r)
  hMinLen : ∀ slot s, layout.slots[slot]? = some s → env.getMinLen slot ≤ s.curDataLen st.mem
  hIxPre  : env.preCpi = true → layout.IxHeadersIntact st.mem
  hIxMin  : env.ixMin ≤ layout.ixLen
  hNum    : ∀ n, env.numAccs = some n → layout.slots.length = n

theorem dataLenEnv_setReg_sound {layout : DataLenLayout} {env : DataLenEnv} {st : IRState}
    {d : VReg} {v : UInt64} {k : PtrKind}
    (hEnv : DataLenEnvHolds layout env st) (hk : PtrKindHolds layout st.mem v k) :
    DataLenEnvHolds layout (env.setReg d k) (st.setVReg d v) where
  hLive := hEnv.hLive
  hPreCpi := fun hp => hEnv.hPreCpi (by rwa [preCpi_setReg] at hp)
  hRegs := fun r => by
    by_cases hr : r = d
    · subst hr
      rw [IRState.setVReg_same, getReg_setReg_same]
      exact hk
    · rw [IRState.setVReg_ne st d r v hr, getReg_setReg_ne env d r k hr]
      exact hEnv.hRegs r
  hMinLen := fun slot s hs => by
    rw [getMinLen_setReg]
    exact hEnv.hMinLen slot s hs
  hIxPre := fun hp => hEnv.hIxPre (by rwa [preCpi_setReg] at hp)
  hIxMin := by
    rw [ixMin_setReg]
    exact hEnv.hIxMin
  hNum := fun n hn => hEnv.hNum n (by rwa [numAccs_setReg] at hn)

theorem dataLenEnv_setMem_of_headersAgree {layout : DataLenLayout} {env : DataLenEnv}
    {st : IRState} {mem' : UInt64 → UInt8}
    (hEnv : DataLenEnvHolds layout env st) (hAg : layout.HeadersAgree st.mem mem') :
    DataLenEnvHolds layout env (st.setMem mem') where
  hLive := fun s hs => by
    unfold SlotLayout.curDataLen
    rw [IRState.setMem_mem, hAg.1 s hs]
    exact hEnv.hLive s hs
  hPreCpi := fun hp s hs => by
    rw [IRState.setMem_mem, hAg.1 s hs]
    exact hEnv.hPreCpi hp s hs
  hRegs := fun r => ptrKindHolds_of_headersAgree hAg (hEnv.hRegs r)
  hMinLen := fun slot s hs => by
    unfold SlotLayout.curDataLen
    rw [IRState.setMem_mem, hAg.1 s (List.mem_of_getElem? hs)]
    exact hEnv.hMinLen slot s hs
  hIxPre := fun hp => DataLenLayout.ixHeaders_of_agree hAg (hEnv.hIxPre hp)
  hIxMin := hEnv.hIxMin
  hNum := hEnv.hNum

theorem dataLenEnv_le_sound {layout : DataLenLayout} {a b : DataLenEnv} {st : IRState}
    (hle : a.le b = true) (ha : DataLenEnvHolds layout a st) :
    DataLenEnvHolds layout b st := by
  simp only [DataLenEnv.le, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    List.all_eq_true] at hle
  rcases hle with ⟨⟨⟨hPre, hRegsLe⟩, hMinLe⟩, hIxLe, hNumLe⟩
  have hPreA : b.preCpi = true → a.preCpi = true := fun hbp => by
    rcases hPre with hbf | hap
    · rw [hbp] at hbf
      cases hbf
    · exact hap
  refine ⟨ha.hLive, fun hbp => ?_, fun r => ?_, fun slot s hs => ?_,
    fun hbp => ha.hIxPre (hPreA hbp), Nat.le_trans (of_decide_eq_true hIxLe) ha.hIxMin,
    fun n hn => ?_⟩
  · rcases hPre with hbf | hap
    · rw [hbp] at hbf
      cases hbf
    · exact ha.hPreCpi hap
  · unfold DataLenEnv.getReg
    cases hget : assocGet b.regs r with
    | none => simp [PtrKindHolds]
    | some k =>
      exact ptrKindLe_sound (hRegsLe (r, k) (assocGet_some_mem hget)) (ha.hRegs r)
  · unfold DataLenEnv.getMinLen
    cases hget : assocGet b.minLen slot with
    | none => simp
    | some m =>
      have hm := of_decide_eq_true (hMinLe (slot, m) (assocGet_some_mem hget))
      exact Nat.le_trans hm (ha.hMinLen slot s hs)
  · rcases hNumLe with h | h
    · rw [hn] at h
      cases h
    · exact ha.hNum n ((eq_of_beq h).trans hn)

theorem scrubDataLen_holds {layout : DataLenLayout} {env : DataLenEnv} {st : IRState}
    {mem' : UInt64 → UInt8}
    (hEnv : DataLenEnvHolds layout env st) (hLive' : layout.LiveBoundsIntact mem') :
    DataLenEnvHolds layout env.scrubDataLen (st.setMem mem') := by
  refine ⟨hLive', (fun h => by cases h), fun r => ?_,
    fun _ _ _ => by simp [DataLenEnv.scrubDataLen, DataLenEnv.getMinLen, assocGet],
    (fun h => by cases h), hEnv.hIxMin, hEnv.hNum⟩
  have hMap : env.scrubDataLen.regs =
      env.regs.map (fun p => (p.1, if p.2.dependsOnDataLen then .unknown else p.2)) := by
    unfold DataLenEnv.scrubDataLen
    refine List.map_congr_left fun p _ => ?_
    cases p.2.dependsOnDataLen
    · rfl
    · rfl
  show PtrKindHolds layout mem' (st.vregs r) ((assocGet env.scrubDataLen.regs r).getD .unknown)
  rw [hMap, assocGet_map_same_key env.regs (fun k => if k.dependsOnDataLen then .unknown else k) r]
  have hr := hEnv.hRegs r
  unfold DataLenEnv.getReg at hr
  cases hget : assocGet env.regs r with
  | none => trivial
  | some k =>
    rw [hget] at hr
    simp only [Option.map_some, Option.getD_some] at hr ⊢
    cases hdep : k.dependsOnDataLen
    · exact ptrKindHolds_of_not_depends hdep hr
    · trivial

private theorem bindParallelVals_mem_sound (layout : DataLenLayout) (mem : UInt64 → UInt8)
    (ps : List VReg) (vs : List UInt64) (ks : List PtrKind)
    (hLenV : ps.length = vs.length) (hLenK : ps.length = ks.length)
    (hNoDup : listNoDupNat ps = true)
    (hMatch : ∀ i (hi : i < ps.length), PtrKindHolds layout mem (vs[i]'(by omega)) (ks[i]'(by omega)))
    (env : DataLenEnv) (st : IRState) (hMem : st.mem = mem) (hEnv : DataLenEnvHolds layout env st) :
    DataLenEnvHolds layout
      ((ps.zip ks).foldl (fun acc kv => acc.setReg kv.1 kv.2) env)
      (bindParallelVals st (ps.zip vs)) := by
  induction ps generalizing vs ks env st with
  | nil =>
    cases vs with
    | nil => cases ks with
      | nil => exact hEnv
      | cons _ _ => simp at hLenK
    | cons _ _ => simp at hLenV
  | cons p rest ih =>
    cases vs with
    | nil => simp at hLenV
    | cons u us =>
      cases ks with
      | nil => simp at hLenK
      | cons k ks' =>
        simp only [listNoDupNat, Bool.and_eq_true] at hNoDup
        simp only [List.zip_cons_cons, List.foldl_cons, bindParallelVals]
        have h0 := hMatch 0 (by simp)
        rw [← hMem] at h0
        have hStep := dataLenEnv_setReg_sound (d := p) hEnv h0
        have hV : rest.length = us.length := by simpa using hLenV
        have hK : rest.length = ks'.length := by simpa using hLenK
        refine ih us ks' hV hK hNoDup.2 ?_ _ _ hMem hStep
        intro i hi
        exact hMatch (i + 1) (Nat.succ_lt_succ hi)

theorem bindParams_sound {layout : DataLenLayout} {params args : Array VReg}
    {env : DataLenEnv} {st : IRState}
    (hSz : args.size = params.size) (hNoDup : listNoDupNat params.toList = true)
    (hEnv : DataLenEnvHolds layout env st) :
    DataLenEnvHolds layout (env.bindParams params args)
      (LowerProofs.bindBlockParams params args st) := by
  unfold DataLenEnv.bindParams LowerProofs.bindBlockParams
  refine bindParallelVals_mem_sound layout st.mem params.toList (args.toList.map st.vregs)
    (args.toList.map env.getReg) (by simp [hSz]) (by simp [hSz]) hNoDup ?_ env st rfl hEnv
  intro i hi
  simp only [List.getElem_map]
  have hi' : i < args.toList.length := by simpa [hSz] using hi
  exact hEnv.hRegs args.toList[i]

theorem ofParams_sound {layout : DataLenLayout} {f : Func} {paramKinds : Array PtrKind}
    {paramMinLens : List (Nat × Nat)} {paramPreCpi : Bool} {args : List UInt64}
    {mem : UInt64 → UInt8} {sp ro : UInt64} {roBytes : ByteArray}
    (hLenA : f.params.size = args.length) (hLenK : paramKinds.size = f.params.size)
    (hNoDup : listNoDupNat f.params.toList = true)
    (hLive : layout.LiveBoundsIntact mem)
    (hPre : paramPreCpi = true → layout.InitHeadersIntact mem)
    (hIx : paramPreCpi = true → layout.IxHeadersIntact mem)
    (hArgs : ∀ i (hi : i < f.params.size),
      PtrKindHolds layout mem (args[i]'(by omega)) (paramKinds[i]'(by omega)))
    (hMin : ∀ p ∈ paramMinLens, ∀ s, layout.slots[p.1]? = some s → p.2 ≤ s.curDataLen mem) :
    DataLenEnvHolds layout (DataLenEnv.ofParams f.params paramKinds paramMinLens paramPreCpi)
      (initFuncIRState f args mem sp ro roBytes) := by
  unfold DataLenEnv.ofParams initFuncIRState
  have hBase : DataLenEnvHolds layout { regs := [], minLen := paramMinLens, preCpi := paramPreCpi }
      { vregs := fun _ => 0, mem := mem, stackPtr := sp, rodataBase := ro, rodataBytes := roBytes } := by
    refine ⟨hLive, hPre, fun _ => by simp [DataLenEnv.getReg, assocGet, PtrKindHolds], fun slot s hs => ?_,
      hIx, Nat.zero_le _, (fun _ h => by cases h)⟩
    unfold DataLenEnv.getMinLen
    cases hget : assocGet paramMinLens slot with
    | none => simp
    | some m => exact hMin (slot, m) (assocGet_some_mem hget) s hs
  refine bindParallelVals_mem_sound layout mem f.params.toList args paramKinds.toList
    (by simp [hLenA]) (by simp [hLenK]) hNoDup ?_ _ _ rfl hBase
  intro i hi
  exact hArgs i (by simpa using hi)

private theorem fold_unknown_holds {layout : DataLenLayout}
    (zs : List (VReg × PtrKind)) (env : DataLenEnv) (st : IRState)
    (hU : ∀ kv ∈ zs, kv.2 = .unknown) (hE : DataLenEnvHolds layout env st) :
    DataLenEnvHolds layout (zs.foldl (fun acc kv => acc.setReg kv.1 kv.2) env) st := by
  induction zs generalizing env with
  | nil => exact hE
  | cons kv tl ih =>
    have hkv : kv.2 = .unknown := hU kv List.mem_cons_self
    refine ih (env.setReg kv.1 kv.2) (fun p hp => hU p (List.mem_cons_of_mem _ hp)) ?_
    refine ⟨hE.hLive, fun h => hE.hPreCpi (by simpa [DataLenEnv.setReg, hkv] using h), fun r => ?_,
      fun sl s hs => by
        rw [getMinLen_setReg]
        exact hE.hMinLen sl s hs,
      fun h => hE.hIxPre (by simpa [DataLenEnv.setReg, hkv] using h),
      by
        rw [ixMin_setReg]
        exact hE.hIxMin,
      fun n h => hE.hNum n (by rwa [numAccs_setReg] at h)⟩
    by_cases hr : r = kv.1
    · subst hr
      rw [getReg_setReg_same, hkv]
      trivial
    · rw [getReg_setReg_ne env kv.1 r kv.2 hr]
      exact hE.hRegs r

/-- The empty entry environment holds on the entry memory. -/
private theorem entry_base_holds {cert : DataLenBoundsCert} {layout : DataLenLayout}
    {prog : Program} {x : Input} (hValid : ValidDataLenMemState cert layout prog x) :
    DataLenEnvHolds layout { regs := [], minLen := [], preCpi := cert.entry.paramPreCpi }
      { vregs := fun _ => 0, mem := x.initMem, stackPtr := x.initStackSp,
        rodataBase := x.rodataBase, rodataBytes := prog.rodata } :=
  ⟨layout.liveBounds_of_init hValid.hHeaders, fun _ => hValid.hHeaders,
    fun _ => by simp [DataLenEnv.getReg, assocGet, PtrKindHolds],
    fun _ _ _ => by simp [DataLenEnv.getMinLen, assocGet], fun _ => hValid.hIxHeaders,
    Nat.zero_le _, fun _ h => by cases h⟩

private theorem paramKinds_get {kinds : Array PtrKind} {l : List PtrKind} (hl : kinds.toList = l)
    (i : Nat) (hi : i < l.length) : kinds[i]! = l[i] := by
  subst hl
  have hi' : i < kinds.size := by simpa using hi
  simp [getElem!_pos, hi', ← Array.getElem_toList]

/-- Entry-block initial environment soundness under `checkEntryAbi`, for the one-argument entry. -/
theorem entry_init_env_holds {cert : DataLenBoundsCert} {layout : DataLenLayout}
    {prog : Program} {x : Input}
    (hAbi : checkEntryAbi prog.entry cert.entry = true)
    (hValid : ValidDataLenEntryState cert layout prog x) :
    DataLenEnvHolds layout
      (DataLenEnv.ofParams prog.entry.params cert.entry.paramKinds cert.entry.paramMinLens
        cert.entry.paramPreCpi)
      (initFuncIRState prog.entry [x.ptr] x.initMem x.initStackSp x.rodataBase prog.rodata) := by
  simp only [checkEntryAbi, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hAbi
  rcases hAbi with ⟨⟨⟨hPmlEmpty, _⟩, hPkSz'⟩, hPkAbi⟩
  have hBase := entry_base_holds hValid.toValidDataLenMemState
  unfold DataLenEnv.ofParams initFuncIRState
  rw [hPmlEmpty]
  cases hP : prog.entry.params.toList with
  | nil => exact hBase
  | cons p0 rest =>
    have hSzPos : prog.entry.params.size ≠ 0 := by
      intro hz
      have hL : prog.entry.params.toList.length = prog.entry.params.size := Array.length_toList
      rw [hP, hz] at hL
      cases hL
    simp only [hSzPos, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hPkAbi
    have hKLlen : cert.entry.paramKinds.toList.length = cert.entry.paramKinds.size :=
      Array.length_toList
    cases hKL : cert.entry.paramKinds.toList with
    | nil =>
      rw [hKL] at hKLlen
      simp at hKLlen
      omega
    | cons k0 krest =>
      have hk0Eq : k0 = .inputPtr := by
        have h := paramKinds_get hKL 0 (by simp)
        simp only [List.getElem_cons_zero] at h
        rw [← h]
        exact hPkAbi.1
      have hAllUnk : ∀ k ∈ krest, k = .unknown := by
        intro k hk
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hk
        rw [hKL] at hKLlen
        simp at hKLlen
        have hjLt : j < prog.entry.params.size - 1 := by omega
        have hAll := List.all_eq_true.mp hPkAbi.2 j (List.mem_range.mpr hjLt)
        have hGet := paramKinds_get hKL (j + 1) (by simpa using hj)
        simp only [List.getElem_cons_succ] at hGet
        rw [hGet, Bool.or_eq_true] at hAll
        rcases hAll with hU | hIx
        · exact eq_of_beq hU
        · simp only [Bool.and_eq_true, beq_iff_eq] at hIx
          rcases hIx with ⟨rfl, hIx⟩
          have hUses : usesIxParam cert = true := by
            unfold usesIxParam
            rw [← Array.getElem?_toList, hKL]
            simp [List.getElem?_eq_getElem hj, hIx]
          rw [hValid.hStdAbi] at hUses
          cases hUses
      simp only [List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, bindParallelVals]
      have hStep0 := dataLenEnv_setReg_sound (d := p0) (v := x.ptr) (k := k0) hBase (by
        rw [hk0Eq]
        exact hValid.hInputPtr)
      exact fold_unknown_holds (rest.zip krest) _ _
        (fun kv hkv => hAllUnk kv.2 (List.of_mem_zip hkv).2) hStep0

/-- Entry environment soundness when the second argument is the instruction-data pointer. -/
theorem entry_init_env_holds_ix {cert : DataLenBoundsCert} {layout : DataLenLayout}
    {prog : Program} {x : Input}
    (hAbi : checkEntryAbi prog.entry cert.entry = true)
    (hIxAbi : usesIxParam cert = true)
    (hValid : ValidDataLenMemState cert layout prog x) :
    DataLenEnvHolds layout
      (DataLenEnv.ofParams prog.entry.params cert.entry.paramKinds cert.entry.paramMinLens
        cert.entry.paramPreCpi)
      (initFuncIRState prog.entry [x.ptr, layout.ixBase] x.initMem x.initStackSp x.rodataBase
        prog.rodata) := by
  simp only [checkEntryAbi, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hAbi
  rcases hAbi with ⟨⟨⟨hPmlEmpty, _⟩, hPkSz⟩, hPkAbi⟩
  have hK1 : cert.entry.paramKinds[1]? = some (.ixData 0) := by
    simpa [usesIxParam] using hIxAbi
  have hSz2 : 1 < cert.entry.paramKinds.size := (Array.getElem?_eq_some_iff.mp hK1).1
  have hBase := entry_base_holds hValid
  unfold DataLenEnv.ofParams initFuncIRState
  rw [hPmlEmpty]
  have hPLen : prog.entry.params.toList.length = prog.entry.params.size := Array.length_toList
  have hKLen : cert.entry.paramKinds.toList.length = cert.entry.paramKinds.size :=
    Array.length_toList
  have hSzPos : prog.entry.params.size ≠ 0 := by omega
  simp only [hSzPos, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hPkAbi
  match hP : prog.entry.params.toList, hKL : cert.entry.paramKinds.toList with
  | [], _ =>
    rw [hP, List.length_nil] at hPLen
    omega
  | [_], _ =>
    rw [hP, List.length_singleton] at hPLen
    omega
  | _ :: _ :: _, [] =>
    rw [hKL, List.length_nil] at hKLen
    omega
  | _ :: _ :: _, [_] =>
    rw [hKL, List.length_singleton] at hKLen
    omega
  | p0 :: p1 :: rest, k0 :: k1 :: krest =>
    have hk0 : k0 = .inputPtr := by
      have h := paramKinds_get hKL 0 (by simp)
      simp only [List.getElem_cons_zero] at h
      rw [← h]
      exact hPkAbi.1
    have hk1 : k1 = .ixData 0 := by
      rw [← Array.getElem?_toList, hKL] at hK1
      simpa using hK1
    have hAllUnk : ∀ k ∈ krest, k = .unknown := by
      intro k hk
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hk
      rw [hKL] at hKLen
      simp at hKLen
      have hjLt : j + 1 < prog.entry.params.size - 1 := by omega
      have hAll := List.all_eq_true.mp hPkAbi.2 (j + 1) (List.mem_range.mpr hjLt)
      have hGet := paramKinds_get hKL (j + 1 + 1) (by simpa using hj)
      simp only [List.getElem_cons_succ] at hGet
      rw [hGet, Bool.or_eq_true] at hAll
      rcases hAll with hU | hIx
      · exact eq_of_beq hU
      · simp at hIx
    simp only [List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, bindParallelVals]
    have hStep0 := dataLenEnv_setReg_sound (d := p0) (v := x.ptr) (k := k0) hBase (by
      rw [hk0]
      exact hValid.hInputPtr)
    have hStep1 := dataLenEnv_setReg_sound (d := p1) (v := layout.ixBase) (k := k1) hStep0 (by
      rw [hk1]
      refine ⟨by omega, by decide, ?_⟩
      omega)
    exact fold_unknown_holds (rest.zip krest) _ _
      (fun kv hkv => hAllUnk kv.2 (List.of_mem_zip hkv).2) hStep1

end LeanSVM.Compiler.DataLenBounds
