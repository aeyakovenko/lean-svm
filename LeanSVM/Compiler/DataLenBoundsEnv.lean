/-
  LeanSVM.Compiler.DataLenBoundsEnv
  Memory-region layout, SIMD-0460 `AccountDataAccessInBounds` bridge, abstract environment
  semantics (`PtrKindHolds`, `DataLenEnvHolds`), and memory/syscall soundness lemmas for
  `checkDataLenBounds` (`aeyakovenko/lean-svm#136`).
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

/-- Memory-access safety predicate for a single IR statement executed at `st`. -/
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
  | _ => True

/-! ### 2. Concrete Account-Slot Layout & Entry State -/

/-- One non-duplicate serialized account slot in the input buffer. -/
structure SlotLayout where
  basePtr  : Ptr
  dataLen  : Nat
  reserved : Nat
  region   : AccountRegion
  hMapped  : region.mapped = dataLen
  hRes     : region.reserved = reserved
  hLeRes   : dataLen ≤ reserved
  hGeLo    : ACC_MEM_LO.toNat ≤ basePtr.toNat
  hNoWrap  : basePtr.toNat + 88 + max reserved maxTrackedDataOff.toNat + 16 < 2 ^ 64

def SlotLayout.dataPtr (s : SlotLayout) : Ptr := s.basePtr + ABI.accDataOffset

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
    sn.basePtr = sk.basePtr + ((UInt64.ofNat sk.dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask)
  hDisjSlots : ∀ (i j : Nat) (si sj : SlotLayout),
    slots[i]? = some si → slots[j]? = some sj → i ≠ j →
    si.basePtr.toNat + 88 + si.reserved ≤ sj.basePtr.toNat ∨
    sj.basePtr.toNat + 88 + sj.reserved ≤ si.basePtr.toNat
  hInputDisj : ∀ (s : SlotLayout), s ∈ slots → inputBase.toNat + 8 ≤ s.basePtr.toNat
  hIxNW      : ixBase.toNat + maxTrackedIxOff.toNat + 16 < 2 ^ 64
  hIxDisj    : ∀ (s : SlotLayout), s ∈ slots → s.basePtr.toNat + 88 + s.reserved ≤ ixBase.toNat
  hRodataLo  : rodataBase.toNat + 2 ^ 32 + maxTrackedRodataOff.toNat + 16 ≤ ACC_MEM_LO.toNat

/-- SIMD-0460 `(dataPtr, AccountRegion)` table derived from `layout`. -/
def DataLenLayout.regions (layout : DataLenLayout) : List (Ptr × AccountRegion) :=
  layout.slots.map fun s => (s.dataPtr, s.region)

/-- Every slot's serialized `data_len` field at `[basePtr + 80, basePtr + 88)` equals `s.dataLen`. -/
def DataLenLayout.HeadersIntact (layout : DataLenLayout) (mem : UInt64 → UInt8) : Prop :=
  ∀ s ∈ layout.slots, loadBytes mem (s.basePtr + ABI.accDataLenOffset) .b8 = UInt64.ofNat s.dataLen

/-- CPI soundness assumption: if a program invokes `sol_invoke_signed_c`, the CPI handler leaves
    serialized `data_len` headers consistent with `layout`. Trivially satisfied when no CPI runs. -/
def CpiPreservesHeaders (layout : DataLenLayout) : Prop :=
  ∀ args mem env rv mem' env',
    solanaSyscallSem.call "sol_invoke_signed_c" args mem env = some (rv, mem', env') →
    layout.HeadersIntact mem → layout.HeadersIntact mem'

/-- Valid initial entry state matching `serializeTx` and `cert`. -/
structure ValidDataLenEntryState (cert : DataLenBoundsCert) (layout : DataLenLayout)
    (prog : Program) (x : Input) : Prop where
  hMinSlots  : cert.minSlots ≤ layout.slots.length
  hHeaders   : layout.HeadersIntact x.initMem
  hInputPtr  : x.ptr = layout.inputBase
  hRodata    : x.rodataBase = layout.rodataBase
  hStackLo   : 65536 ≤ x.initStackSp.toNat
  hStackHi   : x.initStackSp.toNat + 4096 * cert.entry.rank + 65544 ≤ ACC_MEM_LO.toNat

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
        have hfk : (a == k) = false := h1
        simp [hfk]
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

/-- Concrete semantics of a `PtrKind` relative to `layout`. Independent of `IRState`. -/
def PtrKindHolds (layout : DataLenLayout) (v : UInt64) : PtrKind → Prop
  | .inputPtr => v = layout.inputBase
  | .slotBase slot => ∃ s, layout.slots[slot]? = some s ∧ v = s.basePtr
  | .slotData slot off =>
    ∃ s, layout.slots[slot]? = some s ∧ -88 ≤ off ∧ off ≤ maxTrackedDataOff ∧
      (v.toNat : Int) = (s.basePtr.toNat : Int) + 88 + off
  | .slotDataLen slot =>
    ∃ s, layout.slots[slot]? = some s ∧ v = UInt64.ofNat s.dataLen
  | .slotStrideUnaligned slot =>
    ∃ s, layout.slots[slot]? = some s ∧ v = UInt64.ofNat s.dataLen + ABI.accStrideRoundAdd
  | .slotStride slot =>
    ∃ s, layout.slots[slot]? = some s ∧
      v = (UInt64.ofNat s.dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask
  | .ixData off =>
    0 ≤ off ∧ off ≤ maxTrackedIxOff ∧ (v.toNat : Int) = (layout.ixBase.toNat : Int) + off
  | .stackPtr =>
    32768 ≤ v.toNat ∧ v.toNat + 32776 ≤ ACC_MEM_LO.toNat
  | .rodataPtr =>
    v.toNat + maxTrackedRodataOff.toNat + 16 ≤ ACC_MEM_LO.toNat
  | .constVal c => v = c
  | .cmpLen op slot bound =>
    ∃ s, layout.slots[slot]? = some s ∧
      v = (if op.evalU64 (UInt64.ofNat s.dataLen) bound then 1 else 0)
  | .unknown => True

theorem ptrKindLe_sound {layout : DataLenLayout} {v : UInt64} {a b : PtrKind}
    (hle : PtrKind.le a b = true) (ha : PtrKindHolds layout v a) :
    PtrKindHolds layout v b := by
  cases b with
  | unknown => trivial
  | _ =>
    simp only [PtrKind.le, decide_eq_true_eq] at hle
    subst hle
    exact ha

/-- Concrete `IRState` models abstract `DataLenEnv` under `layout`. -/
structure DataLenEnvHolds (layout : DataLenLayout) (env : DataLenEnv) (st : IRState) : Prop where
  hHeaders : layout.HeadersIntact st.mem
  hRegs    : ∀ r, PtrKindHolds layout (st.vregs r) (env.getReg r)
  hMinLen  : ∀ slot s, layout.slots[slot]? = some s → env.getMinLen slot ≤ s.dataLen

theorem dataLenEnv_setReg_sound {layout : DataLenLayout} {env : DataLenEnv} {st : IRState}
    {d : VReg} {v : UInt64} {k : PtrKind}
    (hEnv : DataLenEnvHolds layout env st) (hk : PtrKindHolds layout v k) :
    DataLenEnvHolds layout (env.setReg d k) (st.setVReg d v) where
  hHeaders := hEnv.hHeaders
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

theorem dataLenEnv_le_sound {layout : DataLenLayout} {a b : DataLenEnv} {st : IRState}
    (hle : a.le b = true) (ha : DataLenEnvHolds layout a st) :
    DataLenEnvHolds layout b st := by
  simp only [DataLenEnv.le, Bool.and_eq_true, List.all_eq_true] at hle
  rcases hle with ⟨hRegsLe, hMinLe⟩
  refine ⟨ha.hHeaders, fun r => ?_, fun slot s hs => ?_⟩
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

theorem scrubDataLen_holds {layout : DataLenLayout} {env : DataLenEnv} {st : IRState}
    {mem' : UInt64 → UInt8}
    (hEnv : DataLenEnvHolds layout env st) (hHdr : layout.HeadersIntact mem') :
    DataLenEnvHolds layout env.scrubDataLen (st.setMem mem') := by
  refine ⟨hHdr, fun r => ?_, fun _ _ _ => by simp [DataLenEnv.scrubDataLen, DataLenEnv.getMinLen, assocGet]⟩
  have hMap : env.scrubDataLen.regs =
      env.regs.map (fun p => (p.1, if p.2.dependsOnDataLen then .unknown else p.2)) := by
    unfold DataLenEnv.scrubDataLen
    refine List.map_congr_left fun p _ => ?_
    cases p.2.dependsOnDataLen
    · rfl
    · rfl
  show PtrKindHolds layout (st.vregs r) ((assocGet env.scrubDataLen.regs r).getD .unknown)
  rw [hMap, assocGet_map_same_key env.regs (fun k => if k.dependsOnDataLen then .unknown else k) r]
  have hr := hEnv.hRegs r
  unfold DataLenEnv.getReg at hr
  cases hget : assocGet env.regs r with
  | none => trivial
  | some k =>
    rw [hget] at hr
    simp only [Option.map_some, Option.getD_some] at hr ⊢
    cases k.dependsOnDataLen
    · exact hr
    · trivial

private theorem bindParallelVals_foldl_sound (layout : DataLenLayout)
    (ps : List VReg) (vs : List UInt64) (ks : List PtrKind)
    (hLenV : ps.length = vs.length) (hLenK : ps.length = ks.length)
    (hNoDup : listNoDupNat ps = true)
    (hMatch : ∀ i (hi : i < ps.length), PtrKindHolds layout (vs[i]'(by omega)) (ks[i]'(by omega)))
    (env : DataLenEnv) (st : IRState) (hEnv : DataLenEnvHolds layout env st) :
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
        have hStep := dataLenEnv_setReg_sound (d := p) hEnv (hMatch 0 (by simp))
        have hV : rest.length = us.length := by simpa using hLenV
        have hK : rest.length = ks'.length := by simpa using hLenK
        refine ih us ks' hV hK hNoDup.2 ?_ _ _ hStep
        intro i hi
        exact hMatch (i + 1) (Nat.succ_lt_succ hi)

theorem bindParams_sound {layout : DataLenLayout} {params args : Array VReg}
    {env : DataLenEnv} {st : IRState}
    (hSz : args.size = params.size) (hNoDup : listNoDupNat params.toList = true)
    (hEnv : DataLenEnvHolds layout env st) :
    DataLenEnvHolds layout (env.bindParams params args)
      (LowerProofs.bindBlockParams params args st) := by
  unfold DataLenEnv.bindParams LowerProofs.bindBlockParams
  refine bindParallelVals_foldl_sound layout params.toList (args.toList.map st.vregs)
    (args.toList.map env.getReg) (by simp [hSz]) (by simp [hSz]) hNoDup ?_ env st hEnv
  intro i hi
  simp only [List.getElem_map]
  have hi' : i < args.toList.length := by simpa [hSz] using hi
  exact hEnv.hRegs args.toList[i]

theorem ofParams_sound {layout : DataLenLayout} {f : Func} {paramKinds : Array PtrKind}
    {paramMinLens : List (Nat × Nat)} {args : List UInt64} {mem : UInt64 → UInt8}
    {sp ro : UInt64} {roBytes : ByteArray}
    (hLenA : f.params.size = args.length) (hLenK : paramKinds.size = f.params.size)
    (hNoDup : listNoDupNat f.params.toList = true)
    (hHeaders : layout.HeadersIntact mem)
    (hArgs : ∀ i (hi : i < f.params.size),
      PtrKindHolds layout (args[i]'(by omega)) (paramKinds[i]'(by omega)))
    (hMin : ∀ p ∈ paramMinLens, ∀ s, layout.slots[p.1]? = some s → p.2 ≤ s.dataLen) :
    DataLenEnvHolds layout (DataLenEnv.ofParams f.params paramKinds paramMinLens)
      (initFuncIRState f args mem sp ro roBytes) := by
  unfold DataLenEnv.ofParams initFuncIRState
  have hBase : DataLenEnvHolds layout { regs := [], minLen := paramMinLens }
      { vregs := fun _ => 0, mem := mem, stackPtr := sp, rodataBase := ro, rodataBytes := roBytes } := by
    refine ⟨hHeaders, fun _ => by simp [DataLenEnv.getReg, assocGet, PtrKindHolds], fun slot s hs => ?_⟩
    unfold DataLenEnv.getMinLen
    cases hget : assocGet paramMinLens slot with
    | none => simp
    | some m => exact hMin (slot, m) (assocGet_some_mem hget) s hs
  refine bindParallelVals_foldl_sound layout f.params.toList args paramKinds.toList
    (by simp [hLenA]) (by simp [hLenK]) hNoDup ?_ _ _ hBase
  intro i hi
  exact hArgs i (by simpa using hi)

end LeanSVM.Compiler.DataLenBounds
