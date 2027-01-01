/-
  LeanSVM.Svm.ChainExt
  Read-bounds companion to `ChainRefines` (`aeyakovenko/lean-svm#136`).

  `ReadBoundsSafe prog` says: on every `ChainExecSpec` transaction of the shape below, every
  reachable memory access of the SbfIR program `prog` (entry and nested helpers) stays inside the
  live `data_len` of every account.

  Scope, stated in the premises of `ReadBoundsSafe` and in the types:
  - The fact is about `prog` under IR reachability (`IRReachWithCalls`), not the raw machine.
    `FullCursorReplayCertificate.toChainRefinesReadSafe` fixes `prog` to the certificate's
    optimized IR, which is the program its `ChainRefines` bytes are compiled from.
  - No duplicate accounts.
  - The certificate takes only the input pointer (`usesIxParam cert = false`).  Certificates that
    also take the instruction-data pointer are covered by `checkDataLenBounds_sound_ix`.
  - At least `cert.minSlots` accounts.
  - Serialized accounts plus instruction data total at most `2 ^ 40` bytes.
  - CPI-free entry, or a CPI host satisfying `CpiHostBounded`.
  - Instruction-data bounds are not covered: account regions only.
-/
import LeanSVM.Svm.Chain
import LeanSVM.Compiler.DataLenBoundsCertify
import LeanSVM.Compiler.DataLenBoundsSound
import LeanSVM.Compiler.StrictElfDischargeCursor
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace LeanSVM.Svm

open LeanSVM LeanSVM.SBPF LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.Proofs LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.LowerIRBridge LeanSVM.Compiler.ExecutionContract
open LeanSVM.Compiler.DataLenBounds LeanSVM.Compiler.StrictElfDischargeCursor

/-! ### 1. Account layout of a serialized input without duplicate accounts -/

/-- Size and duplicate conditions under which the serialized accounts form a `DataLenLayout`. -/
structure PlainAccounts (specs : List SerializedAccSpec) (ixLen : UInt64) : Prop where
  noDup : ∀ a ∈ specs, a.isDup = false
  small : totalAccsBytes specs + ixLen.toNat ≤ 2 ^ 40

private theorem plain_stride {s : SvmState} {input : Ptr} {specs : List SerializedAccSpec}
    {ixLen : UInt64} (hv : ValidSerializedInput s input specs ixLen)
    (hP : PlainAccounts specs ixLen) {k : Nat} (hk : k < specs.length) :
    88 + (specs[k]).dataLen.toNat + 10240 + 8 ≤ (specs[k]).stride.toNat ∧
    accOffsetNat specs k + (specs[k]).stride.toNat ≤ totalAccsBytes specs := by
  refine ⟨?_, accOffsetNat_add_stride_le_total hk⟩
  have hDup := hP.noDup _ (List.getElem_mem hk)
  have hs := hv.slotsValid k hk
  simp only [ValidAccSlot, hDup, Bool.false_eq_true, ↓reduceIte] at hs
  simp only [SerializedAccSpec.stride, hDup, Bool.false_eq_true, ↓reduceIte]
  exact (accStride_bounds _ hs.2.2.2.2.2.2.2.2).1

/-! Arithmetic over plain `Nat`s: `omega` on the raw terms unfolds the offset definitions. -/

private theorem gap_of_stride {oa ob dl st g : Nat} (h1 : 88 + dl + g + 8 ≤ st)
    (h2 : oa + st ≤ ob) : oa + 88 + (dl + g) ≤ ob := by
  omega

private theorem shift_le {base oa ob n : Nat} (h : oa + 88 + n ≤ ob) :
    base + 8 + oa + 88 + n ≤ base + 8 + ob := by
  omega

private theorem ix_fits {total ix off : Nat} (hS : total + ix ≤ 2 ^ 40) (hT : off = total) :
    0x400000000 + 8 + off + 8 + 1280 + 65536 < 2 ^ 64 := by
  omega

private theorem ix_after {base dl st off total n g : Nat} (h1 : 88 + dl + g + 8 ≤ st)
    (h2 : off + st ≤ total) (hT : n = total) :
    base + 8 + off + 88 + (dl + g) + 8 ≤ base + 8 + n + 8 := by
  omega

private theorem prog_nowrap {total ix off : Nat} (hS : total + ix ≤ 2 ^ 40) (hT : off = total) :
    0x400000000 + 8 + off + 8 + ix + 1024 < 2 ^ 64 := by
  omega

private theorem ix_nowrap {ix off total : Nat} (hS : total + ix ≤ 2 ^ 40) (hT : off = total) :
    0x400000000 + 8 + off + 8 < 2 ^ 64 := by
  omega

/-- Slot `k` of the serialized input: header at `accPtr input specs k`, 10 KiB growth reserve. -/
def serializedSlot {s : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s ACC_MEM_LO specs ixLen) (hP : PlainAccounts specs ixLen)
    (k : Fin specs.length) : SlotLayout where
  basePtr := accPtr ACC_MEM_LO specs k.val
  initDataLen := (specs[k.val]).dataLen.toNat
  reserved := (specs[k.val]).dataLen.toNat + 10240
  hLeRes := by omega
  hGeLo := by
    have := hv.accPtr_toNat (Nat.le_of_lt k.isLt)
    omega
  hNoWrap := by
    have hp := hv.accPtr_toNat (Nat.le_of_lt k.isLt)
    have ⟨h1, h2⟩ := plain_stride hv hP k.isLt
    have hS := hP.small
    have hA : ACC_MEM_LO.toNat = 0x400000000 := rfl
    have hM : maxTrackedDataOff.toNat = 10485760 := rfl
    omega

private theorem serializedSlot_base {s : SvmState} {specs : List SerializedAccSpec}
    {ixLen : UInt64} (hv : ValidSerializedInput s ACC_MEM_LO specs ixLen)
    (hP : PlainAccounts specs ixLen) {k : Nat} {sl : SlotLayout}
    (h : (List.ofFn (serializedSlot hv hP))[k]? = some sl) :
    ∃ hk : k < specs.length, sl = serializedSlot hv hP ⟨k, hk⟩ := by
  rw [List.getElem?_ofFn] at h
  split at h
  · rename_i hk
    exact ⟨hk, (Option.some.inj h).symm⟩
  · cases h

/-- The `DataLenLayout` of a serialized input without duplicate accounts.  It has one slot per
    account, so `liveRegions` covers every account's data. -/
def serializedLayout {s : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s ACC_MEM_LO specs ixLen) (hP : PlainAccounts specs ixLen)
    (rodataBase : Ptr)
    (hRo : rodataBase.toNat + 2 ^ 32 + maxTrackedRodataOff.toNat + 1024 ≤ ACC_MEM_LO.toNat) :
    DataLenLayout where
  inputBase := ACC_MEM_LO
  slots := List.ofFn (serializedSlot hv hP)
  ixBase := accPtr ACC_MEM_LO specs specs.length + 8
  rodataBase := rodataBase
  hInputGe := Nat.le_refl _
  hInputNW := by decide
  hSlot0 := fun s0 h => by
    obtain ⟨hk, rfl⟩ := serializedSlot_base hv hP h
    show accPtr ACC_MEM_LO specs 0 = ACC_MEM_LO + 8
    have h0 : accOffsetNat specs 0 = 0 := by
      cases specs
      all_goals rfl
    unfold accPtr
    rw [h0]
    decide
  hSlotStep := fun k sk sn hsk hsn => by
    clear hRo
    obtain ⟨hk, rfl⟩ := serializedSlot_base hv hP hsk
    obtain ⟨hk1, rfl⟩ := serializedSlot_base hv hP hsn
    show accPtr ACC_MEM_LO specs (k + 1) = accPtr ACC_MEM_LO specs k +
      ((UInt64.ofNat (specs[k]).dataLen.toNat + ABI.accStrideRoundAdd) &&& ABI.align8Mask)
    have hDup := hP.noDup _ (List.getElem_mem hk)
    have hStr : (specs[k]).stride =
        (UInt64.ofNat (specs[k]).dataLen.toNat + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
      simp [SerializedAccSpec.stride, hDup, UInt64.ofNat_toNat]
    rw [← hStr]
    unfold accPtr
    rw [accOffsetNat_succ hk, UInt64.ofNat_add, UInt64.ofNat_toNat]
    simp only [UInt64.add_assoc]
  hDisjSlots := fun i j si sj hi hj hne => by
    clear hRo
    obtain ⟨hki, rfl⟩ := serializedSlot_base hv hP hi
    obtain ⟨hkj, rfl⟩ := serializedSlot_base hv hP hj
    have key : ∀ a b : Nat, a < b → (ha : a < specs.length) → b < specs.length →
        accOffsetNat specs a + 88 + ((specs[a]).dataLen.toNat + 10240) ≤ accOffsetNat specs b := by
      intro a b hab ha hb
      have h1 := (plain_stride hv hP ha).1
      have h2 := accOffsetNat_mono (accs := specs) (i := a + 1) (j := b) hab (Nat.le_of_lt hb)
      rw [accOffsetNat_succ ha] at h2
      exact gap_of_stride h1 h2
    have hpi := hv.accPtr_toNat (Nat.le_of_lt hki)
    have hpj := hv.accPtr_toNat (Nat.le_of_lt hkj)
    show (accPtr ACC_MEM_LO specs i).toNat + 88 + ((specs[i]).dataLen.toNat + 10240) ≤
        (accPtr ACC_MEM_LO specs j).toNat ∨
      (accPtr ACC_MEM_LO specs j).toNat + 88 + ((specs[j]).dataLen.toNat + 10240) ≤
        (accPtr ACC_MEM_LO specs i).toNat
    rw [hpi, hpj]
    have hA : ACC_MEM_LO.toNat = 0x400000000 := rfl
    rw [hA]
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl (shift_le (key i j hlt hki hkj))
    · exact Or.inr (shift_le (key j i hgt hkj hki))
  hInputDisj := fun sl hsl => by
    clear hRo
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hsl
    show ACC_MEM_LO.toNat + 8 ≤ (accPtr ACC_MEM_LO specs k.val).toNat
    have := hv.accPtr_toNat (Nat.le_of_lt k.isLt)
    omega
  ixLen := ixLen.toNat
  hIxLen := ixLen.toNat_lt
  hNumLt := by
    rw [List.length_ofFn]
    exact hv.lenLt64
  hIxGe := by
    clear hRo
    have hq := hv.accPtr_toNat (Nat.le_refl specs.length)
    have hA : ACC_MEM_LO.toNat = 0x400000000 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hNw := ix_nowrap (off := accOffsetNat specs specs.length) hP.small rfl
    rw [UInt64.toNat_add, h8, hq, hA, Nat.mod_eq_of_lt hNw]
    omega
  hIxEnd := by
    clear hRo
    cases hL : (List.ofFn (serializedSlot hv hP)).getLast? with
    | none =>
      have h0 : specs = [] := by
        rw [List.getLast?_eq_none_iff, List.ofFn_eq_nil_iff] at hL
        exact List.eq_nil_of_length_eq_zero hL
      subst h0
      show accPtr ACC_MEM_LO [] 0 + 8 = ACC_MEM_LO + 16
      decide
    | some sk =>
      rw [List.getLast?_eq_getElem?, List.length_ofFn] at hL
      obtain ⟨hk, rfl⟩ := serializedSlot_base hv hP hL
      have hLast : specs.length - 1 + 1 = specs.length := by omega
      have hDup := hP.noDup _ (List.getElem_mem hk)
      have hStr : (specs[specs.length - 1]).stride =
          (UInt64.ofNat (specs[specs.length - 1]).dataLen.toNat + ABI.accStrideRoundAdd) &&&
            ABI.align8Mask := by
        simp [SerializedAccSpec.stride, hDup, UInt64.ofNat_toNat]
      show accPtr ACC_MEM_LO specs specs.length + 8 = accPtr ACC_MEM_LO specs (specs.length - 1) +
        ((UInt64.ofNat (specs[specs.length - 1]).dataLen.toNat + ABI.accStrideRoundAdd) &&&
          ABI.align8Mask) + 8
      have hS := accOffsetNat_succ hk
      rw [hLast] at hS
      rw [← hStr]
      unfold accPtr
      rw [hS, UInt64.ofNat_add, UInt64.ofNat_toNat]
      simp only [UInt64.add_assoc]
  hIxNW := by
    clear hRo
    have hp := hv.accPtr_toNat (Nat.le_refl specs.length)
    have hA : ACC_MEM_LO.toNat = 0x400000000 := rfl
    have hM : maxTrackedIxOff.toNat = 1280 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hNw := ix_nowrap (off := accOffsetNat specs specs.length) hP.small rfl
    rw [UInt64.toNat_add, h8, hp, hA, hM, Nat.mod_eq_of_lt hNw]
    exact ix_fits (off := accOffsetNat specs specs.length) hP.small rfl
  hIxDisj := fun sl hsl => by
    clear hRo
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hsl
    show (accPtr ACC_MEM_LO specs k.val).toNat + 88 + ((specs[k.val]).dataLen.toNat + 10240) + 8 ≤
      (accPtr ACC_MEM_LO specs specs.length + 8).toNat
    have hp := hv.accPtr_toNat (Nat.le_of_lt k.isLt)
    have hq := hv.accPtr_toNat (Nat.le_refl specs.length)
    have ⟨h1, h2⟩ := plain_stride hv hP k.isLt
    have hA : ACC_MEM_LO.toNat = 0x400000000 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hNw := ix_nowrap (off := accOffsetNat specs specs.length) hP.small rfl
    rw [UInt64.toNat_add, h8, hp, hq, hA, Nat.mod_eq_of_lt hNw]
    exact ix_after h1 h2 rfl
  hProgNW := by
    clear hRo
    have hp := hv.accPtr_toNat (Nat.le_refl specs.length)
    have hA : ACC_MEM_LO.toNat = 0x400000000 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hNw := ix_nowrap (off := accOffsetNat specs specs.length) hP.small rfl
    rw [UInt64.toNat_add, h8, hp, hA, Nat.mod_eq_of_lt hNw]
    exact prog_nowrap (off := accOffsetNat specs specs.length) hP.small rfl
  hRodataLo := hRo

private theorem serializedLayout_headers {s : SvmState} {specs : List SerializedAccSpec}
    {ixLen : UInt64} (hv : ValidSerializedInput s ACC_MEM_LO specs ixLen)
    (hP : PlainAccounts specs ixLen) (rodataBase : Ptr)
    (hRo : rodataBase.toNat + 2 ^ 32 + maxTrackedRodataOff.toNat + 1024 ≤ ACC_MEM_LO.toNat) :
    (serializedLayout hv hP rodataBase hRo).InitHeadersIntact s.mem := by
  intro sl hsl
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hsl
  have hDup := hP.noDup _ (List.getElem_mem k.isLt)
  have hsv := hv.slotsValid k.val k.isLt
  simp only [ValidAccSlot, hDup, Bool.false_eq_true, ↓reduceIte] at hsv
  show loadBytes s.mem (accPtr ACC_MEM_LO specs k.val + ABI.accDataLenOffset) .b8 =
      UInt64.ofNat (specs[k.val]).dataLen.toNat ∧
    loadBytes s.mem (accPtr ACC_MEM_LO specs k.val) .b1 = 255
  refine ⟨?_, ?_⟩
  · rw [UInt64.ofNat_toNat, ← CompileProofs.svmState_readU64_eq_loadBytes]
    exact hsv.2.2.2.2.2.2.2.1
  · show (s.mem (accPtr ACC_MEM_LO specs k.val)).toUInt64 = 255
    rw [show s.mem (accPtr ACC_MEM_LO specs k.val) = ABI.nonDupMarker from hsv.1]
    rfl

private theorem serializedLayout_ixHeaders {s : SvmState} {specs : List SerializedAccSpec}
    {ixLen : UInt64} (hv : ValidSerializedInput s ACC_MEM_LO specs ixLen)
    (hP : PlainAccounts specs ixLen) (rodataBase : Ptr)
    (hRo : rodataBase.toNat + 2 ^ 32 + maxTrackedRodataOff.toNat + 1024 ≤ ACC_MEM_LO.toNat) :
    (serializedLayout hv hP rodataBase hRo).IxHeadersIntact s.mem := by
  refine ⟨?_, ?_⟩
  · show loadBytes s.mem ACC_MEM_LO .b8 = UInt64.ofNat (List.ofFn (serializedSlot hv hP)).length
    rw [List.length_ofFn, ← CompileProofs.svmState_readU64_eq_loadBytes]
    exact hv.numAccsEq
  · show loadBytes s.mem (accPtr ACC_MEM_LO specs specs.length + 8 - 8) .b8 =
      UInt64.ofNat ixLen.toNat
    rw [UInt64.add_sub_cancel, UInt64.ofNat_toNat, ← CompileProofs.svmState_readU64_eq_loadBytes]
    exact hv.ixLenEq

/-! ### 2. The read-bounds fact and its chain companion -/

/-- Every memory access of `prog` is within live account data, on every `ChainExecSpec`
    transaction without duplicate accounts and with at least `cert.minSlots` accounts. -/
def ReadBoundsSafe (rodataBytes : ByteArray) (rodataBase : UInt64)
    (cpiTcb : VerifyCpiHandler → Prop) (cert : DataLenBoundsCert) (prog : Program) : Prop :=
  ∀ (s : SvmState) (x : Input), ChainExecSpec rodataBytes rodataBase cpiTcb s x →
  ∀ (specs : List SerializedAccSpec) (ixLen : UInt64)
    (hv : ValidSerializedInput s ACC_MEM_LO specs ixLen) (hP : PlainAccounts specs ixLen)
    (hRo : rodataBase.toNat + 2 ^ 32 + maxTrackedRodataOff.toNat + 1024 ≤ ACC_MEM_LO.toNat),
    cert.minSlots ≤ specs.length →
    (funcHasNoCpi prog.entry = true ∨
      CpiHostBounded (serializedLayout hv hP rodataBase hRo) x.hostState) →
  ∀ (b0 : Block) (c : IRCursor), findBlock? prog.entry.blocks.toList 0 = some b0 →
    IRReachWithCalls prog (initCursor prog x b0) c →
  ∀ (st : Stmt) (rest : List Stmt), c.stmts = st :: rest →
    StmtAccessInBounds ((serializedLayout hv hP rodataBase hRo).liveRegions c.st.mem) c.st st

/-- An accepted certificate gives `ReadBoundsSafe`. -/
theorem readBoundsSafe_of_check {rodataBytes : ByteArray} {rodataBase : UInt64}
    {cpiTcb : VerifyCpiHandler → Prop} {cert : DataLenBoundsCert} {prog : Program}
    (hOk : checkDataLenBounds cert prog = true) (hRank : cert.entry.rank ≤ 64)
    (hStd : usesIxParam cert = false := by rfl) :
    ReadBoundsSafe rodataBytes rodataBase cpiTcb cert prog := by
  intro s x hExec specs ixLen hv hP hRo hMin hCpi b0 c hB0 hReach st rest hSt
  obtain ⟨_, _, _, _, _, _, _, hC, hSp, hRoX, _, _⟩ := hExec
  have hMem : x.initMem = s.mem := hC.inputRep.1
  have hSpN : x.initStackSp.toNat = 0x200001000 := by
    rw [hSp]
    decide
  have hCell : stackCell.toNat = 0x20003FFF8 := by decide
  have hAcc : ACC_MEM_LO.toNat = 0x400000000 := rfl
  -- The frames end below the input region, and below the buffers when the certificate bounds them.
  obtain ⟨top, hTop, hHi, hUsed⟩ : ∃ top, top ≤ ACC_MEM_LO.toNat ∧
      x.initStackSp.toNat + 4096 * cert.entry.rank + 66560 ≤ top ∧
      ∀ n, cert.entry.paramUsed = some n → top ≤ stackCell.toNat := by
    cases hU : cert.entry.paramUsed with
    | none => exact ⟨_, Nat.le_refl _, by omega, fun _ h => nomatch h⟩
    | some n =>
      have hRank32 := checkDataLenBounds_rank hOk hU
      exact ⟨_, by omega, by omega, fun _ _ => Nat.le_refl _⟩
  have hValid : ValidDataLenEntryState cert
      { serializedLayout hv hP rodataBase hRo with stackTop := top, hStackTop := hTop } prog x :=
    { hMinSlots := by
        show cert.minSlots ≤ (List.ofFn (serializedSlot hv hP)).length
        rw [List.length_ofFn]
        exact hMin
      hHeaders := by
        rw [hMem]
        exact serializedLayout_headers hv hP rodataBase hRo
      hIxHeaders := by
        rw [hMem]
        exact serializedLayout_ixHeaders hv hP rodataBase hRo
      hStdAbi := hStd
      hInputPtr := hC.ptrEq
      hRodata := hRoX
      hStackLo := by
        rw [hSp]
        decide
      hStackHi := hHi
      hUsed := fun n hn => ⟨hUsed n hn, by
        rw [hC.stackZero]
        exact Nat.zero_le n⟩ }
  rcases hCpi with hNo | hHost
  · exact (checkDataLenBounds_sound_no_cpi hOk hValid hNo hB0 hReach).2 st rest hSt
  · exact (checkDataLenBounds_sound hOk hValid hHost hB0 hReach).2 st rest hSt

/-- `ChainRefines` together with the read-bounds fact for `prog`. -/
structure ChainRefinesReadSafe (elfBytes textBytes rodataBytes : ByteArray) (rodataBase : UInt64)
    (cpiTcb : VerifyCpiHandler → Prop) (dispatch : Ptr → SolanaM Unit)
    (cert : DataLenBoundsCert) (prog : Program) : Prop
    extends ChainRefines elfBytes textBytes rodataBytes rodataBase cpiTcb dispatch where
  readSafe : ReadBoundsSafe rodataBytes rodataBase cpiTcb cert prog

/-- Attach the read-bounds fact to a replay certificate's `ChainRefines`.  The program checked is
    the certificate's own optimized IR, so it cannot be swapped for an unrelated one. -/
theorem _root_.LeanSVM.Compiler.StrictElfDischargeCursor.FullCursorReplayCertificate.toChainRefinesReadSafe
    (c : FullCursorReplayCertificate) {rodataBase : UInt64} {cpiTcb : VerifyCpiHandler → Prop}
    {dispatch : Ptr → SolanaM Unit} {cert : DataLenBoundsCert}
    (hRef : ChainRefines c.elfBytes c.elfReplay.textChunk.bytes c.optReplay.optProg.rodata
      rodataBase cpiTcb dispatch)
    (hOk : checkDataLenBounds cert c.optReplay.optProg = true) (hRank : cert.entry.rank ≤ 64)
    (hStd : usesIxParam cert = false := by rfl) :
    ChainRefinesReadSafe c.elfBytes c.elfReplay.textChunk.bytes c.optReplay.optProg.rodata
      rodataBase cpiTcb dispatch cert c.optReplay.optProg :=
  { hRef with readSafe := readBoundsSafe_of_check hOk hRank hStd }

end LeanSVM.Svm

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Svm"
