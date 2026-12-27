import LeanSVM.Verify.CalleeSlots
import LeanSVM.Verify.CpiSlotEffect

namespace LeanSVM.Verify.CpiCallerTransport
open CpiSlotEffect WireAuto.CpiBufAuto ConstructiveAuto
open AccountView (dataPtr)

structure CalleeEntry (s : SvmState) (specs : List SerializedAccSpec) (width : UInt64)
    : Prop extends CalleeSlots s specs width where
  base : s.cpiBaselineMem = some s.mem
  slots : s.cpiBaselineSlots = cpiBaselineSlotsOf specs
  privileges : ∀ j (hj : j < specs.length),
    s.callerSlotPrivileges (accPtr ACC_MEM_LO specs j + ABI.accLamportsOffset) =
      some (specs[j].isSigner != 0, specs[j].isWritable != 0)
  table : s.callerSlots = callerSlotsOfSpecs ACC_MEM_LO specs

namespace CalleeEntry

variable {s : SvmState} {specs : List SerializedAccSpec} {width : UInt64} {j : Nat}
local notation "a" k:max => accPtr ACC_MEM_LO specs k

theorem of_marshal {pid mem inv inner linked ret} {resolved : List CpiAccountInfo}
    (run : marshalCpiCalleeStateWith pid mem inv inner linked ret = some s)
    (res : resolveCpiInfos mem inv = some resolved) (keys : (resolved.map (cpiInfoKey mem)).Nodup) :
    CalleeEntry s (cpiCalleeAccSpecs mem inv) inv.dataLen := by
  have valid := marshalCpiCalleeState_valid_input run
  have layout := CalleeSlots.of_marshal run res keys valid
  have ⟨base, slots⟩ := marshalCpiCalleeStateWith_baseline run
  have table : s.callerSlots = callerSlotsOfSpecs ACC_MEM_LO (cpiCalleeAccSpecs mem inv) := by
    have unfolded := run
    unfold marshalCpiCalleeStateWith at unfolded
    split at unfolded
    · simp only [Option.some.injEq] at unfolded
      subst unfolded
      rfl
    · cases unfolded
  refine ⟨layout, base, slots, fun k hk => ?_, table⟩
  let ss := cpiCalleeAccSpecs mem inv
  let p (i : Nat) := accPtr ACC_MEM_LO ss i + ABI.accLamportsOffset
  have nz : p k ≠ 0 := by
    have lo := valid.accPtr_toNat (Nat.le_of_lt hk)
    have fit := (slot_bounds valid hk (layout.full k hk)).1.2
    have pos : 0 < ACC_MEM_LO.toNat := by decide
    have n : ABI.accLamportsOffset.toNat = 72 := rfl
    intro e
    have eq := congrArg UInt64.toNat e
    change (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) k + ABI.accLamportsOffset).toNat = 0 at eq
    rw [u64_add_toNat_noWrap (by omega)] at eq
    omega
  have find : (List.range ss.length).find? (fun i => p k == p i) = some k := by
    cases eq : (List.range ss.length).find? (fun i => p k == p i) with
    | none => exact False.elim (List.find?_eq_none.mp eq k (List.mem_range.mpr hk) (beq_self_eq_true _))
    | some i =>
      have hi := List.mem_range.mp (List.mem_of_find?_eq_some eq)
      have b : (p k == p i) = true := List.find?_some (p := fun t => p k == p t) eq
      have same := beq_iff_eq.mp b
      have raw : accPtr ACC_MEM_LO ss k = accPtr ACC_MEM_LO ss i := by
        unfold p at same
        simpa using congrArg (fun x => x - ABI.accLamportsOffset) same
      rw [valid.accPtr_inj hk hi raw]
  have full := layout.full k hk
  unfold marshalCpiCalleeStateWith at run
  split at run
  · cases run
    dsimp only [p, ss] at nz find
    simp only [pinCpiCallerSlots, find, beq_iff_eq, nz, ↓reduceIte, Option.bind_some,
      List.getElem?_eq_getElem hk, full, Bool.false_eq_true]
  contradiction

variable (h : CalleeEntry s specs width)
include h

theorem key (lt : j < specs.length) : accKey s (a j) = specs[j].key := by
  have slot := h.valid.slotsValid j lt
  simp only [ValidAccSlot, h.full _ lt, Bool.false_eq_true, ↓reduceIte] at slot
  exact slot.2.2.2.2.1

theorem distinctKeys {i : Nat} (hi : i < specs.length) (hj : j < specs.length) (ne : i ≠ j) :
    accKey s (a i) ≠ accKey s (a j) := by
  rw [h.key hi, h.key hj]
  have earlier {k l : Nat} (hl : l < specs.length) (lt : k < l) :
      (specs[k]'(Nat.lt_trans lt hl)).key ≠ specs[l].key :=
    ((h.cert_iff hl (m := false)).mpr rfl).uniq k (Nat.lt_trans lt hl) (Nat.ne_of_lt lt) (h.full _ _)
  exact (Nat.lt_or_gt_of_ne ne).elim (earlier hj) fun gt => Ne.symm (earlier hi gt)

theorem baseline : TransferBaseline s := by
  intro _
  rw [h.slots]
  refine ⟨refreshed_valid h.valid (MemStackOr.refl _ _) h.base _, ?_⟩
  intro slot hs
  obtain ⟨k, hk, nd, rfl⟩ := baseline_index hs
  rw [h.base, Option.getD_some]
  dsimp only
  rw [memReadU64_eq_readU64, Nat.add_assoc]
  have span := (slot_bounds h.valid hk nd).1
  exact ⟨stackHi_le_of_accLo span.1, span.2⟩

theorem caller (lt : j < specs.length) : CallerAccount s (a j) := by
  have span := (slot_bounds h.valid lt (h.full _ lt)).1.2
  refine ⟨?_, by omega, ?_, callerRecorded_of_table h.valid h.table lt (h.full _ lt)⟩
  · rw [h.valid.accPtr_toNat (Nat.le_of_lt lt)]
    omega
  · rw [h.privileges _ lt]
    simp

theorem writable (lt : j < specs.length) (w : s.readU8 (a j + ABI.accIsWritableOffset) ≠ 0) :
    SplTokenSpecs.accCallerWritable s (a j) = true := by
  have slot := h.valid.slotsValid j lt
  simp only [ValidAccSlot, h.full _ lt, Bool.false_eq_true, ↓reduceIte] at slot
  unfold SplTokenSpecs.accCallerWritable
  rw [h.privileges _ lt]
  exact bne_iff_ne.mpr (slot.2.2.1 ▸ w)

theorem region (lt : j < specs.length) {n : UInt64}
    (fit : n.toNat ≤ 88 + (s.readU64 (a j + ABI.accDataLenOffset)).toNat) :
    Region ACC_MEM_LO specs j (a j) n :=
  have geom := slot_bounds h.valid lt (h.full _ lt)
  ⟨lt, geom.1.mono fit, Nat.le_refl _, Nat.add_le_add_left (Nat.le_trans fit geom.2) _⟩

end CalleeEntry
end LeanSVM.Verify.CpiCallerTransport
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CpiCallerTransport.CalleeEntry."
