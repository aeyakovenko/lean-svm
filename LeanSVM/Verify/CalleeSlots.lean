import LeanSVM.Verify.CpiCallerTransport
import LeanSVM.Verify.CalleeLink

/-! Recover transportable account certificates for a callee from the original CPI resolution. -/
namespace LeanSVM.Verify.CpiCallerTransport
open AgaveAuto

/-- These properties hold for every invocation resolved to distinct account keys. -/
structure CalleeSlots (s : SvmState) (specs : List SerializedAccSpec) (width : UInt64) : Prop where
  valid : ValidSerializedInput s ACC_MEM_LO specs width
  length : specs.length ≤ 255
  distinct : (specs.map SerializedAccSpec.key).Nodup
  full : ∀ j (hj : j < specs.length), (specs[j]'hj).isDup = false
  lens : s.callerSlotOrigDataLens = origDataLensOfSpecs ACC_MEM_LO specs

namespace CalleeSlots
variable {s : SvmState} {specs : List SerializedAccSpec} {width : UInt64}

theorem of_marshal {pid mem inv inner linked ret} {resolved : List CpiAccountInfo}
    (run : marshalCpiCalleeStateWith pid mem inv inner linked ret = some s)
    (res : resolveCpiInfos mem inv = some resolved) (keys : (resolved.map (cpiInfoKey mem)).Nodup)
    (valid : ValidSerializedInput s ACC_MEM_LO (cpiCalleeAccSpecs mem inv) width) :
    CalleeSlots s (cpiCalleeAccSpecs mem inv) width := by
  have shape : cpiCalleeAccSpecs mem inv = resolved.map (cpiCalleeAccSpec mem inv) := by
    simp only [cpiCalleeAccSpecs, res, cpiCalleeAccSpecsOf_eq_map_of_nodup mem inv resolved keys]
  unfold marshalCpiCalleeStateWith at run
  split at run
  · rename_i ok
    have bound := (cpiCalleeMarshalBoundsBool_eq_true_iff ..).mp ok
    simp only [CpiCalleeMarshalBounds, res] at bound
    refine ⟨valid, ?_, ?_, ?_, ?_⟩
    · rw [shape, List.length_map]
      exact bound.1
    · rw [cpiCalleeAccSpecs_keys_eq res, ← resolveCpiInfos_keys_eq res]
      exact keys
    · rw [shape]
      intro j hj
      rw [List.getElem_map]
      rfl
    cases run
    rfl
  contradiction

/-- A slot whose consistency was checked at entry can be transported across data writes.
Even the executable bit is determined by that check. -/
theorem cert (h : CalleeSlots s specs width) {k : Nat} (lt : k < specs.length) {m : Bool}
    (ok : CallerSlotConsistent s (accPtr ACC_MEM_LO specs k) m) : CallerSlotCert s specs width k m := by
  have uniq : ∀ j (hj : j < k), (specs[j]'(by omega)).isDup = false →
      (specs[j]'(by omega)).key ≠ (specs[k]'lt).key := by
    intro j hj _
    have ne := List.pairwise_iff_getElem.mp h.distinct j k
      (by simpa using Nat.lt_trans hj lt) (by simpa using lt) hj
    simpa only [List.getElem_map] using ne
  have orig : ∀ j (hj : j < specs.length), (specs[j]'hj).isDup = false →
      (s.callerSlotOrigDataLens (accPtr ACC_MEM_LO specs j)).getD (specs[j]'hj).dataLen =
        (specs[j]'hj).dataLen := by
    intro j hj nd
    rw [h.lens, h.valid.origDataLensOfSpecs_accPtr hj nd]
    rfl
  have exec := (CallerSlotConsistent.iff_exec h.valid h.length lt (h.full k lt) uniq orig).mp ok
  have slot := h.valid.slotsValid k lt
  simp only [ValidAccSlot, h.full k lt, Bool.false_eq_true, ↓reduceIte] at slot
  refine ⟨h.valid, h.length, lt, h.full k lt, uniq, ?_, orig⟩
  exact (congrArg (fun v => !m || !(v != 0)) slot.2.2.2.1.symm).trans exec

end CalleeSlots
end LeanSVM.Verify.CpiCallerTransport
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CpiCallerTransport.CalleeSlots."
