import LeanSVM.Verify.CalleeForward

namespace LeanSVM.Verify.CpiCallerTransport.Forwarded
open CpiInvokeAuto AgaveAuto WireAuto.CpiBufAuto

/-- A single definitional equality checks both the account order and the requested privileges. -/
theorem route_entry {n : Nat} {α : Type} (view : α → AccountView)
    (route : Fin n → α × UInt8 × UInt8) {entries : List MetaEntry}
    (table : entries = List.ofFn fun i => (view (route i).1, (route i).2)) (j : Fin n) :
    entries[j.val]? = some (view (route j).1, (route j).2) := by
  subst entries
  rw [List.getElem?_eq_getElem (by simp), List.getElem_ofFn]

private theorem lookup {i : Nat} {p : AccountView} {w sg : UInt8} {entries : List MetaEntry}
    (v : SvmState) (base : Ptr) (get : entries[i]? = some (p, w, sg)) :
    (expectedCpiMetasList entries)[i]? = some (expectedCpiMeta p w sg) ∧
    ∃ ip, (expectedCpiInfosList v base (entries.map Prod.fst))[i]? = some (expectedCpiInfo v ip p) := by
  induction entries generalizing i base with
  | nil => simp at get
  | cons e es ih =>
    cases i with
    | zero =>
      have same : e = (p, w, sg) := Option.some.inj get
      subst e
      exact ⟨rfl, base, rfl⟩
    | succ i => exact ih (base + 56) get

/-- When account infos follow the order of the metas, one lookup recovers the complete slot. -/
theorem of_ordered {s v u t : SvmState} {i : Nat} {p : AccountView} {w sg : UInt8}
    {call : CpiCallArgs} {program : AccountView} {ix : ByteSlice} {entries : List MetaEntry}
    {views : List AccountView} {pid inner linked ret}
    (wire : CpiInvokeSpec v u call program ix entries views) (hi : v.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (priv : cpiPrivilegesValid u.mem (call.inv u) = true)
    (order : entries.map Prod.fst = views)
    (headers : ∀ a ∈ views, inAccMem a 88) (distinct : (views.map (accKey v)).Nodup)
    (run : marshalCpiCalleeStateWith pid u.mem (call.inv u) inner linked ret = some t)
    (get : entries[i]? = some (p, w, sg))
    (clean : HdrEq s v p)
    (slots : ∀ e ∈ entries, CallerSlotConsistent v e.1 (e.2.1 != 0))
    (plain : ∀ a ∈ views, cpiNoProgramRecord v.mem v.callerSlots a.keyPtr) :
    Forwarded s u t p (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) i) w sg := by
  obtain ⟨res, keys⟩ := CpiSlotEffect.ordered wire hi headers order distinct plain
  obtain ⟨item, ip, info⟩ := lookup v call.infosPtr get
  rw [order] at info
  have mem := List.mem_of_getElem? get
  have hp := headers p (by
    rw [← order]
    exact List.mem_map.mpr ⟨(p, w, sg), mem, rfl⟩)
  exact of_marshal (p := p) (w := w) (sg := sg) (i := i) wire hi priv res keys run hp clean
    item info (slots (p, w, sg) mem) fun cs among program key => by
      have listed : p ∈ views := order ▸ List.mem_map_of_mem (f := Prod.fst) mem
      exact absurd (List.find?_eq_none.mp (plain p listed) cs among) (by simp [program, key])

end LeanSVM.Verify.CpiCallerTransport.Forwarded
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CpiCallerTransport.Forwarded."
