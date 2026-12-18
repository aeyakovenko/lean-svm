import LeanSVM.Verify.CalleeEntry

namespace LeanSVM.Verify.CpiCallerTransport
open CpiInvokeAuto AgaveAuto

variable {v u : SvmState} {call : CpiCallArgs} {program : AccountView} {ix : ByteSlice}
  {entries : List MetaEntry} {views : List AccountView} {resolved : List CpiAccountInfo}
  {inv : CpiInvocation} {mem : UInt64 → UInt8} {acc : AccountView} {w sg : UInt8} {ip : Ptr} {i : Nat}

private def Grants (m : CpiAccountMeta) (info : CpiAccountInfo) (mem : UInt64 → UInt8)
    (inv : CpiInvocation) : Prop :=
  (m.isWritable = true → (cpiCallerPrivileges inv.callerSlotPrivileges mem info).2 = true) ∧
  (m.isSigner = true → ((cpiCallerPrivileges inv.callerSlotPrivileges mem info).1 ||
    cpiSignedBySeeds mem inv.callerProgramId info.keyPtr inv.seedsPtr inv.seedsLen) = true)

local notation "metas" => decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat

private theorem granted (priv : cpiPrivilegesValid mem inv = true)
    (res : resolveCpiInfos mem inv = some resolved)
    (hm : metas[i]? = some (expectedCpiMeta acc w sg))
    (hi : resolved[i]? = some (expectedCpiInfo v ip acc))
    (slot : inv.callerSlots = [] ∨ ∃ cs,
      cpiCallerSlotLookup mem inv acc.keyPtr = some cs ∧ cs.info.keyPtr = acc.keyPtr ∧
      cs.info.lamportsPtr = acc + ABI.accLamportsOffset) :
    Grants (expectedCpiMeta acc w sg) (expectedCpiInfo v ip acc) mem inv := by
  obtain ⟨mj, eq⟩ := List.getElem?_eq_some_iff.mp hm
  obtain ⟨ij, inf⟩ := List.getElem?_eq_some_iff.mp hi
  have nz : inv.metasLen ≠ 0 := by
    rw [resolveCpiInfos_length res] at ij
    exact fun e => Nat.not_lt_zero _ (e ▸ ij)
  have valid := (((cpiMetasResolveOk_eq_true_iff mem inv).mp priv).2.2.2 nz).2
  unfold Grants
  split at valid
  · obtain ⟨rs, ok, all⟩ := valid
    cases Option.some.inj (ok.symm.trans res)
    have good := all i mj ij
    rw [eq, inf] at good
    exact ⟨fun hw => by simpa only [hw, Bool.not_true, Bool.false_or] using good.1,
      fun hs => by simpa only [hs, Bool.not_true, Bool.false_or] using good.2⟩
  · rename_i nonempty
    obtain ⟨cs, find, key, lamports⟩ := slot.resolve_left fun e => nonempty (e ▸ rfl)
    have good := valid _ (List.mem_of_getElem? hm)
    change cpiCallerSlotLookup mem inv (expectedCpiMeta acc w sg).pubkeyPtr = some cs at find
    rw [find] at good
    simp only [cpiCallerPrivileges, key, lamports, expectedCpiMeta, expectedCpiInfo] at good ⊢
    refine ⟨fun hw => ?_, fun hs => ?_⟩
    · have g := good.2.1
      rw [hw] at g
      exact (Bool.and_eq_true_iff.mp g).1
    simpa only [hs, Bool.not_true, Bool.false_or] using good.2.2

theorem permissions (wire : CpiInvokeSpec v u call program ix entries views)
    (hi : v.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (priv : cpiPrivilegesValid u.mem (call.inv u) = true)
    (res : resolveCpiInfos u.mem (call.inv u) = some resolved)
    (entry : (expectedCpiMetasList entries)[i]? = some (expectedCpiMeta acc w sg))
    (info : resolved[i]? = some (expectedCpiInfo v ip acc))
    (slot : CallerSlotConsistent v acc (w != 0)) :
    let inv := call.inv u
    let a := expectedCpiInfo v ip acc
    (w ≠ 0 → cpiMetaAllowsWrite u.mem inv a = true) ∧
      (sg ≠ 0 → cpiMetaAllowsSign u.mem inv a = true) := by
  let inv := call.inv u
  have slots : inv.callerSlots = decodeCpiCallerSlots u.mem v.callerSlotOrigDataLens := by
    rw [← wire.origDataLens]
    rfl
  have agree := fun x hx => wire.above x (Nat.le_trans hi hx)
  rw [← wire.metas] at entry
  have good := granted priv res entry info (by
    rcases slot with none | ⟨cs, _, _, key, lam, same⟩
    · exact Or.inl (slots.trans (none.2 u.mem agree))
    right
    refine ⟨cs, ?_, key, lam⟩
    unfold cpiCallerSlotLookup
    rw [slots]
    exact same u.mem agree)
  have nz : inv.metasLen ≠ 0 := by
    have h := (List.getElem?_eq_some_iff.mp info).choose
    rw [resolveCpiInfos_length res] at h
    exact fun e => Nat.not_lt_zero _ (e ▸ h)
  have ptr := ((cpiMetasResolveOk_eq_true_iff u.mem inv).mp priv).2.2.1 nz
  have eq : memEq32 u.mem acc.keyPtr acc.keyPtr = true := (memEq32_iff_memReadPubkey ..).mpr rfl
  unfold inv at nz ptr
  dsimp only
  constructor
  · intro hw
    have yes := good.1 (bne_iff_ne.mpr hw)
    simp only [cpiMetaAllowsWrite, yes, beq_false_of_ne nz, beq_false_of_ne ptr, Bool.not_true,
      Bool.or_self, Bool.false_eq_true, ↓reduceIte, List.any_eq_true]
    exact ⟨_, List.mem_of_getElem? entry, Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr hw, eq⟩⟩
  intro hs
  have yes := good.2 (bne_iff_ne.mpr hs)
  simp only [cpiMetaAllowsSign, beq_false_of_ne nz, beq_false_of_ne ptr, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte, yes, Bool.true_and, List.any_eq_true]
  exact ⟨_, List.mem_of_getElem? entry, Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr hs, eq⟩⟩

end LeanSVM.Verify.CpiCallerTransport
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CpiCallerTransport.permissions"
