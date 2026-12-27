import LeanSVM.Verify.CalleeImage
import LeanSVM.Verify.CalleeGrant

namespace LeanSVM.Verify.CpiCallerTransport
open CpiInvokeAuto AgaveAuto WireAuto.CpiBufAuto
open AccountView (dataPtr)

structure Forwarded (s u t : SvmState) (p q : AccountView) (w sg : UInt8) : Prop where
  key : accKey t q = accKey s p
  owner : accOwner t q = accOwner s p
  size : t.readU64 (q + ABI.accDataLenOffset) = s.readU64 (p + ABI.accDataLenOffset)
  exec : s.mem (p + ABI.accIsExecutableOffset) = 0 → t.mem (q + ABI.accIsExecutableOffset) = 0
  write : w ≠ 0 → t.readU8 (q + ABI.accIsWritableOffset) ≠ 0
  sign : sg ≠ 0 → t.readU8 (q + ABI.accIsSignerOffset) ≠ 0
  data : ∀ k < (s.readU64 (p + ABI.accDataLenOffset)).toNat,
    t.mem (dataPtr q + UInt64.ofNat k) = u.mem (dataPtr p + UInt64.ofNat k)

namespace Forwarded

variable {s v u t : SvmState} {p q : AccountView} {w sg : UInt8}

theorem image (f : Forwarded s u t p q w sg) {acct : ChainAcct} (a : AccountImage s p acct)
    {len : UInt64} (size : acct.data.size = len.toNat) (span : SpanValid (dataPtr p) len)
    (same : AccMemUnchanged s u (dataPtr p) len) : AccountImage t q acct := by
  refine ⟨f.owner.trans a.owner, (congrArg UInt64.toNat f.size).trans a.size,
    fun e => f.exec (a.exec e), fun k hk => ?_⟩
  rw [f.data _ (a.size.symm ▸ hk), a.bytes _ hk]
  apply same
  have := span.2
  unfold inSpan
  rw [u64_add_ofNat_toNat_noWrap (by omega)]
  omega

theorem of_marshal {call : CpiCallArgs} {program : AccountView} {ix : ByteSlice}
    {entries : List MetaEntry} {views : List AccountView} {resolved : List CpiAccountInfo}
    {ip : Ptr} {i : Nat} {pid inner linked ret}
    (wire : CpiInvokeSpec v u call program ix entries views) (hi : v.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (priv : cpiPrivilegesValid u.mem (call.inv u) = true)
    (res : resolveCpiInfos u.mem (call.inv u) = some resolved)
    (keys : (resolved.map (cpiInfoKey u.mem)).Nodup)
    (run : marshalCpiCalleeStateWith pid u.mem (call.inv u) inner linked ret = some t)
    (header : inAccMem p 88) (clean : HdrEq s v p)
    (entry : (expectedCpiMetasList entries)[i]? = some (expectedCpiMeta p w sg))
    (info : resolved[i]? = some (expectedCpiInfo v ip p))
    (slot : CallerSlotConsistent v p (w != 0)) (record : ProgramRecordOwn v p) :
    Forwarded s u t p (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) i) w sg := by
  let inv := call.inv u
  have granted := permissions wire hi priv res entry info slot
  have eq := clean.trans (HdrEq.of_unchanged (s' := u) header fun x hx =>
    (wire.above x (Nat.le_trans hi (Nat.le_trans (stackHi_le_of_accLo header.1) hx.1))).symm)
  have layout := CalleeEntry.of_marshal run res keys
  obtain ⟨lt, get⟩ := List.getElem?_eq_some_iff.mp info
  have idx : i < (cpiCalleeAccSpecs u.mem inv).length := by rwa [cpiCalleeAccSpecs_length res]
  have nd := layout.full i idx
  have shape : (cpiCalleeAccSpecs u.mem inv)[i] = cpiCalleeAccSpec u.mem inv (expectedCpiInfo v ip p) := by
    unfold inv
    simp only [cpiCalleeAccSpecs, res, cpiCalleeAccSpecsOf_eq_map_of_nodup u.mem _ resolved keys,
      List.getElem_map, get]
  unfold inv at shape
  have facts := layout.valid.slotsValid i idx
  simp only [ValidAccSlot, shape] at facts
  refine ⟨facts.2.2.2.2.1.trans eq.key, facts.2.2.2.2.2.1.trans eq.owner,
    facts.2.2.2.2.2.2.2.1.trans clean.dataLen, ?_, ?_, ?_, ?_⟩
  · intro nonexec
    refine facts.2.2.2.1.trans ?_
    have unrecorded : cpiNoProgramRecord u.mem (call.inv u).callerSlots (AccountView.keyPtr p) :=
      wire.noProgramRecord hi (AccWindow.of_inAccMem header)
        (record.noProgramRecord (clean.isExecutable.trans nonexec) rfl)
    change (if cpiIsExecutableKey u.mem (call.inv u) (AccountView.keyPtr p) = true then (1 : UInt8) else 0) = 0
    rw [cpiIsExecutableKey_eq_false_of_noProgramRecord unrecorded]
    rfl
  · intro hw
    rw [facts.2.2.1]
    simp only [cpiCalleeAccSpec, granted.1 hw, ↓reduceIte]
    decide
  · intro hs
    rw [facts.2.1]
    simp only [cpiCalleeAccSpec, granted.2 hs, ↓reduceIte]
    decide
  intro k hk
  rw [← clean.dataLen] at hk
  have byte := marshalCpiCalleeState_data_byte run res lt nd (off := k) (by
    rw [get]
    exact hk)
  rw [get] at byte
  exact byte

end Forwarded
end LeanSVM.Verify.CpiCallerTransport
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CpiCallerTransport.Forwarded."
