import LeanSVM.Verify.CpiInvokeAuto
import LeanSVM.Verify.TxBuilderAuto
import LeanSVM.Verify.TxCommitFrame
import LeanSVM.Verify.LinkedCpiAuto
import LeanSVM.Verify.CpiCommitAuto
import LeanSVM.Verify.Hygiene

/-! Restore a marshalled invocation after reasoning about its serialized account view. -/
namespace LeanSVM.Verify.CpiReadback
open LeanSVM LeanSVM.Verify LinkedCpiAuto
/-- Retain the nested invocation's allocation, writeback and return-data state during a token CPI. -/
def withFrame (ctx base : SvmState) : SvmState :=
  { base with
    txDataAllocated := ctx.txDataAllocated, cpiBaselineMem := ctx.cpiBaselineMem,
    cpiBaselineSlots := ctx.cpiBaselineSlots, cpiReturnDataHandler := ctx.cpiReturnDataHandler,
    linkedCalleeProgs := ctx.linkedCalleeProgs }

theorem restore (ctx : SvmState) : withFrame ctx (eraseCpiFrame ctx) = ctx := rfl
theorem frameKey (ctx s : SvmState) (p : Ptr) : readPubkey (withFrame ctx s) p = readPubkey s p := rfl
theorem frameWord (ctx s : SvmState) (p : Ptr) : (withFrame ctx s).readU64 p = s.readU64 p := rfl

theorem word_of_bytes {m1 m2 : UInt64 → UInt8} {p1 p2 off : UInt64}
    (h : ∀ k : Nat, k < 8 → m1 (p1 + UInt64.ofNat (off.toNat + k)) = m2 (p2 + UInt64.ofNat (off.toNat + k))) :
    memReadU64 m1 (p1 + off) = memReadU64 m2 (p2 + off) :=
  CpiCommitAuto.memReadU64_eq_of_8bytes_ptrs fun k hk => by
    have hb := h k hk
    rwa [UInt64.ofNat_add, UInt64.ofNat_toNat, ← u64_add_assoc, ← u64_add_assoc] at hb

variable {mem : UInt64 → UInt8} {inv : CpiInvocation}
theorem resolvedSpec {resolved : List CpiAccountInfo} (hRes : resolveCpiInfos mem inv = some resolved)
    {i : Nat} (hi : i < resolved.length) :
    (cpiCalleeAccSpecs mem inv)[i]? = some ((cpiCalleeAccSpecsOf mem inv resolved)[i]'(by
      rw [cpiCalleeAccSpecsOf_length]
      exact hi)) := by
    simp only [cpiCalleeAccSpecs, hRes]
    exact List.getElem?_eq_getElem _

open CpiInvokeAuto CpiCommitAuto

/-- Resolution selects the first matching caller info, even when the pool also contains executables. -/
theorem resolved_active {resolved : List CpiAccountInfo} (res : resolveCpiInfos mem inv = some resolved)
    {i : Nat} (hi : i < resolved.length) (passed : resolved[i] ∈ inv.infos)
    (valid : cpiPrivilegesValid mem inv = true) (wr : cpiMetaAllowsWrite mem inv resolved[i] = true) :
    resolved[i] ∈ cpiActiveInfos mem inv := by
  apply mem_cpiActiveInfos_of_writable_find? _ _ _ valid wr
  have hm : i < (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat).length := by
    rw [decodeCpiMetas_length, ← resolveCpiInfos_length res]
    exact hi
  have got := resolveCpiInfos_getElem res hm hi
  unfold resolveCpiInfo resolveKey at got
  have key := List.find?_some got
  replace key := of_decide_eq_true key
  rw [← key] at got
  change resolveCpiInfo mem inv resolved[i].keyPtr = _ at got
  rw [resolveCpiInfo_eq_match] at got
  split at got
  · rename_i found
    exact found.trans got
  · rename_i empty
    exact absurd (List.find?_eq_none.mp empty _ passed) (by simp [memEq32_self])

/-- A writable resolved account owned by the callee. All reads concern the original data span. -/
structure OwnedSlot (call : CpiCallArgs) (s t : SvmState) (a : CpiAccountInfo) : Prop where
  word : ∀ off : UInt64, off.toNat + 8 ≤ a.dataLen.toNat →
    t.readU64 (a.dataPtr + off) = memReadU64 (proposal call s) (a.dataPtr + off)
  byte : ∀ off : UInt64, off.toNat < a.dataLen.toNat →
    t.readU8 (a.dataPtr + off) = proposal call s (a.dataPtr + off)

theorem ownedSlot {s t : SvmState} {call : CpiCallArgs} {resolved views}
    (run : SignedCpiCallSpec call s t)
    (res : resolveCpiInfos s.mem (call.inv s) = some resolved)
    (geom : CpiSlotsGeom resolved views) {i : Nat} (hi : i < resolved.length)
    (passed : resolved[i] ∈ (call.inv s).infos) (wr : cpiMetaAllowsWrite s.mem (call.inv s) resolved[i] = true)
    (own : memEq32 s.mem resolved[i].ownerPtr (call.inv s).progKeyPtr = true) :
    OwnedSlot call s t resolved[i] := by
  have active := resolved_active res hi passed run.privileges wr
  have shape := geom.shape i hi
  have bound := shape.accNW
  have off := shape.ptrs.2.2.2.1
  have lo := shape.accLo
  have small : MAX_PERMITTED_DATA_INCREASE.toNat ≤ STACK_MEM_HI.toNat := by decide
  exact ⟨fun _ => run.writeback_owned_u64 active wr own (by omega) (by omega),
    fun _ => run.writeback_owned_u8 active wr own (by omega) (by omega)⟩

open TxCommitFrame

/-- Lift a typed callee effect to the caller's committed account. The caller must leave this
    record alone on both sides of the call. Other records and the caller's stack may change. -/
theorem commitEffect {c ms sg ix pid n} {b : TxSlotBundle c ms sg ix pid n}
    {i : Fin n} {s t post : SvmState} {α : Type} (codec : TypedStructCodec α) (effect : α → α → Prop)
    (wr : WritableSlot b i)
    (owner : accOwner post (b.slotPtr i.val) = (b.acct i).owner)
    (len : (post.readU64 (b.slotPtr i.val + ABI.accDataLenOffset)).toNat = (b.acct i).data.size)
    (fit : codec.size.toNat ≤ (b.acct i).data.size)
    (before : AccMemUnchanged b.sPre s (b.dataPtr i.val) codec.size)
    (after : AccMemUnchanged t post (b.dataPtr i.val) codec.size)
    (step : effect (codec.read s (b.dataPtr i.val)) (codec.read t (b.dataPtr i.val))) :
    effect (codec.readBytes (b.acct i).data)
      (codec.readBytes ((commitTx c ms sg post).acctOrEmpty (b.key i)).data) := by
  have read := readback_of_fields wr owner len
  have span : SpanValid (b.dataPtr i.val) codec.size := by
    have := read.span_valid.2
    exact ⟨read.span_valid.1, by omega⟩
  rw [read.readStruct codec fit, codec.read_local span after, ← TxBuilderAuto.readStruct b wr.1 codec fit,
    ← codec.read_local span before]
  exact step

end LeanSVM.Verify.CpiReadback
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CpiReadback."
