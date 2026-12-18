import LeanSVM.Verify.CpiInvokeAuto
import LeanSVM.Verify.TxBuilderAuto
import LeanSVM.Verify.TxCommitFrame
import LeanSVM.Verify.CpiReadback

/-! CPI account resolution, signed writeback and typed caller-side commits. -/
namespace LeanSVM.Verify.CpiSlotEffect
open LeanSVM LeanSVM.Verify
variable {mem : UInt64 → UInt8} {inv : CpiInvocation}
open CpiInvokeAuto CpiCommitAuto

open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem)

/-- Extra executable accounts are searched only after the supplied account list. -/
theorem resolve_append {α κ : Type} [DecidableEq κ] {f : α → κ} {vs ks rs} (extra : List α)
    (ok : resolveKeys f vs ks = some rs) : resolveKeys f (vs ++ extra) ks = some rs := by
  induction ks generalizing rs with
  | nil => exact ok
  | cons k ks ih =>
    unfold resolveKeys at ok ⊢
    split at ok
    · rename_i a as head tail
      unfold resolveKey at head ⊢
      rw [List.find?_append, head, ih tail]
      exact ok
    · contradiction

/-- Decode a single byte opcode and its little-endian amount. -/
theorem amount_packet {p amt : UInt64} {op : UInt8}
    (bytes : memReadBytes mem p 9 = [op] ++ u64ToLeBytes amt) :
    mem p = op ∧ memReadU64 mem (p + 1) = amt := by
  change mem p :: memReadBytes mem (p + 1) 8 = op :: u64ToLeBytes amt at bytes
  rw [memReadBytes_8_eq_u64ToLeBytes, List.cons.injEq] at bytes
  exact ⟨bytes.1, u64ToLeBytes_injective bytes.2⟩

variable {s u : SvmState} {call : CpiCallArgs} {program : AccountView} {ix : ByteSlice}
  {entries : List MetaEntry} {views : List AccountView}

private theorem keys (p : Ptr) (vs : List AccountView) (agree : ∀ v ∈ vs, accKey u v = accKey s v) :
    (expectedCpiInfosList s p vs).map (cpiInfoKey u.mem) = vs.map (accKey s) := by
  induction vs generalizing p with
  | nil => rfl
  | cons v vs ih =>
    simp only [expectedCpiInfosList, List.map_cons]
    rw [List.cons.injEq]
    exact ⟨agree v List.mem_cons_self, ih _ fun a ha => agree a (List.mem_cons_of_mem v ha)⟩

private theorem meta_keys (es : List MetaEntry) :
    (expectedCpiMetasList es).map (cpiMetaKey u.mem) = (es.map Prod.fst).map (accKey u) := by
  induction es with
  | nil => rfl
  | cons e es ih => exact congrArg (List.cons (accKey u e.1)) ih

/-- When the metas list the views in order with distinct keys, key lookup recovers exactly those views. -/
theorem ordered (wire : CpiInvokeSpec s u call program ix entries views)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (headers : ∀ a ∈ views, inAccMem a 88)
    (order : entries.map Prod.fst = views) (unique : (views.map (accKey s)).Nodup) :
    let infos := expectedCpiInfosList s call.infosPtr views
    resolveCpiInfos u.mem (call.inv u) = some infos ∧ (infos.map (cpiInfoKey u.mem)).Nodup := by
  have agree : ∀ a ∈ views, accKey u a = accKey s a := fun a ha =>
    keyAbove_window (AccWindow.of_inAccMem (headers a ha)) fun x hx => wire.above x (Nat.le_trans hi hx)
  have info := keys call.infosPtr views agree
  have nd := info.symm ▸ unique
  refine ⟨?_, nd⟩
  unfold resolveCpiInfos cpiInfoPool
  rw [wire.metas, wire.infos, meta_keys, order, List.map_congr_left agree, ← info]
  exact resolve_append _ (cpi_resolveKeys_positional_of_nodup _ _ nd)

/-- The key of an entry uniquely selects it, independent of its index. -/
theorem lookup {v : AccountView} {p ip : Ptr} (unique : (views.map (accKey s)).Nodup)
    (incl : expectedCpiInfo s ip v ∈ expectedCpiInfosList s p views) :
    resolveKey (cpiInfoKey s.mem) (expectedCpiInfosList s p views) (accKey s v) =
      some (expectedCpiInfo s ip v) := by
  have eq := keys (u := s) p views fun _ _ => rfl
  have nd := eq.symm ▸ unique
  apply cpi_resolveKey_eq_of_subset_unique (cpiInfoKey s.mem) [expectedCpiInfo s ip v] _ _ _
    (by simp) nd (by simpa using incl)
  simp [resolveKey, show cpiInfoKey s.mem (expectedCpiInfo s ip v) = accKey s v from rfl]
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
    (live : post.readU64 (b.slotPtr i.val + ABI.accLamportsOffset) ≠ 0)
    (owner : accOwner post (b.slotPtr i.val) = (b.acct i).owner)
    (len : (post.readU64 (b.slotPtr i.val + ABI.accDataLenOffset)).toNat = (b.acct i).data.size)
    (fit : codec.size.toNat ≤ (b.acct i).data.size)
    (before : AccMemUnchanged b.sPre s (b.dataPtr i.val) codec.size)
    (after : AccMemUnchanged t post (b.dataPtr i.val) codec.size)
    (step : effect (codec.read s (b.dataPtr i.val)) (codec.read t (b.dataPtr i.val))) :
    ∃ a, (commitTx c ms sg post).accts (b.key i) = some a ∧ a.lamports ≠ 0 ∧
      effect (codec.readBytes (b.acct i).data) (codec.readBytes a.data) := by
  have read := readback_of_fields wr live owner len
  have span : SpanValid (b.dataPtr i.val) codec.size := by
    have := read.span_valid.2
    exact ⟨read.span_valid.1, by omega⟩
  refine ⟨_, read.lookup, read.lamports_eq_read.symm ▸ live, ?_⟩
  rw [read.readStruct codec fit, codec.read_local span after, ← TxBuilderAuto.readStruct b wr.1 codec fit,
    ← codec.read_local span before]
  exact step

end LeanSVM.Verify.CpiSlotEffect
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CpiSlotEffect."
