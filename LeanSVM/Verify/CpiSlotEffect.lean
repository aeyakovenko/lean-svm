import LeanSVM.Verify.CpiInvokeAuto
import LeanSVM.Verify.TxBuilderAuto
import LeanSVM.Verify.TxCommitFrame
import LeanSVM.Verify.CpiReadback
import LeanSVM.Verify.CalleeLinkDepth

/-! CPI account resolution, signed writeback and typed caller-side commits. -/
namespace LeanSVM.Verify.CpiSlotEffect
open LeanSVM LeanSVM.Verify
variable {mem : UInt64 → UInt8} {inv : CpiInvocation}
open CpiInvokeAuto CpiCommitAuto

open LeanSVM.Verify.WireAuto.CpiBufAuto
open LeanSVM.Verify.CalleeLinkDepth

/-- If all linked programs are already on the stack, external calls either fail the reentrancy
    check or go to the fallback. Only a direct self-call may run registered code. -/
theorem stack_policy {reg : ProgramRegistry} {pid : Pubkey} {stack : List Pubkey}
    {fallback : VerifyCpiFullHandler} (d : Nat) (linked : List (List UInt8))
    (covered : ∀ key, key ∉ pid :: stack → reg key = none)
    (spl : splTokenProgId ∉ pid :: stack) (sys : systemProgId ∉ pid :: stack)
    (policy : CpiPolicyAgave pid fun m i => (fallback m i).1) :
    CpiPolicyAgave pid fun m i => (depthCpiFullHandler reg (d + 1) fallback (pid :: stack) linked m i).1 := by
  have outside (m : UInt64 → UInt8) (i : CpiInvocation)
      (absent : memReadPubkey m i.progKeyPtr ∉ pid :: stack) :
      depthCpiFullHandler reg (d + 1) fallback (pid :: stack) linked m i = fallback m i := by
    have no : isIndirectReentrancy i (pid :: stack) (memReadPubkey m i.progKeyPtr) = false := by
      simp only [isIndirectReentrancy, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      simp only [Bool.and_eq_false_iff]
      exact Or.inl (by simpa using absent)
    simp only [depthCpiFullHandler, no, Bool.false_eq_true, ↓reduceIte, covered _ absent]
  constructor
  · intro m i builtin
    have absent : memReadPubkey m i.progKeyPtr ∉ pid :: stack := by
      let s := { SvmState.empty with mem := m }
      rcases builtin with tok | system
      · exact (show memReadPubkey m i.progKeyPtr = splTokenProgId from
          (isSplTokenV1Inv_iff_readPubkey s i).mp tok).symm ▸ spl
      · exact (show memReadPubkey m i.progKeyPtr = systemProgId from
          (isSystemProgInv_iff_readPubkey s i).mp system).symm ▸ sys
    simp only [outside m i absent]
    exact policy.1 m i builtin
  · intro m n i nt ns other ok
    apply policy.2 m n i nt ns other
    by_cases present : memReadPubkey m i.progKeyPtr ∈ pid :: stack
    · have ne : memReadPubkey m i.progKeyPtr ≠ pid :=
        fun eq => other ((isProgInv_iff_readPubkey pid { SvmState.empty with mem := m } i).mpr eq)
      have reject : isIndirectReentrancy i (pid :: stack) (memReadPubkey m i.progKeyPtr) = true := by
        simp only [isIndirectReentrancy, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
        exact (Bool.and_eq_true _ _).mpr ⟨by simpa using present, bne_iff_ne.mpr ne⟩
      simp [depthCpiFullHandler, reject] at ok
    · simp only [outside _ _ present] at ok
      exact ok

section Serialization
variable {s v : SvmState} {input : Ptr} {specs : List SerializedAccSpec} {width : UInt64}

/-- A non-duplicate slot includes the header and all of its original data. -/
theorem slot_bounds (valid : ValidSerializedInput s input specs width) {j : Nat}
    (hj : j < specs.length) (nd : specs[j].isDup = false) :
    let a := accPtr input specs j
    let n := 88 + (s.readU64 (a + ABI.accDataLenOffset)).toNat
    inAccMem a n ∧ n ≤ specs[j].stride.toNat := by
  have shape := valid.slotsValid j hj
  simp only [ValidAccSlot, nd, Bool.false_eq_true, ↓reduceIte] at shape
  obtain ⟨_, _, _, _, _, _, _, len, fit⟩ := shape
  have stride : 88 + specs[j].dataLen.toNat ≤ specs[j].stride.toNat := by
    simp only [SerializedAccSpec.stride, nd, Bool.false_eq_true, ↓reduceIte]
    exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) (accStride_bounds _ fit).1
  have offset := accOffsetNat_add_stride_le_total hj
  have lo := valid.aboveAccLo
  have hi := valid.noWrap
  have stack : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  simp only [len, inAccMem, valid.accPtr_toNat (Nat.le_of_lt hj)]
  exact ⟨⟨by omega, by omega⟩, stride⟩

/-- Distinct caller keys on a list of original slots suffice for the CPI writeback geometry.
    The source views may be reordered and need only preserve their data lengths. -/
theorem serialized_geometry {views : List AccountView} {p : Ptr}
    (valid : ValidSerializedInput s input specs width)
    (slots : ∀ a ∈ views, ∃ j : Nat, ∃ h : j < specs.length, specs[j].isDup = false ∧ a = accPtr input specs j)
    (unchanged : ∀ a ∈ views, v.readU64 (a + ABI.accDataLenOffset) = s.readU64 (a + ABI.accDataLenOffset))
    (unique : (views.map (accKey v)).Nodup)
    (fit : p.toNat + 56 * views.length ≤ STACK_MEM_HI.toNat) :
    CpiSlotsGeom (expectedCpiInfosList v p views) views := by
  apply CpiSlotsGeom.of_expected fit
  · intro a ha
    obtain ⟨_, hj, nd, rfl⟩ := slots a ha
    exact (slot_bounds valid hj nd).1.mono (Nat.le_add_right ..)
  · intro a ha
    rw [unchanged a ha]
    obtain ⟨_, hj, nd, rfl⟩ := slots a ha
    have limit := (slot_bounds valid hj nd).1.2
    rw [dataPtr_toNat_of_lt (by omega)]
    omega
  · intro i j hi hj ne
    have mi := List.getElem_mem hi
    have mj := List.getElem_mem hj
    rw [unchanged _ mi, unchanged _ mj]
    obtain ⟨a, ha, na, ea⟩ := slots _ mi
    obtain ⟨b, hb, nb, eb⟩ := slots _ mj
    have diff : a ≠ b := by
      rintro rfl
      apply ne
      apply (unique.getElem_inj (hi := by simpa using hi) (hj := by simpa using hj)).mp
      rw [List.getElem_map, List.getElem_map, ea, eb]
    rw [ea, eb]
    have sa := (slot_bounds valid ha na).2
    have sb := (slot_bounds valid hb nb).2
    have sep := valid.slots_disjoint ha hb diff
    unfold spansDisjoint at sep
    omega

/-- A span contained in a serialized slot. Selection is independent of the slot's position. -/
structure Region (input : Ptr) (specs : List SerializedAccSpec) (j : Nat) (base width : Ptr) : Prop where
  idx : j < specs.length
  span : SpanValid base width
  lo : (accPtr input specs j).toNat ≤ base.toNat
  hi : base.toNat + width.toNat ≤ (accPtr input specs j).toNat + specs[j].stride.toNat

variable {j k : Nat} {a b l n : Ptr}

theorem Region.disjoint (ra : Region input specs j a l) (rb : Region input specs k b n)
    (valid : ValidSerializedInput s input specs width) (ne : j ≠ k) : spansDisjoint a l b n :=
  (valid.slots_disjoint ra.idx rb.idx ne).imp
    (fun h => Nat.le_trans ra.hi (Nat.le_trans h rb.lo)) (fun h => Nat.le_trans rb.hi (Nat.le_trans h ra.lo))

theorem Region.field (r : Region input specs j a l) {off : Ptr} (fit : off.toNat + n.toNat ≤ l.toNat) :
    Region input specs j (a + off) n := by
  have ⟨low, high⟩ := r.span
  have lo := r.lo
  have hi := r.hi
  have eq := u64_add_toNat_noWrap (a := a) (b := off) (by omega)
  exact ⟨r.idx, ⟨by omega, by omega⟩, by omega, by omega⟩

theorem record (valid : ValidSerializedInput s input specs width)
    (hj : j < specs.length) (nd : specs[j].isDup = false)
    (fit : l ≤ s.readU64 (accPtr input specs j + ABI.accDataLenOffset)) :
    Region input specs j (AccountView.dataPtr (accPtr input specs j)) l := by
  obtain ⟨⟨lo, hi⟩, bound⟩ := slot_bounds valid hj nd
  have lim := UInt64.le_iff_toNat_le.mp fit
  have eq := dataPtr_toNat_of_lt (a := accPtr input specs j) (by omega)
  exact ⟨hj, ⟨by omega, by omega⟩, by omega, by omega⟩

theorem header_avoids (valid : ValidSerializedInput s input specs width)
    (hj : j < specs.length) (nd : specs[j].isDup = false)
    (other : Region input specs k (AccountView.dataPtr (accPtr input specs k)) n) :
    Avoids (accPtr input specs j) 88 (inSpan (AccountView.dataPtr (accPtr input specs k)) n) := by
  obtain ⟨⟨lo, hi⟩, bound⟩ := slot_bounds valid hj nd
  have n88 : (88 : UInt64).toNat = 88 := rfl
  have r : Region input specs j (accPtr input specs j) 88 :=
    ⟨hj, ⟨lo, by omega⟩, Nat.le_refl _, by omega⟩
  apply Avoids.span
  by_cases same : j = k
  · subst k
    exact Or.inl (Nat.le_of_eq (dataPtr_toNat_of_lt r.span.2).symm)
  · exact r.disjoint other valid same

/-- Bytes after the header within a serialized account slot. -/
def DataByte (input : Ptr) (specs : List SerializedAccSpec) (x : Ptr) : Prop :=
  ∃ j n, Region input specs j (AccountView.dataPtr (accPtr input specs j)) n ∧
    inSpan (AccountView.dataPtr (accPtr input specs j)) n x

theorem Region.word {off : Ptr} (r : Region input specs j (AccountView.dataPtr (accPtr input specs j)) n)
    (fit : off.toNat + 8 ≤ n.toNat) :
    ∀ x, inSpan (AccountView.dataPtr (accPtr input specs j) + off) 8 x → DataByte input specs x := by
  have hi := r.span.2
  exact fun _ hx => ⟨j, n, r, inSpan_sub_offset (by omega) fit hx⟩

theorem data_headers (valid : ValidSerializedInput s input specs width)
    (frame : MemStackOr s v (DataByte input specs)) (hj : j < specs.length) (nd : specs[j].isDup = false) :
    HdrEq s v (accPtr input specs j) := by
  apply HdrEq.of_avoids frame ((slot_bounds valid hj nd).1.mono (Nat.le_add_right ..))
  rintro x hx ⟨_, _, r, hw⟩
  exact header_avoids valid hj nd r x hx hw

/-- The boundary check on return from a nested CPI uses the refreshed memory.
Serialization gives the length bound for every non-duplicate baseline slot. -/
theorem refreshed_valid (valid : ValidSerializedInput s ACC_MEM_LO specs width)
    (frame : MemStackOr s v (DataByte ACC_MEM_LO specs)) (base : v.cpiBaselineMem = some v.mem)
    (pid : List UInt8) :
    cpiDirectDiffValid (v.cpiBaselineMem.getD s.mem) v.mem pid (cpiBaselineSlotsOf specs) = true := by
  rw [base, Option.getD_some]
  apply cpiDirectDiffValid_refl
  intro sl h
  obtain ⟨⟨spec, i⟩, mem, eq⟩ := List.mem_filterMap.mp h
  obtain ⟨j, hj, pair⟩ := List.mem_iff_getElem.mp mem
  have lt : j < specs.length := by simpa using hj
  simp only [List.getElem_zipIdx, Prod.mk.injEq, Nat.zero_add] at pair
  obtain ⟨rfl, rfl⟩ := pair
  dsimp only at eq
  have real : specs[j].isDup = false := by
    apply Bool.eq_false_iff.mpr
    intro dup
    simp [dup] at eq
  simp [real] at eq
  subst sl
  have shape := valid.slotsValid j lt
  simp only [ValidAccSlot, real, Bool.false_eq_true, ↓reduceIte] at shape
  obtain ⟨_, _, _, _, _, _, _, len, fit⟩ := shape
  change (v.readU64 (accPtr ACC_MEM_LO specs j + ABI.accDataLenOffset)).toNat + _ < _
  rw [(data_headers valid frame lt real).dataLen, len]
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : MAX_PERMITTED_DATA_INCREASE.toNat ≤
    ABI.accStrideRoundAdd.toNat) _) fit

theorem byte_of_read_eq {m m' : UInt64 → UInt8} {p q : Ptr} {n i : Nat}
    (same : memReadBytes m p n = memReadBytes m' q n) (lt : i < n) :
    m (p + UInt64.ofNat i) = m' (q + UInt64.ofNat i) := by
  induction n generalizing p q i with
  | zero => omega
  | succ n ih =>
    simp only [memReadBytes, List.cons.injEq] at same
    cases i with
    | zero => simpa only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] using same.1
    | succ i =>
      have step : UInt64.ofNat (i + 1) = 1 + UInt64.ofNat i := by
        rw [UInt64.ofNat_add, UInt64.add_comm]
        rfl
      rw [step, ← UInt64.add_assoc, ← UInt64.add_assoc]
      exact ih same.2 (by omega)

variable {resolved : List CpiAccountInfo}

/-- Read back the original resolved headers after writes confined to stack and account data. -/
theorem committed_headers (valid : ValidSerializedInput s ACC_MEM_LO (cpiCalleeAccSpecs mem inv) width)
    (frame : MemStackOr s v (DataByte ACC_MEM_LO (cpiCalleeAccSpecs mem inv)))
    (res : resolveCpiInfos mem inv = some resolved) (nd : (resolved.map (cpiInfoKey mem)).Nodup)
    (i : Nat) (hi : i < resolved.length) :
    let slot := accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) i
    v.readU64 (slot + ABI.accLamportsOffset) = memReadU64 mem resolved[i].lamportsPtr ∧
    v.readU64 (slot + ABI.accDataLenOffset) = resolved[i].dataLen ∧
    (∀ k : Nat, k < 32 → v.mem (slot + ABI.accOwnerOffset + UInt64.ofNat k) =
      mem (resolved[i].ownerPtr + UInt64.ofNat k)) := by
  have spec : cpiCalleeAccSpecs mem inv = resolved.map (cpiCalleeAccSpec mem inv) := by
    simp only [cpiCalleeAccSpecs, res, cpiCalleeAccSpecsOf_eq_map_of_nodup mem inv resolved nd]
  rw [spec] at valid frame ⊢
  have lt : i < (resolved.map (cpiCalleeAccSpec mem inv)).length := by simpa using hi
  have real : ((resolved.map (cpiCalleeAccSpec mem inv))[i]'lt).isDup = false := by
    rw [List.getElem_map]
    rfl
  have kept := data_headers valid frame lt real
  have header := valid.slotsValid i lt
  rw [List.getElem_map] at header
  simp only [ValidAccSlot, cpiCalleeAccSpec, Bool.false_eq_true, ↓reduceIte] at header
  obtain ⟨_, _, _, _, _, owner, lam, len, _⟩ := header
  refine ⟨kept.lamports.trans lam, kept.dataLen.trans len, fun _ hk => byte_of_read_eq ?_ hk⟩
  rw [memReadBytes_32_eq_pubkeyToBytes_mem, memReadBytes_32_eq_pubkeyToBytes_mem]
  exact congrArg pubkeyToBytes (kept.owner.trans owner)

/-- Such a call satisfies the active-account writeback checks with zero allocation growth. -/
theorem data_commit {views : List AccountView}
    (valid : ValidSerializedInput s ACC_MEM_LO (cpiCalleeAccSpecs mem inv) width)
    (frame : MemStackOr s v (DataByte ACC_MEM_LO (cpiCalleeAccSpecs mem inv)))
    (res : resolveCpiInfos mem inv = some resolved) (all : inv.infos = resolved)
    (nd : (resolved.map (cpiInfoKey mem)).Nodup) (geom : CpiSlotsGeom resolved views)
    (len : ∀ i (hi : i < resolved.length),
      resolved[i].dataLen = memReadU64 mem (resolved[i].lamportsPtr + 8) ∧
      resolved[i].dataLen ≤ MAX_ACCOUNT_DATA_LEN) :
    let prop := commitCpiCalleeWritable mem inv v
    cpiDataLensValid mem prop inv (cpiActiveInfos mem inv) = true ∧
    cpiCommittedWritebackOk mem prop inv = true ∧
    cpiTotalDataIncrease mem prop inv (cpiActiveInfos mem inv) = 0 := by
  have kept := committed_headers valid frame res nd
  obtain ⟨lens, ok, _⟩ := agave_commit_checks_ok (cs' := v) res all nd geom len (fun i hi _ => kept i hi)
  refine ⟨cpiDataLensValid_active _ _ _ lens, ok, cpiTotalDataIncrease_eq_zero_of_pointwise _ ?_⟩
  intro info member write
  have inside := cpiActiveInfos_mem member
  rw [all] at inside
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp inside
  exact (commitCpiCalleeWritable_slot_readback (cs' := v) res nd geom hi write).2.1.trans (kept i hi).2.1

/-- The successful direction of the linked handler rule, for its memory result. -/
theorem depth_success {reg : ProgramRegistry} {d : Nat} {fb : VerifyCpiFullHandler}
    {linked : List (List UInt8)} {stack : List Pubkey} {pid : Pubkey} {callee : Ptr → SolanaM Unit}
    (key : memReadPubkey mem inv.progKeyPtr = pid) (registered : reg pid = some callee)
    (safe : isIndirectReentrancy inv stack pid = false) (priv : cpiPrivilegesValid mem inv = true)
    (marshal :
      let inner := depthCpiFullHandler reg d fb
        (pid :: if stack.isEmpty then [bytesToPubkey inv.callerProgramId] else stack) linked
      marshalCpiCalleeStateWith pid mem inv (fun m i => (inner m i).1) linked (fun m i => (inner m i).2) =
        some s)
    (run : callee ACC_MEM_LO s = .ok () v)
    (diff : cpiDirectDiffValid (v.cpiBaselineMem.getD s.mem) v.mem (pubkeyToBytes pid)
      s.cpiBaselineSlots = true) :
    (depthCpiFullHandler reg (d + 1) fb stack linked mem inv).1 =
      (0, commitCpiCalleeWritable mem inv v) := by
  dsimp only at marshal
  simp only [depthCpiFullHandler, key, safe, Bool.false_eq_true, ↓reduceIte, registered,
    cpiMetasResolveOk, priv, Bool.not_true, marshal, run, diff]
end Serialization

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

/-- Linked execution checks ownership in each nested invocation. A writable slot therefore
    receives the callee's proposed bytes even when a nested program owns the account. -/
theorem committedWord {s t : SvmState} {call : CpiCallArgs} {resolved views}
    (run : SignedCpiCallSpec call s t) (mode : cpiModeOf s (call.inv s) = .committed)
    (res : resolveCpiInfos s.mem (call.inv s) = some resolved)
    (geom : CpiSlotsGeom resolved views) {i : Nat} (hi : i < resolved.length)
    (passed : resolved[i] ∈ (call.inv s).infos) (wr : cpiMetaAllowsWrite s.mem (call.inv s) resolved[i] = true)
    (off : UInt64) (fit : off.toNat + 8 ≤ resolved[i].dataLen.toNat)
    (limit : off.toNat + 8 ≤ MAX_ACCOUNT_DATA_LEN.toNat) :
    let a := resolved[i].dataPtr + off
    t.readU64 a = memReadU64 (proposal call s) a := by
  have shape := geom.shape i hi
  have bound := shape.accNW
  have ptr := shape.ptrs.2.2.2.1
  have lo := shape.accLo
  have small : MAX_PERMITTED_DATA_INCREASE.toNat ≤ STACK_MEM_HI.toNat := by decide
  exact CpiCommitted.activeWord (off := off) run mode
    (resolved_active res hi passed run.privileges wr) wr (by omega) fit limit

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
