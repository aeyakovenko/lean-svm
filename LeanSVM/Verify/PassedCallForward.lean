import LeanSVM.Verify.PassedCall

/-!
# When a call that passes on accounts goes through (`lean-svm#216`)

The converse of `PassedCall.invokeBoundPassed_tables`: the loops over the accounts after the declared ones succeed
when none of them repeats an earlier account. So the call succeeds when the same tables, given to the runtime, would
(`passedBody_forward`).
-/
set_option autoImplicit false

namespace LeanSVM.Verify.PassedCall

open LeanSVM LeanSVM.Verify LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.DslBoundCpiExt
open LeanSVM.Verify.DslCpiBind LeanSVM.Verify.DslCpiEffect LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.Query
open LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {b : TxSlotBundle c ms sg ix pid ms.length} {dirty : List (Fin ms.length)}

private theorem slot_at {infos : Ptr} {i : Nat} {stride : UInt64} (lt : i < 16) (small : stride.toNat ≤ 56)
    (room : infos.toNat + i * stride.toNat < 2 ^ 64) :
    (infos + UInt64.ofNat i * stride).toNat = infos.toNat + i * stride.toNat := by
  have mul : i * stride.toNat ≤ 15 * 56 := Nat.mul_le_mul (by omega) small
  have product : (UInt64.ofNat i * stride).toNat = i * stride.toNat := by
    rw [UInt64.toNat_mul, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (a := i) (by omega),
      Nat.mod_eq_of_lt (by omega)]
  rw [u64_add_toNat_noWrap (by omega), product]

private theorem passInfos_ok {n count : Nat} (all : count = ms.length - n) (le : count ≤ 16) {infos : Ptr}
    (room : infos.toNat + 56 * count ≤ STACK_MEM_HI.toNat)
    (dups : ∀ j ∈ tail ms n, (trailingEntry c ms sg j).dup = false) :
    ∀ (left i : Nat), count - i = left → i ≤ count → ∀ (t : SvmState), MemStackOr b.sPre t (dirtyData b dirty) →
      ∃ u, passInfos (b.slotPtr (n + i)) infos (UInt64.ofNat i) (UInt64.ofNat count) t = .ok () u := by
  intro left
  induction left with
  | zero =>
    intro i eq leI t _
    have done : i = count := by omega
    refine ⟨t, ?_⟩
    rw [done]
    unfold passInfos
    split
    · rw [ite_eq_right (UInt64.lt_irrefl _)]
      rfl
    · rfl
  | succ left ih =>
    intro i eq leI t frame
    have lt : i < count := by omega
    have here : n + i < ms.length := by omega
    have small : (UInt64.ofNat i).toNat = i := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have countNat : (UInt64.ofNat count).toNat = count := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have h16 : UInt64.ofNat i < 16 := UInt64.lt_iff_toNat_lt.mpr (small.symm ▸ Nat.lt_of_lt_of_le lt le)
    have below : UInt64.ofNat i < UInt64.ofNat count := UInt64.lt_iff_toNat_lt.mpr (by omega)
    have dup := dups ⟨n + i, here⟩ (List.mem_iff_getElem.mpr ⟨i, by
      simp [tail]
      omega, by simp [tail]⟩)
    have nodup := full_ok frame here dup Err.invalidAccountData
    have top : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    have at_ : (infos + UInt64.ofNat i * 56).toNat = infos.toNat + i * 56 :=
      slot_at (by omega) (by decide) (show infos.toNat + i * 56 < 2 ^ 64 by omega)
    obtain ⟨t2, wrote⟩ : ∃ t2, CPI.writeAccountInfo (infos + UInt64.ofNat i * 56) (b.slotPtr (n + i)) t =
        .ok () t2 := ⟨_, rfl⟩
    have frame' : MemStackOr b.sPre t2 (dirtyData b dirty) :=
      frame.trans_same fun x hx => (writeAccountInfo_stackOnly (by omega) wrote) x fun h => hx (h.elim Or.inl (·.elim))
    have next := (full_slot frame' here (full_ok frame' here dup Err.invalidAccountData)).2.2.1
    obtain ⟨u, rest⟩ := ih (i + 1) (by omega) (by omega) t2 frame'
    refine ⟨u, ?_⟩
    unfold passInfos
    rw [dite_eq_left h16, ite_eq_left below]
    have inc : UInt64.ofNat i + 1 = UInt64.ofNat (i + 1) := (UInt64.ofNat_add i 1).symm
    refine (bind_ok_iff ..).mpr ⟨_, _, nodup, (bind_ok_iff ..).mpr ⟨_, _, wrote,
      (bind_ok_iff ..).mpr ⟨_, _, next, ?_⟩⟩⟩
    rw [inc, Nat.add_assoc]
    exact rest

private theorem passMetas_ok {n count : Nat} (all : count = ms.length - n) (le : count ≤ 16) {metas : Ptr}
    (room : metas.toNat + 16 * count ≤ STACK_MEM_HI.toNat)
    (dups : ∀ j ∈ tail ms n, (trailingEntry c ms sg j).dup = false) :
    ∀ (left i : Nat), count - i = left → i ≤ count → ∀ (t : SvmState), MemStackOr b.sPre t (dirtyData b dirty) →
      ∃ u, passMetas (b.slotPtr (n + i)) metas (UInt64.ofNat i) (UInt64.ofNat count) t = .ok () u := by
  intro left
  induction left with
  | zero =>
    intro i eq leI t _
    have done : i = count := by omega
    refine ⟨t, ?_⟩
    rw [done]
    unfold passMetas
    split
    · rw [ite_eq_right (UInt64.lt_irrefl _)]
      rfl
    · rfl
  | succ left ih =>
    intro i eq leI t frame
    have lt : i < count := by omega
    have here : n + i < ms.length := by omega
    have small : (UInt64.ofNat i).toNat = i := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have countNat : (UInt64.ofNat count).toNat = count := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have h16 : UInt64.ofNat i < 16 := UInt64.lt_iff_toNat_lt.mpr (small.symm ▸ Nat.lt_of_lt_of_le lt le)
    have below : UInt64.ofNat i < UInt64.ofNat count := UInt64.lt_iff_toNat_lt.mpr (by omega)
    have dup := dups ⟨n + i, here⟩ (List.mem_iff_getElem.mpr ⟨i, by
      simp [tail]
      omega, by simp [tail]⟩)
    have top : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    have at_ : (metas + UInt64.ofNat i * 16).toNat = metas.toNat + i * 16 :=
      slot_at (by omega) (by decide) (show metas.toNat + i * 16 < 2 ^ 64 by omega)
    obtain ⟨t1, wrote⟩ : ∃ t1, CPI.writeMeta (metas + UInt64.ofNat i * 16) (b.slotPtr (n + i)) 0 0 t =
        .ok () t1 := ⟨_, rfl⟩
    have frame' : MemStackOr b.sPre t1 (dirtyData b dirty) :=
      frame.trans_same fun x hx => (writeMeta_stackOnly (by omega) wrote) x fun h => hx (h.elim Or.inl (·.elim))
    have next := (full_slot frame' here (full_ok frame' here dup Err.invalidAccountData)).2.2.1
    obtain ⟨u, rest⟩ := ih (i + 1) (by omega) (by omega) t1 frame'
    refine ⟨u, ?_⟩
    unfold passMetas
    rw [dite_eq_left h16, ite_eq_left below]
    have inc : UInt64.ofNat i + 1 = UInt64.ofNat (i + 1) := (UInt64.ofNat_add i 1).symm
    refine (bind_ok_iff ..).mpr ⟨_, _, wrote, (bind_ok_iff ..).mpr ⟨_, _, next, ?_⟩⟩
    rw [inc, Nat.add_assoc]
    exact rest

/-- The early writes of the info slots change the stack only, so what follows them decides. -/
private theorem prefill_ok {infos : Ptr} {acc : AccountView} {done : SolanaM Unit} :
    ∀ (k : Nat), infos.toNat + 56 * k ≤ STACK_MEM_HI.toNat → ∀ (s : SvmState),
      ∃ u, prefill infos acc k done s = done u ∧ u = { s with mem := u.mem } ∧
        ∀ x, (x.toNat < infos.toNat ∨ infos.toNat + 56 * k ≤ x.toNat) → u.mem x = s.mem x := by
  intro k
  induction k with
  | zero => exact fun _ s => ⟨s, rfl, rfl, fun _ _ => rfl⟩
  | succ k ih =>
    intro le s
    have top : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    have at_ : (infos + UInt64.ofNat (56 * k)).toNat = infos.toNat + 56 * k :=
      u64_add_ofNat_toNat_noWrap (by omega)
    obtain ⟨v, wrote, only⟩ : ∃ v, CPI.writeAccountInfo (infos + UInt64.ofNat (56 * k)) acc s = .ok () v ∧
        v = { s with mem := v.mem } := ⟨_, rfl, rfl⟩
    have spec := writeAccountInfo_ok_spec _ acc s v (by omega) wrote
    obtain ⟨u, ran, shape, kept⟩ := ih (by omega) v
    refine ⟨u, ?_, ?_, fun x outside => (kept x (by omega)).trans ?_⟩
    · change (CPI.writeAccountInfo _ acc >>= fun _ => prefill infos acc k done) s = _
      exact (CheckedDispatch.bind_ok wrote).trans ran
    · refine shape.trans ?_
      generalize u.mem = m
      rw [only]
    · refine spec.2.2.2.2.2.2.2.2.2.2.2 x fun inside => ?_
      unfold inSpanNat at inside
      omega

/-- What `invokeBoundPassed` does once the data is written and the signer set up. -/
def passedBody {ι : Type} (reserve : UInt64) (program : AccountView) (ixBuf ixLen : UInt64)
    (entries : BoundEntries ι) (p : Query.Cursor ι) (max : Nat) (groups count : Ptr) : SolanaM Unit :=
  stackAlloc reserve >>= fun buf =>
    let infos := buf + entries.infosOff + UInt64.ofNat (16 * max)
    let num := entries.num + p.rest.count
    prefill (infos + entries.num * 56) program max (
      entries.emitInfos p infos (
        passInfos p.rest.start (infos + entries.num * 56) 0 p.rest.count >>= fun _ =>
        entries.emitMetas p (buf + 40) (
          passMetas p.rest.start (buf + entries.infosOff) 0 p.rest.count >>= fun _ =>
          CPI.writeInstruction buf (AccountView.keyPtr program) (buf + 40) num ixBuf ixLen >>= fun _ =>
          sysInvokeSignedC buf infos num groups count >>= fun rc =>
          SolanaM.require (rc == 0) rc)))

theorem invokeBoundPassed_eq {ι : Type} (target : TargetKey ι) (reserve ixReserve : UInt64) (program : AccountView)
    (data : IxBytes) (entries : BoundEntries ι) (signer : Option (CallSigner ι)) (p : Query.Cursor ι) (max : Nat)
    (err : UInt64) :
    invokeBoundPassed target reserve ixReserve program data entries signer p max err =
      (requireProgTarget program target p err >>= fun _ =>
        SolanaM.require (p.rest.count ≤ UInt64.ofNat (min max maxPassed)) Err.invalidArgument >>= fun _ =>
        stackAlloc ixReserve >>= fun ixBuf => data.emit ixBuf 0 (CallSigner.withOpt signer p fun groups count =>
          passedBody reserve program ixBuf data.len entries p max groups count)) := rfl

/-- The tables of a call with passed accounts, placed as `invokeBoundPassed` places them: the infos leave room for
`max` metas, of which the passed accounts take `count`. -/
def passedLayout {ι : Type} (idx : ι → Fin ms.length) (b : TxSlotBundle c ms sg ix pid ms.length) (n : Nat)
    (entries : BoundEntries ι) (gap : Nat) (groups count : Ptr) (buf : Ptr) : CpiBufLayout :=
  ⟨buf, buf + 40, buf + UInt64.ofNat (40 + 16 * ((allEntries idx n entries).length + gap)),
    (allEntries idx n entries).map fun e => (b.slotPtr e.1.val, if e.2.1 then 1 else 0, if e.2.2 then 1 else 0),
    (allEntries idx n entries).map fun e => b.slotPtr e.1.val, groups, count⟩

variable {ι : Type} {idx : ι → Fin ms.length} {n : Nat} {reserve : UInt64} {program : ι} {entries : BoundEntries ι}
  {max : Nat}

/-- The call goes through from `w` when the runtime accepts the tables of `passedLayout`, from a state that differs
from `w` below the stack pointer only. -/
theorem passedBody_forward (full : ∀ i, b.nonDup (idx i) = true) (lenOk : ms.length < 2 ^ 64)
    (dups : ∀ j ∈ tail ms n, (trailingEntry c ms sg j).dup = false)
    (le16 : ms.length - n ≤ 16) (leMax : ms.length - n ≤ max)
    (aligned : ((reserve + 7) &&& 0xfffffffffffffff8) = reserve)
    (fits : 40 + 72 * (entries.list.length + max) ≤ reserve.toNat) {w : SvmState}
    (room : STACK_MEM_LO.toNat + reserve.toNat ≤ w.stackSp.toNat ∧ w.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (memory : MemStackOr b.sPre w (dirtyData b dirty)) (ixBuf ixLen : UInt64) (groups count : Ptr) :
    ∃ s : SvmState, s = { w with mem := s.mem } ∧ (∀ x, w.stackSp.toNat ≤ x.toNat → s.mem x = w.mem x) ∧
      ∀ t, invokeLayout reserve .infosFirst
          (passedLayout idx b n entries (max - (ms.length - n)) groups count) (b.slotPtr (idx program).val)
          ⟨ixBuf, ixLen⟩ s = .ok () t →
        passedBody reserve (b.slotPtr (idx program).val) ixBuf ixLen entries
          (trailingCursor b idx n) max groups count w = .ok () t := by
  have top : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have stack : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  let many := ms.length - n
  have manyEq : ms.length - n = many := rfl
  have base : (w.stackSp - reserve).toNat = w.stackSp.toNat - reserve.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
  have off : (w.stackSp - reserve + entries.infosOff + UInt64.ofNat (16 * max)).toNat =
      w.stackSp.toNat - reserve.toNat + 40 + 16 * (entries.list.length + max) := by
    rw [entries.infosOffEq, UInt64.add_assoc, ← UInt64.ofNat_add, u64_add_ofNat_toNat_noWrap (by omega), base]
    omega
  have loopAt : (w.stackSp - reserve + entries.infosOff + UInt64.ofNat (16 * max) + entries.num * 56).toNat =
      w.stackSp.toNat - reserve.toNat + 40 + 16 * (entries.list.length + max) + 56 * entries.list.length := by
    have product : (entries.num * 56).toNat = 56 * entries.list.length := by
      rw [entries.numEq, UInt64.toNat_mul, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (a := entries.list.length)
        (by omega)]
      change entries.list.length * 56 % 2 ^ 64 = _
      rw [Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
    rw [u64_add_toNat_noWrap (by omega), off, product]
  have metaAt : (w.stackSp - reserve + entries.infosOff).toNat =
      w.stackSp.toNat - reserve.toNat + 40 + 16 * entries.list.length := by
    rw [entries.infosOffEq, u64_add_ofNat_toNat_noWrap (by omega), base]
    omega
  have framed (s : SvmState) (above : ∀ x, w.stackSp.toNat ≤ x.toNat → s.mem x = w.mem x) :
      MemStackOr b.sPre s (dirtyData b dirty) := fun x outside =>
    (above x (Nat.le_trans room.2 (Nat.le_of_not_lt fun low => outside (Or.inl low)))).trans (memory x outside)
  let s0 : SvmState := { w with stackSp := w.stackSp - reserve }
  have first : stackAlloc reserve w = .ok (w.stackSp - reserve) s0 := stackAlloc_ok_ext w reserve aligned
  obtain ⟨s4, filled, shape, s4kept⟩ := prefill_ok (infos := w.stackSp - reserve + entries.infosOff +
      UInt64.ofNat (16 * max) + entries.num * 56) (acc := b.slotPtr (idx program).val)
    (done := entries.emitInfos (trailingCursor b idx n)
      (w.stackSp - reserve + entries.infosOff + UInt64.ofNat (16 * max)) (
        passInfos (trailingCursor b idx n).rest.start
          (w.stackSp - reserve + entries.infosOff + UInt64.ofNat (16 * max) + entries.num * 56) 0
          (trailingCursor b idx n).rest.count >>= fun _ =>
        entries.emitMetas (trailingCursor b idx n) (w.stackSp - reserve + 40) (
          passMetas (trailingCursor b idx n).rest.start (w.stackSp - reserve + entries.infosOff) 0
            (trailingCursor b idx n).rest.count >>= fun _ =>
          CPI.writeInstruction (w.stackSp - reserve) (AccountView.keyPtr (b.slotPtr (idx program).val))
            (w.stackSp - reserve + 40) (entries.num + (trailingCursor b idx n).rest.count) ixBuf ixLen >>= fun _ =>
          sysInvokeSignedC (w.stackSp - reserve)
            (w.stackSp - reserve + entries.infosOff + UInt64.ofNat (16 * max))
            (entries.num + (trailingCursor b idx n).rest.count) groups count >>= fun rc =>
          SolanaM.require (rc == 0) rc)))
    max (by omega) s0
  have s4sp : s4.stackSp = w.stackSp - reserve := congrArg SvmState.stackSp shape
  have s4above (x : Ptr) (live : w.stackSp.toNat ≤ x.toNat) : s4.mem x = w.mem x := s4kept x (Or.inr (by omega))
  let s : SvmState := { w with mem := s4.mem }
  refine ⟨s, rfl, s4above, fun t run => ?_⟩
  have again : stackAlloc reserve s = .ok (w.stackSp - reserve) s4 := by
    refine (stackAlloc_ok_ext s reserve aligned).trans ?_
    have same : s4 = { s with stackSp := s.stackSp - reserve } := shape
    rw [← same]
  unfold passedBody
  refine (CheckedDispatch.bind_ok first).trans (filled.trans ?_)
  unfold invokeLayout at run
  obtain ⟨buf, s4', alloc, run1⟩ := (bind_ok_iff ..).mp run
  obtain ⟨bufEq, sameState⟩ := SvmStep.ok.inj (alloc.symm.trans again)
  rw [bufEq, sameState] at run1
  obtain ⟨⟨⟩, s9, marshalled, invoke⟩ := (bind_ok_iff ..).mp run1
  unfold marshalLayout passedLayout at marshalled
  unfold passedLayout at invoke
  dsimp only at marshalled invoke
  have countEq : (trailingCursor b idx n).rest.count = UInt64.ofNat many := rfl
  have start : (trailingCursor b idx n).rest.start = b.slotPtr (n + 0) := rfl
  have tailLen : (tail ms n).length = many := by simp [tail, many]
  have viewsLen : (toAccountViews (trailingCursor b idx n) entries.list).length = entries.list.length :=
    List.length_map _
  have metasLen : (toMetaEntries (trailingCursor b idx n) entries.list).length = entries.list.length :=
    List.length_map _
  have viewsAll : (allEntries idx n entries).map (fun e => b.slotPtr e.1.val) =
      toAccountViews (trailingCursor b idx n) entries.list ++ (tail ms n).map fun j => b.slotPtr j.val := by
    simp only [allEntries, toAccountViews, List.map_append, List.map_map]
    rfl
  have metasAll : (allEntries idx n entries).map (fun e =>
        (b.slotPtr e.1.val, (if e.2.1 then 1 else 0 : UInt8), (if e.2.2 then 1 else 0 : UInt8))) =
      toMetaEntries (trailingCursor b idx n) entries.list ++ (tail ms n).map fun j => (b.slotPtr j.val, 0, 0) := by
    simp only [allEntries, toMetaEntries, List.map_append, List.map_map]
    rfl
  have allLen : (allEntries idx n entries).length = entries.list.length + many := by
    simp [allEntries, tailLen]
  have infosAddr : w.stackSp - reserve + UInt64.ofNat (40 + 16 * ((allEntries idx n entries).length +
      (max - many))) = w.stackSp - reserve + entries.infosOff + UInt64.ofNat (16 * max) := by
    rw [allLen, entries.infosOffEq, UInt64.add_assoc, ← UInt64.ofNat_add]
    congr 2
    omega
  have numEq : entries.num + (trailingCursor b idx n).rest.count = UInt64.ofNat (entries.list.length + many) := by
    rw [entries.numEq, countEq, ← UInt64.ofNat_add]
  have metaAddr : w.stackSp - reserve + 40 + UInt64.ofNat entries.list.length * 16 =
      w.stackSp - reserve + entries.infosOff := by
    rw [entries.infosOffEq, UInt64.ofNat_add, UInt64.ofNat_mul, UInt64.add_assoc,
      UInt64.mul_comm (UInt64.ofNat entries.list.length)]
    rfl
  rw [manyEq, infosAddr, viewsAll, metasAll] at marshalled
  rw [manyEq, infosAddr, viewsAll] at invoke
  obtain ⟨⟨⟩, s6, wroteInfos, marshalled1⟩ := (bind_ok_iff ..).mp marshalled
  obtain ⟨⟨⟩, s8, wroteMetas, instruction⟩ := (bind_ok_iff ..).mp marshalled1
  rw [infos_append, viewsLen, ← entries.numEq] at wroteInfos
  obtain ⟨⟨⟩, s5, declaredInfos, tailInfos⟩ := (bind_ok_iff ..).mp wroteInfos
  rw [metas_append, metasLen, metaAddr] at wroteMetas
  obtain ⟨⟨⟩, s7, declaredMetas, tailMetas⟩ := (bind_ok_iff ..).mp wroteMetas
  have headers : ∀ a ∈ toAccountViews (trailingCursor b idx n) entries.list,
      ACC_MEM_LO.toNat ≤ a.toNat ∧ a.toNat + 88 ≤ 2 ^ 64 := by
    intro a member
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp member
    have info := b.slot_info (full e.1)
    refine ⟨info.1, ?_⟩
    change (b.slotPtr (idx e.1).val).toNat + 88 ≤ 2 ^ 64
    omega
  have spec5 := writeInfosList_ok_spec (toAccountViews (trailingCursor b idx n) entries.list)
    (w.stackSp - reserve + entries.infosOff + UInt64.ofNat (16 * max)) s4 s5 (by omega) headers declaredInfos
  have s5above (x : Ptr) (live : w.stackSp.toNat ≤ x.toNat) : s5.mem x = w.mem x := by
    refine (spec5.2.2.2.2.2.2 x fun inside => ?_).trans (s4above x live)
    unfold inSpanNat at inside
    omega
  have frame5 := framed s5 s5above
  have loopStart : w.stackSp - reserve + entries.infosOff + UInt64.ofNat (16 * max) + entries.num * 56 +
      UInt64.ofNat 0 * 56 =
      w.stackSp - reserve + entries.infosOff + UInt64.ofNat (16 * max) + entries.num * 56 := by simp
  obtain ⟨v6, looped⟩ := passInfos_ok (b := b) (dirty := dirty) (n := n) (count := many) rfl le16
    (infos := w.stackSp - reserve + entries.infosOff + UInt64.ofNat (16 * max) + entries.num * 56) (by omega)
    dups many 0 (by omega) (by omega) s5 frame5
  have loopedSpec := (passInfos_run lenOk rfl le16 (by omega) many 0 (by omega) (by omega) s5 v6 frame5 looped).1
  rw [loopStart] at loopedSpec
  obtain ⟨-, rfl⟩ := SvmStep.ok.inj (loopedSpec.symm.trans tailInfos)
  have s6above (x : Ptr) (live : w.stackSp.toNat ≤ x.toNat) : v6.mem x = w.mem x := by
    have later := writeInfosList_ok_spec ((tail ms n).map fun j => b.slotPtr j.val)
      (w.stackSp - reserve + entries.infosOff + UInt64.ofNat (16 * max) + entries.num * 56) s5 v6
      (by
        rw [List.length_map, tailLen]
        omega) (fun a member => by
        obtain ⟨j, listed, rfl⟩ := List.mem_map.mp member
        have facts := full_slot frame5 j.isLt (full_ok frame5 j.isLt (dups j listed) Err.invalidAccountData)
        exact ⟨facts.2.2.2.2.1, Nat.le_of_lt facts.2.2.2.2.2⟩) tailInfos
    refine (later.2.2.2.2.2.2 x fun inside => ?_).trans (s5above x live)
    unfold inSpanNat at inside
    rw [List.length_map, tailLen] at inside
    omega
  have at40 : (w.stackSp - reserve + 40).toNat = w.stackSp.toNat - reserve.toNat + 40 := by
    have forty : (w.stackSp - reserve + 40).toNat = (w.stackSp - reserve).toNat + 40 :=
      u64_add_ofNat_toNat_noWrap (k := 40) (by omega)
    rw [forty, base]
  have spec7 := writeMetasList_ok_spec (toMetaEntries (trailingCursor b idx n) entries.list)
    (w.stackSp - reserve + 40) v6 s7 (by
      rw [at40, metasLen]
      omega) declaredMetas
  have s7above (x : Ptr) (live : w.stackSp.toNat ≤ x.toNat) : s7.mem x = w.mem x := by
    refine (spec7.2.2.2.2.2.2 x fun inside => ?_).trans (s6above x live)
    unfold inSpanNat at inside
    rw [at40, metasLen] at inside
    omega
  have frame7 := framed s7 s7above
  have metaStart : w.stackSp - reserve + entries.infosOff + UInt64.ofNat 0 * 16 =
      w.stackSp - reserve + entries.infosOff := by simp
  obtain ⟨v8, loopedMetas⟩ := passMetas_ok (b := b) (dirty := dirty) (n := n) (count := many) rfl le16
    (metas := w.stackSp - reserve + entries.infosOff) (by omega) dups many 0 (by omega) (by omega) s7 frame7
  have metasSpec := (passMetas_run lenOk rfl le16 (by omega) dups many 0 (by omega) (by omega) s7 v8 frame7
    loopedMetas).1
  rw [metaStart] at metasSpec
  obtain ⟨-, rfl⟩ := SvmStep.ok.inj (metasSpec.symm.trans tailMetas)
  rw [start, countEq]
  rw [countEq] at numEq
  rw [entries.infosValid]
  refine (bind_ok_iff ..).mpr ⟨_, _, declaredInfos, (bind_ok_iff ..).mpr ⟨_, _, looped, ?_⟩⟩
  rw [entries.metasValid]
  refine (bind_ok_iff ..).mpr ⟨_, _, declaredMetas, (bind_ok_iff ..).mpr ⟨_, _, loopedMetas, ?_⟩⟩
  rw [numEq]
  have entriesLen : (toMetaEntries (trailingCursor b idx n) entries.list ++
      (tail ms n).map fun j => (b.slotPtr j.val, (0 : UInt8), (0 : UInt8))).length =
      entries.list.length + many := by
    rw [List.length_append, metasLen, List.length_map, tailLen]
  have viewsAllLen : (toAccountViews (trailingCursor b idx n) entries.list ++
      (tail ms n).map fun j => b.slotPtr j.val).length = entries.list.length + many := by
    rw [List.length_append, viewsLen, List.length_map, tailLen]
  refine (bind_ok_iff ..).mpr ⟨(), s9, ?_, ?_⟩
  · rw [entriesLen] at instruction
    exact instruction
  · rw [viewsAllLen] at invoke
    exact invoke

end LeanSVM.Verify.PassedCall
