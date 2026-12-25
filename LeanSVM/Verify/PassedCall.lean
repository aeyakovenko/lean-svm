import LeanSVM.Verify.CallRecord
import LeanSVM.Verify.QueryTrailingDecode
import LeanSVM.Verify.TxCommitFrameCore
import LeanSVM.Verify.WireAutoCore

/-!
# A call that passed on the accounts after the declared ones (`lean-svm#216`)

`invokeBoundPassed_tables`: a successful run wrote the tables for the declared entries followed by every account from
position `n` of the transaction on, read-only and not signers, and then made the call. So what `CallRecord` proves
from the tables holds for it.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.PassedCall

open LeanSVM LeanSVM.Verify LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.DslBoundCpiExt
open LeanSVM.Verify.DslCpiBind LeanSVM.Verify.DslCpiEffect LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.Query
open LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {b : TxSlotBundle c ms sg ix pid ms.length} {dirty : List (Fin ms.length)}

/-! ### The headers of the accounts, after the handler's own writes -/

/-- The first `min stride 88` bytes of every account record are as the transaction gave them. -/
theorem header_kept {t : SvmState} (frame : MemStackOr b.sPre t (dirtyData b dirty)) {j : Nat}
    (lt : j < ms.length) (x : Ptr) (lo : (b.slotPtr j).toNat ≤ x.toNat) (hi : x.toNat < (b.slotPtr j).toNat + 88)
    (inside : x.toNat < (b.slotPtr j).toNat +
      ((b.specs[j]'(by rw [TxSlotBundle.specs, txAccSpecs_length]; exact lt)).stride).toNat) :
    t.mem x = b.sPre.mem x := by
  have stack : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have len : b.specs.length = ms.length := by rw [TxSlotBundle.specs, txAccSpecs_length]
  have at_ (k : Nat) (le : k ≤ ms.length) : (b.slotPtr k).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat b.specs k :=
    b.validInput.accPtr_toNat (by omega)
  have mine := at_ j (Nat.le_of_lt lt)
  refine frame x (fun region => region.elim (fun low => by omega) ?_)
  rintro ⟨i, _, nd, span⟩
  have info := b.slot_info nd
  have data : (b.dataPtr i.val).toNat = (b.slotPtr i.val).toNat + 88 :=
    dataPtr_toNat_of_lt (by omega)
  unfold inSpanNat at span
  rw [data] at span
  have other := at_ i.val (Nat.le_of_lt i.isLt)
  rcases Nat.lt_trichotomy i.val j with before | same | after
  · have room : 88 + (b.acct i).data.size + ABI.maxPermittedDataIncrease.toNat + 8 ≤
        ((b.specs[i.val]'(by have := i.isLt; omega)).stride).toNat := by
      have size : (b.acct i).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 :=
        b.hB.2.1 (b.accMeta i) (List.getElem_mem (Nat.lt_of_lt_of_le i.isLt b.hLen))
      have lt' : i.val < b.specs.length := by have := i.isLt; omega
      have full : (b.specs[i.val]'lt').isDup = false := b.hNonDup i nd
      have len' : ((b.specs[i.val]'lt').dataLen).toNat = (b.acct i).data.size := by
        have valid := b.validInput.slotsValid i.val lt'
        unfold ValidAccSlot at valid
        rw [full] at valid
        simp only [Bool.false_eq_true, ↓reduceIte] at valid
        have header := (b.slot_hdr_info_of_unchanged nd (s := b.sPre) (fun _ _ => rfl)).2.2.1
        have declared : b.sPre.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = (b.specs[i.val]'lt').dataLen :=
          valid.2.2.2.2.2.2.2.1
        rw [← declared, header, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      unfold SerializedAccSpec.stride
      rw [full]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have := (accStride_bounds (b.specs[i.val]'lt').dataLen (by omega)).1
      omega
    have step := accOffsetNat_succ (accs := b.specs) (k := i.val) (by have := i.isLt; omega)
    have mono := accOffsetNat_mono (accs := b.specs) (i := i.val + 1) (j := j) (by omega) (by omega)
    omega
  · rw [same] at span other
    omega
  · have step := accOffsetNat_succ (accs := b.specs) (k := j) (by omega)
    have mono := accOffsetNat_mono (accs := b.specs) (i := j + 1) (j := i.val) (by omega)
      (by have := i.isLt; omega)
    omega

theorem full_ok {t : SvmState} (frame : MemStackOr b.sPre t (dirtyData b dirty)) {j : Nat} (lt : j < ms.length)
    (dup : (trailingEntry c ms sg ⟨j, lt⟩).dup = false) (err : UInt64) :
    AccountView.requireNonDup (b.slotPtr j) err t = .ok () t := by
  have specLt : j < b.specs.length := by rw [TxSlotBundle.specs, txAccSpecs_length]; exact lt
  have valid := b.validInput.slotsValid j specLt
  have full : (b.specs[j]'specLt).isDup = false := (Query.isDup_eq (c := c) (sg := sg) ⟨j, lt⟩ specLt).trans dup
  unfold ValidAccSlot at valid
  simp only [full, Bool.false_eq_true, ite_false] at valid
  have start : (b.slotPtr j).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat b.specs j :=
    b.validInput.accPtr_toNat (Nat.le_of_lt specLt)
  have stride : 8 ≤ ((b.specs[j]'specLt).stride).toNat := by
    have := accStride_bounds (b.specs[j]'specLt).dataLen valid.2.2.2.2.2.2.2.2
    unfold SerializedAccSpec.stride
    simp only [full, Bool.false_eq_true, ite_false]
    omega
  refine (AccountView.requireNonDup_ok_iff ..).mpr ⟨?_, rfl⟩
  exact (header_kept frame lt _ (Nat.le_refl _) (by omega) (by omega)).trans valid.1

/-- The bundle that marks every first occurrence as a full record. -/
def every (b : TxSlotBundle c ms sg ix pid ms.length) : TxSlotBundle c ms sg ix pid ms.length where
  hB := b.hB
  hLen := b.hLen
  nonDup := fun i => !(trailingEntry c ms sg i).dup
  hNonDup := fun i h => by
    rw [Query.isDup_eq i]
    simpa using h

theorem every_full {j : Fin ms.length} (full : b.nonDup j = true) : (every b).nonDup j = true := by
  have dup := b.hNonDup j full
  rw [Query.isDup_eq j] at dup
  simp [every, dup]

/-- Writes that the bundle allows are writes that `every` allows. -/
theorem every_frame {t : SvmState} (frame : MemStackOr b.sPre t (dirtyData b dirty)) :
    MemStackOr (every b).sPre t (dirtyData (every b) dirty) := fun y outside =>
  frame y fun region => outside (region.imp id fun ⟨i, listed, nd, span⟩ => ⟨i, listed, every_full nd, span⟩)

/-- An account record that `requireNonDup` accepts is a full one, and its reads are those of the transaction. -/
theorem full_slot {t u : SvmState} (frame : MemStackOr b.sPre t (dirtyData b dirty)) {j : Nat} (lt : j < ms.length)
    {err : UInt64} (ok : AccountView.requireNonDup (b.slotPtr j) err t = .ok () u) :
    u = t ∧ (trailingEntry c ms sg ⟨j, lt⟩).dup = false ∧
      AccountView.nextCursor (b.slotPtr j) t = .ok (b.slotPtr (j + 1)) t ∧
      accKey t (b.slotPtr j) = (ms[j]'lt).key ∧ ACC_MEM_LO.toNat ≤ (b.slotPtr j).toNat ∧
      (b.slotPtr j).toNat + 88 < 2 ^ 64 := by
  have specLt : j < b.specs.length := by rw [TxSlotBundle.specs, txAccSpecs_length]; exact lt
  have valid := b.validInput.slotsValid j specLt
  have dupEq : (b.specs[j]'specLt).isDup = (trailingEntry c ms sg ⟨j, lt⟩).dup :=
    Query.isDup_eq (c := c) (sg := sg) ⟨j, lt⟩ specLt
  obtain ⟨marked, same⟩ := (AccountView.requireNonDup_ok_iff ..).mp ok
  have start : (b.slotPtr j).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat b.specs j :=
    b.validInput.accPtr_toNat (Nat.le_of_lt specLt)
  have total := accOffsetNat_add_stride_le_total specLt
  have bound := b.validInput.noWrap
  change ACC_MEM_LO.toNat + 8 + totalAccsBytes b.specs + 8 + (UInt64.ofNat ix.size).toNat + 32 < 2 ^ 64 at bound
  have pos : 8 ≤ ((b.specs[j]'specLt).stride).toNat := by
    unfold SerializedAccSpec.stride
    cases h : (b.specs[j]'specLt).isDup with
    | true => simp
    | false =>
      have valid' := valid
      unfold ValidAccSlot at valid'
      simp only [h, Bool.false_eq_true, ite_false] at valid'
      have := accStride_bounds (b.specs[j]'specLt).dataLen valid'.2.2.2.2.2.2.2.2
      simp only [Bool.false_eq_true, ite_false]
      omega
  have marker : t.mem (b.slotPtr j) = b.sPre.mem (b.slotPtr j) :=
    header_kept frame lt _ (Nat.le_refl _) (by omega) (by omega)
  have full : (b.specs[j]'specLt).isDup = false := by
    cases h : (b.specs[j]'specLt).isDup with
    | false => rfl
    | true =>
      unfold ValidAccSlot at valid
      simp only [h, ite_true] at valid
      change b.sPre.mem (b.slotPtr j) = _ ∧ _ at valid
      exact absurd (valid.1.symm.trans (marker.symm.trans marked)) valid.2
  have dup : (trailingEntry c ms sg ⟨j, lt⟩).dup = false := dupEq.symm.trans full
  have nd : (every b).nonDup ⟨j, lt⟩ = true := by simp [every, dup]
  have big : 88 ≤ ((b.specs[j]'specLt).stride).toNat := by
    have valid' := valid
    unfold ValidAccSlot at valid'
    simp only [full, Bool.false_eq_true, ite_false] at valid'
    have := accStride_bounds (b.specs[j]'specLt).dataLen valid'.2.2.2.2.2.2.2.2
    unfold SerializedAccSpec.stride
    simp only [full, Bool.false_eq_true, ite_false]
    omega
  have header : AccMemUnchanged b.sPre t (b.slotPtr j) 88 := fun x hx => by
    have h88 : (88 : UInt64).toNat = 88 := rfl
    unfold inSpan at hx
    rw [h88] at hx
    exact (header_kept frame lt x hx.1 hx.2 (by omega)).symm
  have facts := (every b).slot_hdr_info_of_unchanged nd header
  have stack : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have at88 : (b.slotPtr j).toNat + 88 < 2 ^ 64 := by omega
  refine ⟨same, dup, ?_, facts.1, by omega, at88⟩
  have pre := (nextCursor_ok_iff ..).mp (b.nextCursor_at lt)
  have marker8 : t.readU8 (b.slotPtr j) = b.sPre.readU8 (b.slotPtr j) := marker
  have length : t.readU64 (b.slotPtr j + ABI.accDataLenOffset) =
      b.sPre.readU64 (b.slotPtr j + ABI.accDataLenOffset) := by
    have at80 : (b.slotPtr j + ABI.accDataLenOffset).toNat = (b.slotPtr j).toNat + 80 :=
      u64_add_ofNat_toNat_noWrap (k := 80) (by omega)
    refine readU64_eq_of_memEqRange (by omega) fun x hx => ?_
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have := hx.1
    have := hx.2
    exact header_kept frame lt x (by omega) (by omega) (by omega)
  refine (nextCursor_ok_iff ..).mpr ⟨rfl, ?_⟩
  rw [pre.2, marker8, length]

/-! ### The two loops -/

/-- The accounts from position `n` on. -/
def tail (ms : List TxAccMeta) (n : Nat) : List (Fin ms.length) := (List.finRange ms.length).drop n

theorem tail_done {n : Nat} (le : ms.length ≤ n) : tail ms n = [] := by
  simp [tail, List.drop_eq_nil_iff, le]

theorem tail_cons {n : Nat} (lt : n < ms.length) : tail ms n = ⟨n, lt⟩ :: tail ms (n + 1) := by
  unfold tail
  rw [List.drop_eq_getElem_cons (by simpa using lt), List.getElem_finRange]
  rfl

private theorem step_at (at_ step : UInt64) (i : Nat) :
    at_ + UInt64.ofNat (i + 1) * step = at_ + UInt64.ofNat i * step + step := by
  rw [UInt64.ofNat_add, UInt64.add_mul, UInt64.add_assoc]
  congr 2
  exact UInt64.one_mul _

private theorem slot_toNat {infos : Ptr} {i : Nat} {stride : UInt64} (lt : i < 16) (small : stride.toNat ≤ 56)
    (room : infos.toNat + i * stride.toNat < 2 ^ 64) :
    (infos + UInt64.ofNat i * stride).toNat = infos.toNat + i * stride.toNat := by
  have mul : i * stride.toNat ≤ 15 * 56 := Nat.mul_le_mul (by omega) small
  have product : (UInt64.ofNat i * stride).toNat = i * stride.toNat := by
    rw [UInt64.toNat_mul, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (a := i) (by omega),
      Nat.mod_eq_of_lt (by omega)]
  rw [u64_add_toNat_noWrap (by omega), product]

/-- A loop over the accounts from `n + i` on that succeeded wrote the infos of the list, and no account repeats. -/
theorem passInfos_run (lenOk : ms.length < 2 ^ 64) {n count : Nat} (all : count = ms.length - n) (le : count ≤ 16)
    {infos : Ptr} (room : infos.toNat + 56 * count ≤ STACK_MEM_HI.toNat) :
    ∀ (left i : Nat), count - i = left → i ≤ count → ∀ (t u : SvmState),
      MemStackOr b.sPre t (dirtyData b dirty) →
      passInfos (b.slotPtr (n + i)) infos (UInt64.ofNat i) (UInt64.ofNat count) t = .ok () u →
      writeInfosList (infos + UInt64.ofNat i * 56) ((tail ms (n + i)).map fun j => b.slotPtr j.val) t = .ok () u ∧
        MemStackOr b.sPre u (dirtyData b dirty) ∧
        ∀ j ∈ tail ms (n + i), (trailingEntry c ms sg j).dup = false := by
  intro left
  induction left with
  | zero =>
    intro i eq leI t u frame run
    have done : i = count := by omega
    rw [done] at run ⊢
    have stop : u = t := by
      unfold passInfos at run
      split at run
      · rw [ite_eq_right (UInt64.lt_irrefl _)] at run
        exact (SvmStep.ok.inj run).2.symm
      · exact (SvmStep.ok.inj run).2.symm
    have empty : tail ms (n + count) = [] := tail_done (by omega)
    subst stop
    rw [empty]
    exact ⟨rfl, frame, fun _ h => nomatch h⟩
  | succ left ih =>
    intro i eq leI t u frame run
    have lt : i < count := by omega
    have here : n + i < ms.length := by omega
    have small : (UInt64.ofNat i).toNat = i := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have countNat : (UInt64.ofNat count).toNat = count := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have h16 : UInt64.ofNat i < 16 := UInt64.lt_iff_toNat_lt.mpr (by rw [small]; exact Nat.lt_of_lt_of_le lt le)
    have below : UInt64.ofNat i < UInt64.ofNat count := UInt64.lt_iff_toNat_lt.mpr (by omega)
    unfold passInfos at run
    rw [dite_eq_left h16, ite_eq_left below] at run
    obtain ⟨⟨⟩, t1, nodup, run1⟩ := (bind_ok_iff ..).mp run
    obtain ⟨same, dup, next, -, -, -⟩ := full_slot frame here nodup
    rw [same] at run1
    obtain ⟨⟨⟩, t2, wrote, run2⟩ := (bind_ok_iff ..).mp run1
    obtain ⟨cur, t3, moved, run3⟩ := (bind_ok_iff ..).mp run2
    have top : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    have at_ : (infos + UInt64.ofNat i * 56).toNat = infos.toNat + i * 56 :=
      slot_toNat (by omega) (by decide) (show infos.toNat + i * 56 < 2 ^ 64 by omega)
    have frame' : MemStackOr b.sPre t2 (dirtyData b dirty) :=
      frame.trans_same fun x hx => (writeAccountInfo_stackOnly (by omega) wrote) x fun h => hx (h.elim Or.inl (·.elim))
    have next' := (full_slot frame' here (full_ok frame' here dup Err.invalidAccountData)).2.2.1
    rw [next'] at moved
    obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj moved
    have inc : UInt64.ofNat i + 1 = UInt64.ofNat (i + 1) := (UInt64.ofNat_add i 1).symm
    rw [inc, Nat.add_assoc] at run3
    obtain ⟨rest, frame'', dups⟩ := ih (i + 1) (by omega) (by omega) _ u frame' run3
    rw [step_at, Nat.add_assoc n] at *
    rw [tail_cons here]
    refine ⟨(bind_ok_iff ..).mpr ⟨_, _, wrote, rest⟩, frame'', fun j member => ?_⟩
    rcases List.mem_cons.mp member with rfl | later
    · exact dup
    · exact dups j later

theorem passMetas_run (lenOk : ms.length < 2 ^ 64) {n count : Nat} (all : count = ms.length - n) (le : count ≤ 16)
    {metas : Ptr} (room : metas.toNat + 16 * count ≤ STACK_MEM_HI.toNat)
    (dups : ∀ j ∈ tail ms n, (trailingEntry c ms sg j).dup = false) :
    ∀ (left i : Nat), count - i = left → i ≤ count → ∀ (t u : SvmState),
      MemStackOr b.sPre t (dirtyData b dirty) →
      passMetas (b.slotPtr (n + i)) metas (UInt64.ofNat i) (UInt64.ofNat count) t = .ok () u →
      writeMetasList (metas + UInt64.ofNat i * 16) ((tail ms (n + i)).map fun j => (b.slotPtr j.val, 0, 0)) t =
          .ok () u ∧ MemStackOr b.sPre u (dirtyData b dirty) := by
  intro left
  induction left with
  | zero =>
    intro i eq leI t u frame run
    have done : i = count := by omega
    rw [done] at run ⊢
    have stop : u = t := by
      unfold passMetas at run
      split at run
      · rw [ite_eq_right (UInt64.lt_irrefl _)] at run
        exact (SvmStep.ok.inj run).2.symm
      · exact (SvmStep.ok.inj run).2.symm
    have empty : tail ms (n + count) = [] := tail_done (by omega)
    subst stop
    rw [empty]
    exact ⟨rfl, frame⟩
  | succ left ih =>
    intro i eq leI t u frame run
    have lt : i < count := by omega
    have here : n + i < ms.length := by omega
    have small : (UInt64.ofNat i).toNat = i := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have countNat : (UInt64.ofNat count).toNat = count := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have h16 : UInt64.ofNat i < 16 := UInt64.lt_iff_toNat_lt.mpr (by rw [small]; exact Nat.lt_of_lt_of_le lt le)
    have below : UInt64.ofNat i < UInt64.ofNat count := UInt64.lt_iff_toNat_lt.mpr (by omega)
    have member : (⟨n + i, here⟩ : Fin ms.length) ∈ tail ms n := by
      refine List.mem_iff_getElem.mpr ⟨i, by simp [tail]; omega, ?_⟩
      simp [tail]
    have dup := dups _ member
    unfold passMetas at run
    rw [dite_eq_left h16, ite_eq_left below] at run
    obtain ⟨⟨⟩, t1, wrote, run1⟩ := (bind_ok_iff ..).mp run
    obtain ⟨cur, t2, moved, run2⟩ := (bind_ok_iff ..).mp run1
    have top : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    have at_ : (metas + UInt64.ofNat i * 16).toNat = metas.toNat + i * 16 :=
      slot_toNat (by omega) (by decide) (show metas.toNat + i * 16 < 2 ^ 64 by omega)
    have frame' : MemStackOr b.sPre t1 (dirtyData b dirty) :=
      frame.trans_same fun x hx => (writeMeta_stackOnly (by omega) wrote) x fun h => hx (h.elim Or.inl (·.elim))
    have next := (full_slot frame' here (full_ok frame' here dup Err.invalidAccountData)).2.2.1
    rw [next] at moved
    obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj moved
    have inc : UInt64.ofNat i + 1 = UInt64.ofNat (i + 1) := (UInt64.ofNat_add i 1).symm
    rw [inc, Nat.add_assoc] at run2
    obtain ⟨rest, frame''⟩ := ih (i + 1) (by omega) (by omega) _ u frame' run2
    rw [step_at, Nat.add_assoc n] at *
    rw [tail_cons here]
    exact ⟨(bind_ok_iff ..).mpr ⟨_, _, wrote, rest⟩, frame''⟩

/-! ### The loops change memory only -/

/-- `m` changes nothing but memory. -/
def OnlyMem {α : Type} (m : SolanaM α) : Prop := ∀ s v t, m s = .ok v t → t = { s with mem := t.mem }

theorem OnlyMem.pure {α : Type} (a : α) : OnlyMem (Pure.pure a : SolanaM α) := fun _ _ _ run => by
  cases run
  rfl

theorem OnlyMem.bind {α β : Type} {m : SolanaM α} {k : α → SolanaM β} (hm : OnlyMem m) (hk : ∀ a, OnlyMem (k a)) :
    OnlyMem (m >>= k) := fun s v t run => by
  obtain ⟨a, u, first, rest⟩ := (bind_ok_iff ..).mp run
  have left := hm _ _ _ first
  have right := hk a _ _ _ rest
  rw [left] at right
  exact right

theorem OnlyMem.writeInfosList (q : Ptr) (views : List AccountView) : OnlyMem (writeInfosList q views) := by
  induction views generalizing q with
  | nil => exact .pure ()
  | cons a views ih =>
    exact .bind (fun _ _ _ run => by
      cases run
      rfl) fun _ => ih (q + 56)

theorem OnlyMem.writeMetasList (q : Ptr) (es : List MetaEntry) : OnlyMem (writeMetasList q es) := by
  induction es generalizing q with
  | nil => exact .pure ()
  | cons e es ih =>
    exact .bind (fun _ _ _ run => by
      cases run
      rfl) fun _ => ih (q + 16)

/-! ### The whole call -/

theorem infos_append (q : Ptr) (xs ys : List AccountView) :
    writeInfosList q (xs ++ ys) =
      (writeInfosList q xs >>= fun _ => writeInfosList (q + UInt64.ofNat xs.length * 56) ys) := by
  induction xs generalizing q with
  | nil =>
    have zero : q + UInt64.ofNat 0 * 56 = q := by simp
    rw [List.nil_append, List.length_nil, zero]
    rfl
  | cons a rest ih =>
    rw [List.cons_append, List.length_cons]
    have at_ : q + UInt64.ofNat (rest.length + 1) * 56 = q + 56 + UInt64.ofNat rest.length * 56 := by
      rw [step_at, UInt64.add_assoc, UInt64.add_assoc, UInt64.add_comm (UInt64.ofNat rest.length * 56)]
    rw [writeInfosList, writeInfosList, ih, at_]
    funext t
    change _ = SolanaM.bind (SolanaM.bind _ _) _ t
    simp only [Bind.bind, SolanaM.bind]
    cases CPI.writeAccountInfo q a t <;> rfl

theorem metas_append (q : Ptr) (xs ys : List MetaEntry) :
    writeMetasList q (xs ++ ys) =
      (writeMetasList q xs >>= fun _ => writeMetasList (q + UInt64.ofNat xs.length * 16) ys) := by
  induction xs generalizing q with
  | nil =>
    have zero : q + UInt64.ofNat 0 * 16 = q := by simp
    rw [List.nil_append, List.length_nil, zero]
    rfl
  | cons a rest ih =>
    obtain ⟨a, w, g⟩ := a
    rw [List.cons_append, List.length_cons]
    have at_ : q + UInt64.ofNat (rest.length + 1) * 16 = q + 16 + UInt64.ofNat rest.length * 16 := by
      rw [step_at, UInt64.add_assoc, UInt64.add_assoc, UInt64.add_comm (UInt64.ofNat rest.length * 16)]
    rw [writeMetasList, writeMetasList, ih, at_]
    funext t
    change _ = SolanaM.bind (SolanaM.bind _ _) _ t
    simp only [Bind.bind, SolanaM.bind]
    cases CPI.writeMeta q a w g t <;> rfl

/-- The writes before the loop touch only the info slots. -/
theorem prefill_run {infos : Ptr} {acc : AccountView} {done : SolanaM Unit} :
    ∀ (k : Nat), infos.toNat + 56 * k ≤ STACK_MEM_HI.toNat → ∀ (s t : SvmState),
      prefill infos acc k done s = .ok () t → ∃ u, done u = .ok () t ∧ u = { s with mem := u.mem } ∧
        ∀ x, (x.toNat < infos.toNat ∨ infos.toNat + 56 * k ≤ x.toNat) → u.mem x = s.mem x := by
  intro k
  induction k with
  | zero => exact fun _ s t run => ⟨s, run, rfl, fun _ _ => rfl⟩
  | succ k ih =>
    intro le s t run
    obtain ⟨⟨⟩, v, wrote, rest⟩ := (bind_ok_iff ..).mp run
    have top : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    have at_ : (infos + UInt64.ofNat (56 * k)).toNat = infos.toNat + 56 * k :=
      u64_add_ofNat_toNat_noWrap (by omega)
    have spec := writeAccountInfo_ok_spec _ acc s v (by omega) wrote
    obtain ⟨u, ran, only, kept⟩ := ih (by omega) v t rest
    have first : v = { s with mem := v.mem } := by
      cases wrote
      rfl
    refine ⟨u, ran, by rw [first] at only; exact only, fun x outside => (kept x (by omega)).trans ?_⟩
    refine spec.2.2.2.2.2.2.2.2.2.2.2 x fun inside => ?_
    unfold inSpanNat at inside
    omega

variable {ι : Type} {idx : ι → Fin ms.length} {n : Nat} {target : TargetKey ι} {reserve ixReserve : UInt64}
  {program : ι} {data : IxBytes} {entries : BoundEntries ι} {signer : Option (CallSigner ι)} {err : UInt64}
  {max : Nat} {mid post : SvmState}

/-- The accounts and flags of the call: the declared entries, then the rest, read-only and not signers. -/
def allEntries (idx : ι → Fin ms.length) (n : Nat) (entries : BoundEntries ι) :
    List (Fin ms.length × Bool × Bool) :=
  entries.list.map (fun e => (idx e.1, e.2)) ++ (tail ms n).map fun j => (j, false, false)

/-- A successful run made one call, with tables for `allEntries`. `w` is the state in which they were written. -/
theorem invokeBoundPassed_tables (full : ∀ i, b.nonDup (idx i) = true) (lenOk : ms.length < 2 ^ 64)
    (ixAligned : ((ixReserve + 7) &&& 0xfffffffffffffff8) = ixReserve)
    (ixFits : data.byteLen ≤ ixReserve.toNat) (aligned : ((reserve + 7) &&& 0xfffffffffffffff8) = reserve)
    (fits : 40 + 72 * (entries.list.length + max) ≤ reserve.toNat)
    (room : STACK_MEM_LO.toNat + ixReserve.toNat + (CallSigner.optReserve signer).toNat + reserve.toNat ≤
      mid.stackSp.toNat ∧ mid.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (memory : MemStackOr b.sPre mid (dirtyData b dirty))
    (run : invokeBoundPassed target reserve ixReserve (b.slotPtr (idx program).val) data entries signer
      (trailingCursor b idx n) max err mid = .ok () post) :
    accKey mid (b.slotPtr (idx program).val) = target.read mid (trailingCursor b idx n) ∧
    (∀ j ∈ tail ms n, (trailingEntry c ms sg j).dup = false) ∧
    ∃ (call : CpiCallArgs) (w u : SvmState), w.stackSp.toNat ≤ mid.stackSp.toNat ∧
      (∀ x, mid.stackSp.toNat ≤ x.toNat → w.mem x = mid.mem x) ∧
      CpiInvokeSpec w u call (b.slotPtr (idx program).val) ⟨mid.stackSp - ixReserve, data.len⟩
        ((allEntries idx n entries).map fun e =>
          (b.slotPtr e.1.val, if e.2.1 then 1 else 0, if e.2.2 then 1 else 0))
        ((allEntries idx n entries).map fun e => b.slotPtr e.1.val) ∧
      SignedCpiCallSpec call u post ∧ CpiStep call 0 u post ∧
      call.infosPtr.toNat + 56 * (allEntries idx n entries).length ≤ mid.stackSp.toNat ∧
      mid.stackSp.toNat - ixReserve.toNat - (CallSigner.optReserve signer).toNat - reserve.toNat ≤
        call.infosPtr.toNat ∧
      memReadBytes u.mem (mid.stackSp - ixReserve) data.len.toNat = data.toBytes ∧
      (w.cpiHandler = mid.cpiHandler ∧ (signer = none → w.callerProgramId = mid.callerProgramId ∧
        w.callerSlotPrivileges = mid.callerSlotPrivileges ∧
        w.callerSlotOrigDataLens = mid.callerSlotOrigDataLens)) ∧
      (∀ sg : DslPdaExt.PdaSigner ι, signer = some (.checked sg) → ∃ s1 s2 : SvmState,
        MemStackOr mid s1 (fun _ => False) ∧ s1.stackSp = mid.stackSp - ixReserve ∧
        sg.write (trailingCursor b idx n) s1 = .ok call.seedsPtr s2 ∧ call.seedsLen = 1 ∧ w.stackSp = s2.stackSp ∧
        (∀ x, w.stackSp.toNat ≤ x.toNat → w.mem x = s2.mem x) ∧ w.callerProgramId = mid.callerProgramId ∧
        w.callerSlotPrivileges = mid.callerSlotPrivileges ∧
        w.callerSlotOrigDataLens = mid.callerSlotOrigDataLens) ∧ w.sysvars = mid.sysvars := by
  have top : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  unfold invokeBoundPassed at run
  obtain ⟨⟨⟩, _, pin, run1⟩ := (bind_ok_iff ..).mp run
  obtain ⟨same, keyEq⟩ := (requireProgTarget_ok_iff ..).mp pin
  rw [same] at run1
  obtain ⟨⟨⟩, _, counted, run2⟩ := (bind_ok_iff ..).mp run1
  have checked := (require_ok_iff ..).mp counted
  rw [checked.2] at run2
  let count := ms.length - n
  have countNat : (trailingCursor b idx n).rest.count.toNat = count := by
    change (UInt64.ofNat (ms.length - n)).toNat = ms.length - n
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have le16 : count ≤ 16 ∧ count ≤ max := by
    have bound := UInt64.le_iff_toNat_le.mp (of_decide_eq_true checked.1)
    rw [countNat, UInt64.toNat_ofNat'] at bound
    have := Nat.mod_le (min max maxPassed) (2 ^ 64)
    have : maxPassed = 16 := rfl
    omega
  have sp : (mid.stackSp - ixReserve).toNat = mid.stackSp.toNat - ixReserve.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
  simp only [Bind.bind, SolanaM.bind, stackAlloc_ok_ext _ ixReserve ixAligned] at run2
  obtain ⟨s1, wrote, sent, kept, vsp, handler1, pid1, _, priv1, _, _, _, lens1, sys1⟩ :=
    IxBytes.write_spec (mid.stackSp - ixReserve) 0 data _
    { mid with stackSp := mid.stackSp - ixReserve } (by
      rw [u64_add_0]
      omega) (by
      change 0 + data.byteLen < 2 ^ 64
      omega)
  have body := wrote.symm.trans run2
  have above1 (x : Ptr) (live : mid.stackSp.toNat ≤ x.toNat) : s1.mem x = mid.mem x := kept x (Or.inr (by
    rw [u64_add_0]
    omega))
  have s1sp : s1.stackSp.toNat = mid.stackSp.toNat - ixReserve.toNat := (congrArg UInt64.toNat vsp).trans sp
  have signed : ∃ (groups cnt : Ptr) (s2 : SvmState),
      (stackAlloc reserve >>= fun buf =>
        let infos := buf + entries.infosOff + UInt64.ofNat (16 * max)
        let num := entries.num + (trailingCursor b idx n).rest.count
        prefill (infos + entries.num * 56) (b.slotPtr (idx program).val) max (
          entries.emitInfos (trailingCursor b idx n) infos (
            passInfos (trailingCursor b idx n).rest.start (infos + entries.num * 56) 0
              (trailingCursor b idx n).rest.count >>= fun _ =>
            entries.emitMetas (trailingCursor b idx n) (buf + 40) (
              passMetas (trailingCursor b idx n).rest.start (buf + entries.infosOff) 0
                (trailingCursor b idx n).rest.count >>= fun _ =>
              CPI.writeInstruction buf (AccountView.keyPtr (b.slotPtr (idx program).val)) (buf + 40) num
                (mid.stackSp - ixReserve) data.len >>= fun _ =>
              sysInvokeSignedC buf infos num groups cnt >>= fun rc =>
              SolanaM.require (rc == 0) rc)))) s2 = .ok () post ∧
      s2.stackSp.toNat = mid.stackSp.toNat - ixReserve.toNat - (CallSigner.optReserve signer).toNat ∧
      (∀ x, (mid.stackSp - ixReserve).toNat ≤ x.toNat → s2.mem x = s1.mem x) ∧
      (s2.cpiHandler = s1.cpiHandler ∧ (signer = none → s2 = s1)) ∧
      (∀ sg : DslPdaExt.PdaSigner ι, signer = some (.checked sg) →
        sg.write (trailingCursor b idx n) s1 = .ok groups s2 ∧ cnt = 1 ∧ s2.callerProgramId = s1.callerProgramId ∧
        s2.callerSlotPrivileges = s1.callerSlotPrivileges ∧ s2.callerSlotOrigDataLens = s1.callerSlotOrigDataLens) ∧
      s2.sysvars = s1.sysvars := by
    cases signer with
    | none => exact ⟨0, 0, s1, body, s1sp, fun _ _ => rfl, ⟨rfl, fun _ => rfl⟩, (fun _ no => nomatch no), rfl⟩
    | some pda =>
      simp only [CallSigner.optReserve] at room ⊢
      obtain ⟨groups, s2, wrotePda, wsp, keptPda, handlerPda, -⟩ := pda.write_spec (trailingCursor b idx n) s1
        ⟨by omega, by omega⟩
      dsimp only [CallSigner.withOpt] at body
      simp only [Bind.bind, SolanaM.bind, wrotePda] at body
      refine ⟨groups, 1, s2, body, ?_, fun x live => keptPda x (by omega), ⟨handlerPda, fun no => nomatch no⟩,
        fun sg checked => ?_,
        CallSigner.write_sysvars pda (trailingCursor b idx n) s1 s2 groups ⟨by omega, by omega⟩ wrotePda⟩
      · rw [wsp, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), s1sp]
      · cases checked
        obtain ⟨t, ran, shape, -⟩ := sg.write_frame (trailingCursor b idx n) s1 ⟨by
          have size : (CallSigner.checked sg).reserve.toNat = 160 := rfl
          omega, by omega⟩
        obtain ⟨_, same⟩ := SvmStep.ok.inj (wrotePda.symm.trans ran)
        refine ⟨wrotePda, rfl, ?_⟩
        rw [same, shape]
        exact ⟨rfl, rfl, rfl⟩
  obtain ⟨groups, cnt, s2, body2, s2sp, above2, ⟨handler2, unsigned2⟩, checkedFacts, sys2⟩ := signed
  obtain ⟨buf, s3, alloc, body3⟩ := (bind_ok_iff ..).mp body2
  have base : (s2.stackSp - reserve).toNat = s2.stackSp.toNat - reserve.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
  have alloc' := stackAlloc_ok_ext s2 reserve aligned
  obtain ⟨bufEq, s3Eq⟩ := SvmStep.ok.inj (alloc.symm.trans alloc')
  subst bufEq s3Eq
  have off : (s2.stackSp - reserve + entries.infosOff + UInt64.ofNat (16 * max)).toNat =
      s2.stackSp.toNat - reserve.toNat + 40 + 16 * (entries.list.length + max) := by
    rw [entries.infosOffEq, UInt64.add_assoc, ← UInt64.ofNat_add, u64_add_ofNat_toNat_noWrap (by omega), base]
    omega
  have loopAt : (s2.stackSp - reserve + entries.infosOff + UInt64.ofNat (16 * max) + entries.num * 56).toNat =
      s2.stackSp.toNat - reserve.toNat + 40 + 16 * (entries.list.length + max) + 56 * entries.list.length := by
    have product : (entries.num * 56).toNat = 56 * entries.list.length := by
      rw [entries.numEq, UInt64.toNat_mul, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (a := entries.list.length)
        (by omega)]
      change entries.list.length * 56 % 2 ^ 64 = _
      rw [Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
    rw [u64_add_toNat_noWrap (by omega), off, product]
  have metaAt : (s2.stackSp - reserve + entries.infosOff).toNat =
      s2.stackSp.toNat - reserve.toNat + 40 + 16 * entries.list.length := by
    rw [entries.infosOffEq, u64_add_ofNat_toNat_noWrap (by omega), base]
    omega
  have below : s2.stackSp.toNat ≤ mid.stackSp.toNat := by omega
  have framed (s : SvmState) (above : ∀ x, mid.stackSp.toNat ≤ x.toNat → s.mem x = mid.mem x) :
      MemStackOr b.sPre s (dirtyData b dirty) := fun x outside =>
    (above x (Nat.le_trans room.2 (Nat.le_of_not_lt fun low => outside (Or.inl low)))).trans (memory x outside)
  have s3above (x : Ptr) (live : mid.stackSp.toNat ≤ x.toNat) : s2.mem x = mid.mem x :=
    (above2 x (by omega)).trans (above1 x live)
  obtain ⟨s4, ran4, s4only, s4kept⟩ := prefill_run max (by omega) _ _ body3
  have s4sp : s4.stackSp = s2.stackSp - reserve := by rw [s4only]
  rw [entries.infosValid] at ran4
  obtain ⟨⟨⟩, s5, declaredInfos, run5⟩ := (bind_ok_iff ..).mp ran4
  obtain ⟨⟨⟩, s6, looped, run6⟩ := (bind_ok_iff ..).mp run5
  rw [entries.metasValid] at run6
  obtain ⟨⟨⟩, s7, declaredMetas, run7⟩ := (bind_ok_iff ..).mp run6
  obtain ⟨⟨⟩, s8, loopedMetas, run8⟩ := (bind_ok_iff ..).mp run7
  obtain ⟨⟨⟩, s9, instruction, invoke⟩ := (bind_ok_iff ..).mp run8
  have countEq : (trailingCursor b idx n).rest.count = UInt64.ofNat count := rfl
  have headers : ∀ a ∈ toAccountViews (trailingCursor b idx n) entries.list,
      ACC_MEM_LO.toNat ≤ a.toNat ∧ a.toNat + 88 ≤ 2 ^ 64 := by
    intro a member
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp member
    have info := b.slot_info (full e.1)
    refine ⟨info.1, ?_⟩
    change (b.slotPtr (idx e.1).val).toNat + 88 ≤ 2 ^ 64
    omega
  have viewsLen : (toAccountViews (trailingCursor b idx n) entries.list).length = entries.list.length :=
    List.length_map _
  have metasLen : (toMetaEntries (trailingCursor b idx n) entries.list).length = entries.list.length :=
    List.length_map _
  have stack : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have spec5 := writeInfosList_ok_spec (toAccountViews (trailingCursor b idx n) entries.list)
    (s2.stackSp - reserve + entries.infosOff + UInt64.ofNat (16 * max)) s4 s5 (by omega) headers declaredInfos
  have kept5 := spec5.2.2.2.2.2.2
  have s5above (x : Ptr) (live : mid.stackSp.toNat ≤ x.toNat) : s5.mem x = mid.mem x := by
    refine (kept5 x (fun inside => ?_)).trans ((s4kept x (Or.inr (by omega))).trans (s3above x live))
    unfold inSpanNat at inside
    omega
  have frame5 := framed s5 s5above
  have start : (trailingCursor b idx n).rest.start = b.slotPtr (n + 0) := rfl
  rw [start, countEq] at looped loopedMetas
  obtain ⟨tailInfos, frame6, dups⟩ := passInfos_run lenOk rfl le16.1 (by omega) count 0 (by omega) (by omega)
    s5 s6 frame5 looped
  have tailLen : (tail ms n).length = count := by simp [tail, count]
  have loopStart : s2.stackSp - reserve + entries.infosOff + UInt64.ofNat (16 * max) + entries.num * 56 +
      UInt64.ofNat 0 * 56 =
      s2.stackSp - reserve + entries.infosOff + UInt64.ofNat (16 * max) + entries.num * 56 := by simp
  rw [loopStart] at tailInfos
  have s6above (x : Ptr) (live : mid.stackSp.toNat ≤ x.toNat) : s6.mem x = mid.mem x := by
    have later := writeInfosList_ok_spec ((tail ms n).map fun j => b.slotPtr j.val)
      (s2.stackSp - reserve + entries.infosOff + UInt64.ofNat (16 * max) + entries.num * 56) s5 s6
      (by rw [List.length_map, tailLen]; omega) (fun a member => by
        obtain ⟨j, listed, rfl⟩ := List.mem_map.mp member
        have facts := full_slot frame5 j.isLt (full_ok frame5 j.isLt (dups j listed) Err.invalidAccountData)
        exact ⟨facts.2.2.2.2.1, Nat.le_of_lt facts.2.2.2.2.2⟩) tailInfos
    refine (later.2.2.2.2.2.2 x fun inside => ?_).trans (s5above x live)
    unfold inSpanNat at inside
    rw [List.length_map, tailLen] at inside
    omega
  have at40 : (s2.stackSp - reserve + 40).toNat = s2.stackSp.toNat - reserve.toNat + 40 := by
    have forty : (s2.stackSp - reserve + 40).toNat = (s2.stackSp - reserve).toNat + 40 :=
      u64_add_ofNat_toNat_noWrap (k := 40) (by omega)
    rw [forty, base]
  have spec7 := writeMetasList_ok_spec (toMetaEntries (trailingCursor b idx n) entries.list)
    (s2.stackSp - reserve + 40) s6 s7 (by
      rw [at40, metasLen]
      omega) declaredMetas
  have s7above (x : Ptr) (live : mid.stackSp.toNat ≤ x.toNat) : s7.mem x = mid.mem x := by
    refine (spec7.2.2.2.2.2.2 x fun inside => ?_).trans (s6above x live)
    unfold inSpanNat at inside
    rw [at40, metasLen] at inside
    omega
  obtain ⟨tailMetas, -⟩ := passMetas_run lenOk rfl le16.1 (by omega) dups count 0 (by omega) (by omega)
    s7 s8 (framed s7 s7above) loopedMetas
  have metaStart : s2.stackSp - reserve + entries.infosOff + UInt64.ofNat 0 * 16 =
      s2.stackSp - reserve + entries.infosOff := by simp
  rw [metaStart] at tailMetas
  have viewsAll : (allEntries idx n entries).map (fun e => b.slotPtr e.1.val) =
      toAccountViews (trailingCursor b idx n) entries.list ++ (tail ms n).map fun j => b.slotPtr j.val := by
    simp only [allEntries, toAccountViews, List.map_append, List.map_map]
    rfl
  have metasAll : (allEntries idx n entries).map (fun e =>
        (b.slotPtr e.1.val, (if e.2.1 then 1 else 0 : UInt8), (if e.2.2 then 1 else 0 : UInt8))) =
      toMetaEntries (trailingCursor b idx n) entries.list ++ (tail ms n).map fun j => (b.slotPtr j.val, 0, 0) := by
    simp only [allEntries, toMetaEntries, List.map_append, List.map_map]
    rfl
  have allLen : (allEntries idx n entries).length = entries.list.length + count := by
    simp [allEntries, tailLen]
  have infosAddr : s2.stackSp - reserve + entries.infosOff + UInt64.ofNat (16 * max) =
      s2.stackSp - reserve + UInt64.ofNat (40 + 16 * (entries.list.length + count + (max - count))) := by
    rw [entries.infosOffEq, UInt64.add_assoc, ← UInt64.ofNat_add]
    congr 2
    omega
  have metaAddr : s2.stackSp - reserve + 40 + UInt64.ofNat entries.list.length * 16 =
      s2.stackSp - reserve + entries.infosOff := by
    rw [entries.infosOffEq, UInt64.ofNat_add, UInt64.ofNat_mul, UInt64.add_assoc,
      UInt64.mul_comm (UInt64.ofNat entries.list.length)]
    rfl
  have numEq : entries.num + (trailingCursor b idx n).rest.count = UInt64.ofNat (entries.list.length + count) := by
    rw [entries.numEq, countEq, ← UInt64.ofNat_add]
  have wholeInfos : writeInfosList (s2.stackSp - reserve + entries.infosOff + UInt64.ofNat (16 * max))
      (toAccountViews (trailingCursor b idx n) entries.list ++ (tail ms n).map fun j => b.slotPtr j.val) s4 =
      .ok () s6 := by
    rw [infos_append, viewsLen, ← entries.numEq]
    exact (bind_ok_iff ..).mpr ⟨_, _, declaredInfos, tailInfos⟩
  have wholeMetas : writeMetasList (s2.stackSp - reserve + 40)
      (toMetaEntries (trailingCursor b idx n) entries.list ++ (tail ms n).map fun j => (b.slotPtr j.val, 0, 0)) s6 =
      .ok () s8 := by
    rw [metas_append, metasLen, metaAddr]
    exact (bind_ok_iff ..).mpr ⟨_, _, declaredMetas, tailMetas⟩
  have viewsAllLen : (toAccountViews (trailingCursor b idx n) entries.list ++
      (tail ms n).map fun j => b.slotPtr j.val).length = entries.list.length + count := by
    rw [List.length_append, viewsLen, List.length_map, tailLen]
  have metasAllLen : (toMetaEntries (trailingCursor b idx n) entries.list ++
      (tail ms n).map fun j => (b.slotPtr j.val, (0 : UInt8), (0 : UInt8))).length =
      entries.list.length + count := by
    rw [List.length_append, metasLen, List.length_map, tailLen]
  have s4sp' : s4.stackSp = s2.stackSp - reserve := s4sp
  have s4above (x : Ptr) (live : mid.stackSp.toNat ≤ x.toNat) : s4.mem x = mid.mem x :=
    (s4kept x (Or.inr (by omega))).trans (s3above x live)
  rw [numEq] at instruction invoke
  have marshalled : marshal ⟨s2.stackSp - reserve,
      s2.stackSp - reserve + UInt64.ofNat (40 + 16 * (entries.list.length + count + (max - count))),
      UInt64.ofNat (entries.list.length + count), groups, cnt⟩ (b.slotPtr (idx program).val)
      ⟨mid.stackSp - ixReserve, data.len⟩
      (toMetaEntries (trailingCursor b idx n) entries.list ++ (tail ms n).map fun j => (b.slotPtr j.val, 0, 0))
      (toAccountViews (trailingCursor b idx n) entries.list ++ (tail ms n).map fun j => b.slotPtr j.val)
      { { s4 with stackSp := s2.stackSp } with stackSp := s2.stackSp - reserve } = .ok () s9 := by
    have same4 : ({ { s4 with stackSp := s2.stackSp } with stackSp := s2.stackSp - reserve } : SvmState) = s4 := by
      rw [← s4sp']
    rw [same4]
    unfold marshal
    refine (bind_ok_iff ..).mpr ⟨_, s6, by rw [← infosAddr]; exact wholeInfos, ?_⟩
    refine (bind_ok_iff ..).mpr ⟨_, s8, wholeMetas, ?_⟩
    rw [metasAllLen]
    exact instruction
  have allHeaders : ∀ a ∈ toAccountViews (trailingCursor b idx n) entries.list ++
      (tail ms n).map fun j => b.slotPtr j.val, ACC_MEM_LO.toNat ≤ a.toNat ∧ a.toNat + 88 ≤ 2 ^ 64 := by
    intro a member
    rcases List.mem_append.mp member with declared | passed
    · exact headers a declared
    · obtain ⟨j, listed, rfl⟩ := List.mem_map.mp passed
      have facts := full_slot frame5 j.isLt (full_ok frame5 j.isLt (dups j listed) Err.invalidAccountData)
      exact ⟨facts.2.2.2.2.1, Nat.le_of_lt facts.2.2.2.2.2⟩
  have gap := marshal_spec (gap := max - count) (s := { s4 with stackSp := s2.stackSp }) (u := s9)
    (buf := s2.stackSp - reserve) (groups := groups) (count := cnt) (program := b.slotPtr (idx program).val)
    (ix := ⟨mid.stackSp - ixReserve, data.len⟩)
    (entries := toMetaEntries (trailingCursor b idx n) entries.list ++
      (tail ms n).map fun j => (b.slotPtr j.val, 0, 0))
    (views := toAccountViews (trailingCursor b idx n) entries.list ++ (tail ms n).map fun j => b.slotPtr j.val)
    (by
      rw [metasAllLen, viewsAllLen, base]
      change _ ≤ s2.stackSp.toNat
      omega)
    (by
      change s2.stackSp.toNat ≤ _
      omega) allHeaders (by rw [metasAllLen, viewsAllLen]; exact marshalled)
  rw [metasAllLen, viewsAllLen] at gap
  have wire := gap.1
  have step : CpiStep ⟨s2.stackSp - reserve,
      s2.stackSp - reserve + UInt64.ofNat (40 + 16 * (entries.list.length + count + (max - count))),
      UInt64.ofNat (entries.list.length + count), groups, cnt⟩ 0 s9 post := by
    rw [infosAddr] at invoke
    exact cpi_require_rc0_elim (err := id) invoke
  have infosNat : (s2.stackSp - reserve +
      UInt64.ofNat (40 + 16 * (entries.list.length + count + (max - count)))).toNat =
      s2.stackSp.toNat - reserve.toNat + 40 + 16 * (entries.list.length + max) := by
    rw [← infosAddr, off]
  have rights : s4.callerProgramId = s2.callerProgramId ∧ s4.callerSlotPrivileges = s2.callerSlotPrivileges ∧
      s4.callerSlotOrigDataLens = s2.callerSlotOrigDataLens := by
    rw [s4only]
    exact ⟨rfl, rfl, rfl⟩
  refine ⟨keyEq, dups, _, { s4 with stackSp := s2.stackSp }, s9, below, s4above, ?_, signedCall_of_run step, step,
    ?_, ?_, ?_, ⟨?_, fun no => ?_⟩, fun sg checked => ?_, ?_⟩
  · rw [metasAll, viewsAll]
    exact wire
  · change (_ : Ptr).toNat + _ ≤ _
    rw [infosNat, allLen]
    omega
  · change _ ≤ (_ : Ptr).toNat
    rw [infosNat]
    omega
  · have lenNat : data.len.toNat = data.byteLen := by
      rw [data.lenEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by
        change data.byteLen < 2 ^ 64
        omega)]
      rfl
    have ixAt : (mid.stackSp - ixReserve).toNat + data.byteLen < 2 ^ 64 := by omega
    have same : memReadBytes s9.mem (mid.stackSp - ixReserve) data.byteLen =
        memReadBytes s1.mem (mid.stackSp - ixReserve) data.byteLen := by
      apply memReadBytes_congr_ext (by omega)
      intro k hk
      have at_ : (mid.stackSp - ixReserve + UInt64.ofNat k).toNat = (mid.stackSp - ixReserve).toNat + k :=
        add_ofNat_toNat_ext (by omega)
      have live : s2.stackSp.toNat ≤ (mid.stackSp - ixReserve + UInt64.ofNat k).toNat := by omega
      rw [wire.above _ live]
      exact (s4kept _ (Or.inr (by omega))).trans (above2 _ (by omega))
    rw [lenNat, same]
    simpa [u64_add_0] using sent
  · change s4.cpiHandler = _
    rw [s4only]
    exact handler2.trans handler1
  · obtain rfl := unsigned2 no
    exact ⟨rights.1.trans pid1, rights.2.1.trans priv1, rights.2.2.trans lens1⟩
  · obtain ⟨written, one, pid2, priv2, lens2⟩ := checkedFacts sg checked
    refine ⟨s1, s2, fun x outside => ?_, vsp, written, one, rfl, fun x live => ?_,
      rights.1.trans (pid2.trans pid1), rights.2.1.trans (priv2.trans priv1), rights.2.2.trans (lens2.trans lens1)⟩
    · exact kept x (Or.inr (by
        rw [u64_add_0]
        have := Nat.le_of_not_lt fun low => outside (Or.inl low)
        omega))
    · exact s4kept x (Or.inr (by
        change s2.stackSp.toNat ≤ x.toNat at live
        omega))
  · change s4.sysvars = _
    rw [s4only]
    exact sys2.trans sys1

/-! ### One call -/

open LeanSVM.Verify.CallRecord

theorem keeps_requireNonDup (a : AccountView) (err : UInt64) : KeepsCalls (AccountView.requireNonDup a err) :=
  fun _ _ _ run => by rw [((AccountView.requireNonDup_ok_iff ..).mp run).2]

theorem keeps_nextCursor (a : AccountView) : KeepsCalls (AccountView.nextCursor a) := fun _ _ _ run => by
  rw [((nextCursor_ok_iff ..).mp run).1]

theorem keeps_passInfos (cur : AccountView) (infos : Ptr) (i n : UInt64) : KeepsCalls (passInfos cur infos i n) := by
  fun_induction passInfos cur infos i n with
  | case1 cur i _ _ ih =>
    exact .bind (keeps_requireNonDup _ _) fun _ => .bind (fun _ _ _ run => by
      cases run
      rfl) fun _ => .bind (keeps_nextCursor _) fun next => ih next
  | case2 => exact .pure ()
  | case3 => exact .pure ()

theorem keeps_passMetas (cur : AccountView) (metas : Ptr) (i n : UInt64) : KeepsCalls (passMetas cur metas i n) := by
  fun_induction passMetas cur metas i n with
  | case1 cur i _ _ ih =>
    exact .bind (fun _ _ _ run => by
      cases run
      rfl) fun _ => .bind (keeps_nextCursor _) fun next => ih next
  | case2 => exact .pure ()
  | case3 => exact .pure ()

theorem one_prefill (infos : Ptr) (acc : AccountView) {done : SolanaM Unit} (one : MakesOneCall done) (k : Nat) :
    MakesOneCall (prefill infos acc k done) := by
  induction k with
  | zero => exact one
  | succ k ih =>
    exact KeepsCalls.then (fun _ _ _ run => by
      cases run
      rfl) fun _ => ih

theorem one_invokeBoundPassed {ι : Type} (target : TargetKey ι) (reserve ixReserve : UInt64) (program : AccountView)
    (data : IxBytes) (entries : BoundEntries ι) (signer : Option (CallSigner ι)) (p : Query.Cursor ι) (max : Nat)
    (err : UInt64) :
    MakesOneCall (invokeBoundPassed target reserve ixReserve program data entries signer p max err) := by
  refine KeepsCalls.then (fun _ _ _ run => ?_) fun _ => KeepsCalls.then (fun _ _ _ run => ?_) fun _ =>
    (keeps_stackAlloc _).then fun ixBuf => one_emit _ _ _ ?_
  · rw [((requireProgTarget_ok_iff ..).mp run).1]
  · rw [((require_ok_iff ..).mp run).2]
  have body (groups count : Ptr) : MakesOneCall (stackAlloc reserve >>= fun buf =>
      let infos := buf + entries.infosOff + UInt64.ofNat (16 * max)
      let num := entries.num + p.rest.count
      prefill (infos + entries.num * 56) program max (
        entries.emitInfos p infos (
          passInfos p.rest.start (infos + entries.num * 56) 0 p.rest.count >>= fun _ =>
          entries.emitMetas p (buf + 40) (
            passMetas p.rest.start (buf + entries.infosOff) 0 p.rest.count >>= fun _ =>
            CPI.writeInstruction buf (AccountView.keyPtr program) (buf + 40) num ixBuf data.len >>= fun _ =>
            sysInvokeSignedC buf infos num groups count >>= fun rc =>
            SolanaM.require (rc == 0) rc)))) := by
    refine (keeps_stackAlloc _).then fun buf => one_prefill _ _ ?_ _
    rw [entries.infosValid, entries.metasValid]
    refine (keeps_writeInfosList _ _).then fun _ => (keeps_passInfos _ _ _ _).then fun _ =>
      (keeps_writeMetasList _ _).then fun _ => (keeps_passMetas _ _ _ _).then fun _ =>
      (keeps_writeInstruction _ _ _ _ _ _).then fun _ s _ t run => ?_
    exact ⟨_, cpiCalls_of_step (call := ⟨buf, buf + entries.infosOff + UInt64.ofNat (16 * max),
      entries.num + p.rest.count, groups, count⟩) (cpi_require_rc0_elim (err := id) run)⟩
  cases signer with
  | none => exact body 0 0
  | some pda => exact (keeps_signer pda p).then fun groups => body groups 1

/-- Every entry of a call that passed accounts on is at a full account record. -/
theorem every_all {ι : Type} {idx : ι → Fin ms.length} {n : Nat} {entries : BoundEntries ι}
    (full : ∀ i, b.nonDup (idx i) = true) (dups : ∀ j ∈ tail ms n, (trailingEntry c ms sg j).dup = false)
    (e : Fin ms.length × Bool × Bool) (listed : e ∈ allEntries idx n entries) : (every b).nonDup e.1 = true := by
  rcases List.mem_append.mp listed with first | later
  · obtain ⟨d, -, rfl⟩ := List.mem_map.mp first
    exact every_full (full d.1)
  · obtain ⟨j, member, rfl⟩ := List.mem_map.mp later
    simp [every, dups j member]

end LeanSVM.Verify.PassedCall
