import LeanSVM.Verify.OfferCallModel

/-!
# The count of used records after the ask loop of an `OfferCall` (`lean-svm#188`)
-/
set_option autoImplicit false
namespace LeanSVM.Verify.OfferCall.Join
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.PassedWalk (Window Table countUsed layout)
open LeanSVM.Verify.OfferCall.OfferCall

variable {n : Nat}

theorem countUsed_run {t : Table n} {s : SvmState} {head : Ptr} {d : ByteArray} (w : Window s head d)
    (holds : Inside t d) (z : Shape t) :
    countUsed (head + t.first) t.count (layout t.size t.used t.id) 0 0 s =
      .ok (UInt64.ofNat ((List.range t.count.toNat).countP (inUse t d))) s := by
  have wide := z.size
  have usedIn := z.used
  have idIn := z.id
  have unpack := PassedWalk.layout_unpack t.size t.used t.id wide (by omega) (by omega)
  have all : ∀ (k : Nat) (i acc : UInt64), t.count.toNat - i.toNat = k →
      countUsed (head + t.first) t.count (layout t.size t.used t.id) i acc s =
        .ok (acc + UInt64.ofNat (((List.range t.count.toNat).drop i.toNat).countP (inUse t d))) s := by
    intro k
    induction k with
    | zero =>
      intro i acc hk
      have done : i ≥ t.count := UInt64.le_iff_toNat_le.mpr (by omega)
      rw [countUsed]
      simp only [done, dite_eq_left]
      rw [List.drop_eq_nil_of_le (by
          simp
          omega)]
      change SvmStep.ok acc s = _
      simp
    | succ k ih =>
      intro i acc hk
      have more : ¬ i ≥ t.count := fun h => by
          have := UInt64.le_iff_toNat_le.mp h
          omega
      have lt : i.toNat < t.count.toNat := by omega
      have step : (i + 1).toNat = i.toNat + 1 := by
        have := t.count.toNat_lt
        rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
      have inside := rec_le holds lt
      have load : loadU8 (head + t.first + i * t.size) t.used s =
          .ok (byteArrayRead d (recAt t i.toNat + t.used.toNat)) s := by
        have at_ : head + t.first + i * t.size + t.used =
            head + UInt64.ofNat (recAt t i.toNat + t.used.toNat) := by
          rw [record_ptr, UInt64.ofNat_add (recAt t i.toNat), UInt64.ofNat_toNat, UInt64.add_assoc]
        rw [(TxForward.fwd_loadU8 _ _ s).run]
        simp only [SvmState.readU8, at_, w.byte _ (show recAt t i.toNat + t.used.toNat < d.size by omega)]
      rw [countUsed, dite_eq_right more, unpack.1, unpack.2.1, CheckedDispatch.bind_ok load, ih _ _ (by omega), step,
        List.drop_eq_getElem_cons (l := List.range t.count.toNat) (i := i.toNat) (by simpa using lt),
        List.getElem_range, List.countP_cons]
      unfold inUse
      congr 1
      split
      · rw [UInt64.ofNat_add, show UInt64.ofNat 1 = 1 from rfl, UInt64.add_assoc, UInt64.add_comm 1]
      · simp
  simpa using all _ 0 0 rfl

/-- One of the two checks after the loop, in front of `k`. `found` is what the frame word says. -/
theorem counted {t : Table n} {s : SvmState} {head run : Ptr} {d : ByteArray} (w : Window s head d)
    (holds : Inside t d) (z : Shape t) {off err : UInt64} {found : Nat} (small : found < 2 ^ 64)
    (word : s.readU64 (run + off) = UInt64.ofNat found) {all : Bool} {k : SolanaM Unit} :
    (if all = true then (countUsed (head + t.first) t.count (layout t.size t.used t.id) 0 0 >>= fun used =>
        loadU64 run off >>= fun v => SolanaM.require (used == v) err >>= fun _ => k) else k) s =
      if (all && (List.range t.count.toNat).countP (inUse t d) != found) = true then .err err s else k s := by
  cases all with
  | false => rfl
  | true =>
    have load : loadU64 run off s = .ok (UInt64.ofNat found) s := by
      rw [← word]
      rfl
    have few : (List.range t.count.toNat).countP (inUse t d) < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.le_trans List.countP_le_length (Nat.le_of_eq List.length_range)) t.count.toNat_lt
    rw [ite_eq_left rfl, CheckedDispatch.bind_ok (countUsed_run w holds z), CheckedDispatch.bind_ok load]
    by_cases same : (List.range t.count.toNat).countP (inUse t d) = found
    · rw [same]
      simp only [bne_self_eq_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
      rfl
    · have no : (UInt64.ofNat ((List.range t.count.toNat).countP (inUse t d)) == UInt64.ofNat found) = false := by
        refine beq_eq_false_iff_ne.mpr fun eq => same ?_
        have := congrArg UInt64.toNat eq
        rwa [UInt64.toNat_ofNat_of_lt' few, UInt64.toNat_ofNat_of_lt' small] at this
      have yes : (true && (List.range t.count.toNat).countP (inUse t d) != found) = true := by simpa using same
      rw [no, ite_eq_left yes]
      rfl

end LeanSVM.Verify.OfferCall.Join
