import LeanSVM.Verify.TypedRecordClearTest

/-!
`Bounded` and `Safe` for the handler of `TypedRecordClearTest`: run-time offsets, with the bounds lemmas of records.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.TypedRecordClearTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslBranch

example (now : UInt64) : (typed now).toUpdateN.Bounded := by
  refine (typed now).toVerifiedHandlerN.bounded (fun p hp => ?_) (fun x _ sat _ => ?_)
  · simp only [typed, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact Market.accountOf_wellFormed _ _ rfl (by decide)
    · exact Portfolio.accountOf_wellFormed _ _ rfl (by decide)
  have lenM := (Market.account_sat (sat _ (List.Mem.head _))).2.1
  have lenP := (Portfolio.account_sat (sat _ (List.Mem.tail _ (List.Mem.head _)))).2.1
  refine ⟨Market.fits_q.status lenM, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun n _ => ⟨trivial, fun _
    small => ?_⟩⟩⟩⟩
  have small : n < 8 := by
    revert small
    simp [check]
  have legAt : (24 + 80 * n : UInt64).toNat + 80 ≤ 664 := by
    have := UInt64.lt_iff_toNat_lt.mp small
    simp only [UInt64.reduceToNat] at this
    have mul : 80 * n.toNat < 2 ^ 64 := by omega
    have add : 24 + 80 * n.toNat < 2 ^ 64 := by omega
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, Nat.mod_eq_of_lt mul, Nat.mod_eq_of_lt add]
    omega
  refine ⟨⟨Leg.fits_qAt.market lenP _ legAt, trivial⟩, fun _ _ => ⟨trivial, fun _ _ => ?_⟩⟩
  refine ⟨Leg.fits_qAt.raw0 lenP _ legAt, fun word0 _ => ?_⟩
  have sideAt : ∀ b : Bool, (if b = true then (0 : UInt64) else 8).toNat + 80 ≤ 88 := by decide
  refine ⟨Leg.fits_qAt.entry lenP _ legAt, fun _ _ => ⟨Side.fits_qAt.entry lenM _ (sideAt _), fun _ _ => ?_⟩⟩
  refine ⟨trivial, fun _ _ => ⟨Leg.fits_qAt.pnl lenP _ legAt, fun _ _ => ?_⟩⟩
  refine ⟨Leg.fits_qAt.units lenP _ legAt, fun _ _ => ⟨Leg.fits_qAt.lockedMm lenP _ legAt, fun _ _ => ?_⟩⟩
  refine ⟨Side.fits_qAt.oi lenM _ (sideAt _), fun _ _ => ⟨Side.fits_qAt.units lenM _ (sideAt _), fun _ _ => ?_⟩⟩
  refine ⟨Side.fits_qAt.index lenM _ (sideAt _), fun _ _ => ⟨Market.fits_q.activeLegs lenM, fun _ _ => ?_⟩⟩
  exact ⟨Portfolio.fits_q.capital lenP, fun _ _ => ⟨Portfolio.fits_q.lockedMm lenP, fun _ _ => trivial⟩⟩

private theorem read_bind {α β : Type} {q : Query (Fin 2) 9 α} {f : α → Query (Fin 2) 9 β} {x : Inputs (Fin 2)} {b : β}
    (h : (q >>= f).eval x = .ok b) : ∃ v, q.eval x = .ok v ∧ (f v).eval x = .ok b := by
  change (q.eval x >>= fun a => (f a).eval x) = .ok b at h
  cases e : q.eval x with
  | error err => rw [e] at h; cases h
  | ok v => rw [e] at h; exact ⟨v, rfl, h⟩

private theorem two {P : Fin 2 → Prop} (zero : P 0) (one : P 1) : ∀ i, P i
  | 0 => zero
  | 1 => one

private theorem fits_append {n : Nat} {a b : HandlerContract.Contract.Words} (ha : HandlerContract.Contract.Fits n a)
    (hb : HandlerContract.Contract.Fits n b) : HandlerContract.Contract.Fits n (a ++ b) :=
  fun f m => (List.mem_append.mp m).elim (ha f) (hb f)

example (now : UInt64) : (typed now).toUpdateN.Safe := by
  refine (typed now).toVerifiedHandlerN.safe (tSpecs := fun i => if i = 0 then Market.accountOf 88 { writable := true }
      else Portfolio.accountOf 664 { writable := true })
    ?_ (two (List.Mem.head _) (List.Mem.tail _ (List.Mem.head _))) (two rfl rfl) (two rfl rfl)
    (fun x a slot b _ _ _ got _ => ?_)
  · intro i j ne
    have : ∀ i j : Fin 2, i ≠ j → (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by decide
    rcases this i j ne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (List.Mem.head _)
    · exact Or.inr (List.Mem.head _)
  obtain ⟨_, _, got⟩ := read_bind got
  obtain ⟨_, _, got⟩ := read_bind got
  obtain ⟨n, _, got⟩ := read_bind got
  obtain ⟨_, small, got⟩ := read_bind got
  have small : n < 8 := by
    revert small
    simp [check]
  have legAt : (24 + 80 * n : UInt64).toNat + 80 ≤ 664 := by
    have := UInt64.lt_iff_toNat_lt.mp small
    simp only [UInt64.reduceToNat] at this
    have mul : 80 * n.toNat < 2 ^ 64 := by omega
    have add : 24 + 80 * n.toNat < 2 ^ 64 := by omega
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, Nat.mod_eq_of_lt mul, Nat.mod_eq_of_lt add]
    omega
  have sideAt : ∀ c : Bool, (if c = true then (0 : UInt64) else 8).toNat + 80 ≤ 88 := by decide
  have place : a.1.leg.toNat + 80 ≤ 664 ∧ a.1.side.toNat + 80 ≤ 88 := by
    obtain ⟨_, _, got⟩ := read_bind got
    obtain ⟨_, _, got⟩ := read_bind got
    obtain ⟨_, _, got⟩ := read_bind got
    obtain ⟨_, _, got⟩ := read_bind got
    obtain ⟨_, _, got⟩ := read_bind got
    obtain ⟨_, _, got⟩ := read_bind got
    obtain ⟨_, _, got⟩ := read_bind got
    obtain ⟨_, _, got⟩ := read_bind got
    obtain ⟨_, _, got⟩ := read_bind got
    obtain ⟨_, _, got⟩ := read_bind got
    obtain ⟨_, _, got⟩ := read_bind got
    obtain ⟨_, _, got⟩ := read_bind got
    obtain ⟨_, _, got⟩ := read_bind got
    obtain ⟨_, _, got⟩ := read_bind got
    obtain ⟨_, _, got⟩ := read_bind got
    cases got
    exact ⟨legAt, sideAt _⟩
  obtain ⟨leg, side⟩ := place
  refine two ?_ ?_
  · change HandlerContract.Contract.Fits 88 (Side.setAt a.1.side _ (Market.set _)).words
    rw [Side.setAt_words]
    exact fits_append (Side.setAt_fits _ _ _ (by omega) (by omega)) (Market.set_fits _ _ (by decide))
  · change HandlerContract.Contract.Fits 664 (condWrites a.1.empty _ _).words
    cases a.1.empty
    all_goals
      change HandlerContract.Contract.Fits 664
        (Portfolio.set _ (Leg.setAt a.1.leg _ (Leg.setAt a.1.leg _ _))).words
      rw [Portfolio.set_words, Leg.setAt_words]
      exact fits_append (Portfolio.set_fits _ _ (by decide))
        (fits_append (Leg.setAt_fits _ _ _ (by omega) (by omega)) (Leg.setAt_fits _ _ _ (by omega) (by omega)))

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.TypedRecordClearTest."

end LeanSVM.Verify.TypedRecordClearTest
