import LeanSVM.Verify.SharePoolMath
import LeanSVM.Verify.ChainLegSum
open LeanSVM.Verify.ChainLegSum
namespace LeanSVM.Verify.ReceiptPoolTrace
variable {ι : Type} [DecidableEq ι]
structure Receipt where (shares pendingShares exitCapPayout withdrawUnlockSlot depositUnlockSlot : Nat := 0)
structure PoolState (ι : Type) where
  (totalShares totalPendingShares lockedShares : Nat) (receipts : ι → Receipt)
def emptyPool : PoolState ι := ⟨0, 0, 0, fun _ => {}⟩
def put {α : Type} (f : ι → α) (u : ι) (x : α) : ι → α := fun v => if v = u then x else f v
def total (users : List ι) (f : ι → Nat) : Nat := (users.map f).sum
omit [DecidableEq ι] in
private theorem total_eq (users : List ι) (f : ι → Nat) : total users f = sumListMap f users := by
  induction users with
  | nil => rfl
  | cons u us ih => simpa [total, sumListMap] using congrArg (f u + ·) ih
def poolEdit (s : PoolState ι) (u : ι) (r : Receipt) (S P L : Nat) : PoolState ι :=
  ⟨S, P, L, put s.receipts u r⟩
def firstDepositState (s : PoolState ι) (u : ι) (initNav amount d : Nat) : PoolState ι :=
  poolEdit s u { (s.receipts u) with shares := amount - d } (initNav + amount)
    s.totalPendingShares (initNav + d)
theorem firstDeposit_lockedShares (s : PoolState ι) (u : ι) (amount d : Nat) :
    (firstDepositState s u 0 amount d).lockedShares = d := by simp [firstDepositState, poolEdit]
inductive PoolStep (d : Nat) : Option ι → PoolState ι → PoolState ι → Prop where
  | firstDeposit (s) (u : ι) (initNav amount : Nat) (hz : s.totalShares = 0) (ha : d < amount) :
      PoolStep d (some u) s (firstDepositState s u initNav amount d)
  | deposit (s) (u : ι) (minted newDepUnlock : Nat) (hp : 0 < s.totalShares) :
      PoolStep d (some u) s (poolEdit s u
        { (s.receipts u) with shares := (s.receipts u).shares + minted, depositUnlockSlot := newDepUnlock }
        (s.totalShares + minted) s.totalPendingShares s.lockedShares)
  | requestWithdraw (s) (u : ι) (pend cap unlock : Nat)
      (hp : (s.receipts u).pendingShares = 0) (hb : pend ≤ (s.receipts u).shares) :
      PoolStep d (some u) s (poolEdit s u
        { (s.receipts u) with pendingShares := pend, exitCapPayout := cap, withdrawUnlockSlot := unlock }
        s.totalShares (s.totalPendingShares + pend) s.lockedShares)
  | cancelWithdraw (s) (u : ι) : PoolStep d (some u) s
      (poolEdit s u { (s.receipts u) with pendingShares := 0 } s.totalShares
        (s.totalPendingShares - (s.receipts u).pendingShares) s.lockedShares)
  /-- Immediate burns must leave the pending request backed by shares. -/
  | withdraw (s) (u : ι) (burn : Nat) (delayed : Bool) (hp : 0 < burn) (hb : burn ≤ (s.receipts u).shares)
      (hd : if delayed then burn ≤ (s.receipts u).pendingShares
        else burn + (s.receipts u).pendingShares ≤ (s.receipts u).shares) :
      PoolStep d (some u) s (poolEdit s u
        { (s.receipts u) with
          shares := (s.receipts u).shares - burn,
          pendingShares := (s.receipts u).pendingShares - (if delayed then burn else 0) }
        (s.totalShares - burn) (s.totalPendingShares - (if delayed then burn else 0)) s.lockedShares)
  | poolExternal (s) : PoolStep d none s s
inductive PoolTrace (d : Nat) : List (Option ι) → PoolState ι → PoolState ι → Prop where
  | nil (s) : PoolTrace d [] s s
  | cons {a as s t z} : PoolStep d a s t → PoolTrace d as t z → PoolTrace d (a :: as) s z
def PoolInvariant (deadShares : Nat) (users : List ι) (s : PoolState ι) : Prop :=
  (total users fun u => (s.receipts u).shares) + s.lockedShares = s.totalShares ∧
  (s.totalShares = 0 ∨ deadShares ≤ s.lockedShares) ∧
  (total users fun u => (s.receipts u).pendingShares) = s.totalPendingShares ∧
  ∀ u, (s.receipts u).pendingShares ≤ (s.receipts u).shares
omit [DecidableEq ι] in private theorem total_le (users : List ι) (f : ι → Nat) {u : ι} (hu : u ∈ users) :
    f u ≤ total users f := by simpa only [total_eq] using sumListMap_mem_le f users hu
private theorem put_map {α : Type} (f : ι → α) (u : ι) (x : α) (g : α → Nat) :
    (fun v => g (put f u x v)) = put (fun v => g (f v)) u (g x) := by grind [put]
private theorem total_put_eq (users : List ι) (hn : users.Nodup) (f : ι → Nat) (u : ι) (x : Nat)
    (hu : u ∈ users) : total users (put f u x) = total users f - f u + x := by
  have ht : total users (put f u x) + f u = total users f + x := by
    rw [total_eq, total_eq]
    exact sumListMap_update_nodup f users u x hn hu
  have := total_le users f hu
  omega
private theorem poolStep_invariant {d : Nat} {users : List ι} (hn : users.Nodup)
    {a s t} (h : PoolStep d a s t) (ha : ∀ u, a = some u → u ∈ users)
    (hi : PoolInvariant d users s) : PoolInvariant d users t := by
  obtain ⟨hs, hl, hp, hb⟩ := hi
  cases a with
  | none => cases h with | poolExternal => exact ⟨hs, hl, hp, hb⟩
  | some u =>
    have hu := ha u rfl
    have hsu := total_le users (fun u => (s.receipts u).shares) hu
    have hpu := total_le users (fun u => (s.receipts u).pendingShares) hu
    have hbu := hb u
    cases h
    case' withdraw burn delayed hpw hbw hdw => cases delayed
    all_goals
      simp only [PoolInvariant, firstDepositState, poolEdit, put_map, total_put_eq users hn _ u _ hu]
      try simp only [Bool.false_eq_true, ↓reduceIte] at *
      refine ⟨by omega, by omega, by omega, fun v => ?_⟩
      have := hb v
      grind [put]
section PoolFacts
variable {d : Nat} {users : List ι} (hn : users.Nodup) {as s t}
  (h : PoolTrace d as s t) (ha : ∀ u, some u ∈ as → u ∈ users) (hi : PoolInvariant d users s)
include hn h ha hi
theorem poolTrace_invariant : PoolInvariant d users t := by
  induction h with
  | nil => exact hi
  | cons step _ ih =>
    exact ih (fun u hu => ha u (List.mem_cons_of_mem _ hu))
      (poolStep_invariant hn step (fun u hu => ha u (hu ▸ List.mem_cons_self)) hi)
omit hn h ha hi [DecidableEq ι] in
theorem emptyPool_invariant (d : Nat) (users : List ι) : PoolInvariant d users emptyPool := by
  simp [PoolInvariant, emptyPool, total, List.sum_eq_zero_iff_forall_eq_nat]
theorem poolTrace_shares_conservation :
    (total users fun u => (t.receipts u).shares) + t.lockedShares = t.totalShares ∧
      (t.totalShares = 0 ∨ d ≤ t.lockedShares) :=
  ⟨(poolTrace_invariant hn h ha hi).1, (poolTrace_invariant hn h ha hi).2.1⟩
theorem poolTrace_pending_conservation :
    (total users fun u => (t.receipts u).pendingShares) = t.totalPendingShares ∧
      ∀ u, (t.receipts u).pendingShares ≤ (t.receipts u).shares := (poolTrace_invariant hn h ha hi).2.2
/-- Positive dead shares prevent reinitialization after the first deposit. -/
theorem poolTrace_lockedShares (hd : 0 < d) (hl : s.lockedShares = d) : t.lockedShares = d := by
  induction h with
  | nil => exact hl
  | cons step _ ih =>
    apply ih (fun u hu => ha u (List.mem_cons_of_mem _ hu))
      (poolStep_invariant hn step (fun u hu => ha u (hu ▸ List.mem_cons_self)) hi)
    cases step
    all_goals simp_all [PoolInvariant, firstDepositState, poolEdit]
end PoolFacts
theorem poolTrace_receipt_noninterference {d : Nat} {as s t} (h : PoolTrace d as s t)
    (u : ι) (hu : some u ∉ as) : t.receipts u = s.receipts u := by
  induction h with
  | nil => rfl
  | @cons a as s m t step tail ih =>
    have hf : m.receipts u = s.receipts u := by
      cases step
      all_goals simp_all [firstDepositState, poolEdit, put, eq_comm]
    exact (ih (fun hm => hu (List.mem_cons_of_mem _ hm))).trans hf
def redeem (burns : List (Nat × Nat)) (S equity : Nat) : Nat × Nat × Nat := match burns with
  | [] => (S, equity, 0)
  | (burn, cap) :: bs =>
    let payout := min (burn * equity / S) cap
    let (S', E', paid) := redeem bs (S - burn) (equity - payout)
    (S', E', payout + paid)
def RedemptionPrices : List (Nat × Nat) → Nat → Nat → Prop
  | [], _, _ => True
  | (b, c) :: bs, S, E =>
    E * (S - b) ≤ (E - min (b * E / S) c) * S ∧
      RedemptionPrices bs (S - b) (E - min (b * E / S) c)
theorem sequential_capped_redemptions_solvent (burns : List (Nat × Nat)) (d S E : Nat)
    (h : d + (burns.map Prod.fst).sum ≤ S) :
    d ≤ (redeem burns S E).1 ∧ (redeem burns S E).2.2 ≤ E ∧ RedemptionPrices burns S E := by
  induction burns generalizing S E with
  | nil => exact ⟨h, Nat.zero_le _, trivial⟩
  | cons bc bs ih =>
    obtain ⟨b, c⟩ := bc
    simp only [List.map_cons, List.sum_cons] at h
    have hb : b ≤ S := by omega
    have hp : min (b * E / S) c ≤ E :=
      Nat.le_trans (Nat.min_le_left _ _) (Nat.div_le_of_le_mul (Nat.mul_le_mul_right E hb))
    have hr : E * (S - b) ≤ (E - min (b * E / S) c) * S := by
      by_cases hz : S = 0
      · simp [hz]
      · exact SharePoolMath.withdraw_capped_preserves_ratio_ge ⟨0, 0⟩ b S E _ hb
          (by simpa using Nat.pos_of_ne_zero hz) (Nat.min_le_left _ _)
    obtain ⟨hs, he, ht⟩ := ih (S - b) (E - min (b * E / S) c) (by omega)
    exact ⟨hs, by simpa only [redeem] using (show min (b * E / S) c +
      (redeem bs (S - b) (E - min (b * E / S) c)).2.2 ≤ E by omega), hr, ht⟩
structure LockEntry where (amount unlockSlot : Nat := 0)
structure EscrowState (ι : Type) where (vault : Nat) (entries : ι → LockEntry)
inductive EscrowStep : Option ι → EscrowState ι → EscrowState ι → Prop where
  | lock (s) (u : ι) (amt : Nat) : EscrowStep (some u) s
      { vault := s.vault + amt, entries := put s.entries u { (s.entries u) with
          amount := (s.entries u).amount + amt } }
  | vote (s) (u : ι) (endSlot : Nat) : EscrowStep (some u) s
      { s with entries := put s.entries u { (s.entries u) with
          unlockSlot := max (s.entries u).unlockSlot endSlot } }
  | unlock (s) (u : ι) (nowSlot : Nat) (ht : (s.entries u).unlockSlot ≤ nowSlot) :
      EscrowStep (some u) s
        { vault := s.vault - (s.entries u).amount,
          entries := put s.entries u { (s.entries u) with amount := 0 } }
  | otherOp (s) : EscrowStep none s s
inductive EscrowTrace : List (Option ι) → EscrowState ι → EscrowState ι → Prop where
  | nil (s) : EscrowTrace [] s s
  | cons {a as s t z} : EscrowStep a s t → EscrowTrace as t z → EscrowTrace (a :: as) s z
def EscrowReserve (users : List ι) (s : EscrowState ι) : Prop :=
  (total users fun u => (s.entries u).amount) ≤ s.vault ∧ ∀ u, (s.entries u).amount ≤ s.vault
theorem escrowTrace_noninterference {as s t} (h : EscrowTrace as s t)
    (u : ι) (hu : some u ∉ as) : t.entries u = s.entries u := by
  induction h with
  | nil => rfl
  | @cons a as s m t step tail ih =>
    have hf : m.entries u = s.entries u := by
      cases step
      all_goals simp_all [put, eq_comm]
    exact (ih (fun hm => hu (List.mem_cons_of_mem _ hm))).trans hf
theorem escrowTrace_full_reserve {users : List ι} (hn : users.Nodup) {as s t}
    (h : EscrowTrace as s t) (ha : ∀ u, some u ∈ as → u ∈ users)
    (hi : EscrowReserve users s) (cover : ∀ u, u ∉ users → (s.entries u).amount = 0) :
    EscrowReserve users t := by
  have ht : (total users fun u => (t.entries u).amount) ≤ t.vault := by
    have hs := hi.1
    clear hi cover
    induction h with
    | nil => exact hs
    | @cons a as s m t step trace ih =>
      apply ih (fun u hu => ha u (List.mem_cons_of_mem _ hu))
      cases step with
      | otherOp => exact hs
      | lock s u amt | vote s u amt | unlock s u amt _ =>
        have hu := ha u List.mem_cons_self
        have hb := total_le users (fun u => (s.entries u).amount) hu
        simp only [put_map, total_put_eq users hn _ u _ hu]
        omega
  refine ⟨ht, fun u => ?_⟩
  by_cases hu : u ∈ users
  · exact Nat.le_trans (total_le users (fun u => (t.entries u).amount) hu) ht
  · rw [escrowTrace_noninterference h u (fun hm => hu (ha u hm)), cover u hu]
    exact Nat.zero_le _
inductive VoteBound (u : ι) (maxEnd : Nat) : ∀ {a s t}, EscrowStep (ι := ι) a s t → Prop where
  | lock (s v amt) : VoteBound u maxEnd (.lock s v amt)
  | vote (s v e) (he : v = u → e ≤ maxEnd) : VoteBound u maxEnd (.vote s v e)
  | unlock (s v now ht) : VoteBound u maxEnd (.unlock s v now ht)
  | otherOp (s) : VoteBound u maxEnd (.otherOp s)
inductive BoundedVotes (u : ι) (maxEnd : Nat) : ∀ {as s t}, EscrowTrace (ι := ι) as s t → Prop where
  | nil (s) : BoundedVotes u maxEnd (.nil s)
  | cons {a as s m t} {step : EscrowStep a s m} {tail : EscrowTrace as m t} :
      VoteBound u maxEnd step → BoundedVotes u maxEnd tail → BoundedVotes u maxEnd (.cons step tail)
theorem escrowTrace_voluntary_vote_bound {as s t} {h : EscrowTrace as s t} (u : ι) (maxEnd : Nat)
    (hv : BoundedVotes u maxEnd h) : (t.entries u).unlockSlot ≤ max (s.entries u).unlockSlot maxEnd := by
  induction hv with
  | nil => exact Nat.le_max_left _ _
  | @cons a as s m t step tail bound _ ih =>
    have hs : (m.entries u).unlockSlot ≤ max (s.entries u).unlockSlot maxEnd := by
      cases bound
      all_goals try simp only [put]
      all_goals try split
      all_goals simp_all [Nat.max_le, Nat.le_max_left, eq_comm]
      all_goals omega
    exact Nat.le_trans ih (Nat.max_le.mpr ⟨hs, Nat.le_max_right _ _⟩)
def unlocked (s : EscrowState ι) (u : ι) : EscrowState ι :=
  ⟨s.vault - (s.entries u).amount, put s.entries u { (s.entries u) with amount := 0 }⟩
theorem escrowTrace_redeem_all {as s t} (h : EscrowTrace as s t) (u : ι) (nowSlot : Nat)
    (ht : (t.entries u).unlockSlot ≤ nowSlot) :
    EscrowTrace (as ++ [some u]) s (unlocked t u) ∧ ((unlocked t u).entries u).amount = 0 ∧
      (unlocked t u).vault = t.vault - (t.entries u).amount ∧
      ∀ v, v ≠ u → (unlocked t u).entries v = t.entries v := by
  have he : EscrowTrace (as ++ [some u]) s (unlocked t u) := by
    induction h with
    | nil => exact .cons (.unlock _ u nowSlot ht) (.nil _)
    | cons step _ ih => exact .cons step (ih ht)
  exact ⟨he, by simp [unlocked, put], rfl, fun v hv => by simp [unlocked, put, hv]⟩
end LeanSVM.Verify.ReceiptPoolTrace
