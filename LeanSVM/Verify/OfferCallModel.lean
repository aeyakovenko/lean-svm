import LeanSVM.Verify.OfferCallSetup

/-!
# The checks before the call, in the order in which `main` makes them (`lean-svm#188`)

`before_ok_iff`: `before` succeeds with `b` exactly if the checks before the loop (`preEval`), the fold of `askStep`
and the two counts (`askAll`) do.
-/
set_option autoImplicit false
namespace LeanSVM.Verify.OfferCall.Join
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.PassedWalk (Table)
open LeanSVM.Verify.OfferCall.OfferCall LeanSVM.Verify.OfferCall.Rep

variable {n : Nat} {len : UInt64} {la lr lm ll : Nat} {α M P L A γ σ o ρ τ φ π μ κ : Type}
  (h : OfferCall n len la lr lm ll α M P L A γ σ o ρ τ φ π μ κ)

/-! ## Folds and maps that succeed -/

theorem bind_ok {β β' : Type} {m : Except UInt64 β} {f : β → Except UInt64 β'} {b' : β'} :
    (m >>= f) = .ok b' ↔ ∃ b, m = .ok b ∧ f b = .ok b' := by
  cases m with
  | error e => exact ⟨fun bad => (nomatch bad), fun ⟨_, bad, _⟩ => (nomatch bad)⟩
  | ok b => exact ⟨fun good => ⟨b, rfl, good⟩, fun ⟨_, same, good⟩ => by
      cases same
      exact good⟩

/-- An `if .. then .error ..` statement in front of `k`. -/
theorem guard_ok {β : Type} {bad : Prop} [Decidable bad] {e : UInt64} {k : Except UInt64 β} {b : β} :
    (if bad then ((.error e : Except UInt64 Unit) >>= fun _ => k) else k) = .ok b ↔ ¬ bad ∧ k = .ok b := by
  by_cases yes : bad
  · rw [ite_eq_left yes]
    exact ⟨fun no => (nomatch no), fun no => absurd yes no.1⟩
  · rw [ite_eq_right yes]
    exact ⟨fun good => ⟨yes, good⟩, And.right⟩

theorem then_ok {β : Type} {m : Except UInt64 Unit} {k : Except UInt64 β} {b : β} :
    (m >>= fun _ => k) = .ok b ↔ m = .ok () ∧ k = .ok b :=
  bind_ok.trans ⟨fun ⟨_, first, rest⟩ => ⟨first, rest⟩, fun ⟨first, rest⟩ => ⟨(), first, rest⟩⟩

/-- An `if .. then m` statement in front of `k`. -/
theorem when_ok {β : Type} {all : Bool} {m : Except UInt64 Unit} {k : Except UInt64 β} {b : β} :
    (if all = true then (m >>= fun _ => k) else k) = .ok b ↔ (all = true → m = .ok ()) ∧ k = .ok b := by
  cases all with
  | false => exact ⟨fun good => ⟨fun no => (nomatch no), good⟩, And.right⟩
  | true => exact then_ok.trans ⟨fun ⟨first, rest⟩ => ⟨fun _ => first, rest⟩, fun ⟨first, rest⟩ => ⟨first rfl, rest⟩⟩

theorem forM_ok {β : Type} (f : β → Except UInt64 Unit) : ∀ l : List β,
    l.forM f = .ok () ↔ ∀ e ∈ l, f e = .ok ()
  | [] => ⟨fun _ _ m => (nomatch m), fun _ => rfl⟩
  | e :: l => by
    change (f e >>= fun _ => l.forM f) = _ ↔ _
    rw [bind_ok]
    constructor
    · rintro ⟨⟨⟩, first, rest⟩ x m
      rcases List.mem_cons.mp m with rfl | m
      · exact first
      · exact (forM_ok f l).mp rest x m
    · exact fun all => ⟨(), all e List.mem_cons_self, (forM_ok f l).mpr fun x m => all x (List.mem_cons_of_mem _ m)⟩

/-- Whether a lookup found something. -/
def isFound : Except UInt64 (Option Nat) → Bool
  | .ok (some _) => true
  | _ => false

theorem mapM_found {β : Type} (f : β → Except UInt64 (Option Nat)) : ∀ l : List β, (∀ e ∈ l, ∃ r, f e = .ok r) →
    ∃ rs, l.mapM f = .ok rs ∧ rs.countP Option.isSome = l.countP fun e => isFound (f e)
  | [], _ => ⟨[], rfl, rfl⟩
  | e :: l, all => by
    obtain ⟨r, first⟩ := all e List.mem_cons_self
    obtain ⟨rs, rest, same⟩ := mapM_found f l fun x m => all x (List.mem_cons_of_mem _ m)
    refine ⟨r :: rs, ?_, ?_⟩
    · rw [List.mapM_cons, first, rest]
      rfl
    · rw [List.countP_cons, List.countP_cons, same, first]
      cases r with
      | none => rfl
      | some _ => rfl

/-! ## One market -/

/-- The market has a record in the table. -/
def recorded (x : Query.Inputs (Fin n)) (t : Table n) (e : TrailEntry) : Bool :=
  isFound (h.find t (x.acct t.acc).data (h.idOf e) e.key)

/-- The used records of the table. -/
def usedIn (x : Query.Inputs (Fin n)) (t : Table n) : Nat :=
  (List.range t.count.toNat).countP (inUse t (x.acct t.acc).data)

theorem askOne_ok {x : Query.Inputs (Fin n)} {a a' : Asked α σ} {e : TrailEntry} {i : Nat}
    (ran : h.askOne x a (e, i) = .ok a') :
    (∃ r, h.find h.reads.taker (x.acct h.reads.taker.acc).data (h.idOf e) e.key = .ok r) ∧
      (∃ r, h.find h.reads.maker (x.acct h.reads.maker.acc).data (h.idOf e) e.key = .ok r) ∧
      a.offers.length ≤ a'.offers.length := by
  unfold OfferCall.askOne at ran
  obtain ⟨r, found, ran⟩ := bind_ok.mp ran
  obtain ⟨q, foundM, ran⟩ := bind_ok.mp ran
  obtain ⟨s, -, ran⟩ := bind_ok.mp ran
  refine ⟨⟨r, found⟩, ⟨q, foundM⟩, ?_⟩
  split at ran
  · obtain ⟨w, -, ran⟩ := bind_ok.mp ran
    cases ran
    exact (List.length_append ▸ Nat.le_add_right _ _)
  · cases ran
    exact Nat.le_refl _

section
variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  (C : Ctx n c ms sg ix pid)

/-- `askStep`, check by check. -/
theorem askStep_ok {a a' : Ask α σ} {e : TrailEntry} {i : Nat} : askStep h C a (e, i) = .ok a' ↔
    h.admit C.x e = .ok () ∧ a.lastId.toNat < (h.idOf e).toNat ∧ ∃ b, h.askOne C.x a.asked (e, i) = .ok b ∧
      b.offers.length ≤ maxOffers ∧
      a' = ⟨b, h.idOf e, a.foundT + (if recorded h C.x h.reads.taker e then 1 else 0),
        a.foundM + (if recorded h C.x h.reads.maker e then 1 else 0)⟩ := by
  have counts : ∀ b : Asked α σ, (⟨b, h.idOf e, a.foundT + (match h.find h.reads.taker
        (C.x.acct h.reads.taker.acc).data (h.idOf e) e.key with | .ok (some _) => 1 | _ => 0),
      a.foundM + (match h.find h.reads.maker (C.x.acct h.reads.maker.acc).data (h.idOf e) e.key with
        | .ok (some _) => 1
        | _ => 0)⟩ : Ask α σ) =
      ⟨b, h.idOf e, a.foundT + (if recorded h C.x h.reads.taker e then 1 else 0),
        a.foundM + (if recorded h C.x h.reads.maker e then 1 else 0)⟩ := fun b => by
    have one : ∀ r : Except UInt64 (Option Nat), (match r with | .ok (some _) => 1 | _ => 0) =
        if isFound r then 1 else 0 := fun r => by
      rcases r with _ | _ | _
      all_goals rfl
    exact (Ask.mk.injEq ..).mpr ⟨rfl, rfl, congrArg (a.foundT + ·) (one _), congrArg (a.foundM + ·) (one _)⟩
  unfold askStep
  rw [bind_ok]
  constructor
  · rintro ⟨⟨⟩, admitted, ran⟩
    dsimp only at ran
    by_cases rises : a.lastId.toNat < (h.idOf e).toNat
    case neg =>
      simp only [rises, decide_false, Bool.not_false, ↓reduceIte] at ran
      cases ran
    simp only [rises, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ran
    obtain ⟨b, one, ran⟩ := bind_ok.mp ran
    by_cases many : maxOffers < b.offers.length
    · simp only [many, ↓reduceIte] at ran
      cases ran
    simp only [many, ↓reduceIte] at ran
    refine ⟨admitted, rises, b, one, Nat.le_of_not_lt many, ?_⟩
    injection ran with same
    exact same.symm.trans (counts b)
  · rintro ⟨admitted, rises, b, one, few, rfl⟩
    refine ⟨(), admitted, ?_⟩
    simp only [rises, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine bind_ok.mpr ⟨b, one, ?_⟩
    simp only [Nat.not_lt.mpr few, ↓reduceIte]
    exact congrArg Except.ok (counts b)

/-! ## All markets -/

/-- What a successful first pass has checked and counted. -/
theorem fold_ok : ∀ (l : List TrailEntry) (k : Nat) (a a' : Ask α σ),
    (l.zipIdx k).foldlM (askStep h C) a = .ok a' →
    (∀ e ∈ l, h.admit C.x e = .ok ()) ∧ (∀ e ∈ l, a.lastId.toNat < (h.idOf e).toNat) ∧
      (l.map h.idOf).Pairwise (fun u v : UInt64 => u.toNat < v.toNat) ∧
      (l.zipIdx k).foldlM (h.askOne C.x) a.asked = .ok a'.asked ∧
      (a.asked.offers.length ≤ maxOffers → a'.asked.offers.length ≤ maxOffers) ∧
      a'.foundT = a.foundT + l.countP (recorded h C.x h.reads.taker) ∧
      a'.foundM = a.foundM + l.countP (recorded h C.x h.reads.maker)
  | [], _, _, _, ran => by
    cases ran
    exact ⟨fun _ m => (nomatch m), fun _ m => (nomatch m), .nil, rfl, id, rfl, rfl⟩
  | e :: l, k, a, a', ran => by
    rw [List.zipIdx_cons, List.foldlM_cons] at ran
    obtain ⟨m, first, rest⟩ := bind_ok.mp ran
    obtain ⟨admitted, rises, b, one, few, rfl⟩ := (askStep_ok h C).mp first
    obtain ⟨admits, above, sorted, asks, most, ts, mks⟩ := fold_ok l (k + 1) _ a' rest
    refine ⟨fun x at_ => ?_, fun x at_ => ?_, ?_, ?_, fun _ => most few, ?_, ?_⟩
    · rcases List.mem_cons.mp at_ with rfl | at_
      · exact admitted
      · exact admits x at_
    · rcases List.mem_cons.mp at_ with rfl | at_
      · exact rises
      · exact Nat.lt_trans rises (above x at_)
    · rw [List.map_cons, List.pairwise_cons]
      refine ⟨fun u at_ => ?_, sorted⟩
      obtain ⟨x, mem, rfl⟩ := List.mem_map.mp at_
      exact above x mem
    · rw [List.zipIdx_cons, List.foldlM_cons, one]
      exact asks
    · rw [ts, List.countP_cons]
      dsimp only
      omega
    · rw [mks, List.countP_cons]
      dsimp only
      omega

theorem askFold_grows (x : Query.Inputs (Fin n)) : ∀ (l : List (TrailEntry × Nat)) (a a' : Asked α σ),
    l.foldlM (h.askOne x) a = .ok a' → a.offers.length ≤ a'.offers.length
  | [], _, _, ran => by
    cases ran
    exact Nat.le_refl _
  | p :: l, a, a', ran => by
    rw [List.foldlM_cons] at ran
    obtain ⟨m, first, rest⟩ := bind_ok.mp ran
    exact Nat.le_trans (askOne_ok h first).2.2 (askFold_grows x l m a' rest)

/-- And if all that holds, the pass succeeds. -/
theorem fold_of_ok : ∀ (l : List TrailEntry) (k : Nat) (a : Ask α σ) (b : Asked α σ),
    (∀ e ∈ l, h.admit C.x e = .ok ()) → (∀ e ∈ l, a.lastId.toNat < (h.idOf e).toNat) →
    (l.map h.idOf).Pairwise (fun u v : UInt64 => u.toNat < v.toNat) →
    (l.zipIdx k).foldlM (h.askOne C.x) a.asked = .ok b → b.offers.length ≤ maxOffers →
    ∃ a', (l.zipIdx k).foldlM (askStep h C) a = .ok a' ∧ a'.asked = b
  | [], _, a, _, _, _, _, ran, _ => by
    cases ran
    exact ⟨a, rfl, rfl⟩
  | e :: l, k, a, b, admits, above, sorted, ran, few => by
    rw [List.zipIdx_cons, List.foldlM_cons] at ran
    obtain ⟨m, one, rest⟩ := bind_ok.mp ran
    rw [List.map_cons, List.pairwise_cons] at sorted
    have first := (askStep_ok h C (a := a) (e := e) (i := k)).mpr ⟨admits e List.mem_cons_self,
      above e List.mem_cons_self, m, one, Nat.le_trans (askFold_grows h C.x _ m b rest) few, rfl⟩
    obtain ⟨a', done, same⟩ := fold_of_ok l (k + 1)
      ⟨m, h.idOf e, a.foundT + (if recorded h C.x h.reads.taker e then 1 else 0),
        a.foundM + (if recorded h C.x h.reads.maker e then 1 else 0)⟩ b
        (fun x at_ => admits x (List.mem_cons_of_mem _ at_))
      (fun x at_ => sorted.1 _ (List.mem_map_of_mem at_)) sorted.2 rest few
    refine ⟨a', ?_, same⟩
    rw [List.zipIdx_cons, List.foldlM_cons]
    exact bind_ok.mpr ⟨_, first, done⟩

theorem askFold_finds (x : Query.Inputs (Fin n)) : ∀ (l : List TrailEntry) (k : Nat) (a a' : Asked α σ),
    (l.zipIdx k).foldlM (h.askOne x) a = .ok a' → ∀ e ∈ l,
      (∃ r, h.find h.reads.taker (x.acct h.reads.taker.acc).data (h.idOf e) e.key = .ok r) ∧
        ∃ r, h.find h.reads.maker (x.acct h.reads.maker.acc).data (h.idOf e) e.key = .ok r
  | [], _, _, _, _, _, at_ => nomatch at_
  | f :: l, k, a, a', ran, e, at_ => by
    rw [List.zipIdx_cons, List.foldlM_cons] at ran
    obtain ⟨m, one, rest⟩ := bind_ok.mp ran
    rcases List.mem_cons.mp at_ with rfl | at_
    · exact ⟨(askOne_ok h one).1, (askOne_ok h one).2.1⟩
    · exact askFold_finds x l (k + 1) m a' rest e at_

/-- If every lookup succeeds, `covered` compares two counts. -/
theorem covered_ok {x : Query.Inputs (Fin n)} {t : Table n}
    (finds : ∀ e ∈ x.rest, ∃ r, h.find t (x.acct t.acc).data (h.idOf e) e.key = .ok r) :
    h.covered x t = .ok () ↔ x.rest.countP (recorded h x t) = usedIn x t := by
  obtain ⟨rs, all, same⟩ := mapM_found _ x.rest finds
  unfold OfferCall.covered
  dsimp only
  rw [all]
  change (if (rs.countP Option.isSome != usedIn x t) = true then _ else _) = _ ↔ _
  rw [same]
  change (if (x.rest.countP (recorded h x t) != usedIn x t) = true then _ else _) = _ ↔ _
  by_cases eq : x.rest.countP (recorded h x t) = usedIn x t
  · simp only [eq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun _ => trivial, fun _ => rfl⟩
  · simp only [bne_iff_ne, ne_eq, eq, not_false_eq_true, ↓reduceIte]
    exact ⟨fun bad => (nomatch bad), fun bad => bad.elim⟩

/-- The ask loop and the two counts after it. -/
def askAll (a : α) (slot : UInt64) : Except UInt64 (Ask α σ) := do
  let st ← C.x.rest.zipIdx.foldlM (askStep h C) ⟨⟨a, [], h.asks.start a slot⟩, 0, 0, 0⟩
  if h.reads.takerAll && usedIn C.x h.reads.taker != st.foundT then .error h.reads.err
  if h.reads.makerAll && usedIn C.x h.reads.maker != st.foundM then .error h.reads.err
  return st

theorem askAll_ok {a : α} {slot : UInt64} {st : Ask α σ} : askAll h C a slot = .ok st ↔
    C.x.rest.zipIdx.foldlM (askStep h C) ⟨⟨a, [], h.asks.start a slot⟩, 0, 0, 0⟩ = .ok st ∧
      (h.reads.takerAll = true → st.foundT = usedIn C.x h.reads.taker) ∧
      (h.reads.makerAll = true → st.foundM = usedIn C.x h.reads.maker) := by
  unfold askAll
  rw [bind_ok]
  have one : ∀ (all : Bool) (u v : Nat), ((all && u != v) = true) ↔ ¬ (all = true → v = u) := fun all u v => by
    cases all with
    | false => simp
    | true =>
      simp only [Bool.true_and, bne_iff_ne, ne_eq, forall_const]
      exact ⟨fun ne eq => ne eq.symm, fun ne eq => ne eq.symm⟩
  constructor
  · rintro ⟨s, fold, ran⟩
    by_cases t : (h.reads.takerAll && usedIn C.x h.reads.taker != s.foundT) = true
    · simp only [t, ↓reduceIte] at ran
      cases ran
    by_cases m : (h.reads.makerAll && usedIn C.x h.reads.maker != s.foundM) = true
    · simp only [t, m, ↓reduceIte] at ran
      cases ran
    simp only [t, m] at ran
    cases ran
    exact ⟨fold, Decidable.not_not.mp (mt (one _ _ _).mpr t), Decidable.not_not.mp (mt (one _ _ _).mpr m)⟩
  · rintro ⟨fold, t, m⟩
    refine ⟨st, fold, ?_⟩
    simp only [mt (one _ _ _).mp (not_not_intro t), mt (one _ _ _).mp (not_not_intro m)]
    rfl

/-- `before`, check by check. -/
theorem before_iff (x : Query.Inputs (Fin n)) (slot : UInt64) (b : Asked α σ) : h.before x slot = .ok b ↔
    ∃ a, preEval h x = .ok a ∧ (∀ e ∈ x.rest, h.admit x e = .ok ()) ∧
      ((x.rest.map h.idOf).all (· != 0) = true ∧
        (x.rest.map h.idOf).Pairwise fun u v : UInt64 => u.toNat < v.toNat) ∧
      (h.reads.takerAll = true → h.covered x h.reads.taker = .ok ()) ∧
      (h.reads.makerAll = true → h.covered x h.reads.maker = .ok ()) ∧
      x.rest.zipIdx.foldlM (h.askOne x) ⟨a, [], h.asks.start a slot⟩ = .ok b ∧ b.offers.length ≤ maxOffers := by
  unfold OfferCall.before preEval
  by_cases many : h.reads.max < x.rest.length
  · simp only [many, ↓reduceIte]
    exact ⟨fun bad => (nomatch bad), fun ⟨_, bad, _⟩ => (nomatch bad)⟩
  by_cases short : x.ix.size < h.reads.legFirst + x.rest.length * ll
  · simp only [many, short, ↓reduceIte]
    exact ⟨fun bad => (nomatch bad), fun ⟨_, bad, _⟩ => (nomatch bad)⟩
  simp only [many, short, ↓reduceIte]
  change (_ >>= _) = _ ↔ _
  rw [bind_ok]
  refine exists_congr fun a => and_congr_right fun _ => ?_
  refine then_ok.trans (and_congr (forM_ok _ _) (guard_ok.trans (and_congr ?_ (when_ok.trans (and_congr Iff.rfl
    (when_ok.trans (and_congr Iff.rfl (bind_ok.trans ?_))))))))
  · rw [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_iff]
  · constructor
    · rintro ⟨b', fold, ran⟩
      obtain ⟨few, same⟩ := guard_ok.mp ran
      cases same
      exact ⟨fold, Nat.le_of_not_lt few⟩
    · exact fun ⟨fold, few⟩ => ⟨b, fold, guard_ok.mpr ⟨Nat.not_lt.mpr few, rfl⟩⟩

theorem before_ok_iff (slot : UInt64) (b : Asked α σ) : h.before C.x slot = .ok b ↔
    ∃ a st, preEval h C.x = .ok a ∧ askAll h C a slot = .ok st ∧ st.asked = b := by
  rw [before_iff]
  constructor
  · rintro ⟨a, pre, admits, ⟨nonzero, sorted⟩, t, m, fold, few⟩
    have finds := askFold_finds h C.x _ 0 _ _ fold
    obtain ⟨st, done, same⟩ := fold_of_ok h C C.x.rest 0 ⟨⟨a, [], h.asks.start a slot⟩, 0, 0, 0⟩ b admits
      (fun e at_ => by
        have ne := List.all_eq_true.mp nonzero _ (List.mem_map_of_mem at_)
        rw [bne_iff_ne] at ne
        exact Nat.pos_of_ne_zero fun zero => ne (UInt64.toNat_inj.mp zero)) sorted fold few
    obtain ⟨-, -, -, -, -, ts, mks⟩ := fold_ok h C _ _ _ _ done
    rw [Nat.zero_add] at ts mks
    refine ⟨a, st, pre, (askAll_ok h C).mpr ⟨done, fun all => ?_, fun all => ?_⟩, same⟩
    · exact ts.trans ((covered_ok h fun e at_ => (finds e at_).1).mp (t all))
    · exact mks.trans ((covered_ok h fun e at_ => (finds e at_).2).mp (m all))
  · rintro ⟨a, st, pre, all, rfl⟩
    obtain ⟨done, t, m⟩ := (askAll_ok h C).mp all
    obtain ⟨admits, above, sorted, fold, few, ts, mks⟩ := fold_ok h C _ _ _ _ done
    have finds := askFold_finds h C.x _ 0 _ _ fold
    rw [Nat.zero_add] at ts mks
    refine ⟨a, pre, admits, ⟨List.all_eq_true.mpr fun u at_ => ?_, sorted⟩, fun all => ?_, fun all => ?_, fold,
      few (Nat.zero_le _)⟩
    · obtain ⟨e, mem, rfl⟩ := List.mem_map.mp at_
      have pos := above e mem
      rw [bne_iff_ne]
      intro zero
      rw [zero] at pos
      exact absurd pos (Nat.lt_irrefl _)
    · exact (covered_ok h fun e at_ => (finds e at_).1).mpr (ts.symm.trans (t all))
    · exact (covered_ok h fun e at_ => (finds e at_).2).mpr (mks.symm.trans (m all))

end
end LeanSVM.Verify.OfferCall.Join
