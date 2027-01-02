import Lean

/-!
What the hypotheses of a statement say about the order of words, for `svm_same` (lean-svm#173): a contradiction that
runs through several facts, such as a chain of `≤` through the smaller of two words, is found by reachability. No case is
split and nothing is computed. Everything that is built is checked where it is used.
-/

set_option autoImplicit false

open Lean Meta

namespace LeanSVM.Compiler.Meaning

/-! Order between words: what a hypothesis says as `≤`, and what an `if` that picks the smaller
or the larger of two words says. -/

theorem order_of_eq {a b : UInt64} (h : a = b) : a ≤ b ∧ b ≤ a := h ▸ ⟨UInt64.le_refl a, UInt64.le_refl a⟩
theorem order_of_not_le {a b : UInt64} (h : ¬a ≤ b) : b ≤ a := (UInt64.le_total a b).resolve_left h
theorem order_of_not_lt {a b : UInt64} (h : ¬a < b) : b ≤ a :=
  UInt64.le_iff_toNat_le.mpr (Nat.le_of_not_lt fun k => h (UInt64.lt_iff_toNat_lt.mpr k))
theorem order_of_lt {a b : UInt64} (h : a < b) : a ≤ b :=
  UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp h))
theorem order_not_le_of_lt {a b : UInt64} (h : a < b) : ¬b ≤ a := fun k =>
  Nat.not_le_of_lt (UInt64.lt_iff_toNat_lt.mp h) (UInt64.le_iff_toNat_le.mp k)

theorem order_min {x y v : UInt64} {d : Decidable (x ≤ y)} (h : @ite _ (x ≤ y) d x y = v) : v ≤ x ∧ v ≤ y := by
  subst h
  by_cases c : x ≤ y
  · rw [ite_eq_left c]; exact ⟨UInt64.le_refl _, c⟩
  · rw [ite_eq_right c]; exact ⟨order_of_not_le c, UInt64.le_refl _⟩
theorem order_max {x y v : UInt64} {d : Decidable (x ≤ y)} (h : @ite _ (x ≤ y) d y x = v) : x ≤ v ∧ y ≤ v := by
  subst h
  by_cases c : x ≤ y
  · rw [ite_eq_left c]; exact ⟨c, UInt64.le_refl _⟩
  · rw [ite_eq_right c]; exact ⟨UInt64.le_refl _, order_of_not_le c⟩
theorem order_min_lt {x y v : UInt64} {d : Decidable (x < y)} (h : @ite _ (x < y) d x y = v) : v ≤ x ∧ v ≤ y := by
  subst h
  by_cases c : x < y
  · rw [ite_eq_left c]; exact ⟨UInt64.le_refl _, order_of_lt c⟩
  · rw [ite_eq_right c]; exact ⟨order_of_not_lt c, UInt64.le_refl _⟩
theorem order_max_lt {x y v : UInt64} {d : Decidable (x < y)} (h : @ite _ (x < y) d y x = v) : x ≤ v ∧ y ≤ v := by
  subst h
  by_cases c : x < y
  · rw [ite_eq_left c]; exact ⟨order_of_lt c, UInt64.le_refl _⟩
  · rw [ite_eq_right c]; exact ⟨UInt64.le_refl _, order_of_not_lt c⟩

/-- What the hypotheses say about the order of words: `≤` between two of them, and what has to fail. -/
structure Order where
  /-- From a word, each word that it is at most, with the proof. -/
  above : Std.HashMap Expr (Array (Expr × Expr)) := {}
  below : Std.HashMap Expr (Array Expr) := {}
  /-- `s`, `t` and a proof of `¬t ≤ s`. -/
  lesser : Array (Expr × Expr × Expr) := #[]
  /-- `x`, `y` and a proof of `x ≠ y`. -/
  apart : Array (Expr × Expr × Expr) := #[]

def Order.add (o : Order) (a b proof : Expr) : Order :=
  { o with
    above := o.above.insert a ((o.above.getD a #[]).push (b, proof))
    below := o.below.insert b ((o.below.getD b #[]).push a) }

/-- What the hypothesis `h : t` says, and the words that it puts in order. -/
def Order.read (o : Order) (t h : Expr) : Order × Array Expr :=
  let word (e : Expr) : Bool := e.isConstOf ``UInt64
  let le? (e : Expr) : Option (Expr × Expr) :=
    if e.isAppOfArity ``LE.le 4 && word (e.getArg! 0) then some (e.getArg! 2, e.getArg! 3) else none
  let lt? (e : Expr) : Option (Expr × Expr) :=
    if e.isAppOfArity ``LT.lt 4 && word (e.getArg! 0) then some (e.getArg! 2, e.getArg! 3) else none
  let eq? (e : Expr) : Option (Expr × Expr) :=
    if e.isAppOfArity ``Eq 3 && word (e.getArg! 0) then some (e.getArg! 1, e.getArg! 2) else none
  let pair (o : Order) (a b both : Expr) (p q : Expr) : Order :=
    (o.add a b (mkApp3 (.const ``And.left []) p q both)).add b a (mkApp3 (.const ``And.right []) p q both)
  let le (a b : Expr) : Expr :=
    mkApp4 (.const ``LE.le [.zero]) (mkConst ``UInt64) (mkConst ``instLEUInt64) a b
  match le? t, lt? t, t.not?, eq? t with
  | some (a, b), _, _, _ => (o.add a b h, #[a, b])
  | _, some (a, b), _, _ =>
    let o := o.add a b (mkApp3 (mkConst ``order_of_lt) a b h)
    ({ o with lesser := o.lesser.push (a, b, mkApp3 (mkConst ``order_not_le_of_lt) a b h) }, #[a, b])
  | _, _, some q, _ =>
    if let some (a, b) := le? q then
      let o := o.add b a (mkApp3 (mkConst ``order_of_not_le) a b h)
      ({ o with lesser := o.lesser.push (b, a, h) }, #[a, b])
    else if let some (a, b) := lt? q then (o.add b a (mkApp3 (mkConst ``order_of_not_lt) a b h), #[a, b])
    else if let some (a, b) := eq? q then ({ o with apart := o.apart.push (a, b, h) }, #[a, b])
    else (o, #[])
  | _, _, _, some (l, r) =>
    -- The smaller or the larger of two words, as an `if`.
    let picked (i v eq : Expr) : Option (Order × Array Expr) := do
      guard (i.isAppOfArity ``ite 5)
      let c := i.getArg! 1
      let a := i.getArg! 3
      let b := i.getArg! 4
      let (x, y, strictly) ← (le? c).map (fun (x, y) => (x, y, false)) <|> (lt? c).map fun (x, y) => (x, y, true)
      let lemma (n m : Name) : Expr := mkApp5 (mkConst (if strictly then m else n)) x y v (i.getArg! 2) eq
      if a == x && b == y then
        some ((o.add v x (mkApp3 (.const ``And.left []) (le v x) (le v y) (lemma ``order_min ``order_min_lt))).add v y
          (mkApp3 (.const ``And.right []) (le v x) (le v y) (lemma ``order_min ``order_min_lt)), #[v, x, y])
      else if a == y && b == x then
        some ((o.add x v (mkApp3 (.const ``And.left []) (le x v) (le y v) (lemma ``order_max ``order_max_lt))).add y v
          (mkApp3 (.const ``And.right []) (le x v) (le y v) (lemma ``order_max ``order_max_lt)), #[v, x, y])
      else none
    let symm : Expr := mkApp4 (.const ``Eq.symm [.succ .zero]) (mkConst ``UInt64) l r h
    match picked l r h <|> picked r l symm with
    | some out => out
    | none => (pair o l r (mkApp3 (mkConst ``order_of_eq) l r h) (le l r) (le r l), #[l, r])
  | _, _, _, _ => (o, #[])

/-- A proof of `s ≤ t` by `≤` alone. -/
def Order.path? (o : Order) (s t : Expr) : Option Expr := Id.run do
  if s == t then return some (mkApp (mkConst ``UInt64.le_refl) s)
  -- For each word that is reached, the one it is reached from.
  let mut from' : Std.HashMap Expr (Expr × Expr) := {}
  let mut todo := #[s]
  let mut i := 0
  while i < todo.size do
    let a := todo[i]!
    i := i + 1
    for (b, h) in o.above.getD a #[] do
      if b == s || from'.contains b then continue
      from' := from'.insert b (a, h)
      if b == t then
        let some (first, h) := from'[t]? | return none
        let mut at' := first
        let mut proof := h
        while at' != s do
          let some (before, h) := from'[at']? | return none
          proof := mkApp5 (mkConst ``UInt64.le_trans) before at' t h proof
          at' := before
        return some proof
      todo := todo.push b
  return none

/-- The words that are both at least and at most `a`. -/
def Order.sameAs (o : Order) (a : Expr) : Std.HashSet Expr :=
  let reach (next : Expr → Array Expr) : Std.HashSet Expr := Id.run do
    let mut seen : Std.HashSet Expr := {a}
    let mut todo := #[a]
    let mut i := 0
    while i < todo.size do
      for b in next todo[i]! do
        unless seen.contains b do
          seen := seen.insert b
          todo := todo.push b
      i := i + 1
    return seen
  let up := reach fun x => (o.above.getD x #[]).map (·.1)
  let down := reach fun x => o.below.getD x #[]
  up.fold (init := {}) fun s x => if down.contains x then s.insert x else s

/-- A proof of `False` where the order of words cannot be: `≤` alone leads from `t` back to `s` where `s < t`, or both
ways between two words that are said to differ. With `words`, only a contradiction through one of them is looked for. -/
def Order.wrong? (o : Order) (words : Option (Array Expr)) : MetaM (Option Expr) := do
  let mut order := o
  -- Two numbers that differ are in order.
  let numbers := (order.above.fold (init := (#[] : Array (Expr × Nat))) fun a e _ =>
      match e.nat? with | some k => a.push (e, k) | none => a)
  let numbers := order.below.fold (init := numbers) fun a e _ =>
    if order.above.contains e then a else match e.nat? with | some k => a.push (e, k) | none => a
  let numbers := numbers.qsort (·.2 < ·.2)
  for i in [1:numbers.size] do
    let (a, j) := numbers[i - 1]!
    let (b, k) := numbers[i]!
    unless j < k do continue
    let lt ← mkLt a b
    let h ← mkDecideProof lt
    order := order.add a b (mkApp3 (mkConst ``order_of_lt) a b h)
    order := { order with lesser := order.lesser.push (a, b, mkApp3 (mkConst ``order_not_le_of_lt) a b h) }
  let strict (t s no : Expr) : Option Expr := (order.path? t s).map (mkApp no)
  let differ (x y no : Expr) : Option Expr := do
    let up ← order.path? x y
    let down ← order.path? y x
    some (mkApp no (mkApp4 (mkConst ``UInt64.le_antisymm) x y up down))
  match words with
  | none =>
    for (s, t, no) in order.lesser do
      if let some wrong := strict t s no then return some wrong
    for (x, y, no) in order.apart do
      if let some wrong := differ x y no then return some wrong
  | some words =>
    -- A new contradiction goes through one of the new words, and all of it is the same number as that word.
    let mut seen : Std.HashSet Expr := {}
    for w in words do
      if seen.contains w then continue
      let same := order.sameAs w
      seen := same.fold (init := seen) fun s x => s.insert x
      for (s, t, no) in order.lesser do
        unless same.contains s && same.contains t do continue
        if let some wrong := strict t s no then return some wrong
      for (x, y, no) in order.apart do
        unless same.contains x && same.contains y do continue
        if let some wrong := differ x y no then return some wrong
  return none

/-- The order that the hypotheses here state. -/
def orderHere : MetaM Order := do
  let mut order : Order := {}
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    order := (order.read (← instantiateMVars d.type) d.toExpr).1
  return order

/-- A proof of `False` from the order of words that the hypotheses state. An `if` is read only where it picks the smaller
or the larger of two words. With `new`, the hypothesis that has just come in, only what it can have made contradictory
is looked at, and where it says nothing about order the others are not read. -/
def orderWrong? (new : Option FVarId := none) : MetaM (Option Expr) := do
  let words ← new.mapM fun x => do
    return (({} : Order).read (← instantiateMVars (← x.getType)) (.fvar x)).2
  if words.any (·.isEmpty) then return none
  (← orderHere).wrong? words

end LeanSVM.Compiler.Meaning
