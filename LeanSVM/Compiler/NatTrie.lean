/-
  LeanSVM.Compiler.NatTrie
  A binary trie on `Nat` keys for the tables of certificates.
-/

set_option autoImplicit false

namespace LeanSVM.Compiler.OptimizeProofs

/-- A binary trie on `Nat` keys. A certificate writes it as a literal, so the kernel finds a value
    by its number without walking a list. -/
inductive NatTrie (α : Type) where
  | leaf
  | node (here : Option α) (even odd : NatTrie α)
  deriving Repr, Inhabited

namespace NatTrie
variable {α : Type}

def get : NatTrie α → Nat → Option α
  | .leaf, _ => none
  | .node h e o, k => if k == 0 then h else if k % 2 == 0 then get e (k / 2) else get o (k / 2)

/-- `p key value` for every value of the trie, whose keys are `k + scale * i`. -/
def all (p : Nat → α → Bool) : NatTrie α → Nat → Nat → Bool
  | .leaf, _, _ => true
  | .node h e o, k, scale =>
    (match h with | some x => p k x | none => true) && all p e k (2 * scale) && all p o (k + scale) (2 * scale)

/-- Producer only. -/
def insert (x : α) : Nat → Nat → NatTrie α → NatTrie α
  | 0, _, t => t
  | fuel + 1, k, t =>
    let (h, e, o) := match t with | .leaf => (none, .leaf, .leaf) | .node h e o => (h, e, o)
    if k == 0 then .node (some x) e o
    else if k % 2 == 0 then .node h (insert x fuel (k / 2) e) o
    else .node h e (insert x fuel (k / 2) o)

theorem all_get {p : Nat → α → Bool} (t : NatTrie α) (k scale i : Nat) (x : α)
    (hAll : all p t k scale = true) (hGet : t.get i = some x) : p (k + scale * i) x = true := by
  induction t generalizing k scale i with
  | leaf => cases hGet
  | node h e o ihe iho =>
    unfold all at hAll
    simp only [Bool.and_eq_true] at hAll
    unfold get at hGet
    by_cases h0 : i = 0
    · subst h0
      simp only [BEq.rfl, ↓reduceIte] at hGet
      subst hGet
      simpa using hAll.1.1
    · by_cases h2 : i % 2 = 0
      · simp only [beq_iff_eq, h0, h2, ↓reduceIte] at hGet
        have := ihe k (2 * scale) (i / 2) hAll.1.2 hGet
        have he : 2 * scale * (i / 2) = scale * i := by
          rw [Nat.mul_comm 2 scale, Nat.mul_assoc]; congr 1; omega
        rwa [he] at this
      · simp only [beq_iff_eq, h0, h2, ↓reduceIte] at hGet
        have := iho (k + scale) (2 * scale) (i / 2) hAll.2 hGet
        have he : k + scale + 2 * scale * (i / 2) = k + scale * i := by
          have h1 : i = 2 * (i / 2) + 1 := by omega
          conv => rhs; rw [h1, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm scale 2]
          omega
        rwa [he] at this

/-- A check of a whole trie from checks of its two halves, so that a certificate splits it into
theorems. -/
theorem all_node {p : Nat → α → Bool} {h : Option α} {e o : NatTrie α} {k scale : Nat}
    (hh : (match h with | some x => p k x | none => true) = true)
    (he : all p e k (2 * scale) = true) (ho : all p o (k + scale) (2 * scale) = true) :
    all p (.node h e o) k scale = true := by
  unfold all
  rw [hh, he, ho]
  rfl

end NatTrie

end LeanSVM.Compiler.OptimizeProofs
