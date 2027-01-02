/-
  LeanSVM.Compiler.AllocTurns (lean-svm#258): what the certificate of `AllocCheck` says about the registers of a run,
  for the loops whose turns it counts.
-/
import LeanSVM.Compiler.AllocCheck
import LeanSVM.Compiler.ProgramCallRefinement

set_option autoImplicit false

namespace LeanSVM.Compiler.AllocBound

open LeanSVM LeanSVM.Compiler
open Proofs LowerProofs ProgramRefinement

/-! ## Words -/

/-- The values of the symbols of a block. -/
abbrev Vals := Sym → UInt64

def Word.eval (v : Vals) : Word → UInt64
  | .const c => c
  | .sym s k => v s + k

def Val.eval (v : Vals) : Val → UInt64
  | .word w => w.eval v
  | .flag op a b => if op.evalU64 (a.eval v) (b.eval v) then 1 else 0

theorem eval_add (v : Vals) (w : Word) (k : UInt64) : (w.add k).eval v = w.eval v + k := by
  cases w with
  | const c => rfl
  | sym s j => exact (UInt64.add_assoc _ _ _).symm

/-- `x` is in the bounds `b`. -/
def In (b : Nat × Nat) (x : UInt64) : Prop := b.1 ≤ x.toNat ∧ x.toNat ≤ b.2

def FactsHold (v : Vals) (facts : Facts) : Prop := ∀ f ∈ facts, In f.2 (f.1.eval v)

theorem in_any (x : UInt64) : In anyWord x := ⟨Nat.zero_le _, by have := x.toNat_lt; simp only [anyWord]; omega⟩

theorem in_shift {b : Nat × Nat} {x : UInt64} (k : UInt64) (h : In b x) : In (shift b k) (x + k) := by
  have hx := x.toNat_lt
  have hk := k.toNat_lt
  obtain ⟨lo, hi⟩ := h
  have sum := UInt64.toNat_add x k
  unfold shift
  split
  · constructor <;> dsimp only <;> omega
  · split
    · constructor <;> dsimp only <;> omega
    · exact in_any _

theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {a : α} {b : β} (h : l.lookup a = some b) :
    (a, b) ∈ l := by
  induction l with
  | nil => cases h
  | cons p l ih =>
    obtain ⟨c, d⟩ := p
    rw [List.lookup_cons] at h
    split at h
    · rename_i eq
      cases h
      rw [eq_of_beq eq]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem bounds_hold {v : Vals} {facts : Facts} (h : FactsHold v facts) (w : Word) : In (facts.bounds w) (w.eval v) := by
  cases w with
  | const c => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | sym s k =>
    unfold Facts.bounds
    dsimp only
    split
    · rename_i b found
      exact h _ (lookup_mem found)
    · split
      · rename_i b found
        have := h _ (lookup_mem found)
        simp only [Word.eval, UInt64.add_zero] at this
        exact in_shift k this
      · exact in_any _

theorem boundsOf_hold {v : Vals} {facts : Facts} (h : FactsHold v facts) {w : Option Word} {x : UInt64}
    (is : ∀ w', w = some w' → w'.eval v = x) : In (boundsOf facts w) x := by
  cases w with
  | none => exact in_any _
  | some w => exact is w rfl ▸ bounds_hold h w

theorem meet_hold {op : CmpOp} {a b : Nat × Nat} {x y : UInt64} (hx : In a x) (hy : In b y)
    (h : op.evalU64 x y = true) : In (meet op a b) x := by
  obtain ⟨xl, xh⟩ := hx
  obtain ⟨yl, yh⟩ := hy
  cases op
  all_goals simp only [CmpOp.evalU64, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, GT.gt, GE.ge, UInt64.lt_iff_toNat_lt,
    UInt64.le_iff_toNat_le] at h
  case eq => subst h; exact ⟨Nat.max_le.mpr ⟨xl, yl⟩, Nat.le_min.mpr ⟨xh, yh⟩⟩
  case ne =>
    unfold meet
    dsimp only
    split
    · rename_i zero
      have : x.toNat ≠ 0 := fun x0 => h (UInt64.toNat_inj.mp (by omega))
      exact ⟨Nat.max_le.mpr ⟨xl, by omega⟩, xh⟩
    · exact ⟨xl, xh⟩
  case ult => exact ⟨xl, Nat.le_min.mpr ⟨xh, by omega⟩⟩
  case ule => exact ⟨xl, Nat.le_min.mpr ⟨xh, by omega⟩⟩
  case ugt => exact ⟨Nat.max_le.mpr ⟨xl, by omega⟩, xh⟩
  case uge => exact ⟨Nat.max_le.mpr ⟨xl, by omega⟩, xh⟩
  all_goals exact ⟨xl, xh⟩

theorem learn_hold {v : Vals} {facts : Facts} (h : FactsHold v facts) {g : Option (CmpOp × Word × Word)}
    (true_ : ∀ op a b, g = some (op, a, b) → op.evalU64 (a.eval v) (b.eval v) = true) :
    FactsHold v (facts.learn g) := by
  cases g with
  | none => exact h
  | some g =>
    obtain ⟨op, a, b⟩ := g
    have holds := true_ op a b rfl
    intro f mem
    simp only [Facts.learn, List.mem_cons] at mem
    rcases mem with rfl | rfl | mem
    · exact meet_hold (bounds_hold h a) (bounds_hold h b) holds
    · exact meet_hold (bounds_hold h b) (bounds_hold h a) ((CmpOp.flip_sound op _ _).trans holds)
    · exact h f mem

/-! ## The registers in a block -/

/-- The registers `ρ` are what `k` says. -/
structure Holds (v : Vals) (k : Known) (ρ : VReg → UInt64) : Prop where
  facts : FactsHold v k.facts
  regs : ∀ r, (k.regs.get r).eval v = ρ r

/-- A word that no later statement makes. -/
def Word.before (n : Nat) : Word → Prop
  | .sym (.made i) _ => i < n
  | _ => True

def Val.before (n : Nat) : Val → Prop
  | .word w => w.before n
  | .flag _ a b => a.before n ∧ b.before n

/-- What is known does not name what has not been written. -/
def Made (k : Known) : Prop :=
  (∀ p ∈ k.regs, p.2.before k.regs.length) ∧ ∀ f ∈ k.facts, f.1.before k.regs.length

theorem eval_before {v v' : Vals} {n : Nat} (same : ∀ s, (∀ i, s = .made i → i < n) → v' s = v s) {w : Word}
    (h : w.before n) : w.eval v' = w.eval v := by
  cases w with
  | const c => rfl
  | sym s k =>
    simp only [Word.eval]
    rw [same s]
    intro i eq
    subst eq
    exact h

theorem Word.before.mono {n m : Nat} {w : Word} (h : w.before n) (le : n ≤ m) : w.before m := by
  cases w with
  | const c => trivial
  | sym s k =>
    cases s with
    | head r => trivial
    | made i => exact Nat.lt_of_lt_of_le h le

theorem Val.before.mono {n m : Nat} {w : Val} (h : w.before n) (le : n ≤ m) : w.before m := by
  cases w with
  | word w => exact Word.before.mono h le
  | flag op a b => exact ⟨Word.before.mono h.1 le, Word.before.mono h.2 le⟩

theorem get_before {regs : Regs} {n : Nat} (h : ∀ p ∈ regs, p.2.before n) (r : VReg) : (regs.get r).before n := by
  induction regs with
  | nil => trivial
  | cons p regs ih =>
    obtain ⟨d, x⟩ := p
    unfold Regs.get
    split
    · exact h _ List.mem_cons_self
    · exact ih fun q mem => h q (List.mem_cons_of_mem _ mem)

theorem eval_val_before {v v' : Vals} {n : Nat} (same : ∀ s, (∀ i, s = .made i → i < n) → v' s = v s) {w : Val}
    (h : w.before n) : w.eval v' = w.eval v := by
  cases w with
  | word w => exact eval_before same h
  | flag op a b => simp only [Val.eval, eval_before same h.1, eval_before same h.2]

/-- The register file with one register written. -/
def put (ρ : VReg → UInt64) (d : VReg) (x : UInt64) : VReg → UInt64 := fun r => if r = d then x else ρ r

theorem make_holds {v : Vals} {k : Known} {ρ : VReg → UInt64} (h : Holds v k ρ) (made : Made k) (most : Option Nat)
    (d : VReg) (x : UInt64) (small : ∀ n, most = some n → x.toNat ≤ n) :
    ∃ v', Holds v' (k.make most d) (put ρ d x) ∧ Made (k.make most d) ∧ ∀ r, v' (.head r) = v (.head r) := by
  let v' : Vals := fun s => if s = .made k.regs.length then x else v s
  have same : ∀ s, (∀ i, s = .made i → i < k.regs.length) → v' s = v s := by
    intro s lt
    refine if_neg fun eq => ?_
    exact absurd (lt _ eq) (Nat.lt_irrefl _)
  have new : Word.eval v' (.sym (.made k.regs.length) 0) = x := by
    show v' _ + 0 = x
    rw [UInt64.add_zero]
    exact if_pos rfl
  have facts : FactsHold v' k.facts := fun f mem => by
    rw [eval_before same (made.2 f mem)]
    exact h.facts f mem
  refine ⟨v', ⟨?_, ?_⟩, ⟨?_, ?_⟩, fun r => same _ fun i eq => nomatch eq⟩
  · unfold Known.make
    cases most with
    | none => exact facts
    | some n =>
      intro f mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact new.symm ▸ ⟨Nat.zero_le _, small n rfl⟩
      · exact facts f mem
  · intro r
    show (Regs.get ((d, .word _) :: k.regs) r).eval v' = _
    unfold Regs.get put
    by_cases eq : r = d
    · rw [if_pos eq.symm, if_pos eq]
      exact new
    · rw [if_neg (Ne.symm eq), if_neg eq, eval_val_before same (get_before made.1 r)]
      exact h.regs r
  · intro p mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact Nat.lt_succ_self _
    · exact Val.before.mono (made.1 p mem) (Nat.le_succ _)
  · show ∀ f ∈ (k.make most d).facts, f.1.before (k.regs.length + 1)
    unfold Known.make
    cases most with
    | none => exact fun f mem => Word.before.mono (made.2 f mem) (Nat.le_succ _)
    | some n =>
      intro f mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact Nat.lt_succ_self _
      · exact Word.before.mono (made.2 f mem) (Nat.le_succ _)

theorem makes_hold (most : Option Nat) (ρ' : VReg → UInt64) :
    ∀ (ds : List VReg) {v : Vals} {k : Known} {ρ : VReg → UInt64}, Holds v k ρ → Made k →
      (∀ n, most = some n → ∀ d ∈ ds, (ρ' d).toNat ≤ n) →
      ∃ v', Holds v' (ds.foldl (Known.make · most) k) (fun r => if r ∈ ds then ρ' r else ρ r) ∧
        Made (ds.foldl (Known.make · most) k) ∧ ∀ r, v' (.head r) = v (.head r)
  | [], v, k, ρ, h, made, _ => ⟨v, by simpa using h, made, fun _ => rfl⟩
  | d :: ds, v, k, ρ, h, made, small => by
    obtain ⟨v1, h1, made1, head1⟩ := make_holds h made most d (ρ' d) fun n eq => small n eq d List.mem_cons_self
    obtain ⟨v2, h2, made2, head2⟩ := makes_hold most ρ' ds h1 made1
      fun n eq e mem => small n eq e (List.mem_cons_of_mem _ mem)
    refine ⟨v2, ⟨h2.facts, fun r => (h2.regs r).trans ?_⟩, made2, fun r => (head2 r).trans (head1 r)⟩
    by_cases in_ : r ∈ ds
    · rw [if_pos in_, if_pos (List.mem_cons_of_mem _ in_)]
    · rw [if_neg in_]
      unfold put
      by_cases eq : r = d
      · rw [if_pos eq, if_pos (eq ▸ List.mem_cons_self), eq]
      · rw [if_neg eq, if_neg fun mem => (List.mem_cons.mp mem).elim eq in_]

theorem written_before {regs : Regs} {n : Nat} (h : ∀ p ∈ regs, p.2.before n) {s : Stmt} {x : Val}
    (eq : written regs s = some x) : x.before n := by
  have word : ∀ {r w}, regs.word r = some w → w.before n := by
    intro r w eq
    have := get_before h r
    unfold Regs.word at eq
    split at eq
    · rename_i w' got
      cases eq
      rw [got] at this
      exact this
    · cases eq
  have add : ∀ {w : Word} {k}, w.before n → (w.add k).before n := by
    intro w k h
    cases w with
    | const c => trivial
    | sym s j => cases s <;> exact h
  unfold written at eq
  split at eq
  all_goals try cases eq
  · trivial
  · exact get_before h _
  · obtain ⟨w, got, rfl⟩ := Option.map_eq_some_iff.mp eq
    exact add (word got)
  · obtain ⟨w, got, rfl⟩ := Option.map_eq_some_iff.mp eq
    exact add (word got)
  · split at eq
    · rename_i got _
      cases eq
      exact add (word got)
    · rename_i got
      cases eq
      exact add (word got)
    · cases eq
  · split at eq
    · rename_i got _
      cases eq
      exact add (word got)
    · cases eq
  · split at eq
    · rename_i a b
      cases eq
      exact ⟨word a, word b⟩
    · cases eq

/-- One statement, by what it does to the registers. -/
theorem step_holds {v : Vals} {k : Known} {ρ ρ' : VReg → UInt64} {s : Stmt} (h : Holds v k ρ) (made : Made k)
    (other : ∀ r, r ∉ s.defRegs → ρ' r = ρ r)
    (value : ∀ x, written k.regs s = some x → ∀ d ∈ s.defRegs, ρ' d = x.eval v)
    (small : ∀ n, loadMost s = some n → ∀ d ∈ s.defRegs, (ρ' d).toNat ≤ n) :
    ∃ v', Holds v' (k.step s) ρ' ∧ Made (k.step s) ∧ ∀ r, v' (.head r) = v (.head r) := by
  unfold Known.step
  cases eq : written k.regs s with
  | none =>
    obtain ⟨v', h', made', head⟩ := makes_hold (loadMost s) ρ' s.defRegs h made small
    refine ⟨v', ⟨h'.facts, fun r => (h'.regs r).trans ?_⟩, made', head⟩
    split
    · rfl
    · rename_i out
      exact (other r out).symm
  | some x =>
    have get : ∀ (ds : List VReg) r, Regs.get (ds.map (·, x) ++ k.regs) r = if r ∈ ds then x else k.regs.get r := by
      intro ds r
      induction ds with
      | nil => simp
      | cons d ds ih =>
        simp only [List.map_cons, List.cons_append, Regs.get, ih, List.mem_cons]
        by_cases eq : d = r
        · simp [eq]
        · simp [eq, Ne.symm eq]
    refine ⟨v, ⟨h.facts, fun r => ?_⟩, ⟨?_, ?_⟩, fun _ => rfl⟩
    · dsimp only
      rw [get]
      split
      · rename_i mem
        exact (value x eq r mem).symm
      · rename_i out
        exact (h.regs r).trans (other r out).symm
    · intro p mem
      have le : k.regs.length ≤ (s.defRegs.map (·, x) ++ k.regs).length := by
        rw [List.length_append]
        exact Nat.le_add_left _ _
      rcases List.mem_append.mp mem with mem | mem
      · obtain ⟨d, _, rfl⟩ := List.mem_map.mp mem
        exact Val.before.mono (written_before made.1 eq) le
      · exact Val.before.mono (made.1 p mem) le
    · intro f mem
      refine Word.before.mono (made.2 f mem) ?_
      show _ ≤ (s.defRegs.map (·, x) ++ k.regs).length
      rw [List.length_append]
      exact Nat.le_add_left _ _

/-! ## The statements of a block -/

theorem word_eval {v : Vals} {k : Known} {ρ : VReg → UInt64} (h : Holds v k ρ) {r : VReg} {w : Word}
    (eq : k.regs.word r = some w) : w.eval v = ρ r := by
  have := h.regs r
  unfold Regs.word at eq
  split at eq
  · rename_i w' got
    cases eq
    rw [got] at this
    exact this
  · cases eq

theorem load_small {s : Stmt} {n : Nat} {ir ir' : IRState} (most : loadMost s = some n)
    (run : evalIRStmt s ir = some ir') : ∀ d ∈ s.defRegs, (ir'.vregs d).toNat ≤ n := by
  have byte : ∀ b : UInt8, b.toUInt64.toNat < 2 ^ 8 := fun b => b.toNat_lt
  have two : ∀ b : UInt8, (b.toUInt64 <<< (8 : UInt64)).toNat < 2 ^ 16 := fun b => by
    have := b.toNat_lt
    simp only [UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64, UInt64.toNat_ofNat]
    simp only [Nat.shiftLeft_eq, show 2 ^ (8 % 2 ^ 64 % 64) = 256 from rfl]
    omega
  have four : ∀ b : UInt8,
      (b.toUInt64 <<< (16 : UInt64)).toNat < 2 ^ 32 ∧ (b.toUInt64 <<< (24 : UInt64)).toNat < 2 ^ 32 :=
    fun b => by
      have := b.toNat_lt
      simp only [UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64, UInt64.toNat_ofNat]
      simp only [Nat.shiftLeft_eq, show 2 ^ (16 % 2 ^ 64 % 64) = 65536 from rfl,
        show 2 ^ (24 % 2 ^ 64 % 64) = 16777216 from rfl]
      omega
  unfold loadMost at most
  split at most
  all_goals try cases most
  all_goals
    intro d mem
    simp only [Stmt.defRegs, List.mem_singleton] at mem
    subst mem
    simp only [evalIRStmt, Option.some.injEq] at run
    subst run
    rw [IRState.setVReg_same]
    simp only [loadBytes, UInt64.toNat_or]
    apply Nat.le_of_lt_succ
  · exact byte _
  · exact Nat.or_lt_two_pow (n := 16) (Nat.lt_of_lt_of_le (byte _) (by decide)) (two _)
  · refine Nat.or_lt_two_pow (n := 32) (Nat.or_lt_two_pow (Nat.or_lt_two_pow ?_ ?_) (four _).1) (four _).2
    · exact Nat.lt_of_lt_of_le (byte _) (by decide)
    · exact Nat.lt_of_lt_of_le (two _) (by decide)

/-- What a statement that is no call and no syscall does to the registers. -/
theorem plain_effect {v : Vals} {k : Known} {s : Stmt} {ir ir' : IRState} (h : Holds v k ir.vregs)
    (run : evalIRStmt s ir = some ir') :
    (∀ r, r ∉ s.defRegs → ir'.vregs r = ir.vregs r) ∧
      ∀ x, written k.regs s = some x → ∀ d ∈ s.defRegs, ir'.vregs d = x.eval v := by
  constructor
  · intro r out
    cases s
    all_goals simp only [evalIRStmt, Stmt.defRegs, List.mem_singleton] at run out
    all_goals try split at run
    all_goals try split at run
    all_goals cases run
    all_goals first
      | rfl
      | exact IRState.setVReg_ne _ _ _ _ out
  · intro x eq d mem
    unfold written at eq
    split at eq
    all_goals try cases eq
    all_goals
      simp only [Stmt.defRegs, List.mem_singleton] at mem
      subst mem
      simp only [evalIRStmt] at run
    · cases run
      exact IRState.setVReg_same _ _ _
    · cases run
      exact (IRState.setVReg_same _ _ _).trans (h.regs _).symm
    · obtain ⟨w, got, rfl⟩ := Option.map_eq_some_iff.mp eq
      cases run
      rw [IRState.setVReg_same]
      simp only [Val.eval, eval_add, word_eval h got]
      rfl
    · obtain ⟨w, got, rfl⟩ := Option.map_eq_some_iff.mp eq
      cases run
      rw [IRState.setVReg_same]
      simp only [Val.eval, eval_add, word_eval h got, UInt64.zero_sub, ← UInt64.sub_eq_add_neg]
      rfl
    · cases run
      rw [IRState.setVReg_same]
      split at eq
      · rename_i w c a b
        cases eq
        simp only [Val.eval, eval_add, word_eval h a]
        have := word_eval h b
        simp only [Word.eval] at this
        rw [this]
        rfl
      · rename_i c w _ b a
        cases eq
        have := word_eval h b
        simp only [Word.eval] at this
        simp only [Val.eval, eval_add, word_eval h a]
        rw [this]
        exact UInt64.add_comm _ _
      · cases eq
    · cases run
      rw [IRState.setVReg_same]
      split at eq
      · rename_i w c a b
        cases eq
        have := word_eval h b
        simp only [Word.eval] at this
        simp only [Val.eval, eval_add, word_eval h a, UInt64.zero_sub, ← UInt64.sub_eq_add_neg]
        rw [this]
        rfl
      · cases eq
    · cases run
      rw [IRState.setVReg_same]
      split at eq
      · rename_i a b
        cases eq
        simp only [Val.eval, word_eval h a, word_eval h b]
      · cases eq

/-- What is known of the registers before the statements `ss`, and that it is enough for the calls in them. -/
def Sound (p : Program) (cert : AllocCert) (ρ : VReg → UInt64) (ss : List Stmt) : Prop :=
  ∃ v k, Holds v k ρ ∧ Made k ∧ callsOk p cert k ss = true

/-- One statement and the calls after it. -/
theorem Sound.step {p : Program} {cert : AllocCert} {ρ ρ' : VReg → UInt64} {s : Stmt} {ss : List Stmt}
    (h : Sound p cert ρ (s :: ss)) (other : ∀ r, r ∉ s.defRegs → ρ' r = ρ r)
    (value : ∀ v (k : Known), Holds v k ρ → ∀ x, written k.regs s = some x → ∀ d ∈ s.defRegs, ρ' d = x.eval v)
    (small : ∀ n, loadMost s = some n → ∀ d ∈ s.defRegs, (ρ' d).toNat ≤ n) : Sound p cert ρ' ss := by
  obtain ⟨v, k, holds, made, calls⟩ := h
  obtain ⟨v', holds', made', _⟩ := step_holds holds made other (value v k holds) small
  simp only [callsOk, Bool.and_eq_true] at calls
  exact ⟨v', _, holds', made', calls.2⟩

theorem Sound.plain {p : Program} {cert : AllocCert} {ir ir' : IRState} {s : Stmt} {ss : List Stmt}
    (h : Sound p cert ir.vregs (s :: ss)) (run : evalIRStmt s ir = some ir') : Sound p cert ir'.vregs ss := by
  refine h.step ?_ (fun v k holds => (plain_effect holds run).2) (fun n most => load_small most run)
  obtain ⟨v, k, holds, _⟩ := h
  exact (plain_effect holds run).1

/-- After a syscall or a call with the result `rv`. -/
theorem ret_other (ir : IRState) (dst : Option VReg) (rv : UInt64) (m : UInt64 → UInt8) :
    ∀ r, r ∉ dst.toList → (ProgramCallRefinement.retState ir dst rv m).vregs r = ir.vregs r := by
  intro r out
  cases dst with
  | none => rfl
  | some d =>
    simp only [Option.toList_some, List.mem_singleton] at out
    exact IRState.setVReg_ne _ _ _ _ out

theorem Sound.syscall {p : Program} {cert : AllocCert} {ir : IRState} {dst sym args} {ss : List Stmt}
    (h : Sound p cert ir.vregs (.syscall dst sym args :: ss)) (rv : UInt64) (m : UInt64 → UInt8) :
    Sound p cert (ProgramCallRefinement.retState ir dst rv m).vregs ss :=
  h.step (ret_other ir dst rv m) (fun _ _ _ _ eq => nomatch eq) (fun _ eq => nomatch eq)

theorem Sound.call {p : Program} {cert : AllocCert} {ir : IRState} {dst lbl args} {ss : List Stmt}
    (h : Sound p cert ir.vregs (.call dst lbl args :: ss)) (rv : UInt64) (m : UInt64 → UInt8) :
    Sound p cert (ProgramCallRefinement.retState ir dst rv m).vregs ss :=
  h.step (ret_other ir dst rv m) (fun _ _ _ _ eq => nomatch eq) (fun _ eq => nomatch eq)

theorem Sound.callTagWord {p : Program} {cert : AllocCert} {ir : IRState} {t w lbl args} {ss : List Stmt}
    (h : Sound p cert ir.vregs (.callTagWord t w lbl args :: ss)) (a b : UInt64) (m : UInt64 → UInt8) :
    Sound p cert (((ir.setMem m).setVReg t a).setVReg w b).vregs ss := by
  refine h.step (fun r out => ?_) (fun _ _ _ _ eq => nomatch eq) (fun _ eq => nomatch eq)
  simp only [Stmt.defRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at out
  rw [IRState.setVReg_ne _ _ _ _ out.2, IRState.setVReg_ne _ _ _ _ out.1]
  rfl

/-- Before the statements `ss` of a block that was entered with the registers `start`: what is known, and that after
`ss` it is `last`. -/
def SoundFrom (p : Program) (cert : AllocCert) (start : VReg → UInt64) (last : Known) (ρ : VReg → UInt64)
    (ss : List Stmt) : Prop :=
  ∃ v k, Holds v k ρ ∧ Made k ∧ callsOk p cert k ss = true ∧ (∀ r, v (.head r) = start r) ∧ k.run ss = last

theorem SoundFrom.sound {p : Program} {cert : AllocCert} {start ρ : VReg → UInt64} {last : Known} {ss : List Stmt}
    (h : SoundFrom p cert start last ρ ss) : Sound p cert ρ ss := by
  obtain ⟨v, k, holds, made, calls, _⟩ := h
  exact ⟨v, k, holds, made, calls⟩

theorem SoundFrom.step {p : Program} {cert : AllocCert} {start ρ ρ' : VReg → UInt64} {last : Known} {s : Stmt}
    {ss : List Stmt} (h : SoundFrom p cert start last ρ (s :: ss)) (other : ∀ r, r ∉ s.defRegs → ρ' r = ρ r)
    (value : ∀ v (k : Known), Holds v k ρ → ∀ x, written k.regs s = some x → ∀ d ∈ s.defRegs, ρ' d = x.eval v)
    (small : ∀ n, loadMost s = some n → ∀ d ∈ s.defRegs, (ρ' d).toNat ≤ n) : SoundFrom p cert start last ρ' ss := by
  obtain ⟨v, k, holds, made, calls, heads, run⟩ := h
  obtain ⟨v', holds', made', same⟩ := step_holds holds made other (value v k holds) small
  simp only [callsOk, Bool.and_eq_true] at calls
  exact ⟨v', _, holds', made', calls.2, fun r => (same r).trans (heads r), run⟩

theorem SoundFrom.plain {p : Program} {cert : AllocCert} {start : VReg → UInt64} {last : Known} {ir ir' : IRState}
    {s : Stmt} {ss : List Stmt} (h : SoundFrom p cert start last ir.vregs (s :: ss))
    (run : evalIRStmt s ir = some ir') : SoundFrom p cert start last ir'.vregs ss := by
  refine h.step ?_ (fun v k holds => (plain_effect holds run).2) (fun n most => load_small most run)
  obtain ⟨v, k, holds, _⟩ := h
  exact (plain_effect holds run).1

/-- `s` calls the helper `name` with `args`. -/
inductive Calls (name : String) (args : Array VReg) : Stmt → Prop
  | one (dst : Option VReg) : Calls name args (.call dst name args)
  | two (t w : VReg) : Calls name args (.callTagWord t w name args)

/-- After a call, which leaves the registers alone that it does not define. -/
theorem SoundFrom.call {p : Program} {cert : AllocCert} {start ρ ρ' : VReg → UInt64} {last : Known} {name args s}
    {ss : List Stmt} (h : SoundFrom p cert start last ρ (s :: ss)) (call : Calls name args s)
    (other : ∀ r, r ∉ s.defRegs → ρ' r = ρ r) : SoundFrom p cert start last ρ' ss := by
  cases call
  all_goals exact h.step other (fun _ _ _ _ eq => nomatch eq) (fun _ eq => nomatch eq)

/-- The registers at the end of a block. -/
theorem run_holds {p : Program} {σ : Type} (sys : IRSyscallSem σ) (fuel : Nat) :
    ∀ (ss : List Stmt) {v : Vals} {k : Known} {ir ir' : IRState} {env env' : σ}, Holds v k ir.vregs → Made k →
      evalIRProgBlocks.evalIRProgStmts p sys fuel ss ir env = some (ir', env') →
      ∃ v', Holds v' (k.run ss) ir'.vregs ∧ ∀ r, v' (.head r) = v (.head r)
  | [], v, k, ir, ir', env, env', h, made, run => by
    rw [evalIRProgStmts_nil] at run
    cases run
    exact ⟨v, h, fun _ => rfl⟩
  | s :: ss, v, k, ir, ir', env, env', h, made, run => by
    have go : ∀ (ir1 : IRState) (env1 : σ), (∀ r, r ∉ s.defRegs → ir1.vregs r = ir.vregs r) →
        (∀ x, written k.regs s = some x → ∀ d ∈ s.defRegs, ir1.vregs d = x.eval v) →
        (∀ n, loadMost s = some n → ∀ d ∈ s.defRegs, (ir1.vregs d).toNat ≤ n) →
        evalIRProgBlocks.evalIRProgStmts p sys fuel ss ir1 env1 = some (ir', env') →
        ∃ v', Holds v' (k.run (s :: ss)) ir'.vregs ∧ ∀ r, v' (.head r) = v (.head r) := by
      intro ir1 env1 other value small rest
      obtain ⟨v1, h1, made1, head1⟩ := step_holds h made other value small
      obtain ⟨v2, h2, head2⟩ := run_holds sys fuel ss h1 made1 rest
      exact ⟨v2, h2, fun r => (head2 r).trans (head1 r)⟩
    cases s with
    | syscall dst sym args =>
      simp only [evalIRProgBlocks.evalIRProgStmts] at run
      split at run
      · cases run
      · rename_i rv m env1 _
        exact go (ProgramCallRefinement.retState ir dst rv m) env1 (ret_other ir dst rv m) (fun _ eq => nomatch eq)
          (fun _ eq => nomatch eq) (by cases dst <;> exact run)
    | call dst lbl args =>
      simp only [evalIRProgBlocks.evalIRProgStmts] at run
      split at run
      · cases run
      split at run
      rotate_left
      · cases run
      split at run
      · cases run
      · cases run
      · rename_i rv m env1 _
        exact go (ProgramCallRefinement.retState ir dst rv m) env1 (ret_other ir dst rv m) (fun _ eq => nomatch eq)
          (fun _ eq => nomatch eq) (by cases dst <;> exact run)
    | callTagWord t w lbl args =>
      simp only [evalIRProgBlocks.evalIRProgStmts] at run
      split at run
      · cases run
      split at run
      rotate_left
      · cases run
      split at run
      · cases run
      · cases run
      · rename_i a b m env1 _
        refine go _ env1 (fun r out => ?_) (fun _ eq => nomatch eq) (fun _ eq => nomatch eq) run
        simp only [Stmt.defRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at out
        rw [IRState.setVReg_ne _ _ _ _ out.2, IRState.setVReg_ne _ _ _ _ out.1]
        rfl
    | _ =>
      simp only [evalIRProgBlocks.evalIRProgStmts] at run
      split at run
      · cases run
      rename_i ir1 one
      exact go ir1 env (plain_effect h one).1 (plain_effect h one).2 (fun n most => load_small most one) run

/-! ## Jumps and calls -/

theorem guard_holds {v : Vals} {k : Known} {t : Term} {ir : IRState} (h : Holds v k ir.vregs) {tgt args}
    (jump : evalIRTerm t ir = .jump tgt args) :
    ∃ first, (tgt, args, first) ∈ edges t ∧
      ∀ op a b, guard k.regs first t = some (op, a, b) → op.evalU64 (a.eval v) (b.eval v) = true := by
  have neg : ∀ (op : CmpOp) (x y : UInt64), ¬op.evalU64 x y = true → op.invert.evalU64 x y = true := by
    intro op x y no
    rw [CmpOp.invert_sound, (Bool.not_eq_true _).mp no]
    rfl
  cases t with
  | ret r => cases jump
  | retTagWord a b => cases jump
  | unreach => cases jump
  | jmp u a => cases jump; exact ⟨true, List.mem_singleton_self _, fun _ _ _ eq => nomatch eq⟩
  | br c u a e b =>
    simp only [evalIRTerm] at jump
    have is := h.regs c
    split at jump
    all_goals cases jump
    · rename_i nz
      refine ⟨true, by simp [edges], fun op x y eq => ?_⟩
      simp only [guard] at eq
      split at eq
      · rename_i op' x' y' got
        cases eq
        rw [got] at is
        simp only [Val.eval] at is
        refine Decidable.byContradiction fun yes => ?_
        simp only [if_true] at yes
        rw [if_neg yes] at is
        rw [← is] at nz
        exact absurd nz (by decide)
      · rename_i w got
        cases eq
        rw [got] at is
        simp only [Val.eval] at is
        show CmpOp.evalU64 .ne (Word.eval v _) 0 = true
        rw [is]
        simpa [CmpOp.evalU64] using nz
    · rename_i nz
      refine ⟨false, by simp [edges], fun op x y eq => ?_⟩
      simp only [guard] at eq
      split at eq
      · rename_i op' x' y' got
        cases eq
        rw [got] at is
        simp only [Val.eval] at is
        refine neg _ _ _ fun yes => ?_
        rw [if_pos yes] at is
        rw [← is] at nz
        exact absurd nz (by decide)
      · rename_i w got
        cases eq
        rw [got] at is
        simp only [Val.eval] at is
        show CmpOp.evalU64 .eq (Word.eval v _) 0 = true
        rw [is]
        simpa [CmpOp.evalU64] using nz
  | brCmp op l r u a e b =>
    simp only [evalIRTerm] at jump
    split at jump
    all_goals cases jump
    · rename_i yes
      refine ⟨true, by simp [edges], fun op' x y eq => ?_⟩
      simp only [guard] at eq
      split at eq
      · rename_i hx hy
        cases eq
        rw [word_eval h hx, word_eval h hy]
        exact yes
      · cases eq
    · rename_i no
      refine ⟨false, by simp [edges], fun op' x y eq => ?_⟩
      simp only [guard] at eq
      split at eq
      · rename_i hx hy
        cases eq
        rw [word_eval h hx, word_eval h hy]
        exact neg _ _ _ no
      · cases eq
  | brCmpImm op l imm u a e b =>
    simp only [evalIRTerm] at jump
    have is := h.regs l
    split at jump
    all_goals cases jump
    · rename_i yes
      refine ⟨true, by simp [edges], fun op' x y eq => ?_⟩
      simp only [guard] at eq
      split at eq
      · rename_i w got
        cases eq
        rw [got] at is
        simp only [Val.eval] at is
        rw [is]
        exact yes
      · rename_i cmp x' y' got
        split at eq
        rotate_left
        · cases eq
        rename_i zero
        rw [got] at is
        simp only [Val.eval] at is
        rw [zero, ← is] at yes
        split at eq
        · cases eq
          refine Decidable.byContradiction fun c => ?_
          simp only [if_true] at c
          rw [if_neg c] at yes
          exact absurd yes (by decide)
        · cases eq
          refine neg _ _ _ fun c => ?_
          rw [if_pos c] at yes
          exact absurd yes (by decide)
        · cases eq
    · rename_i no
      refine ⟨false, by simp [edges], fun op' x y eq => ?_⟩
      simp only [guard] at eq
      split at eq
      · rename_i w got
        cases eq
        rw [got] at is
        simp only [Val.eval] at is
        rw [is]
        exact neg _ _ _ no
      · rename_i cmp x' y' got
        split at eq
        rotate_left
        · cases eq
        rename_i zero
        rw [got] at is
        simp only [Val.eval] at is
        rw [zero, ← is] at no
        split at eq
        · cases eq
          refine neg _ _ _ fun c => ?_
          rw [if_pos c] at no
          exact absurd no (by decide)
        · cases eq
          refine Decidable.byContradiction fun c => ?_
          simp only [Bool.false_eq_true, if_false] at c
          rw [if_neg c] at no
          exact absurd no (by decide)
        · cases eq

theorem mem_of_listNoDup {ps : List VReg} {r : VReg} (h : ps.contains r = true) : r ∈ ps := by
  simpa using h

/-- `passed` is right about parameters bound to registers of `ir`, and about other registers where they are kept. -/
theorem passed_bind {v : Vals} {k : Known} {ir : IRState} (h : Holds v k ir.vregs) {ps as : List VReg} (st : IRState)
    (len : as.length = ps.length) (nodup : listNoDup ps = true) {r : VReg}
    (kept : ps.contains r = false → st.vregs r = ir.vregs r) :
    ∀ w, passed k.regs ps as r = some w → w.eval v = (bindParallelVals st (ps.zip (as.map ir.vregs))).vregs r := by
  intro w eq
  unfold passed at eq
  split at eq
  · rename_i a found
    obtain ⟨i, hi, at_⟩ := List.getElem_of_mem (lookup_mem found)
    rw [List.getElem_zip] at at_
    injection at_ with hr ha
    have hi' : i < ps.length := by
      rw [List.length_zip] at hi
      omega
    have := bindParallelVals_vregs_mem_nodup st ps (as.map ir.vregs) (by rw [List.length_map, len]) nodup i hi'
    rw [hr] at this
    rw [this, List.getElem_map, ha]
    exact word_eval h eq
  · split at eq
    · cases eq
    rename_i out
    rw [bindParallelVals_vregs_not_mem, kept (by simpa using out)]
    · exact word_eval h eq
    · intro q u mem hq
      subst hq
      exact out (by simpa using (List.of_mem_zip mem).1)

/-- The registers are in the bounds. -/
def InRanges (ranges : List Range) (ρ : VReg → UInt64) : Prop := ∀ r ∈ ranges, In (r.lo, r.hi) (ρ r.reg)

theorem ranges_of_ok {v : Vals} {facts : Facts} (h : FactsHold v facts) {at_ : VReg → Option Word} {ρ : VReg → UInt64}
    {ranges : List Range} (is : ∀ r ∈ ranges, ∀ w, at_ r.reg = some w → w.eval v = ρ r.reg)
    (ok : rangesOk facts at_ ranges = true) : InRanges ranges ρ := by
  intro r mem
  have b := List.all_eq_true.mp ok r mem
  simp only [decide_eq_true_eq] at b
  have i := boundsOf_hold h (is r mem)
  exact ⟨Nat.le_trans b.1 i.1, Nat.le_trans i.2 b.2⟩

/-- What the turns still to come may take. -/
def turnsTake (ts : List Turns) (ρ : VReg → UInt64) : Nat :=
  match ts with
  | [] => 0
  | t :: ts => t.left (ρ t.reg).toNat * t.bytes + turnsTake ts ρ

theorem takeLoop_take {l : BlockId} {ts us : List Turns} {u : Turns} (h : takeLoop l ts = some (u, us))
    (ρ : VReg → UInt64) : turnsTake ts ρ = u.left (ρ u.reg).toNat * u.bytes + turnsTake us ρ := by
  induction ts generalizing us with
  | nil => cases h
  | cons t ts ih =>
    unfold takeLoop at h
    split at h
    · cases h; rfl
    · obtain ⟨⟨u', us'⟩, got, eq⟩ := Option.map_eq_some_iff.mp h
      cases eq
      simp only [turnsTake, ih got]
      omega

theorem moved_left {facts : Facts} {v : Vals} (h : FactsHold v facts) {u t : Turns} {k : UInt64} {more fewer : Nat}
    (dir : u.up = t.up) (eq : moved facts u t k = some (more, fewer)) :
    t.left (v (.head u.reg) + k).toNat + fewer ≤ u.left (v (.head u.reg)).toNat + more := by
  have lo := (bounds_hold h (.sym (.head u.reg) 0)).1
  have hi := (bounds_hold h (.sym (.head u.reg) 0)).2
  simp only [Word.eval, UInt64.add_zero] at lo hi
  have sum := UInt64.toNat_add (v (.head u.reg)) k
  have hx := (v (.head u.reg)).toNat_lt
  have hk := k.toNat_lt
  unfold moved at eq
  generalize facts.bounds (.sym (.head u.reg) 0) = b at lo hi eq
  unfold Turns.left
  rw [dir]
  cases up : t.up
  · rw [up] at eq
    simp only [Bool.false_eq_true, if_false] at eq ⊢
    by_cases zero : k = 0
    · subst zero
      simp only [if_true, Nat.zero_le, Option.some.injEq, Prod.mk.injEq] at eq
      rw [UInt64.add_zero]
      omega
    · have : k.toNat ≠ 0 := fun z => zero (UInt64.toNat_inj.mp z)
      simp only [if_neg zero] at eq
      split at eq
      · simp only [Option.some.injEq, Prod.mk.injEq] at eq
        omega
      · cases eq
  · rw [up] at eq
    simp only [if_true] at eq ⊢
    split at eq
    · simp only [Option.some.injEq, Prod.mk.injEq] at eq
      omega
    · cases eq

theorem fresh_take {t : Turns} {b : Nat × Nat} {x : UInt64} (h : In b x) : t.left x.toNat * t.bytes ≤ fresh t b := by
  unfold fresh
  apply Nat.mul_le_mul_right
  obtain ⟨lo, hi⟩ := h
  unfold Turns.left
  cases t.up
  all_goals simp only [Bool.false_eq_true, if_true, if_false]
  all_goals omega

theorem settle_take {facts : Facts} {v : Vals} (h : FactsHold v facts) {at_ : VReg → Option Word}
    {ρ ρ' : VReg → UInt64} (heads : ∀ r, v (.head r) = ρ r)
    (is : ∀ r w, at_ r = some w → w.eval v = ρ' r) :
    ∀ (there here : List Turns),
      turnsTake there ρ' + (settle facts at_ here there).2 ≤ turnsTake here ρ + (settle facts at_ here there).1
  | [], here => by simp [settle, turnsTake]
  | t :: ts, here => by
    have begin_ := fresh_take (t := t) (boundsOf_hold h (is t.reg))
    have tail := fun here => settle_take h heads is ts here
    have start : turnsTake (t :: ts) ρ' + (0 + (settle facts at_ here ts).2) ≤
        turnsTake here ρ + (fresh t (boundsOf facts (at_ t.reg)) + (settle facts at_ here ts).1) := by
      have := tail here
      simp only [turnsTake]
      omega
    unfold settle
    dsimp only
    split
    · rename_i r k u rest word take
      split
      · rename_i same
        split
        · rename_i more fewer go
          have := tail rest
          have left := moved_left h same.2.1 go
          have mul := Nat.mul_le_mul_right t.bytes left
          rw [Nat.add_mul, Nat.add_mul] at mul
          have value := is t.reg _ word
          simp only [Word.eval] at value
          rw [← same.1] at value
          rw [value, heads] at mul
          rw [takeLoop_take take, same.2.2]
          dsimp only
          simp only [turnsTake]
          omega
        · exact start
      · exact start
    · exact start

/-! ## The need of a block -/

instance (ranges : List Range) (ρ : VReg → UInt64) : Decidable (InRanges ranges ρ) := by
  unfold InRanges In
  infer_instance

/-- What a run from the head of the block may still take, with these registers. Where the registers are outside the
bounds of the certificate no run of the function can be, and nothing fits. -/
def needAt (loops : Loops) (need : Array Nat) (bid : BlockId) (ρ : VReg → UInt64) : Nat :=
  if InRanges (atBlock loops bid).ranges ρ then need.getD bid 0 + turnsTake (atBlock loops bid).turns ρ else 2 ^ 64

/-- The certificate of the function `f` satisfies the inequalities. -/
def Table (p : Program) (cert : AllocCert) (f : Func) (need : Array Nat) (loops : Loops) : Prop :=
  checkFunc p cert need loops f = true

theorem after_target {need ts t} (h : t ∈ ts) : need.getD t 0 ≤ after need ts := by
  induction ts with
  | nil => exact nomatch h
  | cons u us ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem jump_target {t st tgt args} (h : evalIRTerm t st = .jump tgt args) : tgt ∈ targets t := by
  cases t with
  | ret v => cases h
  | retTagWord t w => cases h
  | unreach => cases h
  | jmp u a => cases h; exact List.mem_singleton_self _
  | br c u a e b =>
    simp only [evalIRTerm] at h
    split at h <;> cases h <;> simp [targets]
  | brCmp op l r u a e b =>
    simp only [evalIRTerm] at h
    split at h <;> cases h <;> simp [targets]
  | brCmpImm op l i u a e b =>
    simp only [evalIRTerm] at h
    split at h <;> cases h <;> simp [targets]

/-- The registers at the head of a block. -/
def headVals (ρ : VReg → UInt64) : Vals
  | .head r => ρ r
  | .made _ => 0

theorem start_holds {ranges : List Range} {ρ : VReg → UInt64} (h : InRanges ranges ρ) :
    Holds (headVals ρ) (startOf ranges) ρ ∧ Made (startOf ranges) := by
  have facts : ∀ f ∈ (startOf ranges).facts, ∃ r ∈ ranges, (Word.sym (.head r.reg) 0, r.lo, r.hi) = f :=
    fun f mem => List.mem_map.mp mem
  refine ⟨⟨fun f mem => ?_, fun r => UInt64.add_zero _⟩, ⟨fun p mem => (nomatch mem), fun f mem => ?_⟩⟩
  all_goals obtain ⟨r, rmem, rfl⟩ := facts f mem
  · show In _ (ρ r.reg + 0)
    rw [UInt64.add_zero]
    exact h r rmem
  · trivial

theorem plain_calls {p : Program} {cert : AllocCert} (none_ : cert.helperLoops = []) :
    ∀ (k : Known) ss, callsOk p cert k ss = true
  | _, [] => rfl
  | k, s :: ss => by
    have : ∀ lbl args, callOk p cert k lbl args = true := by
      intro lbl args
      simp [callOk, AllocCert.loops, none_, atBlock]
    simp only [callsOk, plain_calls none_ _ ss, Bool.and_true]
    split <;> first | exact this _ _ | rfl

theorem inside_of_fits {loops : Loops} {need : Array Nat} {bid : BlockId} {ρ : VReg → UInt64}
    (fits : needAt loops need bid ρ < 2 ^ 64) : InRanges (atBlock loops bid).ranges ρ :=
  Decidable.byContradiction fun no => by
    rw [needAt, if_neg no] at fits
    exact absurd fits (Nat.lt_irrefl _)

/-- The certificate at the head of a block. -/
theorem table_block {p cert f need loops bid b} {ρ : VReg → UInt64} (h : Table p cert f need loops)
    (find : findBlock? f.blocks.toList bid = some b) (fits : needAt loops need bid ρ < 2 ^ 64) :
    b.stmts.toList.all (stmtOk p) = true ∧ stmtsBytes cert b.stmts.toList ≤ needAt loops need bid ρ ∧
      SoundFrom p cert ρ ((startOf (atBlock loops bid).ranges).run b.stmts.toList) ρ b.stmts.toList := by
  have mem : b ∈ f.blocks.toList := List.mem_of_find?_eq_some find
  have id : b.id = bid := by
    have := List.find?_some find
    simpa using this
  have inside := inside_of_fits fits
  rw [needAt, if_pos inside]
  obtain ⟨holds, made⟩ := start_holds inside
  unfold Table checkFunc at h
  split at h
  · rename_i plain
    rw [checkPlain_eq] at h
    have := List.all_eq_true.mp h b mem
    simp only [Bool.and_eq_true, decide_eq_true_eq, blockNeed, id] at this
    simp only [Bool.and_eq_true, List.isEmpty_iff] at plain
    exact ⟨this.1, by omega, _, _, holds, made, plain_calls plain.2 _ _, fun _ => rfl, rfl⟩
  · simp only [checkLoops, Bool.and_eq_true] at h
    have := List.all_eq_true.mp h.2 b mem
    simp only [Bool.and_eq_true, decide_eq_true_eq, needTable_get, id] at this
    exact ⟨this.1.1.1, by omega, _, _, holds, made, this.1.1.2, fun _ => rfl, rfl⟩

/-- A jump at the end of a block that was entered with the registers `start`. -/
theorem table_leave {p cert f need loops bid b} (h : Table p cert f need loops)
    (find : findBlock? f.blocks.toList bid = some b) {start : VReg → UInt64} {ir1 : IRState} {v : Vals}
    (fits : needAt loops need bid start < 2 ^ 64)
    (endHolds : Holds v ((startOf (atBlock loops bid).ranges).run b.stmts.toList) ir1.vregs)
    (heads : ∀ r, v (.head r) = start r)
    {tgt args tb} (jump : evalIRTerm b.term ir1 = .jump tgt args) (findT : findBlock? f.blocks.toList tgt = some tb)
    (arity : args.size = tb.params.size) :
    stmtsBytes cert b.stmts.toList + needAt loops need tgt (LowerProofs.bindBlockParams tb.params args ir1).vregs ≤
      needAt loops need bid start := by
  have mem : b ∈ f.blocks.toList := List.mem_of_find?_eq_some find
  have id : b.id = bid := by
    have := List.find?_some find
    simpa using this
  have inside := inside_of_fits fits
  have plainTarget : atBlock loops tgt = ⟨[], []⟩ → needAt loops need tgt
      (LowerProofs.bindBlockParams tb.params args ir1).vregs = need.getD tgt 0 := by
    intro eq
    rw [needAt, eq]
    exact if_pos fun r mem => nomatch mem
  rw [show needAt loops need bid start = _ from if_pos inside]
  unfold Table checkFunc at h
  split at h
  · rename_i plain
    simp only [Bool.and_eq_true, List.isEmpty_iff] at plain
    rw [checkPlain_eq] at h
    have := List.all_eq_true.mp h b mem
    simp only [Bool.and_eq_true, decide_eq_true_eq, blockNeed, id] at this
    have le := after_target (need := need) (jump_target jump)
    rw [plainTarget (by rw [plain.1]; rfl)]
    omega
  · simp only [checkLoops, Bool.and_eq_true] at h
    have := List.all_eq_true.mp h.2 b mem
    simp only [Bool.and_eq_true, needTable_get, id] at this
    obtain ⟨first, isEdge, guardTrue⟩ := guard_holds endHolds jump
    have e := List.all_eq_true.mp this.2 _ isEdge
    dsimp only at e
    split at e
    rotate_left
    · cases e
    rename_i pay gain eq
    simp only [decide_eq_true_eq] at e
    unfold edge at eq
    dsimp only at eq
    split at eq
    · rename_i none_
      cases eq
      rw [plainTarget none_]
      omega
    rw [findT] at eq
    dsimp only at eq
    split at eq
    rotate_left
    · cases eq
    rename_i ok
    simp only [Bool.and_eq_true] at ok
    have facts := learn_hold endHolds.facts guardTrue
    have is : ∀ r w, passed _ tb.params.toList args.toList r = some w →
        w.eval v = (LowerProofs.bindBlockParams tb.params args ir1).vregs r := fun r =>
      passed_bind endHolds ir1 (by simpa using arity) ok.1 fun _ => rfl
    have target := ranges_of_ok facts (fun r _ => is r.reg) ok.2
    have take := settle_take facts (ρ := start) heads is (atBlock loops tgt).turns (atBlock loops bid).turns
    injection eq with eq
    rw [eq] at take
    dsimp only at take
    rw [show needAt loops need tgt (LowerProofs.bindBlockParams tb.params args ir1).vregs = _ from if_pos target]
    omega

/-- A whole block: its statements, then a jump. -/
theorem table_jump {p cert f need loops bid b} (h : Table p cert f need loops)
    (find : findBlock? f.blocks.toList bid = some b) {σ : Type} {sys : IRSyscallSem σ} {fuel : Nat}
    {ir ir1 : IRState} {env env1 : σ} (fits : needAt loops need bid ir.vregs < 2 ^ 64)
    (body : evalIRProgBlocks.evalIRProgStmts p sys fuel b.stmts.toList ir env = some (ir1, env1))
    {tgt args tb} (jump : evalIRTerm b.term ir1 = .jump tgt args) (findT : findBlock? f.blocks.toList tgt = some tb)
    (arity : args.size = tb.params.size) :
    stmtsBytes cert b.stmts.toList + needAt loops need tgt (LowerProofs.bindBlockParams tb.params args ir1).vregs ≤
      needAt loops need bid ir.vregs := by
  obtain ⟨holds, made⟩ := start_holds (inside_of_fits fits)
  obtain ⟨v, endHolds, heads⟩ := run_holds sys fuel _ holds made body
  exact table_leave h find fits endHolds heads jump findT arity

/-- No turn is paid at the start of a function. -/
theorem table_turns {p cert f need loops} (h : Table p cert f need loops) : (atBlock loops 0).turns = [] := by
  unfold Table checkFunc at h
  split at h
  · rename_i plain
    simp only [Bool.and_eq_true, List.isEmpty_iff] at plain
    rw [plain.1]
    rfl
  · simp only [checkLoops, Bool.and_eq_true, List.isEmpty_iff] at h
    exact h.1

/-- The registers are known well enough for the call of `lbl` with `args`. -/
def CallSound (p : Program) (cert : AllocCert) (ρ : VReg → UInt64) (lbl : String) (args : Array VReg) : Prop :=
  ∃ v k, Holds v k ρ ∧ callOk p cert k lbl args = true

theorem Sound.atCall {p cert ρ dst lbl args ss} (h : Sound p cert ρ (.call dst lbl args :: ss)) :
    CallSound p cert ρ lbl args := by
  obtain ⟨v, k, holds, _, calls⟩ := h
  simp only [callsOk, Bool.and_eq_true] at calls
  exact ⟨v, k, holds, calls.1⟩

theorem Sound.atCallTagWord {p cert ρ t w lbl args ss} (h : Sound p cert ρ (.callTagWord t w lbl args :: ss)) :
    CallSound p cert ρ lbl args := by
  obtain ⟨v, k, holds, _, calls⟩ := h
  simp only [callsOk, Bool.and_eq_true] at calls
  exact ⟨v, k, holds, calls.1⟩

theorem Sound.atCalls {p cert ρ name args s ss} (h : Sound p cert ρ (s :: ss)) (call : Calls name args s) :
    CallSound p cert ρ name args := by
  cases call
  · exact h.atCall
  · exact h.atCallTagWord

/-- At the start of a helper: what the call takes. -/
theorem table_call {p cert hf} (h : Table p cert hf (cert.helper hf.labelPrefix) (cert.loops hf.labelPrefix))
    {ir : IRState} {lbl : String} {args : Array VReg} (arity : args.size = hf.params.size)
    (find : findHelper? p.helpers.toList lbl = some hf) (label : hf.labelPrefix = lbl)
    (sound : CallSound p cert ir.vregs lbl args) (sp rb : UInt64) (rd : ByteArray)
    (m : UInt64 → UInt8) :
    needAt (cert.loops hf.labelPrefix) (cert.helper hf.labelPrefix) 0
      (initFuncIRState hf (args.toList.map ir.vregs) m sp rb rd).vregs = cert.whole lbl := by
  have noTurns := table_turns h
  have inside : InRanges (atBlock (cert.loops hf.labelPrefix) 0).ranges
      (initFuncIRState hf (args.toList.map ir.vregs) m sp rb rd).vregs := by
    obtain ⟨v, k, holds, ok⟩ := sound
    rw [label]
    simp only [callOk, find, Bool.or_eq_true, Bool.and_eq_true, List.isEmpty_iff] at ok
    rcases ok with none_ | ⟨⟨nodup, params⟩, ok⟩
    · rw [none_]
      exact fun r mem => nomatch mem
    · refine ranges_of_ok holds.facts (fun r mem => ?_) ok
      have isParam := List.all_eq_true.mp params r mem
      exact passed_bind holds _ (by simpa using arity) nodup fun out => absurd (isParam.symm.trans out) (by decide)
  rw [needAt, if_pos inside, noTurns, label]
  rfl

end LeanSVM.Compiler.AllocBound

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.AllocBound."
