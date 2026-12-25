import LeanSVM.Compiler.MeaningNodes

/-!
The arithmetic and comparison nodes (lean-svm#173): what each fixed-width operation of the lowered code means, in
Lean's own operator on that width. A value of a narrow type is held zero-extended. None of the
lemmas has a side condition: division and remainder by zero, and shifts by the width or more, are
what Lean's operator does.
-/

set_option autoImplicit false

namespace LeanSVM.Compiler.Meaning

open LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics

section Arith

variable {m : MonoProgram} {ro : MonoRodata} {call : Calls}
variable {l : Vars} {J : Jps} {mc : MonoMach} {B : MonoCode}

theorem apply_unop {fn : Lean.Name} {a : UInt64} {f : UInt64 → UInt64} (hd : findDecl m fn = none)
    (hf : scalarUnOps.lookup fn = some f) :
    applyFn m ro call fn [.scalar a] = fun mc => some (.scalar (f a), mc) := by
  funext mc
  simp only [applyFn, hd, evalPrim, hf]

/-! ### Nodes -/

theorem rhs_two {fn : Lean.Name} {a b : MonoVar} {x y : UInt64} {r : M}
    (hr : applyFn m ro call fn [.scalar x, .scalar y] = r) (ha : look l a = some (.scalar x))
    (hb : look l b = some (.scalar y)) : denoteRhs m ro call l (.app fn [.var a, .var b]) = r := by
  rw [rhs_app]
  simp only [atoms, atom, ha, hb]
  exact hr

theorem node_two {v a b : MonoVar} {fn : Lean.Name} {x y z : UInt64} {g : M}
    (hr : applyFn m ro call fn [.scalar x, .scalar y] = fun mc => some (.scalar z, mc))
    (ha : look l a = some (.scalar x)) (hb : look l b = some (.scalar y))
    (h : denote m ro call B ((v, .scalar z) :: l) J mc = g mc) :
    denote m ro call (.letBind v (.app fn [.var a, .var b]) B) l J mc = g mc := by
  simp only [denote, rhs_two hr ha hb, M.bind]
  exact h

theorem node_one {v a : MonoVar} {fn : Lean.Name} {x z : UInt64} {g : M}
    (hr : applyFn m ro call fn [.scalar x] = fun mc => some (.scalar z, mc))
    (ha : look l a = some (.scalar x))
    (h : denote m ro call B ((v, .scalar z) :: l) J mc = g mc) :
    denote m ro call (.letBind v (.app fn [.var a]) B) l J mc = g mc := by
  have hr' : denoteRhs m ro call l (.app fn [.var a]) = fun mc => some (.scalar z, mc) := by
    rw [rhs_app]
    simp only [atoms, atom, ha]
    exact hr
  simp only [denote, hr', M.bind]
  exact h

/-- A match on the outcome of a comparison. -/
theorem node_if {α : Type} {enc : α → MonoVal} {v : MonoVar} {c : Prop} [Decidable c] {g1 g0 : SolanaM α}
    {B0 B1 : MonoCode} (hv : look l v = some (.scalar (boolW (decide c))))
    (h1 : c → denote m ro call B1 l J mc = liftStep enc g1 mc)
    (h0 : ¬c → denote m ro call B0 l J mc = liftStep enc g0 mc) :
    denote m ro call (.cases v [(0, [], B0), (1, [], B1)] none) l J mc
      = liftStep enc (if c then g1 else g0) mc := by
  simp only [denote, hv, scrutinee, alts_bool]
  by_cases e : c
  · simp only [e, decide_true, ↓reduceIte]
    exact h1 e
  · simp only [e, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact h0 e

/-! ### `UInt64` -/

theorem apply_mul64 {a b : UInt64} (hd : findDecl m `UInt64.mul = none) :
    applyFn m ro call `UInt64.mul [.scalar a, .scalar b] = fun mc => some (.scalar (a * b), mc) := by
  rw [apply_binop m ro call (f := fun x y => (x * y) &&& 0xFFFFFFFFFFFFFFFF) hd rfl]
  simp only [and_all_ones]

theorem apply_div64 {a b : UInt64} (hd : findDecl m `UInt64.div = none) :
    applyFn m ro call `UInt64.div [.scalar a, .scalar b] = fun mc => some (.scalar (a / b), mc) := by
  rw [apply_binop m ro call
    (f := fun x y => (x &&& 0xFFFFFFFFFFFFFFFF) / (y &&& 0xFFFFFFFFFFFFFFFF)) hd rfl]
  simp only [and_all_ones]

theorem apply_mod64 {a b : UInt64} (hd : findDecl m `UInt64.mod = none) :
    applyFn m ro call `UInt64.mod [.scalar a, .scalar b] = fun mc => some (.scalar (a % b), mc) := by
  rw [apply_binop m ro call
    (f := fun x y => (x &&& 0xFFFFFFFFFFFFFFFF) % (y &&& 0xFFFFFFFFFFFFFFFF)) hd rfl]
  simp only [and_all_ones]

theorem apply_lor64 {a b : UInt64} (hd : findDecl m `UInt64.lor = none) :
    applyFn m ro call `UInt64.lor [.scalar a, .scalar b] = fun mc => some (.scalar (a ||| b), mc) := by
  rw [apply_binop m ro call (f := fun x y => (x ||| y) &&& 0xFFFFFFFFFFFFFFFF) hd rfl]
  simp only [and_all_ones]

theorem apply_xor64 {a b : UInt64} (hd : findDecl m `UInt64.xor = none) :
    applyFn m ro call `UInt64.xor [.scalar a, .scalar b] = fun mc => some (.scalar (a ^^^ b), mc) := by
  rw [apply_binop m ro call (f := fun x y => (x ^^^ y) &&& 0xFFFFFFFFFFFFFFFF) hd rfl]
  simp only [and_all_ones]

private theorem shl_count (a b : UInt64) : a <<< (b &&& 63) = a <<< b := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_shiftLeft, UInt64.toNat_shiftLeft, UInt64.toNat_and,
    show (63 : UInt64).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp

private theorem shr_count (a b : UInt64) : a >>> (b &&& 63) = a >>> b := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_shiftRight, UInt64.toNat_shiftRight, UInt64.toNat_and,
    show (63 : UInt64).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp

theorem apply_shiftLeft64 {a b : UInt64} (hd : findDecl m `UInt64.shiftLeft = none) :
    applyFn m ro call `UInt64.shiftLeft [.scalar a, .scalar b]
      = fun mc => some (.scalar (a <<< b), mc) := by
  rw [apply_binop m ro call
    (f := fun x y => ((x &&& 0xFFFFFFFFFFFFFFFF) <<< (y &&& 63)) &&& 0xFFFFFFFFFFFFFFFF) hd rfl]
  simp only [and_all_ones, shl_count]

theorem apply_shiftRight64 {a b : UInt64} (hd : findDecl m `UInt64.shiftRight = none) :
    applyFn m ro call `UInt64.shiftRight [.scalar a, .scalar b]
      = fun mc => some (.scalar (a >>> b), mc) := by
  rw [apply_binop m ro call (f := fun x y => (x &&& 0xFFFFFFFFFFFFFFFF) >>> (y &&& 63)) hd rfl]
  simp only [and_all_ones, shr_count]

/-! ### The narrow widths

One set of statements and proofs, written once and elaborated for each of `UInt8`, `UInt16` and
`UInt32`. -/

set_option hygiene false in
local macro "narrow_width" T:ident bits:num mask:num shmask:num log:num : command => do
  let n (s : String) := Lean.mkIdent (Lean.Name.mkSimple s!"{s}{bits.getNat}")
  let q (s : String) : Lean.Term := Lean.quote (T.getId ++ Lean.Name.mkSimple s)
  let t (s : String) := Lean.mkIdent (T.getId ++ Lean.Name.mkSimple s)
  `(
  private theorem $(n "lt") (c : $T) : c.toNat < 2 ^ $bits := $(t "toNat_lt") c

  private theorem $(n "keep") (c : $T) : c.toUInt64 &&& $mask = c.toUInt64 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and, show ($mask : UInt64).toNat = 2 ^ $bits - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, $(t "toNat_toUInt64"):ident]
    exact Nat.mod_eq_of_lt ($(n "lt") c)

  private theorem $(n "cut") (w : UInt64) (c : $T) (h : w.toNat % 2 ^ $bits = c.toNat) :
      w &&& $mask = c.toUInt64 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and, show ($mask : UInt64).toNat = 2 ^ $bits - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, $(t "toNat_toUInt64"):ident]
    exact h

  theorem $(n "apply_add") {a b : $T} (hd : findDecl m $(q "add") = none) :
      applyFn m ro call $(q "add") [.scalar a.toUInt64, .scalar b.toUInt64]
        = fun mc => some (.scalar (a + b).toUInt64, mc) := by
    rw [apply_binop m ro call (f := fun x y => (x + y) &&& $mask) hd rfl]
    have h : (a.toUInt64 + b.toUInt64) &&& $mask = (a + b).toUInt64 := by
      refine $(n "cut") _ _ ?_
      have ha := $(n "lt") a
      have hb := $(n "lt") b
      rw [UInt64.toNat_add, $(t "toNat_add"):ident, $(t "toNat_toUInt64"):ident,
        $(t "toNat_toUInt64"):ident]
      omega
    simp only [h]

  theorem $(n "apply_sub") {a b : $T} (hd : findDecl m $(q "sub") = none) :
      applyFn m ro call $(q "sub") [.scalar a.toUInt64, .scalar b.toUInt64]
        = fun mc => some (.scalar (a - b).toUInt64, mc) := by
    rw [apply_binop m ro call (f := fun x y => (x - y) &&& $mask) hd rfl]
    have h : (a.toUInt64 - b.toUInt64) &&& $mask = (a - b).toUInt64 := by
      refine $(n "cut") _ _ ?_
      have ha := $(n "lt") a
      have hb := $(n "lt") b
      rw [UInt64.toNat_sub, $(t "toNat_sub"):ident, $(t "toNat_toUInt64"):ident,
        $(t "toNat_toUInt64"):ident]
      omega
    simp only [h]

  theorem $(n "apply_mul") {a b : $T} (hd : findDecl m $(q "mul") = none) :
      applyFn m ro call $(q "mul") [.scalar a.toUInt64, .scalar b.toUInt64]
        = fun mc => some (.scalar (a * b).toUInt64, mc) := by
    rw [apply_binop m ro call (f := fun x y => (x * y) &&& $mask) hd rfl]
    have h : (a.toUInt64 * b.toUInt64) &&& $mask = (a * b).toUInt64 := by
      refine $(n "cut") _ _ ?_
      rw [UInt64.toNat_mul, $(t "toNat_mul"):ident, $(t "toNat_toUInt64"):ident,
        $(t "toNat_toUInt64"):ident]
      exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by decide : $bits ≤ 64))
    simp only [h]

  theorem $(n "apply_div") {a b : $T} (hd : findDecl m $(q "div") = none) :
      applyFn m ro call $(q "div") [.scalar a.toUInt64, .scalar b.toUInt64]
        = fun mc => some (.scalar (a / b).toUInt64, mc) := by
    rw [apply_binop m ro call (f := fun x y => (x &&& $mask) / (y &&& $mask)) hd rfl]
    have h : a.toUInt64 / b.toUInt64 = (a / b).toUInt64 := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_div, $(t "toNat_toUInt64"):ident, $(t "toNat_toUInt64"):ident,
        $(t "toNat_toUInt64"):ident, $(t "toNat_div"):ident]
    simp only [$(n "keep"):ident, h]

  theorem $(n "apply_mod") {a b : $T} (hd : findDecl m $(q "mod") = none) :
      applyFn m ro call $(q "mod") [.scalar a.toUInt64, .scalar b.toUInt64]
        = fun mc => some (.scalar (a % b).toUInt64, mc) := by
    rw [apply_binop m ro call (f := fun x y => (x &&& $mask) % (y &&& $mask)) hd rfl]
    have h : a.toUInt64 % b.toUInt64 = (a % b).toUInt64 := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_mod, $(t "toNat_toUInt64"):ident, $(t "toNat_toUInt64"):ident,
        $(t "toNat_toUInt64"):ident, $(t "toNat_mod"):ident]
    simp only [$(n "keep"):ident, h]

  theorem $(n "apply_land") {a b : $T} (hd : findDecl m $(q "land") = none) :
      applyFn m ro call $(q "land") [.scalar a.toUInt64, .scalar b.toUInt64]
        = fun mc => some (.scalar (a &&& b).toUInt64, mc) := by
    rw [apply_binop m ro call (f := fun x y => x &&& y &&& $mask) hd rfl]
    have h : a.toUInt64 &&& b.toUInt64 &&& $mask = (a &&& b).toUInt64 := by
      refine $(n "cut") _ _ ?_
      rw [UInt64.toNat_and, $(t "toNat_and"):ident, $(t "toNat_toUInt64"):ident,
        $(t "toNat_toUInt64"):ident]
      exact Nat.mod_eq_of_lt (Nat.and_lt_two_pow _ ($(n "lt") b))
    simp only [h]

  theorem $(n "apply_lor") {a b : $T} (hd : findDecl m $(q "lor") = none) :
      applyFn m ro call $(q "lor") [.scalar a.toUInt64, .scalar b.toUInt64]
        = fun mc => some (.scalar (a ||| b).toUInt64, mc) := by
    rw [apply_binop m ro call (f := fun x y => (x ||| y) &&& $mask) hd rfl]
    have h : (a.toUInt64 ||| b.toUInt64) &&& $mask = (a ||| b).toUInt64 := by
      refine $(n "cut") _ _ ?_
      rw [UInt64.toNat_or, $(t "toNat_or"):ident, $(t "toNat_toUInt64"):ident,
        $(t "toNat_toUInt64"):ident]
      exact Nat.mod_eq_of_lt (Nat.or_lt_two_pow ($(n "lt") a) ($(n "lt") b))
    simp only [h]

  theorem $(n "apply_xor") {a b : $T} (hd : findDecl m $(q "xor") = none) :
      applyFn m ro call $(q "xor") [.scalar a.toUInt64, .scalar b.toUInt64]
        = fun mc => some (.scalar (a ^^^ b).toUInt64, mc) := by
    rw [apply_binop m ro call (f := fun x y => (x ^^^ y) &&& $mask) hd rfl]
    have h : (a.toUInt64 ^^^ b.toUInt64) &&& $mask = (a ^^^ b).toUInt64 := by
      refine $(n "cut") _ _ ?_
      rw [UInt64.toNat_xor, $(t "toNat_xor"):ident, $(t "toNat_toUInt64"):ident,
        $(t "toNat_toUInt64"):ident]
      exact Nat.mod_eq_of_lt (Nat.xor_lt_two_pow ($(n "lt") a) ($(n "lt") b))
    simp only [h]

  private theorem $(n "count") (b : $T) : (b.toUInt64 &&& $shmask).toNat % 64 = b.toNat % $bits := by
    rw [UInt64.toNat_and, show ($shmask : UInt64).toNat = 2 ^ $log - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, $(t "toNat_toUInt64"):ident]
    omega

  theorem $(n "apply_shiftLeft") {a b : $T} (hd : findDecl m $(q "shiftLeft") = none) :
      applyFn m ro call $(q "shiftLeft") [.scalar a.toUInt64, .scalar b.toUInt64]
        = fun mc => some (.scalar (a <<< b).toUInt64, mc) := by
    rw [apply_binop m ro call
      (f := fun x y => ((x &&& $mask) <<< (y &&& $shmask)) &&& $mask) hd rfl]
    have h : (a.toUInt64 <<< (b.toUInt64 &&& $shmask)) &&& $mask = (a <<< b).toUInt64 := by
      refine $(n "cut") _ _ ?_
      rw [UInt64.toNat_shiftLeft, $(t "toNat_shiftLeft"):ident, $(n "count"):ident,
        $(t "toNat_toUInt64"):ident]
      exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by decide : $bits ≤ 64))
    simp only [$(n "keep"):ident, h]

  theorem $(n "apply_shiftRight") {a b : $T} (hd : findDecl m $(q "shiftRight") = none) :
      applyFn m ro call $(q "shiftRight") [.scalar a.toUInt64, .scalar b.toUInt64]
        = fun mc => some (.scalar (a >>> b).toUInt64, mc) := by
    rw [apply_binop m ro call (f := fun x y => (x &&& $mask) >>> (y &&& $shmask)) hd rfl]
    have h : a.toUInt64 >>> (b.toUInt64 &&& $shmask) = (a >>> b).toUInt64 := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_shiftRight, $(n "count"):ident, $(t "toNat_toUInt64"):ident,
        $(t "toNat_toUInt64"):ident, $(t "toNat_shiftRight"):ident]
    simp only [$(n "keep"):ident, h]

  private theorem $(n "beq") (a b : $T) : (a.toUInt64 == b.toUInt64) = decide (a = b) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, $(t "toNat_toUInt64"):ident,
      $(t "toNat_toUInt64"):ident, $(t "toNat_inj"):ident]

  theorem $(n "apply_decLt") {a b : $T} (hd : findDecl m $(q "decLt") = none) :
      applyFn m ro call $(q "decLt") [.scalar a.toUInt64, .scalar b.toUInt64]
        = fun mc => some (.scalar (boolW (decide (a < b))), mc) := by
    rw [apply_binop m ro call (f := fun x y => boolW (decide ((x &&& $mask) < (y &&& $mask)))) hd rfl]
    have h : (a.toUInt64 < b.toUInt64) = (a < b) := by
      rw [UInt64.lt_iff_toNat_lt, $(t "lt_iff_toNat_lt"):ident, $(t "toNat_toUInt64"):ident,
        $(t "toNat_toUInt64"):ident]
    simp only [$(n "keep"):ident, h]

  theorem $(n "apply_decLe") {a b : $T} (hd : findDecl m $(q "decLe") = none) :
      applyFn m ro call $(q "decLe") [.scalar a.toUInt64, .scalar b.toUInt64]
        = fun mc => some (.scalar (boolW (decide (a ≤ b))), mc) := by
    rw [apply_binop m ro call (f := fun x y => boolW (decide ((x &&& $mask) ≤ (y &&& $mask)))) hd rfl]
    have h : (a.toUInt64 ≤ b.toUInt64) = (a ≤ b) := by
      rw [UInt64.le_iff_toNat_le, $(t "le_iff_toNat_le"):ident, $(t "toNat_toUInt64"):ident,
        $(t "toNat_toUInt64"):ident]
    simp only [$(n "keep"):ident, h]
  )

narrow_width UInt8 8 0xFF 7 3
narrow_width UInt16 16 0xFFFF 15 4
narrow_width UInt32 32 0xFFFFFFFF 31 5

theorem apply_decEq16 {a b : UInt16} (hd : findDecl m `UInt16.decEq = none) :
    applyFn m ro call `UInt16.decEq [.scalar a.toUInt64, .scalar b.toUInt64]
      = fun mc => some (.scalar (boolW (decide (a = b))), mc) := by
  rw [apply_binop m ro call (f := fun x y => boolW ((x &&& 0xFFFF) == (y &&& 0xFFFF))) hd rfl]
  simp only [keep16, beq16]

theorem apply_decEq32 {a b : UInt32} (hd : findDecl m `UInt32.decEq = none) :
    applyFn m ro call `UInt32.decEq [.scalar a.toUInt64, .scalar b.toUInt64]
      = fun mc => some (.scalar (boolW (decide (a = b))), mc) := by
  rw [apply_binop m ro call (f := fun x y => boolW ((x &&& 0xFFFFFFFF) == (y &&& 0xFFFFFFFF))) hd rfl]
  simp only [keep32, beq32]

/-! ### Conversions between widths -/

theorem apply_8to16 {a : UInt8} (hd : findDecl m `UInt8.toUInt16 = none) :
    applyFn m ro call `UInt8.toUInt16 [.scalar a.toUInt64] = fun mc => some (.scalar (a.toUInt16.toUInt64), mc) := by
  rw [apply_unop (f := fun x => x &&& 0xFF &&& 0xFFFF) hd rfl]
  have h : a.toUInt64 &&& 0xFF &&& 0xFFFF = a.toUInt16.toUInt64 := by
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_and, show (0xFF : UInt64).toNat = 2 ^ 8 - 1 from rfl,
      show (0xFFFF : UInt64).toNat = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      UInt8.toNat_toUInt64, UInt16.toNat_toUInt64, UInt8.toNat_toUInt16]
    have := UInt8.toNat_lt a
    omega
  simp only [h]

theorem apply_8to32 {a : UInt8} (hd : findDecl m `UInt8.toUInt32 = none) :
    applyFn m ro call `UInt8.toUInt32 [.scalar a.toUInt64] = fun mc => some (.scalar (a.toUInt32.toUInt64), mc) := by
  rw [apply_unop (f := fun x => x &&& 0xFF &&& 0xFFFFFFFF) hd rfl]
  have h : a.toUInt64 &&& 0xFF &&& 0xFFFFFFFF = a.toUInt32.toUInt64 := by
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_and, show (0xFF : UInt64).toNat = 2 ^ 8 - 1 from rfl,
      show (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      UInt8.toNat_toUInt64, UInt32.toNat_toUInt64, UInt8.toNat_toUInt32]
    have := UInt8.toNat_lt a
    omega
  simp only [h]

theorem apply_8to64 {a : UInt8} (hd : findDecl m `UInt8.toUInt64 = none) :
    applyFn m ro call `UInt8.toUInt64 [.scalar a.toUInt64] = fun mc => some (.scalar (a.toUInt64), mc) := by
  rw [apply_unop (f := fun x => x &&& 0xFF &&& 0xFFFFFFFFFFFFFFFF) hd rfl]
  have h : a.toUInt64 &&& 0xFF &&& 0xFFFFFFFFFFFFFFFF = a.toUInt64 := by
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_and, show (0xFF : UInt64).toNat = 2 ^ 8 - 1 from rfl,
      show (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      UInt8.toNat_toUInt64, UInt8.toNat_toUInt64]
    have := UInt8.toNat_lt a
    omega
  simp only [h]

theorem apply_16to8 {a : UInt16} (hd : findDecl m `UInt16.toUInt8 = none) :
    applyFn m ro call `UInt16.toUInt8 [.scalar a.toUInt64] = fun mc => some (.scalar (a.toUInt8.toUInt64), mc) := by
  rw [apply_unop (f := fun x => x &&& 0xFFFF &&& 0xFF) hd rfl]
  have h : a.toUInt64 &&& 0xFFFF &&& 0xFF = a.toUInt8.toUInt64 := by
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_and, show (0xFFFF : UInt64).toNat = 2 ^ 16 - 1 from rfl,
      show (0xFF : UInt64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      UInt16.toNat_toUInt64, UInt8.toNat_toUInt64, UInt16.toNat_toUInt8]
    have := UInt16.toNat_lt a
    omega
  simp only [h]

theorem apply_16to32 {a : UInt16} (hd : findDecl m `UInt16.toUInt32 = none) :
    applyFn m ro call `UInt16.toUInt32 [.scalar a.toUInt64] = fun mc => some (.scalar (a.toUInt32.toUInt64), mc) := by
  rw [apply_unop (f := fun x => x &&& 0xFFFF &&& 0xFFFFFFFF) hd rfl]
  have h : a.toUInt64 &&& 0xFFFF &&& 0xFFFFFFFF = a.toUInt32.toUInt64 := by
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_and, show (0xFFFF : UInt64).toNat = 2 ^ 16 - 1 from rfl,
      show (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      UInt16.toNat_toUInt64, UInt32.toNat_toUInt64, UInt16.toNat_toUInt32]
    have := UInt16.toNat_lt a
    omega
  simp only [h]

theorem apply_16to64 {a : UInt16} (hd : findDecl m `UInt16.toUInt64 = none) :
    applyFn m ro call `UInt16.toUInt64 [.scalar a.toUInt64] = fun mc => some (.scalar (a.toUInt64), mc) := by
  rw [apply_unop (f := fun x => x &&& 0xFFFF &&& 0xFFFFFFFFFFFFFFFF) hd rfl]
  have h : a.toUInt64 &&& 0xFFFF &&& 0xFFFFFFFFFFFFFFFF = a.toUInt64 := by
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_and, show (0xFFFF : UInt64).toNat = 2 ^ 16 - 1 from rfl,
      show (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      UInt16.toNat_toUInt64, UInt16.toNat_toUInt64]
    have := UInt16.toNat_lt a
    omega
  simp only [h]

theorem apply_32to8 {a : UInt32} (hd : findDecl m `UInt32.toUInt8 = none) :
    applyFn m ro call `UInt32.toUInt8 [.scalar a.toUInt64] = fun mc => some (.scalar (a.toUInt8.toUInt64), mc) := by
  rw [apply_unop (f := fun x => x &&& 0xFFFFFFFF &&& 0xFF) hd rfl]
  have h : a.toUInt64 &&& 0xFFFFFFFF &&& 0xFF = a.toUInt8.toUInt64 := by
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_and, show (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 from rfl,
      show (0xFF : UInt64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      UInt32.toNat_toUInt64, UInt8.toNat_toUInt64, UInt32.toNat_toUInt8]
    have := UInt32.toNat_lt a
    omega
  simp only [h]

theorem apply_32to16 {a : UInt32} (hd : findDecl m `UInt32.toUInt16 = none) :
    applyFn m ro call `UInt32.toUInt16 [.scalar a.toUInt64] = fun mc => some (.scalar (a.toUInt16.toUInt64), mc) := by
  rw [apply_unop (f := fun x => x &&& 0xFFFFFFFF &&& 0xFFFF) hd rfl]
  have h : a.toUInt64 &&& 0xFFFFFFFF &&& 0xFFFF = a.toUInt16.toUInt64 := by
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_and, show (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 from rfl,
      show (0xFFFF : UInt64).toNat = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      UInt32.toNat_toUInt64, UInt16.toNat_toUInt64, UInt32.toNat_toUInt16]
    have := UInt32.toNat_lt a
    omega
  simp only [h]

theorem apply_32to64 {a : UInt32} (hd : findDecl m `UInt32.toUInt64 = none) :
    applyFn m ro call `UInt32.toUInt64 [.scalar a.toUInt64] = fun mc => some (.scalar (a.toUInt64), mc) := by
  rw [apply_unop (f := fun x => x &&& 0xFFFFFFFF &&& 0xFFFFFFFFFFFFFFFF) hd rfl]
  have h : a.toUInt64 &&& 0xFFFFFFFF &&& 0xFFFFFFFFFFFFFFFF = a.toUInt64 := by
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_and, show (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 from rfl,
      show (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      UInt32.toNat_toUInt64, UInt32.toNat_toUInt64]
    have := UInt32.toNat_lt a
    omega
  simp only [h]

theorem apply_64to8 {a : UInt64} (hd : findDecl m `UInt64.toUInt8 = none) :
    applyFn m ro call `UInt64.toUInt8 [.scalar a] = fun mc => some (.scalar (a.toUInt8.toUInt64), mc) := by
  rw [apply_unop (f := fun x => x &&& 0xFFFFFFFFFFFFFFFF &&& 0xFF) hd rfl]
  have h : a &&& 0xFFFFFFFFFFFFFFFF &&& 0xFF = a.toUInt8.toUInt64 := by
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_and, show (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 from rfl,
      show (0xFF : UInt64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      UInt8.toNat_toUInt64, UInt64.toNat_toUInt8]
    have := UInt64.toNat_lt a
    omega
  simp only [h]

theorem apply_64to16 {a : UInt64} (hd : findDecl m `UInt64.toUInt16 = none) :
    applyFn m ro call `UInt64.toUInt16 [.scalar a] = fun mc => some (.scalar (a.toUInt16.toUInt64), mc) := by
  rw [apply_unop (f := fun x => x &&& 0xFFFFFFFFFFFFFFFF &&& 0xFFFF) hd rfl]
  have h : a &&& 0xFFFFFFFFFFFFFFFF &&& 0xFFFF = a.toUInt16.toUInt64 := by
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_and, show (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 from rfl,
      show (0xFFFF : UInt64).toNat = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      UInt16.toNat_toUInt64, UInt64.toNat_toUInt16]
    have := UInt64.toNat_lt a
    omega
  simp only [h]

theorem apply_64to32 {a : UInt64} (hd : findDecl m `UInt64.toUInt32 = none) :
    applyFn m ro call `UInt64.toUInt32 [.scalar a] = fun mc => some (.scalar (a.toUInt32.toUInt64), mc) := by
  rw [apply_unop (f := fun x => x &&& 0xFFFFFFFFFFFFFFFF &&& 0xFFFFFFFF) hd rfl]
  have h : a &&& 0xFFFFFFFFFFFFFFFF &&& 0xFFFFFFFF = a.toUInt32.toUInt64 := by
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_and, show (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 from rfl,
      show (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      UInt32.toNat_toUInt64, UInt64.toNat_toUInt32]
    have := UInt64.toNat_lt a
    omega
  simp only [h]

end Arith

end LeanSVM.Compiler.Meaning
