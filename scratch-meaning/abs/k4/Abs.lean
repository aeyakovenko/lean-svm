import World

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

open LeanSVM LeanSVM.Compiler.LowerSource LeanSVM.Compiler.LowerSemantics
open LeanSVM.Compiler.Meaning

def code20 : MonoCode :=
 (.letBind 23 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 24)))
 (.letBind 24 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `UInt64.add
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 0, LeanSVM.Compiler.LowerSource.MonoAtom.var 23])
 (.letBind 25 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `LeanSVM.rawStoreU64
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 24,
   LeanSVM.Compiler.LowerSource.MonoAtom.var 21,
   LeanSVM.Compiler.LowerSource.MonoAtom.var 22])
 (.cases 25 [(0, [26, 27], (.letBind 28 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 6)))
 (.letBind 29 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `UInt64.decEq
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 3, LeanSVM.Compiler.LowerSource.MonoAtom.var 28])
 (.cases 29 [(0, [], (.jmp 16 [LeanSVM.Compiler.LowerSource.MonoAtom.var 24,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 10,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 27])), (1, [], (.letBind 30 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 32)))
 (.letBind 31 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `UInt64.add
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 0, LeanSVM.Compiler.LowerSource.MonoAtom.var 30])
 (.letBind 32 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `LeanSVM.rawLoadU64
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 31, LeanSVM.Compiler.LowerSource.MonoAtom.var 27])
 (.cases 32 [(0, [33, 34], (.jmp 16 [LeanSVM.Compiler.LowerSource.MonoAtom.var 24,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 33,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 34])), (1, [33, 34], .unreach)] none)))))] none)))), (1, [26, 27], .unreach)] none))))

def code16 : MonoCode :=
 (.letBind 20 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 40)))
 (.letBind 21 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `UInt64.add
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 0, LeanSVM.Compiler.LowerSource.MonoAtom.var 20])
 (.letBind 22 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `LeanSVM.rawStoreU64
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 21,
   LeanSVM.Compiler.LowerSource.MonoAtom.var 18,
   LeanSVM.Compiler.LowerSource.MonoAtom.var 19])
 (.cases 22 [(0, [23, 24], (.letBind 25 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 7)))
 (.letBind 26 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `UInt64.decEq
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 3, LeanSVM.Compiler.LowerSource.MonoAtom.var 25])
 (.cases 26 [(0, [], (.jmp 11 [LeanSVM.Compiler.LowerSource.MonoAtom.var 21,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 17,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 10,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 24])), (1, [], (.letBind 27 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 48)))
 (.letBind 28 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `UInt64.add
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 0, LeanSVM.Compiler.LowerSource.MonoAtom.var 27])
 (.letBind 29 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `LeanSVM.rawLoadU64
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 28, LeanSVM.Compiler.LowerSource.MonoAtom.var 24])
 (.cases 29 [(0, [30, 31], (.jmp 11 [LeanSVM.Compiler.LowerSource.MonoAtom.var 21,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 17,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 30,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 31])), (1, [30, 31], .unreach)] none)))))] none)))), (1, [23, 24], .unreach)] none))))

def code11 : MonoCode :=
 (.letBind 16 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 56)))
 (.letBind 17 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `UInt64.add
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 0, LeanSVM.Compiler.LowerSource.MonoAtom.var 16])
 (.letBind 18 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `LeanSVM.rawStoreU64
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 17,
   LeanSVM.Compiler.LowerSource.MonoAtom.var 14,
   LeanSVM.Compiler.LowerSource.MonoAtom.var 15])
 (.cases 18 [(0, [19, 20], (.letBind 21 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 8)))
 (.letBind 22 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `UInt64.decEq
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 3, LeanSVM.Compiler.LowerSource.MonoAtom.var 21])
 (.cases 22 [(0, [], (.jmp 5 [LeanSVM.Compiler.LowerSource.MonoAtom.var 12,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 13,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 10,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 20])), (1, [], (.letBind 23 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 64)))
 (.letBind 24 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `UInt64.add
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 0, LeanSVM.Compiler.LowerSource.MonoAtom.var 23])
 (.letBind 25 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `LeanSVM.rawLoadU64
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 24, LeanSVM.Compiler.LowerSource.MonoAtom.var 20])
 (.cases 25 [(0, [26, 27], (.jmp 5 [LeanSVM.Compiler.LowerSource.MonoAtom.var 12,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 13,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 26,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 27])), (1, [26, 27], .unreach)] none)))))] none)))), (1, [19, 20], .unreach)] none))))

def code5 : MonoCode :=
 (.letBind 10 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 72)))
 (.letBind 11 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `UInt64.add
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 0, LeanSVM.Compiler.LowerSource.MonoAtom.var 10])
 (.letBind 12 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `LeanSVM.rawStoreU64
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 11,
   LeanSVM.Compiler.LowerSource.MonoAtom.var 8,
   LeanSVM.Compiler.LowerSource.MonoAtom.var 9])
 (.cases 12 [(0, [13, 14], (.letBind 15 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `Spike.bump
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 7, LeanSVM.Compiler.LowerSource.MonoAtom.var 14])
 (.cases 15 [(0, [16, 17], (.letBind 18 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 32)))
 (.letBind 19 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `UInt64.add
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 0, LeanSVM.Compiler.LowerSource.MonoAtom.var 18])
 (.letBind 20 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `Spike.bump
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 19, LeanSVM.Compiler.LowerSource.MonoAtom.var 17])
 (.cases 20 [(0, [21, 22], (.letBind 23 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 64)))
 (.letBind 24 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `UInt64.add
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 0, LeanSVM.Compiler.LowerSource.MonoAtom.var 23])
 (.letBind 25 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 7)))
 (.letBind 26 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `UInt64.land
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 3, LeanSVM.Compiler.LowerSource.MonoAtom.var 25])
 (.letBind 27 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 0)))
 (.letBind 28 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `Spike.sum
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 24,
   LeanSVM.Compiler.LowerSource.MonoAtom.var 26,
   LeanSVM.Compiler.LowerSource.MonoAtom.var 27,
   LeanSVM.Compiler.LowerSource.MonoAtom.var 22])
 (.cases 28 [(0, [29, 30], (.letBind 31 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `LeanSVM.rawStoreU64
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 6,
   LeanSVM.Compiler.LowerSource.MonoAtom.var 29,
   LeanSVM.Compiler.LowerSource.MonoAtom.var 30])
 (.ret 31))), (1, [29, 30], .unreach)] none)))))))), (1, [21, 22], (.ret 20))] none))))), (1, [16, 17], (.ret 15))] none))), (1, [13, 14], .unreach)] none))))

def codeEntry : MonoCode :=
 (.letBind 1 (LeanSVM.Compiler.LowerSource.MonoRhs.atom (LeanSVM.Compiler.LowerSource.MonoAtom.erased))
 (.letBind 2 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `LeanSVM.rawLoadU64
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 0, LeanSVM.Compiler.LowerSource.MonoAtom.var 1])
 (.cases 2 [(0, [3, 4], (.jp 5 [6, 7, 8, 9] code5
 (.letBind 10 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 3)))
 (.jp 11 [12, 13, 14, 15] code11
 (.jp 16 [17, 18, 19] code16
 (.jp 20 [21, 22] code20
 (.letBind 23 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 5)))
 (.letBind 24 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `UInt64.decEq
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 3, LeanSVM.Compiler.LowerSource.MonoAtom.var 23])
 (.cases 24 [(0, [], (.jmp 20 [LeanSVM.Compiler.LowerSource.MonoAtom.var 10, LeanSVM.Compiler.LowerSource.MonoAtom.var 4])), (1, [], (.letBind 25 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 16)))
 (.letBind 26 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `UInt64.add
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 0, LeanSVM.Compiler.LowerSource.MonoAtom.var 25])
 (.letBind 27 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `LeanSVM.rawLoadU64
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 26, LeanSVM.Compiler.LowerSource.MonoAtom.var 4])
 (.cases 27 [(0, [28, 29], (.jmp 20 [LeanSVM.Compiler.LowerSource.MonoAtom.var 28, LeanSVM.Compiler.LowerSource.MonoAtom.var 29])), (1, [28, 29], .unreach)] none)))))] none))))))))), (1, [3, 4], .unreach)] none)))

def K5 (o : Ops) (p x3 x6 x7 x8 : UInt64) : o.S Unit :=
  o.sbind (o.store (o.add p 72) x8) fun _ =>
  o.sbind (o.bump x7) fun _ =>
  o.sbind (o.bump (o.add p 32)) fun _ =>
  o.sbind (o.sum (o.add p 64) (o.land x3 7) 0) fun x29 =>
  (o.store x6 x29)

def K11 (o : Ops) (p x3 x12 x13 x14 : UInt64) : o.S Unit :=
  o.sbind (o.store (o.add p 56) x14) fun _ =>
  if o.eq x3 8 then
  (o.sbind (o.load (o.add p 64)) fun x26 =>
  (K5 o p x3 x12 x13 x26))
  else
  ((K5 o p x3 x12 x13 3))

def K16 (o : Ops) (p x3 x17 x18 : UInt64) : o.S Unit :=
  o.sbind (o.store (o.add p 40) x18) fun _ =>
  if o.eq x3 7 then
  (o.sbind (o.load (o.add p 48)) fun x30 =>
  (K11 o p x3 (o.add p 40) x17 x30))
  else
  ((K11 o p x3 (o.add p 40) x17 3))

def K20 (o : Ops) (p x3 x21 : UInt64) : o.S Unit :=
  o.sbind (o.store (o.add p 24) x21) fun _ =>
  if o.eq x3 6 then
  (o.sbind (o.load (o.add p 32)) fun x33 =>
  (K16 o p x3 (o.add p 24) x33))
  else
  ((K16 o p x3 (o.add p 24) 3))

def KEntry (o : Ops) (p : UInt64) : o.S Unit :=
  o.sbind (o.load p) fun x3 =>
  if o.eq x3 5 then
  (o.sbind (o.load (o.add p 16)) fun x28 =>
  (K20 o p x3 x28))
  else
  ((K20 o p x3 3))

abbrev env5 (o : Ops) (p x3 : UInt64) : Vars :=
  [(4, .erased), (3, (.scalar x3)), (2, (.ctor 0 [.scalar x3, .erased])), (1, .erased), (0, (.scalar p))]

abbrev J5 (W : World) (p x3 : UInt64) : GJps W.I :=
  []

abbrev env11 (o : Ops) (p x3 : UInt64) : Vars :=
  [(10, (.scalar 3)), (4, .erased), (3, (.scalar x3)), (2, (.ctor 0 [.scalar x3, .erased])), (1, .erased), (0, (.scalar p))]

abbrev J11 (W : World) (p x3 : UInt64) : GJps W.I :=
  [(5, (gjoin W.I [6, 7, 8, 9] code5 (env5 W.o p x3) (J5 W p x3)))]

abbrev env16 (o : Ops) (p x3 : UInt64) : Vars :=
  [(10, (.scalar 3)), (4, .erased), (3, (.scalar x3)), (2, (.ctor 0 [.scalar x3, .erased])), (1, .erased), (0, (.scalar p))]

abbrev J16 (W : World) (p x3 : UInt64) : GJps W.I :=
  [(11, (gjoin W.I [12, 13, 14, 15] code11 (env11 W.o p x3) (J11 W p x3))), (5, (gjoin W.I [6, 7, 8, 9] code5 (env5 W.o p x3) (J5 W p x3)))]

abbrev env20 (o : Ops) (p x3 : UInt64) : Vars :=
  [(10, (.scalar 3)), (4, .erased), (3, (.scalar x3)), (2, (.ctor 0 [.scalar x3, .erased])), (1, .erased), (0, (.scalar p))]

abbrev J20 (W : World) (p x3 : UInt64) : GJps W.I :=
  [(16, (gjoin W.I [17, 18, 19] code16 (env16 W.o p x3) (J16 W p x3))), (11, (gjoin W.I [12, 13, 14, 15] code11 (env11 W.o p x3) (J11 W p x3))), (5, (gjoin W.I [6, 7, 8, 9] code5 (env5 W.o p x3) (J5 W p x3)))]

theorem join5 (W : World) (p x3 x6 x7 x8 : UInt64) :
    gjoin W.I [6, 7, 8, 9] code5 (env5 W.o p x3) (J5 W p x3)
      [.scalar x6, .scalar x7, .scalar x8, .erased] = W.lift (fun _ => .erased) (K5 W.o p x3 x6 x7 x8) := by
  unfold gjoin code5 env5 J5 K5
  simp only [bindL]
  repeat (any_goals (first
    | refine W.bind_load _ _ _ _ (fun _ => ?_)
    | refine W.bind_store _ _ _ _ _ (fun _ => ?_)
    | refine W.bind_sum _ _ _ _ _ _ (fun _ => ?_)
    | refine W.bind_bump _ _ _ _ (fun _ => ?_) (fun _ => ?_)
    | simp only [gdenote.eq_1, gdenote.eq_3, gdenote.eq_4, gdenote.eq_5, gdenote.eq_6, gdenote_jp, grhs, atoms, atom, look, litVal, scrutinee, bindL, glookup, galts_bool, decide_eq_true_eq,
      W.app_load, W.app_store, W.app_add, W.app_land, W.app_eq, W.app_lt, W.app_bump, W.app_sum, W.bind_val,
      W.bind_ret, ↓reduceIte, Nat.reduceEqDiff, Nat.reduceBEq, Bool.false_eq_true]
    | simp only [galts, bindL, ↓reduceIte, Nat.reduceBEq, Bool.false_eq_true]
    | split))

theorem join11 (W : World) (p x3 x12 x13 x14 : UInt64) :
    gjoin W.I [12, 13, 14, 15] code11 (env11 W.o p x3) (J11 W p x3)
      [.scalar x12, .scalar x13, .scalar x14, .erased] = W.lift (fun _ => .erased) (K11 W.o p x3 x12 x13 x14) := by
  unfold gjoin code11 env11 J11 K11
  simp only [bindL]
  repeat (any_goals (first
    | refine W.bind_load _ _ _ _ (fun _ => ?_)
    | refine W.bind_store _ _ _ _ _ (fun _ => ?_)
    | refine W.bind_sum _ _ _ _ _ _ (fun _ => ?_)
    | refine W.bind_bump _ _ _ _ (fun _ => ?_) (fun _ => ?_)
    | simp only [gdenote.eq_1, gdenote.eq_3, gdenote.eq_4, gdenote.eq_5, gdenote.eq_6, gdenote_jp, grhs, atoms, atom, look, litVal, scrutinee, bindL, glookup, galts_bool, decide_eq_true_eq,
      W.app_load, W.app_store, W.app_add, W.app_land, W.app_eq, W.app_lt, W.app_bump, W.app_sum, W.bind_val,
      W.bind_ret, ↓reduceIte, Nat.reduceEqDiff, Nat.reduceBEq, Bool.false_eq_true, join5]
    | simp only [galts, bindL, ↓reduceIte, Nat.reduceBEq, Bool.false_eq_true]
    | split))

theorem join16 (W : World) (p x3 x17 x18 : UInt64) :
    gjoin W.I [17, 18, 19] code16 (env16 W.o p x3) (J16 W p x3)
      [.scalar x17, .scalar x18, .erased] = W.lift (fun _ => .erased) (K16 W.o p x3 x17 x18) := by
  unfold gjoin code16 env16 J16 K16
  simp only [bindL]
  repeat (any_goals (first
    | refine W.bind_load _ _ _ _ (fun _ => ?_)
    | refine W.bind_store _ _ _ _ _ (fun _ => ?_)
    | refine W.bind_sum _ _ _ _ _ _ (fun _ => ?_)
    | refine W.bind_bump _ _ _ _ (fun _ => ?_) (fun _ => ?_)
    | simp only [gdenote.eq_1, gdenote.eq_3, gdenote.eq_4, gdenote.eq_5, gdenote.eq_6, gdenote_jp, grhs, atoms, atom, look, litVal, scrutinee, bindL, glookup, galts_bool, decide_eq_true_eq,
      W.app_load, W.app_store, W.app_add, W.app_land, W.app_eq, W.app_lt, W.app_bump, W.app_sum, W.bind_val,
      W.bind_ret, ↓reduceIte, Nat.reduceEqDiff, Nat.reduceBEq, Bool.false_eq_true, join11, join5]
    | simp only [galts, bindL, ↓reduceIte, Nat.reduceBEq, Bool.false_eq_true]
    | split))

theorem join20 (W : World) (p x3 x21 : UInt64) :
    gjoin W.I [21, 22] code20 (env20 W.o p x3) (J20 W p x3)
      [.scalar x21, .erased] = W.lift (fun _ => .erased) (K20 W.o p x3 x21) := by
  unfold gjoin code20 env20 J20 K20
  simp only [bindL]
  repeat (any_goals (first
    | refine W.bind_load _ _ _ _ (fun _ => ?_)
    | refine W.bind_store _ _ _ _ _ (fun _ => ?_)
    | refine W.bind_sum _ _ _ _ _ _ (fun _ => ?_)
    | refine W.bind_bump _ _ _ _ (fun _ => ?_) (fun _ => ?_)
    | simp only [gdenote.eq_1, gdenote.eq_3, gdenote.eq_4, gdenote.eq_5, gdenote.eq_6, gdenote_jp, grhs, atoms, atom, look, litVal, scrutinee, bindL, glookup, galts_bool, decide_eq_true_eq,
      W.app_load, W.app_store, W.app_add, W.app_land, W.app_eq, W.app_lt, W.app_bump, W.app_sum, W.bind_val,
      W.bind_ret, ↓reduceIte, Nat.reduceEqDiff, Nat.reduceBEq, Bool.false_eq_true, join16, join11, join5]
    | simp only [galts, bindL, ↓reduceIte, Nat.reduceBEq, Bool.false_eq_true]
    | split))

theorem entryBlock (W : World) (p : UInt64) :
    gdenote W.I codeEntry [(0, .scalar p)] [] = W.lift (fun _ => .erased) (KEntry W.o p) := by
  unfold codeEntry KEntry
  repeat (any_goals (first
    | refine W.bind_load _ _ _ _ (fun _ => ?_)
    | refine W.bind_store _ _ _ _ _ (fun _ => ?_)
    | refine W.bind_sum _ _ _ _ _ _ (fun _ => ?_)
    | refine W.bind_bump _ _ _ _ (fun _ => ?_) (fun _ => ?_)
    | simp only [gdenote.eq_1, gdenote.eq_3, gdenote.eq_4, gdenote.eq_5, gdenote.eq_6, gdenote_jp, grhs, atoms, atom, look, litVal, scrutinee, bindL, glookup, galts_bool, decide_eq_true_eq,
      W.app_load, W.app_store, W.app_add, W.app_land, W.app_eq, W.app_lt, W.app_bump, W.app_sum, W.bind_val,
      W.bind_ret, ↓reduceIte, Nat.reduceEqDiff, Nat.reduceBEq, Bool.false_eq_true, join5, join11, join16, join20]
    | simp only [galts, bindL, ↓reduceIte, Nat.reduceBEq, Bool.false_eq_true]
    | split))
