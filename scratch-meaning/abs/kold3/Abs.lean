import World

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

open LeanSVM LeanSVM.Compiler.LowerSource LeanSVM.Compiler.LowerSemantics
open LeanSVM.Compiler.Meaning

def code17 : MonoCode :=
 (.letBind 20 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 8)))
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
 (.letBind 26 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 5)))
 (.letBind 27 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `UInt64.decEq
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 3, LeanSVM.Compiler.LowerSource.MonoAtom.var 26])
 (.cases 27 [(0, [], (.jmp 12 [LeanSVM.Compiler.LowerSource.MonoAtom.var 18,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 25,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 25,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 24])), (1, [], (.letBind 28 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 16)))
 (.letBind 29 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `UInt64.add
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 0, LeanSVM.Compiler.LowerSource.MonoAtom.var 28])
 (.letBind 30 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `LeanSVM.rawLoadU64
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 29, LeanSVM.Compiler.LowerSource.MonoAtom.var 24])
 (.cases 30 [(0, [31, 32], (.jmp 12 [LeanSVM.Compiler.LowerSource.MonoAtom.var 18,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 25,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 31,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 32])), (1, [31, 32], .unreach)] none)))))] none))))), (1, [23, 24], .unreach)] none))))

def code12 : MonoCode :=
 (.letBind 17 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 9)))
 (.letBind 18 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `UInt64.decEq
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 3, LeanSVM.Compiler.LowerSource.MonoAtom.var 17])
 (.cases 18 [(0, [], (.letBind 19 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 3)))
 (.jmp 6 [LeanSVM.Compiler.LowerSource.MonoAtom.var 14,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 13,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 15,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 19,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 16]))), (1, [], (.letBind 19 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 72)))
 (.letBind 20 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `UInt64.add
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 0, LeanSVM.Compiler.LowerSource.MonoAtom.var 19])
 (.letBind 21 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `LeanSVM.rawLoadU64
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 20, LeanSVM.Compiler.LowerSource.MonoAtom.var 16])
 (.cases 21 [(0, [22, 23], (.jmp 6 [LeanSVM.Compiler.LowerSource.MonoAtom.var 14,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 13,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 15,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 22,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 23])), (1, [22, 23], .unreach)] none)))))] none)))

def code6 : MonoCode :=
 (.letBind 12 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 80)))
 (.letBind 13 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `UInt64.add
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 0, LeanSVM.Compiler.LowerSource.MonoAtom.var 12])
 (.letBind 14 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `LeanSVM.rawStoreU64
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 13,
   LeanSVM.Compiler.LowerSource.MonoAtom.var 10,
   LeanSVM.Compiler.LowerSource.MonoAtom.var 11])
 (.cases 14 [(0, [15, 16], (.letBind 17 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 56)))
 (.letBind 18 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `UInt64.add
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 0, LeanSVM.Compiler.LowerSource.MonoAtom.var 17])
 (.letBind 19 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `UInt64.add
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 8, LeanSVM.Compiler.LowerSource.MonoAtom.var 9])
 (.letBind 20 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `LeanSVM.rawStoreU64
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 18,
   LeanSVM.Compiler.LowerSource.MonoAtom.var 19,
   LeanSVM.Compiler.LowerSource.MonoAtom.var 16])
 (.cases 20 [(0, [21, 22], (.letBind 23 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 24)))
 (.letBind 24 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `UInt64.add
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 0, LeanSVM.Compiler.LowerSource.MonoAtom.var 23])
 (.letBind 25 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `Spike.bump
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 24, LeanSVM.Compiler.LowerSource.MonoAtom.var 22])
 (.cases 25 [(0, [26, 27], (.letBind 28 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 32)))
 (.letBind 29 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `UInt64.add
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 0, LeanSVM.Compiler.LowerSource.MonoAtom.var 28])
 (.letBind 30 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `Spike.bump
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 29, LeanSVM.Compiler.LowerSource.MonoAtom.var 27])
 (.cases 30 [(0, [31, 32], (.letBind 33 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 64)))
 (.letBind 34 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `UInt64.add
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 0, LeanSVM.Compiler.LowerSource.MonoAtom.var 33])
 (.letBind 35 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `UInt64.land
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 3, LeanSVM.Compiler.LowerSource.MonoAtom.var 7])
 (.letBind 36 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `Spike.sum
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 34,
   LeanSVM.Compiler.LowerSource.MonoAtom.var 35,
   LeanSVM.Compiler.LowerSource.MonoAtom.var 5,
   LeanSVM.Compiler.LowerSource.MonoAtom.var 32])
 (.cases 36 [(0, [37, 38], (.letBind 39 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 40)))
 (.letBind 40 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `UInt64.add
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 0, LeanSVM.Compiler.LowerSource.MonoAtom.var 39])
 (.letBind 41 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `LeanSVM.rawStoreU64
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 40,
   LeanSVM.Compiler.LowerSource.MonoAtom.var 37,
   LeanSVM.Compiler.LowerSource.MonoAtom.var 38])
 (.ret 41))))), (1, [37, 38], .unreach)] none)))))), (1, [31, 32], (.ret 30))] none))))), (1, [26, 27], (.ret 25))] none))))), (1, [21, 22], .unreach)] none)))))), (1, [15, 16], .unreach)] none))))

def codeEntry : MonoCode :=
 (.letBind 1 (LeanSVM.Compiler.LowerSource.MonoRhs.atom (LeanSVM.Compiler.LowerSource.MonoAtom.erased))
 (.letBind 2 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `LeanSVM.rawLoadU64
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 0, LeanSVM.Compiler.LowerSource.MonoAtom.var 1])
 (.cases 2 [(0, [3, 4], (.letBind 5 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 0)))
 (.jp 6 [7, 8, 9, 10, 11] code6
 (.jp 12 [13, 14, 15, 16] code12
 (.jp 17 [18, 19] code17
 (.letBind 20 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 3)))
 (.letBind 21 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `UInt64.decLt
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 20, LeanSVM.Compiler.LowerSource.MonoAtom.var 3])
 (.cases 21 [(0, [], (.letBind 22 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 2)))
 (.jmp 17 [LeanSVM.Compiler.LowerSource.MonoAtom.var 22, LeanSVM.Compiler.LowerSource.MonoAtom.var 4]))), (1, [], (.letBind 22 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 48)))
 (.letBind 23 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `UInt64.add
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 0, LeanSVM.Compiler.LowerSource.MonoAtom.var 22])
 (.letBind 24 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `LeanSVM.rawStoreU64
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 23,
   LeanSVM.Compiler.LowerSource.MonoAtom.var 3,
   LeanSVM.Compiler.LowerSource.MonoAtom.var 4])
 (.cases 24 [(0, [25, 26], (.letBind 27 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 1)))
 (.letBind 28 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `UInt64.add
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 3, LeanSVM.Compiler.LowerSource.MonoAtom.var 27])
 (.jmp 17 [LeanSVM.Compiler.LowerSource.MonoAtom.var 28, LeanSVM.Compiler.LowerSource.MonoAtom.var 26])))), (1, [25, 26], .unreach)] none)))))] none)))))))), (1, [3, 4], .unreach)] none)))

def K6 (o : Ops) (p x3 x7 x8 x9 x10 : UInt64) : o.S Unit :=
  o.sbind (o.store (o.add p 80) x10) fun _ =>
  o.sbind (o.store (o.add p 56) (o.add x8 x9)) fun _ =>
  o.sbind (o.bump (o.add p 24)) fun _ =>
  o.sbind (o.bump (o.add p 32)) fun _ =>
  o.sbind (o.sum (o.add p 64) (o.land x3 x7) 0) fun x37 =>
  (o.store (o.add p 40) x37)

def K12 (o : Ops) (p x3 x13 x14 x15 : UInt64) : o.S Unit :=
  if o.eq x3 9 then
  (o.sbind (o.load (o.add p 72)) fun x22 =>
  (K6 o p x3 x14 x13 x15 x22))
  else
  ((K6 o p x3 x14 x13 x15 3))

def K17 (o : Ops) (p x3 x18 : UInt64) : o.S Unit :=
  o.sbind (o.store (o.add p 8) x18) fun _ =>
  if o.eq x3 5 then
  (o.sbind (o.load (o.add p 16)) fun x31 =>
  (K12 o p x3 x18 7 x31))
  else
  ((K12 o p x3 x18 7 7))

def KEntry (o : Ops) (p : UInt64) : o.S Unit :=
  o.sbind (o.load p) fun x3 =>
  if o.lt 3 x3 then
  (o.sbind (o.store (o.add p 48) x3) fun _ =>
  (K17 o p x3 (o.add x3 1)))
  else
  ((K17 o p x3 2))

abbrev env6 (o : Ops) (p x3 : UInt64) : Vars :=
  [(5, (.scalar 0)), (4, .erased), (3, (.scalar x3)), (2, (.ctor 0 [.scalar x3, .erased])), (1, .erased), (0, (.scalar p))]

abbrev J6 (W : World) (p x3 : UInt64) : GJps W.I :=
  []

abbrev env12 (o : Ops) (p x3 : UInt64) : Vars :=
  [(5, (.scalar 0)), (4, .erased), (3, (.scalar x3)), (2, (.ctor 0 [.scalar x3, .erased])), (1, .erased), (0, (.scalar p))]

abbrev J12 (W : World) (p x3 : UInt64) : GJps W.I :=
  [(6, (gjoin W.I [7, 8, 9, 10, 11] code6 (env6 W.o p x3) (J6 W p x3)))]

abbrev env17 (o : Ops) (p x3 : UInt64) : Vars :=
  [(5, (.scalar 0)), (4, .erased), (3, (.scalar x3)), (2, (.ctor 0 [.scalar x3, .erased])), (1, .erased), (0, (.scalar p))]

abbrev J17 (W : World) (p x3 : UInt64) : GJps W.I :=
  [(12, (gjoin W.I [13, 14, 15, 16] code12 (env12 W.o p x3) (J12 W p x3))), (6, (gjoin W.I [7, 8, 9, 10, 11] code6 (env6 W.o p x3) (J6 W p x3)))]

theorem join6 (W : World) (p x3 x7 x8 x9 x10 : UInt64) :
    gjoin W.I [7, 8, 9, 10, 11] code6 (env6 W.o p x3) (J6 W p x3)
      [.scalar x7, .scalar x8, .scalar x9, .scalar x10, .erased] = W.lift (fun _ => .erased) (K6 W.o p x3 x7 x8 x9 x10) := by
  unfold gjoin code6 env6 J6 K6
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

theorem join12 (W : World) (p x3 x13 x14 x15 : UInt64) :
    gjoin W.I [13, 14, 15, 16] code12 (env12 W.o p x3) (J12 W p x3)
      [.scalar x13, .scalar x14, .scalar x15, .erased] = W.lift (fun _ => .erased) (K12 W.o p x3 x13 x14 x15) := by
  unfold gjoin code12 env12 J12 K12
  simp only [bindL]
  repeat (any_goals (first
    | refine W.bind_load _ _ _ _ (fun _ => ?_)
    | refine W.bind_store _ _ _ _ _ (fun _ => ?_)
    | refine W.bind_sum _ _ _ _ _ _ (fun _ => ?_)
    | refine W.bind_bump _ _ _ _ (fun _ => ?_) (fun _ => ?_)
    | simp only [gdenote.eq_1, gdenote.eq_3, gdenote.eq_4, gdenote.eq_5, gdenote.eq_6, gdenote_jp, grhs, atoms, atom, look, litVal, scrutinee, bindL, glookup, galts_bool, decide_eq_true_eq,
      W.app_load, W.app_store, W.app_add, W.app_land, W.app_eq, W.app_lt, W.app_bump, W.app_sum, W.bind_val,
      W.bind_ret, ↓reduceIte, Nat.reduceEqDiff, Nat.reduceBEq, Bool.false_eq_true, join6]
    | simp only [galts, bindL, ↓reduceIte, Nat.reduceBEq, Bool.false_eq_true]
    | split))

theorem join17 (W : World) (p x3 x18 : UInt64) :
    gjoin W.I [18, 19] code17 (env17 W.o p x3) (J17 W p x3)
      [.scalar x18, .erased] = W.lift (fun _ => .erased) (K17 W.o p x3 x18) := by
  unfold gjoin code17 env17 J17 K17
  simp only [bindL]
  repeat (any_goals (first
    | refine W.bind_load _ _ _ _ (fun _ => ?_)
    | refine W.bind_store _ _ _ _ _ (fun _ => ?_)
    | refine W.bind_sum _ _ _ _ _ _ (fun _ => ?_)
    | refine W.bind_bump _ _ _ _ (fun _ => ?_) (fun _ => ?_)
    | simp only [gdenote.eq_1, gdenote.eq_3, gdenote.eq_4, gdenote.eq_5, gdenote.eq_6, gdenote_jp, grhs, atoms, atom, look, litVal, scrutinee, bindL, glookup, galts_bool, decide_eq_true_eq,
      W.app_load, W.app_store, W.app_add, W.app_land, W.app_eq, W.app_lt, W.app_bump, W.app_sum, W.bind_val,
      W.bind_ret, ↓reduceIte, Nat.reduceEqDiff, Nat.reduceBEq, Bool.false_eq_true, join12, join6]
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
      W.bind_ret, ↓reduceIte, Nat.reduceEqDiff, Nat.reduceBEq, Bool.false_eq_true, join6, join12, join17]
    | simp only [galts, bindL, ↓reduceIte, Nat.reduceBEq, Bool.false_eq_true]
    | split))
