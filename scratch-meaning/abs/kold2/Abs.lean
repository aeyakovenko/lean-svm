import World

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

open LeanSVM LeanSVM.Compiler.LowerSource LeanSVM.Compiler.LowerSemantics
open LeanSVM.Compiler.Meaning

def code11 : MonoCode :=
 (.letBind 14 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 8)))
 (.letBind 15 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `UInt64.add
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 0, LeanSVM.Compiler.LowerSource.MonoAtom.var 14])
 (.letBind 16 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `LeanSVM.rawStoreU64
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 15,
   LeanSVM.Compiler.LowerSource.MonoAtom.var 12,
   LeanSVM.Compiler.LowerSource.MonoAtom.var 13])
 (.cases 16 [(0, [17, 18], (.letBind 19 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 7)))
 (.letBind 20 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 5)))
 (.letBind 21 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `UInt64.decEq
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 3, LeanSVM.Compiler.LowerSource.MonoAtom.var 20])
 (.cases 21 [(0, [], (.jmp 6 [LeanSVM.Compiler.LowerSource.MonoAtom.var 19,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 12,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 19,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 18])), (1, [], (.letBind 22 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 16)))
 (.letBind 23 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `UInt64.add
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 0, LeanSVM.Compiler.LowerSource.MonoAtom.var 22])
 (.letBind 24 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `LeanSVM.rawLoadU64
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 23, LeanSVM.Compiler.LowerSource.MonoAtom.var 18])
 (.cases 24 [(0, [25, 26], (.jmp 6 [LeanSVM.Compiler.LowerSource.MonoAtom.var 19,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 12,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 25,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 26])), (1, [25, 26], .unreach)] none)))))] none))))), (1, [17, 18], .unreach)] none))))

def code6 : MonoCode :=
 (.letBind 11 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 56)))
 (.letBind 12 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `UInt64.add
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 0, LeanSVM.Compiler.LowerSource.MonoAtom.var 11])
 (.letBind 13 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `UInt64.add
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 8, LeanSVM.Compiler.LowerSource.MonoAtom.var 9])
 (.letBind 14 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `LeanSVM.rawStoreU64
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 12,
   LeanSVM.Compiler.LowerSource.MonoAtom.var 13,
   LeanSVM.Compiler.LowerSource.MonoAtom.var 10])
 (.cases 14 [(0, [15, 16], (.letBind 17 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 24)))
 (.letBind 18 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `UInt64.add
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 0, LeanSVM.Compiler.LowerSource.MonoAtom.var 17])
 (.letBind 19 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `Spike.bump
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 18, LeanSVM.Compiler.LowerSource.MonoAtom.var 16])
 (.cases 19 [(0, [20, 21], (.letBind 22 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 32)))
 (.letBind 23 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `UInt64.add
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 0, LeanSVM.Compiler.LowerSource.MonoAtom.var 22])
 (.letBind 24 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `Spike.bump
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 23, LeanSVM.Compiler.LowerSource.MonoAtom.var 21])
 (.cases 24 [(0, [25, 26], (.letBind 27 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 64)))
 (.letBind 28 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `UInt64.add
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 0, LeanSVM.Compiler.LowerSource.MonoAtom.var 27])
 (.letBind 29 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `UInt64.land
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 3, LeanSVM.Compiler.LowerSource.MonoAtom.var 7])
 (.letBind 30 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `Spike.sum
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 28,
   LeanSVM.Compiler.LowerSource.MonoAtom.var 29,
   LeanSVM.Compiler.LowerSource.MonoAtom.var 5,
   LeanSVM.Compiler.LowerSource.MonoAtom.var 26])
 (.cases 30 [(0, [31, 32], (.letBind 33 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 40)))
 (.letBind 34 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `UInt64.add
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 0, LeanSVM.Compiler.LowerSource.MonoAtom.var 33])
 (.letBind 35 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `LeanSVM.rawStoreU64
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 34,
   LeanSVM.Compiler.LowerSource.MonoAtom.var 31,
   LeanSVM.Compiler.LowerSource.MonoAtom.var 32])
 (.ret 35))))), (1, [31, 32], .unreach)] none)))))), (1, [25, 26], (.ret 24))] none))))), (1, [20, 21], (.ret 19))] none))))), (1, [15, 16], .unreach)] none)))))

def codeEntry : MonoCode :=
 (.letBind 1 (LeanSVM.Compiler.LowerSource.MonoRhs.atom (LeanSVM.Compiler.LowerSource.MonoAtom.erased))
 (.letBind 2 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `LeanSVM.rawLoadU64
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 0, LeanSVM.Compiler.LowerSource.MonoAtom.var 1])
 (.cases 2 [(0, [3, 4], (.letBind 5 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 0)))
 (.jp 6 [7, 8, 9, 10] code6
 (.jp 11 [12, 13] code11
 (.letBind 14 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 3)))
 (.letBind 15 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `UInt64.decLt
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 14, LeanSVM.Compiler.LowerSource.MonoAtom.var 3])
 (.cases 15 [(0, [], (.letBind 16 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 2)))
 (.jmp 11 [LeanSVM.Compiler.LowerSource.MonoAtom.var 16, LeanSVM.Compiler.LowerSource.MonoAtom.var 4]))), (1, [], (.letBind 16 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 48)))
 (.letBind 17 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `UInt64.add
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 0, LeanSVM.Compiler.LowerSource.MonoAtom.var 16])
 (.letBind 18 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `LeanSVM.rawStoreU64
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 17,
   LeanSVM.Compiler.LowerSource.MonoAtom.var 3,
   LeanSVM.Compiler.LowerSource.MonoAtom.var 4])
 (.cases 18 [(0, [19, 20], (.letBind 21 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 1)))
 (.letBind 22 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `UInt64.add
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 3, LeanSVM.Compiler.LowerSource.MonoAtom.var 21])
 (.jmp 11 [LeanSVM.Compiler.LowerSource.MonoAtom.var 22, LeanSVM.Compiler.LowerSource.MonoAtom.var 20])))), (1, [19, 20], .unreach)] none)))))] none))))))), (1, [3, 4], .unreach)] none)))

def K6 (o : Ops) (p x3 x7 x8 x9 : UInt64) : o.S Unit :=
  o.sbind (o.store (o.add p 56) (o.add x8 x9)) fun _ =>
  o.sbind (o.bump (o.add p 24)) fun _ =>
  o.sbind (o.bump (o.add p 32)) fun _ =>
  o.sbind (o.sum (o.add p 64) (o.land x3 x7) 0) fun x31 =>
  (o.store (o.add p 40) x31)

def K11 (o : Ops) (p x3 x12 : UInt64) : o.S Unit :=
  o.sbind (o.store (o.add p 8) x12) fun _ =>
  if o.eq x3 5 then
  (o.sbind (o.load (o.add p 16)) fun x25 =>
  (K6 o p x3 7 x12 x25))
  else
  ((K6 o p x3 7 x12 7))

def KEntry (o : Ops) (p : UInt64) : o.S Unit :=
  o.sbind (o.load p) fun x3 =>
  if o.lt 3 x3 then
  (o.sbind (o.store (o.add p 48) x3) fun _ =>
  (K11 o p x3 (o.add x3 1)))
  else
  ((K11 o p x3 2))

abbrev env6 (o : Ops) (p x3 : UInt64) : Vars :=
  [(5, (.scalar 0)), (4, .erased), (3, (.scalar x3)), (2, (.ctor 0 [.scalar x3, .erased])), (1, .erased), (0, (.scalar p))]

abbrev J6 (W : World) (p x3 : UInt64) : GJps W.I :=
  []

abbrev env11 (o : Ops) (p x3 : UInt64) : Vars :=
  [(5, (.scalar 0)), (4, .erased), (3, (.scalar x3)), (2, (.ctor 0 [.scalar x3, .erased])), (1, .erased), (0, (.scalar p))]

abbrev J11 (W : World) (p x3 : UInt64) : GJps W.I :=
  [(6, (gjoin W.I [7, 8, 9, 10] code6 (env6 W.o p x3) (J6 W p x3)))]

theorem join6 (W : World) (p x3 x7 x8 x9 : UInt64) :
    gjoin W.I [7, 8, 9, 10] code6 (env6 W.o p x3) (J6 W p x3)
      [.scalar x7, .scalar x8, .scalar x9, .erased] = W.lift (fun _ => .erased) (K6 W.o p x3 x7 x8 x9) := by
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

theorem join11 (W : World) (p x3 x12 : UInt64) :
    gjoin W.I [12, 13] code11 (env11 W.o p x3) (J11 W p x3)
      [.scalar x12, .erased] = W.lift (fun _ => .erased) (K11 W.o p x3 x12) := by
  unfold gjoin code11 env11 J11 K11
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
      W.bind_ret, ↓reduceIte, Nat.reduceEqDiff, Nat.reduceBEq, Bool.false_eq_true, join6, join11]
    | simp only [galts, bindL, ↓reduceIte, Nat.reduceBEq, Bool.false_eq_true]
    | split))
