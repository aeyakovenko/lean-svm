import World

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

open LeanSVM LeanSVM.Compiler.LowerSource LeanSVM.Compiler.LowerSemantics
open LeanSVM.Compiler.Meaning

def code10 : MonoCode :=
 (.letBind 13 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 24)))
 (.letBind 14 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `UInt64.add
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 0, LeanSVM.Compiler.LowerSource.MonoAtom.var 13])
 (.letBind 15 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `LeanSVM.rawStoreU64
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 14,
   LeanSVM.Compiler.LowerSource.MonoAtom.var 11,
   LeanSVM.Compiler.LowerSource.MonoAtom.var 12])
 (.cases 15 [(0, [16, 17], (.letBind 18 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 6)))
 (.letBind 19 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `UInt64.decEq
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 3, LeanSVM.Compiler.LowerSource.MonoAtom.var 18])
 (.cases 19 [(0, [], (.jmp 5 [LeanSVM.Compiler.LowerSource.MonoAtom.var 14,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 9,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 17])), (1, [], (.letBind 20 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 32)))
 (.letBind 21 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `UInt64.add
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 0, LeanSVM.Compiler.LowerSource.MonoAtom.var 20])
 (.letBind 22 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `LeanSVM.rawLoadU64
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 21, LeanSVM.Compiler.LowerSource.MonoAtom.var 17])
 (.cases 22 [(0, [23, 24], (.jmp 5 [LeanSVM.Compiler.LowerSource.MonoAtom.var 14,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 23,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 24])), (1, [23, 24], .unreach)] none)))))] none)))), (1, [16, 17], .unreach)] none))))

def code5 : MonoCode :=
 (.letBind 9 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 40)))
 (.letBind 10 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `UInt64.add
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 0, LeanSVM.Compiler.LowerSource.MonoAtom.var 9])
 (.letBind 11 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `LeanSVM.rawStoreU64
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 10,
   LeanSVM.Compiler.LowerSource.MonoAtom.var 7,
   LeanSVM.Compiler.LowerSource.MonoAtom.var 8])
 (.cases 11 [(0, [12, 13], (.letBind 14 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `Spike.bump
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 6, LeanSVM.Compiler.LowerSource.MonoAtom.var 13])
 (.cases 14 [(0, [15, 16], (.letBind 17 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 32)))
 (.letBind 18 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `UInt64.add
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 0, LeanSVM.Compiler.LowerSource.MonoAtom.var 17])
 (.letBind 19 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `Spike.bump
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 18, LeanSVM.Compiler.LowerSource.MonoAtom.var 16])
 (.cases 19 [(0, [20, 21], (.letBind 22 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 64)))
 (.letBind 23 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `UInt64.add
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 0, LeanSVM.Compiler.LowerSource.MonoAtom.var 22])
 (.letBind 24 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 7)))
 (.letBind 25 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `UInt64.land
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 3, LeanSVM.Compiler.LowerSource.MonoAtom.var 24])
 (.letBind 26 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 0)))
 (.letBind 27 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `Spike.sum
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 23,
   LeanSVM.Compiler.LowerSource.MonoAtom.var 25,
   LeanSVM.Compiler.LowerSource.MonoAtom.var 26,
   LeanSVM.Compiler.LowerSource.MonoAtom.var 21])
 (.cases 27 [(0, [28, 29], (.letBind 30 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `LeanSVM.rawStoreU64
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 10,
   LeanSVM.Compiler.LowerSource.MonoAtom.var 28,
   LeanSVM.Compiler.LowerSource.MonoAtom.var 29])
 (.ret 30))), (1, [28, 29], .unreach)] none)))))))), (1, [20, 21], (.ret 19))] none))))), (1, [15, 16], (.ret 14))] none))), (1, [12, 13], .unreach)] none))))

def codeEntry : MonoCode :=
 (.letBind 1 (LeanSVM.Compiler.LowerSource.MonoRhs.atom (LeanSVM.Compiler.LowerSource.MonoAtom.erased))
 (.letBind 2 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `LeanSVM.rawLoadU64
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 0, LeanSVM.Compiler.LowerSource.MonoAtom.var 1])
 (.cases 2 [(0, [3, 4], (.jp 5 [6, 7, 8] code5
 (.letBind 9 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 3)))
 (.jp 10 [11, 12] code10
 (.letBind 13 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 5)))
 (.letBind 14 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `UInt64.decEq
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 3, LeanSVM.Compiler.LowerSource.MonoAtom.var 13])
 (.cases 14 [(0, [], (.jmp 10 [LeanSVM.Compiler.LowerSource.MonoAtom.var 9, LeanSVM.Compiler.LowerSource.MonoAtom.var 4])), (1, [], (.letBind 15 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 16)))
 (.letBind 16 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `UInt64.add
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 0, LeanSVM.Compiler.LowerSource.MonoAtom.var 15])
 (.letBind 17 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `LeanSVM.rawLoadU64
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 16, LeanSVM.Compiler.LowerSource.MonoAtom.var 4])
 (.cases 17 [(0, [18, 19], (.jmp 10 [LeanSVM.Compiler.LowerSource.MonoAtom.var 18, LeanSVM.Compiler.LowerSource.MonoAtom.var 19])), (1, [18, 19], .unreach)] none)))))] none))))))), (1, [3, 4], .unreach)] none)))

def K5 (o : Ops) (p x3 x6 x7 : UInt64) : o.S Unit :=
  o.sbind (o.store (o.add p 40) x7) fun _ =>
  o.sbind (o.bump x6) fun _ =>
  o.sbind (o.bump (o.add p 32)) fun _ =>
  o.sbind (o.sum (o.add p 64) (o.land x3 7) 0) fun x28 =>
  (o.store (o.add p 40) x28)

def K10 (o : Ops) (p x3 x11 : UInt64) : o.S Unit :=
  o.sbind (o.store (o.add p 24) x11) fun _ =>
  if o.eq x3 6 then
  (o.sbind (o.load (o.add p 32)) fun x23 =>
  (K5 o p x3 (o.add p 24) x23))
  else
  ((K5 o p x3 (o.add p 24) 3))

def KEntry (o : Ops) (p : UInt64) : o.S Unit :=
  o.sbind (o.load p) fun x3 =>
  if o.eq x3 5 then
  (o.sbind (o.load (o.add p 16)) fun x18 =>
  (K10 o p x3 x18))
  else
  ((K10 o p x3 3))

abbrev env5 (o : Ops) (p x3 : UInt64) : Vars :=
  [(4, .erased), (3, (.scalar x3)), (2, (.ctor 0 [.scalar x3, .erased])), (1, .erased), (0, (.scalar p))]

abbrev J5 (W : World) (p x3 : UInt64) : GJps W.I :=
  []

abbrev env10 (o : Ops) (p x3 : UInt64) : Vars :=
  [(9, (.scalar 3)), (4, .erased), (3, (.scalar x3)), (2, (.ctor 0 [.scalar x3, .erased])), (1, .erased), (0, (.scalar p))]

abbrev J10 (W : World) (p x3 : UInt64) : GJps W.I :=
  [(5, (gjoin W.I [6, 7, 8] code5 (env5 W.o p x3) (J5 W p x3)))]

theorem join5 (W : World) (p x3 x6 x7 : UInt64) :
    gjoin W.I [6, 7, 8] code5 (env5 W.o p x3) (J5 W p x3)
      [.scalar x6, .scalar x7, .erased] = W.lift (fun _ => .erased) (K5 W.o p x3 x6 x7) := by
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

theorem join10 (W : World) (p x3 x11 : UInt64) :
    gjoin W.I [11, 12] code10 (env10 W.o p x3) (J10 W p x3)
      [.scalar x11, .erased] = W.lift (fun _ => .erased) (K10 W.o p x3 x11) := by
  unfold gjoin code10 env10 J10 K10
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
      W.bind_ret, ↓reduceIte, Nat.reduceEqDiff, Nat.reduceBEq, Bool.false_eq_true, join5, join10]
    | simp only [galts, bindL, ↓reduceIte, Nat.reduceBEq, Bool.false_eq_true]
    | split))
