import World

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

open LeanSVM LeanSVM.Compiler.LowerSource LeanSVM.Compiler.LowerSemantics
open LeanSVM.Compiler.Meaning

def code40 : MonoCode :=
 (.letBind 43 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 24)))
 (.letBind 44 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `UInt64.add
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 0, LeanSVM.Compiler.LowerSource.MonoAtom.var 43])
 (.letBind 45 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `LeanSVM.rawStoreU64
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 44,
   LeanSVM.Compiler.LowerSource.MonoAtom.var 41,
   LeanSVM.Compiler.LowerSource.MonoAtom.var 42])
 (.cases 45 [(0, [46, 47], (.letBind 48 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 6)))
 (.letBind 49 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `UInt64.decEq
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 3, LeanSVM.Compiler.LowerSource.MonoAtom.var 48])
 (.cases 49 [(0, [], (.jmp 36 [LeanSVM.Compiler.LowerSource.MonoAtom.var 44,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 10,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 47])), (1, [], (.letBind 50 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 32)))
 (.letBind 51 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `UInt64.add
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 0, LeanSVM.Compiler.LowerSource.MonoAtom.var 50])
 (.letBind 52 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `LeanSVM.rawLoadU64
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 51, LeanSVM.Compiler.LowerSource.MonoAtom.var 47])
 (.cases 52 [(0, [53, 54], (.jmp 36 [LeanSVM.Compiler.LowerSource.MonoAtom.var 44,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 53,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 54])), (1, [53, 54], .unreach)] none)))))] none)))), (1, [46, 47], .unreach)] none))))

def code36 : MonoCode :=
 (.letBind 40 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 40)))
 (.letBind 41 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `UInt64.add
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 0, LeanSVM.Compiler.LowerSource.MonoAtom.var 40])
 (.letBind 42 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `LeanSVM.rawStoreU64
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 41,
   LeanSVM.Compiler.LowerSource.MonoAtom.var 38,
   LeanSVM.Compiler.LowerSource.MonoAtom.var 39])
 (.cases 42 [(0, [43, 44], (.letBind 45 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 7)))
 (.letBind 46 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `UInt64.decEq
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 3, LeanSVM.Compiler.LowerSource.MonoAtom.var 45])
 (.cases 46 [(0, [], (.jmp 31 [LeanSVM.Compiler.LowerSource.MonoAtom.var 41,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 37,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 10,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 44])), (1, [], (.letBind 47 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 48)))
 (.letBind 48 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `UInt64.add
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 0, LeanSVM.Compiler.LowerSource.MonoAtom.var 47])
 (.letBind 49 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `LeanSVM.rawLoadU64
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 48, LeanSVM.Compiler.LowerSource.MonoAtom.var 44])
 (.cases 49 [(0, [50, 51], (.jmp 31 [LeanSVM.Compiler.LowerSource.MonoAtom.var 41,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 37,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 50,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 51])), (1, [50, 51], .unreach)] none)))))] none)))), (1, [43, 44], .unreach)] none))))

def code31 : MonoCode :=
 (.letBind 36 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 56)))
 (.letBind 37 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `UInt64.add
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 0, LeanSVM.Compiler.LowerSource.MonoAtom.var 36])
 (.letBind 38 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `LeanSVM.rawStoreU64
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 37,
   LeanSVM.Compiler.LowerSource.MonoAtom.var 34,
   LeanSVM.Compiler.LowerSource.MonoAtom.var 35])
 (.cases 38 [(0, [39, 40], (.letBind 41 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 8)))
 (.letBind 42 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `UInt64.decEq
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 3, LeanSVM.Compiler.LowerSource.MonoAtom.var 41])
 (.cases 42 [(0, [], (.jmp 26 [LeanSVM.Compiler.LowerSource.MonoAtom.var 32,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 33,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 10,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 40])), (1, [], (.letBind 43 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 64)))
 (.letBind 44 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `UInt64.add
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 0, LeanSVM.Compiler.LowerSource.MonoAtom.var 43])
 (.letBind 45 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `LeanSVM.rawLoadU64
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 44, LeanSVM.Compiler.LowerSource.MonoAtom.var 40])
 (.cases 45 [(0, [46, 47], (.jmp 26 [LeanSVM.Compiler.LowerSource.MonoAtom.var 32,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 33,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 46,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 47])), (1, [46, 47], .unreach)] none)))))] none)))), (1, [39, 40], .unreach)] none))))

def code26 : MonoCode :=
 (.letBind 31 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 72)))
 (.letBind 32 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `UInt64.add
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 0, LeanSVM.Compiler.LowerSource.MonoAtom.var 31])
 (.letBind 33 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `LeanSVM.rawStoreU64
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 32,
   LeanSVM.Compiler.LowerSource.MonoAtom.var 29,
   LeanSVM.Compiler.LowerSource.MonoAtom.var 30])
 (.cases 33 [(0, [34, 35], (.letBind 36 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 9)))
 (.letBind 37 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `UInt64.decEq
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 3, LeanSVM.Compiler.LowerSource.MonoAtom.var 36])
 (.cases 37 [(0, [], (.jmp 21 [LeanSVM.Compiler.LowerSource.MonoAtom.var 27,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 28,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 10,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 35])), (1, [], (.letBind 38 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 80)))
 (.letBind 39 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `UInt64.add
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 0, LeanSVM.Compiler.LowerSource.MonoAtom.var 38])
 (.letBind 40 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `LeanSVM.rawLoadU64
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 39, LeanSVM.Compiler.LowerSource.MonoAtom.var 35])
 (.cases 40 [(0, [41, 42], (.jmp 21 [LeanSVM.Compiler.LowerSource.MonoAtom.var 27,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 28,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 41,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 42])), (1, [41, 42], .unreach)] none)))))] none)))), (1, [34, 35], .unreach)] none))))

def code21 : MonoCode :=
 (.letBind 26 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 88)))
 (.letBind 27 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `UInt64.add
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 0, LeanSVM.Compiler.LowerSource.MonoAtom.var 26])
 (.letBind 28 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `LeanSVM.rawStoreU64
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 27,
   LeanSVM.Compiler.LowerSource.MonoAtom.var 24,
   LeanSVM.Compiler.LowerSource.MonoAtom.var 25])
 (.cases 28 [(0, [29, 30], (.letBind 31 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 10)))
 (.letBind 32 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `UInt64.decEq
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 3, LeanSVM.Compiler.LowerSource.MonoAtom.var 31])
 (.cases 32 [(0, [], (.jmp 16 [LeanSVM.Compiler.LowerSource.MonoAtom.var 22,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 23,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 10,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 30])), (1, [], (.letBind 33 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 96)))
 (.letBind 34 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `UInt64.add
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 0, LeanSVM.Compiler.LowerSource.MonoAtom.var 33])
 (.letBind 35 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `LeanSVM.rawLoadU64
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 34, LeanSVM.Compiler.LowerSource.MonoAtom.var 30])
 (.cases 35 [(0, [36, 37], (.jmp 16 [LeanSVM.Compiler.LowerSource.MonoAtom.var 22,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 23,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 36,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 37])), (1, [36, 37], .unreach)] none)))))] none)))), (1, [29, 30], .unreach)] none))))

def code16 : MonoCode :=
 (.letBind 21 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 104)))
 (.letBind 22 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `UInt64.add
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 0, LeanSVM.Compiler.LowerSource.MonoAtom.var 21])
 (.letBind 23 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `LeanSVM.rawStoreU64
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 22,
   LeanSVM.Compiler.LowerSource.MonoAtom.var 19,
   LeanSVM.Compiler.LowerSource.MonoAtom.var 20])
 (.cases 23 [(0, [24, 25], (.letBind 26 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 11)))
 (.letBind 27 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `UInt64.decEq
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 3, LeanSVM.Compiler.LowerSource.MonoAtom.var 26])
 (.cases 27 [(0, [], (.jmp 11 [LeanSVM.Compiler.LowerSource.MonoAtom.var 17,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 18,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 10,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 25])), (1, [], (.letBind 28 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 112)))
 (.letBind 29 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `UInt64.add
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 0, LeanSVM.Compiler.LowerSource.MonoAtom.var 28])
 (.letBind 30 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `LeanSVM.rawLoadU64
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 29, LeanSVM.Compiler.LowerSource.MonoAtom.var 25])
 (.cases 30 [(0, [31, 32], (.jmp 11 [LeanSVM.Compiler.LowerSource.MonoAtom.var 17,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 18,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 31,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 32])), (1, [31, 32], .unreach)] none)))))] none)))), (1, [24, 25], .unreach)] none))))

def code11 : MonoCode :=
 (.letBind 16 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 120)))
 (.letBind 17 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `UInt64.add
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 0, LeanSVM.Compiler.LowerSource.MonoAtom.var 16])
 (.letBind 18 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `LeanSVM.rawStoreU64
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 17,
   LeanSVM.Compiler.LowerSource.MonoAtom.var 14,
   LeanSVM.Compiler.LowerSource.MonoAtom.var 15])
 (.cases 18 [(0, [19, 20], (.letBind 21 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 12)))
 (.letBind 22 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `UInt64.decEq
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 3, LeanSVM.Compiler.LowerSource.MonoAtom.var 21])
 (.cases 22 [(0, [], (.jmp 5 [LeanSVM.Compiler.LowerSource.MonoAtom.var 12,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 13,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 10,
 LeanSVM.Compiler.LowerSource.MonoAtom.var 20])), (1, [], (.letBind 23 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 128)))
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
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 136)))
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
 (.jp 16 [17, 18, 19, 20] code16
 (.jp 21 [22, 23, 24, 25] code21
 (.jp 26 [27, 28, 29, 30] code26
 (.jp 31 [32, 33, 34, 35] code31
 (.jp 36 [37, 38, 39] code36
 (.jp 40 [41, 42] code40
 (.letBind 43 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 5)))
 (.letBind 44 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `UInt64.decEq
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 3, LeanSVM.Compiler.LowerSource.MonoAtom.var 43])
 (.cases 44 [(0, [], (.jmp 40 [LeanSVM.Compiler.LowerSource.MonoAtom.var 10, LeanSVM.Compiler.LowerSource.MonoAtom.var 4])), (1, [], (.letBind 45 (LeanSVM.Compiler.LowerSource.MonoRhs.atom
  (LeanSVM.Compiler.LowerSource.MonoAtom.lit (LeanSVM.Compiler.LowerSource.MonoLit.uint64 16)))
 (.letBind 46 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `UInt64.add
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 0, LeanSVM.Compiler.LowerSource.MonoAtom.var 45])
 (.letBind 47 (LeanSVM.Compiler.LowerSource.MonoRhs.app
  `LeanSVM.rawLoadU64
  [LeanSVM.Compiler.LowerSource.MonoAtom.var 46, LeanSVM.Compiler.LowerSource.MonoAtom.var 4])
 (.cases 47 [(0, [48, 49], (.jmp 40 [LeanSVM.Compiler.LowerSource.MonoAtom.var 48, LeanSVM.Compiler.LowerSource.MonoAtom.var 49])), (1, [48, 49], .unreach)] none)))))] none))))))))))))), (1, [3, 4], .unreach)] none)))

def K5 (o : Ops) (p x3 x6 x7 x8 : UInt64) : o.S Unit :=
  o.sbind (o.store (o.add p 136) x8) fun _ =>
  o.sbind (o.bump x7) fun _ =>
  o.sbind (o.bump (o.add p 32)) fun _ =>
  o.sbind (o.sum (o.add p 64) (o.land x3 7) 0) fun x29 =>
  (o.store x6 x29)

def K11 (o : Ops) (p x3 x12 x13 x14 : UInt64) : o.S Unit :=
  o.sbind (o.store (o.add p 120) x14) fun _ =>
  if o.eq x3 12 then
  (o.sbind (o.load (o.add p 128)) fun x26 =>
  (K5 o p x3 x12 x13 x26))
  else
  ((K5 o p x3 x12 x13 3))

def K16 (o : Ops) (p x3 x17 x18 x19 : UInt64) : o.S Unit :=
  o.sbind (o.store (o.add p 104) x19) fun _ =>
  if o.eq x3 11 then
  (o.sbind (o.load (o.add p 112)) fun x31 =>
  (K11 o p x3 x17 x18 x31))
  else
  ((K11 o p x3 x17 x18 3))

def K21 (o : Ops) (p x3 x22 x23 x24 : UInt64) : o.S Unit :=
  o.sbind (o.store (o.add p 88) x24) fun _ =>
  if o.eq x3 10 then
  (o.sbind (o.load (o.add p 96)) fun x36 =>
  (K16 o p x3 x22 x23 x36))
  else
  ((K16 o p x3 x22 x23 3))

def K26 (o : Ops) (p x3 x27 x28 x29 : UInt64) : o.S Unit :=
  o.sbind (o.store (o.add p 72) x29) fun _ =>
  if o.eq x3 9 then
  (o.sbind (o.load (o.add p 80)) fun x41 =>
  (K21 o p x3 x27 x28 x41))
  else
  ((K21 o p x3 x27 x28 3))

def K31 (o : Ops) (p x3 x32 x33 x34 : UInt64) : o.S Unit :=
  o.sbind (o.store (o.add p 56) x34) fun _ =>
  if o.eq x3 8 then
  (o.sbind (o.load (o.add p 64)) fun x46 =>
  (K26 o p x3 x32 x33 x46))
  else
  ((K26 o p x3 x32 x33 3))

def K36 (o : Ops) (p x3 x37 x38 : UInt64) : o.S Unit :=
  o.sbind (o.store (o.add p 40) x38) fun _ =>
  if o.eq x3 7 then
  (o.sbind (o.load (o.add p 48)) fun x50 =>
  (K31 o p x3 (o.add p 40) x37 x50))
  else
  ((K31 o p x3 (o.add p 40) x37 3))

def K40 (o : Ops) (p x3 x41 : UInt64) : o.S Unit :=
  o.sbind (o.store (o.add p 24) x41) fun _ =>
  if o.eq x3 6 then
  (o.sbind (o.load (o.add p 32)) fun x53 =>
  (K36 o p x3 (o.add p 24) x53))
  else
  ((K36 o p x3 (o.add p 24) 3))

def KEntry (o : Ops) (p : UInt64) : o.S Unit :=
  o.sbind (o.load p) fun x3 =>
  if o.eq x3 5 then
  (o.sbind (o.load (o.add p 16)) fun x48 =>
  (K40 o p x3 x48))
  else
  ((K40 o p x3 3))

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

abbrev env21 (o : Ops) (p x3 : UInt64) : Vars :=
  [(10, (.scalar 3)), (4, .erased), (3, (.scalar x3)), (2, (.ctor 0 [.scalar x3, .erased])), (1, .erased), (0, (.scalar p))]

abbrev J21 (W : World) (p x3 : UInt64) : GJps W.I :=
  [(16, (gjoin W.I [17, 18, 19, 20] code16 (env16 W.o p x3) (J16 W p x3))), (11, (gjoin W.I [12, 13, 14, 15] code11 (env11 W.o p x3) (J11 W p x3))), (5, (gjoin W.I [6, 7, 8, 9] code5 (env5 W.o p x3) (J5 W p x3)))]

abbrev env26 (o : Ops) (p x3 : UInt64) : Vars :=
  [(10, (.scalar 3)), (4, .erased), (3, (.scalar x3)), (2, (.ctor 0 [.scalar x3, .erased])), (1, .erased), (0, (.scalar p))]

abbrev J26 (W : World) (p x3 : UInt64) : GJps W.I :=
  [(21, (gjoin W.I [22, 23, 24, 25] code21 (env21 W.o p x3) (J21 W p x3))), (16, (gjoin W.I [17, 18, 19, 20] code16 (env16 W.o p x3) (J16 W p x3))), (11, (gjoin W.I [12, 13, 14, 15] code11 (env11 W.o p x3) (J11 W p x3))), (5, (gjoin W.I [6, 7, 8, 9] code5 (env5 W.o p x3) (J5 W p x3)))]

abbrev env31 (o : Ops) (p x3 : UInt64) : Vars :=
  [(10, (.scalar 3)), (4, .erased), (3, (.scalar x3)), (2, (.ctor 0 [.scalar x3, .erased])), (1, .erased), (0, (.scalar p))]

abbrev J31 (W : World) (p x3 : UInt64) : GJps W.I :=
  [(26, (gjoin W.I [27, 28, 29, 30] code26 (env26 W.o p x3) (J26 W p x3))), (21, (gjoin W.I [22, 23, 24, 25] code21 (env21 W.o p x3) (J21 W p x3))), (16, (gjoin W.I [17, 18, 19, 20] code16 (env16 W.o p x3) (J16 W p x3))), (11, (gjoin W.I [12, 13, 14, 15] code11 (env11 W.o p x3) (J11 W p x3))), (5, (gjoin W.I [6, 7, 8, 9] code5 (env5 W.o p x3) (J5 W p x3)))]

abbrev env36 (o : Ops) (p x3 : UInt64) : Vars :=
  [(10, (.scalar 3)), (4, .erased), (3, (.scalar x3)), (2, (.ctor 0 [.scalar x3, .erased])), (1, .erased), (0, (.scalar p))]

abbrev J36 (W : World) (p x3 : UInt64) : GJps W.I :=
  [(31, (gjoin W.I [32, 33, 34, 35] code31 (env31 W.o p x3) (J31 W p x3))), (26, (gjoin W.I [27, 28, 29, 30] code26 (env26 W.o p x3) (J26 W p x3))), (21, (gjoin W.I [22, 23, 24, 25] code21 (env21 W.o p x3) (J21 W p x3))), (16, (gjoin W.I [17, 18, 19, 20] code16 (env16 W.o p x3) (J16 W p x3))), (11, (gjoin W.I [12, 13, 14, 15] code11 (env11 W.o p x3) (J11 W p x3))), (5, (gjoin W.I [6, 7, 8, 9] code5 (env5 W.o p x3) (J5 W p x3)))]

abbrev env40 (o : Ops) (p x3 : UInt64) : Vars :=
  [(10, (.scalar 3)), (4, .erased), (3, (.scalar x3)), (2, (.ctor 0 [.scalar x3, .erased])), (1, .erased), (0, (.scalar p))]

abbrev J40 (W : World) (p x3 : UInt64) : GJps W.I :=
  [(36, (gjoin W.I [37, 38, 39] code36 (env36 W.o p x3) (J36 W p x3))), (31, (gjoin W.I [32, 33, 34, 35] code31 (env31 W.o p x3) (J31 W p x3))), (26, (gjoin W.I [27, 28, 29, 30] code26 (env26 W.o p x3) (J26 W p x3))), (21, (gjoin W.I [22, 23, 24, 25] code21 (env21 W.o p x3) (J21 W p x3))), (16, (gjoin W.I [17, 18, 19, 20] code16 (env16 W.o p x3) (J16 W p x3))), (11, (gjoin W.I [12, 13, 14, 15] code11 (env11 W.o p x3) (J11 W p x3))), (5, (gjoin W.I [6, 7, 8, 9] code5 (env5 W.o p x3) (J5 W p x3)))]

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

theorem join16 (W : World) (p x3 x17 x18 x19 : UInt64) :
    gjoin W.I [17, 18, 19, 20] code16 (env16 W.o p x3) (J16 W p x3)
      [.scalar x17, .scalar x18, .scalar x19, .erased] = W.lift (fun _ => .erased) (K16 W.o p x3 x17 x18 x19) := by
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

theorem join21 (W : World) (p x3 x22 x23 x24 : UInt64) :
    gjoin W.I [22, 23, 24, 25] code21 (env21 W.o p x3) (J21 W p x3)
      [.scalar x22, .scalar x23, .scalar x24, .erased] = W.lift (fun _ => .erased) (K21 W.o p x3 x22 x23 x24) := by
  unfold gjoin code21 env21 J21 K21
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

theorem join26 (W : World) (p x3 x27 x28 x29 : UInt64) :
    gjoin W.I [27, 28, 29, 30] code26 (env26 W.o p x3) (J26 W p x3)
      [.scalar x27, .scalar x28, .scalar x29, .erased] = W.lift (fun _ => .erased) (K26 W.o p x3 x27 x28 x29) := by
  unfold gjoin code26 env26 J26 K26
  simp only [bindL]
  repeat (any_goals (first
    | refine W.bind_load _ _ _ _ (fun _ => ?_)
    | refine W.bind_store _ _ _ _ _ (fun _ => ?_)
    | refine W.bind_sum _ _ _ _ _ _ (fun _ => ?_)
    | refine W.bind_bump _ _ _ _ (fun _ => ?_) (fun _ => ?_)
    | simp only [gdenote.eq_1, gdenote.eq_3, gdenote.eq_4, gdenote.eq_5, gdenote.eq_6, gdenote_jp, grhs, atoms, atom, look, litVal, scrutinee, bindL, glookup, galts_bool, decide_eq_true_eq,
      W.app_load, W.app_store, W.app_add, W.app_land, W.app_eq, W.app_lt, W.app_bump, W.app_sum, W.bind_val,
      W.bind_ret, ↓reduceIte, Nat.reduceEqDiff, Nat.reduceBEq, Bool.false_eq_true, join21, join16, join11, join5]
    | simp only [galts, bindL, ↓reduceIte, Nat.reduceBEq, Bool.false_eq_true]
    | split))

theorem join31 (W : World) (p x3 x32 x33 x34 : UInt64) :
    gjoin W.I [32, 33, 34, 35] code31 (env31 W.o p x3) (J31 W p x3)
      [.scalar x32, .scalar x33, .scalar x34, .erased] = W.lift (fun _ => .erased) (K31 W.o p x3 x32 x33 x34) := by
  unfold gjoin code31 env31 J31 K31
  simp only [bindL]
  repeat (any_goals (first
    | refine W.bind_load _ _ _ _ (fun _ => ?_)
    | refine W.bind_store _ _ _ _ _ (fun _ => ?_)
    | refine W.bind_sum _ _ _ _ _ _ (fun _ => ?_)
    | refine W.bind_bump _ _ _ _ (fun _ => ?_) (fun _ => ?_)
    | simp only [gdenote.eq_1, gdenote.eq_3, gdenote.eq_4, gdenote.eq_5, gdenote.eq_6, gdenote_jp, grhs, atoms, atom, look, litVal, scrutinee, bindL, glookup, galts_bool, decide_eq_true_eq,
      W.app_load, W.app_store, W.app_add, W.app_land, W.app_eq, W.app_lt, W.app_bump, W.app_sum, W.bind_val,
      W.bind_ret, ↓reduceIte, Nat.reduceEqDiff, Nat.reduceBEq, Bool.false_eq_true, join26, join21, join16, join11, join5]
    | simp only [galts, bindL, ↓reduceIte, Nat.reduceBEq, Bool.false_eq_true]
    | split))

theorem join36 (W : World) (p x3 x37 x38 : UInt64) :
    gjoin W.I [37, 38, 39] code36 (env36 W.o p x3) (J36 W p x3)
      [.scalar x37, .scalar x38, .erased] = W.lift (fun _ => .erased) (K36 W.o p x3 x37 x38) := by
  unfold gjoin code36 env36 J36 K36
  simp only [bindL]
  repeat (any_goals (first
    | refine W.bind_load _ _ _ _ (fun _ => ?_)
    | refine W.bind_store _ _ _ _ _ (fun _ => ?_)
    | refine W.bind_sum _ _ _ _ _ _ (fun _ => ?_)
    | refine W.bind_bump _ _ _ _ (fun _ => ?_) (fun _ => ?_)
    | simp only [gdenote.eq_1, gdenote.eq_3, gdenote.eq_4, gdenote.eq_5, gdenote.eq_6, gdenote_jp, grhs, atoms, atom, look, litVal, scrutinee, bindL, glookup, galts_bool, decide_eq_true_eq,
      W.app_load, W.app_store, W.app_add, W.app_land, W.app_eq, W.app_lt, W.app_bump, W.app_sum, W.bind_val,
      W.bind_ret, ↓reduceIte, Nat.reduceEqDiff, Nat.reduceBEq, Bool.false_eq_true, join31, join26, join21, join16, join11, join5]
    | simp only [galts, bindL, ↓reduceIte, Nat.reduceBEq, Bool.false_eq_true]
    | split))

theorem join40 (W : World) (p x3 x41 : UInt64) :
    gjoin W.I [41, 42] code40 (env40 W.o p x3) (J40 W p x3)
      [.scalar x41, .erased] = W.lift (fun _ => .erased) (K40 W.o p x3 x41) := by
  unfold gjoin code40 env40 J40 K40
  simp only [bindL]
  repeat (any_goals (first
    | refine W.bind_load _ _ _ _ (fun _ => ?_)
    | refine W.bind_store _ _ _ _ _ (fun _ => ?_)
    | refine W.bind_sum _ _ _ _ _ _ (fun _ => ?_)
    | refine W.bind_bump _ _ _ _ (fun _ => ?_) (fun _ => ?_)
    | simp only [gdenote.eq_1, gdenote.eq_3, gdenote.eq_4, gdenote.eq_5, gdenote.eq_6, gdenote_jp, grhs, atoms, atom, look, litVal, scrutinee, bindL, glookup, galts_bool, decide_eq_true_eq,
      W.app_load, W.app_store, W.app_add, W.app_land, W.app_eq, W.app_lt, W.app_bump, W.app_sum, W.bind_val,
      W.bind_ret, ↓reduceIte, Nat.reduceEqDiff, Nat.reduceBEq, Bool.false_eq_true, join36, join31, join26, join21, join16, join11, join5]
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
      W.bind_ret, ↓reduceIte, Nat.reduceEqDiff, Nat.reduceBEq, Bool.false_eq_true, join5, join11, join16, join21, join26, join31, join36, join40]
    | simp only [galts, bindL, ↓reduceIte, Nat.reduceBEq, Bool.false_eq_true]
    | split))
