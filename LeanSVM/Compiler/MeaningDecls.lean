import LeanSVM.Compiler.LowerSource

/-!
The lowered bodies of the SDK functions that stay calls in compiled code (lean-svm#173). No proofs
here: the generator compares a program's declarations with these, and `MeaningSdk` proves them.
-/

set_option autoImplicit false

namespace LeanSVM.Compiler.Meaning

open LeanSVM.Compiler.LowerSource

def skipDecl : MonoDecl :=
  { name := `LeanSVM.Input.skipAccounts, params := [0, 1, 2], body := MonoCode.letBind 3 (MonoRhs.atom (MonoAtom.lit
  (MonoLit.uint64 0))) (MonoCode.letBind 4 (MonoRhs.app `UInt64.decEq [MonoAtom.var 1, MonoAtom.var 3])
  (MonoCode.cases 4 [(0, [], MonoCode.letBind 5 (MonoRhs.app `LeanSVM.AccountView.nextCursor [MonoAtom.var 0,
  MonoAtom.var 2]) (MonoCode.cases 5 [(0, [6, 7], MonoCode.letBind 8 (MonoRhs.atom (MonoAtom.lit (MonoLit.uint64 1)))
  (MonoCode.letBind 9 (MonoRhs.app `UInt64.sub [MonoAtom.var 1, MonoAtom.var 8]) (MonoCode.letBind 10 (MonoRhs.app
  `LeanSVM.Input.skipAccounts [MonoAtom.var 6, MonoAtom.var 9, MonoAtom.var 7]) (MonoCode.ret 10)))), (1, [6, 7],
  MonoCode.ret 5)] none)), (1, [], MonoCode.letBind 5 (MonoRhs.ctor 0 [MonoAtom.var 0, MonoAtom.var 2]) (MonoCode.ret
  5))] none)) }

def nextDecl : MonoDecl :=
  { name := `LeanSVM.AccountView.nextCursor, params := [0, 1], body := MonoCode.letBind 2 (MonoRhs.app
  `LeanSVM.rawLoadU8 [MonoAtom.var 0, MonoAtom.var 1]) (MonoCode.cases 2 [(0, [3, 4], MonoCode.letBind 5 (MonoRhs.atom
  (MonoAtom.lit (MonoLit.uint8 255))) (MonoCode.letBind 6 (MonoRhs.app `UInt8.decEq [MonoAtom.var 3, MonoAtom.var 5])
  (MonoCode.cases 6 [(0, [], MonoCode.letBind 7 (MonoRhs.atom (MonoAtom.lit (MonoLit.uint64 8))) (MonoCode.letBind 8
  (MonoRhs.app `UInt64.add [MonoAtom.var 0, MonoAtom.var 7]) (MonoCode.letBind 9 (MonoRhs.ctor 0 [MonoAtom.var 8,
  MonoAtom.var 4]) (MonoCode.ret 9)))), (1, [], MonoCode.letBind 7 (MonoRhs.atom (MonoAtom.lit (MonoLit.uint64 80)))
  (MonoCode.letBind 8 (MonoRhs.app `UInt64.add [MonoAtom.var 0, MonoAtom.var 7]) (MonoCode.letBind 9 (MonoRhs.app
  `LeanSVM.rawLoadU64 [MonoAtom.var 8, MonoAtom.var 4]) (MonoCode.cases 9 [(0, [10, 11], MonoCode.letBind 12
  (MonoRhs.atom (MonoAtom.lit (MonoLit.uint64 10343))) (MonoCode.letBind 13 (MonoRhs.app `UInt64.add [MonoAtom.var 10,
  MonoAtom.var 12]) (MonoCode.letBind 14 (MonoRhs.atom (MonoAtom.lit (MonoLit.uint64 18446744073709551608)))
  (MonoCode.letBind 15 (MonoRhs.app `UInt64.land [MonoAtom.var 13, MonoAtom.var 14]) (MonoCode.letBind 16 (MonoRhs.app
  `UInt64.add [MonoAtom.var 0, MonoAtom.var 15]) (MonoCode.letBind 17 (MonoRhs.ctor 0 [MonoAtom.var 16, MonoAtom.var
  11]) (MonoCode.ret 17))))))), (1, [10, 11], MonoCode.unreach)] none))))] none))), (1, [3, 4], MonoCode.unreach)]
  none) }

def pubkeyEqDecl : MonoDecl :=
  { name := `LeanSVM.pubkeyEq, params := [0, 1, 2], body := MonoCode.letBind 3 (MonoRhs.app `LeanSVM.rawLoadU64
  [MonoAtom.var 0, MonoAtom.var 2]) (MonoCode.cases 3 [(0, [4, 5], MonoCode.letBind 6 (MonoRhs.app `LeanSVM.rawLoadU64
  [MonoAtom.var 1, MonoAtom.var 5]) (MonoCode.cases 6 [(0, [7, 8], MonoCode.letBind 9 (MonoRhs.app `UInt64.decEq
  [MonoAtom.var 4, MonoAtom.var 7]) (MonoCode.cases 9 [(0, [], MonoCode.letBind 10 (MonoRhs.ctor 0 [MonoAtom.var 9,
  MonoAtom.var 8]) (MonoCode.ret 10)), (1, [], MonoCode.letBind 10 (MonoRhs.atom (MonoAtom.lit (MonoLit.uint64 8)))
  (MonoCode.letBind 11 (MonoRhs.app `UInt64.add [MonoAtom.var 0, MonoAtom.var 10]) (MonoCode.letBind 12 (MonoRhs.app
  `LeanSVM.rawLoadU64 [MonoAtom.var 11, MonoAtom.var 8]) (MonoCode.cases 12 [(0, [13, 14], MonoCode.letBind 15
  (MonoRhs.app `UInt64.add [MonoAtom.var 1, MonoAtom.var 10]) (MonoCode.letBind 16 (MonoRhs.app `LeanSVM.rawLoadU64
  [MonoAtom.var 15, MonoAtom.var 14]) (MonoCode.cases 16 [(0, [17, 18], MonoCode.letBind 19 (MonoRhs.ctor 0 [])
  (MonoCode.letBind 20 (MonoRhs.app `UInt64.decEq [MonoAtom.var 13, MonoAtom.var 17]) (MonoCode.cases 20 [(0, [],
  MonoCode.letBind 21 (MonoRhs.ctor 0 [MonoAtom.var 19, MonoAtom.var 18]) (MonoCode.ret 21)), (1, [], MonoCode.letBind
  21 (MonoRhs.atom (MonoAtom.lit (MonoLit.uint64 16))) (MonoCode.letBind 22 (MonoRhs.app `UInt64.add [MonoAtom.var 0,
  MonoAtom.var 21]) (MonoCode.letBind 23 (MonoRhs.app `LeanSVM.rawLoadU64 [MonoAtom.var 22, MonoAtom.var 18])
  (MonoCode.cases 23 [(0, [24, 25], MonoCode.letBind 26 (MonoRhs.app `UInt64.add [MonoAtom.var 1, MonoAtom.var 21])
  (MonoCode.letBind 27 (MonoRhs.app `LeanSVM.rawLoadU64 [MonoAtom.var 26, MonoAtom.var 25]) (MonoCode.cases 27 [(0,
  [28, 29], MonoCode.letBind 30 (MonoRhs.app `UInt64.decEq [MonoAtom.var 24, MonoAtom.var 28]) (MonoCode.cases 30 [(0,
  [], MonoCode.letBind 31 (MonoRhs.ctor 0 [MonoAtom.var 19, MonoAtom.var 29]) (MonoCode.ret 31)), (1, [],
  MonoCode.letBind 31 (MonoRhs.atom (MonoAtom.lit (MonoLit.uint64 24))) (MonoCode.letBind 32 (MonoRhs.app `UInt64.add
  [MonoAtom.var 0, MonoAtom.var 31]) (MonoCode.letBind 33 (MonoRhs.app `LeanSVM.rawLoadU64 [MonoAtom.var 32,
  MonoAtom.var 29]) (MonoCode.cases 33 [(0, [34, 35], MonoCode.letBind 36 (MonoRhs.app `UInt64.add [MonoAtom.var 1,
  MonoAtom.var 31]) (MonoCode.letBind 37 (MonoRhs.app `LeanSVM.rawLoadU64 [MonoAtom.var 36, MonoAtom.var 35])
  (MonoCode.cases 37 [(0, [38, 39], MonoCode.letBind 40 (MonoRhs.app `UInt64.decEq [MonoAtom.var 34, MonoAtom.var 38])
  (MonoCode.letBind 41 (MonoRhs.ctor 0 [MonoAtom.var 40, MonoAtom.var 39]) (MonoCode.ret 41))), (1, [38, 39],
  MonoCode.unreach)] none))), (1, [34, 35], MonoCode.unreach)] none))))] none)), (1, [28, 29], MonoCode.unreach)]
  none))), (1, [24, 25], MonoCode.unreach)] none))))] none))), (1, [17, 18], MonoCode.unreach)] none))), (1, [13, 14],
  MonoCode.unreach)] none))))] none)), (1, [7, 8], MonoCode.unreach)] none)), (1, [4, 5], MonoCode.unreach)] none) }

end LeanSVM.Compiler.Meaning
