import LeanSVM.Svm.CheckerReplacedFixtures.Impl

/-! The same in a deployed module. The entry uses none of it. -/
set_option autoImplicit false

namespace LeanSVM.Svm.CheckerReplacedFixtures.Program
open LeanSVM

def plain (n : UInt64) : UInt64 := n
def other (n : UInt64) : UInt64 := n + 100

@[implemented_by other] def byAttribute (n : UInt64) : UInt64 := n
noncomputable def byName._unsafe_rec (n : UInt64) : UInt64 := n + 100
noncomputable def byName (n : UInt64) : UInt64 := n
@[extern "other"] def byExtern (n : UInt64) : UInt64 := n
theorem byEquation : @plain = @plain := rfl
attribute [local csimp] byEquation
unsafe def byUnsafe (n : UInt64) : UInt64 := n
partial def byPartial (n : UInt64) : UInt64 := byPartial (n + 1)
opaque byOpaque : UInt64
initialize byInitialize : UInt64 ← pure 5
initialize byInit : Unit ← pure ()
def start : IO UInt64 := pure 9
@[init start] def byStart : UInt64 := 1

/-! Lean replaces code for these itself, and that is fine. -/
inductive Side | long | short | none
deriving DecidableEq
def halvings (n : Nat) : Nat := if n = 0 then 0 else halvings (n / 2) + 1

def entry (_ : Ptr) : SolanaM Unit := pure ()

end LeanSVM.Svm.CheckerReplacedFixtures.Program
