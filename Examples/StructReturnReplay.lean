import LeanSVM.Verify.PassedWalkCommand
import LeanSVM.Verify.DslBoundCpiExt
import LeanSVM.Verify.DslGenericEntry

/-!
Certification regression for lean-svm#224. `loadState` returns a four-word struct, and the step that
follows reads one of them. The load cannot fail, so the compiled join does not test a tag.
-/

set_option autoImplicit false

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.PassedWalk LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.DslGenericEntry LeanSVM.Verify.DslBoundCpiExt
open LeanSVM.Verify.DslLifecycle

namespace Examples.StructReturnReplay

@[inline, dsl_unroll] def mainCall (w : Walk 5 0 16 56 UInt64 UInt64 UInt8 (State × UInt64))
    (call : BoundCpiSpecExt (Fin 5) UInt64 State)
    (loop₁ loop₂ : AccountView → Ptr → Ptr → UInt64 → UInt64 → SolanaM Unit)
    (clock : SolanaM UInt64) (input : Ptr) : SolanaM Unit :=
  withPrefixTrailing 5 input w.errDup fun cur => do
    let slot ← clock
    SolanaM.require (cur.ix.len >= 0) Err.invalidInstructionData
    let a ← (guardedRead w.specs Err.invalidAccountData w.distinct w.read).run cur
    let count := cur.rest.count
    SolanaM.require (count <= w.max) w.errCount
    let head := AccountView.dataPtr (cur.slot w.table.acc)
    let first := head + w.table.first
    let used ← countUsed first w.table.count (layout w.table.size w.table.used w.table.id) 0 0
    SolanaM.require (used == count) w.errCount
    let run ← stackAlloc 120
    saveState run (w.start a slot)
    storeU64 run 32 0
    storeU64 run 48 cur.pid
    saveKeys cur.slot w.backRefs 56 run
    loop₁ cur.rest.start first run count 0
    let s ← (w.decide a (← loadState run)).run
    saveState run s
    call.toAfter a slot (← loadState run) cur
    loop₂ cur.rest.start first run count 0
    sumAll first w.table.size w.table.count w.sums fun sums => do
      (w.finish a (← loadState run) sums).emit head (pure ())

def recV : View 56 UInt8 := View.u8 0
def amt (_ : UInt8) : View 16 UInt64 := View.u64 8

def walk : Walk 5 0 16 56 UInt64 UInt64 UInt8 (State × UInt64) where
  specs := [(0, { writable := true, owner := .program, minSize := 232 }), (3, { signer := true })]
  passed := { writable := true, owner := .program, minSize := 16 }
  table := { acc := 0, first := 8, size := 56, count := 4, used := 0, id := 8, key := 16, accId := 0 }
  max := 4
  read := Pure.pure 0
  start _ _ := ⟨0, 0, 0, 0⟩
  look := { row := recV, acc := amt, compute := fun s a _ => Scalar.pure { s with a := s.a + a } }
  decide _ s := Scalar.pure s
  step := { row := recV, acc := amt, compute := fun s a _ => Scalar.pure (s, a), next := (·.1),
            accWords := fun _ => .put 8 0 .nil, recWords := fun p => .put 48 p.2 .nil }
  sums := [48]
  finish _ _ sums := .put 0 (sums.headD 0) .nil

/-- Mint the total of pass 1. -/
def mintTotal : BoundCpiSpecExt (Fin 5) UInt64 State :=
  .unsigned (.const splTokenProgId) 4 256 16
    (fun _ _ s => IxBytes.u8 7 (IxBytes.u64 s.a IxBytes.nil))
    (fun _ _ _ => BoundEntries.cons 1 true false (BoundEntries.cons 2 true false
      (BoundEntries.cons 3 false true BoundEntries.nil)))

svm_passed_walk w := walk

def entry (input : Ptr) : SolanaM Unit :=
  unroll_entry_flat [mainCall, walk, amt, recV, mintTotal] (mainCall walk mintTotal w.loop₁ w.loop₂ getClockSlot input)

end Examples.StructReturnReplay
