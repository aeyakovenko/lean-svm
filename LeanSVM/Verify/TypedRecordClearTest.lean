import LeanSVM.Verify.Arguments
import LeanSVM.Compiler.Driver
import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.HandlerForm
import LeanSVM.Verify.TypedRecord

/-!
Records at run-time offsets: one position of a portfolio is closed (the shape of Percolator's `ClearDeadLeg`).
The handler written with record names and the one written with raw offsets give the same program.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.TypedRecordClearTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslArith LeanSVM.Verify.DslBranch

def badMagic : UInt64 := 7
def wrongMarket : UInt64 := 8
def wrongState : UInt64 := 9

/-! ### Records -/

svm_struct Market marker "MRKT" error badMagic where
  | status : u8 @ 4
  | reserved : u8 @ 5
  | maxFrontBps : u16 @ 6
  | marketId : u64 @ 8
  | activeLegs : u64 @ 16

/-- The numbers of one side of a market. The long side starts at byte 0, the short side 8 bytes later. -/
svm_struct Side unmarked where
  | oi : u64 @ 24
  | units : u64 @ 40
  | index : u64 @ 56
  | entry : u64 @ 72

svm_struct Portfolio marker "PFLO" error badMagic where
  | legCount : u8 @ 4
  | reserved : u8 @ 5
  | reserved2 : u16 @ 6
  | capital : u64 @ 8
  | lockedMm : u64 @ 16

/-- One position. -/
svm_struct Leg unmarked where
  | active : u8 @ 0
  | side : u8 @ 1
  | reserved : u16 @ 2
  | reserved2 : u32 @ 4
  | marketId : u64 @ 8
  | market : pubkey @ 16
  | units : u64 @ 48
  | entry : u64 @ 56
  | pnl : u64 @ 64
  | lockedMm : u64 @ 72

svm_record_theorems Market
svm_record_theorems Side
svm_record_theorems Portfolio
svm_record_theorems Leg

/-! ### The handler with names -/

accounts Clear := market, portfolio

structure Place where
  (leg side : UInt64)
  empty : Bool

structure Old where
  (word0 units locked oi total index openLegs capital lockedTotal : UInt64)

structure New where
  (oi total openLegs capital lockedTotal : UInt64)

@[inline] def closeOne : (Place × Old) → UInt64 → Scalar New
  | (_, o), _ => do
    let oi ← checkedSub o.oi o.units
    let total ← checkedSub o.total o.units
    let openLegs ← checkedSub o.openLegs 1
    let capital ← checkedAdd o.capital o.locked
    let lockedTotal ← checkedSub o.lockedTotal o.locked
    return ⟨oi, total, openLegs, capital, lockedTotal⟩

arguments CountArgs where
  n : u64

open Clear in
@[inline] def typed (_now : UInt64) : Handler 2 (Fin 2) 9 (Place × Old) New where
  targets := vec2 market portfolio
  specs := [(market, Market.accountOf 88 { writable := true }),
    (portfolio, Portfolio.accountOf 664 { writable := true })]
  distinct := [(market, portfolio)]
  errAlias := wrongState
  read := do
    check ((← Market.q.status market) == 1) wrongState
    let n ← CountArgs.arg.n
    check (n < 8) wrongState
    let leg := 24 + 80 * n
    check (← same (Leg.qAt.market portfolio leg) (.account market)) wrongMarket
    let word0 ← Leg.qAt.raw0 portfolio leg
    let side : UInt64 := if (word0 >>> 8) &&& 0xFF == 1 then 0 else 8
    check ((← Leg.qAt.entry portfolio leg) == (← Side.qAt.entry market side)) wrongState
    let place : Place := ⟨leg, side, (← Leg.qAt.pnl portfolio leg) == 0⟩
    return (place, ⟨word0, ← Leg.qAt.units portfolio leg, ← Leg.qAt.lockedMm portfolio leg,
      ← Side.qAt.oi market side, ← Side.qAt.units market side, ← Side.qAt.index market side,
      ← Market.q.activeLegs market, ← Portfolio.q.capital portfolio, ← Portfolio.q.lockedMm portfolio⟩)
  compute := closeOne
  fields := vec2
    (fun (p, x) _ n => Side.setAt p.side [.oi n.oi, .units n.total, .index x.index]
      (Market.set [.activeLegs n.openLegs]))
    (fun (p, x) _ n =>
      let sums (w : Writes) := Portfolio.set [.capital n.capital, .lockedMm n.lockedTotal]
        (Leg.setAt p.leg [.units 0, .lockedMm 0] w)
      condWrites p.empty
        (sums (Leg.setAt p.leg [.raw0 0, .marketId 0, .market Pubkey.zero, .entry 0]))
        (sums (Leg.setAt p.leg [.raw0 (x.word0 &&& ~~~((0xFF : UInt64) <<< 8))])))
  event := fun _ slot n => ⟨59, slot, n.capital, n.total, 0⟩

/-! ### The same handler with raw offsets -/

@[inline] def marketSpec : AccountSpec (Fin 2) :=
  { writable := true, owner := .program, minSize := 88, exactSize := some 88,
    tag := some (0, 0x544B524D), errTag := badMagic }

@[inline] def portfolioSpec : AccountSpec (Fin 2) :=
  { writable := true, owner := .program, minSize := 664, exactSize := some 664,
    tag := some (0, 0x4F4C4650), errTag := badMagic }

open Clear in
@[inline] def raw (_now : UInt64) : Handler 2 (Fin 2) 9 (Place × Old) New where
  targets := vec2 market portfolio
  specs := [(market, marketSpec), (portfolio, portfolioSpec)]
  distinct := [(market, portfolio)]
  errAlias := wrongState
  read := do
    check ((← byte market 4) == 1) wrongState
    let n ← CountArgs.arg.n
    check (n < 8) wrongState
    let leg := 24 + 80 * n
    check (← same (.field portfolio (leg + 16)) (.account market)) wrongMarket
    let word0 ← word portfolio leg
    let side : UInt64 := if (word0 >>> 8) &&& 0xFF == 1 then 0 else 8
    check ((← word portfolio (leg + 56)) == (← word market (side + 72))) wrongState
    let place : Place := ⟨leg, side, (← word portfolio (leg + 64)) == 0⟩
    return (place, ⟨word0, ← word portfolio (leg + 48), ← word portfolio (leg + 72),
      ← word market (side + 24), ← word market (side + 40), ← word market (side + 56),
      ← word market 16, ← word portfolio 8, ← word portfolio 16⟩)
  compute := closeOne
  fields := vec2
    (fun (p, x) _ n => .put (p.side + 24) n.oi <| .put (p.side + 40) n.total <|
      .put (p.side + 56) x.index <| .put 16 n.openLegs .nil)
    (fun (p, x) _ n =>
      let sums (w : Writes) := .put 8 n.capital <| .put 16 n.lockedTotal <|
        .put (p.leg + 48) 0 <| .put (p.leg + 72) 0 w
      condWrites p.empty
        (sums (.put p.leg 0 <| .put (p.leg + 8) 0 <| .put (p.leg + 16) 0 <| .put (p.leg + 24) 0 <|
          .put (p.leg + 32) 0 <| .put (p.leg + 40) 0 <| .put (p.leg + 56) 0 .nil))
        (sums (.put p.leg (x.word0 &&& ~~~((0xFF : UInt64) <<< 8)) .nil)))
  event := fun _ slot n => ⟨59, slot, n.capital, n.total, 0⟩

def typedEntry (input : Ptr) : SolanaM Unit := dsl_entry exactly typed LeanSVM.getClockSlot 1 input

def rawEntry (input : Ptr) : SolanaM Unit := dsl_entry exactly raw LeanSVM.getClockSlot 1 input

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← Lean.getEnv
  match LeanSVM.Compiler.compileEntrypoint env ``typedEntry, LeanSVM.Compiler.compileEntrypoint env ``rawEntry with
  | .ok x, .ok y => unless x.elfBytes == y.elfBytes do throwError "the two handlers give different programs"
  | .error e, _ => throwError "typed: {e}"
  | _, .error e => throwError "raw: {e}"

/-! ### What the statements say about a portfolio -/

/-- Closing a position clears its side byte and keeps the rest of its first word. -/
example (data : ByteArray) (leg : UInt64) (fit : leg.toNat + 80 ≤ data.size) (small : data.size < 2 ^ 64) (w : UInt64) :
    (Leg.readBytesAt (DslLifecycle.applyWordsBytes data (Leg.setAt leg [.raw0 w]).words) leg).side
      = (w >>> 8).toUInt8 := by
  rw [Leg.readBytesAt_setAt _ _ _ fit small]; rfl

/-- The position's stores leave the header unchanged. -/
example (data : ByteArray) (leg : UInt64) (ps : List Leg.Put) (after : 24 ≤ leg.toNat)
    (small : leg.toNat + 80 < 2 ^ 64) :
    Portfolio.readBytes (DslLifecycle.applyWordsBytes data (Leg.setAt leg ps).words) = Portfolio.readBytes data := by
  have miss := Leg.setAt_miss leg ps 0 24 small (Or.inl (by omega))
  exact Portfolio.readBytesAt_outside data 0 _ (by decide) miss

/-- One store list for the header and for the position at `leg`: the header and that position change, and the position
at `other` does not. -/
example (data : ByteArray) (leg other : UInt64) (capital : UInt64) (fit : leg.toNat + 80 ≤ data.size)
    (small : data.size < 2 ^ 64) (after : 24 ≤ leg.toNat) (afterOther : 24 ≤ other.toNat)
    (apart : other.toNat + 80 ≤ leg.toNat) :
    let new := DslLifecycle.applyWordsBytes data
      (Portfolio.set [.capital capital] (Leg.setAt leg [.units 0])).words
    Portfolio.readBytes new = { Portfolio.readBytes data with capital := capital } ∧
    Leg.readBytesAt new leg = { Leg.readBytesAt data leg with units := 0 } ∧
    Leg.readBytesAt new other = Leg.readBytesAt data other := by
  intro new
  have split : new = DslLifecycle.applyWordsBytes (DslLifecycle.applyWordsBytes data
      (Portfolio.set [.capital capital]).words) (Leg.setAt leg [.units 0]).words := by
    simp only [new]
    rw [Portfolio.set_words, DslLifecycle.applyWordsBytes_append]
  have size : (DslLifecycle.applyWordsBytes data (Portfolio.set [.capital capital]).words).size = data.size :=
    DslLifecycle.applyWordsBytes_size ..
  refine ⟨?_, ?_, ?_⟩
  · rw [split]
    refine (Portfolio.readBytesAt_outside _ 0 _ (by decide)
      (Leg.setAt_miss leg _ 0 24 (by omega) (Or.inl (by omega)))).trans ?_
    exact Portfolio.readBytes_set data _ (by omega)
  · rw [split, Leg.readBytesAt_setAt _ _ _ (by omega) (by omega),
      Leg.readBytesAt_outside data leg _ (by omega) (Portfolio.set_miss _ _ _ (by omega))]
    rfl
  · rw [split, Leg.readBytesAt_outside _ other _ (by omega) (Leg.setAt_miss leg _ _ _ (by omega) (Or.inl apart))]
    exact Leg.readBytesAt_outside data other _ (by omega) (Portfolio.set_miss _ _ _ (by omega))

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.TypedRecordClearTest."

end LeanSVM.Verify.TypedRecordClearTest
