import LeanSVM.Verify.DslAuto
import LeanSVM.Verify.TransactionHandlerKept
import LeanSVM.Verify.DslAccountsMacroTest

/-!
`dsl_safe` and `dsl_bounded` on handlers of the other test files: the handler before a close. `TransactionVaultTest`
uses them for handlers that make a call, `TransactionBallotTest` for one and two plain writes.
-/
namespace LeanSVM.Verify.DslAutoTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query
open VerifiedHandler DslAccountsMacroTest

example (now : UInt64) : (emptyEscrowNamed now).toUpdateN.Safe := by dsl_safe emptyEscrowNamed now
example (now : UInt64) : (emptyEscrowNamed now).toUpdateN.Bounded := by dsl_bounded emptyEscrowNamed now

/-- An account the program may write. -/
def cell : AccountSpec (Fin 3) := { writable := true, owner := .program, minSize := 48 }

/-- One write: the reads hold an address comparison and checked arithmetic. -/
def one : DslMultiWrite.VerifiedHandlerN 1 (Fin 3) 1 (Bool × UInt64 × UInt64) UInt64 where
  targets  := fun _ => 0
  specs    := [(0, cell), (1, cell), (2, {})]
  distinct := [(0, 1)]
  read     := do
    let same ← Query.same (.field 0 0) (.account 2)
    let a ← Query.word 0 8
    let b ← Query.word 1 0
    return (same, a, b)
  compute  := fun r _ => do
    Scalar.require r.1 1
    DslArith.requireLt r.2.1 100 2
    DslArith.checkedAdd r.2.1 r.2.2
  fields   := fun _ _ _ sum => Writes.put 8 sum Writes.nil
  event    := fun _ _ _ => ⟨0, 0, 0, 0, 0⟩

/-- Two writes. -/
def two : DslMultiWrite.VerifiedHandlerN 2 (Fin 3) 1 UInt64 UInt64 where
  targets  := fun i => if i.val == 0 then 0 else 1
  specs    := [(0, cell), (1, cell)]
  distinct := [(0, 1)]
  read     := Query.word 0 0
  compute  := fun a _ => Pure.pure a
  fields   := fun _ _ _ a => Writes.put 8 a Writes.nil
  event    := fun _ _ _ => ⟨0, 0, 0, 0, 0⟩

example : one.toUpdateN.Safe := by dsl_safe one
example : one.toUpdateN.Bounded := by dsl_bounded one
/-- The writes of a record, built by a definition of its own. -/
def record (a : UInt64) : Writes := Writes.put 0 a (Writes.put 40 a Writes.nil)

def viaRecord : DslMultiWrite.VerifiedHandlerN 1 (Fin 3) 1 UInt64 UInt64 :=
  { targets := fun _ => 0, specs := [(0, cell)], distinct := [], read := Query.word 0 0
    compute := fun a _ => Pure.pure a, fields := fun _ _ _ a => record a, event := fun _ _ _ => ⟨0, 0, 0, 0, 0⟩ }

/-- An offset that a byte of the data chooses. -/
def pick (k : UInt8) : UInt64 := if k == 0 then 8 else 16

def chosen : DslMultiWrite.VerifiedHandlerN 1 (Fin 3) 1 UInt64 UInt64 :=
  { viaRecord with read := do
      let k ← Query.byte 0 0
      Query.word 0 (pick k) }

example : chosen.toUpdateN.Bounded := by dsl_bounded chosen

/-- An account without a declared size, read only after the read has checked its size. -/
def guarded : DslMultiWrite.VerifiedHandlerN 1 (Fin 3) 1 UInt64 UInt64 :=
  { viaRecord with specs := [(0, cell), (2, {})], read := do
      let size ← Query.size 2
      let whole ← Query.branch (size == 64) (do return (← Query.byte 0 0) == 1) (Pure.pure false)
      let a ← Query.branch whole (Query.word 2 8) (Pure.pure 0)
      let b ← Query.branch whole (Query.word 2 48) (Pure.pure 0)
      return a + b }

example : guarded.toUpdateN.Bounded := by dsl_bounded guarded

/-- A read of a trailing account found by its key, inside a `shared` check of account 0. -/
def lookup : Query Unit 0 Unit := do
  let flag ← Query.byte () 32
  Query.branch (flag != 0)
    (Query.findTrailing (.field () 0) 1 2 { owner := .program, minSize := 48 } do
      let _ ← Query.word none 40
      Query.pure ())
    (Query.pure ())

def trailing : DslMultiWrite.VerifiedHandlerN 1 (Fin 3) 1 UInt64 UInt64 :=
  { viaRecord with read := do
      Query.shared 0 lookup (fun a pid first count => lookup.run ⟨fun _ => a, ⟨0, 0⟩, pid, ⟨first, count⟩⟩)
        (fun _ _ _ _ => rfl)
      Query.word 0 0 }

example : trailing.toUpdateN.Bounded := by dsl_bounded trailing

/-- The newest entry of a ring: its place is computed from two `u32`s of the data, and the query compares the size of
the account with it before it reads. -/
def ring : DslMultiWrite.VerifiedHandlerN 1 (Fin 3) 1 UInt64 UInt64 :=
  { viaRecord with specs := [(0, cell), (2, {})], read := do
      let size ← Query.size 2
      Query.check (size >= 64) 1
      let len ← Query.tag 2 0
      let cursor ← Query.tag 2 8
      let index := if len == 0 then 0 else (cursor.toUInt64 + len.toUInt64 - 1) % len.toUInt64
      let entry := 16 + index * 48
      Query.check (size >= entry + 48) 1
      Query.word 2 (entry + 8) }

example : ring.toUpdateN.Bounded := by dsl_bounded ring

example : viaRecord.toUpdateN.Safe := by dsl_safe viaRecord
example : two.toUpdateN.Safe := by dsl_safe two
example : two.toUpdateN.Bounded := by dsl_bounded two

/-- The step facts of `k` writes: accounts of other programs are as before. -/
example (pid : Pubkey) : KeepsForeign (Handler.entry (fun _ => { two with }) getClockSlot) pid :=
  .handler (fun _ => { two with }) (fun _ => by dsl_safe two) (fun _ => by dsl_bounded two) (fun _ _ _ _ => rfl) _

/-- `dsl_unpack` states the conditions on the accounts, with the comparison and the arithmetic opened. -/
example (x : Query.Inputs (Fin 3)) (slot : UInt64) (r : Bool × UInt64 × UInt64) (sum : UInt64)
    (read : one.read.eval x = .ok r) (compute : (one.compute r slot).eval = .ok sum) :
    sum = r.2.1 + r.2.2 ∧ r.2.1 = byteArrayReadU64 (x.acct 0).data 8 := by
  dsl_unpack one at read compute
  obtain ⟨_, _, _, added, _⟩ := compute
  subst read
  exact ⟨added, rfl⟩

/-- A handler with an argument: the tactics take it after the name. -/
def stamp (now : UInt64) : DslMultiWrite.VerifiedHandlerN 1 (Fin 3) 1 (Bool × UInt64 × UInt64) UInt64 :=
  { one with compute := fun _ _ => Pure.pure now }

example (now : UInt64) : (stamp now).toUpdateN.Safe := by dsl_safe stamp now
example (now : UInt64) : (stamp now).toUpdateN.Bounded := by dsl_bounded stamp now

/-- A read built from the handler's own queries: `dsl_bounded` unfolds them. -/
def ownWord : Query (Fin 3) 1 UInt64 := Query.word 0 8

def ownPair : Query (Fin 3) 1 (Bool × UInt64 × UInt64) := do
  let a ← ownWord
  return (true, a, a)

def built : DslMultiWrite.VerifiedHandlerN 1 (Fin 3) 1 (Bool × UInt64 × UInt64) UInt64 :=
  { one with read := ownPair }

example : built.toUpdateN.Bounded := by dsl_bounded built

/-- A write to an account that the handler does not declare writable. -/
def readOnly : DslMultiWrite.VerifiedHandlerN 1 (Fin 1) 1 Unit Unit where
  targets  := fun _ => 0
  specs    := [(0, { owner := .program, minSize := 8 })]
  distinct := []
  read     := Pure.pure ()
  compute  := fun _ _ => Pure.pure ()
  fields   := fun _ _ _ _ => Writes.put 0 1 Writes.nil
  event    := fun _ _ _ => ⟨0, 0, 0, 0, 0⟩

example : True := by
  fail_if_success
    have : readOnly.toUpdateN.Safe := by dsl_safe readOnly
  trivial

/-- The same with the account declared writable: `dsl_safe` proves it, so the refusal above is about that. -/
def written : DslMultiWrite.VerifiedHandlerN 1 (Fin 1) 1 Unit Unit where
  targets  := fun _ => 0
  specs    := [(0, { writable := true, owner := .program, minSize := 8 })]
  distinct := []
  read     := Pure.pure ()
  compute  := fun _ _ => Pure.pure ()
  fields   := fun _ _ _ _ => Writes.put 0 1 Writes.nil
  event    := fun _ _ _ => ⟨0, 0, 0, 0, 0⟩

example : written.toUpdateN.Safe := by dsl_safe written

end LeanSVM.Verify.DslAutoTest
