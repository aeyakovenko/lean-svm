import LeanSVM.Verify.Arguments
import LeanSVM.Compiler.Driver
import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.HandlerForm
import LeanSVM.Verify.TransactionStepFacts
import LeanSVM.Verify.TypedRecord

/-!
Records in declared handlers: the same handler written with record names and with raw offsets gives the same program.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.TypedRecordTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslArith LeanSVM.Verify.DslBranch

def badMagic : UInt64 := 7
def notOwner : UInt64 := 8
def notPending : UInt64 := 9

svm_struct Receipt marker "INSR" error badMagic where
  | shares : u64
  | pool : pubkey
  | owner : pubkey
  | lastDepositSlot : u64
  | pending : u64
  | unlockSlot : u64
  | startSlot : u64
  | requestSlot : u64
  | exitCap : u64
  | minShares : u64

/-- A marker word with two bytes beside the marker. -/
svm_struct Pool marker "INSP" error badMagic where
  | bump : u8 @ 4
  | kind : u8 @ 5
  | reserved : u16 @ 6
  | total : u64 @ 8
  | admin : pubkey @ 16

/-- A record inside another account. Byte 1 of its first word is its side. -/
svm_struct Leg unmarked where
  | active : u8
  | side : u8
  | reserved : u16
  | reserved2 : u32
  | marketId : u64 @ 8
  | market : pubkey
  | units : u64
  | locked : u64

/-- Narrow fields of three widths in the marker's word, and no `error`. -/
svm_struct Narrow marker "NRRW" where
  | tier : u32 @ 8
  | bits : u16 @ 12
  | flag : u8 @ 14
  | spare : u8 @ 15

/-- A field whose name starts with `raw` is an ordinary field. -/
svm_struct Basis unmarked where
  | rawBasis : u64
  | rawBasisShort : u64

/-- A plain `svm_struct` next to records: unchanged. -/
svm_struct Plain where
  | magic : u32 @ 0
  | count : u64 @ 8

svm_record_theorems Receipt
svm_record_theorems Pool
svm_record_theorems Leg
svm_record_theorems Narrow
svm_record_theorems Basis

/-- A `u16` field has a reader like the other narrow ones, with a theorem and a fit. -/
example {l : Nat} (x : Query.Inputs (Fin 1)) :
    (Narrow.q.bits (l := l) (0 : Fin 1)).eval x = .ok (Narrow.readBytes (x.acct 0).data).bits :=
  Narrow.eval_q.bits x 0

example {l : Nat} (x : Query.Inputs (Fin 1)) (fit : Query.Fits x (0 : Fin 1) 12 2) :
    (Narrow.q.bits (l := l) (0 : Fin 1)).bounded x :=
  Query.u16_bounded 0 12 x (by decide) fit

accounts Cancel := receipt, owner

/-! ### `CancelWithdraw` -/

open Cancel in
@[inline] def cancelTyped (_now : UInt64) : Handler 1 (Fin 2) 1 Unit Unit where
  targets := fun _ => receipt
  specs := [(receipt, Receipt.account { writable := true }), (owner, { signer := true })]
  read := do
    check (← same (Receipt.q.owner receipt) (.account owner)) notOwner
    check ((← Receipt.q.pending receipt) != 0) notPending
  compute := fun _ _ => ⟨SolanaM.pure (), .ok (), fun _ => rfl⟩
  fields := fun _ _ slot _ =>
    Receipt.set [.pending 0, .requestSlot 0, .unlockSlot 0, .exitCap 0, .startSlot slot]
  event := fun _ slot _ => ⟨56, slot, 0, 0, 0⟩

open Cancel in
@[inline] def cancelRaw (_now : UInt64) : Handler 1 (Fin 2) 1 Unit Unit where
  targets := fun _ => receipt
  specs := [
    (receipt, { writable := true, owner := .program, minSize := 136, exactSize := some 136,
                tag := some (0, 0x52534E49), errTag := badMagic }),
    (owner, { signer := true })]
  read := do
    check (← same (.field receipt 48) (.account owner)) notOwner
    check ((← word receipt 88) != 0) notPending
  compute := fun _ _ => ⟨SolanaM.pure (), .ok (), fun _ => rfl⟩
  fields := fun _ _ slot _ => .put 88 0 <| .put 112 0 <| .put 96 0 <| .put 120 0 <| .put 104 slot .nil
  event := fun _ slot _ => ⟨56, slot, 0, 0, 0⟩

def cancelTypedEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry exactly cancelTyped LeanSVM.getClockSlot 1 input

def cancelRawEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry exactly cancelRaw LeanSVM.getClockSlot 1 input

/-! ### Bytes beside the marker, keys, and a record at a run-time offset -/

accounts Move := pool, book

@[inline] def bookSpec : AccountSpec (Fin 2) :=
  { writable := true, owner := .program, minSize := 976, exactSize := some 976 }

@[inline] def poolSpecRaw : AccountSpec (Fin 2) :=
  { writable := true, owner := .program, minSize := 48, exactSize := some 48,
    tag := some (0, 0x50534E49), errTag := badMagic }

arguments IndexArgs where
  idx : u64

open Move in
@[inline] def moveTyped (_now : UInt64) : Handler 2 (Fin 2) 9 (UInt8 × UInt64 × UInt64) UInt64 where
  targets := vec2 pool book
  specs := [(pool, Pool.account { writable := true }), (book, bookSpec)]
  distinct := [(pool, book)]
  read := do
    let idx ← IndexArgs.arg.idx
    check (idx < 8) notPending
    let leg := 144 + 104 * idx
    check (← same (Leg.qAt.market book leg) (.account pool)) notOwner
    let side ← Leg.qAt.side book leg
    check (side != 0) notPending
    check ((← Pool.q.kind pool) == 1) notPending
    return (← Pool.q.bump pool, leg, ← Leg.qAt.units book leg)
  compute := fun (_, _, units) _ => checkedSub units 1
  fields := vec2
    (fun (bump, _, _) _ total => Pool.set [.header bump 2 0, .total total, .admin ⟨total, 0, 0, 0⟩])
    (fun (_, leg, _) slot rest => Leg.setAt leg [.units rest, .marketId slot, .word0 1 0 0 0])
  event := fun _ slot total => ⟨58, slot, total, 0, 0⟩

open Move in
@[inline] def moveRaw (_now : UInt64) : Handler 2 (Fin 2) 9 (UInt8 × UInt64 × UInt64) UInt64 where
  targets := vec2 pool book
  specs := [(pool, poolSpecRaw), (book, bookSpec)]
  distinct := [(pool, book)]
  read := do
    let idx ← IndexArgs.arg.idx
    check (idx < 8) notPending
    let leg := 144 + 104 * idx
    check (← same (.field book (leg + 16)) (.account pool)) notOwner
    let side ← byte book (leg + 1)
    check (side != 0) notPending
    check ((← byte pool 5) == 1) notPending
    return (← byte pool 4, leg, ← word book (leg + 48))
  compute := fun (_, _, units) _ => checkedSub units 1
  fields := vec2
    (fun (bump, _, _) _ total =>
      .put 0 ((0x50534E49 : UInt32).toUInt64 ||| bump.toUInt64 <<< 32 ||| (2 : UInt8).toUInt64 <<< 40) <|
      .put 8 total <| .put 16 total <| .put 24 0 <| .put 32 0 <| .put 40 0 .nil)
    (fun (_, leg, _) slot rest =>
      .put (leg + 48) rest <| .put (leg + 8) slot <|
      .put leg ((1 : UInt8).toUInt64 ||| (0 : UInt8).toUInt64 <<< 8) .nil)
  event := fun _ slot total => ⟨58, slot, total, 0, 0⟩

def moveTypedEntry (input : Ptr) : SolanaM Unit := dsl_entry moveTyped LeanSVM.getClockSlot 1 input

def moveRawEntry (input : Ptr) : SolanaM Unit := dsl_entry moveRaw LeanSVM.getClockSlot 1 input

/-! ### Creating a record -/

@[inline] def emptyPool : AccountSpec (Fin 2) :=
  { writable := true, owner := .program, minSize := 48, exactSize := some 48 }

open Move in
@[inline] def initTyped (_now : UInt64) : Handler 1 (Fin 2) 9 UInt64 Unit where
  targets := fun _ => pool
  specs := [(pool, emptyPool)]
  read := IndexArgs.arg.idx
  compute := fun _ _ => ⟨SolanaM.pure (), .ok (), fun _ => rfl⟩
  fields := fun _ n _ _ =>
    Pool.init { bump := 1, kind := 2, reserved := 0, total := n, admin := ⟨n, 0, 0, 0⟩ }
  event := fun _ slot _ => ⟨57, slot, 0, 0, 0⟩

open Move in
@[inline] def initRaw (_now : UInt64) : Handler 1 (Fin 2) 9 UInt64 Unit where
  targets := fun _ => pool
  specs := [(pool, emptyPool)]
  read := IndexArgs.arg.idx
  compute := fun _ _ => ⟨SolanaM.pure (), .ok (), fun _ => rfl⟩
  fields := fun _ n _ _ =>
    .put 0 ((0x50534E49 : UInt32).toUInt64 ||| (1 : UInt8).toUInt64 <<< 32 ||| (2 : UInt8).toUInt64 <<< 40 |||
      (0 : UInt16).toUInt64 <<< 48) <| .put 8 n <| .put 16 n <| .put 24 0 <| .put 32 0 <| .put 40 0 .nil
  event := fun _ slot _ => ⟨57, slot, 0, 0, 0⟩

def initTypedEntry (input : Ptr) : SolanaM Unit := dsl_entry exactly initTyped LeanSVM.getClockSlot 1 input

def initRawEntry (input : Ptr) : SolanaM Unit := dsl_entry exactly initRaw LeanSVM.getClockSlot 1 input

/-! ### What the statements about a record look like -/

/-- A read is the field of the record that the promise speaks about. -/
example (x : Query.Inputs (Fin 2)) :
    (Receipt.q.pending (l := 1) 0).eval x = .ok (Receipt.readBytes (x.acct 0).data).pending := rfl

/-- The stores of a `set` list, as `Handler.ran`'s `Wrote` applies them to the account. -/
example (db : HandlerContract.AccountDb) (k : Pubkey) (slot : UInt64) (fit : 136 ≤ (db k).data.size) :
    let stores := (Receipt.set [.pending 0, .startSlot slot]).words
    Receipt.readBytes ((HandlerContract.Contract.words k stores).apply db k).data
      = { Receipt.readBytes (db k).data with pending := 0, startSlot := slot } := by
  intro stores
  rw [DslLifecycle.contract_words_apply_data, Receipt.readBytes_set _ _ fit]; rfl

/-- The same for a record that starts at byte `leg`, with fields that share a word. -/
example (data : ByteArray) (leg units : UInt64) (fit : leg.toNat + 64 ≤ data.size) (small : data.size < 2 ^ 64) :
    Leg.readBytesAt (DslLifecycle.applyWordsBytes data (Leg.setAt leg [.units units, .word0 1 0 0 0]).words) leg
      = { Leg.readBytesAt data leg with units := units, active := 1, side := 0, reserved := 0, reserved2 := 0 } := by
  rw [Leg.readBytesAt_setAt _ _ _ fit small]; rfl

/-- The marker's word keeps the marker and takes the fields beside it. -/
example (data : ByteArray) (bump kind : UInt8) (fit : 48 ≤ data.size) :
    Pool.readBytes (DslLifecycle.applyWordsBytes data (Pool.set [.header bump kind 0]).words)
      = { Pool.readBytes data with bump := bump, kind := kind, reserved := 0 } ∧
    byteArrayReadU32 (DslLifecycle.applyWordsBytes data (Pool.set [.header bump kind 0]).words) 0 = Pool.marker := by
  refine ⟨by rw [Pool.readBytes_set _ _ fit]; rfl, ?_⟩
  change byteArrayReadU32 (TypedRecord.store data 0 _) 0 = _
  rw [TypedRecord.read32_in data 0 0 _ (by omega)]
  change _ = (0x50534E49 : UInt32)
  generalize (0x50534E49 : UInt32) = m
  record_bits UInt32.toBitVec_inj.mp

/-- `u32`, `u16` and `u8` fields of one word are written together. -/
example (data : ByteArray) (tier : UInt32) (bits : UInt16) (flag spare : UInt8) (fit : 16 ≤ data.size) :
    Narrow.readBytes (DslLifecycle.applyWordsBytes data (Narrow.set [.word1 tier bits flag spare]).words)
      = { tier, bits, flag, spare } := by
  rw [Narrow.readBytes_set _ _ fit]; rfl

example : (Narrow.account (ι := Fin 1) {}).errTag = Err.invalidAccountData := rfl

/-- From a successful run: `Handler.ran` hands out a `Wrote`, and this is what it says about the receipt. -/
example {c c' : Chain} {pid k : Pubkey} {slot : UInt64} {a : ChainAcct}
    (wrote : Wrote c c' pid [(k, (Receipt.set [.pending 0, .startSlot slot]).words)])
    (got : c.accts k = some a) (fit : 136 ≤ a.data.size) :
    ∃ a', c'.accts k = some a' ∧
      Receipt.readBytes a'.data = { Receipt.readBytes a.data with pending := 0, startSlot := slot } := by
  refine ⟨_, wrote.written _ (List.mem_singleton.mpr rfl) a got, ?_⟩
  change Receipt.readBytes (afterWrites a _) = _
  rw [TypedRecord.afterWrites_eq, Receipt.readBytes_set _ _ fit]; rfl

/-- No put list changes the marker. -/
example (data : ByteArray) (bump : UInt8) (fit : 48 ≤ data.size) (marked : byteArrayReadU32 data 0 = Pool.marker) :
    byteArrayReadU32 (DslLifecycle.applyWordsBytes data (Pool.set [.header bump 0 0, .total 1]).words) 0
      = Pool.marker :=
  Pool.set_marker data _ fit marked

/-- `init` creates a record whatever the account held before: every field, and the marker. -/
example (data : ByteArray) (pool : Pool) (fit : 48 ≤ data.size) :
    let new := DslLifecycle.applyWordsBytes data (Pool.init pool).words
    Pool.readBytes new = pool ∧ byteArrayReadU32 new 0 = Pool.marker :=
  ⟨Pool.readBytes_init data pool fit, Pool.init_marker data pool fit⟩

/-- A store to the position at `leg` leaves every other byte of the account, so also the other positions. -/
example (data : ByteArray) (leg units : UInt64) (j : Nat) (small : leg.toNat + 64 < 2 ^ 64)
    (other : leg.toNat + 64 ≤ j) :
    byteArrayRead (DslLifecycle.applyWordsBytes data (Leg.setAt leg [.units units]).words) j = byteArrayRead data j :=
  Leg.setAt_bytes data leg _ j small (Or.inr other)

/-! ### What does not type-check -/

-- a field the record does not have
#guard_msgs (drop info) in
#check_failure (Receipt.set [.total 0])
-- a value of the wrong width
#guard_msgs (drop info) in
#check_failure (fun v : UInt8 => Receipt.set [.pending v])
#guard_msgs (drop info) in
#check_failure (fun _v : UInt64 => Pool.set [.header _v 0 0])
-- a field of another record
#guard_msgs (drop info) in
#check_failure (Receipt.set [(Pool.Put.total 0)])
#guard_msgs (drop info) in
#check_failure (Receipt.q.total (l := 1) (0 : Fin 2))

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← Lean.getEnv
  for (a, b) in [(``cancelTypedEntry, ``cancelRawEntry), (``moveTypedEntry, ``moveRawEntry),
      (``initTypedEntry, ``initRawEntry)] do
    match LeanSVM.Compiler.compileEntrypoint env a, LeanSVM.Compiler.compileEntrypoint env b with
    | .ok x, .ok y => unless x.elfBytes == y.elfBytes do throwError "{a} and {b} give different programs"
    | .error e, _ => throwError "{a}: {e}"
    | _, .error e => throwError "{b}: {e}"

#guard_msgs (drop info) in
#check_failure ({ bump := 0, kind := 0, reserved := 0, total := 0 } : Pool)

/-- error: bytes 6, 7 are stored together with this field: declare them, for example as `reserved` fields -/
#guard_msgs in
svm_struct Gap marker "GAPS" where
  | bump : u8 @ 4
  | kind : u8 @ 5
  | total : u64 @ 8

/-- error: a u64 or pubkey field must start at a multiple of 8 -/
#guard_msgs in
svm_struct Skew unmarked where
  | early : u8 @ 0
  | late : u64 @ 12

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.TypedRecordTest."

end LeanSVM.Verify.TypedRecordTest
