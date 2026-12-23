import LeanSVM.Compiler.Driver
import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.TypedRecord

/-!
Records in declared handlers: the same handler written with record names and with raw offsets gives the same program.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.TypedRecordTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslEvent
open LeanSVM.Verify.DslArith LeanSVM.Verify.DslMultiWrite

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
  | total : u64 @ 8
  | admin : pubkey @ 16

/-- A record inside another account. Byte 1 of its first word is its side. -/
svm_struct Leg unmarked where
  | active : u8
  | side : u8
  | marketId : u64 @ 8
  | market : pubkey
  | units : u64
  | locked : u64

accounts Cancel := receipt, owner

/-! ### `CancelWithdraw` -/

open Cancel in
@[inline] def cancelTyped : VerifiedHandlerEv (Fin 2) 1 Unit Unit where
  target := receipt
  specs := [(receipt, Receipt.account { writable := true }), (owner, { signer := true })]
  read := do
    check (← same (Receipt.q.owner receipt) (.account owner)) notOwner
    check ((← Receipt.q.pending receipt) != 0) notPending
  compute := fun _ _ => ⟨SolanaM.pure (), .ok (), fun _ => rfl⟩
  fields := fun _ slot _ =>
    Receipt.set [.pending 0, .requestSlot 0, .unlockSlot 0, .exitCap 0, .startSlot slot]
  event := fun _ slot _ => some ⟨56, slot, 0, 0, 0⟩

open Cancel in
@[inline] def cancelRaw : VerifiedHandlerEv (Fin 2) 1 Unit Unit where
  target := receipt
  specs := [
    (receipt, { writable := true, owner := .program, minSize := 136, exactSize := some 136,
                tag := some (0, 0x52534E49), errTag := badMagic }),
    (owner, { signer := true })]
  read := do
    check (← same (.field receipt 48) (.account owner)) notOwner
    check ((← word receipt 88) != 0) notPending
  compute := fun _ _ => ⟨SolanaM.pure (), .ok (), fun _ => rfl⟩
  fields := fun _ slot _ => .put 88 0 <| .put 112 0 <| .put 96 0 <| .put 120 0 <| .put 104 slot .nil
  event := fun _ slot _ => some ⟨56, slot, 0, 0, 0⟩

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

open Move in
@[inline] def moveTyped : VerifiedHandlerNEv 2 (Fin 2) 9 (UInt8 × UInt64 × UInt64) UInt64 :=
  VerifiedHandlerNEv.mk2 pool book [(pool, Pool.account { writable := true }), (book, bookSpec)] [(pool, book)]
    (read := do
      let idx ← arg 1
      check (idx < 8) notPending
      let leg := 144 + 104 * idx
      check (← same (Leg.qAt.market book leg) (.account pool)) notOwner
      let side ← Leg.qAt.side book leg
      check (side != 0) notPending
      check ((← Pool.q.kind pool) == 1) notPending
      return (← Pool.q.bump pool, leg, ← Leg.qAt.units book leg))
    (compute := fun (_, _, units) _ => checkedSub units 1)
    (f₁ := fun (bump, _, _) _ total => Pool.set [.header bump 2, .total total, .admin ⟨total, 0, 0, 0⟩])
    (f₂ := fun (_, leg, _) slot rest => Leg.setAt leg [.units rest, .marketId slot, .word0 1 0])

open Move in
@[inline] def moveRaw : VerifiedHandlerNEv 2 (Fin 2) 9 (UInt8 × UInt64 × UInt64) UInt64 :=
  VerifiedHandlerNEv.mk2 pool book [(pool, poolSpecRaw), (book, bookSpec)] [(pool, book)]
    (read := do
      let idx ← arg 1
      check (idx < 8) notPending
      let leg := 144 + 104 * idx
      check (← same (.field book (leg + 16)) (.account pool)) notOwner
      let side ← byte book (leg + 1)
      check (side != 0) notPending
      check ((← byte pool 5) == 1) notPending
      return (← byte pool 4, leg, ← word book (leg + 48)))
    (compute := fun (_, _, units) _ => checkedSub units 1)
    (f₁ := fun (bump, _, _) _ total =>
      .put 0 ((0x50534E49 : UInt32).toUInt64 ||| bump.toUInt64 <<< 32 ||| (2 : UInt8).toUInt64 <<< 40) <|
      .put 8 total <| .put 16 total <| .put 24 0 <| .put 32 0 <| .put 40 0 .nil)
    (f₂ := fun (_, leg, _) slot rest =>
      .put (leg + 48) rest <| .put (leg + 8) slot <|
      .put leg ((1 : UInt8).toUInt64 ||| (0 : UInt8).toUInt64 <<< 8) .nil)

def moveTypedEntry (input : Ptr) : SolanaM Unit := dsl_entry moveTyped LeanSVM.getClockSlot 1 input

def moveRawEntry (input : Ptr) : SolanaM Unit := dsl_entry moveRaw LeanSVM.getClockSlot 1 input

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← Lean.getEnv
  for (a, b) in [(``cancelTypedEntry, ``cancelRawEntry), (``moveTypedEntry, ``moveRawEntry)] do
    match LeanSVM.Compiler.compileEntrypoint env a, LeanSVM.Compiler.compileEntrypoint env b with
    | .ok x, .ok y => unless x.elfBytes == y.elfBytes do throwError "{a} and {b} give different programs"
    | .error e, _ => throwError "{a}: {e}"
    | _, .error e => throwError "{b}: {e}"

end LeanSVM.Verify.TypedRecordTest
