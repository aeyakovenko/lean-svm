import LeanSVM.Verify.DslLifecycle
import LeanSVM.Verify.Hygiene

/-!
Unit, lifecycle, conservation, framing, init-once, and hygiene tests for `DslLifecycle`:
1. `VerifiedCreateHandler` (PDA `CreateAccount` System CPI + fresh-account init-once + lamport conservation)
2. `VerifiedReallocHandler` (10 KiB bounded resize + `.fundFromPayer`/`.refundToPayer` + lamport conservation)
3. `CloseWithTombstone` (permanent nonzero tombstone + drain/reap + lamport conservation)
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslLifecycleTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.DslLifecycle

abbrev Slot4 := Fin 4
private abbrev sSys    : Slot4 := ⟨0, by decide⟩
private abbrev sPayer  : Slot4 := ⟨1, by decide⟩
private abbrev sTarget : Slot4 := ⟨2, by decide⟩
private abbrev sOther  : Slot4 := ⟨3, by decide⟩

private abbrev MAGIC_POOL : UInt64 := 0x504F4F4C00000001
private abbrev TOMBSTONE_CLOSED : UInt64 := 0xDEAD0000C105ED01

/-! ### 1. `VerifiedCreateHandler` (InitPool / PDA `CreateAccount` Fixture) -/

private def createSpecs : List (Slot4 × AccountSpec Slot4) :=
  [ (sPayer,  { writable := true, signer := true })
  , (sTarget, { writable := true }) ]

private def createRead : Query Slot4 16 (UInt64 × UInt64) := do
  let lam ← Query.arg 0
  let space ← Query.arg 8
  return (lam, space)

private def initPoolHandler (owner group : Ptr) : VerifiedCreateHandler Slot4 16 (UInt64 × UInt64) UInt64 where
  system    := sSys
  payer     := sPayer
  target    := sTarget
  specs     := createSpecs
  distinct  := [(sPayer, sTarget)]
  read      := createRead
  compute   := fun a _ => return a.1
  lamports  := fun _ _ lam => lam
  space     := fun a _ _ => a.2
  fields    := fun _ slot _ => Writes.put 0 MAGIC_POOL (Writes.put 8 slot Writes.nil)
  createCpi := fun a _ lam cur =>
    SystemProgram.createAccount (cur.slot sSys) (cur.slot sPayer) (cur.slot sTarget) lam a.2 owner group

private theorem initPool_bounded (owner group : Ptr) : (initPoolHandler owner group).Bounded := by
  apply VerifiedCreateHandler.bounded
  · intro p hp
    simp only [initPoolHandler, createSpecs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · decide
    · decide
  · intro _ _ _ _
    refine ⟨trivial, ?_⟩
    intro _ _
    refine ⟨trivial, ?_⟩
    intro _ _
    trivial

/-- Fresh-account init-once guarantee: an existing account (`dataLen > 0` or `lamports > 0`)
    cannot be re-initialized via `initPoolHandler`. -/
theorem initPool_rejects_already_live (owner group : Ptr) {x : Query.Inputs Slot4}
    {cur : Query.Cursor Slot4} {s w post : SvmState} {clock : SolanaM UInt64} {slot : UInt64}
    (packet : cur.ix.len.toNat = x.ix.size) (reads : 16 ≤ x.ix.size → Query.Decodes 16 x cur s)
    (time : clock s = .ok slot w)
    (hLive : w.readU64 (cur.slot sTarget + ABI.accDataLenOffset) ≠ 0 ∨
      w.readU64 (cur.slot sTarget + ABI.accLamportsOffset) ≠ 0) :
    (initPoolHandler owner group).run clock cur s ≠ .ok () post :=
  (initPoolHandler owner group).init_once_rejects_live (initPool_bounded owner group) packet reads time hLive

/-- PDA `CreateAccount` bridge: certifies `CreateAccountPdaSpec` + stamped `MAGIC_POOL` words. -/
theorem initPool_pda_certified {owner group : Ptr} {parts : List ByteSlice}
    {x : Query.Inputs Slot4} {cur : Query.Cursor Slot4}
    {s w post : SvmState} {clock : SolanaM UInt64} {slot : UInt64}
    (packet : cur.ix.len.toNat = x.ix.size) (reads : 16 ≤ x.ix.size → Query.Decodes 16 x cur s)
    (time : clock s = .ok slot w)
    (env : CreateAccountInputs w (cur.slot sSys) (cur.slot sPayer) (cur.slot sTarget) owner group parts)
    (hOk : (initPoolHandler owner group).run clock cur s = .ok () post) :
    match createRead.eval x with
    | .error _ => False
    | .ok a =>
      ∃ created u,
        w.cpiHandler u.mem ((createCall w (cur.slot sPayer) (cur.slot sTarget) group).inv u) =
          (0, proposal (createCall w (cur.slot sPayer) (cur.slot sTarget) group) u) ∧
        CreateAccountPdaSpec w u created (createCall w (cur.slot sPayer) (cur.slot sTarget) group)
          (cur.slot sSys) (cur.slot sPayer) (cur.slot sTarget) a.1 a.2 owner parts ∧
        post = Contract.writeWords (AccountView.dataPtr (cur.slot sTarget)) created
          [(0, MAGIC_POOL), (8, slot)] := by
  have hRes := (initPoolHandler owner group).backward_ok_pda
    (fun _ _ _ _ => rfl) (initPool_bounded owner group) packet reads time env hOk
  cases hR : createRead.eval x with
  | error _ => simp [initPoolHandler, hR] at hRes
  | ok a =>
    simpa [initPoolHandler, hR, Pure.pure, Scalar.pure, Scalar.eval,
      Writes.put, Writes.nil, Writes.words] using hRes

/-- Unconditional lamport conservation across `initPoolHandler.model`. -/
theorem initPool_lamports_conserved (owner group : Ptr) {c : Chain} {s : Scope}
    {pda : Pubkey → Pubkey → Prop} {ok : Bool} {result : Pubkey → Option ChainAcct}
    (x : Query.Inputs Slot4) (slot : UInt64)
    (hAcctP : x.acct sPayer = c.acctOrEmpty (x.key sPayer))
    (hAcctT : x.acct sTarget = c.acctOrEmpty (x.key sTarget))
    (hNe : x.key sPayer ≠ x.key sTarget)
    (hWrP : metaIsWritable s.metas (x.key sPayer) = true)
    (hWrT : metaIsWritable s.metas (x.key sTarget) = true)
    (step : ((initPoolHandler owner group).model x slot).Outcome pda s c ok result) :
    acctLamports result (x.key sPayer) + acctLamports result (x.key sTarget) =
      acctLamports c.accts (x.key sPayer) + acctLamports c.accts (x.key sTarget) :=
  (initPoolHandler owner group).lamports_conserved x slot hAcctP hAcctT hNe hWrP hWrT step

/-- Non-target accounts (`sOther`) are untouched by `initPoolHandler.model`. -/
theorem initPool_nonTarget_unchanged (owner group : Ptr) {c : Chain} {s : Scope}
    {pda : Pubkey → Pubkey → Prop} {ok : Bool} {result : Pubkey → Option ChainAcct} {k : Pubkey}
    (x : Query.Inputs Slot4) (slot : UInt64)
    (step : ((initPoolHandler owner group).model x slot).Outcome pda s c ok result)
    (neP : k ≠ x.key sPayer) (neT : k ≠ x.key sTarget)
    (live : ∀ r, c.accts k = some r → r.lamports ≠ 0) :
    result k = c.accts k :=
  (initPoolHandler owner group).nonTarget_unchanged x slot step neP neT live

/-! ### 2. `VerifiedReallocHandler` (Bounded Resize + Top-Up / Refund Fixture) -/

private def reallocSpecs : List (Slot4 × AccountSpec Slot4) :=
  [ (sPayer,  { writable := true, signer := true })
  , (sTarget, { writable := true, owner := .program, minSize := 16 }) ]

private def reallocRead : Query Slot4 16 (UInt64 × UInt64) := do
  let newSz ← Query.arg 0
  let delta ← Query.arg 8
  return (newSz, delta)

private def growPoolHandler : VerifiedReallocHandler Slot4 16 (UInt64 × UInt64) UInt64 where
  system   := sSys
  payer    := sPayer
  target   := sTarget
  specs    := reallocSpecs
  distinct := [(sPayer, sTarget)]
  read     := reallocRead
  compute  := fun a _ => return a.1
  newLen   := fun _ _ sz => sz
  move     := fun a _ _ => if a.2 == 0 then .none else .fundFromPayer a.2
  fields   := fun _ slot sz => Writes.put 0 sz (Writes.put 8 slot Writes.nil)

private theorem growPool_bounded : growPoolHandler.Bounded := by
  apply VerifiedReallocHandler.bounded
  · intro p hp
    simp only [growPoolHandler, reallocSpecs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · decide
    · decide
  · intro _ _ _ _
    refine ⟨trivial, ?_⟩
    intro _ _
    refine ⟨trivial, ?_⟩
    intro _ _
    trivial

/-- Realloc backward soundness certifies `newLen ≤ oldLen + 10240`, `runMove`, and updated `dataLen`. -/
theorem growPool_backward_ok {x : Query.Inputs Slot4} {cur : Query.Cursor Slot4}
    {s w post : SvmState} {clock : SolanaM UInt64} {slot : UInt64}
    (packet : cur.ix.len.toNat = x.ix.size) (reads : 16 ≤ x.ix.size → Query.Decodes 16 x cur s)
    (time : clock s = .ok slot w) (hOk : growPoolHandler.run clock cur s = .ok () post) :
    growPoolHandler.PostSpec x slot cur w post :=
  growPoolHandler.backward_ok growPool_bounded packet reads time hOk

/-- Unconditional lamport conservation across `growPoolHandler.model`. -/
theorem growPool_lamports_conserved {c : Chain} {s : Scope} {pda : Pubkey → Pubkey → Prop}
    {ok : Bool} {result : Pubkey → Option ChainAcct} (x : Query.Inputs Slot4) (slot : UInt64)
    (hNe : x.key sPayer ≠ x.key sTarget)
    (hWrP : metaIsWritable s.metas (x.key sPayer) = true)
    (hWrT : metaIsWritable s.metas (x.key sTarget) = true)
    (hFunded : ∀ a b tgtLen mv fs, growPoolHandler.eval x slot = .ok (a, b, tgtLen, mv, fs) →
      match mv with
      | .none => True
      | .fundFromPayer lam =>
        lam ≤ (c.acctOrEmpty (x.key sPayer)).lamports ∧
        (c.acctOrEmpty (x.key sTarget)).lamports.toNat + lam.toNat < 2 ^ 64
      | .refundToPayer lam =>
        lam ≤ (c.acctOrEmpty (x.key sTarget)).lamports ∧
        (c.acctOrEmpty (x.key sPayer)).lamports.toNat + lam.toNat < 2 ^ 64)
    (step : (growPoolHandler.model x slot).Outcome pda s c ok result) :
    acctLamports result (x.key sPayer) + acctLamports result (x.key sTarget) =
      acctLamports c.accts (x.key sPayer) + acctLamports c.accts (x.key sTarget) :=
  growPoolHandler.lamports_conserved x slot hNe hWrP hWrT hFunded step

/-- Non-target accounts are unchanged across `growPoolHandler.model`. -/
theorem growPool_nonTarget_unchanged {c : Chain} {s : Scope} {pda : Pubkey → Pubkey → Prop}
    {ok : Bool} {result : Pubkey → Option ChainAcct} {k : Pubkey} (x : Query.Inputs Slot4) (slot : UInt64)
    (step : (growPoolHandler.model x slot).Outcome pda s c ok result)
    (neP : k ≠ x.key sPayer) (neT : k ≠ x.key sTarget)
    (live : ∀ r, c.accts k = some r → r.lamports ≠ 0) : result k = c.accts k :=
  growPoolHandler.nonTarget_unchanged x slot step neP neT live

/-! ### 3. `CloseWithTombstone` (Nonzero Tombstone + Lamport Conservation Fixture) -/

private def closePoolHandler : CloseWithTombstone Slot4 0 UInt64 Unit where
  target       := sTarget
  dest         := sPayer
  specs        := reallocSpecs
  distinct     := [(sTarget, sPayer)]
  tombstoneOff := 0
  tombstone    := TOMBSTONE_CLOSED
  tombstone_ne := by decide
  read         := Query.word sTarget 0
  compute      := fun _ _ => return ()
  clearFields  := fun _ _ _ => Writes.put 8 0 Writes.nil
  event        := fun _ slot _ lam => Event.mk 0xC105E slot lam 0 0

/-- Every closed account stamps the permanent nonzero tombstone word first. -/
theorem closePool_tombstone_head {x : Query.Inputs Slot4} {slot : UInt64} {fs : Contract.Words}
    (hEv : closePoolHandler.eval x slot = .ok fs) :
    ∃ rest, fs = (0, TOMBSTONE_CLOSED) :: rest ∧ TOMBSTONE_CLOSED ≠ 0 :=
  closePoolHandler.tombstone_head hEv

/-- Closing drains `sTarget` to `0` (reaped) and credits `sPayer` with exact lamport conservation. -/
theorem closePool_lamports_conserved {c : Chain} {s : Scope} {pda : Pubkey → Pubkey → Prop}
    {ok : Bool} {result : Pubkey → Option ChainAcct} (x : Query.Inputs Slot4) (slot : UInt64)
    (hAcctT : x.acct sTarget = c.acctOrEmpty (x.key sTarget))
    (hAcctP : x.acct sPayer = c.acctOrEmpty (x.key sPayer))
    (hNe : x.key sTarget ≠ x.key sPayer)
    (hWrT : metaIsWritable s.metas (x.key sTarget) = true)
    (hWrP : metaIsWritable s.metas (x.key sPayer) = true)
    (step : (closePoolHandler.model x slot).Outcome pda s c ok result) :
    acctLamports result (x.key sTarget) + acctLamports result (x.key sPayer) =
      acctLamports c.accts (x.key sTarget) + acctLamports c.accts (x.key sPayer) :=
  closePoolHandler.lamports_conserved x slot hAcctT hAcctP hNe hWrT hWrP step

/-- Non-target accounts (`sOther`) are untouched by `closePoolHandler.model`. -/
theorem closePool_nonTarget_unchanged {c : Chain} {s : Scope} {pda : Pubkey → Pubkey → Prop}
    {ok : Bool} {result : Pubkey → Option ChainAcct} {k : Pubkey} (x : Query.Inputs Slot4) (slot : UInt64)
    (step : (closePoolHandler.model x slot).Outcome pda s c ok result)
    (neT : k ≠ x.key sTarget) (neP : k ≠ x.key sPayer)
    (live : ∀ r, c.accts k = some r → r.lamports ≠ 0) : result k = c.accts k :=
  closePoolHandler.nonTarget_unchanged x slot step neT neP live

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslLifecycle."
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslLifecycleTest."

end LeanSVM.Verify.DslLifecycleTest
