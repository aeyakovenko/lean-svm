import LeanSVM.Verify.DslCpiWithDelta
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Compiler.CertifyDriver

/-!
# LeanSVM.Verify.DslCpiWithDeltaTest

Concrete non-vacuous execution witnesses and strict 0-heap sBPF v3 certification gate for
`lean-svm#147` (`CpiUpdate2.withDelta` / `VerifiedCpiHandler2.withDelta`):
1. Fee-on-transfer net-credit witness (gross `1000`, fee `50`, measured `delta = 950` written to
   receipt account, strictly `< 1000`).
2. Underflow rejection witness (`post < pre` => `.err Err.insufficientFunds`).
3. Post-CPI owner-tamper & truncation rejection witnesses (`#33` re-check).
4. `compileEntrypointCertifiedStrict` (`heapBytes = 0`, `lowerValid = true`) on a real
   `VerifiedCpiHandler2.withDelta` entrypoint.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslCpiWithDeltaTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslCpiPostCheck LeanSVM.Verify.DslCpiWithDelta
open LeanSVM.Verify.DslGenericEntry

private abbrev DSlot := Fin 4
-- 0 = state (first), 1 = receipt (second / outSlot), 2 = escrow (measured acct), 3 = tokProg

private def tokProgPk : Pubkey := ⟨0x0102030405060708, 0x1112131415161718, 0x2122232425262728, 0x3132333435363738⟩
private def badOwnerPk : Pubkey := ⟨0xFFFFFFFFFFFFFFFF, 0, 0, 1⟩

private def escrowAcc : AccountView := ACC_MEM_LO + 512
private def receiptAcc : AccountView := ACC_MEM_LO + 256
private def tokProgAcc : AccountView := ACC_MEM_LO + 768

private def mkDeltaState (preBal : UInt64) (ownerPk : Pubkey) (escrowLen : UInt64) : SvmState :=
  let s0 : SvmState := { SvmState.empty with stackSp := STACK_MEM_HI }
  let s1 := (s0.writeU8 escrowAcc ABI.nonDupMarker).writeU64 (escrowAcc + ABI.accDataLenOffset) escrowLen
  let s2 := writePubkey s1 (AccountView.ownerPtr escrowAcc) ownerPk
  let s3 := writePubkey s2 (AccountView.keyPtr tokProgAcc) tokProgPk
  s3.writeU64 (AccountView.dataPtr escrowAcc + 64) preBal

/-- Simulated fee-on-transfer CPI: credits `requested - fee` to `escrow` balance at offset 64. -/
private def feeTransferCpi (requested fee : UInt64) : SolanaM Unit := fun s =>
  let curBal := s.readU64 (AccountView.dataPtr escrowAcc + 64)
  .ok () (s.writeU64 (AccountView.dataPtr escrowAcc + 64) (curBal + (requested - fee)))

/-- Receipt writeback: stores measured `delta` at receipt offset 0. -/
@[inline] private def receiptWrites (delta : UInt64) : LeanSVM.Writes :=
  LeanSVM.Writes.put 0 delta LeanSVM.Writes.nil

private theorem u64_add_noWrap_d {a : UInt64} {k : Nat} (h : a.toNat + k < 2 ^ 64) :
    (a + UInt64.ofNat k).toNat = a.toNat + k := by
  have hk : (UInt64.ofNat k).toNat = k := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  rw [UInt64.toNat_add, hk, Nat.mod_eq_of_lt h]

private theorem readPk_writeU64_disj (s : SvmState) (a q : Ptr) (v : UInt64)
    (ha : a.toNat + 8 ≤ 2 ^ 64) (hq : q.toNat + 32 ≤ 2 ^ 64)
    (hDisj : q.toNat + 32 ≤ a.toNat ∨ a.toNat + 8 ≤ q.toNat) :
    readPubkey (s.writeU64 a v) q = readPubkey s q := by
  have hC : ∀ (k : Nat), k ≤ 24 →
      (s.writeU64 a v).readU64 (q + UInt64.ofNat k) = s.readU64 (q + UInt64.ofNat k) := by
    intro k hk
    have hqk : (q + UInt64.ofNat k).toNat = q.toNat + k := u64_add_noWrap_d (by omega)
    have h8 : (8 : UInt64).toNat = 8 := rfl
    exact readU64_writeU64_disjoint_span s a _ v ha (by omega) (by
      unfold spansDisjoint
      omega)
  unfold readPubkey
  have h0 := hC 0 (by decide)
  have h8 := hC 8 (by decide)
  have h16 := hC 16 (by decide)
  have h24 := hC 24 (by decide)
  simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at h0
  change Pubkey.mk ((s.writeU64 a v).readU64 q) ((s.writeU64 a v).readU64 (q + UInt64.ofNat 8))
      ((s.writeU64 a v).readU64 (q + UInt64.ofNat 16)) ((s.writeU64 a v).readU64 (q + UInt64.ofNat 24)) =
    Pubkey.mk (s.readU64 q) (s.readU64 (q + UInt64.ofNat 8))
      (s.readU64 (q + UInt64.ofNat 16)) (s.readU64 (q + UInt64.ofNat 24))
  rw [h0, h8, h16, h24]

private theorem readPk_writePk_disj (s : SvmState) (p q : Ptr) (pk : Pubkey)
    (hp : p.toNat + 32 ≤ 2 ^ 64) (hq : q.toNat + 32 ≤ 2 ^ 64)
    (hDisj : q.toNat + 32 ≤ p.toNat ∨ p.toNat + 32 ≤ q.toNat) :
    readPubkey (writePubkey s p pk) q = readPubkey s q := by
  have hp8 : (p + 8).toNat = p.toNat + 8 := u64_add_noWrap_d (k := 8) (by omega)
  have hp16 : (p + 16).toNat = p.toNat + 16 := u64_add_noWrap_d (k := 16) (by omega)
  have hp24 : (p + 24).toNat = p.toNat + 24 := u64_add_noWrap_d (k := 24) (by omega)
  unfold writePubkey
  rw [readPk_writeU64_disj _ (p + 24) q _ (by omega) hq (by omega),
    readPk_writeU64_disj _ (p + 16) q _ (by omega) hq (by omega),
    readPk_writeU64_disj _ (p + 8) q _ (by omega) hq (by omega),
    readPk_writeU64_disj _ p q _ (by omega) hq (by omega)]

private theorem mkDelta_bal (preBal : UInt64) (ownerPk : Pubkey) (escrowLen : UInt64) :
    (mkDeltaState preBal ownerPk escrowLen).readU64 (AccountView.dataPtr escrowAcc + 64) = preBal :=
  readU64_writeU64_same' _ _ _

private theorem mkDelta_owner (preBal : UInt64) (ownerPk : Pubkey) (escrowLen : UInt64) :
    readPubkey (mkDeltaState preBal ownerPk escrowLen) (AccountView.ownerPtr escrowAcc) = ownerPk := by
  unfold mkDeltaState
  rw [readPk_writeU64_disj _ _ _ _ (by decide) (by decide) (Or.inl (by decide)),
    readPk_writePk_disj _ _ _ _ (by decide) (by decide) (Or.inl (by decide)),
    readPubkey_writePubkey_same _ _ _ (by decide)]

private theorem mkDelta_tokKey (preBal : UInt64) (ownerPk : Pubkey) (escrowLen : UInt64) :
    readPubkey (mkDeltaState preBal ownerPk escrowLen) (AccountView.keyPtr tokProgAcc) = tokProgPk := by
  unfold mkDeltaState
  rw [readPk_writeU64_disj _ _ _ _ (by decide) (by decide) (Or.inr (by decide)),
    readPubkey_writePubkey_same _ _ _ (by decide)]

private theorem mkDelta_len (preBal : UInt64) (ownerPk : Pubkey) (escrowLen : UInt64) :
    (mkDeltaState preBal ownerPk escrowLen).readU64 (escrowAcc + ABI.accDataLenOffset) = escrowLen := by
  unfold mkDeltaState writePubkey
  rw [readU64_writeU64_disjoint_span _ _ _ _ (by decide) (by decide) (Or.inr (by decide)),
    readU64_writeU64_disjoint_span _ _ _ _ (by decide) (by decide) (Or.inr (by decide)),
    readU64_writeU64_disjoint_span _ _ _ _ (by decide) (by decide) (Or.inr (by decide)),
    readU64_writeU64_disjoint_span _ _ _ _ (by decide) (by decide) (Or.inr (by decide)),
    readU64_writeU64_disjoint_span _ _ _ _ (by decide) (by decide) (Or.inr (by decide)),
    readU64_writeU64_disjoint_span _ _ _ _ (by decide) (by decide) (Or.inl (by decide)),
    readU64_writeU64_disjoint_span _ _ _ _ (by decide) (by decide) (Or.inl (by decide)),
    readU64_writeU64_disjoint_span _ _ _ _ (by decide) (by decide) (Or.inl (by decide)),
    readU64_writeU64_disjoint_span _ _ _ _ (by decide) (by decide) (Or.inl (by decide)),
    readU64_writeU64_same']

/-- Concrete non-vacuous fee-on-transfer witness:
    `pre = 500`, `requested = 1000`, `fee = 50` => `post = 1450`, `delta = 950`,
    and `receipt` stores exact net `950` (`< 1000`), verified via `deltaAfter_ok_iff` and
    `measured_delta_net_of_fee`! -/
theorem witness_fee_on_transfer_delta :
    ∃ final,
      deltaAfter escrowAcc 64 (AccountView.keyPtr tokProgAcc) 165 receiptAcc
        (feeTransferCpi 1000 50) receiptWrites Err.invalidAccountData Err.insufficientFunds
        (mkDeltaState 500 tokProgPk 165) = .ok () final ∧
      final.readU64 (AccountView.dataPtr receiptAcc + 0) = 950 := by
  let s0 := mkDeltaState 500 tokProgPk 165
  let postCpi := s0.writeU64 (AccountView.dataPtr escrowAcc + 64) 1450
  have hPre : s0.readU64 (AccountView.dataPtr escrowAcc + 64) = 500 := mkDelta_bal 500 tokProgPk 165
  have hCpi : feeTransferCpi 1000 50 s0 = .ok () postCpi := by
    simp only [feeTransferCpi, hPre]
    rfl
  have hOwn : readPubkey postCpi (AccountView.ownerPtr escrowAcc) =
      readPubkey postCpi (AccountView.keyPtr tokProgAcc) := by
    rw [readPk_writeU64_disj _ _ _ _ (by decide) (by decide) (Or.inl (by decide)),
      readPk_writeU64_disj _ _ _ _ (by decide) (by decide) (Or.inr (by decide)),
      mkDelta_owner, mkDelta_tokKey]
  have hLen : postCpi.readU64 (escrowAcc + ABI.accDataLenOffset) ≥ 165 := by
    rw [readU64_writeU64_disjoint_span _ _ _ _ (by decide) (by decide) (Or.inr (by decide)), mkDelta_len]
    decide
  have hPost : postCpi.readU64 (AccountView.dataPtr escrowAcc + 64) = 1450 :=
    readU64_writeU64_same' _ _ _
  have hNet := measured_delta_net_of_fee (pre := 500) (post := 1450) (requested := 1000) (fee := 50)
    (by decide) (by decide)
  have hRun := (deltaAfter_ok_iff escrowAcc 64 (AccountView.keyPtr tokProgAcc) 165 receiptAcc
    (feeTransferCpi 1000 50) receiptWrites Err.invalidAccountData Err.insufficientFunds s0
    (Contract.writeWords (AccountView.dataPtr receiptAcc) postCpi (receiptWrites 950).words)).mpr
    ⟨postCpi, hCpi, hOwn, hLen, by
      rw [hPre, hPost]
      exact hNet.1, by
      rw [hPre, hPost]
      decide, by
      rw [hPre, hPost]
      rfl⟩
  refine ⟨Contract.writeWords (AccountView.dataPtr receiptAcc) postCpi (receiptWrites 950).words,
    hRun, ?_⟩
  simp [Contract.writeWords, receiptWrites, Writes.put, Writes.nil]

/-- Underflow rejection witness: if CPI decreases balance from `500` to `400`, `deltaAfter` rejects
    with `Err.insufficientFunds`. -/
theorem witness_underflow_rejects :
    let s0 := mkDeltaState 500 tokProgPk 165
    let debitCpi : SolanaM Unit := fun s =>
      .ok () (s.writeU64 (AccountView.dataPtr escrowAcc + 64) 400)
    deltaAfter escrowAcc 64 (AccountView.keyPtr tokProgAcc) 165 receiptAcc
      debitCpi receiptWrites Err.invalidAccountData Err.insufficientFunds s0 =
      .err Err.insufficientFunds (s0.writeU64 (AccountView.dataPtr escrowAcc + 64) 400) := by
  apply deltaAfter_rejects_underflow
  · rfl
  · rw [readPk_writeU64_disj _ _ _ _ (by decide) (by decide) (Or.inl (by decide)),
      readPk_writeU64_disj _ _ _ _ (by decide) (by decide) (Or.inr (by decide)),
      mkDelta_owner, mkDelta_tokKey]
  · rw [readU64_writeU64_disjoint_span _ _ _ _ (by decide) (by decide) (Or.inr (by decide)), mkDelta_len]
    decide
  · rw [readU64_writeU64_same', mkDelta_bal]
    decide

/-- Post-CPI owner-tamper rejection witness (`#33`). -/
theorem witness_bad_owner_rejects :
    let s0 := mkDeltaState 500 badOwnerPk 165
    deltaAfter escrowAcc 64 (AccountView.keyPtr tokProgAcc) 165 receiptAcc
      (pure ()) receiptWrites Err.invalidAccountData Err.insufficientFunds s0 =
      .err Err.invalidAccountData s0 := by
  apply deltaAfter_rejects_bad_owner
  · rfl
  · rw [mkDelta_owner, mkDelta_tokKey]
    decide

/-- Post-CPI truncation rejection witness (`#33`): account length `64 < 165` rejected. -/
theorem witness_truncated_rejects :
    let s0 := mkDeltaState 500 tokProgPk 64
    deltaAfter escrowAcc 64 (AccountView.keyPtr tokProgAcc) 165 receiptAcc
      (pure ()) receiptWrites Err.invalidAccountData Err.insufficientFunds s0 =
      .err Err.invalidAccountData s0 := by
  apply deltaAfter_rejects_truncated
  · rfl
  · rw [mkDelta_owner, mkDelta_tokKey]
  · rw [mkDelta_len]
    decide

/-! ### 2. Strict 0-Heap sBPF v3 Compilation Gate (`VerifiedCpiHandler2.withDelta`) -/

private def stateSpec : AccountSpec DSlot := { writable := true, owner := .program, minSize := 16 }
private def rcptSpec : AccountSpec DSlot := { writable := true, owner := .program, minSize := 16 }

def baseDeltaHandler : VerifiedCpiHandler2 DSlot 8 UInt64 UInt64 where
  first    := 0
  second   := 1
  specs    := [(0, stateSpec), (1, rcptSpec)]
  distinct := [(0, 1)]
  read     := Query.arg 0 (by decide)
  compute  := fun amt _ => Query.Scalar.pure amt
  fields₁  := fun _ slot _ => LeanSVM.Writes.put 0 slot LeanSVM.Writes.nil
  fields₂  := fun _ _ _ => LeanSVM.Writes.nil
  after    := fun _ _ _ _ => pure ()

def measuredHandler : VerifiedCpiHandler2 DSlot 8 UInt64 UInt64 :=
  baseDeltaHandler.withDelta 2 64 (.account 3) 165
    (fun _ _ _ received => receiptWrites received) (outSlot := 1)

/-- Real `VerifiedCpiHandler2.withDelta` entrypoint compiled via `dsl_entry` (0 heap!). -/
def deltaUpdateEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry measuredHandler getClockSlot Err.invalidAccountData input

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← Lean.getEnv
  match LeanSVM.Compiler.compileEntrypointCertifiedStrict env ``deltaUpdateEntry with
  | .ok res =>
    if !res.lowerValid then
      throwError "compileEntrypointCertifiedStrict lowerValid=false for deltaUpdateEntry"
    if res.heapBytes != 0 then
      throwError "compileEntrypointCertifiedStrict allocated {res.heapBytes}B heap"
    IO.println s!"[STRICT-CERT OK] deltaUpdateEntry: heap={res.heapBytes}B lowerValid={res.lowerValid}"
  | .error err =>
    throwError "compileEntrypointCertifiedStrict failed for deltaUpdateEntry: {err}"

end LeanSVM.Verify.DslCpiWithDeltaTest

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslCpiWithDeltaTest."
