import LeanSVM.Verify.TxCommitAutoCore
import LeanSVM.Verify.DispatchAuto

namespace LeanSVM.Verify.TxCommitAuto

open LeanSVM TxCommitFrame AccountFrameAuto

variable {c c' : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {progId : Pubkey} {n : Nat} {entry : Ptr → SolanaM Unit}

namespace Benchmark

svm_struct Counter where
  | value : u64

private def key (i : UInt64) : Pubkey := ⟨i, 0, 0, 0⟩

private def benchMetas : List TxAccMeta :=
  [⟨key 1, false⟩, ⟨key 2, true⟩, ⟨key 3, true⟩, ⟨key 4, true⟩,
   ⟨key 5, false⟩, ⟨key 6, false⟩, ⟨key 7, false⟩, ⟨key 1, true⟩]

private def update (a b c : Ptr) : SolanaM Unit := do
  storeU64 a 0 1
  storeU64 b 0 2
  storeU64 c 0 3

private def handler (input : Ptr) : SolanaM Unit := do
  let (a, b, c, _, _, _, _) ← Input.parseStrict5 input
  checkWritable a
  checkWritable b
  checkWritable c
  update a.dataPtr b.dataPtr c.dataPtr

private theorem update_frame {c : Chain} {m : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {s : SvmState} (b : TxSlotBundle c m sg ix pid 5)
    (nd : ∀ j, b.nonDup j = true)
    (fit : ∀ j : Fin 5, j.val ∈ [0, 1, 2] → 8 ≤ (b.acct j).data.size)
    (run : update (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) b.sPre = .ok () s) :
    StepFrame (b.inDirtyDataSlots [0, 1, 2]) 0 b.sPre s := by
  unfold update at run
  obtain ⟨_, s₁, one, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, _, two, three⟩ := (bind_ok_iff ..).mp run
  have includeWrite (i : Fin 5) (hi : i.val ∈ [0, 1, 2]) :
      ∀ x, SymExec.WSpan (b.dataPtr i.val + 0) 8 x → b.inDirtyDataSlots [0, 1, 2] x := by
    rw [UInt64.add_zero]
    exact inDirtyDataSlots_of_wspan b hi (nd i) (fit i hi)
  exact ((StepFrame.of_storeU64 one).weaken (includeWrite 0 (by decide))).trans_same
    (((StepFrame.of_storeU64 two).weaken (includeWrite 1 (by decide))).trans_same
      ((StepFrame.of_storeU64 three).weaken (includeWrite 2 (by decide))))

private abbrev slots (bounds : AgaveTxBounds c benchMetas signers ix) :
    TxSlotBundle c benchMetas signers ix progId 5 :=
  mkStrictBundle bounds (by decide) (fun
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ => rfl)

open Lean Elab Tactic in
local elab "check_commit_budget " limit:num proof:tacticSeq : tactic => do
  let start ← IO.getNumHeartbeats
  evalTactic proof
  let used := (← IO.getNumHeartbeats) - start
  if used ≥ limit.getNat * 1000 then
    throwError "commit wire proof used {used / 1000} heartbeats (limit {limit.getNat})"
  logInfo m!"commit wire proof: {used / 1000} heartbeats (limit {limit.getNat})"

/-- Three program records are written. The token accounts are included in the readback, and the
suffix has two read-only keys and a duplicate that grants the first record writable privilege. -/
private theorem wire_eight (bounds : AgaveTxBounds c benchMetas signers ix)
    (exec : executeChainTxn c progId handler benchMetas signers ix = c') (changed : c' ≠ c)
    (fit : ∀ j : Fin 5, j.val ∈ [0, 1, 2] → 8 ≤ ((slots (progId := progId) bounds).acct j).data.size)
    (srcFit : 165 ≤ ((slots (progId := progId) bounds).acct 3).data.size)
    (dstFit : 165 ≤ ((slots (progId := progId) bounds).acct 4).data.size)
    (lam : ∀ j : Fin 5, j.val < 4 → ((slots (progId := progId) bounds).acct j).lamports ≠ 0) :
    let b := slots (progId := progId) bounds
    ∃ post : SvmState, handler ACC_MEM_LO b.sPre = .ok () post ∧
      Counter.readBytes (c'.acctOrEmpty (b.key 0)).data = Counter.read post (b.dataPtr 0) ∧
      Counter.readBytes (c'.acctOrEmpty (b.key 1)).data = Counter.read post (b.dataPtr 1) ∧
      Counter.readBytes (c'.acctOrEmpty (b.key 2)).data = Counter.read post (b.dataPtr 2) ∧
      (c'.acctOrEmpty (b.key 3)).splAmount = splBalance post (b.slotPtr 3) ∧
      (c'.acctOrEmpty (b.key 4)).splCloseAuth = readPubkey post (b.dataPtr 4 + 133) ∧
      (c'.acctOrEmpty (b.key 0)).owner = (b.acct 0).owner ∧
      (c'.acctOrEmpty (b.key 1)).data.size = (b.acct 1).data.size ∧
      (c'.acctOrEmpty (b.key 2)).lamports = (b.acct 2).lamports ∧
      c'.accts (key 6) = c.accts (key 6) ∧ c'.accts (key 7) = c.accts (key 7) := by
  check_commit_budget 5000
    let b := slots (progId := progId) bounds
    let wire := ChainWireEnv.of_execute b exec changed
    have run := wire.run
    have original := run
    unfold handler at run
    svm_peel_prefix run with b
    have frame : StepFrame (b.inDirtyDataSlots [0, 1, 2]) 0 b.sPre wire.post :=
      update_frame b (fun _ => rfl) fit run
    have fit0 : 8 ≤ (b.acct 0).data.size := fit 0 (by decide)
    have fit1 : 8 ≤ (b.acct 1).data.size := fit 1 (by decide)
    have fit2 : 8 ≤ (b.acct 2).data.size := fit 2 (by decide)
    have fit3 : 72 ≤ (b.acct 3).data.size := Nat.le_trans (by decide) srcFit
    have lam0 : (b.acct 0).lamports ≠ 0 := lam 0 (by decide)
    have lam1 : (b.acct 1).lamports ≠ 0 := lam 1 (by decide)
    have lam2 : (b.acct 2).lamports ≠ 0 := lam 2 (by decide)
    have lam3 : (b.acct 3).lamports ≠ 0 := lam 3 (by decide)
    have w0 : metaIsWritable benchMetas (b.key 0) = true := (b.slot_info (i := 0) rfl).2.2.2.2.2.2.2.2.1.mp h_wr_0
    have w1 : metaIsWritable benchMetas (b.key 1) = true := (b.slot_info (i := 1) rfl).2.2.2.2.2.2.2.2.1.mp h_wr_1
    have w2 : metaIsWritable benchMetas (b.key 2) = true := (b.slot_info (i := 2) rfl).2.2.2.2.2.2.2.2.1.mp h_wr_2
    have clean3 : (3 : Nat) ∉ [0, 1, 2] := by decide
    have clean4 : (4 : Nat) ∉ [0, 1, 2] := by decide
    have ro6 : metaIsWritable benchMetas (key 6) = false := rfl
    have ro7 : metaIsWritable benchMetas (key 7) = false := rfl
    refine ⟨wire.post, original, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    check_commit_budget 3000
      all_goals svm_commit_wire with wire

/-- Confirm `proveSlotLive` derives liveness from `c.accts (b.key j) = some a` + `a.lamports ≠ 0`
    while ignoring a distinct chain `cOther` in context. -/
private theorem wire_live_from_accts_some (bounds : AgaveTxBounds c benchMetas signers ix)
    (exec : executeChainTxn c progId handler benchMetas signers ix = c') (changed : c' ≠ c)
    (fit : ∀ j : Fin 5, j.val ∈ [0, 1, 2] → 8 ≤ ((slots (progId := progId) bounds).acct j).data.size)
    (cOther : Chain) (otherAcct a0 a1 a2 : ChainAcct)
    (_hOther : cOther.accts ((slots (progId := progId) bounds).key 0) = some otherAcct)
    (_hOtherLam : otherAcct.lamports ≠ 0)
    (_h0 : c.accts ((slots (progId := progId) bounds).key 0) = some a0) (_hLam0 : a0.lamports ≠ 0)
    (_h1 : c.accts ((slots (progId := progId) bounds).key 1) = some a1) (_hLam1 : a1.lamports ≠ 0)
    (_h2 : c.accts ((slots (progId := progId) bounds).key 2) = some a2) (_hLam2 : a2.lamports ≠ 0) :
    let b := slots (progId := progId) bounds
    ∃ post : SvmState, handler ACC_MEM_LO b.sPre = .ok () post ∧
      Counter.readBytes (c'.acctOrEmpty (b.key 0)).data = Counter.read post (b.dataPtr 0) ∧
      c'.accts (b.key 0) = some (c'.acctOrEmpty (b.key 0)) ∧
      (c'.acctOrEmpty (b.key 1)).data.size = (b.acct 1).data.size ∧
      (c'.acctOrEmpty (b.key 2)).lamports = (b.acct 2).lamports := by
  let b := slots (progId := progId) bounds
  let wire := ChainWireEnv.of_execute b exec changed
  have run := wire.run
  have original := run
  unfold handler at run
  svm_peel_prefix run with b
  have frame : StepFrame (b.inDirtyDataSlots [0, 1, 2]) 0 b.sPre wire.post :=
    update_frame b (fun _ => rfl) fit run
  have fit0 : 8 ≤ (b.acct 0).data.size := fit 0 (by decide)
  have w0 : metaIsWritable benchMetas (b.key 0) = true := (b.slot_info (i := 0) rfl).2.2.2.2.2.2.2.2.1.mp h_wr_0
  have w1 : metaIsWritable benchMetas (b.key 1) = true := (b.slot_info (i := 1) rfl).2.2.2.2.2.2.2.2.1.mp h_wr_1
  have w2 : metaIsWritable benchMetas (b.key 2) = true := (b.slot_info (i := 2) rfl).2.2.2.2.2.2.2.2.1.mp h_wr_2
  refine ⟨wire.post, original, ?_, ?_, ?_, ?_⟩
  · svm_commit_wire with wire
  · svm_commit_wire with wire
  · svm_commit_wire with wire
  · svm_commit_wire with wire

end Benchmark

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM (Hygiene.auditNamespace "LeanSVM.Verify.TxCommitAuto.")

end LeanSVM.Verify.TxCommitAuto
