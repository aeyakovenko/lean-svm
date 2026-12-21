/-
  LeanSVM.Svm.RealBytesChainShortTest (`lean-svm#136`):
  Sibling of `RealBytesChainTest`: a 23-byte short-data rejection inside the read-bounds
  certificate domain, and a concrete `IRReachWithCalls` path to the folded account-data load.
-/
import LeanSVM.Svm.RealBytesChainTest

set_option autoImplicit false

namespace LeanSVM.Svm.RealBytesChainTest

open LeanSVM SBPF Verify Compiler LowerCertificate Proofs ExecutionContract LowerObservation
open ProgramRefinement
open LeanSVM.Svm.RealBytesChainProg LeanSVM.Svm.RealBytesChainData

/-- 23 bytes of account data: one byte short of the program's 24-byte minimum. -/
def shortData : ByteArray := ByteArray.mk (Array.replicate 23 0)

/-- **REJECTING** 1-account transaction with 23 data bytes: `retCode = 2`, state unchanged.
    One account meets `readBoundsCert.minSlots = 1`. -/
theorem realBytesChain_one_acct_short_raw_rejects (progId acctKey : Pubkey) :
    let acct : ChainAcct := { key := acctKey, owner := progId, lamports := 1, data := shortData }
    let chain : Chain := {
      accts := fun k => if k == acctKey then some acct else none,
      keysConsistent := fun k a h => by
        by_cases hk : k == acctKey
        · simp only [hk, ↓reduceIte, Option.some.injEq] at h
          subst h
          exact (beq_iff_eq.mp hk).symm
        · simp only [hk, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h }
    let m : TxAccMeta := { key := acctKey, isWritable := true }
    let s := serializeTxWithRodata 0 ByteArray.empty chain [m] [] ByteArray.empty progId
      defaultCpiHandler sbpfInitStackSp
    let x := Input.ofSvmState ACC_MEM_LO s s.stackSp 0 (fun _ => False)
    LeanSVM.Svm.RawOutcome fullCert.elfReplay.textChunk.bytes ByteArray.empty x 2 s := by
  intro acct chain m s x
  have hAcctEq : chain.acctOrEmpty acctKey = acct := by
    simp only [Chain.acctOrEmpty, chain, beq_self_eq_true, ↓reduceIte]
  have hSmall : ∀ m' ∈ [m],
      (chain.acctOrEmpty m'.key).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 := by
    intro m' hm
    simp only [List.mem_singleton] at hm
    subst hm
    rw [show m.key = acctKey from rfl, hAcctEq]
    show shortData.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64
    decide
  have hSpecs : txAccSpecs chain [m] [] =
      [{ isWritable := 1, key := acctKey, owner := progId, lamports := 1, dataLen := 23 }] := by
    simp only [txAccSpecs, txAccSpecsAux, findKeyIdx, List.reverse_nil, hAcctEq,
      List.contains_nil, Bool.false_eq_true, ↓reduceIte, metaIsWritable,
      List.any_cons, List.any_nil, Bool.or_false, beq_self_eq_true, Bool.true_and, m]
    rfl
  have hNW : ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs chain [m] []) + 8 +
      ByteArray.empty.size + 32 < 2 ^ 64 := by
    rw [hSpecs]
    simp only [totalAccsBytes, accOffsetNat, List.length_singleton, SerializedAccSpec.stride,
      Bool.false_eq_true, ↓reduceIte, ByteArray.size_empty]
    decide
  have hOut := RuntimeInputContract.of_serializeTxWithRodata 0 ByteArray.empty chain [m] []
    ByteArray.empty progId defaultCpiHandler sbpfInitStackSp (fun _ => False)
    (by decide) sbpfInitStackSp_geometry (by simp) hSmall hNW (fun _ h => h.elim)
  have hBase := serializeTxWithCpiSp_valid_input chain [m] [] ByteArray.empty progId
    defaultCpiHandler sbpfInitStackSp (by simp) hSmall hNW
  have hS : s = serializeTxWithCpiSp chain [m] [] ByteArray.empty progId
      defaultCpiHandler sbpfInitStackSp := serializeTxWithRodata_empty_eq chain [m] progId
  have hNum : s.readU64 ACC_MEM_LO = 1 := by
    rw [hS, hBase.numAccsEq, hSpecs]
    rfl
  have hDlen : s.readU64 (ACC_MEM_LO + 88) = 23 := by
    have hPos : 0 < (txAccSpecs chain [m] []).length := by
      rw [hSpecs]
      simp
    have hSlot := hBase.slotsValid 0 hPos
    have hSpec0 : (txAccSpecs chain [m] [])[0]'hPos =
        { isWritable := 1, key := acctKey, owner := progId, lamports := 1, dataLen := 23 } := by
      simp only [hSpecs, List.getElem_cons_zero]
    rw [hSpec0] at hSlot
    simp only [ValidAccSlot, Bool.false_eq_true, ↓reduceIte, accPtr] at hSlot
    have hAddr : (ACC_MEM_LO + 8 + UInt64.ofNat 0) + ABI.accDataLenOffset = ACC_MEM_LO + 88 := by
      decide
    rw [hS, ← hAddr]
    exact hSlot.2.2.2.2.2.2.2.1
  have hDisp : miniMatcherEntry ACC_MEM_LO s = .err 2 s := by
    dsimp only [miniMatcherEntry, rawLoadU64, SolanaM.fail, Bind.bind, SolanaM.bind]
    rw [hNum]
    simp only [show ((1 : UInt64) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      rawLoadU64, SolanaM.bind]
    rw [hDlen]
    simp only [show (23 : UInt64) < 24 from by decide, ↓reduceIte]
    rfl
  exact realBytesChain_chainRefines.errRefines s x 2 s
    ⟨chain, progId, [m], [], ByteArray.empty, defaultCpiHandler, rfl, hOut.1, rfl, rfl, hOut.2, rfl⟩
    hDisp

open LeanSVM.Compiler.DataLenBounds LeanSVM.Compiler.LowerIRBridge
  LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.LowerObservation

private theorem irStep_exists {p : Program} {a b : IRCursor} {Q : IRCursor → Prop}
    (h : IRStep p a b) (k : ∃ c, IRSegs p b c ∧ Q c) : ∃ c, IRSegs p a c ∧ Q c :=
  k.elim fun c hc => ⟨c, .step h hc.1, hc.2⟩

/-- Concrete IR path from entry to the block that loads account data at `input + 96`. -/
private theorem miniMatcher_reaches_data_load (x : Input) (n : Nat) (h24 : 24 ≤ n)
    (h64 : n < 2 ^ 64) (hNum : loadBytes x.initMem x.ptr .b8 = 1)
    (hDlen : loadBytes x.initMem (x.ptr + 88) .b8 = UInt64.ofNat n) :
    ∃ (b0 : Block) (c : IRCursor),
      findBlock? fullCert.optReplay.optProg.entry.blocks.toList 0 = some b0 ∧
      IRReachWithCalls fullCert.optReplay.optProg
        (initCursor fullCert.optReplay.optProg x b0) c ∧
      c.stmts = [.load (.b8) 11 0 96, .load (.b8) 14 0 104] := by
  let blk0 : Block :=
    { id := 0, stmts := #[.load (.b8) 1 0 0, .constImm 2 0],
      term := .brCmpImm (.ne) 1 0 1 #[] 2 #[] }
  suffices h : ∃ c, IRSegs fullCert.optReplay.optProg
      (initCursor fullCert.optReplay.optProg x blk0) c ∧
      c.stmts = [.load (.b8) 11 0 96, .load (.b8) 14 0 104] by
    obtain ⟨c, hSegs, hSt⟩ := h
    exact ⟨blk0, c, rfl, irReachWithCalls_of_irSegs hSegs, hSt⟩
  refine irStep_exists (.plain rfl rfl rfl) (irStep_exists (.plain rfl rfl rfl) ?_)
  refine irStep_exists (.jump (tgt := 1) (args := #[]) rfl rfl ?t0 rfl rfl) ?_
  case t0 =>
    show (if _ then _ else _) = _
    refine ite_eq_left ?_
    show CmpOp.evalU64 .ne (loadBytes x.initMem (x.ptr + signExt16 0) .b8) (signExt32 0) = true
    rw [show x.ptr + signExt16 0 = x.ptr from UInt64.add_zero _, hNum]
    rfl
  refine irStep_exists (.plain rfl rfl rfl) ?_
  refine irStep_exists (.jump (tgt := 3) (args := #[]) rfl rfl ?t1 rfl rfl) ⟨_, .refl _, rfl⟩
  case t1 =>
    show (if _ then _ else _) = _
    refine ite_eq_left ?_
    show CmpOp.evalU64 .uge (loadBytes x.initMem (x.ptr + signExt16 88) .b8) (signExt32 24) = true
    rw [show signExt16 88 = 88 from by decide, hDlen, show signExt32 24 = 24 from by decide]
    have h : (24 : UInt64) ≤ UInt64.ofNat n := by
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', Nat.mod_eq_of_lt h64]
      exact h24
    exact decide_eq_true h

open LeanSVM.Compiler.DataLenBounds LeanSVM.Compiler.LowerIRBridge
  LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.LowerObservation in
/-- The premises of `readSafe` are discharged: on a 1-account Agave transaction with 24 bytes to
    `2 ^ 20` bytes of data, the folded account-data load is reached and is within `data_len`. -/
theorem realBytesChain_one_acct_data_load_in_bounds (progId acctKey : Pubkey) (data : ByteArray)
    (hData : data.size < 2 ^ 20) (hData24 : 24 ≤ data.size) :
    let acct : ChainAcct := { key := acctKey, owner := progId, lamports := 1, data := data }
    let chain : Chain := {
      accts := fun k => if k == acctKey then some acct else none,
      keysConsistent := fun k a h => by
        by_cases hk : k == acctKey
        · simp only [hk, ↓reduceIte, Option.some.injEq] at h
          subst h
          exact (beq_iff_eq.mp hk).symm
        · simp only [hk, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h }
    let m : TxAccMeta := { key := acctKey, isWritable := true }
    let s := serializeTxWithRodata 0 ByteArray.empty chain [m] [] ByteArray.empty progId
      defaultCpiHandler sbpfInitStackSp
    let x := Input.ofSvmState ACC_MEM_LO s s.stackSp 0 (fun _ => False)
    ∃ (specs : List SerializedAccSpec) (hv : ValidSerializedInput s ACC_MEM_LO specs 0)
      (hP : LeanSVM.Svm.PlainAccounts specs 0), specs.length = 1 ∧
      ∃ (b0 : Block) (c : IRCursor),
        findBlock? fullCert.optReplay.optProg.entry.blocks.toList 0 = some b0 ∧
        IRReachWithCalls fullCert.optReplay.optProg
          (initCursor fullCert.optReplay.optProg x b0) c ∧
        c.stmts = [.load (.b8) 11 0 96, .load (.b8) 14 0 104] ∧
        StmtAccessInBounds ((LeanSVM.Svm.serializedLayout hv hP 0 (by decide)).liveRegions
          c.st.mem) c.st (.load (.b8) 11 0 96) := by
  intro acct chain m s x
  have hAcctEq : chain.acctOrEmpty acctKey = acct := by
    simp only [Chain.acctOrEmpty, chain, beq_self_eq_true, ↓reduceIte]
  have hSmall : ∀ m' ∈ [m],
      (chain.acctOrEmpty m'.key).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 := by
    intro m' hm
    simp only [List.mem_singleton] at hm
    subst hm
    rw [show m.key = acctKey from rfl, hAcctEq]
    show data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64
    have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
    omega
  have hLen : (UInt64.ofNat data.size).toNat = data.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hSpecs : txAccSpecs chain [m] [] =
      [{ isWritable := 1, key := acctKey, owner := progId, lamports := 1,
         dataLen := UInt64.ofNat data.size }] := by
    simp only [txAccSpecs, txAccSpecsAux, findKeyIdx, List.reverse_nil, hAcctEq,
      List.contains_nil, Bool.false_eq_true, ↓reduceIte, metaIsWritable,
      List.any_cons, List.any_nil, Bool.or_false, beq_self_eq_true, Bool.true_and, m]
    rfl
  have hTot : totalAccsBytes (txAccSpecs chain [m] []) ≤ data.size + 10343 := by
    have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
    have hB := accStride_bounds (UInt64.ofNat data.size) (by omega)
    rw [hSpecs]
    simp only [totalAccsBytes, accOffsetNat, List.length_singleton, SerializedAccSpec.stride,
      Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    exact Nat.le_trans hB.2 (by rw [hLen, hR]
                                exact Nat.le_refl _)
  have hNW : ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs chain [m] []) + 8 +
      ByteArray.empty.size + 32 < 2 ^ 64 := by
    have hA : ACC_MEM_LO.toNat = 0x400000000 := rfl
    simp only [ByteArray.size_empty]
    omega
  have hOut := RuntimeInputContract.of_serializeTxWithRodata 0 ByteArray.empty chain [m] []
    ByteArray.empty progId defaultCpiHandler sbpfInitStackSp (fun _ => False)
    (by decide) sbpfInitStackSp_geometry (by simp) hSmall hNW (fun _ h => h.elim)
  have hBase := serializeTxWithCpiSp_valid_input chain [m] [] ByteArray.empty progId
    defaultCpiHandler sbpfInitStackSp (by simp) hSmall hNW
  have hS : s = serializeTxWithCpiSp chain [m] [] ByteArray.empty progId
      defaultCpiHandler sbpfInitStackSp := serializeTxWithRodata_empty_eq chain [m] progId
  have hv : ValidSerializedInput s ACC_MEM_LO (txAccSpecs chain [m] []) 0 := by
    rw [hS]
    exact hBase
  have hP : LeanSVM.Svm.PlainAccounts (txAccSpecs chain [m] []) 0 :=
    { noDup := fun a ha => by
        rw [hSpecs, List.mem_singleton] at ha
        subst ha
        rfl
      small := by
        have h0 : (0 : UInt64).toNat = 0 := rfl
        omega }
  have hOne : (txAccSpecs chain [m] []).length = 1 := by
    rw [hSpecs]
    rfl
  have hNum : loadBytes x.initMem x.ptr .b8 = 1 := by
    show loadBytes s.mem ACC_MEM_LO .b8 = 1
    rw [← CompileProofs.svmState_readU64_eq_loadBytes, hv.numAccsEq, hSpecs]
    rfl
  have hDlen : loadBytes x.initMem (x.ptr + 88) .b8 = UInt64.ofNat data.size := by
    show loadBytes s.mem (ACC_MEM_LO + 88) .b8 = UInt64.ofNat data.size
    have hPos : 0 < (txAccSpecs chain [m] []).length := by omega
    have hSlot := hv.slotsValid 0 hPos
    have hSpec0 : (txAccSpecs chain [m] [])[0]'hPos =
        { isWritable := 1, key := acctKey, owner := progId, lamports := 1,
          dataLen := UInt64.ofNat data.size } := by
      simp only [hSpecs, List.getElem_cons_zero]
    rw [hSpec0] at hSlot
    simp only [ValidAccSlot, Bool.false_eq_true, ↓reduceIte, accPtr] at hSlot
    have hAddr : (ACC_MEM_LO + 8 + UInt64.ofNat 0) + ABI.accDataLenOffset = ACC_MEM_LO + 88 := by
      decide
    rw [← CompileProofs.svmState_readU64_eq_loadBytes, ← hAddr]
    exact hSlot.2.2.2.2.2.2.2.1
  obtain ⟨b0, c, hB0, hReach, hSt⟩ := miniMatcher_reaches_data_load x data.size hData24
    (by omega) hNum hDlen
  refine ⟨_, hv, hP, hOne, b0, c, hB0, hReach, hSt, ?_⟩
  refine realBytesChain_chainRefinesReadSafe.readSafe s x
    ⟨chain, progId, [m], [], ByteArray.empty, defaultCpiHandler, rfl, hOut.1, rfl, rfl, hOut.2, rfl⟩
    _ 0 hv hP (by decide) ?_ (Or.inl (by decide +kernel)) b0 c hB0 hReach _ _ hSt
  rw [hOne, show readBoundsCert.minSlots = 1 by decide +kernel]
  exact Nat.le_refl 1

end LeanSVM.Svm.RealBytesChainTest

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Svm.RealBytesChainTest."
