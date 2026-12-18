/-
  LeanSVM.Verify.WitnessExecTactic
  Tier-2 concrete witness execution, commit readback, and multi-tx trace composition tactics:
  `WitnessStepCert`, `commitTx_step_exec`, `WitnessChain`, `svm_witness_step`, `svm_witness_chain`.
  Strictly pure Lean 4 kernel proofs (`[propext, Classical.choice, Quot.sound]` only).
-/
import LeanSVM.Verify.WitnessAuto
import LeanSVM.Verify.AgaveAuto
import LeanSVM.Verify.TxBuilderAuto
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace LeanSVM.Verify.WitnessExecTactic

open LeanSVM LeanSVM.Verify LeanSVM.Verify.WitnessAuto LeanSVM.Verify.AgaveAuto

/-! ### 1. Post-Commit `ByteArray` & `readChainAcctFromSlot` Field Readbacks -/

private theorem u64_add_ofNat_assoc (base : Ptr) (off c : Nat)
    (hNW : base.toNat + off + c < 2 ^ 64) :
    base + UInt64.ofNat (off + c) = base + UInt64.ofNat off + UInt64.ofNat c := by
  apply UInt64.toNat_inj.mp
  rw [u64_add_ofNat_toNat_noWrap (by omega),
    u64_add_ofNat_toNat_noWrap (by
      rw [u64_add_ofNat_toNat_noWrap (by omega)]
      omega),
    u64_add_ofNat_toNat_noWrap (by omega)]
  omega

theorem byteArrayReadU32_readByteArray (s : SvmState) (base : Ptr) (len off : Nat)
    (hlen : off + 4 ≤ len) (hNW : base.toNat + off + 4 ≤ 2 ^ 64) :
    byteArrayReadU32 (readByteArray s base len) off = s.readU32 (base + UInt64.ofNat off) := by
  unfold byteArrayReadU32 SvmState.readU32
  rw [byteArrayRead_readByteArray s base len off (by omega),
    byteArrayRead_readByteArray s base len (off + 1) (by omega),
    byteArrayRead_readByteArray s base len (off + 2) (by omega),
    byteArrayRead_readByteArray s base len (off + 3) (by omega),
    u64_add_ofNat_assoc base off 1 (by omega),
    u64_add_ofNat_assoc base off 2 (by omega),
    u64_add_ofNat_assoc base off 3 (by omega)]
  rfl

theorem byteArrayReadPubkey_readByteArray (s : SvmState) (base : Ptr) (len off : Nat)
    (hlen : off + 32 ≤ len) (hNW : base.toNat + off + 32 ≤ 2 ^ 64) :
    byteArrayReadPubkey (readByteArray s base len) off = readPubkey s (base + UInt64.ofNat off) := by
  unfold byteArrayReadPubkey readPubkey
  rw [byteArrayReadU64_readByteArray s base len off (by omega) (by omega),
    byteArrayReadU64_readByteArray s base len (off + 8) (by omega) (by omega),
    byteArrayReadU64_readByteArray s base len (off + 16) (by omega) (by omega),
    byteArrayReadU64_readByteArray s base len (off + 24) (by omega) (by omega),
    u64_add_ofNat_assoc base off 8 (by omega),
    u64_add_ofNat_assoc base off 16 (by omega),
    u64_add_ofNat_assoc base off 24 (by omega)]
  rfl

theorem readChainAcctFromSlot_readU8 (s : SvmState) (k : Pubkey) (slotPtr : Ptr) (exec : Bool)
    (off : Nat) (hoff : off < (s.readU64 (slotPtr + ABI.accDataLenOffset)).toNat) :
    byteArrayRead (readChainAcctFromSlot s k slotPtr exec).data off =
      s.readU8 (AccountView.dataPtr slotPtr + UInt64.ofNat off) :=
  readChainAcctFromSlot_byte s k slotPtr exec off hoff
theorem readChainAcctFromSlot_readU32 (s : SvmState) (k : Pubkey) (slotPtr : Ptr) (exec : Bool)
    (off : Nat) (hoff : off + 4 ≤ (s.readU64 (slotPtr + ABI.accDataLenOffset)).toNat)
    (hNW : (AccountView.dataPtr slotPtr).toNat + off + 4 ≤ 2 ^ 64) :
    byteArrayReadU32 (readChainAcctFromSlot s k slotPtr exec).data off =
      s.readU32 (AccountView.dataPtr slotPtr + UInt64.ofNat off) :=
  byteArrayReadU32_readByteArray s (AccountView.dataPtr slotPtr) _ off hoff hNW
theorem readChainAcctFromSlot_readU64 (s : SvmState) (k : Pubkey) (slotPtr : Ptr) (exec : Bool)
    (off : Nat) (hoff : off + 8 ≤ (s.readU64 (slotPtr + ABI.accDataLenOffset)).toNat)
    (hNW : (AccountView.dataPtr slotPtr).toNat + off + 8 ≤ 2 ^ 64) :
    byteArrayReadU64 (readChainAcctFromSlot s k slotPtr exec).data off =
      s.readU64 (AccountView.dataPtr slotPtr + UInt64.ofNat off) :=
  byteArrayReadU64_readByteArray s (AccountView.dataPtr slotPtr) _ off hoff hNW
theorem readChainAcctFromSlot_readPubkey (s : SvmState) (k : Pubkey) (slotPtr : Ptr) (exec : Bool)
    (off : Nat) (hoff : off + 32 ≤ (s.readU64 (slotPtr + ABI.accDataLenOffset)).toNat)
    (hNW : (AccountView.dataPtr slotPtr).toNat + off + 32 ≤ 2 ^ 64) :
    byteArrayReadPubkey (readChainAcctFromSlot s k slotPtr exec).data off =
      readPubkey s (AccountView.dataPtr slotPtr + UInt64.ofNat off) :=
  byteArrayReadPubkey_readByteArray s (AccountView.dataPtr slotPtr) _ off hoff hNW
theorem readChainAcctFromSlot_splAmount (s : SvmState) (k : Pubkey) (slotPtr : Ptr) (exec : Bool)
    (hLen : 72 ≤ (s.readU64 (slotPtr + ABI.accDataLenOffset)).toNat)
    (hNW : (AccountView.dataPtr slotPtr).toNat + 72 ≤ 2 ^ 64) :
    (readChainAcctFromSlot s k slotPtr exec).splAmount =
      s.readU64 (AccountView.dataPtr slotPtr + 64) :=
  readChainAcctFromSlot_readU64 s k slotPtr exec 64 hLen hNW

private theorem commitAcctsGo_eq_of_not_mem (allMetas : List TxAccMeta)
    (allSpecs : List SerializedAccSpec) (sPost : SvmState) (k : Pubkey) :
    ∀ (idx : Nat) (ms : List TxAccMeta) (ss : List SerializedAccSpec)
      (acc : Pubkey → Option ChainAcct),
      k ∉ ms.map TxAccMeta.key →
      commitAcctsGo allMetas allSpecs sPost idx ms ss acc k = acc k
  | _, [], _, _, _ => rfl
  | _, _ :: _, [], _, _ => rfl
  | idx, m :: ms', sp :: ss', acc, hNot => by
    have hNe : k ≠ m.key := fun h => hNot (h ▸ List.mem_cons_self)
    have hRest : k ∉ ms'.map TxAccMeta.key := fun h => hNot (List.mem_cons_of_mem _ h)
    unfold commitAcctsGo
    rw [commitAcctsGo_eq_of_not_mem allMetas allSpecs sPost k (idx + 1) ms' ss' _ hRest]
    split
    · simp only [beq_false_of_ne hNe, Bool.false_eq_true, ↓reduceIte]
    · rfl

private theorem commitAcctsGo_hit_of_nodup (allMetas : List TxAccMeta)
    (allSpecs : List SerializedAccSpec) (sPost : SvmState) :
    ∀ (idx : Nat) (ms : List TxAccMeta) (ss : List SerializedAccSpec)
      (acc : Pubkey → Option ChainAcct) (j : Nat) (hj1 : j < ms.length) (hj2 : j < ss.length),
      (ms.map TxAccMeta.key).Nodup →
      metaIsWritable allMetas (ms[j]'hj1).key = true →
      (ss[j]'hj2).isDup = false →
      sPost.readU64 (accPtr ACC_MEM_LO allSpecs (idx + j) + ABI.accLamportsOffset) ≠ 0 →
      commitAcctsGo allMetas allSpecs sPost idx ms ss acc (ms[j]'hj1).key =
        some (readChainAcctFromSlot sPost (ms[j]'hj1).key
          (accPtr ACC_MEM_LO allSpecs (idx + j)) ((ss[j]'hj2).isExecutable != 0))
  | idx, m :: ms', sp :: ss', acc, 0, _, _, hNodup, hW, hND, hLive => by
    simp only [List.map_cons, List.nodup_cons] at hNodup
    simp only [List.getElem_cons_zero, Nat.add_zero] at hW hND hLive ⊢
    unfold commitAcctsGo
    rw [commitAcctsGo_eq_of_not_mem allMetas allSpecs sPost m.key (idx + 1) ms' ss' _ hNodup.1]
    have hNz : (readChainAcctFromSlot sPost m.key (accPtr ACC_MEM_LO allSpecs idx)
        (sp.isExecutable != 0)).lamports ≠ 0 := hLive
    simp only [hW, hND, Bool.not_false, Bool.and_true, ↓reduceIte, beq_self_eq_true,
      beq_false_of_ne hNz, Bool.false_eq_true]
  | idx, _ :: ms', _ :: ss', acc, j + 1, hj1, hj2, hNodup, hW, hND, hLive => by
    simp only [List.map_cons, List.nodup_cons] at hNodup
    simp only [List.getElem_cons_succ] at hW hND ⊢
    unfold commitAcctsGo
    rw [show idx + (j + 1) = idx + 1 + j by omega]
    exact commitAcctsGo_hit_of_nodup allMetas allSpecs sPost (idx + 1) ms' ss'
      _ j (Nat.lt_of_succ_lt_succ hj1) (Nat.lt_of_succ_lt_succ hj2) hNodup.2 hW hND
      (by
        rw [show idx + 1 + j = idx + (j + 1) by omega]
        exact hLive)

/-- Exact `commitTx` lookup for any live writable non-duplicate slot `j` in a `Nodup`-keyed tx. -/
theorem commitTx_slot_lookup (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (sPost : SvmState) (hNodup : (metas.map TxAccMeta.key).Nodup)
    (j : Nat) (hj : j < metas.length)
    (hW : metaIsWritable metas (metas[j]'hj).key = true)
    (hND : ((txAccSpecs c metas signers)[j]'(txAccSpecs_length .. ▸ hj)).isDup = false)
    (hLive : sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accLamportsOffset) ≠ 0) :
    (commitTx c metas signers sPost).accts (metas[j]'hj).key =
      some (readChainAcctFromSlot sPost (metas[j]'hj).key
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
        (((txAccSpecs c metas signers)[j]'(txAccSpecs_length .. ▸ hj)).isExecutable != 0)) := by
  unfold commitTx
  dsimp only
  have hj2 : j < (txAccSpecs c metas signers).length := by
    rw [txAccSpecs_length]
    exact hj
  simpa only [Nat.zero_add] using
    commitAcctsGo_hit_of_nodup metas (txAccSpecs c metas signers) sPost 0 metas
      (txAccSpecs c metas signers) c.accts j hj hj2 hNodup hW hND (by simpa only [Nat.zero_add] using hLive)

/-! ### 2. Unified Step Certificate (`WitnessStepCert`) & `commitTx_step_exec` -/

/-- Unified single-transaction witness certificate packaging `AgaveTxBounds`, `serializeTx`
    execution, and `commitTx` post-state equality. -/
structure WitnessStepCert (progId : Pubkey) (dispatch : Ptr → SolanaM Unit)
    (cPre cPost : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) where
  bounds : AgaveTxBounds cPre metas signers ix
  sPost : SvmState
  execOk : dispatch ACC_MEM_LO (serializeTx cPre metas signers ix progId) = .ok () sPost
  postEq : cPost = commitTx cPre metas signers sPost

namespace WitnessStepCert

variable {progId : Pubkey} {dispatch : Ptr → SolanaM Unit}
  {cPre cPost : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}

  theorem validInput (cert : WitnessStepCert progId dispatch cPre cPost metas signers ix) :
      ValidSerializedInput (serializeTx cPre metas signers ix progId) ACC_MEM_LO
        (txAccSpecs cPre metas signers) (UInt64.ofNat ix.size) :=
    cert.bounds.valid_input progId
  theorem execChainEq (cert : WitnessStepCert progId dispatch cPre cPost metas signers ix) :
      executeChainTxn cPre progId dispatch metas signers ix = cPost := by
    unfold executeChainTxn
    dsimp only
    rw [cert.execOk]
    exact cert.postEq.symm
  theorem untouched (cert : WitnessStepCert progId dispatch cPre cPost metas signers ix)
      {k : Pubkey} (hRO : metaIsWritable metas k = false) :
      cPost.accts k = cPre.accts k := by
    rw [cert.postEq]
    exact commitTx_not_writable_eq cPre metas signers cert.sPost hRO
  theorem toChainStep (cert : WitnessStepCert progId dispatch cPre cPost metas signers ix)
      {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners : Pubkey → Prop}
      (hSign : ∀ k ∈ signers, allowedSigners k ∧ ¬ isOffCurve k) :
      ChainStep progId dispatch isOffCurve isProgPda allowedSigners cPre cPost := by
    rw [← cert.execChainEq]
    exact ChainStep.targetTx cPre metas signers ix hSign

end WitnessStepCert

/-- Single unified lemma packaging `AgaveTxBounds`, `serializeTx`, `dispatch = .ok () sPost`,
    `executeChainTxn = commitTx`, untouched-account preservation, and `Nodup` slot readback. -/
theorem commitTx_step_exec {progId : Pubkey} {dispatch : Ptr → SolanaM Unit}
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {sPost : SvmState}
    (hBounds : AgaveTxBounds c metas signers ix)
    (hExec : dispatch ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () sPost) :
    ValidSerializedInput (serializeTx c metas signers ix progId) ACC_MEM_LO
      (txAccSpecs c metas signers) (UInt64.ofNat ix.size) ∧
    executeChainTxn c progId dispatch metas signers ix = commitTx c metas signers sPost ∧
    (∀ k, metaIsWritable metas k = false → (commitTx c metas signers sPost).accts k = c.accts k) ∧
    ((metas.map TxAccMeta.key).Nodup →
      ∀ (j : Nat) (hj : j < metas.length),
        metaIsWritable metas (metas[j]'hj).key = true →
        ((txAccSpecs c metas signers)[j]'(txAccSpecs_length .. ▸ hj)).isDup = false →
        sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accLamportsOffset) ≠ 0 →
        (commitTx c metas signers sPost).accts (metas[j]'hj).key =
          some (readChainAcctFromSlot sPost (metas[j]'hj).key
            (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
            (((txAccSpecs c metas signers)[j]'(txAccSpecs_length .. ▸ hj)).isExecutable != 0))) := by
  refine ⟨hBounds.valid_input progId, ?_, ?_, ?_⟩
  · unfold executeChainTxn
    dsimp only
    rw [hExec]
  · intro k hRO
    exact commitTx_not_writable_eq c metas signers sPost hRO
  · intro hNodup j hj hW hND hLive
    exact commitTx_slot_lookup c metas signers sPost hNodup j hj hW hND hLive

/-! ### 3. Multi-Transaction Witness Chain Combinator (`WitnessChain`, `svm_witness_chain`) -/

/-- Typed N-step sequence of certified transactions threading `commitTx` states `c0 → ... → cN`. -/
inductive WitnessChain (progId : Pubkey) (dispatch : Ptr → SolanaM Unit)
    (isOffCurve : IsOffCurvePda) (isProgPda allowedSigners : Pubkey → Prop) :
    Chain → Chain → Type where
  | nil (c : Chain) : WitnessChain progId dispatch isOffCurve isProgPda allowedSigners c c
  | cons {c0 c1 c2 : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
      (step : WitnessStepCert progId dispatch c0 c1 metas signers ix)
      (hSign : ∀ k ∈ signers, allowedSigners k ∧ ¬ isOffCurve k)
      (rest : WitnessChain progId dispatch isOffCurve isProgPda allowedSigners c1 c2) :
      WitnessChain progId dispatch isOffCurve isProgPda allowedSigners c0 c2

namespace WitnessChain

variable {progId : Pubkey} {dispatch : Ptr → SolanaM Unit}
  {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners : Pubkey → Prop}

def single {c0 c1 : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (step : WitnessStepCert progId dispatch c0 c1 metas signers ix)
    (hSign : ∀ k ∈ signers, allowedSigners k ∧ ¬ isOffCurve k) :
    WitnessChain progId dispatch isOffCurve isProgPda allowedSigners c0 c1 :=
  WitnessChain.cons step hSign (WitnessChain.nil c1)
def append {c0 c1 c2 : Chain} :
    WitnessChain progId dispatch isOffCurve isProgPda allowedSigners c0 c1 →
    WitnessChain progId dispatch isOffCurve isProgPda allowedSigners c1 c2 →
    WitnessChain progId dispatch isOffCurve isProgPda allowedSigners c0 c2
  | .nil _, b => b
  | .cons step hSign rest, b => .cons step hSign (rest.append b)
theorem toChainTrace {c0 cN : Chain} :
    WitnessChain progId dispatch isOffCurve isProgPda allowedSigners c0 cN →
    ChainTrace progId dispatch isOffCurve isProgPda allowedSigners c0 cN
  | .nil c => ChainTrace.refl c
  | .cons step hSign rest =>
    ChainTrace.trans (ChainTrace.single (step.toChainStep hSign)) rest.toChainTrace
theorem singleTrace {c0 c1 : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (step : WitnessStepCert progId dispatch c0 c1 metas signers ix)
    (hSign : ∀ k ∈ signers, allowedSigners k ∧ ¬ isOffCurve k) :
    ChainTrace progId dispatch isOffCurve isProgPda allowedSigners c0 c1 :=
  ChainTrace.single (step.toChainStep hSign)

end WitnessChain

/-- Compose `k` concrete `WitnessStepCert`s into a `ChainTrace` with automatic state threading. -/
macro "svm_witness_chain " "[" steps:term,+ "]" : tactic => do
  let elems := steps.getElems
  let mut proof ← `(WitnessChain.singleTrace $(elems[0]!) (by
    first | assumption | (intro _ hk
                          exact (List.not_mem_nil hk).elim) | decide))
  for step in elems.toList.drop 1 do
    let next ← `(WitnessChain.singleTrace $step (by
      first | assumption | (intro _ hk
                            exact (List.not_mem_nil hk).elim) | decide))
    proof ← `(ChainTrace.trans $proof $next)
  `(tactic| exact $proof)

/-! ### 4. `svm_witness_step` Tactic -/

/-- Extract the post-state from an `SvmStep Unit`. -/
def stepPost (step : SvmStep Unit) : SvmState :=
  match step with
  | .ok () s => s
  | .err _ s => s

theorem eq_ok_stepPost_of_stepOk {step : SvmStep Unit} (h : stepOk step = true) :
    step = .ok () (stepPost step) := by
  unfold stepOk at h
  unfold stepPost
  cases step with
  | err _ _ => cases h
  | ok u _ =>
    cases u
    rfl

/-- Close a single concrete witness obligation in 1 line: `AgaveTxBounds`, `ValidSerializedInput`,
    `dispatch = .ok () (stepPost ...)`, `∃ sPost, ...`, `executeChainTxn`, and untouched accounts. -/
macro "svm_witness_step" : tactic =>
  `(tactic| first
    | assumption
    | rfl
    | decide +kernel
    | solve
      | apply eq_ok_stepPost_of_stepOk
        decide +kernel
    | solve
      | apply WitnessAuto.of_stepOk
        decide +kernel
    | solve
      | apply TxBuilderAuto.agaveTxBounds_of_slot_sizes
        all_goals (first
          | assumption
          | decide +kernel
          | (intro m hm
             simp at hm
             first
             | (rcases hm with rfl | rfl | rfl | rfl | rfl
                all_goals (first | decide +kernel | omega))
             | (subst hm
                first | decide +kernel | omega))
          | omega)
    | solve
      | apply AgaveAuto.validInput_of_sizes
        all_goals (first | assumption | decide +kernel | omega)
    | solve
      | apply commitTx_not_writable_eq
        first | assumption | decide +kernel | rfl
    | solve
      | apply WitnessStepCert.untouched
        all_goals (first | assumption | decide +kernel | rfl)
    | solve
      | apply WitnessStepCert.execChainEq
        assumption)

/-! ### 5. Self-Contained Synthetic Multi-Tx Witness Benchmarks (`< 20k` Heartbeats) -/

namespace SelfTest

open Lean Elab Tactic in
local elab "check_witness_budget " name:str tac:tacticSeq : tactic => do
  let start ← IO.getNumHeartbeats
  evalTactic tac
  let used := (← IO.getNumHeartbeats) - start
  if used ≥ 20000 * 1000 then
    throwError "{name.getString} used {used / 1000} heartbeats (limit: 20000)"
  logInfo m!"{name.getString}: {used / 1000} heartbeats"

private abbrev kProg : Pubkey := ⟨0xAA, 0, 0, 0⟩
private abbrev kVault : Pubkey := ⟨1, 0, 0, 0⟩
private abbrev kObserver : Pubkey := ⟨2, 0, 0, 0⟩
private abbrev kToken : Pubkey := ⟨3, 0, 0, 0⟩
private abbrev vaultMagic : UInt32 := 0x5641554C

/-- Minimal 3-opcode vault program: `0` Init, `1` Deposit, `2` Withdraw. -/
private def vaultDispatch (input : Ptr) : SolanaM Unit := do
  let (_, acc0, ix, _) ← Input.parseIxOnly input
  SolanaM.require (ix.len ≥ 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  let dp := AccountView.dataPtr acc0
  match op with
  | 0 =>
    rawStoreU32 dp vaultMagic
    rawStoreU64 (dp + 8) 0
  | 1 =>
    SolanaM.require (ix.len ≥ 9) Err.invalidInstructionData
    let amt ← loadU64 ix.ptr 1
    let bal ← loadU64 dp 8
    rawStoreU64 (dp + 8) (bal + amt)
  | 2 =>
    SolanaM.require (ix.len ≥ 9) Err.invalidInstructionData
    let amt ← loadU64 ix.ptr 1
    let bal ← loadU64 dp 8
    SolanaM.require (amt ≤ bal) Err.insufficientFunds
    rawStoreU64 (dp + 8) (bal - amt)
  | _ => SolanaM.fail Err.invalidInstructionData

private def metasVault : List TxAccMeta := [⟨kVault, true⟩, ⟨kObserver, false⟩]
private def ixInit : ByteArray := baOfPieces [.u8 0]
private def ixDep100 : ByteArray := baOfPieces [.u8 1, .word 100]
private def ixWdr35 : ByteArray := baOfPieces [.u8 2, .word 35]

private def c0 : Chain :=
  mkChain 1 [
    mkAcct kVault kProg 1000 (baOfPieces [.zeros 16]),
    mkAcct kObserver kProg 500 (baOfPieces [.word 42])
  ]

private def s1 : SvmState := stepPost (vaultDispatch ACC_MEM_LO (serializeTx c0 metasVault [] ixInit kProg))
private def c1 : Chain := commitTx c0 metasVault [] s1
private def s2 : SvmState := stepPost (vaultDispatch ACC_MEM_LO (serializeTx c1 metasVault [] ixDep100 kProg))
private def c2 : Chain := commitTx c1 metasVault [] s2
private def s3 : SvmState := stepPost (vaultDispatch ACC_MEM_LO (serializeTx c2 metasVault [] ixWdr35 kProg))
private def c3 : Chain := commitTx c2 metasVault [] s3

private def cert1 : WitnessStepCert kProg vaultDispatch c0 c1 metasVault [] ixInit :=
  ⟨by svm_witness_step, s1, by svm_witness_step, rfl⟩
private def cert2 : WitnessStepCert kProg vaultDispatch c1 c2 metasVault [] ixDep100 :=
  ⟨by svm_witness_step, s2, by svm_witness_step, rfl⟩
private def cert3 : WitnessStepCert kProg vaultDispatch c2 c3 metasVault [] ixWdr35 :=
  ⟨by svm_witness_step, s3, by svm_witness_step, rfl⟩

/-- Benchmark 1: Complete 3-tx Init → Deposit(100) → Withdraw(35) `ChainTrace` + readback
    + untouched observer preservation. -/
private theorem bench_3tx_vault_lifecycle :
    ChainTrace kProg vaultDispatch (fun _ => False) (fun _ => False) (fun _ => True) c0 c3 ∧
    byteArrayReadU32 (c3.acctOrEmpty kVault).data 0 = vaultMagic ∧
    byteArrayReadU64 (c3.acctOrEmpty kVault).data 8 = 65 ∧
    c3.accts kObserver = c0.accts kObserver := by
  check_witness_budget "3-tx vault Init→Deposit→Withdraw witness"
    refine ⟨?_, ?_, ?_, ?_⟩
    · svm_witness_chain [cert1, cert2, cert3]
    · svm_witness_step
    · svm_witness_step
    · exact (cert3.untouched (by svm_witness_step)).trans
        ((cert2.untouched (by svm_witness_step)).trans
          (cert1.untouched (by svm_witness_step)))

/-- Benchmark 2: `commitTx_step_exec` + untouched account readback on a single step. -/
private theorem bench_step_exec_readback :
    ValidSerializedInput (serializeTx c0 metasVault [] ixInit kProg) ACC_MEM_LO
      (txAccSpecs c0 metasVault []) (UInt64.ofNat ixInit.size) ∧
    executeChainTxn c0 kProg vaultDispatch metasVault [] ixInit = c1 ∧
    c1.accts kObserver = c0.accts kObserver ∧
    c1.accts kToken = c0.accts kToken := by
  check_witness_budget "commitTx_step_exec + untouched readback"
    have h := commitTx_step_exec cert1.bounds cert1.execOk
    exact ⟨h.1, h.2.1, h.2.2.1 kObserver (by svm_witness_step),
      h.2.2.1 kToken (by svm_witness_step)⟩

/-- Benchmark 3: 165-byte SPL-layout `splAmount` readback via `readChainAcctFromSlot_splAmount`. -/
private theorem bench_spl_amount_readback :
    ∀ (s : SvmState) (slotPtr : Ptr),
      (s.readU64 (slotPtr + ABI.accDataLenOffset)).toNat = 165 →
      (AccountView.dataPtr slotPtr).toNat + 72 ≤ 2 ^ 64 →
      (readChainAcctFromSlot s kToken slotPtr false).splAmount =
        s.readU64 (AccountView.dataPtr slotPtr + 64) := by
  check_witness_budget "SPL splAmount commit readback"
    intro s slotPtr hLen hNW
    exact readChainAcctFromSlot_splAmount s kToken slotPtr false (by omega) hNW

end SelfTest

end LeanSVM.Verify.WitnessExecTactic

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.WitnessExecTactic."
