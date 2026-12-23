import LeanSVM.Verify.DslBranch
import LeanSVM.Compiler.Driver

/-!
Non-vacuity, compiler-lowering, and hygiene test suite for `LeanSVM.Verify.DslBranch`:
1. Bankrupt-vs-Solvent settle (`demoSettleBranch : BranchHandler2 (Fin 3) ...`):
   - Distinct branch result types (`UInt64 × UInt64` vs `UInt64`), asymmetric insurance footprint,
     case-split backward theorems, concrete positive witnesses on BOTH branches (`bankrupt_ok`,
     `solvent_ok`), AND negative insufficient-insurance rejection witness (unchanged state).
2. Fresh-vs-Existing receipt deposit (`demoReceipt : VerifiedHandler (Fin 2) ...`) using
   `condScalar`, `appendWrites`, and `whenWrites`:
   - Full serialized `entry` + `executeChainTxn` (`commitTx`) witnesses on BOTH fresh-init and
     existing-receipt branches (proving original `initSlot = 10` is preserved on update!).
3. Live `LeanSVM.Compiler.compileEntrypoint` regression gate proving BOTH unrolled branching
   handlers (anchored by kernel `rfl` via `unroll_branch`) compile with **0 heap bytes**.
4. `Hygiene.auditNamespace` on both `DslBranch.` and `DslBranchTest.`.
-/
namespace LeanSVM.Verify.DslBranchTest
open LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslEvent LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslBranch

private def mkRec24 (m w1 w2 : UInt64) : ByteArray :=
  ByteArray.mk (u64ToLeBytes m ++ u64ToLeBytes w1 ++ u64ToLeBytes w2).toArray
private def mkRec32 (w0 w1 w2 w3 : UInt64) : ByteArray :=
  ByteArray.mk (u64ToLeBytes w0 ++ u64ToLeBytes w1 ++ u64ToLeBytes w2 ++ u64ToLeBytes w3).toArray
private def constClock (v : UInt64) : SolanaM UInt64 := pure v
private theorem constClock_exec (v : UInt64) (s : SvmState) :
    TxForward.TxExecState (fun _ => False) (constClock v) s v s := TxForward.fwd_pure s v
private theorem eq_ok_of_toOption_some {α : Type} {e : Except UInt64 α} {v : α}
    (h : e.toOption = some v) : e = .ok v := by
  cases e with
  | error _ => cases h
  | ok x => exact congrArg Except.ok (Option.some.inj h)
private theorem eq_err_of_match {α : Type} {e : Except UInt64 α} {code : UInt64}
    (h : (match e with | .error c => some c | .ok _ => none) = some code) : e = .error code := by
  cases e with
  | ok _ => cases h
  | error c => exact congrArg Except.error (Option.some.inj h)

/-! ### 1. Bankrupt-vs-Solvent Settle (`BranchHandler2`) -/

def PORT_MAGIC : UInt64 := 0x504F525430303032
def INS_MAGIC  : UInt64 := 0x494E535030303032
def portSpec : AccountSpec (Fin 3) :=
  { writable := true, owner := .program, minSize := 24, magic := some (0, PORT_MAGIC) }
def insSpec  : AccountSpec (Fin 3) :=
  { writable := true, owner := .program, minSize := 24, magic := some (0, INS_MAGIC) }
def keeperSpec : AccountSpec (Fin 3) := { signer := true }

def demoSettleBranch : BranchHandler2 (Fin 3) 8
    (UInt64 × UInt64 × UInt64 × UInt64) (UInt64 × UInt64) UInt64 :=
  BranchHandlerN.mk2 0 1
    [(0, portSpec), (1, insSpec), (2, keeperSpec)]
    [(0, 1)]
    (do
      let cash ← Query.word 0 8
      let insPool ← Query.word 1 8
      let badDebtCount ← Query.word 1 16
      let loss ← Query.arg 0
      return (cash, insPool, badDebtCount, loss))
    (fun r _slot => r.1 < r.2.2.2)
    (fun r _slot => do
      let shortfall ← Scalar.sub r.2.2.2 r.1
      let insPool' ← Scalar.sub r.2.1 shortfall
      let badCnt' ← Scalar.add r.2.2.1 1
      return (insPool', badCnt'))
    (fun r _slot => Scalar.sub r.1 r.2.2.2)
    (fun _ _ _ => Writes.put 8 0 (Writes.put 16 1 Writes.nil))
    (fun _ _ o => Writes.put 8 o.1 (Writes.put 16 o.2 Writes.nil))
    (fun _ _ cash' => Writes.put 8 cash' (Writes.put 16 0 Writes.nil))
    (fun _ _ _ => Writes.nil)
    (fun _ _ o => ⟨12, 1, o.1, o.2, 0⟩)
    (fun _ _ cash' => ⟨12, 0, cash', 0, 0⟩)

@[inline] def demoSettleBranchEntry (clock : SolanaM UInt64) (input : Ptr) : SolanaM Unit :=
  demoSettleBranch.entry clock Err.invalidAccountData input

theorem demoSettleBranch_bounded : demoSettleBranch.toUpdate.Bounded :=
  demoSettleBranch.bounded
    (fun p hp => by
      simp only [demoSettleBranch, BranchHandlerN.mk2, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      all_goals decide)
    (fun x _ hSat _ => by
      have h0 : portSpec.Sat x 0 := hSat (0, portSpec) (by simp [demoSettleBranch, BranchHandlerN.mk2])
      have h1 : insSpec.Sat x 1 := hSat (1, insSpec) (by simp [demoSettleBranch, BranchHandlerN.mk2])
      exact ⟨h0.fits (by decide) (by decide), fun _ _ =>
        ⟨h1.fits (by decide) (by decide), fun _ _ =>
          ⟨h1.fits (by decide) (by decide), fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩⟩⟩)

theorem demoSettleBranch_safe : demoSettleBranch.toUpdate.Safe :=
  demoSettleBranch.safe (tSpecs := vec2 portSpec insSpec)
    (fun i j hij =>
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => absurd rfl hij
      | ⟨0, _⟩, ⟨1, _⟩ => Or.inl (by simp [demoSettleBranch, BranchHandlerN.mk2, vec2])
      | ⟨1, _⟩, ⟨0, _⟩ => Or.inr (by simp [demoSettleBranch, BranchHandlerN.mk2, vec2]))
    (fun i => match i with | ⟨0, _⟩ | ⟨1, _⟩ => by simp [demoSettleBranch, BranchHandlerN.mk2, vec2])
    (fun i => match i with | ⟨0, _⟩ | ⟨1, _⟩ => rfl)
    (fun i => match i with | ⟨0, _⟩ | ⟨1, _⟩ => rfl)
    (fun _ _ _ _ _ _ _ _ _ _ i f hf =>
      match i with
      | ⟨0, _⟩ | ⟨1, _⟩ => by
        simp only [demoSettleBranch, BranchHandlerN.mk2, vec2, Writes.put, Writes.nil,
          List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl
        · dsimp only [portSpec, insSpec, vec2]
          decide
        · dsimp only [portSpec, insSpec, vec2]
          decide)
    (fun _ _ _ _ _ _ _ _ _ _ i f hf =>
      match i with
      | ⟨0, _⟩ => by
        simp only [demoSettleBranch, BranchHandlerN.mk2, vec2, Writes.put, Writes.nil,
          List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl
        · dsimp only [portSpec, vec2]
          decide
        · dsimp only [portSpec, vec2]
          decide
      | ⟨1, _⟩ => by
        simp only [demoSettleBranch, BranchHandlerN.mk2, vec2, Writes.nil, List.not_mem_nil] at hf)

/-- Case-split backward extractor for the bankrupt branch (`cash < loss`). -/
theorem demoSettleBranch_backward_bankrupt {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (b : TxSlotBundle c ms sg ix pid ms.length)
    (hCpi : VerifyCpiHandler) (sp : UInt64) (hLen : 3 ≤ ms.length)
    (hNd : ∀ j : Fin 3, b.nonDup (prefixIndex 3 hLen j) = true)
    {clock : SolanaM UInt64} {slot : UInt64} {w post : SvmState}
    {r : UInt64 × UInt64 × UInt64 × UInt64}
    (time : clock { b.sPreCpi hCpi with stackSp := sp } = .ok slot w)
    (hOk : demoSettleBranchEntry clock ACC_MEM_LO { b.sPreCpi hCpi with stackSp := sp } = .ok () post)
    (hRead : demoSettleBranch.read.eval (Query.inputs c ms sg ix pid (prefixIndex 3 hLen)) = .ok r)
    (hBankrupt : r.1 < r.2.2.2) :
    match (demoSettleBranch.computeTrue r slot).eval with
    | .error _ => False
    | .ok o =>
      post.mem = (writeWordsN 2 (fun i => b.dataPtr (prefixIndex 3 hLen (demoSettleBranch.targets i)).val)
        (fun i => (demoSettleBranch.fieldsTrue i r slot o).words) w).mem := by
  have hM := (demoSettleBranch.backward_ok_prefix demoSettleBranch_bounded b hCpi sp Err.invalidAccountData
    hLen hNd time hOk).on_true hRead (decide_eq_true hBankrupt)
  cases hc : (demoSettleBranch.computeTrue r slot).eval with
  | error _ =>
    rw [hc] at hM
    exact hM
  | ok _ =>
    rw [hc] at hM
    exact hM

/-- Case-split backward extractor for the solvent branch (`loss ≤ cash`). -/
theorem demoSettleBranch_backward_solvent {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (b : TxSlotBundle c ms sg ix pid ms.length)
    (hCpi : VerifyCpiHandler) (sp : UInt64) (hLen : 3 ≤ ms.length)
    (hNd : ∀ j : Fin 3, b.nonDup (prefixIndex 3 hLen j) = true)
    {clock : SolanaM UInt64} {slot : UInt64} {w post : SvmState}
    {r : UInt64 × UInt64 × UInt64 × UInt64}
    (time : clock { b.sPreCpi hCpi with stackSp := sp } = .ok slot w)
    (hOk : demoSettleBranchEntry clock ACC_MEM_LO { b.sPreCpi hCpi with stackSp := sp } = .ok () post)
    (hRead : demoSettleBranch.read.eval (Query.inputs c ms sg ix pid (prefixIndex 3 hLen)) = .ok r)
    (hSolvent : ¬ r.1 < r.2.2.2) :
    match (demoSettleBranch.computeFalse r slot).eval with
    | .error _ => False
    | .ok cash' =>
      post.mem = (writeWordsN 2 (fun i => b.dataPtr (prefixIndex 3 hLen (demoSettleBranch.targets i)).val)
        (fun i => (demoSettleBranch.fieldsFalse i r slot cash').words) w).mem := by
  have hM := (demoSettleBranch.backward_ok_prefix demoSettleBranch_bounded b hCpi sp Err.invalidAccountData
    hLen hNd time hOk).on_false hRead (decide_eq_false hSolvent)
  cases hc : (demoSettleBranch.computeFalse r slot).eval with
  | error _ =>
    rw [hc] at hM
    exact hM
  | ok _ =>
    rw [hc] at hM
    exact hM

private def brPid    : Pubkey := ⟨10, 0, 0, 0⟩
private def portKey  : Pubkey := ⟨11, 0, 0, 0⟩
private def insKey   : Pubkey := ⟨12, 0, 0, 0⟩
private def keepKey  : Pubkey := ⟨13, 0, 0, 0⟩

private def mkSettleChain (cash insPool : UInt64) : Chain where
  accts := fun k =>
    if k = portKey then some { key := portKey, owner := brPid, lamports := 1000, data := mkRec24 PORT_MAGIC cash 0 }
    else if k = insKey then
      some { key := insKey, owner := brPid, lamports := 1000, data := mkRec24 INS_MAGIC insPool 2 }
    else if k = keepKey then some { key := keepKey, owner := systemProgId, lamports := 500, data := ByteArray.empty }
    else none
  slot := 55
  keysConsistent := by
    intro k a h
    by_cases h1 : k = portKey
    · subst h1
      simp only [↓reduceIte, Option.some.injEq] at h
      exact h ▸ rfl
    · by_cases h2 : k = insKey
      · subst h2
        simp only [h1, ↓reduceIte, Option.some.injEq] at h
        exact h ▸ rfl
      · by_cases h3 : k = keepKey
        · subst h3
          simp only [h1, h2, ↓reduceIte, Option.some.injEq] at h
          exact h ▸ rfl
        · simp [h1, h2, h3] at h
private def brMetas : List TxAccMeta :=
  [{ key := portKey, isWritable := true }, { key := insKey, isWritable := true },
   { key := keepKey, isWritable := false }]
private def bankruptChain : Chain := mkSettleChain 40 100
private def lowInsChain   : Chain := mkSettleChain 40 10
private def solventChain  : Chain := mkSettleChain 100 100
private def bankruptIx    : ByteArray := ByteArray.mk (u64ToLeBytes 70).toArray
private def solventIx     : ByteArray := ByteArray.mk (u64ToLeBytes 30).toArray
private theorem brLocalBankrupt : LocalTxSetup bankruptChain brMetas [keepKey] bankruptIx brPid :=
  ⟨fun m hm => by
    simp only [brMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    all_goals decide, by decide, by decide, by decide⟩
private theorem brLocalLowIns : LocalTxSetup lowInsChain brMetas [keepKey] bankruptIx brPid :=
  ⟨fun m hm => by
    simp only [brMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    all_goals decide, by decide, by decide, by decide⟩
private theorem brLocalSolvent : LocalTxSetup solventChain brMetas [keepKey] solventIx brPid :=
  ⟨fun m hm => by
    simp only [brMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    all_goals decide, by decide, by decide, by decide⟩

private def bankruptExp : Fin 2 → Contract.Words := vec2 [(8, 0), (16, 1)] [(8, 70), (16, 3)]
private def solventExp  : Fin 2 → Contract.Words := vec2 [(8, 70), (16, 0)] []

private theorem demoSettleBranch_exec_witness (ch : Chain) (ix : ByteArray)
    (hL : LocalTxSetup ch brMetas [keepKey] ix brPid) (fs : Fin 2 → Contract.Words)
    (hEv : demoSettleBranch.toUpdate.eval
      (Query.inputs ch brMetas [keepKey] ix brPid (prefixIndex 3 (by decide))) 55 = .ok fs) :
    let prog := demoSettleBranchEntry (constClock 55)
    let next := executeChainTxn ch brPid prog brMetas [keepKey] ix
    (∃ post, prog ACC_MEM_LO (serializeTx ch brMetas [keepKey] ix brPid) = .ok () post) ∧
    (next.accts portKey =
      if ((contractN 2 (vec2 portKey insKey) fs).apply ch.acctOrEmpty portKey).lamports == 0 then none
      else some ((contractN 2 (vec2 portKey insKey) fs).apply ch.acctOrEmpty portKey)) ∧
    (next.accts insKey =
      if ((contractN 2 (vec2 portKey insKey) fs).apply ch.acctOrEmpty insKey).lamports == 0 then none
      else some ((contractN 2 (vec2 portKey insKey) fs).apply ch.acctOrEmpty insKey)) ∧
    next.accts keepKey = ch.accts keepKey := by
  let prog := demoSettleBranchEntry (constClock 55)
  let P : StrictInput.Prefix 3 ch brMetas [keepKey] ix brPid := StrictInput.Prefix.ofLocal 3 hL
  have hVer := demoSettleBranch.verify_prefix demoSettleBranch_safe demoSettleBranch_bounded P
    Err.invalidAccountData STACK_MEM_HI 55 (by decide) (constClock_exec 55 _)
  have hVal : (demoSettleBranch.model
      (Query.inputs ch brMetas [keepKey] ix brPid (prefixIndex 3 (by decide))) 55).Validates
      (fun _ _ => False) ⟨brPid, brMetas, [keepKey]⟩ ch
      (prog ACC_MEM_LO (serializeTx ch brMetas [keepKey] ix brPid)) := hVer.valid
  have hEn := (demoSettleBranch.toUpdate.enabled demoSettleBranch_safe (prefixIndex 3 (by decide)) 55).mpr ⟨_, hEv⟩
  obtain ⟨post, hOk, _⟩ := hVal.success hEn
  have hOut := Contract.refines hVal
  have hSucc : Contract.succeeded (prog ACC_MEM_LO (serializeTx ch brMetas [keepKey] ix brPid)) = true := by
    rw [hOk]
    rfl
  have hKeys : (fun i => (Query.inputs ch brMetas [keepKey] ix brPid
      (prefixIndex 3 (by decide))).key (demoSettleBranch.toUpdate.targets i)) = vec2 portKey insKey := by
    funext i
    match i with | ⟨0, _⟩ | ⟨1, _⟩ => rfl
  have hP := congrFun hOut.2 portKey
  have hI := congrFun hOut.2 insKey
  simp only [hSucc, ↓reduceIte, Contract.commit, BranchHandlerN.model, BranchUpdateN.model, hEv,
    BranchUpdateN.contract, hKeys, show metaIsWritable brMetas portKey = true by decide] at hP
  simp only [hSucc, ↓reduceIte, Contract.commit, BranchHandlerN.model, BranchUpdateN.model, hEv,
    BranchUpdateN.contract, hKeys, show metaIsWritable brMetas insKey = true by decide] at hI
  exact ⟨⟨post, hOk⟩, hP, hI, outcome_readOnly_unchanged hOut (by decide)⟩

/-- **Bankrupt Branch Positive Witness**: `cash = 40 < loss = 70` zeroes portfolio cash, sets
    `bankruptFlag = 1`, deducts shortfall `30` from `insPool` (`100 → 70`), increments
    `badDebtCount` (`2 → 3`), and leaves `keepKey` untouched. -/
theorem demoSettleBranch_bankrupt_ok :
    let prog := demoSettleBranchEntry (constClock 55)
    let next := executeChainTxn bankruptChain brPid prog brMetas [keepKey] bankruptIx
    (∃ post, prog ACC_MEM_LO (serializeTx bankruptChain brMetas [keepKey] bankruptIx brPid) = .ok () post) ∧
    (∃ a, next.accts portKey = some a ∧ byteArrayReadU64 a.data 8 = 0 ∧ byteArrayReadU64 a.data 16 = 1) ∧
    (∃ b, next.accts insKey = some b ∧ byteArrayReadU64 b.data 8 = 70 ∧ byteArrayReadU64 b.data 16 = 3) ∧
    next.accts keepKey = bankruptChain.accts keepKey := by
  have hEval : demoSettleBranch.toUpdate.eval
      (Query.inputs bankruptChain brMetas [keepKey] bankruptIx brPid (prefixIndex 3 (by decide))) 55 =
      .ok bankruptExp := by
    have h1 : ∀ i : Fin 2,
        (match demoSettleBranch.toUpdate.eval
          (Query.inputs bankruptChain brMetas [keepKey] bankruptIx brPid (prefixIndex 3 (by decide))) 55 with
        | .ok fs => some (fs i) | .error _ => none) = some (bankruptExp i) := by
      intro i
      match i with
      | ⟨0, _⟩ => exact (by decide : (match demoSettleBranch.toUpdate.eval
          (Query.inputs bankruptChain brMetas [keepKey] bankruptIx brPid (prefixIndex 3 (by decide))) 55 with
        | .ok fs => some (fs 0) | .error _ => none) = some [(8, 0), (16, 1)])
      | ⟨1, _⟩ => exact (by decide : (match demoSettleBranch.toUpdate.eval
          (Query.inputs bankruptChain brMetas [keepKey] bankruptIx brPid (prefixIndex 3 (by decide))) 55 with
        | .ok fs => some (fs 1) | .error _ => none) = some [(8, 70), (16, 3)])
    cases hEv : demoSettleBranch.toUpdate.eval
        (Query.inputs bankruptChain brMetas [keepKey] bankruptIx brPid (prefixIndex 3 (by decide))) 55 with
    | error _ =>
      have h0 := h1 0
      rw [hEv] at h0
      cases h0
    | ok fs =>
      congr 1
      funext i
      have hi := h1 i
      rw [hEv] at hi
      exact Option.some.inj hi
  obtain ⟨hOk, hP, hI, hK⟩ :=
    demoSettleBranch_exec_witness bankruptChain bankruptIx brLocalBankrupt bankruptExp hEval
  refine ⟨hOk, ?_, ?_, hK⟩
  · have hV : (contractN 2 (vec2 portKey insKey) bankruptExp).apply bankruptChain.acctOrEmpty portKey =
        (Contract.words portKey [(8, 0), (16, 1)]).apply bankruptChain.acctOrEmpty portKey := by
      rw [show bankruptExp = vec2 [(8, 0), (16, 1)] [(8, 70), (16, 3)] from rfl, contractN2_rfl]
      simp only [Contract.apply]
      rw [Update2.words_other insKey portKey _ _ (by decide)]
    rw [hV] at hP
    have hB : bankruptChain.acctOrEmpty portKey =
        { key := portKey, owner := brPid, lamports := 1000, data := mkRec24 PORT_MAGIC 40 0 } := by
      simp [bankruptChain, mkSettleChain, Chain.acctOrEmpty]
    simp only [Contract.words, Contract.apply, hB] at hP
    exact ⟨_, hP, by decide, by decide⟩
  · have hV : (contractN 2 (vec2 portKey insKey) bankruptExp).apply bankruptChain.acctOrEmpty insKey =
        (Contract.words insKey [(8, 70), (16, 3)]).apply bankruptChain.acctOrEmpty insKey := by
      rw [show bankruptExp = vec2 [(8, 0), (16, 1)] [(8, 70), (16, 3)] from rfl, contractN2_rfl]
      simp only [Contract.apply]
      exact words_at insKey _ (Update2.words_other portKey insKey _ _ (by decide))
    rw [hV] at hI
    have hB : bankruptChain.acctOrEmpty insKey =
        { key := insKey, owner := brPid, lamports := 1000, data := mkRec24 INS_MAGIC 100 2 } := by
      simp [bankruptChain, mkSettleChain, Chain.acctOrEmpty, show insKey ≠ portKey by decide]
    simp only [Contract.words, Contract.apply, hB] at hI
    exact ⟨_, hI, by decide, by decide⟩

/-- **Solvent Branch Positive Witness**: `cash = 100 ≥ loss = 30` deducts portfolio cash
    (`100 → 70`), leaves insurance untouched (`insPool = 100`, `badDebtCount = 2`), and leaves
    `keepKey` untouched. -/
theorem demoSettleBranch_solvent_ok :
    let prog := demoSettleBranchEntry (constClock 55)
    let next := executeChainTxn solventChain brPid prog brMetas [keepKey] solventIx
    (∃ post, prog ACC_MEM_LO (serializeTx solventChain brMetas [keepKey] solventIx brPid) = .ok () post) ∧
    (∃ a, next.accts portKey = some a ∧ byteArrayReadU64 a.data 8 = 70 ∧ byteArrayReadU64 a.data 16 = 0) ∧
    (∃ b, next.accts insKey = some b ∧ byteArrayReadU64 b.data 8 = 100 ∧ byteArrayReadU64 b.data 16 = 2) ∧
    next.accts keepKey = solventChain.accts keepKey := by
  have hEval : demoSettleBranch.toUpdate.eval
      (Query.inputs solventChain brMetas [keepKey] solventIx brPid (prefixIndex 3 (by decide))) 55 =
      .ok solventExp := by
    have h1 : ∀ i : Fin 2,
        (match demoSettleBranch.toUpdate.eval
          (Query.inputs solventChain brMetas [keepKey] solventIx brPid (prefixIndex 3 (by decide))) 55 with
        | .ok fs => some (fs i) | .error _ => none) = some (solventExp i) := by
      intro i
      match i with
      | ⟨0, _⟩ => exact (by decide : (match demoSettleBranch.toUpdate.eval
          (Query.inputs solventChain brMetas [keepKey] solventIx brPid (prefixIndex 3 (by decide))) 55 with
        | .ok fs => some (fs 0) | .error _ => none) = some [(8, 70), (16, 0)])
      | ⟨1, _⟩ => exact (by decide : (match demoSettleBranch.toUpdate.eval
          (Query.inputs solventChain brMetas [keepKey] solventIx brPid (prefixIndex 3 (by decide))) 55 with
        | .ok fs => some (fs 1) | .error _ => none) = some [])
    cases hEv : demoSettleBranch.toUpdate.eval
        (Query.inputs solventChain brMetas [keepKey] solventIx brPid (prefixIndex 3 (by decide))) 55 with
    | error _ =>
      have h0 := h1 0
      rw [hEv] at h0
      cases h0
    | ok fs =>
      congr 1
      funext i
      have hi := h1 i
      rw [hEv] at hi
      exact Option.some.inj hi
  obtain ⟨hOk, hP, hI, hK⟩ :=
    demoSettleBranch_exec_witness solventChain solventIx brLocalSolvent solventExp hEval
  refine ⟨hOk, ?_, ?_, hK⟩
  · have hV : (contractN 2 (vec2 portKey insKey) solventExp).apply solventChain.acctOrEmpty portKey =
        (Contract.words portKey [(8, 70), (16, 0)]).apply solventChain.acctOrEmpty portKey := by
      rw [show solventExp = vec2 [(8, 70), (16, 0)] [] from rfl, contractN2_rfl]
      simp only [Contract.apply]
      rw [Update2.words_other insKey portKey _ _ (by decide)]
    rw [hV] at hP
    have hB : solventChain.acctOrEmpty portKey =
        { key := portKey, owner := brPid, lamports := 1000, data := mkRec24 PORT_MAGIC 100 0 } := by
      simp [solventChain, mkSettleChain, Chain.acctOrEmpty]
    simp only [Contract.words, Contract.apply, hB] at hP
    exact ⟨_, hP, by decide, by decide⟩
  · have hV : (contractN 2 (vec2 portKey insKey) solventExp).apply solventChain.acctOrEmpty insKey =
        solventChain.acctOrEmpty insKey := by
      rw [show solventExp = vec2 [(8, 70), (16, 0)] [] from rfl, contractN2_rfl]
      simp only [Contract.apply]
      rw [show Contract.words insKey [] = .require true from rfl]
      simp only [Contract.apply]
      exact Update2.words_other portKey insKey _ _ (by decide)
    rw [hV] at hI
    have hB : solventChain.acctOrEmpty insKey =
        { key := insKey, owner := brPid, lamports := 1000, data := mkRec24 INS_MAGIC 100 2 } := by
      simp [solventChain, mkSettleChain, Chain.acctOrEmpty, show insKey ≠ portKey by decide]
    simp only [hB] at hI
    exact ⟨_, hI, by decide, by decide⟩

/-- **Negative Reject Witness (Insufficient Insurance)**: bankrupt shortfall `30 > insPool = 10`
    rejects with `Err.arithmeticOverflow` and leaves chain state unchanged. -/
theorem demoSettleBranch_reject_low_ins :
    let prog := demoSettleBranchEntry (constClock 55)
    (∃ t, prog ACC_MEM_LO (serializeTx lowInsChain brMetas [keepKey] bankruptIx brPid) =
      .err Err.arithmeticOverflow t) ∧
    (executeChainTxn lowInsChain brPid prog brMetas [keepKey] bankruptIx).accts = lowInsChain.accts := by
  let prog := demoSettleBranchEntry (constClock 55)
  have hEval : demoSettleBranch.toUpdate.eval
      (Query.inputs lowInsChain brMetas [keepKey] bankruptIx brPid (prefixIndex 3 (by decide))) 55 =
      .error Err.arithmeticOverflow := eq_err_of_match (by decide)
  have hParse := parsePrefixStrict_valid_mem (s := serializeTx lowInsChain brMetas [keepKey] bankruptIx brPid)
    3 Err.invalidAccountData brLocalLowIns.slots (by decide) (fun _ => brLocalLowIns.nonDup _) rfl
  have hErr := demoSettleBranch.run_error demoSettleBranch_bounded
    (cur := Query.slotCursor brLocalLowIns.slots (prefixIndex 3 (by decide)))
    (x := Query.inputs lowInsChain brMetas [keepKey] bankruptIx brPid (prefixIndex 3 (by decide)))
    (s := serializeTx lowInsChain brMetas [keepKey] bankruptIx brPid)
    (w := serializeTx lowInsChain brMetas [keepKey] bankruptIx brPid)
    (clock := constClock 55) (slot := 55) brLocalLowIns.slots.ixSlice_len_toNat
    (fun hIx => Query.decodeSlots brLocalLowIns.slots (prefixIndex 3 (by decide))
      (fun _ => brLocalLowIns.nonDup _) (MemStackOr.refl _ _) hIx)
    rfl hEval
  obtain ⟨t, ht⟩ := hErr
  have hStep : prog ACC_MEM_LO (serializeTx lowInsChain brMetas [keepKey] bankruptIx brPid) =
      .err Err.arithmeticOverflow t := by
    change (parsePrefixStrict 3 ACC_MEM_LO Err.invalidAccountData >>= fun cur =>
      demoSettleBranch.run (constClock 55) cur)
      (serializeTx lowInsChain brMetas [keepKey] bankruptIx brPid) = _
    rw [CheckedDispatch.bind_ok hParse]
    exact ht
  refine ⟨⟨t, hStep⟩, ?_⟩
  dsimp only [executeChainTxn]
  dsimp only [prog] at hStep
  rw [hStep]

/-! ### 2. Fresh-vs-Existing Receipt Deposit (`condScalar` + `appendWrites` + `whenWrites`) -/

def RCPT_MAGIC : UInt64 := 0x5243505430303031
def rcptSpec : AccountSpec (Fin 2) := { writable := true, owner := .program, minSize := 32 }
def depSpec  : AccountSpec (Fin 2) := { signer := true }

def demoReceipt : VerifiedHandler (Fin 2) 8 (UInt64 × UInt64 × UInt64 × UInt64) (Bool × UInt64 × UInt64) where
  target   := 0
  specs    := [(0, rcptSpec), (1, depSpec)]
  distinct := [(0, 1)]
  read     := do
    let m0 ← Query.word 0 0
    let amt0 ← Query.word 0 8
    let cnt0 ← Query.word 0 24
    let dep ← Query.arg 0
    return (m0, amt0, cnt0, dep)
  compute  := fun r _slot =>
    let isFresh := r.1 == 0
    condScalar isFresh
      (Scalar.pure (true, r.2.2.2, 1))
      (do
        Scalar.require (r.1 == RCPT_MAGIC) Err.invalidAccountData
        let amt' ← Scalar.add r.2.1 r.2.2.2
        let cnt' ← Scalar.add r.2.2.1 1
        return (false, amt', cnt'))
  fields   := fun _ slot res =>
    appendWrites
      (whenWrites res.1 (Writes.put 0 RCPT_MAGIC (Writes.put 16 slot Writes.nil)))
      (Writes.put 8 res.2.1 (Writes.put 24 res.2.2 Writes.nil))
  event    := fun _ slot res =>
    condEvent res.1 ⟨16, 1, res.2.1, slot, 0⟩ ⟨16, 0, res.2.1, res.2.2, 0⟩

@[inline] def demoReceiptEntry (clock : SolanaM UInt64) (input : Ptr) : SolanaM Unit :=
  demoReceipt.entry clock Err.invalidAccountData input

theorem demoReceipt_bounded : demoReceipt.toUpdate.Bounded :=
  demoReceipt.bounded
    (fun p hp => by
      simp only [demoReceipt, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      all_goals decide)
    (fun x _ hSat _ => by
      have h0 : rcptSpec.Sat x 0 := hSat (0, rcptSpec) (by simp [demoReceipt])
      exact ⟨h0.fits (by decide) (by decide), fun _ _ =>
        ⟨h0.fits (by decide) (by decide), fun _ _ =>
          ⟨h0.fits (by decide) (by decide), fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩⟩⟩)

theorem demoReceipt_safe : demoReceipt.toUpdate.Safe :=
  demoReceipt.safe (specT := rcptSpec) (by simp [demoReceipt]) rfl rfl
    (fun _ _ _ res _ _ _ _ _ =>
      appendWrites_fits
        (whenWrites_fits fun _ f hf => by
          simp only [Writes.put, Writes.nil, List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl
          · dsimp only [rcptSpec]
            decide
          · dsimp only [rcptSpec]
            decide)
        (fun f hf => by
          simp only [Writes.put, Writes.nil, List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl
          · dsimp only [rcptSpec]
            decide
          · dsimp only [rcptSpec]
            decide))

private def rcptKey : Pubkey := ⟨20, 0, 0, 0⟩
private def depKey  : Pubkey := ⟨21, 0, 0, 0⟩
private def mkRcptChain (data : ByteArray) : Chain where
  accts := fun k =>
    if k = rcptKey then some { key := rcptKey, owner := brPid, lamports := 1000, data := data }
    else if k = depKey then some { key := depKey, owner := systemProgId, lamports := 500, data := ByteArray.empty }
    else none
  slot := 55
  keysConsistent := by
    intro k a h
    by_cases h1 : k = rcptKey
    · subst h1
      simp only [↓reduceIte, Option.some.injEq] at h
      exact h ▸ rfl
    · by_cases h2 : k = depKey
      · subst h2
        simp only [h1, ↓reduceIte, Option.some.injEq] at h
        exact h ▸ rfl
      · simp [h1, h2] at h
private def rcptMetas  : List TxAccMeta :=
  [{ key := rcptKey, isWritable := true }, { key := depKey, isWritable := false }]
private def freshChain : Chain := mkRcptChain (mkRec32 0 0 0 0)
private def existChain : Chain := mkRcptChain (mkRec32 RCPT_MAGIC 25 10 1)
private def rcptIx     : ByteArray := ByteArray.mk (u64ToLeBytes 25).toArray
private theorem rcptLocalFresh : LocalTxSetup freshChain rcptMetas [depKey] rcptIx brPid :=
  ⟨fun m hm => by
    simp only [rcptMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    all_goals decide, by decide, by decide, by decide⟩
private theorem rcptLocalExist : LocalTxSetup existChain rcptMetas [depKey] rcptIx brPid :=
  ⟨fun m hm => by
    simp only [rcptMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    all_goals decide, by decide, by decide, by decide⟩

private theorem demoReceipt_exec_witness (ch : Chain) (hL : LocalTxSetup ch rcptMetas [depKey] rcptIx brPid)
    (ws : Contract.Words)
    (hEv : demoReceipt.toUpdate.eval
      (Query.inputs ch rcptMetas [depKey] rcptIx brPid (prefixIndex 2 (by decide))) 55 = .ok ws) :
    let prog := demoReceiptEntry (constClock 55)
    let next := executeChainTxn ch brPid prog rcptMetas [depKey] rcptIx
    (∃ post, prog ACC_MEM_LO (serializeTx ch rcptMetas [depKey] rcptIx brPid) = .ok () post) ∧
    (next.accts rcptKey =
      if ((Contract.words rcptKey ws).apply ch.acctOrEmpty rcptKey).lamports == 0 then none
      else some ((Contract.words rcptKey ws).apply ch.acctOrEmpty rcptKey)) ∧
    next.accts depKey = ch.accts depKey := by
  let prog := demoReceiptEntry (constClock 55)
  let P : StrictInput.Prefix 2 ch rcptMetas [depKey] rcptIx brPid := StrictInput.Prefix.ofLocal 2 hL
  have hVer := demoReceipt.verify_prefix demoReceipt_safe demoReceipt_bounded P
    Err.invalidAccountData STACK_MEM_HI 55 (by decide) (constClock_exec 55 _)
  have hVal : (demoReceipt.model (Query.inputs ch rcptMetas [depKey] rcptIx brPid (prefixIndex 2 (by decide)))
      55).Validates (fun _ _ => False) ⟨brPid, rcptMetas, [depKey]⟩ ch
      (prog ACC_MEM_LO (serializeTx ch rcptMetas [depKey] rcptIx brPid)) := hVer.valid
  have hEn := (demoReceipt.toUpdate.enabled demoReceipt_safe (prefixIndex 2 (by decide)) 55).mpr ⟨ws, hEv⟩
  obtain ⟨post, hOk, _⟩ := hVal.success hEn
  have hOut := Contract.refines hVal
  have hSucc : Contract.succeeded (prog ACC_MEM_LO (serializeTx ch rcptMetas [depKey] rcptIx brPid)) = true := by
    rw [hOk]
    rfl
  have hA := congrFun hOut.2 rcptKey
  simp only [hSucc, ↓reduceIte, Contract.commit, VerifiedHandler.model, Query.Update.model, hEv,
    Query.Update.contract, show metaIsWritable rcptMetas rcptKey = true by decide] at hA
  exact ⟨⟨post, hOk⟩, hA, outcome_readOnly_unchanged hOut (by decide)⟩

/-- **Full Serialized + `commitTx` Witness (Fresh Receipt Init)**: writes `magic`, `initSlot = 55`,
    `amt = 25`, `cnt = 1`, and leaves `depKey` untouched. -/
theorem demoReceipt_fresh_ok :
    let prog := demoReceiptEntry (constClock 55)
    let next := executeChainTxn freshChain brPid prog rcptMetas [depKey] rcptIx
    (∃ post, prog ACC_MEM_LO (serializeTx freshChain rcptMetas [depKey] rcptIx brPid) = .ok () post) ∧
    (∃ a, next.accts rcptKey = some a ∧ byteArrayReadU64 a.data 0 = RCPT_MAGIC ∧
      byteArrayReadU64 a.data 8 = 25 ∧ byteArrayReadU64 a.data 16 = 55 ∧ byteArrayReadU64 a.data 24 = 1) ∧
    next.accts depKey = freshChain.accts depKey := by
  have hEv : demoReceipt.toUpdate.eval
      (Query.inputs freshChain rcptMetas [depKey] rcptIx brPid (prefixIndex 2 (by decide))) 55 =
      .ok [(0, RCPT_MAGIC), (16, 55), (8, 25), (24, 1)] := eq_ok_of_toOption_some (by decide)
  obtain ⟨hOk, hA, hDep⟩ := demoReceipt_exec_witness freshChain rcptLocalFresh _ hEv
  have hB : freshChain.acctOrEmpty rcptKey =
      { key := rcptKey, owner := brPid, lamports := 1000, data := mkRec32 0 0 0 0 } := by
    simp [freshChain, mkRcptChain, Chain.acctOrEmpty]
  simp only [Contract.words, Contract.apply, hB] at hA
  exact ⟨hOk, ⟨_, hA, by decide, by decide, by decide, by decide⟩, hDep⟩

/-- **Full Serialized + `commitTx` Witness (Existing Receipt Update)**: updates `amt = 50`, `cnt = 2`,
    PRESERVES original `initSlot = 10` and `magic = RCPT_MAGIC`, and leaves `depKey` untouched. -/
theorem demoReceipt_existing_ok :
    let prog := demoReceiptEntry (constClock 55)
    let next := executeChainTxn existChain brPid prog rcptMetas [depKey] rcptIx
    (∃ post, prog ACC_MEM_LO (serializeTx existChain rcptMetas [depKey] rcptIx brPid) = .ok () post) ∧
    (∃ a, next.accts rcptKey = some a ∧ byteArrayReadU64 a.data 0 = RCPT_MAGIC ∧
      byteArrayReadU64 a.data 8 = 50 ∧ byteArrayReadU64 a.data 16 = 10 ∧ byteArrayReadU64 a.data 24 = 2) ∧
    next.accts depKey = existChain.accts depKey := by
  have hEv : demoReceipt.toUpdate.eval
      (Query.inputs existChain rcptMetas [depKey] rcptIx brPid (prefixIndex 2 (by decide))) 55 =
      .ok [(8, 50), (24, 2)] := eq_ok_of_toOption_some (by decide)
  obtain ⟨hOk, hA, hDep⟩ := demoReceipt_exec_witness existChain rcptLocalExist _ hEv
  have hB : existChain.acctOrEmpty rcptKey =
      { key := rcptKey, owner := brPid, lamports := 1000, data := mkRec32 RCPT_MAGIC 25 10 1 } := by
    simp [existChain, mkRcptChain, Chain.acctOrEmpty]
  simp only [Contract.words, Contract.apply, hB] at hA
  exact ⟨hOk, ⟨_, hA, by decide, by decide, by decide, by decide⟩, hDep⟩

/-! ### 3. Zero-Heap `LeanSVM.Compiler.compileEntrypoint` Regression Gate -/

@[inline] def demoSettleBranchUnrolled (a0 a1 a2 : AccountView) (ix : ByteSlice) (pid : Ptr) :
    SolanaM Unit :=
  unroll_branch [demoSettleBranch, portSpec, insSpec, keeperSpec]
    (demoSettleBranch.run noClock (Query.Cursor.fixed (slot3 a0 a1 a2) ix pid))

@[inline] def demoReceiptUnrolled (a0 a1 : AccountView) (ix : ByteSlice) (pid : Ptr) :
    SolanaM Unit :=
  unroll_branch [demoReceipt, rcptSpec, depSpec]
    (demoReceipt.run noClock (Query.Cursor.fixed (slot2 a0 a1) ix pid))

theorem demoSettleBranch_unrolled_eq (a0 a1 a2 : AccountView) (ix : ByteSlice) (pid : Ptr) :
    demoSettleBranchUnrolled a0 a1 a2 ix pid =
      demoSettleBranch.run noClock (Query.Cursor.fixed (slot3 a0 a1 a2) ix pid) := rfl

theorem demoReceipt_unrolled_eq (a0 a1 : AccountView) (ix : ByteSlice) (pid : Ptr) :
    demoReceiptUnrolled a0 a1 ix pid =
      demoReceipt.run noClock (Query.Cursor.fixed (slot2 a0 a1) ix pid) := rfl

def demoSettleBranchCompiledEntry (input : Ptr) : SolanaM Unit := do
  let (a0, a1, a2, ix, pid) ← Input.parseStrict3 input Err.invalidAccountData
  demoSettleBranchUnrolled a0 a1 a2 ix pid

def demoReceiptCompiledEntry (input : Ptr) : SolanaM Unit := do
  let (a0, a1, ix, pid) ← Input.parseStrict2 input Err.invalidAccountData
  demoReceiptUnrolled a0 a1 ix pid

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← Lean.getEnv
  for nm in [``demoSettleBranchCompiledEntry, ``demoReceiptCompiledEntry] do
    match LeanSVM.Compiler.compileEntrypoint env nm with
    | .ok res =>
      if res.heapBytes != 0 then
        throwError "compileEntrypoint allocated {res.heapBytes} heap bytes for {nm}"
    | .error err => throwError "compileEntrypoint failed for {nm}: {err}"

end LeanSVM.Verify.DslBranchTest
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslBranch."
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslBranchTest."
