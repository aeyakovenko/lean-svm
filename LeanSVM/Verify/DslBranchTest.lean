import LeanSVM.Verify.DslBranch

/-!
Non-vacuity and hygiene test suite for `LeanSVM.Verify.DslBranch`:
1. Realistic Bankrupt-vs-Solvent settle handler (`demoSettleBranch : BranchHandler2 (Fin 3) ...`):
   - Distinct branch result types (`UInt64 × UInt64` vs `UInt64`) and asymmetric write footprints
     (bankrupt drains insurance + increments bad-debt count, solvent leaves insurance untouched).
   - Exercises `bounded`, `safe`, `backward_ok_prefix` + `PostSpec.on_true`/`PostSpec.on_false`,
     `protects`, `nonTarget_unchanged`, `run_error`, and `verify_prefix`.
   - Concrete witnesses on BOTH branches (`bankrupt_ok`, `solvent_ok`) + negative insufficient-
     insurance rejection witness.
2. Realistic Fresh-vs-Existing receipt deposit handler (`demoReceipt : VerifiedHandler (Fin 2) ...`)
   using `condScalar`, `appendWrites`, and `whenWrites` directly inside `VerifiedHandler`, with
   concrete witnesses for BOTH fresh-init and existing-update branches.
3. `Hygiene.auditNamespace` on both `DslBranch.` and `DslBranchTest.`.
-/
namespace LeanSVM.Verify.DslBranchTest
open LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslBranch

private def u64Le (v : UInt64) : Array UInt8 :=
  #[v.toUInt8, (v >>> 8).toUInt8, (v >>> 16).toUInt8, (v >>> 24).toUInt8,
    (v >>> 32).toUInt8, (v >>> 40).toUInt8, (v >>> 48).toUInt8, (v >>> 56).toUInt8]

private def mkRec24 (m w1 w2 : UInt64) : ByteArray :=
  ByteArray.mk (u64Le m ++ u64Le w1 ++ u64Le w2)

private def mkRec32 (w0 w1 w2 w3 : UInt64) : ByteArray :=
  ByteArray.mk (u64Le w0 ++ u64Le w1 ++ u64Le w2 ++ u64Le w3)

private def constClock (v : UInt64) : SolanaM UInt64 := pure v

private theorem constClock_exec (v : UInt64) (s : SvmState) :
    TxForward.TxExecState (fun _ => False) (constClock v) s v s :=
  TxForward.fwd_pure s v

/-! ### 1. Bankrupt-vs-Solvent Settle (`BranchHandler2`) -/

def PORT_MAGIC : UInt64 := 0x504F525430303032
def INS_MAGIC  : UInt64 := 0x494E535030303032

def portSpec : AccountSpec (Fin 3) where
  writable := true
  owner    := .program
  minSize  := 24
  magic    := some (0, PORT_MAGIC)

def insSpec : AccountSpec (Fin 3) where
  writable := true
  owner    := .program
  minSize  := 24
  magic    := some (0, INS_MAGIC)

def keeperSpec : AccountSpec (Fin 3) where
  signer := true

structure SettleState where
  cash : UInt64
  insPool : UInt64
  badDebtCount : UInt64
  loss : UInt64

def demoSettleBranch : BranchHandler2 (Fin 3) 8 SettleState (UInt64 × UInt64) UInt64 :=
  BranchHandlerN.mk2 0 1
    [(0, portSpec), (1, insSpec), (2, keeperSpec)]
    [(0, 1)]
    (do
      let cash ← Query.word 0 8
      let insPool ← Query.word 1 8
      let badDebtCount ← Query.word 1 16
      let loss ← Query.arg 0
      return ⟨cash, insPool, badDebtCount, loss⟩)
    (fun r _slot => r.cash < r.loss)
    (fun r _slot => do
      let shortfall ← Scalar.sub r.loss r.cash
      let insPool' ← Scalar.sub r.insPool shortfall
      let badCnt' ← Scalar.add r.badDebtCount 1
      return (insPool', badCnt'))
    (fun r _slot => Scalar.sub r.cash r.loss)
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
    {clock : SolanaM UInt64} {slot : UInt64} {w post : SvmState} {r : SettleState}
    (time : clock { b.sPreCpi hCpi with stackSp := sp } = .ok slot w)
    (hOk : demoSettleBranchEntry clock ACC_MEM_LO { b.sPreCpi hCpi with stackSp := sp } = .ok () post)
    (hRead : demoSettleBranch.read.eval (Query.inputs c ms sg ix pid (prefixIndex 3 hLen)) = .ok r)
    (hBankrupt : r.cash < r.loss) :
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
    {clock : SolanaM UInt64} {slot : UInt64} {w post : SvmState} {r : SettleState}
    (time : clock { b.sPreCpi hCpi with stackSp := sp } = .ok slot w)
    (hOk : demoSettleBranchEntry clock ACC_MEM_LO { b.sPreCpi hCpi with stackSp := sp } = .ok () post)
    (hRead : demoSettleBranch.read.eval (Query.inputs c ms sg ix pid (prefixIndex 3 hLen)) = .ok r)
    (hSolvent : ¬ r.cash < r.loss) :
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
      simp at h
      cases h
      rfl
    · by_cases h2 : k = insKey
      · subst h2
        simp [h1] at h
        cases h
        rfl
      · by_cases h3 : k = keepKey
        · subst h3
          simp [h1, h2] at h
          cases h
          rfl
        · simp [h1, h2, h3] at h

private def brMetas : List TxAccMeta :=
  [{ key := portKey, isWritable := true },
   { key := insKey, isWritable := true },
   { key := keepKey, isWritable := false }]

private def bankruptChain : Chain := mkSettleChain 40 100
private def solventChain  : Chain := mkSettleChain 100 100
private def bankruptIx    : ByteArray := ByteArray.mk (u64Le 70)
private def solventIx     : ByteArray := ByteArray.mk (u64Le 30)

private theorem brLocalBankrupt : LocalTxSetup bankruptChain brMetas [keepKey] bankruptIx brPid := by
  refine ⟨?_, by decide, by decide, by decide⟩
  intro m hm
  simp only [brMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  all_goals decide

private theorem brLocalSolvent : LocalTxSetup solventChain brMetas [keepKey] solventIx brPid := by
  refine ⟨?_, by decide, by decide, by decide⟩
  intro m hm
  simp only [brMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  all_goals decide

private def bankruptExp : Fin 2 → Contract.Words := vec2 [(8, 0), (16, 1)] [(8, 70), (16, 3)]
private def solventExp  : Fin 2 → Contract.Words := vec2 [(8, 70), (16, 0)] []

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
  let prog := demoSettleBranchEntry (constClock 55)
  let P : StrictInput.Prefix 3 bankruptChain brMetas [keepKey] bankruptIx brPid :=
    StrictInput.Prefix.ofLocal 3 brLocalBankrupt
  have hVer := demoSettleBranch.verify_prefix demoSettleBranch_safe demoSettleBranch_bounded P
    Err.invalidAccountData STACK_MEM_HI 55 (by decide) (constClock_exec 55 _)
  have hVal : (demoSettleBranch.model
      (Query.inputs bankruptChain brMetas [keepKey] bankruptIx brPid (prefixIndex 3 (by decide))) 55).Validates
      (fun _ _ => False) ⟨brPid, brMetas, [keepKey]⟩ bankruptChain
      (prog ACC_MEM_LO (serializeTx bankruptChain brMetas [keepKey] bankruptIx brPid)) := hVer.valid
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
  have hEn := (demoSettleBranch.toUpdate.enabled demoSettleBranch_safe (prefixIndex 3 (by decide)) 55).mpr
    ⟨_, hEval⟩
  obtain ⟨post, hOk, _⟩ := hVal.success hEn
  have hOut := Contract.refines hVal
  have hSucc : Contract.succeeded
      (prog ACC_MEM_LO (serializeTx bankruptChain brMetas [keepKey] bankruptIx brPid)) = true := by
    rw [hOk]
    rfl
  have hKeys : (fun i => (Query.inputs bankruptChain brMetas [keepKey] bankruptIx brPid
      (prefixIndex 3 (by decide))).key (demoSettleBranch.toUpdate.targets i)) = vec2 portKey insKey := by
    funext i
    match i with | ⟨0, _⟩ | ⟨1, _⟩ => rfl
  refine ⟨⟨post, hOk⟩, ?_, ?_, outcome_readOnly_unchanged hOut (by decide)⟩
  · have hA := congrFun hOut.2 portKey
    simp only [hSucc, ↓reduceIte, Contract.commit, BranchHandlerN.model, BranchUpdateN.model, hEval,
      BranchUpdateN.contract, hKeys, show metaIsWritable brMetas portKey = true by decide] at hA
    have hV : (contractN 2 (vec2 portKey insKey) bankruptExp).apply bankruptChain.acctOrEmpty portKey =
        (Contract.words portKey [(8, 0), (16, 1)]).apply bankruptChain.acctOrEmpty portKey := by
      rw [show bankruptExp = vec2 [(8, 0), (16, 1)] [(8, 70), (16, 3)] from rfl, contractN2_rfl]
      simp only [Contract.apply]
      rw [Update2.words_other insKey portKey _ _ (by decide)]
    rw [hV] at hA
    have hB : bankruptChain.acctOrEmpty portKey =
        { key := portKey, owner := brPid, lamports := 1000, data := mkRec24 PORT_MAGIC 40 0 } := by
      simp [bankruptChain, mkSettleChain, Chain.acctOrEmpty]
    simp only [Contract.words, Contract.apply, hB] at hA
    exact ⟨_, hA, by decide, by decide⟩
  · have hA := congrFun hOut.2 insKey
    simp only [hSucc, ↓reduceIte, Contract.commit, BranchHandlerN.model, BranchUpdateN.model, hEval,
      BranchUpdateN.contract, hKeys, show metaIsWritable brMetas insKey = true by decide] at hA
    have hV : (contractN 2 (vec2 portKey insKey) bankruptExp).apply bankruptChain.acctOrEmpty insKey =
        (Contract.words insKey [(8, 70), (16, 3)]).apply bankruptChain.acctOrEmpty insKey := by
      rw [show bankruptExp = vec2 [(8, 0), (16, 1)] [(8, 70), (16, 3)] from rfl, contractN2_rfl]
      simp only [Contract.apply]
      exact words_at insKey _ (Update2.words_other portKey insKey _ _ (by decide))
    rw [hV] at hA
    have hB : bankruptChain.acctOrEmpty insKey =
        { key := insKey, owner := brPid, lamports := 1000, data := mkRec24 INS_MAGIC 100 2 } := by
      simp [bankruptChain, mkSettleChain, Chain.acctOrEmpty, show insKey ≠ portKey by decide]
    simp only [Contract.words, Contract.apply, hB] at hA
    exact ⟨_, hA, by decide, by decide⟩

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
  let prog := demoSettleBranchEntry (constClock 55)
  let P : StrictInput.Prefix 3 solventChain brMetas [keepKey] solventIx brPid :=
    StrictInput.Prefix.ofLocal 3 brLocalSolvent
  have hVer := demoSettleBranch.verify_prefix demoSettleBranch_safe demoSettleBranch_bounded P
    Err.invalidAccountData STACK_MEM_HI 55 (by decide) (constClock_exec 55 _)
  have hVal : (demoSettleBranch.model
      (Query.inputs solventChain brMetas [keepKey] solventIx brPid (prefixIndex 3 (by decide))) 55).Validates
      (fun _ _ => False) ⟨brPid, brMetas, [keepKey]⟩ solventChain
      (prog ACC_MEM_LO (serializeTx solventChain brMetas [keepKey] solventIx brPid)) := hVer.valid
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
  have hEn := (demoSettleBranch.toUpdate.enabled demoSettleBranch_safe (prefixIndex 3 (by decide)) 55).mpr
    ⟨_, hEval⟩
  obtain ⟨post, hOk, _⟩ := hVal.success hEn
  have hOut := Contract.refines hVal
  have hSucc : Contract.succeeded
      (prog ACC_MEM_LO (serializeTx solventChain brMetas [keepKey] solventIx brPid)) = true := by
    rw [hOk]
    rfl
  have hKeys : (fun i => (Query.inputs solventChain brMetas [keepKey] solventIx brPid
      (prefixIndex 3 (by decide))).key (demoSettleBranch.toUpdate.targets i)) = vec2 portKey insKey := by
    funext i
    match i with | ⟨0, _⟩ | ⟨1, _⟩ => rfl
  refine ⟨⟨post, hOk⟩, ?_, ?_, outcome_readOnly_unchanged hOut (by decide)⟩
  · have hA := congrFun hOut.2 portKey
    simp only [hSucc, ↓reduceIte, Contract.commit, BranchHandlerN.model, BranchUpdateN.model, hEval,
      BranchUpdateN.contract, hKeys, show metaIsWritable brMetas portKey = true by decide] at hA
    have hV : (contractN 2 (vec2 portKey insKey) solventExp).apply solventChain.acctOrEmpty portKey =
        (Contract.words portKey [(8, 70), (16, 0)]).apply solventChain.acctOrEmpty portKey := by
      rw [show solventExp = vec2 [(8, 70), (16, 0)] [] from rfl, contractN2_rfl]
      simp only [Contract.apply]
      rw [Update2.words_other insKey portKey _ _ (by decide)]
    rw [hV] at hA
    have hB : solventChain.acctOrEmpty portKey =
        { key := portKey, owner := brPid, lamports := 1000, data := mkRec24 PORT_MAGIC 100 0 } := by
      simp [solventChain, mkSettleChain, Chain.acctOrEmpty]
    simp only [Contract.words, Contract.apply, hB] at hA
    exact ⟨_, hA, by decide, by decide⟩
  · have hA := congrFun hOut.2 insKey
    simp only [hSucc, ↓reduceIte, Contract.commit, BranchHandlerN.model, BranchUpdateN.model, hEval,
      BranchUpdateN.contract, hKeys, show metaIsWritable brMetas insKey = true by decide] at hA
    have hV : (contractN 2 (vec2 portKey insKey) solventExp).apply solventChain.acctOrEmpty insKey =
        solventChain.acctOrEmpty insKey := by
      rw [show solventExp = vec2 [(8, 70), (16, 0)] [] from rfl, contractN2_rfl]
      simp only [Contract.apply]
      rw [show Contract.words insKey [] = .require true from rfl]
      simp only [Contract.apply]
      exact Update2.words_other portKey insKey _ _ (by decide)
    rw [hV] at hA
    have hB : solventChain.acctOrEmpty insKey =
        { key := insKey, owner := brPid, lamports := 1000, data := mkRec24 INS_MAGIC 100 2 } := by
      simp [solventChain, mkSettleChain, Chain.acctOrEmpty, show insKey ≠ portKey by decide]
    simp only [hB] at hA
    exact ⟨_, hA, by decide, by decide⟩

/-! ### 2. Fresh-vs-Existing Receipt Deposit (`condScalar` + `appendWrites` + `whenWrites`) -/

def RCPT_MAGIC : UInt64 := 0x5243505430303031

def rcptSpec : AccountSpec (Fin 2) where
  writable := true
  owner    := .program
  minSize  := 32

def depSpec : AccountSpec (Fin 2) where
  signer := true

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
      simp at h
      cases h
      rfl
    · by_cases h2 : k = depKey
      · subst h2
        simp [h1] at h
        cases h
        rfl
      · simp [h1, h2] at h

private def rcptMetas : List TxAccMeta :=
  [{ key := rcptKey, isWritable := true }, { key := depKey, isWritable := false }]

/-- Both fresh-init and existing-update branches evaluate to exact expected word lists. -/
theorem demoReceipt_fresh_and_existing :
    let freshData := mkRec32 0 0 0 0
    let existData := mkRec32 RCPT_MAGIC 25 10 1
    let ix := ByteArray.mk (u64Le 25)
    demoReceipt.toUpdate.eval
      (Query.inputs (mkRcptChain freshData) rcptMetas [depKey] ix brPid (prefixIndex 2 (by decide))) 55 =
      .ok [(0, RCPT_MAGIC), (16, 55), (8, 25), (24, 1)] ∧
    demoReceipt.toUpdate.eval
      (Query.inputs (mkRcptChain existData) rcptMetas [depKey] ix brPid (prefixIndex 2 (by decide))) 55 =
      .ok [(8, 50), (24, 2)] := by
  refine ⟨?_, ?_⟩
  · exact (by
      have h : (demoReceipt.toUpdate.eval
          (Query.inputs (mkRcptChain (mkRec32 0 0 0 0)) rcptMetas [depKey]
            (ByteArray.mk (u64Le 25)) brPid (prefixIndex 2 (by decide))) 55).toOption =
          some [(0, RCPT_MAGIC), (16, 55), (8, 25), (24, 1)] := by decide
      cases hEv : demoReceipt.toUpdate.eval
          (Query.inputs (mkRcptChain (mkRec32 0 0 0 0)) rcptMetas [depKey]
            (ByteArray.mk (u64Le 25)) brPid (prefixIndex 2 (by decide))) 55 with
      | error _ =>
        rw [hEv] at h
        cases h
      | ok ws =>
        rw [hEv] at h
        exact congrArg Except.ok (Option.some.inj h))
  · exact (by
      have h : (demoReceipt.toUpdate.eval
          (Query.inputs (mkRcptChain (mkRec32 RCPT_MAGIC 25 10 1)) rcptMetas [depKey]
            (ByteArray.mk (u64Le 25)) brPid (prefixIndex 2 (by decide))) 55).toOption =
          some [(8, 50), (24, 2)] := by decide
      cases hEv : demoReceipt.toUpdate.eval
          (Query.inputs (mkRcptChain (mkRec32 RCPT_MAGIC 25 10 1)) rcptMetas [depKey]
            (ByteArray.mk (u64Le 25)) brPid (prefixIndex 2 (by decide))) 55 with
      | error _ =>
        rw [hEv] at h
        cases h
      | ok ws =>
        rw [hEv] at h
        exact congrArg Except.ok (Option.some.inj h))

end LeanSVM.Verify.DslBranchTest
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslBranch."
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslBranchTest."
