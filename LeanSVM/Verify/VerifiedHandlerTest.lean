import LeanSVM.Verify.VerifiedHandler

/-!
Live non-vacuity smoke example for `VerifiedHandler` & `VerifiedHandler2` (Layer 1):
- Defines a 2-account Solana deposit handler (`VerifiedHandler`, ~15 LOC) and a 3-account 2-writable-target
  transfer handler (`VerifiedHandler2`, ~20 LOC) using ONLY `AccountSpec` + `VerifiedHandler*`.
- Derives all Layer-1 theorems (`bounded`/`safe`, existential-free `backward_ok` for ANY `cpiHandler`,
  `protects`, and `verify_prefix` at arbitrary `c.slot`) in ~45 LOC.
- Proves concrete non-vacuity witnesses on real `LocalTxSetup` instances (at non-zero `c.slot = 42`):
  1-target deposit (`100 + 42 = 142`, authority untouched), 2-target transfer (`100 - 42 = 58`, `25 + 42 = 67`,
  authority untouched), AND 5 concrete rejection witnesses (missing signer, wrong owner, short data, wrong
  magic, and aliased prefix).
-/
namespace LeanSVM.Verify.VerifiedHandlerTest
open LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.VerifiedHandler

/-! ### 1. 2-Account Handler Definition (~15 LOC, Handler = Model) -/

def DEMO_MAGIC : UInt64 := 0x5641554C54303031

def vaultSpec : AccountSpec (Fin 2) where
  writable := true
  owner    := .program
  minSize  := 16
  magic    := some (0, DEMO_MAGIC)

def authSpec : AccountSpec (Fin 2) where
  signer := true

def demoDeposit : VerifiedHandler (Fin 2) 8 (UInt64 × UInt64) UInt64 where
  target   := 0
  specs    := [(0, vaultSpec), (1, authSpec)]
  distinct := [(0, 1)]
  read     := do
    let bal ← Query.word 0 8
    let amt ← Query.arg 0
    return (bal, amt)
  compute  := fun v _slot => Scalar.add v.1 v.2
  fields   := fun _ _ newBal => Writes.put 8 newBal Writes.nil
  event    := fun _ _ newBal => ⟨1, newBal, 0, 0, 0⟩

@[inline] def demoEntry (input : Ptr) : SolanaM Unit :=
  demoDeposit.entry noClock Err.invalidAccountData input

/-! ### 2. All 4 Layer-1 Extractors (~20 LOC) -/

theorem demoDeposit_bounded : demoDeposit.toUpdate.Bounded :=
  demoDeposit.bounded
    (fun p hp => by
      simp only [demoDeposit, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · decide
      · decide)
    (fun x _ hSat _ => by
      have hVault : vaultSpec.Sat x 0 := hSat (0, vaultSpec) (by simp [demoDeposit])
      exact ⟨hVault.fits (by decide) (by decide), fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩)

theorem demoDeposit_safe : demoDeposit.toUpdate.Safe :=
  demoDeposit.safe (specT := vaultSpec) (by simp [demoDeposit]) rfl rfl
    (fun _ _ _ _ _ _ _ _ _ f hf => by
      simp only [demoDeposit, Writes.put, Writes.nil, List.mem_cons, List.not_mem_nil, or_false] at hf
      rw [hf]
      dsimp only
      decide)

theorem demoDeposit_backward_ok {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (b : TxSlotBundle c ms sg ix pid ms.length)
    (hCpi : VerifyCpiHandler) (sp : UInt64) (hLen : 2 ≤ ms.length)
    (hNd : ∀ j : Fin 2, b.nonDup (prefixIndex 2 hLen j) = true) {post : SvmState}
    (hOk : demoEntry ACC_MEM_LO { b.sPreCpi hCpi with stackSp := sp } = .ok () post) :
    let idx := prefixIndex 2 hLen
    demoDeposit.PostSpec (Query.inputs c ms sg ix pid idx) 0
      { b.sPreCpi hCpi with stackSp := sp } post (b.dataPtr (idx 0).val) :=
  demoDeposit.backward_ok_prefix demoDeposit_bounded b hCpi sp Err.invalidAccountData hLen hNd rfl hOk

theorem demoDeposit_protects {c : Chain} {s : Scope} {pda : Pubkey → Pubkey → Prop}
    {ok : Bool} {result : Pubkey → Option ChainAcct} {owner : Pubkey}
    (x : Query.Inputs (Fin 2)) (slot : UInt64)
    (step : (demoDeposit.model x slot).Outcome pda s c ok result)
    (other : s.program ≠ owner)
    (live : ∀ k, metaIsWritable s.metas k = true → ∀ r, c.accts k = some r → r.lamports ≠ 0) :
    Contract.Protects owner c result :=
  demoDeposit.protects x slot step other live

theorem demoDeposit_verify {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey}
    (S : StrictInput.Prefix 2 c ms sg ix pid) (sp : UInt64) (hLen : 2 ≤ ms.length) :
    let idx := prefixIndex 2 hLen
    let x := Query.inputs c ms sg ix pid idx
    Verified (demoDeposit.model x 0) (fun _ _ => False) ⟨pid, ms, sg⟩ c
      { S.slots.sPre with stackSp := sp } (demoEntry ACC_MEM_LO)
      (TxCommitFrame.dirtyData S.slots [idx 0])
      (demoDeposit.toUpdate.Written x 0 (S.slots.dataPtr (idx 0)) S.slots.sPre) :=
  demoDeposit.verify_prefix demoDeposit_safe demoDeposit_bounded S Err.invalidAccountData sp 0 hLen (noClock_exec _)

/-! ### 3. Concrete Non-Vacuity Witnesses (Success + 5 Rejections on a Real `LocalTxSetup`) -/

private def demoPid : Pubkey := ⟨1, 0, 0, 0⟩
private def vaultKey : Pubkey := ⟨2, 0, 0, 0⟩
private def authKey : Pubkey := ⟨3, 0, 0, 0⟩

private def validVaultData : ByteArray :=
  ByteArray.mk #[0x31, 0x30, 0x30, 0x54, 0x4C, 0x55, 0x41, 0x56, 100, 0, 0, 0, 0, 0, 0, 0]

private def badMagicData : ByteArray :=
  ByteArray.mk #[0, 0, 0, 0, 0, 0, 0, 0, 100, 0, 0, 0, 0, 0, 0, 0]

private def shortVaultData : ByteArray :=
  ByteArray.mk #[0x31, 0x30, 0x30, 0x54, 0x4C, 0x55, 0x41, 0x56]

private def depositIx : ByteArray :=
  ByteArray.mk #[42, 0, 0, 0, 0, 0, 0, 0]

private def mkDemoChain (owner : Pubkey) (data : ByteArray) : Chain where
  accts := fun k =>
    if k = vaultKey then some { key := vaultKey, owner := owner, lamports := 1000, data := data }
    else if k = authKey then some { key := authKey, owner := systemProgId, lamports := 500, data := ByteArray.empty }
    else none
  slot := 42
  keysConsistent := by
    intro k a h
    by_cases h1 : k = vaultKey
    · subst h1
      simp at h
      cases h
      rfl
    · by_cases h2 : k = authKey
      · subst h2
        simp [h1] at h
        cases h
        rfl
      · simp [h1, h2] at h

private def demoMetas : List TxAccMeta :=
  [{ key := vaultKey, isWritable := true }, { key := authKey, isWritable := false }]

private theorem mkDemoSetup (owner : Pubkey) (data : ByteArray) (hSz : data.size ≤ MAX_PERMITTED_DATA_LENGTH)
    (sg : List Pubkey) :
    LocalTxSetup (mkDemoChain owner data) demoMetas sg depositIx demoPid := by
  refine ⟨?_, by decide, by decide, by decide⟩
  intro m hm
  simp only [demoMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · simpa [mkDemoChain, Chain.acctOrEmpty] using hSz
  · have hNe : authKey ≠ vaultKey := by decide
    simp [mkDemoChain, Chain.acctOrEmpty, hNe]

private theorem eq_ok_of_toOption {ε α : Type} {e : Except ε α} {a : α}
    (h : e.toOption = some a) : e = .ok a := by
  cases e with
  | error _ => cases h
  | ok _ =>
    cases h
    rfl

/-- **Positive Non-Vacuity Witness**: On the concrete `LocalTxSetup` (at non-zero `c.slot = 42`),
    `demoEntry` succeeds and commits `vaultKey` with balance `100 + 42 = 142` while keeping `authKey`
    untouched! -/
theorem demoDeposit_nonvacuous_ok :
    let c := mkDemoChain demoPid validVaultData
    let next := executeChainTxn c demoPid demoEntry demoMetas [authKey] depositIx
    (∃ post, demoEntry ACC_MEM_LO (serializeTx c demoMetas [authKey] depositIx demoPid) = .ok () post) ∧
    (∃ a, next.accts vaultKey = some a ∧ byteArrayReadU64 a.data 8 = 142) ∧
    next.accts authKey = c.accts authKey := by
  let c := mkDemoChain demoPid validVaultData
  let S : LocalTxSetup c demoMetas [authKey] depositIx demoPid :=
    mkDemoSetup demoPid validVaultData (by decide) [authKey]
  let P : StrictInput.Prefix 2 c demoMetas [authKey] depositIx demoPid := StrictInput.Prefix.ofLocal 2 S
  have hVer := demoDeposit_verify P STACK_MEM_HI (by decide)
  have hStEq : ({ P.slots.sPre with stackSp := STACK_MEM_HI } : SvmState) =
      serializeTx c demoMetas [authKey] depositIx demoPid := rfl
  have hVal : (demoDeposit.model (Query.inputs c demoMetas [authKey] depositIx demoPid
      (prefixIndex 2 (by decide))) 0).Validates (fun _ _ => False) ⟨demoPid, demoMetas, [authKey]⟩ c
      (demoEntry ACC_MEM_LO (serializeTx c demoMetas [authKey] depositIx demoPid)) :=
    hStEq ▸ hVer.valid
  have hEval : demoDeposit.toUpdate.eval
      (Query.inputs c demoMetas [authKey] depositIx demoPid (prefixIndex 2 (by decide))) 0 =
      .ok [(8, 142)] :=
    eq_ok_of_toOption (by decide)
  have hEn : (demoDeposit.model (Query.inputs c demoMetas [authKey] depositIx demoPid
      (prefixIndex 2 (by decide))) 0).Enabled (fun _ _ => False)
      ⟨demoPid, demoMetas, [authKey]⟩ c.acctOrEmpty :=
    (demoDeposit.toUpdate.enabled demoDeposit_safe (prefixIndex 2 (by decide)) 0).mpr ⟨[(8, 142)], hEval⟩
  obtain ⟨post, hOk, _⟩ := hVal.success hEn
  have hOut := Contract.refines hVal
  have hSucc : Contract.succeeded
      (demoEntry ACC_MEM_LO (serializeTx c demoMetas [authKey] depositIx demoPid)) = true := by
    rw [hOk]
    rfl
  refine ⟨⟨post, hOk⟩, ?_, ?_⟩
  · have hAcc := congrFun hOut.2 vaultKey
    simp only [hSucc, ↓reduceIte, Contract.commit, VerifiedHandler.model, Query.Update.model, hEval,
      Query.Update.contract, Contract.words, Contract.apply] at hAcc
    have hWrV : metaIsWritable demoMetas vaultKey = true := by decide
    have hV : c.acctOrEmpty vaultKey =
        { key := vaultKey, owner := demoPid, lamports := 1000, data := validVaultData } := by
      simp [c, mkDemoChain, Chain.acctOrEmpty]
    rw [hWrV, ite_eq_left rfl, hV] at hAcc
    refine ⟨_, hAcc, ?_⟩
    decide
  · exact outcome_readOnly_unchanged hOut (by decide)

/-- Helper: concrete rejection witness whenever any `AccountSpec` fails on `(owner, data, sg)`. -/
private theorem demoDeposit_rejects_of_bad_spec (owner : Pubkey) (data : ByteArray)
    (hSz : data.size ≤ MAX_PERMITTED_DATA_LENGTH) (sg : List Pubkey)
    (hBad : ¬ (vaultSpec.Sat (Query.inputs (mkDemoChain owner data) demoMetas sg depositIx demoPid
        (prefixIndex 2 (by decide))) 0 ∧
      authSpec.Sat (Query.inputs (mkDemoChain owner data) demoMetas sg depositIx demoPid
        (prefixIndex 2 (by decide))) 1))
    (hCpi : VerifyCpiHandler) :
    ∀ post, demoEntry ACC_MEM_LO
      (serializeTxWithCpi (mkDemoChain owner data) demoMetas sg depositIx demoPid hCpi) ≠ .ok () post := by
  intro post hOk
  let S := mkDemoSetup owner data hSz sg
  have hPost := demoDeposit_backward_ok S.slots hCpi STACK_MEM_HI (by decide) (fun _ => S.nonDup _) hOk
  exact hBad ⟨hPost.2.1 (0, vaultSpec) (by simp [demoDeposit]),
    hPost.2.1 (1, authSpec) (by simp [demoDeposit])⟩

/-- **Rejection Witness 1 (Missing Signer)**: Removing `authKey` from `signers` causes rejection
    for ANY `VerifyCpiHandler`! -/
theorem demoDeposit_rejects_missing_signer (hCpi : VerifyCpiHandler) :
    ∀ post, demoEntry ACC_MEM_LO
      (serializeTxWithCpi (mkDemoChain demoPid validVaultData) demoMetas [] depositIx demoPid hCpi) ≠ .ok () post :=
  demoDeposit_rejects_of_bad_spec demoPid validVaultData (by decide) [] (fun ⟨_, hAuth⟩ => by
    have hSg : decide (authKey ∈ ([] : List Pubkey)) = true := hAuth.signer rfl
    simp at hSg) hCpi

/-- **Rejection Witness 2 (Wrong Owner)**: Changing vault owner from `demoPid` to `authKey` rejects! -/
theorem demoDeposit_rejects_wrong_owner (hCpi : VerifyCpiHandler) :
    ∀ post, demoEntry ACC_MEM_LO
      (serializeTxWithCpi (mkDemoChain authKey validVaultData) demoMetas [authKey] depositIx demoPid hCpi) ≠
      .ok () post :=
  demoDeposit_rejects_of_bad_spec authKey validVaultData (by decide) [authKey] (fun ⟨hVault, _⟩ => by
    have hOwn : ((Query.inputs (mkDemoChain authKey validVaultData) demoMetas [authKey] depositIx demoPid
        (prefixIndex 2 (by decide))).acct 0).owner = demoPid := hVault.owner
    have hEq : authKey = demoPid := by
      simpa [Query.inputs, prefixIndex, demoMetas, mkDemoChain, Chain.acctOrEmpty] using hOwn
    exact absurd hEq (by decide)) hCpi

/-- **Rejection Witness 3 (Too-Small Account Data)**: 8-byte account (< 16) rejects! -/
theorem demoDeposit_rejects_short_data (hCpi : VerifyCpiHandler) :
    ∀ post, demoEntry ACC_MEM_LO
      (serializeTxWithCpi (mkDemoChain demoPid shortVaultData) demoMetas [authKey] depositIx demoPid hCpi) ≠
      .ok () post :=
  demoDeposit_rejects_of_bad_spec demoPid shortVaultData (by decide) [authKey] (fun ⟨hVault, _⟩ => by
    have hLe : (16 : Nat) ≤ shortVaultData.size := by
      simpa [vaultSpec, Query.inputs, prefixIndex, demoMetas, mkDemoChain, Chain.acctOrEmpty] using hVault.minSize_le
    exact absurd hLe (by decide)) hCpi

/-- **Rejection Witness 4 (Wrong Magic)**: Zeroed magic at offset 0 rejects! -/
theorem demoDeposit_rejects_wrong_magic (hCpi : VerifyCpiHandler) :
    ∀ post, demoEntry ACC_MEM_LO
      (serializeTxWithCpi (mkDemoChain demoPid badMagicData) demoMetas [authKey] depositIx demoPid hCpi) ≠
      .ok () post :=
  demoDeposit_rejects_of_bad_spec demoPid badMagicData (by decide) [authKey] (fun ⟨hVault, _⟩ => by
    have hMag : byteArrayReadU64 badMagicData 0 = DEMO_MAGIC := by
      simpa [Query.inputs, prefixIndex, demoMetas, mkDemoChain, Chain.acctOrEmpty] using
        hVault.magic 0 DEMO_MAGIC rfl
    exact absurd hMag (by decide)) hCpi

/-- **Rejection Witness 5 (Aliased Prefix)**: Passing `[vaultKey, vaultKey]` is rejected by
    `parsePrefixStrict_reject_alias` with `Err.invalidAccountData` preserving state! -/
theorem demoDeposit_rejects_aliased_prefix (hCpi : VerifyCpiHandler) :
    let c := mkDemoChain demoPid validVaultData
    let aliasMetas : List TxAccMeta :=
      [{ key := vaultKey, isWritable := true }, { key := vaultKey, isWritable := false }]
    let st := serializeTxWithCpi c aliasMetas [vaultKey] depositIx demoPid hCpi
    demoEntry ACC_MEM_LO st = .err Err.invalidAccountData st := by
  let c := mkDemoChain demoPid validVaultData
  let aliasMetas : List TxAccMeta :=
    [{ key := vaultKey, isWritable := true }, { key := vaultKey, isWritable := false }]
  have hB : AgaveTxBounds c aliasMetas [vaultKey] depositIx :=
    TxBuilderAuto.agaveTxBounds_of_slot_sizes (by decide) (by decide) (fun m hm => by
      simp only [aliasMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · decide
      · decide)
  have hv := serializeTxWithCpi_valid_input_of_bounds c aliasMetas [vaultKey] depositIx demoPid hCpi hB
  have hAlias : StrictInput.Aliased 2 aliasMetas := by
    unfold StrictInput.Aliased
    decide
  unfold demoEntry VerifiedHandler.entry
  exact StrictInput.bind_error (parsePrefixStrict_reject_alias 2 Err.invalidAccountData hv hAlias (by decide))

/-! ### 4. `VerifiedHandler2` 2-Writable-Target Positive Non-Vacuity Witness -/

def vault3Spec : AccountSpec (Fin 3) where
  writable := true
  owner    := .program
  minSize  := 16
  magic    := some (0, DEMO_MAGIC)

def auth3Spec : AccountSpec (Fin 3) where
  signer := true

def demoTransfer : VerifiedHandler2 (Fin 3) 8 (UInt64 × UInt64 × UInt64) (UInt64 × UInt64) where
  first    := 0
  second   := 1
  specs    := [(0, vault3Spec), (1, vault3Spec), (2, auth3Spec)]
  distinct := [(0, 1)]
  read     := do
    let fromBal ← Query.word 0 8
    let toBal ← Query.word 1 8
    let amt ← Query.arg 0
    return (fromBal, toBal, amt)
  compute  := fun v _slot => do
    let newFrom ← Scalar.sub v.1 v.2.2
    let newTo ← Scalar.add v.2.1 v.2.2
    return (newFrom, newTo)
  fields₁  := fun _ _ res => Writes.put 8 res.1 Writes.nil
  fields₂  := fun _ _ res => Writes.put 8 res.2 Writes.nil
  event    := fun _ _ res => ⟨2, res.1, res.2, 0, 0⟩

@[inline] def demoTransferEntry (input : Ptr) : SolanaM Unit :=
  demoTransfer.entry noClock Err.invalidAccountData input

theorem demoTransfer_bounded : demoTransfer.toUpdate2.Bounded :=
  demoTransfer.bounded
    (fun p hp => by
      simp only [demoTransfer, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      all_goals decide)
    (fun x _ hSat _ => by
      have hV0 : vault3Spec.Sat x 0 := hSat (0, vault3Spec) (by simp [demoTransfer])
      have hV1 : vault3Spec.Sat x 1 := hSat (1, vault3Spec) (by simp [demoTransfer])
      exact ⟨hV0.fits (by decide) (by decide), fun _ _ =>
        ⟨hV1.fits (by decide) (by decide), fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩⟩)

theorem demoTransfer_safe : demoTransfer.toUpdate2.Safe :=
  demoTransfer.safe (spec₁ := vault3Spec) (spec₂ := vault3Spec) (Or.inl (by simp [demoTransfer]))
    (by simp [demoTransfer]) rfl rfl (by simp [demoTransfer]) rfl rfl
    (fun _ _ _ _ _ _ _ _ _ => ⟨fun f hf => by
      simp only [demoTransfer, Writes.put, Writes.nil, List.mem_cons, List.not_mem_nil, or_false] at hf
      rw [hf]
      dsimp only
      decide,
    fun f hf => by
      simp only [demoTransfer, Writes.put, Writes.nil, List.mem_cons, List.not_mem_nil, or_false] at hf
      rw [hf]
      dsimp only
      decide⟩)

private def vault2Key : Pubkey := ⟨4, 0, 0, 0⟩

private def vault2Data : ByteArray :=
  ByteArray.mk #[0x31, 0x30, 0x30, 0x54, 0x4C, 0x55, 0x41, 0x56, 25, 0, 0, 0, 0, 0, 0, 0]

private def transferChain : Chain where
  accts := fun k =>
    if k = vaultKey then some { key := vaultKey, owner := demoPid, lamports := 1000, data := validVaultData }
    else if k = vault2Key then some { key := vault2Key, owner := demoPid, lamports := 1000, data := vault2Data }
    else if k = authKey then some { key := authKey, owner := systemProgId, lamports := 500, data := ByteArray.empty }
    else none
  slot := 42
  keysConsistent := by
    intro k a h
    by_cases h1 : k = vaultKey
    · subst h1
      simp at h
      cases h
      rfl
    · by_cases h2 : k = vault2Key
      · subst h2
        simp [h1] at h
        cases h
        rfl
      · by_cases h3 : k = authKey
        · subst h3
          simp [h1, h2] at h
          cases h
          rfl
        · simp [h1, h2, h3] at h

private def transferMetas : List TxAccMeta :=
  [{ key := vaultKey, isWritable := true },
   { key := vault2Key, isWritable := true },
   { key := authKey, isWritable := false }]

/-- **2-Target Positive Non-Vacuity Witness**: `demoTransferEntry` atomically updates BOTH writable
    vaults (`100 - 42 = 58` and `25 + 42 = 67`) at `c.slot = 42` while keeping `authKey` untouched! -/
theorem demoTransfer_nonvacuous_ok :
    let next := executeChainTxn transferChain demoPid demoTransferEntry transferMetas [authKey] depositIx
    (∃ post, demoTransferEntry ACC_MEM_LO
      (serializeTx transferChain transferMetas [authKey] depositIx demoPid) = .ok () post) ∧
    (∃ a, next.accts vaultKey = some a ∧ byteArrayReadU64 a.data 8 = 58) ∧
    (∃ b, next.accts vault2Key = some b ∧ byteArrayReadU64 b.data 8 = 67) ∧
    next.accts authKey = transferChain.accts authKey := by
  have hS : LocalTxSetup transferChain transferMetas [authKey] depositIx demoPid := by
    refine ⟨?_, by decide, by decide, by decide⟩
    intro m hm
    simp only [transferMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    all_goals decide
  let P : StrictInput.Prefix 3 transferChain transferMetas [authKey] depositIx demoPid :=
    StrictInput.Prefix.ofLocal 3 hS
  have hVer := demoTransfer.verify_prefix demoTransfer_safe demoTransfer_bounded P
    Err.invalidAccountData STACK_MEM_HI 0 (by decide) (noClock_exec _)
  have hStEq : ({ P.slots.sPre with stackSp := STACK_MEM_HI } : SvmState) =
      serializeTx transferChain transferMetas [authKey] depositIx demoPid := rfl
  have hVal : (demoTransfer.model (Query.inputs transferChain transferMetas [authKey] depositIx demoPid
      (prefixIndex 3 (by decide))) 0).Validates (fun _ _ => False) ⟨demoPid, transferMetas, [authKey]⟩
      transferChain (demoTransferEntry ACC_MEM_LO
        (serializeTx transferChain transferMetas [authKey] depositIx demoPid)) :=
    hStEq ▸ hVer.valid
  have hEval : demoTransfer.toUpdate2.eval
      (Query.inputs transferChain transferMetas [authKey] depositIx demoPid (prefixIndex 3 (by decide))) 0 =
      .ok ([(8, 58)], [(8, 67)]) :=
    eq_ok_of_toOption (by decide)
  have hEn : (demoTransfer.model (Query.inputs transferChain transferMetas [authKey] depositIx demoPid
      (prefixIndex 3 (by decide))) 0).Enabled (fun _ _ => False)
      ⟨demoPid, transferMetas, [authKey]⟩ transferChain.acctOrEmpty :=
    (demoTransfer.toUpdate2.enabled demoTransfer_safe (prefixIndex 3 (by decide)) 0).mpr ⟨_, hEval⟩
  obtain ⟨post, hOk, _⟩ := hVal.success hEn
  have hOut := Contract.refines hVal
  have hSucc : Contract.succeeded
      (demoTransferEntry ACC_MEM_LO
        (serializeTx transferChain transferMetas [authKey] depositIx demoPid)) = true := by
    rw [hOk]
    rfl
  have hK0 : (Query.inputs transferChain transferMetas [authKey] depositIx demoPid
      (prefixIndex 3 (by decide))).key demoTransfer.toUpdate2.first = vaultKey := rfl
  have hK1 : (Query.inputs transferChain transferMetas [authKey] depositIx demoPid
      (prefixIndex 3 (by decide))).key demoTransfer.toUpdate2.second = vault2Key := rfl
  refine ⟨⟨post, hOk⟩, ?_, ?_, outcome_readOnly_unchanged hOut (by decide)⟩
  · have hAcc := congrFun hOut.2 vaultKey
    simp only [hSucc, ↓reduceIte, Contract.commit, VerifiedHandler2.model, Query.Update2.model, hEval,
      Query.Update2.contract, Contract.apply, hK0, hK1] at hAcc
    have hNe : vaultKey ≠ vault2Key := by decide
    have hWr : metaIsWritable transferMetas vaultKey = true := by decide
    rw [hWr, ite_eq_left rfl, Query.Update2.words_other vault2Key vaultKey [(8, 67)] _ hNe] at hAcc
    have hV : transferChain.acctOrEmpty vaultKey =
        { key := vaultKey, owner := demoPid, lamports := 1000, data := validVaultData } := by
      simp [transferChain, Chain.acctOrEmpty]
    simp only [Contract.words, Contract.apply, hV] at hAcc
    refine ⟨_, hAcc, ?_⟩
    decide
  · have hAcc := congrFun hOut.2 vault2Key
    simp only [hSucc, ↓reduceIte, Contract.commit, VerifiedHandler2.model, Query.Update2.model, hEval,
      Query.Update2.contract, Contract.apply, hK0, hK1] at hAcc
    have hNe : vault2Key ≠ vaultKey := by decide
    have hWr : metaIsWritable transferMetas vault2Key = true := by decide
    rw [hWr, ite_eq_left rfl] at hAcc
    have hV : transferChain.acctOrEmpty vault2Key =
        { key := vault2Key, owner := demoPid, lamports := 1000, data := vault2Data } := by
      simp [transferChain, Chain.acctOrEmpty, hNe]
    simp only [Contract.words, Contract.apply, hV] at hAcc
    refine ⟨_, hAcc, ?_⟩
    decide

end LeanSVM.Verify.VerifiedHandlerTest
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.VerifiedHandlerTest."
