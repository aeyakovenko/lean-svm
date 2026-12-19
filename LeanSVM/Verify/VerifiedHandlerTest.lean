import LeanSVM.Verify.VerifiedHandler

/-!
Live non-vacuity smoke example for `VerifiedHandler` (Layer 1):
- Defines a 2-account Solana deposit handler using ONLY `AccountSpec` + `VerifiedHandler` (~15 LOC).
- Derives ALL 4 Layer-1 theorems (`bounded`/`safe`, existential-free `backward_ok` for ANY `cpiHandler`,
  `frame_protects`, and `forward` `verify_prefix`/`Outcome`) in ~20 LOC.
- Proves a concrete non-vacuity witness on a real `LocalTxSetup` (balance `100 + 42 = 142`, authority
  untouched) AND 5 concrete rejection witnesses (missing signer, wrong owner, short data, wrong magic,
  and aliased prefix).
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
    (S : StrictInput.Prefix 2 c ms sg ix pid) (sp : UInt64) (hLen : 2 ≤ ms.length)
    (hSlot : c.slot = 0) :
    let idx := prefixIndex 2 hLen
    let x := Query.inputs c ms sg ix pid idx
    Verified (demoDeposit.model x 0) (fun _ _ => False) ⟨pid, ms, sg⟩ c
      { S.slots.sPre with stackSp := sp } (demoEntry ACC_MEM_LO)
      (TxCommitFrame.dirtyData S.slots [idx 0])
      (demoDeposit.toUpdate.Written x 0 (S.slots.dataPtr (idx 0)) S.slots.sPre) := by
  have hTime : TxForward.TxExecState (fun _ => False) noClock { S.slots.sPre with stackSp := sp } c.slot
      { S.slots.sPre with stackSp := sp } := by
    rw [hSlot]
    exact noClock_exec _
  simpa only [hSlot, demoEntry, demoDeposit] using demoDeposit.verify_prefix demoDeposit_safe demoDeposit_bounded S
    Err.invalidAccountData sp hLen hTime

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
  slot := 0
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

private theorem demo_validVault_magic : byteArrayReadU64 validVaultData 0 = DEMO_MAGIC := by decide
private theorem demo_validVault_bal : byteArrayReadU64 validVaultData 8 = 100 := by decide
private theorem demo_depositIx_amt : byteArrayReadU64 depositIx 0 = 42 := by decide

/-- **Positive Non-Vacuity Witness**: On the concrete `LocalTxSetup`, `demoEntry` succeeds and
    commits `vaultKey` with balance `100 + 42 = 142` while keeping `authKey` untouched! -/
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
  have hVer := demoDeposit_verify P STACK_MEM_HI (by decide) rfl
  have hStEq : ({ P.slots.sPre with stackSp := STACK_MEM_HI } : SvmState) =
      serializeTx c demoMetas [authKey] depositIx demoPid := rfl
  have hVal : (demoDeposit.model (Query.inputs c demoMetas [authKey] depositIx demoPid
      (prefixIndex 2 (by decide))) 0).Validates (fun _ _ => False) ⟨demoPid, demoMetas, [authKey]⟩ c
      (demoEntry ACC_MEM_LO (serializeTx c demoMetas [authKey] depositIx demoPid)) :=
    hStEq ▸ hVer.valid
  have hEval : demoDeposit.toUpdate.eval
      (Query.inputs c demoMetas [authKey] depositIx demoPid (prefixIndex 2 (by decide))) 0 =
      .ok [(8, 142)] := by
    rw [Query.Update.eval_ok]
    refine ⟨by decide, (100, 42), ?_, 142, ?_, rfl⟩
    · change (guardedRead demoDeposit.specs demoDeposit.errAlias demoDeposit.distinct demoDeposit.read).eval
        (Query.inputs c demoMetas [authKey] depositIx demoPid (prefixIndex 2 (by decide))) = .ok (100, 42)
      rw [guardedRead_eval_ok_iff]
      refine ⟨?_, ?_, ?_⟩
      · intro p hp
        simp only [demoDeposit, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro _
            decide
          · intro h
            cases h
          · change (c.acctOrEmpty vaultKey).owner = demoPid
            simp [c, mkDemoChain, Chain.acctOrEmpty]
          · intro _
            decide
          · intro off exp hEq
            cases hEq
            simpa [c, mkDemoChain, Chain.acctOrEmpty, Query.inputs, prefixIndex, demoMetas] using demo_validVault_magic
          · intro _ _ h
            cases h
        · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro h
            cases h
          · intro _
            decide
          · trivial
          · intro h
            exact absurd h (by decide)
          · intro _ _ h
            cases h
          · intro _ _ h
            cases h
      · intro p hp
        simp only [demoDeposit, List.mem_cons, List.not_mem_nil, or_false] at hp
        subst hp
        decide
      · simp only [demoDeposit, query_bind, query_pure, Query.word, Query.arg,
          Except.ok.injEq, exists_eq_left', Prod.mk.injEq]
        refine ⟨?_, ?_⟩
        · simpa [c, mkDemoChain, Chain.acctOrEmpty, Query.inputs, prefixIndex, demoMetas] using demo_validVault_bal
        · simpa [Query.inputs] using demo_depositIx_amt
    · change (Scalar.add 100 42).eval = .ok 142
      simp only [Scalar.add]
      rw [ite_eq_left (by decide)]
      rfl
  have hEn : (demoDeposit.model (Query.inputs c demoMetas [authKey] depositIx demoPid
      (prefixIndex 2 (by decide))) 0).Enabled (fun _ _ => False)
      ⟨demoPid, demoMetas, [authKey]⟩ c.acctOrEmpty :=
    (demoDeposit.toUpdate.enabled demoDeposit_safe (prefixIndex 2 (by decide))).mpr ⟨[(8, 142)], hEval⟩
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
  · exact demoDeposit.readOnly_unchanged _ 0 hOut (by decide)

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

end LeanSVM.Verify.VerifiedHandlerTest
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.VerifiedHandlerTest."
