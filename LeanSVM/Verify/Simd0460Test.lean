import LeanSVM.Verify.Simd0460Bridge
import LeanSVM.Svm.WitnessKit
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.Simd0460Test

Distinguishing witnesses and `VerifiedHandler` / `VerifiedHandlerEv` bridge tests for
Agave SIMD-0460 strict `data_len` read bounds (`percolator-lean#235`):

1. **Concrete distinguishing handlers:**
   - `unguardedReadHandler`: reads `u64` at byte offset `8` without checking `dataLen >= 16`.
   - `guardedReadHandler`: checks `dataLen >= 16` (`Err.accountDataTooSmall`) before reading offset `8`.
2. **Distinguishing theorems on a concrete 8-byte serialized account (`serializeTx`):**
   - `unguardedReadHandler_faults_on_8byte`: faults with `.err .accessViolation` AND `¬ StrictDataReadSafe`.
   - `unguardedReadQuery_not_bounded_on_8byte`: `¬ unguardedReadQuery.toQuery.bounded x`.
   - `guardedReadHandler_rejects_cleanly_on_8byte`: cleanly returns `.err (.programError Err.accountDataTooSmall)`
     and satisfies `StrictDataReadSafe`.
   - `guardedReadHandler_succeeds_on_16byte`: returns `.ok 42` on a 16-byte account and satisfies `StrictDataReadSafe`.
   - `guardedReadHandler_safe_all_sizes`: universally `StrictDataReadSafe` for ANY chain and account size.
3. **Grow-on-store contrast (`MAX_PERMITTED_DATA_INCREASE = 10240`):**
   - Writable program-owned 8-byte account grows on store at offset `8` and reads back `0xCAFEBABE`.
   - Read-only and foreign-owned 8-byte accounts fault with `.err .accessViolation` on store at offset `8`.
4. **`VerifiedHandler` and `VerifiedHandlerEv` SIMD-0460 bridge witnesses:**
   - Both `sampleHandler : VerifiedHandler` and `sampleEvHandler : VerifiedHandlerEv` (enforcing `minSize := 16`)
     automatically satisfy `StrictDataReadSafe` (via `StrictQuery.runGuarded_strictDataReadSafe` +
     `StrictDecodes.ofTxSlotBundle`) AND `GrowthReserveIndependent` (verified on concrete growth-reserve
     poisoning `poisonSlotGrowthReserve`, contrasted with an unguarded `SolanaM` reader whose output
     changes from `0` to `0xAAAAAAAAAAAAAAAA` when bytes `[8, 16)` are poisoned with `0xAA`).
-/

set_option autoImplicit false

namespace LeanSVM.Verify.Simd0460Test

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslEvent
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.Simd0460
open LeanSVM.Svm.WitnessKit

/-! ### 1. Concrete Handlers (`unguardedReadHandler` vs `guardedReadHandler`) -/

/-- Unguarded strict handler: reads `u64` at byte offset `8` without checking `dataLen >= 16`. -/
def unguardedReadQuery : StrictQuery (Fin 1) 0 UInt64 :=
  StrictQuery.word 0 8

def unguardedReadHandler (p : Query.Cursor (Fin 1)) : StrictM UInt64 :=
  unguardedReadQuery.strictRun p

/-- Guarded strict handler: checks `dataLen >= 16` (`Err.accountDataTooSmall`) before reading offset `8`. -/
def guardedReadQuery : StrictQuery (Fin 1) 0 UInt64 := do
  let sz ← StrictQuery.size 0
  StrictQuery.check (sz >= 16) Err.accountDataTooSmall
  StrictQuery.word 0 8

def guardedReadHandler (p : Query.Cursor (Fin 1)) : StrictM UInt64 :=
  guardedReadQuery.strictRun p

/-- Raw `SolanaM` unguarded reader used to contrast growth-reserve dependence against `VerifiedHandler`. -/
def unguardedRawReader (p : Query.Cursor (Fin 1)) : SolanaM UInt64 :=
  loadU64 (AccountView.dataPtr (p.slot 0)) 8

/-! ### 2. Concrete Serialized Transaction Fixtures (8-byte short vs 16-byte full) -/

def testProgId : Pubkey := ⟨0x1111, 0x2222, 0x3333, 0x4444⟩
def foreignProgId : Pubkey := ⟨0x9999, 0x8888, 0x7777, 0x6666⟩
def testAccKey : Pubkey := ⟨0xAAAA, 0xBBBB, 0xCCCC, 0xDDDD⟩

def shortData8 : ByteArray := mkZeroBytes 8
def fullData16 : ByteArray := patchU64 (mkZeroBytes 16) 8 42

def mkAcct (owner : Pubkey) (data : ByteArray) : ChainAcct :=
  { key := testAccKey, owner := owner, lamports := 1_000_000, data := data, executable := false }

def mkSingleChain (owner : Pubkey) (data : ByteArray) : Chain :=
  mkChain [(testAccKey, mkAcct owner data)]

def writableMetas : List TxAccMeta :=
  [{ key := testAccKey, isWritable := true }]

def readOnlyMetas : List TxAccMeta :=
  [{ key := testAccKey, isWritable := false }]

def shortChain : Chain := mkSingleChain testProgId shortData8
def fullChain : Chain := mkSingleChain testProgId fullData16
def foreignChain : Chain := mkSingleChain foreignProgId shortData8

private theorem shortData8_size : shortData8.size = 8 := by decide
private theorem fullData16_size : fullData16.size = 16 := by decide

private theorem fullData16_read8 : byteArrayReadU64 fullData16 8 = 42 := by decide

private theorem singleChain_acctOrEmpty (owner : Pubkey) (data : ByteArray) :
    (mkSingleChain owner data).acctOrEmpty testAccKey = mkAcct owner data := by
  unfold Chain.acctOrEmpty mkSingleChain
  rw [mkChain_lookup]
  simp [mkAcct]

private def mkSingleBundle (owner : Pubkey) (data : ByteArray) (metas : List TxAccMeta)
    (hMeta : metas = [{ key := testAccKey, isWritable := true }] ∨
      metas = [{ key := testAccKey, isWritable := false }])
    (hSmall : data.size ≤ 1024) :
    TxSlotBundle (mkSingleChain owner data) metas [] ByteArray.empty testProgId metas.length where
  hB := by
    have hLookup : (mkSingleChain owner data).acctOrEmpty testAccKey = mkAcct owner data :=
      singleChain_acctOrEmpty owner data
    have hBoundAux (w : Bool) :
        AgaveTxBounds (mkSingleChain owner data) [{ key := testAccKey, isWritable := w }] [] ByteArray.empty := by
      refine ⟨by simp, ?_, ?_⟩
      · intro m hm
        simp only [List.mem_singleton] at hm
        subst hm
        rw [hLookup]
        change data.size + 10343 < 2 ^ 64
        omega
      · have hTot : totalAccsBytes (txAccSpecs (mkSingleChain owner data)
            [{ key := testAccKey, isWritable := w }] []) ≤ data.size + ABI.accStrideRoundAdd.toNat := by
          unfold totalAccsBytes txAccSpecs txAccSpecsAux findKeyIdx
          simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, hLookup]
          have hNW : (UInt64.ofNat data.size).toNat + ABI.accStrideRoundAdd.toNat < 2 ^ 64 := by
            rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
            change data.size + 10343 < 2 ^ 64
            omega
          have hBd := accStride_bounds (UInt64.ofNat data.size) hNW
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hBd
          exact hBd.2
        have hLo : ACC_MEM_LO.toNat = 0x400000000 := rfl
        have hEmp : ByteArray.empty.size = 0 := rfl
        have hAdd : ABI.accStrideRoundAdd.toNat = 10343 := rfl
        omega
    rcases hMeta with rfl | rfl
    · exact hBoundAux true
    · exact hBoundAux false
  hLen := Nat.le_refl _
  nonDup := fun _ => true
  hNonDup := by
    intro i _
    rcases hMeta with rfl | rfl
    · simp [txAccSpecs, txAccSpecsAux, findKeyIdx]
    · simp [txAccSpecs, txAccSpecsAux, findKeyIdx]

def shortBundle : TxSlotBundle shortChain writableMetas [] ByteArray.empty testProgId 1 :=
  mkSingleBundle testProgId shortData8 writableMetas (Or.inl rfl) (by
    rw [shortData8_size]
    decide)

def fullBundle : TxSlotBundle fullChain writableMetas [] ByteArray.empty testProgId 1 :=
  mkSingleBundle testProgId fullData16 writableMetas (Or.inl rfl) (by
    rw [fullData16_size]
    decide)

private abbrev id1 : Fin 1 → Fin writableMetas.length := id

def shortCursor : Query.Cursor (Fin 1) := Query.slotCursor shortBundle id1
def fullCursor : Query.Cursor (Fin 1) := Query.slotCursor fullBundle id1

/-! ### 3. Main Distinguishing Theorems (`percolator-lean#235`) -/

/-- **Distinguishing Theorem 1a (Unguarded Faults on 8-Byte Account)**:
    Under Agave SIMD-0460 direct mapping, reading a `u64` at byte offset `8` on an 8-byte
    serialized account faults with `StrictError.accessViolation` (NOT `.ok 0`) and violates
    `StrictDataReadSafe`! -/
theorem unguardedReadHandler_faults_on_8byte :
    let st := StrictState.ofSerializeTx shortChain writableMetas [] ByteArray.empty testProgId 0
    runStrictDataReads (unguardedReadHandler shortCursor)
      shortChain writableMetas [] ByteArray.empty testProgId 0 = .err .accessViolation st ∧
    ¬ StrictDataReadSafe (unguardedReadHandler shortCursor) st := by
  let st := StrictState.ofSerializeTx shortChain writableMetas [] ByteArray.empty testProgId 0
  let base := AccountView.dataPtr (shortCursor.slot 0)
  let reg := AccountRegion.initial (mkAcct testProgId shortData8) testProgId true 0
  have hLookup := singleChain_acctOrEmpty testProgId shortData8
  have hMem : (base, reg) ∈ st.regions := by
    have hBaseEq : base = AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs shortChain writableMetas []) 0) := rfl
    have hRegEq : reg = AccountRegion.initial (shortChain.acctOrEmpty testAccKey) testProgId
        (metaIsWritable writableMetas testAccKey) 0 := by
      simp [reg, shortChain, hLookup, writableMetas, metaIsWritable]
    rw [hBaseEq, hRegEq]
    unfold st StrictState.ofSerializeTx StrictState.regionsOfTx
    simp [writableMetas, txAccSpecs, txAccSpecsAux, findKeyIdx]
  have hNoWrap : base.toNat + (8 : UInt64).toNat < 2 ^ 64 := by
    have hFi := slotFacts shortBundle (by decide : 0 < 1) rfl
    have h88 : ABI.accDataOffset.toNat = 88 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have hFit := hFi.fits
    have hNW88 : (shortBundle.slotPtr 0).toNat + ABI.accDataOffset.toNat < 2 ^ 64 := by
      rw [h88]
      omega
    have hBase : base.toNat = (shortBundle.slotPtr 0).toNat + 88 := by
      change (shortBundle.slotPtr 0 + ABI.accDataOffset).toNat = _
      rw [u64_add_toNat_noWrap hNW88, h88]
    omega
  have hInRes : (8 : UInt64).toNat < reg.reserved := by
    change 8 < shortData8.size + ABI.maxPermittedDataIncrease.toNat
    rw [shortData8_size]
    decide
  have hPast : reg.mapped < (8 : UInt64).toNat + 8 := by
    change shortData8.size < 8 + 8
    rw [shortData8_size]
    decide
  have hFault : runStrictDataReads (unguardedReadHandler shortCursor)
      shortChain writableMetas [] ByteArray.empty testProgId 0 = .err .accessViolation st := by
    dsimp only [runStrictDataReads, unguardedReadHandler, unguardedReadQuery, StrictQuery.word]
    exact loadU64_accessViolation_of_past_end hMem hNoWrap hInRes hPast
  exact ⟨hFault, not_strictDataReadSafe_of_accessViolation hFault⟩

/-- **Distinguishing Theorem 1b (Declarative `Query.bounded` Rejects Unguarded Read)**:
    On the 8-byte account, `unguardedReadQuery` fails `Query.bounded`. -/
theorem unguardedReadQuery_not_bounded_on_8byte :
    ¬ unguardedReadQuery.toQuery.bounded
        (Query.inputs shortChain writableMetas [] ByteArray.empty testProgId id1) := by
  apply Query.word_past_end
  change (shortChain.acctOrEmpty testAccKey).data.size < (8 : UInt64).toNat + 8
  rw [show shortChain = mkSingleChain testProgId shortData8 from rfl,
    singleChain_acctOrEmpty, mkAcct, shortData8_size]
  decide

/-- **Universal `guardedReadQuery.bounded`**: `guardedReadQuery` is unconditionally bounded on
    EVERY `Query.Inputs`, regardless of account size. -/
theorem guardedReadQuery_bounded (x : Query.Inputs (Fin 1)) :
    guardedReadQuery.toQuery.bounded x := by
  refine ⟨trivial, fun sz hSz => ⟨trivial, fun _ hChk => ?_⟩⟩
  have hSz' : sz = UInt64.ofNat (x.acct 0).data.size := by
    simpa [StrictQuery.size, Query.size] using hSz.symm
  subst hSz'
  cases hGe : decide (UInt64.ofNat (x.acct 0).data.size ≥ 16) with
  | false =>
    change (if decide (UInt64.ofNat (x.acct 0).data.size ≥ 16) = true then Except.ok ()
      else Except.error Err.accountDataTooSmall) = Except.ok () at hChk
    rw [hGe] at hChk
    cases hChk
  | true =>
    have hLe : (16 : UInt64).toNat ≤ (UInt64.ofNat (x.acct 0).data.size).toNat :=
      UInt64.le_iff_toNat_le.mp (decide_eq_true_eq.mp hGe)
    change Query.Fits x 0 8 8
    unfold Query.Fits AccountRegion.fits
    change (8 : UInt64).toNat + 8 ≤ _
    have h16 : (16 : UInt64).toNat = 16 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    omega

/-- **Distinguishing Theorem 2a (Guarded Cleanly Rejects on 8-Byte Account, Never Faults)**:
    On the exact same 8-byte serialized account, `guardedReadHandler` returns
    `.err (.programError Err.accountDataTooSmall)` and satisfies `StrictDataReadSafe`! -/
theorem guardedReadHandler_rejects_cleanly_on_8byte :
    let st := StrictState.ofSerializeTx shortChain writableMetas [] ByteArray.empty testProgId 0
    runStrictDataReads (guardedReadHandler shortCursor)
      shortChain writableMetas [] ByteArray.empty testProgId 0 =
        .err (.programError Err.accountDataTooSmall) st ∧
    StrictDataReadSafe (guardedReadHandler shortCursor) st := by
  let st := StrictState.ofSerializeTx shortChain writableMetas [] ByteArray.empty testProgId 0
  have hDec := StrictDecodes.ofTxSlotBundle shortBundle id1 (fun _ => rfl) (Nat.zero_le _) 0
  have hRun := guardedReadQuery.strictValid hDec (guardedReadQuery_bounded _)
  have hEv : guardedReadQuery.toQuery.eval
      (Query.inputs shortChain writableMetas [] ByteArray.empty testProgId id1) =
      .error Err.accountDataTooSmall := by
    have hSz : (shortChain.acctOrEmpty testAccKey).data.size = 8 := by
      rw [show shortChain = mkSingleChain testProgId shortData8 from rfl,
        singleChain_acctOrEmpty, mkAcct, shortData8_size]
    simp only [guardedReadQuery, StrictQuery.size, StrictQuery.check, StrictQuery.word,
      Bind.bind, StrictQuery.bind, Query.bind, Query.size, Query.check, Query.inputs,
      id1, id_eq, Fin.val_zero, writableMetas, List.getElem_cons_zero, hSz, Except.bind]
    have hF : decide (UInt64.ofNat 8 ≥ 16) = false := by decide
    rw [hF]
    rfl
  rw [hEv] at hRun
  exact ⟨hRun, strictDataReadSafe_of_programError hRun⟩

/-- **Distinguishing Theorem 2b (Guarded Succeeds on 16-Byte Account)**:
    On a 16-byte account storing `42` at offset `8`, `guardedReadHandler` returns `.ok 42`
    and satisfies `StrictDataReadSafe`! -/
theorem guardedReadHandler_succeeds_on_16byte :
    let st := StrictState.ofSerializeTx fullChain writableMetas [] ByteArray.empty testProgId 0
    runStrictDataReads (guardedReadHandler fullCursor)
      fullChain writableMetas [] ByteArray.empty testProgId 0 = .ok 42 st ∧
    StrictDataReadSafe (guardedReadHandler fullCursor) st := by
  let st := StrictState.ofSerializeTx fullChain writableMetas [] ByteArray.empty testProgId 0
  have hDec := StrictDecodes.ofTxSlotBundle fullBundle id1 (fun _ => rfl) (Nat.zero_le _) 0
  have hRun := guardedReadQuery.strictValid hDec (guardedReadQuery_bounded _)
  have hEv : guardedReadQuery.toQuery.eval
      (Query.inputs fullChain writableMetas [] ByteArray.empty testProgId id1) = .ok 42 := by
    have hAcct : fullChain.acctOrEmpty testAccKey = mkAcct testProgId fullData16 :=
      singleChain_acctOrEmpty testProgId fullData16
    simp only [guardedReadQuery, StrictQuery.size, StrictQuery.check, StrictQuery.word,
      Bind.bind, StrictQuery.bind, Query.bind, Query.size, Query.check, Query.word, Query.inputs,
      id1, id_eq, Fin.val_zero, writableMetas, List.getElem_cons_zero, hAcct, mkAcct, fullData16_size,
      Except.bind]
    have hT : decide (UInt64.ofNat 16 ≥ 16) = true := by decide
    rw [hT]
    change Except.ok (byteArrayReadU64 fullData16 8) = Except.ok 42
    rw [fullData16_read8]
  rw [hEv] at hRun
  exact ⟨hRun, strictDataReadSafe_of_ok hRun⟩

/-- **Universal Theorem (Guarded Handler Never Faults on ANY Account Size)**:
    For EVERY chain `c`, metadata `ms`, signers `sg`, instruction `ix`, program `pid`, and
    non-duplicate slot `idx`, `guardedReadHandler` satisfies `StrictDataReadSafe`. -/
theorem guardedReadHandler_safe_all_sizes {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c ms sg ix pid ms.length) (idx : Fin 1 → Fin ms.length)
    (hFull : ∀ j, b.nonDup (idx j) = true) (delta : Int := 0) :
    StrictDataReadSafe (guardedReadHandler (Query.slotCursor b idx))
      (StrictState.ofSerializeTx c ms sg ix pid delta) :=
  guardedReadQuery.strictDataReadSafe_of_bounded
    (StrictDecodes.ofTxSlotBundle b idx hFull (Nat.zero_le _) delta)
    (guardedReadQuery_bounded _)

/-! ### 4. Grow-on-Store Preservation (`MAX_PERMITTED_DATA_INCREASE = 10240`) -/

/-- Writable program-owned 8-byte account: storing `0xCAFEBABE` at offset `8` inside the 10 KiB
    growth reserve succeeds, grows `mapped`, and makes offset `8` immediately readable! -/
theorem grow_on_store_writable_owned_ok :
    let reg := AccountRegion.initial (mkAcct testProgId shortData8) testProgId true 0
    ∃ reg' : AccountRegion,
      let base : Ptr := ACC_MEM_LO + 96
      let s := serializeTx shortChain writableMetas [] ByteArray.empty testProgId
      let st : StrictState := ⟨s, [(base, reg)], 0⟩
      let st' : StrictState := ⟨s.writeU64 (base + 8) 0xCAFEBABE, [(base, reg')], reg'.delta⟩
      reg.store 8 8 = some reg' ∧
      StrictM.storeU64 base 8 0xCAFEBABE st = .ok () st' ∧
      StrictM.loadU64 base 8 st' = .ok 0xCAFEBABE st' := by
  let reg := AccountRegion.initial (mkAcct testProgId shortData8) testProgId true 0
  have hStore : reg.store 8 8 =
      some { reg with mapped := reg.limit, delta := reg.delta + Int.ofNat (reg.limit - reg.mapped) } := by
    unfold AccountRegion.store
    have hW : reg.writable = true := by decide
    have hNotFit : ¬ AccountRegion.fits reg.mapped 8 8 := by
      change ¬ (8 + 8 ≤ shortData8.size)
      rw [shortData8_size]
      decide
    have hFitLim : AccountRegion.fits reg.limit 8 8 := by
      unfold AccountRegion.fits AccountRegion.limit
      change 8 + 8 ≤ min (shortData8.size + ABI.maxPermittedDataIncrease.toNat)
        (min MAX_ACCOUNT_DATA_LEN.toNat (shortData8.size + (Int.ofNat MAX_TX_DATA_ALLOC.toNat - 0).toNat))
      rw [shortData8_size]
      decide
    simp [hW, hNotFit, hFitLim]
  refine ⟨_, hStore, storeU64_grows_single_region (by decide) ?_ hStore⟩
  change 8 < shortData8.size + ABI.maxPermittedDataIncrease.toNat
  rw [shortData8_size]
  decide

/-- Read-only 8-byte account faults with `.accessViolation` on store into the growth reserve. -/
theorem grow_on_store_readOnly_faults :
    let reg := AccountRegion.initial (mkAcct testProgId shortData8) testProgId false 0
    let base : Ptr := ACC_MEM_LO + 96
    let st : StrictState := ⟨serializeTx shortChain readOnlyMetas [] ByteArray.empty testProgId, [(base, reg)], 0⟩
    StrictM.storeU64 base 8 0xCAFEBABE st = .err .accessViolation st := by
  apply storeU64_accessViolation_of_not_writable (by decide)
  · change 8 < shortData8.size + ABI.maxPermittedDataIncrease.toNat
    rw [shortData8_size]
    decide
  · decide

/-- Foreign-owned 8-byte writable account faults with `.accessViolation` on store into the growth reserve. -/
theorem grow_on_store_foreign_faults :
    let reg := AccountRegion.initial (mkAcct foreignProgId shortData8) testProgId true 0
    let base : Ptr := ACC_MEM_LO + 96
    let st : StrictState := ⟨serializeTx foreignChain writableMetas [] ByteArray.empty testProgId, [(base, reg)], 0⟩
    StrictM.storeU64 base 8 0xCAFEBABE st = .err .accessViolation st := by
  apply storeU64_accessViolation_of_not_writable (by decide)
  · change 8 < shortData8.size + ABI.maxPermittedDataIncrease.toNat
    rw [shortData8_size]
    decide
  · decide

/-- **Shared Transaction-Wide Resize Budget (2-Account Witness)**:
    Starting with exactly `10240` bytes remaining in the 20 MiB transaction resize budget
    (`d0 := MAX_TX_DATA_ALLOC - 10240`), two disjoint 8-byte writable owned accounts A and B
    share `StrictState.txDelta`:
    1. Storing `0xCAFEBABE` at offset `8` of account A grows A by `10240` bytes and exhausts the
       shared tx budget (`st'.txDelta = MAX_TX_DATA_ALLOC`),
    2. Immediately storing `0xDEADBEEF` at offset `8` of account B on `st'` faults with
       `StrictError.accessViolation` (even though B alone would have succeeded before A grew)! -/
theorem shared_txDelta_exhaustion_faults_second_account :
    let d0 : Int := Int.ofNat MAX_TX_DATA_ALLOC.toNat - 10240
    let regA := AccountRegion.initial (mkAcct testProgId shortData8) testProgId true d0
    let regB := AccountRegion.initial (mkAcct testProgId shortData8) testProgId true d0
    let baseA : Ptr := ACC_MEM_LO + 96
    let baseB : Ptr := ACC_MEM_LO + 20000
    let s := serializeTx shortChain writableMetas [] ByteArray.empty testProgId
    let regA' : AccountRegion := { regA with mapped := regA.limit, delta := Int.ofNat MAX_TX_DATA_ALLOC.toNat }
    let st : StrictState := ⟨s, [(baseA, regA), (baseB, regB)], d0⟩
    let st' : StrictState :=
      ⟨s.writeU64 (baseA + 8) 0xCAFEBABE,
        [(baseA, regA'), (baseB, { regB with delta := regA'.delta })], regA'.delta⟩
    (regB.store 8 8).isSome = true ∧
    StrictM.storeU64 baseA 8 0xCAFEBABE st = .ok () st' ∧
    StrictM.storeU64 baseB 8 0xDEADBEEF st' = .err .accessViolation st' := by
  let d0 : Int := Int.ofNat MAX_TX_DATA_ALLOC.toNat - 10240
  let regA := AccountRegion.initial (mkAcct testProgId shortData8) testProgId true d0
  let regB := AccountRegion.initial (mkAcct testProgId shortData8) testProgId true d0
  have hLimA : regA.limit = 10248 := by
    unfold regA AccountRegion.limit AccountRegion.initial
    change min (shortData8.size + ABI.maxPermittedDataIncrease.toNat)
      (min MAX_ACCOUNT_DATA_LEN.toNat
        (shortData8.size + (Int.ofNat MAX_TX_DATA_ALLOC.toNat - d0).toNat)) = 10248
    rw [shortData8_size]
    decide
  have hDeltaEq : d0 + Int.ofNat (regA.limit - regA.mapped) = Int.ofNat MAX_TX_DATA_ALLOC.toNat := by
    rw [hLimA]
    change d0 + Int.ofNat (10248 - shortData8.size) = Int.ofNat MAX_TX_DATA_ALLOC.toNat
    rw [shortData8_size]
    decide
  have hStoreA : regA.store 8 8 =
      some { regA with mapped := regA.limit, delta := Int.ofNat MAX_TX_DATA_ALLOC.toNat } := by
    unfold AccountRegion.store
    have hW : regA.writable = true := by decide
    have hNotFit : ¬ AccountRegion.fits regA.mapped 8 8 := by
      change ¬ (8 + 8 ≤ shortData8.size)
      rw [shortData8_size]
      decide
    have hFitLim : AccountRegion.fits regA.limit 8 8 := by
      unfold AccountRegion.fits
      rw [hLimA]
      decide
    simp [hW, hNotFit, hFitLim]
    exact hDeltaEq
  have hBAlone : (regB.store 8 8).isSome = true := by
    have hEq : regB = regA := rfl
    rw [hEq, hStoreA]
    rfl
  have hFailB : ({ regB with delta := Int.ofNat MAX_TX_DATA_ALLOC.toNat } : AccountRegion).store 8 8 = none := by
    let regBExh : AccountRegion := { regB with delta := Int.ofNat MAX_TX_DATA_ALLOC.toNat }
    change regBExh.store 8 8 = none
    unfold AccountRegion.store
    have hW : regBExh.writable = true := by decide
    have hNotFit : ¬ AccountRegion.fits regBExh.mapped 8 8 := by
      change ¬ (8 + 8 ≤ shortData8.size)
      rw [shortData8_size]
      decide
    have hNotLim : ¬ AccountRegion.fits regBExh.limit 8 8 := by
      unfold AccountRegion.fits AccountRegion.limit
      change ¬ (8 + 8 ≤ min (shortData8.size + ABI.maxPermittedDataIncrease.toNat)
        (min MAX_ACCOUNT_DATA_LEN.toNat
          (shortData8.size + (Int.ofNat MAX_TX_DATA_ALLOC.toNat - Int.ofNat MAX_TX_DATA_ALLOC.toNat).toNat)))
      rw [shortData8_size]
      decide
    simp [hW, hNotFit, hNotLim]
  have hIn : (8 : UInt64).toNat < regA.reserved := by
    change 8 < shortData8.size + ABI.maxPermittedDataIncrease.toNat
    rw [shortData8_size]
    decide
  have hDisjA : (ACC_MEM_LO + 96).toNat + (8 : UInt64).toNat + 8 ≤ (ACC_MEM_LO + 20000).toNat ∨
      (ACC_MEM_LO + 20000).toNat + regB.reserved ≤ (ACC_MEM_LO + 96).toNat + (8 : UInt64).toNat :=
    Or.inl (by decide)
  have hDisjB : (ACC_MEM_LO + 20000).toNat + (8 : UInt64).toNat + 8 ≤ (ACC_MEM_LO + 96).toNat ∨
      (ACC_MEM_LO + 96).toNat + regA.reserved ≤ (ACC_MEM_LO + 20000).toNat + (8 : UInt64).toNat := by
    refine Or.inr ?_
    change (ACC_MEM_LO + 96).toNat + (shortData8.size + ABI.maxPermittedDataIncrease.toNat) ≤
      (ACC_MEM_LO + 20000).toNat + (8 : UInt64).toNat
    rw [shortData8_size]
    decide
  exact ⟨hBAlone, storeU64_shared_txDelta_two_regions (by decide) (by decide) hIn hIn
    hDisjA hDisjB hStoreA hFailB⟩

/-! ### 5. `VerifiedHandler` & `VerifiedHandlerEv` SIMD-0460 Bridge Witnesses -/

def acctSpec16 : AccountSpec (Fin 1) where
  writable := true
  owner := .program
  minSize := 16
  errSize := Err.accountDataTooSmall

def sampleStrictRead : StrictQuery (Fin 1) 0 UInt64 := StrictQuery.word 0 8

def sampleHandler : VerifiedHandler (Fin 1) 0 UInt64 UInt64 where
  target := 0
  specs := [(0, acctSpec16)]
  read := sampleStrictRead.toQuery
  compute := fun v _ => Scalar.pure v
  fields := fun _ _ v => Writes.put 8 v Writes.nil
  event := fun _ _ v => ⟨1, v, 0, 0, 0⟩

def sampleEvHandler : VerifiedHandlerEv (Fin 1) 0 UInt64 UInt64 where
  target := 0
  specs := [(0, acctSpec16)]
  read := sampleStrictRead.toQuery
  compute := fun v _ => Scalar.pure v
  fields := fun _ _ v => Writes.put 8 v Writes.nil
  event := fun _ _ _ => none

private theorem sampleSpecs_wf : ∀ q ∈ sampleHandler.specs, q.2.WellFormed := by
  intro q hq
  simp only [sampleHandler, List.mem_singleton] at hq
  subst hq
  decide

private theorem sampleRead_bounded :
    ∀ x : Query.Inputs (Fin 1), (0 : UInt64).toNat ≤ x.ix.size →
      (∀ q ∈ sampleHandler.specs, q.2.Sat x q.1) →
      (∀ q ∈ sampleHandler.distinct, x.key q.1 ≠ x.key q.2) →
      sampleStrictRead.toQuery.bounded x := by
  intro x _ hSat _
  have h0 : acctSpec16.Sat x 0 := hSat (0, acctSpec16) (by simp [sampleHandler])
  exact h0.fits (by decide) (by decide)

/-- Every `VerifiedHandler` whose `AccountSpec` enforces `minSize := 16` automatically satisfies
    `StrictDataReadSafe` under `StrictM` for ALL serialized transactions (including short accounts)
    AND `GrowthReserveIndependent`! -/
theorem sampleHandler_simd0460_safe {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c ms sg ix pid ms.length) (idx : Fin 1 → Fin ms.length)
    (hFull : ∀ j, b.nonDup (idx j) = true) (delta : Int := 0) :
    StrictDataReadSafe
      (StrictQuery.runGuarded (len := 0) sampleHandler.specs sampleHandler.errAlias sampleHandler.distinct
        sampleStrictRead (Query.slotCursor b idx))
      (StrictState.ofSerializeTx c ms sg ix pid delta) ∧
    GrowthReserveIndependent 0 (Query.inputs c ms sg ix pid idx) (Query.slotCursor b idx)
      sampleHandler.toUpdate.read.run b.sPre :=
  ⟨Simd0460.VerifiedHandler.strictDataReadSafe_of_strictQuery sampleHandler sampleStrictRead rfl
      sampleSpecs_wf sampleRead_bounded b idx hFull delta,
    (Simd0460.VerifiedHandler.simd0460_read_safe sampleHandler sampleSpecs_wf sampleRead_bounded).2.2
      _ _ _ (Nat.zero_le _)⟩

/-- Same automatic SIMD-0460 bridge for `VerifiedHandlerEv` (`sampleEvHandler`). -/
theorem sampleEvHandler_simd0460_safe {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c ms sg ix pid ms.length) (idx : Fin 1 → Fin ms.length)
    (hFull : ∀ j, b.nonDup (idx j) = true) (delta : Int := 0) :
    StrictDataReadSafe
      (StrictQuery.runGuarded (len := 0) sampleEvHandler.specs sampleEvHandler.errAlias sampleEvHandler.distinct
        sampleStrictRead (Query.slotCursor b idx))
      (StrictState.ofSerializeTx c ms sg ix pid delta) ∧
    GrowthReserveIndependent 0 (Query.inputs c ms sg ix pid idx) (Query.slotCursor b idx)
      sampleEvHandler.toUpdateEv.read.run b.sPre :=
  ⟨Simd0460.VerifiedHandlerEv.strictDataReadSafe_of_strictQuery sampleEvHandler sampleStrictRead rfl
      sampleSpecs_wf sampleRead_bounded b idx hFull delta,
    (Simd0460.VerifiedHandlerEv.simd0460_read_safe sampleEvHandler sampleSpecs_wf sampleRead_bounded).2.2
      _ _ _ (Nat.zero_le _)⟩

/-- Concrete growth-reserve poisoning contrast on the 8-byte account:
    - `sampleHandler.toUpdate.read.run` returns the EXACT error `.err Err.accountDataTooSmall`
      on BOTH `shortBundle.sPre` and the `0xAA`-poisoned state (`poisonSlotGrowthReserve`),
    - whereas raw `unguardedRawReader` changes its return value from `0` to `0xAAAAAAAAAAAAAAAA`! -/
theorem poison_growth_reserve_distinguishes_guarded_vs_raw :
    let sClean := shortBundle.sPre
    let sPoison := poisonSlotGrowthReserve sClean (shortBundle.dataPtr 0) 8 (fun _ => 0xAA)
    sampleHandler.toUpdate.read.run shortCursor sClean = .err Err.accountDataTooSmall sClean ∧
    sampleHandler.toUpdate.read.run shortCursor sPoison = .err Err.accountDataTooSmall sPoison ∧
    unguardedRawReader shortCursor sClean = .ok 0 sClean ∧
    unguardedRawReader shortCursor sPoison = .ok 0xAAAAAAAAAAAAAAAA sPoison := by
  let sClean := shortBundle.sPre
  let sPoison := poisonSlotGrowthReserve sClean (shortBundle.dataPtr 0) 8 (fun _ => 0xAA)
  have hDecClean := Query.decodeSlots shortBundle id1 (fun _ => rfl) (MemStackOr.refl sClean _) (Nat.zero_le _)
  have hDecPoison : Query.Decodes 0 (Query.inputs shortChain writableMetas [] ByteArray.empty testProgId id1)
      shortCursor sPoison := by
    let k0 : Fin writableMetas.length := ⟨0, by decide⟩
    have hRaw := decodeSlots_poisonSlotGrowthReserve shortBundle id1 (fun _ => rfl) (Nat.zero_le _)
      k0 rfl (fun _ => 0xAA)
    have hSz : (shortBundle.acct k0).data.size = 8 := by
      change (shortChain.acctOrEmpty testAccKey).data.size = 8
      rw [show shortChain = mkSingleChain testProgId shortData8 from rfl,
        singleChain_acctOrEmpty, mkAcct, shortData8_size]
    have hEqSt : poisonSlotGrowthReserve shortBundle.sPre (shortBundle.dataPtr k0.val)
        (shortBundle.acct k0).data.size (fun _ => 0xAA) = sPoison := by
      change poisonSlotGrowthReserve sClean (shortBundle.dataPtr 0) (shortBundle.acct k0).data.size _ = _
      rw [hSz]
    exact hEqSt ▸ hRaw
  have hBound : sampleHandler.toUpdate.read.bounded
      (Query.inputs shortChain writableMetas [] ByteArray.empty testProgId id1) :=
    (Simd0460.VerifiedHandler.simd0460_read_safe sampleHandler sampleSpecs_wf sampleRead_bounded).1
      _ (Nat.zero_le _)
  have hEvErr : sampleHandler.toUpdate.read.eval
      (Query.inputs shortChain writableMetas [] ByteArray.empty testProgId id1) =
      .error Err.accountDataTooSmall := by
    have hAcct : shortChain.acctOrEmpty testAccKey = mkAcct testProgId shortData8 :=
      singleChain_acctOrEmpty testProgId shortData8
    simp only [VerifiedHandler.toUpdate, VerifiedHandler.guardedRead, VerifiedHandler.checkSpecs,
      VerifiedHandler.checkDistinct, AccountSpec.check, sampleHandler, acctSpec16,
      Bind.bind, Query.bind, Query.writable, Query.same, Query.size, Query.check, Query.pure,
      Query.requireLamports, Query.lamports,
      Query.Key.get, Query.inputs, id1, id_eq, Fin.val_zero, writableMetas, List.getElem_cons_zero,
      Except.bind, Pure.pure]
    have hW : metaIsWritable [{ key := testAccKey, isWritable := true }] testAccKey = true := by decide
    have hGt : (16 : UInt64) > 0 := by decide
    simp [hW, hGt, hAcct, mkAcct, shortData8_size]
  have hCleanErr : sampleHandler.toUpdate.read.run shortCursor sClean = .err Err.accountDataTooSmall sClean := by
    have hV := sampleHandler.toUpdate.read.valid hDecClean hBound
    rw [hEvErr] at hV
    exact hV
  have hPoisonErr : sampleHandler.toUpdate.read.run shortCursor sPoison = .err Err.accountDataTooSmall sPoison := by
    have hV := sampleHandler.toUpdate.read.valid hDecPoison hBound
    rw [hEvErr] at hV
    exact hV
  have hCleanVal : unguardedRawReader shortCursor sClean = .ok 0 sClean := by
    unfold unguardedRawReader loadU64 rawLoadU64
    congr 1
    decide
  have hPoisonVal : unguardedRawReader shortCursor sPoison = .ok 0xAAAAAAAAAAAAAAAA sPoison := by
    unfold unguardedRawReader loadU64 rawLoadU64
    congr 1
    have hDp : shortBundle.dataPtr 0 = AccountView.dataPtr (shortCursor.slot 0) := rfl
    have hBase : (shortBundle.dataPtr 0).toNat = ACC_MEM_LO.toNat + 8 + 88 := by
      unfold TxSlotBundle.dataPtr TxSlotBundle.slotPtr AccountView.dataPtr accPtr
      decide
    have hLo : ACC_MEM_LO.toNat = 0x400000000 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hByte (j : Nat) (hj : j < 8) :
        sPoison.mem (AccountView.dataPtr (shortCursor.slot 0) + 8 + UInt64.ofNat j) = 0xAA := by
      rw [← hDp]
      apply poisonSlotGrowthReserve_eq_inside
      have hNW : (shortBundle.dataPtr 0).toNat + (8 : UInt64).toNat < 2 ^ 64 := by
        rw [hBase, hLo, h8]
        decide
      have hAdd1 : (shortBundle.dataPtr 0 + 8).toNat = (shortBundle.dataPtr 0).toNat + 8 := by
        rw [u64_add_toNat_noWrap hNW, h8]
      have hNW2 : (shortBundle.dataPtr 0 + 8).toNat + j < 2 ^ 64 := by
        rw [hAdd1, hBase, hLo]
        omega
      rw [u64_add_ofNat_toNat_noWrap hNW2, hAdd1]
      have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      omega
    have h0 : sPoison.mem (AccountView.dataPtr (shortCursor.slot 0) + 8) = 0xAA := by
      simpa [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] using hByte 0 (by decide)
    have h1 : sPoison.mem (AccountView.dataPtr (shortCursor.slot 0) + 8 + 1) = 0xAA := hByte 1 (by decide)
    have h2 : sPoison.mem (AccountView.dataPtr (shortCursor.slot 0) + 8 + 2) = 0xAA := hByte 2 (by decide)
    have h3 : sPoison.mem (AccountView.dataPtr (shortCursor.slot 0) + 8 + 3) = 0xAA := hByte 3 (by decide)
    have h4 : sPoison.mem (AccountView.dataPtr (shortCursor.slot 0) + 8 + 4) = 0xAA := hByte 4 (by decide)
    have h5 : sPoison.mem (AccountView.dataPtr (shortCursor.slot 0) + 8 + 4 + 1) = 0xAA := by
      simpa [UInt64.add_assoc] using hByte 5 (by decide)
    have h6 : sPoison.mem (AccountView.dataPtr (shortCursor.slot 0) + 8 + 4 + 2) = 0xAA := by
      simpa [UInt64.add_assoc] using hByte 6 (by decide)
    have h7 : sPoison.mem (AccountView.dataPtr (shortCursor.slot 0) + 8 + 4 + 3) = 0xAA := by
      simpa [UInt64.add_assoc] using hByte 7 (by decide)
    unfold SvmState.readU64 SvmState.readU32
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
    decide
  exact ⟨hCleanErr, hPoisonErr, hCleanVal, hPoisonVal⟩

end LeanSVM.Verify.Simd0460Test

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.Simd0460Test."
