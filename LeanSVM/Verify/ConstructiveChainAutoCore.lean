/-
  LeanSVM.Verify.ConstructiveChainAuto
  Constructive multi-transaction Agave traces (zero program-specific logic):
    1. `AgavePolicy` bundles the five `ProgramAgaveStep` parameters (`P.Step`, `P.Trace`, `P.Signed`).
    2. `ChainTxSetup c metas signers ix progId`: the four input facts that make a transaction's
       serialization canonical (`ChainDataBounded c`, account count, packet size, distinct keys).
       `S.slots` is the full `TxSlotBundle` (every `nonDup` is `rfl`), `S.valid`/`S.env`/`S.room`
       the serialized-input facts, `S.facts k hk` the header, geometry and data facts of slot `k`
       (in the pointer spellings of `svm_fwd`), `S.dataDisjoint`/`S.regions_disjoint` slot
       separation, `S.ixTag`/`S.ixWord` instruction reads, and `S.transferInputs` the full
       `TransferInputs` of a classic SPL transfer from chain-level `SplTransferFacts`.
    3. `constructive_agave_step` (and the `StepFrame`/`ExecFramed`/`TxExecution` forms): a successful
       handler run plus a data-only frame over the dirty slots gives `StepPost`, i.e. the
       `ProgramAgaveStep`, the `executeChainTxn` equation, committed readbacks of every dirty slot
       (named by plain keys), the unchanged view of every other account, presence, account shape,
       and `ChainDataBounded` of the committed chain.
    4. `ConstructiveChainTrace P progId prog touched c c'`: a `ProgramAgaveTrace` carrying
       `ChainDataBounded`, slot monotonicity, the unchanged view of untouched keys, presence and
       shape. `refl`/`trans`/`snoc`/`tick`/`widen` compose it, `lookup` gives exact preservation of
       untouched present accounts, and `setup` hands the next transaction its `ChainTxSetup`.
    5. Raw-write frames: `MemStackOr.write*` and `StepFrame.write*` for `SvmState.writeU8/16/32/64`
       and `writePubkey`, with the tactics `svm_dirty_frame` and `svm_raw_close`.
    6. Tactics `svm_chain_fwd S using [...]` (forward execution from an opaque serialized pre-state),
       `svm_slots_writable`, `svm_agave_chain [p₁, …, pₙ]` and `svm_touched_sub`.

    7. `LocalTxSetup` uses only the data sizes of transaction accounts. `constructive_local_step`
       commits a successful run and `ConstructiveLocalTrace` transports local setups across commits.
-/
import LeanSVM.Verify.AccountFrameAuto
import LeanSVM.Verify.TypedArrayAuto
import LeanSVM.Verify.DoStep

namespace LeanSVM.Verify.TypedArrayAuto.ArrayLayout

/-- Decode element `j` of a fixed-stride layout from the account's database bytes. -/
def readBytes {α : Type} (L : ArrayLayout) (codec : TypedStructCodec α) (data : ByteArray) (j : Nat) : α :=
  codec.readBytes (sliceBytes data (L.elemOff j) codec.size.toNat)

end LeanSVM.Verify.TypedArrayAuto.ArrayLayout

namespace LeanSVM.Verify.ConstructiveChainAuto

open LeanSVM LeanSVM.Verify MathSpecs TxCommitFrame FrameAuto
open LeanSVM.Verify.WireAuto (CleanView lift_data_open)
open LeanSVM.Verify.AccountFrameAuto (StepFrame)
open LeanSVM.Verify.SymExec (WSpan)

/-! ### 1. Agave policies -/

/-- The five parameters of `ProgramAgaveStep` besides the program, bundled once per trace. -/
structure AgavePolicy where
  isOffCurve : IsOffCurvePda
  isProgPda : Pubkey → Prop
  allowedSigners : Pubkey → Prop
  allowedInboundPdas : Pubkey → Prop
  guard : ByteArray → Prop := fun _ => True

namespace AgavePolicy

/-- `ProgramAgaveStep` under the policy.

    ONE INSTRUCTION PER TRANSACTION. For new promises use `Transactions`
    (`LeanSVM.Verify.Transaction`, `#185`). -/
abbrev Step (P : AgavePolicy) (progId : Pubkey) (prog : SvmProgram) : Chain → Chain → List Pubkey → Prop :=
  ProgramAgaveStep progId prog P.isOffCurve P.isProgPda P.allowedSigners P.allowedInboundPdas P.guard

/-- `ProgramAgaveTrace` under the policy.

    ONE INSTRUCTION PER TRANSACTION. For new promises use `Transactions`
    (`LeanSVM.Verify.Transaction`, `#185`). -/
abbrev Trace (P : AgavePolicy) (progId : Pubkey) (prog : SvmProgram) : Chain → Chain → Prop :=
  ProgramAgaveTrace progId prog P.isOffCurve P.isProgPda P.allowedSigners P.allowedInboundPdas P.guard

/-- Every top-level signer is an allowed on-curve key (the `targetTx` signer premise). -/
abbrev Signed (P : AgavePolicy) (signers : List Pubkey) : Prop :=
  ∀ k ∈ signers, P.allowedSigners k ∧ ¬ P.isOffCurve k

end AgavePolicy

/-! ### 2. Transaction setup -/

/-- Input facts that make the serialization of a transaction canonical. Every derived fact
    (bounds, validity, slot geometry, readbacks) is a theorem below. -/
structure ChainTxSetup (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (progId : Pubkey) : Prop where
  bounded : ChainDataBounded c
  count : metas.length ≤ MAX_TX_ACCOUNTS
  packet : ix.size ≤ PACKET_DATA_SIZE
  keys : (metas.map TxAccMeta.key).Nodup

/-- Canonical transaction inputs with data bounds on precisely the serialized account views. -/
structure LocalTxSetup (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (progId : Pubkey) : Prop where
  sizes : ∀ m ∈ metas, (c.acctOrEmpty m.key).data.size ≤ MAX_PERMITTED_DATA_LENGTH
  count : metas.length ≤ MAX_TX_ACCOUNTS
  packet : ix.size ≤ PACKET_DATA_SIZE
  keys : (metas.map TxAccMeta.key).Nodup

namespace LocalTxSetup

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}

/-- Accept size bounds phrased as database lookups. Absent entries serialize with empty data. -/
theorem ofLookups
    (sizes : ∀ m ∈ metas, ∀ a, c.accts m.key = some a → a.data.size ≤ MAX_PERMITTED_DATA_LENGTH)
    (count : metas.length ≤ MAX_TX_ACCOUNTS) (packet : ix.size ≤ PACKET_DATA_SIZE)
    (keys : (metas.map TxAccMeta.key).Nodup) : LocalTxSetup c metas signers ix progId := by
  refine ⟨fun m hm => ?_, count, packet, keys⟩
  unfold Chain.acctOrEmpty
  cases h : c.accts m.key with
  | none => exact Nat.zero_le _
  | some a => exact sizes m hm a h

theorem bounds (S : LocalTxSetup c metas signers ix progId) : AgaveTxBounds c metas signers ix :=
  TxBuilderAuto.agaveTxBounds_of_slot_sizes S.count S.packet S.sizes

def slots (S : LocalTxSetup c metas signers ix progId) : TxSlotBundle c metas signers ix progId metas.length :=
  AgaveConstructiveStep.ofBounds S.bounds S.keys

theorem nonDup (S : LocalTxSetup c metas signers ix progId) (i : Fin metas.length) : S.slots.nonDup i = true :=
  rfl

/-- Read an array element from the serialized input using the same decoder as the local commit. -/
theorem readArray (S : LocalTxSetup c metas signers ix progId) (i : Fin metas.length)
    (L : TypedArrayAuto.ArrayLayout) {α : Type} (codec : TypedStructCodec α)
    (fit : L.totalSize ≤ (S.slots.acct i).data.size) (stride : codec.size.toNat ≤ L.stride) {j : Nat}
    (hj : j < L.cap) :
    codec.read S.slots.sPre (L.elemPtr (S.slots.dataPtr i.val) j) = L.readBytes codec (S.slots.acct i).data j :=
  TypedArrayAuto.StructArrayLens.readElem_serializeTx_codec codec S.slots rfl fit stride hj

/-- The serialized input satisfies `ValidSerializedInput`. -/
theorem valid (S : LocalTxSetup c metas signers ix progId) :
    ValidSerializedInput (serializeTx c metas signers ix progId) ACC_MEM_LO (txAccSpecs c metas signers)
      (UInt64.ofNat ix.size) :=
  S.slots.validInput

/-- The Agave transaction environment with a stack budget of `k ≤ STACK_MEM_HI` bytes. -/
theorem env (S : LocalTxSetup c metas signers ix progId) {k : Nat} (room : k ≤ STACK_MEM_HI.toNat) :
    AgaveTxEnv c metas signers ix progId (serializeTx c metas signers ix progId) k :=
  AgaveTxEnv.ofBounds (serializeTxWithCpi_default c metas signers ix progId).symm S.bounds S.keys
    ⟨room, Nat.le_refl _⟩

/-- The pre-state account of slot `i`, named by its plain key (`hk` is `rfl` by default). -/
theorem acct_eq (S : LocalTxSetup c metas signers ix progId) (i : Fin metas.length) (key : Pubkey)
    (hk : S.slots.key i = key := by rfl) : S.slots.acct i = c.acctOrEmpty key :=
  hk ▸ rfl

/-- Stack room of the serialized pre-state. -/
theorem room (S : LocalTxSetup c metas signers ix progId) {k : Nat} (h : k ≤ STACK_MEM_HI.toNat) :
    StackRoom S.slots.sPre k :=
  ⟨h, Nat.le_refl _⟩

/-- The program ID pointer reads back the program ID. -/
theorem progIdRead (S : LocalTxSetup c metas signers ix progId) :
    readPubkey S.slots.sPre S.slots.progIdPtr = progId :=
  S.slots.lift_progId

/-- A writable dirty slot is a `WritableSlot` of the bundle. -/
theorem writableSlot (S : LocalTxSetup c metas signers ix progId) {i : Fin metas.length}
    (h : metaIsWritable metas (S.slots.key i) = true) : WritableSlot S.slots i :=
  ⟨rfl, h⟩

/-- A writable meta at index `i` makes slot `i` writable. -/
theorem metaWritable (S : LocalTxSetup c metas signers ix progId) (i : Fin metas.length)
    (h : (metas[i.val]'i.isLt).isWritable = true) : metaIsWritable metas (S.slots.key i) = true :=
  ChainLiveness.metaIsWritable_of_getElem metas i.isLt h

/-- Distinct slots hold distinct keys. -/
theorem key_ne (S : LocalTxSetup c metas signers ix progId) {i j : Fin metas.length} (hne : i ≠ j) :
    S.slots.key i ≠ S.slots.key j :=
  S.slots.key_ne hne rfl rfl

/-- The padded serialized slots of distinct indices are disjoint. -/
theorem slotDisjoint (S : LocalTxSetup c metas signers ix progId) {i j : Fin metas.length} (hne : i ≠ j) :
    SlotDisjoint S.slots i j :=
  TxCommitFrame.slotDisjoint hne rfl rfl

/-- Fields inside the (padded) data regions of two distinct slots are disjoint. -/
theorem dataDisjoint (S : LocalTxSetup c metas signers ix progId) {i j : Fin metas.length} (hne : i ≠ j)
    {oi wi oj wj : UInt64}
    (hi : oi.toNat + wi.toNat ≤ (S.slots.acct i).data.size + ABI.maxPermittedDataIncrease.toNat)
    (hj : oj.toNat + wj.toNat ≤ (S.slots.acct j).data.size + ABI.maxPermittedDataIncrease.toNat) :
    spansDisjoint (AccountView.dataPtr (S.slots.slotPtr i) + oi) wi (AccountView.dataPtr (S.slots.slotPtr j) + oj) wj :=
  slots_disjoint (slot_data_subspan rfl hi) (slot_data_subspan rfl hj) hne rfl rfl

/-- A field in one slot's data is disjoint from the key field of another slot. -/
theorem key_data_disjoint (S : LocalTxSetup c metas signers ix progId) {i j : Fin metas.length} (hne : j ≠ i)
    {off w : UInt64} (fit : off.toNat + w.toNat ≤ (S.slots.acct j).data.size + ABI.maxPermittedDataIncrease.toNat) :
    spansDisjoint (AccountView.dataPtr (S.slots.slotPtr j) + off) w (AccountView.keyPtr (S.slots.slotPtr i)) 32 :=
  slots_disjoint (slot_data_subspan rfl fit) (slot_subspan (off := ABI.accKeyOffset) (w := 32) rfl
    (by
        change 8 + 32 ≤ 88 + _ + _
        omega)) hne rfl rfl

/-- The full headers plus data of two distinct slots are disjoint. -/
theorem slotSpanDisjoint (S : LocalTxSetup c metas signers ix progId) {i j : Fin metas.length} (hne : i ≠ j)
    {wi wj : UInt64} (hi : wi.toNat ≤ slotSize S.slots i) (hj : wj.toNat ≤ slotSize S.slots j) :
    spansDisjoint (S.slots.slotPtr i) wi (S.slots.slotPtr j) wj :=
  slots_disjoint (slot_base_span hi) (slot_base_span hj) hne rfl rfl

/-- The serialized instruction length. -/
theorem ixLen (S : LocalTxSetup c metas signers ix progId) : (TxBuilderAuto.ixSlice S.slots).len.toNat = ix.size := by
  have h := S.bounds.2.2
  exact Nat.mod_eq_of_lt (by omega)

/-- A serialized instruction byte. -/
theorem ixByte (S : LocalTxSetup c metas signers ix progId) (off : UInt64) (fit : off.toNat < ix.size) :
    S.slots.sPre.readU8 ((TxBuilderAuto.ixSlice S.slots).ptr + off) = byteArrayRead ix off.toNat := by
  have r := TxBuilderAuto.readIxByte S.slots off.toNat fit
  rwa [UInt64.ofNat_toNat] at r

/-- The instruction tag test selecting a handler arm (`if op == tag`), in the form `svm_fwd` uses. -/
theorem ixTag (S : LocalTxSetup c metas signers ix progId) (off : UInt64) (fit : off.toNat < ix.size)
    {w : UInt8} (tag : byteArrayRead ix off.toNat = w) :
    (S.slots.sPre.readU8 ((TxBuilderAuto.ixSlice S.slots).ptr + off) == w) = true := by
  rw [S.ixByte off fit, tag]
  exact beq_self_eq_true w

/-- The instruction tag test of a skipped arm. -/
theorem ixTag_ne (S : LocalTxSetup c metas signers ix progId) (off : UInt64) (fit : off.toNat < ix.size)
    {v w : UInt8} (tag : byteArrayRead ix off.toNat = v) (hne : v ≠ w) :
    ¬ (S.slots.sPre.readU8 ((TxBuilderAuto.ixSlice S.slots).ptr + off) == w) = true := by
  rw [S.ixByte off fit, tag]
  exact fun h => hne (beq_iff_eq.mp h)

/-- A serialized little-endian instruction word. -/
theorem ixWord (S : LocalTxSetup c metas signers ix progId) (off : UInt64) (fit : off.toNat + 8 ≤ ix.size) :
    S.slots.sPre.readU64 ((TxBuilderAuto.ixSlice S.slots).ptr + off) = byteArrayReadU64 ix off.toNat :=
  TxBuilderAuto.readIxWord S.slots off fit

/-- Data regions of distinct listed slots are pairwise disjoint (`AccountFrameAuto.DisjointSpans`). -/
theorem regions_disjoint (S : LocalTxSetup c metas signers ix progId) (ids : List (Fin metas.length))
    (nodup : ids.Nodup) (width : Fin metas.length → UInt64)
    (fit : ∀ i ∈ ids, (width i).toNat ≤ (S.slots.acct i).data.size + ABI.maxPermittedDataIncrease.toNat) :
    AccountFrameAuto.DisjointSpans
      (ids.map fun (i : Fin metas.length) => (AccountView.dataPtr (S.slots.slotPtr i), width i)) := by
  unfold AccountFrameAuto.DisjointSpans
  rw [List.pairwise_map]
  refine List.Pairwise.imp_of_mem (R := fun i j => i ≠ j) (fun {i j} hi hj hne => ?_)
    (List.nodup_iff_pairwise_ne.mp nodup)
  have d := S.dataDisjoint (oi := 0) (oj := 0) hne (by simpa using fit i hi) (by simpa using fit j hj)
  simpa only [u64_add_0] using d

/-- Widen a struct or array frame at the slot's data base to the transaction's dirty footprint. -/
theorem dataFootprint (S : LocalTxSetup c metas signers ix progId) {dirty : List (Fin metas.length)}
    {i : Fin metas.length} (hi : i ∈ dirty) {w : UInt64} (fit : w.toNat ≤ (S.slots.acct i).data.size) :
    ∀ x, inSpan (S.slots.dataPtr i.val) w x → dirtyData S.slots dirty x :=
  fun _ => WireAuto.in_dirtyData_base hi rfl (Nat.le_trans fit (Nat.le_add_right _ _))

end LocalTxSetup

theorem ChainTxSetup.toLocal {c metas signers ix progId} (S : ChainTxSetup c metas signers ix progId) :
    LocalTxSetup c metas signers ix progId :=
  .ofLookups (fun m _ => S.bounded m.key) S.count S.packet S.keys

namespace ChainTxSetup

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
  {progId : Pubkey}

/-- The exact Agave serialization bounds. -/
theorem bounds (S : ChainTxSetup c metas signers ix progId) : AgaveTxBounds c metas signers ix :=
  ChainLiveness.agaveTxBounds_of_chainDataBounded c metas signers ix S.bounded S.count S.packet

/-- The full slot bundle. Every slot is a canonical (non-duplicate) entry. -/
def slots (S : ChainTxSetup c metas signers ix progId) : TxSlotBundle c metas signers ix progId metas.length :=
  AgaveConstructiveStep.ofChainDataBounded S.bounded S.count S.packet S.keys


theorem nonDup (S : ChainTxSetup c metas signers ix progId) (i : Fin metas.length) : S.slots.nonDup i = true :=
  rfl

/-- The serialized input satisfies `ValidSerializedInput`. -/
theorem valid (S : ChainTxSetup c metas signers ix progId) :
    ValidSerializedInput (serializeTx c metas signers ix progId) ACC_MEM_LO (txAccSpecs c metas signers)
      (UInt64.ofNat ix.size) :=
  S.toLocal.valid

/-- The Agave transaction environment with a stack budget of `k ≤ STACK_MEM_HI` bytes. -/
theorem env (S : ChainTxSetup c metas signers ix progId) {k : Nat} (room : k ≤ STACK_MEM_HI.toNat) :
    AgaveTxEnv c metas signers ix progId (serializeTx c metas signers ix progId) k :=
  S.toLocal.env room

/-- The pre-state account of slot `i`, named by its plain key (`hk` is `rfl` by default). -/
theorem acct_eq (S : ChainTxSetup c metas signers ix progId) (i : Fin metas.length) (key : Pubkey)
    (hk : S.slots.key i = key := by rfl) : S.slots.acct i = c.acctOrEmpty key :=
  S.toLocal.acct_eq i key hk

/-- Stack room of the serialized pre-state. -/
theorem room (S : ChainTxSetup c metas signers ix progId) {k : Nat} (h : k ≤ STACK_MEM_HI.toNat) :
    StackRoom S.slots.sPre k :=
  S.toLocal.room h

/-- The program ID pointer reads back the program ID. -/
theorem progIdRead (S : ChainTxSetup c metas signers ix progId) :
    readPubkey S.slots.sPre S.slots.progIdPtr = progId :=
  S.toLocal.progIdRead

/-- A writable dirty slot is a `WritableSlot` of the bundle. -/
theorem writableSlot (S : ChainTxSetup c metas signers ix progId) {i : Fin metas.length}
    (h : metaIsWritable metas (S.slots.key i) = true) : WritableSlot S.slots i :=
  S.toLocal.writableSlot h

/-- A writable meta at index `i` makes slot `i` writable. -/
theorem metaWritable (S : ChainTxSetup c metas signers ix progId) (i : Fin metas.length)
    (h : (metas[i.val]'i.isLt).isWritable = true) : metaIsWritable metas (S.slots.key i) = true :=
  S.toLocal.metaWritable i h

/-- Distinct slots hold distinct keys. -/
theorem key_ne (S : ChainTxSetup c metas signers ix progId) {i j : Fin metas.length} (hne : i ≠ j) :
    S.slots.key i ≠ S.slots.key j :=
  S.toLocal.key_ne hne

/-- The padded serialized slots of distinct indices are disjoint. -/
theorem slotDisjoint (S : ChainTxSetup c metas signers ix progId) {i j : Fin metas.length} (hne : i ≠ j) :
    SlotDisjoint S.slots i j :=
  S.toLocal.slotDisjoint hne

/-- Fields inside the (padded) data regions of two distinct slots are disjoint. -/
theorem dataDisjoint (S : ChainTxSetup c metas signers ix progId) {i j : Fin metas.length} (hne : i ≠ j)
    {oi wi oj wj : UInt64}
    (hi : oi.toNat + wi.toNat ≤ (S.slots.acct i).data.size + ABI.maxPermittedDataIncrease.toNat)
    (hj : oj.toNat + wj.toNat ≤ (S.slots.acct j).data.size + ABI.maxPermittedDataIncrease.toNat) :
    spansDisjoint (AccountView.dataPtr (S.slots.slotPtr i) + oi) wi (AccountView.dataPtr (S.slots.slotPtr j) + oj) wj :=
  S.toLocal.dataDisjoint hne hi hj

/-- A field in one slot's data is disjoint from the key field of another slot. -/
theorem key_data_disjoint (S : ChainTxSetup c metas signers ix progId) {i j : Fin metas.length} (hne : j ≠ i)
    {off w : UInt64} (fit : off.toNat + w.toNat ≤ (S.slots.acct j).data.size + ABI.maxPermittedDataIncrease.toNat) :
    spansDisjoint (AccountView.dataPtr (S.slots.slotPtr j) + off) w (AccountView.keyPtr (S.slots.slotPtr i)) 32 :=
  S.toLocal.key_data_disjoint hne fit

/-- The full headers plus data of two distinct slots are disjoint. -/
theorem slotSpanDisjoint (S : ChainTxSetup c metas signers ix progId) {i j : Fin metas.length} (hne : i ≠ j)
    {wi wj : UInt64} (hi : wi.toNat ≤ slotSize S.slots i) (hj : wj.toNat ≤ slotSize S.slots j) :
    spansDisjoint (S.slots.slotPtr i) wi (S.slots.slotPtr j) wj :=
  S.toLocal.slotSpanDisjoint hne hi hj

/-- The serialized instruction length. -/
theorem ixLen (S : ChainTxSetup c metas signers ix progId) : (TxBuilderAuto.ixSlice S.slots).len.toNat = ix.size :=
  S.toLocal.ixLen

/-- A serialized instruction byte. -/
theorem ixByte (S : ChainTxSetup c metas signers ix progId) (off : UInt64) (fit : off.toNat < ix.size) :
    S.slots.sPre.readU8 ((TxBuilderAuto.ixSlice S.slots).ptr + off) = byteArrayRead ix off.toNat :=
  S.toLocal.ixByte off fit

/-- The instruction tag test selecting a handler arm (`if op == tag`), in the form `svm_fwd` uses. -/
theorem ixTag (S : ChainTxSetup c metas signers ix progId) (off : UInt64) (fit : off.toNat < ix.size)
    {w : UInt8} (tag : byteArrayRead ix off.toNat = w) :
    (S.slots.sPre.readU8 ((TxBuilderAuto.ixSlice S.slots).ptr + off) == w) = true :=
  S.toLocal.ixTag off fit tag

/-- The instruction tag test of a skipped arm. -/
theorem ixTag_ne (S : ChainTxSetup c metas signers ix progId) (off : UInt64) (fit : off.toNat < ix.size)
    {v w : UInt8} (tag : byteArrayRead ix off.toNat = v) (hne : v ≠ w) :
    ¬ (S.slots.sPre.readU8 ((TxBuilderAuto.ixSlice S.slots).ptr + off) == w) = true :=
  S.toLocal.ixTag_ne off fit tag hne

/-- A serialized little-endian instruction word. -/
theorem ixWord (S : ChainTxSetup c metas signers ix progId) (off : UInt64) (fit : off.toNat + 8 ≤ ix.size) :
    S.slots.sPre.readU64 ((TxBuilderAuto.ixSlice S.slots).ptr + off) = byteArrayReadU64 ix off.toNat :=
  S.toLocal.ixWord off fit

/-- Data regions of distinct listed slots are pairwise disjoint (`AccountFrameAuto.DisjointSpans`). -/
theorem regions_disjoint (S : ChainTxSetup c metas signers ix progId) (ids : List (Fin metas.length))
    (nodup : ids.Nodup) (width : Fin metas.length → UInt64)
    (fit : ∀ i ∈ ids, (width i).toNat ≤ (S.slots.acct i).data.size + ABI.maxPermittedDataIncrease.toNat) :
    AccountFrameAuto.DisjointSpans
      (ids.map fun (i : Fin metas.length) => (AccountView.dataPtr (S.slots.slotPtr i), width i)) :=
  S.toLocal.regions_disjoint ids nodup width fit

end ChainTxSetup

/-! ### 3. Slot facts

Facts are indexed by a `Nat` slot `k` and use the pointer spellings produced by the forward engine
(`b.slotPtr k`, `AccountView.dataPtr (b.slotPtr k)`), so `omega`, `svm_fwd` and `svm_frame_close`
match them syntactically. -/

section Facts

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
  {progId : Pubkey} {n : Nat}

/-- Header, geometry and data facts of one canonical serialized slot. -/
structure SlotFacts (b : TxSlotBundle c metas signers ix progId n) (k : Nat) (hk : k < n) : Prop where
  marker : b.sPre.mem (b.slotPtr k) = ABI.nonDupMarker
  key : accKey b.sPre (b.slotPtr k) = b.key ⟨k, hk⟩
  owner : accOwner b.sPre (b.slotPtr k) = (b.acct ⟨k, hk⟩).owner
  lamports : b.sPre.readU64 (b.slotPtr k + ABI.accLamportsOffset) = (b.acct ⟨k, hk⟩).lamports
  dataLen : b.sPre.readU64 (b.slotPtr k + ABI.accDataLenOffset) = UInt64.ofNat (b.acct ⟨k, hk⟩).data.size
  signer : b.sPre.readU8 (b.slotPtr k + ABI.accIsSignerOffset) ≠ 0 ↔ b.key ⟨k, hk⟩ ∈ signers
  writable : b.sPre.readU8 (b.slotPtr k + ABI.accIsWritableOffset) ≠ 0 ↔
    metaIsWritable metas (b.key ⟨k, hk⟩) = true
  above : STACK_MEM_HI.toNat ≤ (b.slotPtr k).toNat
  fits : (b.slotPtr k).toNat + 88 + (b.acct ⟨k, hk⟩).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64
  dataSpan : SpanValid (AccountView.dataPtr (b.slotPtr k)) (UInt64.ofNat (b.acct ⟨k, hk⟩).data.size)
  data : ∀ off : Nat, off < (b.acct ⟨k, hk⟩).data.size →
    b.sPre.mem (AccountView.dataPtr (b.slotPtr k) + UInt64.ofNat off) = byteArrayRead (b.acct ⟨k, hk⟩).data off

/-- All facts of a canonical slot, as one direct proof term. -/
theorem slotFacts (b : TxSlotBundle c metas signers ix progId n) {k : Nat} (hk : k < n)
    (hnd : b.nonDup ⟨k, hk⟩ = true) : SlotFacts b k hk :=
  have info := b.slot_info hnd
  have stack : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  ⟨info.2.2.1, info.2.2.2.1, info.2.2.2.2.1, info.2.2.2.2.2.1, info.2.2.2.2.2.2.1, info.2.2.2.2.2.2.2.1,
    info.2.2.2.2.2.2.2.2.1, Nat.le_trans stack info.1, info.2.1, (b.slot_spanValid hnd).1,
    info.2.2.2.2.2.2.2.2.2⟩

/-- Every slot of a setup, in one step. -/
theorem ChainTxSetup.facts (S : ChainTxSetup c metas signers ix progId) (k : Nat) (hk : k < metas.length) :
    SlotFacts S.slots k hk :=
  slotFacts S.slots hk rfl

theorem LocalTxSetup.facts (S : LocalTxSetup c metas signers ix progId) (k : Nat) (hk : k < metas.length) :
    SlotFacts S.slots k hk :=
  slotFacts S.slots hk rfl

namespace SlotFacts

variable {b : TxSlotBundle c metas signers ix progId n} {k : Nat} {hk : k < n} (h : SlotFacts b k hk)
include h

private theorem sizeNat : (UInt64.ofNat (b.acct ⟨k, hk⟩).data.size).toNat = (b.acct ⟨k, hk⟩).data.size := by
  have := h.fits
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

private theorem mem_of :
    ∀ j : Nat, j < (UInt64.ofNat (b.acct ⟨k, hk⟩).data.size).toNat →
      byteArrayRead (b.acct ⟨k, hk⟩).data j = b.sPre.mem (AccountView.dataPtr (b.slotPtr k) + UInt64.ofNat j) := by
  intro j hj
  rw [h.sizeNat] at hj
  exact (h.data j hj).symm

/-- A field inside the account data: exact address arithmetic, no wrap, and above the stack. -/
theorem field {off : UInt64} {w : Nat} (fit : off.toNat + w ≤ (b.acct ⟨k, hk⟩).data.size) :
    (AccountView.dataPtr (b.slotPtr k) + off).toNat = (AccountView.dataPtr (b.slotPtr k)).toNat + off.toNat ∧
      (AccountView.dataPtr (b.slotPtr k) + off).toNat + w ≤ 2 ^ 64 ∧
      STACK_MEM_HI.toNat ≤ (AccountView.dataPtr (b.slotPtr k) + off).toNat :=
  h.dataSpan.field_noWrap (by simpa only [h.sizeNat] using fit)

/-- The 32-byte key field of the slot header is a valid span. -/
theorem keySpan : SpanValid (AccountView.keyPtr (b.slotPtr k)) 32 := by
  have hf := h.fits
  have ha := h.above
  have e : (AccountView.keyPtr (b.slotPtr k)).toNat = (b.slotPtr k).toNat + 8 :=
    u64_add_toNat_noWrap (b := ABI.accKeyOffset) (by
        change _ + 8 < _
        omega)
  rw [SpanValid, e]
  change _ ≤ _ + 8 ∧ _ + 8 + 32 < _
  omega

/-- A prefix of the account data is a valid span. -/
theorem spanValid {w : UInt64} (fit : w.toNat ≤ (b.acct ⟨k, hk⟩).data.size) :
    SpanValid (AccountView.dataPtr (b.slotPtr k)) w := by
  have span := h.dataSpan.2
  rw [h.sizeNat] at span
  exact ⟨h.dataSpan.1, by omega⟩

/-- A signer slot has a nonzero signer byte. -/
theorem signer_ne (hs : b.key ⟨k, hk⟩ ∈ signers) : b.sPre.readU8 (b.slotPtr k + ABI.accIsSignerOffset) ≠ 0 :=
  h.signer.mpr hs

/-- A writable slot has a nonzero writable byte. -/
theorem writable_ne (hw : metaIsWritable metas (b.key ⟨k, hk⟩) = true) :
    b.sPre.readU8 (b.slotPtr k + ABI.accIsWritableOffset) ≠ 0 :=
  h.writable.mpr hw

/-- The owner pointer of a slot reads the program ID when the account is owned by it. -/
theorem owned (ho : (b.acct ⟨k, hk⟩).owner = progId) :
    readPubkey b.sPre (AccountView.ownerPtr (b.slotPtr k)) = readPubkey b.sPre b.progIdPtr :=
  h.owner.trans (ho.trans b.lift_progId.symm)

theorem readU8 (off : UInt64) (fit : off.toNat + 1 ≤ (b.acct ⟨k, hk⟩).data.size) :
    b.sPre.readU8 (AccountView.dataPtr (b.slotPtr k) + off) = byteArrayRead (b.acct ⟨k, hk⟩).data off.toNat :=
  (rb_u8_of_mem h.mem_of (by simpa only [h.sizeNat] using fit)).symm

theorem readU16 (off : UInt64) (fit : off.toNat + 2 ≤ (b.acct ⟨k, hk⟩).data.size) :
    b.sPre.readU16 (AccountView.dataPtr (b.slotPtr k) + off) = byteArrayReadU16 (b.acct ⟨k, hk⟩).data off.toNat :=
  (rb_u16_of_mem h.mem_of h.dataSpan (by simpa only [h.sizeNat] using fit)).symm

theorem readU32 (off : UInt64) (fit : off.toNat + 4 ≤ (b.acct ⟨k, hk⟩).data.size) :
    b.sPre.readU32 (AccountView.dataPtr (b.slotPtr k) + off) = byteArrayReadU32 (b.acct ⟨k, hk⟩).data off.toNat :=
  (rb_u32_of_mem h.mem_of h.dataSpan (by simpa only [h.sizeNat] using fit)).symm

theorem readU64 (off : UInt64) (fit : off.toNat + 8 ≤ (b.acct ⟨k, hk⟩).data.size) :
    b.sPre.readU64 (AccountView.dataPtr (b.slotPtr k) + off) = byteArrayReadU64 (b.acct ⟨k, hk⟩).data off.toNat :=
  (rb_u64_of_mem h.mem_of h.dataSpan (by simpa only [h.sizeNat] using fit)).symm

theorem readPubkey (off : UInt64) (fit : off.toNat + 32 ≤ (b.acct ⟨k, hk⟩).data.size) :
    Verify.readPubkey b.sPre (AccountView.dataPtr (b.slotPtr k) + off) =
      byteArrayReadPubkey (b.acct ⟨k, hk⟩).data off.toNat :=
  (rb_pubkey_of_mem h.mem_of h.dataSpan (by simpa only [h.sizeNat] using fit)).symm

/-- Decode a typed record at the start of the account data. -/
theorem readStruct {α : Type} (codec : TypedStructCodec α)
    (fit : codec.size.toNat ≤ (b.acct ⟨k, hk⟩).data.size) :
    codec.read b.sPre (AccountView.dataPtr (b.slotPtr k)) = codec.readBytes (b.acct ⟨k, hk⟩).data := by
  have span := h.dataSpan.2
  rw [h.sizeNat] at span
  exact (codec.readBytes_eq ⟨h.dataSpan.1, by omega⟩ fun off hOff => (h.data off (by omega)).symm).symm

/-- The classic SPL Token `amount` (offset 64). -/
theorem splAmount (fit : 72 ≤ (b.acct ⟨k, hk⟩).data.size) :
    splBalance b.sPre (b.slotPtr k) = (b.acct ⟨k, hk⟩).splAmount :=
  h.readU64 SPL_TOKEN_AMOUNT_OFF fit

/-- The classic SPL Token `mint` (offset 0). -/
theorem splMint (fit : 32 ≤ (b.acct ⟨k, hk⟩).data.size) :
    Verify.splMint b.sPre (b.slotPtr k) = (b.acct ⟨k, hk⟩).splMint :=
  h.readPubkey SPL_TOKEN_MINT_OFF fit

/-- The classic SPL Token `owner`, i.e. the transfer authority (offset 32). -/
theorem splOwner (fit : 64 ≤ (b.acct ⟨k, hk⟩).data.size) :
    Verify.splOwner b.sPre (b.slotPtr k) = (b.acct ⟨k, hk⟩).splOwner :=
  h.readPubkey SPL_TOKEN_OWNER_OFF fit

/-- The classic SPL Token `state` byte (offset 108). -/
theorem splState (fit : 109 ≤ (b.acct ⟨k, hk⟩).data.size) :
    Verify.splState b.sPre (b.slotPtr k) = (b.acct ⟨k, hk⟩).splState :=
  h.readU8 SPL_TOKEN_STATE_OFF fit

end SlotFacts

/-- The defaulted view of a present account. -/
theorem acctOrEmpty_of_lookup {c : Chain} {key : Pubkey} {a : ChainAcct} (ha : c.accts key = some a) :
    c.acctOrEmpty key = a := by
  unfold Chain.acctOrEmpty
  rw [ha]

/-- The serialized view of a slot whose database entry is `a`. -/
theorem acct_of_lookup {b : TxSlotBundle c metas signers ix progId n} {i : Fin n} {a : ChainAcct}
    (ha : c.accts (b.key i) = some a) : b.acct i = a := by
  unfold TxSlotBundle.acct Chain.acctOrEmpty
  rw [ha]

end Facts

/-! ### 4. Account shape -/

/-- Account metadata that a data-only transaction never changes. -/
structure AcctShape (a a' : ChainAcct) : Prop where
  owner : a'.owner = a.owner
  executable : a'.executable = a.executable
  size : a'.data.size = a.data.size

namespace AcctShape

theorem refl (a : ChainAcct) : AcctShape a a := ⟨rfl, rfl, rfl⟩

theorem trans {a a' a'' : ChainAcct} (h₁ : AcctShape a a') (h₂ : AcctShape a' a'') : AcctShape a a'' :=
  ⟨h₂.owner.trans h₁.owner, h₂.executable.trans h₁.executable, h₂.size.trans h₁.size⟩

end AcctShape

/-- Data bounds transfer along account shapes. -/
theorem bounded_of_shape {c c' : Chain} (hc : ChainDataBounded c)
    (shape : ∀ key, AcctShape (c.acctOrEmpty key) (c'.acctOrEmpty key)) : ChainDataBounded c' := by
  intro key a ha
  have hs := (shape key).size
  have post : c'.acctOrEmpty key = a := acctOrEmpty_of_lookup ha
  rw [post] at hs
  rw [hs]
  unfold Chain.acctOrEmpty
  cases hOld : c.accts key with
  | none => exact Nat.zero_le _
  | some old => exact hc key old hOld

/-! ### 5. Constructive step -/

section Step

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
  {progId : Pubkey} {P : AgavePolicy} {prog : SvmProgram} {dirty : List (Fin metas.length)} {t : SvmState}

/-- The committed result of one constructive target transaction. -/
structure StepPost (P : AgavePolicy) (progId : Pubkey) (prog : SvmProgram)
    (S : ChainTxSetup c metas signers ix progId) (dirty : List (Fin metas.length)) (t : SvmState) :
    Prop where
  step : P.Step progId prog c (commitTx c metas signers t) signers
  exec : executeChainTxn c progId prog metas signers ix = commitTx c metas signers t
  view : CleanView S.slots dirty t
  readback : ∀ i ∈ dirty, SlotReadback S.slots t i
  lamports_all : ∀ key,
    ((commitTx c metas signers t).acctOrEmpty key).lamports = (c.acctOrEmpty key).lamports

/-- Lift a successful run whose writes stay in the stack and the dirty slots' data to the
    committed Agave transaction. -/
theorem constructive_agave_step (S : ChainTxSetup c metas signers ix progId) (signed : P.Signed signers)
    (run : prog ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () t)
    (frame : MemStackOr (serializeTx c metas signers ix progId) t (dirtyData S.slots dirty))
    (writable : ∀ i ∈ dirty, metaIsWritable metas (S.slots.key i) = true)
    (dirtyLive : ∀ i ∈ dirty, (S.slots.acct i).lamports ≠ 0)
    (live : ∀ key, metaIsWritable metas key = true → ∀ a, c.accts key = some a → a.lamports ≠ 0) :
    StepPost P progId prog S dirty t :=
  have lifted := lift_data_open (b := S.slots) rfl frame
    (fun i hi => S.writableSlot (writable i hi)) dirtyLive live
  have lamAll : ∀ key,
      ((commitTx c metas signers t).acctOrEmpty key).lamports = (c.acctOrEmpty key).lamports := by
    intro key
    by_cases hk : key ∈ dirtyKeys S.slots dirty
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hk
      have hw := S.writableSlot (writable i hi)
      exact (readback_of_header hw (dirtyLive i hi)
        (S.slots.hdr_unchanged_of_inDirtyDataSlots frame hw.1)).2
    · exact congrArg ChainAcct.lamports (lifted.1 key hk)
  ⟨AgaveConstructiveStep.target_of_ok S.slots signed run,
    ChainLiveness.executeChainTxn_of_ok c progId prog metas signers ix run, lifted.1, lifted.2, lamAll⟩

/-- The `StepFrame` form (`AccountFrameAuto`, any stack budget). -/
theorem constructive_agave_step_of_stepFrame (S : ChainTxSetup c metas signers ix progId)
    (signed : P.Signed signers) {k : Nat}
    (run : prog ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () t)
    (frame : StepFrame (dirtyData S.slots dirty) k (serializeTx c metas signers ix progId) t)
    (writable : ∀ i ∈ dirty, metaIsWritable metas (S.slots.key i) = true)
    (dirtyLive : ∀ i ∈ dirty, (S.slots.acct i).lamports ≠ 0)
    (live : ∀ key, metaIsWritable metas key = true → ∀ a, c.accts key = some a → a.lamports ≠ 0) :
    StepPost P progId prog S dirty t :=
  constructive_agave_step S signed run (frame.to_memStackOr (Nat.le_refl _)) writable dirtyLive live

/-- The `ExecFramed` form produced by `svm_fwd` certificates. -/
theorem constructive_agave_step_of_execFramed (S : ChainTxSetup c metas signers ix progId)
    (signed : P.Signed signers) {Post : Unit → SvmState → Prop}
    (exec : ExecAuto.ExecFramed (prog ACC_MEM_LO) (serializeTx c metas signers ix progId)
      (dirtyData S.slots dirty) Post)
    (writable : ∀ i ∈ dirty, metaIsWritable metas (S.slots.key i) = true)
    (dirtyLive : ∀ i ∈ dirty, (S.slots.acct i).lamports ≠ 0)
    (live : ∀ key, metaIsWritable metas key = true → ∀ a, c.accts key = some a → a.lamports ≠ 0) :
    ∃ t, StepPost P progId prog S dirty t ∧ Post () t := by
  obtain ⟨⟨⟩, t, run, mem, _, post⟩ := exec
  exact ⟨t, constructive_agave_step S signed run mem writable dirtyLive live, post⟩

/-- The `TxExecution` form (rich `svm_fwd` certificates, including CPIs that move the stack), whose
    footprint `W` (e.g. `ConstructiveAuto.transferBalanceWrites`) lies in the dirty slots' data. -/
theorem constructive_agave_step_of_txExecution (S : ChainTxSetup c metas signers ix progId)
    (signed : P.Signed signers) {W : Ptr → Prop} {Post : Unit → SvmState → Prop}
    (exec : TxForward.TxExecution W (prog ACC_MEM_LO) (serializeTx c metas signers ix progId) Post)
    (footprint : ∀ x, W x → dirtyData S.slots dirty x)
    (writable : ∀ i ∈ dirty, metaIsWritable metas (S.slots.key i) = true)
    (dirtyLive : ∀ i ∈ dirty, (S.slots.acct i).lamports ≠ 0)
    (live : ∀ key, metaIsWritable metas key = true → ∀ a, c.accts key = some a → a.lamports ≠ 0) :
    ∃ t, StepPost P progId prog S dirty t ∧ Post () t := by
  obtain ⟨⟨⟩, t, cert, post⟩ := exec
  exact ⟨t, constructive_agave_step S signed cert.run (cert.mem.weaken footprint) writable dirtyLive live, post⟩

/-- A data-only frame preserves the header of every live writable slot, including clean writable slots. -/
theorem fwd_commitTx_readback {n : Nat} {b : TxSlotBundle c metas signers ix progId n}
    {written : List (Fin n)} (frame : MemStackOr b.sPre t (dirtyData b written))
    {i : Fin n} (hw : WritableSlot b i) (hLive : (b.acct i).lamports ≠ 0) : SlotReadback b t i :=
  (readback_of_header hw hLive (b.hdr_unchanged_of_inDirtyDataSlots frame hw.1)).1

/-- The successful transaction and its data footprint, suitable for a second local setup. -/
structure LocalStepPost (P : AgavePolicy) (progId : Pubkey) (prog : SvmProgram)
    (S : LocalTxSetup c metas signers ix progId) (dirty : List (Fin metas.length)) (t : SvmState) : Prop where
  step : P.Step progId prog c (commitTx c metas signers t) signers
  exec : executeChainTxn c progId prog metas signers ix = commitTx c metas signers t
  frame : MemStackOr S.slots.sPre t (dirtyData S.slots dirty)
  writable : ∀ i ∈ dirty, metaIsWritable metas (S.slots.key i) = true
  live : ∀ i : Fin metas.length, metaIsWritable metas (S.slots.key i) = true → (S.slots.acct i).lamports ≠ 0

/-- Commit a successful execution from locally bounded serialized accounts. -/
theorem constructive_local_step (S : LocalTxSetup c metas signers ix progId) (signed : P.Signed signers)
    (run : prog ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () t)
    (frame : MemStackOr S.slots.sPre t (dirtyData S.slots dirty))
    (writable : ∀ i ∈ dirty, metaIsWritable metas (S.slots.key i) = true)
    (live : ∀ i : Fin metas.length, metaIsWritable metas (S.slots.key i) = true → (S.slots.acct i).lamports ≠ 0) :
    LocalStepPost P progId prog S dirty t :=
  ⟨AgaveConstructiveStep.target_of_ok S.slots signed run,
    ChainLiveness.executeChainTxn_of_ok c progId prog metas signers ix run, frame, writable, live⟩

/-- Local analogue of `constructive_agave_step`. -/
theorem constructive_agave_step_local (S : LocalTxSetup c metas signers ix progId) (signed : P.Signed signers)
    (run : prog ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () t)
    (frame : MemStackOr S.slots.sPre t (dirtyData S.slots dirty))
    (writable : ∀ i ∈ dirty, metaIsWritable metas (S.slots.key i) = true)
    (live : ∀ i : Fin metas.length, metaIsWritable metas (S.slots.key i) = true → (S.slots.acct i).lamports ≠ 0) :
    LocalStepPost P progId prog S dirty t :=
  constructive_local_step S signed run frame writable live

theorem constructive_local_step_of_stepFrame (S : LocalTxSetup c metas signers ix progId)
    (signed : P.Signed signers) {k : Nat}
    (run : prog ACC_MEM_LO S.slots.sPre = .ok () t)
    (frame : StepFrame (dirtyData S.slots dirty) k S.slots.sPre t)
    (writable : ∀ i ∈ dirty, metaIsWritable metas (S.slots.key i) = true)
    (live : ∀ i : Fin metas.length, metaIsWritable metas (S.slots.key i) = true → (S.slots.acct i).lamports ≠ 0) :
    LocalStepPost P progId prog S dirty t :=
  constructive_local_step S signed run (frame.to_memStackOr (Nat.le_refl _)) writable live

theorem constructive_local_step_of_execFramed (S : LocalTxSetup c metas signers ix progId)
    (signed : P.Signed signers) {Post : Unit → SvmState → Prop}
    (exec : ExecAuto.ExecFramed (prog ACC_MEM_LO) S.slots.sPre (dirtyData S.slots dirty) Post)
    (writable : ∀ i ∈ dirty, metaIsWritable metas (S.slots.key i) = true)
    (live : ∀ i : Fin metas.length, metaIsWritable metas (S.slots.key i) = true → (S.slots.acct i).lamports ≠ 0) :
    ∃ t, LocalStepPost P progId prog S dirty t ∧ Post () t := by
  obtain ⟨⟨⟩, t, run, frame, _, post⟩ := exec
  exact ⟨t, constructive_local_step S signed run frame writable live, post⟩

theorem constructive_local_step_of_txExecution (S : LocalTxSetup c metas signers ix progId)
    (signed : P.Signed signers) {W : Ptr → Prop} {Post : Unit → SvmState → Prop}
    (exec : TxForward.TxExecution W (prog ACC_MEM_LO) S.slots.sPre Post)
    (footprint : ∀ x, W x → dirtyData S.slots dirty x)
    (writable : ∀ i ∈ dirty, metaIsWritable metas (S.slots.key i) = true)
    (live : ∀ i : Fin metas.length, metaIsWritable metas (S.slots.key i) = true → (S.slots.acct i).lamports ≠ 0) :
    ∃ t, LocalStepPost P progId prog S dirty t ∧ Post () t := by
  obtain ⟨⟨⟩, t, cert, post⟩ := exec
  exact ⟨t, constructive_local_step S signed cert.run (cert.mem.weaken footprint) writable live, post⟩

/-- Preserve the exact database entry of any key absent from the meta list. -/
theorem lookup_of_not_meta {key : Pubkey} (out : key ∉ metas.map TxAccMeta.key) :
    (commitTx c metas signers t).accts key = c.accts key := by
  apply commitTx_readOnly_eq
  apply Bool.eq_false_iff.mpr
  intro hw
  obtain ⟨m, hm, h⟩ := List.any_eq_true.mp hw
  exact out (List.mem_map.mpr ⟨m, hm, beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1⟩)

/-- Owner, executable bit and data length of every account survive a commit whose written slots read back. -/
theorem shape_of_readbacks {n : Nat} {b : TxSlotBundle c metas signers ix progId n}
    {written : List (Fin n)} (view : CleanView b written t) (reads : ∀ i ∈ written, SlotReadback b t i)
    (key : Pubkey) : AcctShape (c.acctOrEmpty key) ((commitTx c metas signers t).acctOrEmpty key) := by
  by_cases hk : key ∈ dirtyKeys b written
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hk
    have r := reads i hi
    exact ⟨r.owner_eq, r.executable_eq, r.data_size_eq⟩
  · rw [view key hk]
    exact AcctShape.refl _

namespace LocalStepPost

variable {S : LocalTxSetup c metas signers ix progId} (p : LocalStepPost P progId prog S dirty t)
include p

theorem readback {i : Fin metas.length} (hw : metaIsWritable metas (S.slots.key i) = true) :
    SlotReadback S.slots t i :=
  fwd_commitTx_readback p.frame (S.writableSlot hw) (p.live i hw)

theorem view : CleanView S.slots dirty t :=
  (lift_data_open (b := S.slots) rfl p.frame (fun i hi => S.writableSlot (p.writable i hi))
    (fun i hi => p.live i (p.writable i hi)) (fun key hw a ha => by
      obtain ⟨j, hj, hkj, _⟩ := commitTx_writable_slot c metas signers t hw
      have hL := p.live ⟨j, hj⟩ (by
        dsimp only [TxSlotBundle.key, TxSlotBundle.accMeta]
        exact hkj ▸ hw)
      unfold TxSlotBundle.acct TxSlotBundle.key TxSlotBundle.accMeta Chain.acctOrEmpty at hL
      simpa [hkj, ha] using hL)).1

theorem lamports_eq {i : Fin metas.length} (hw : metaIsWritable metas (S.slots.key i) = true) :
    ((commitTx c metas signers t).acctOrEmpty (S.slots.key i)).lamports = (S.slots.acct i).lamports :=
  (readback_of_header (S.writableSlot hw) (p.live i hw)
    (S.slots.hdr_unchanged_of_inDirtyDataSlots p.frame (S.writableSlot hw).1)).2

theorem shape (key : Pubkey) : AcctShape (c.acctOrEmpty key) ((commitTx c metas signers t).acctOrEmpty key) :=
  shape_of_readbacks p.view (fun i hi => p.readback (p.writable i hi)) key

omit p in
/-- Preserve the exact database entry of any key absent from the meta list. -/
theorem lookup (_post : LocalStepPost P progId prog S dirty t) {key : Pubkey} (out : key ∉ metas.map TxAccMeta.key) :
    (commitTx c metas signers t).accts key = c.accts key :=
  lookup_of_not_meta out

/-- A database witness and its exact decoded record. The slot can have been absent at input. -/
theorem readStruct {i : Fin metas.length} (hw : metaIsWritable metas (S.slots.key i) = true)
    (key : Pubkey) {α : Type} (codec : TypedStructCodec α) (fit : codec.size.toNat ≤ (S.slots.acct i).data.size)
    (hk : S.slots.key i = key := by rfl) :
    ∃ a, (commitTx c metas signers t).accts key = some a ∧
      codec.readBytes a.data = codec.read t (S.slots.dataPtr i.val) := by
  have r := p.readback hw
  subst key
  exact ⟨_, r.lookup, r.readStruct codec fit⟩

/-- A database witness with exact element readbacks across the entire fixed-stride array. -/
theorem readArray {i : Fin metas.length} (hw : metaIsWritable metas (S.slots.key i) = true)
    (key : Pubkey) (L : TypedArrayAuto.ArrayLayout) {α : Type} (codec : TypedStructCodec α)
    (fit : L.totalSize ≤ (S.slots.acct i).data.size) (stride : codec.size.toNat ≤ L.stride)
    (hk : S.slots.key i = key := by rfl) :
    ∃ a, (commitTx c metas signers t).accts key = some a ∧ ∀ j < L.cap,
      L.readBytes codec a.data j = codec.read t (L.elemPtr (S.slots.dataPtr i.val) j) := by
  have r := p.readback hw
  subst key
  exact ⟨_, r.lookup, fun _ hj => (TypedArrayAuto.StructArrayLens.slotReadback_codec codec r fit stride hj).symm⟩

end LocalStepPost

private theorem lookup_of_acctOrEmpty_eq {c c' : Chain} {key : Pubkey} {a : ChainAcct}
    (v : c'.acctOrEmpty key = c.acctOrEmpty key) (ha : c.accts key = some a) (hLam : a.lamports ≠ 0) :
    c'.accts key = some a := by
  unfold Chain.acctOrEmpty at v
  rw [ha] at v
  cases hc' : c'.accts key with
  | none =>
    rw [hc'] at v
    exact absurd (congrArg ChainAcct.lamports v).symm hLam
  | some a' =>
    rw [hc'] at v
    exact congrArg some v

namespace StepPost

variable {S : ChainTxSetup c metas signers ix progId} (p : StepPost P progId prog S dirty t)
include p

omit p in
/-- The committed chain keeps the slot. -/
theorem slot_eq : (commitTx c metas signers t).slot = c.slot := rfl

/-- Owner, executable bit and data length of every account are unchanged. -/
theorem shape (key : Pubkey) :
    AcctShape (c.acctOrEmpty key) ((commitTx c metas signers t).acctOrEmpty key) :=
  shape_of_readbacks p.view p.readback key

/-- The committed chain still satisfies `ChainDataBounded`. -/
theorem bounded : ChainDataBounded (commitTx c metas signers t) :=
  bounded_of_shape S.bounded p.shape

/-- An untouched live present account is committed bit-for-bit unchanged. -/
theorem lookup {key : Pubkey} {a : ChainAcct} (hk : key ∉ dirtyKeys S.slots dirty)
    (ha : c.accts key = some a) (hLam : a.lamports ≠ 0) :
    (commitTx c metas signers t).accts key = some a :=
  lookup_of_acctOrEmpty_eq (p.view key hk) ha hLam

/-- Every untouched account that is live-present or read-only keeps its exact database entry. -/
theorem lookup_eq {key : Pubkey} (hk : key ∉ dirtyKeys S.slots dirty)
    (h : (∃ a, c.accts key = some a ∧ a.lamports ≠ 0) ∨ metaIsWritable metas key = false) :
    (commitTx c metas signers t).accts key = c.accts key := by
  rcases h with ⟨a, ha, hLam⟩ | h
  · rw [ha]
    exact p.lookup hk ha hLam
  · exact commitTx_readOnly_eq c metas signers t h

/-! Readers name the committed account by a plain key (`hk : S.slots.key i = key`, `rfl` by default),
so facts of consecutive transactions chain without comparing bundles of different chains. -/

/-- A dirty slot is present in the committed database. -/
theorem present {i : Fin metas.length} (hi : i ∈ dirty) (key : Pubkey) (hk : S.slots.key i = key := by rfl) :
    (commitTx c metas signers t).accts key = some ((commitTx c metas signers t).acctOrEmpty key) :=
  hk ▸ (p.readback i hi).lookup

/-- The committed data of a dirty slot. -/
theorem data_eq {i : Fin metas.length} (hi : i ∈ dirty) (key : Pubkey) (hk : S.slots.key i = key := by rfl) :
    ((commitTx c metas signers t).acctOrEmpty key).data =
      readByteArray t (AccountView.dataPtr (S.slots.slotPtr i)) (S.slots.acct i).data.size :=
  hk ▸ (p.readback i hi).data_eq

/-- Decode a typed record from a dirty slot's committed data. -/
theorem readStruct {i : Fin metas.length} (hi : i ∈ dirty) (key : Pubkey) {α : Type} (codec : TypedStructCodec α)
    (fit : codec.size.toNat ≤ (S.slots.acct i).data.size) (hk : S.slots.key i = key := by rfl) :
    codec.readBytes ((commitTx c metas signers t).acctOrEmpty key).data =
      codec.read t (AccountView.dataPtr (S.slots.slotPtr i)) :=
  hk ▸ (p.readback i hi).readStruct codec fit

theorem readU8 {i : Fin metas.length} (hi : i ∈ dirty) (key : Pubkey) (off : UInt64)
    (fit : off.toNat + 1 ≤ (S.slots.acct i).data.size) (hk : S.slots.key i = key := by rfl) :
    byteArrayRead ((commitTx c metas signers t).acctOrEmpty key).data off.toNat =
      t.readU8 (AccountView.dataPtr (S.slots.slotPtr i) + off) :=
  hk ▸ TxForward.commitSlot_readU8 (p.readback i hi) fit

theorem readU32 {i : Fin metas.length} (hi : i ∈ dirty) (key : Pubkey) (off : UInt64)
    (fit : off.toNat + 4 ≤ (S.slots.acct i).data.size) (hk : S.slots.key i = key := by rfl) :
    byteArrayReadU32 ((commitTx c metas signers t).acctOrEmpty key).data off.toNat =
      t.readU32 (AccountView.dataPtr (S.slots.slotPtr i) + off) :=
  hk ▸ TxForward.commitSlot_readU32 (p.readback i hi) fit

theorem readU64 {i : Fin metas.length} (hi : i ∈ dirty) (key : Pubkey) (off : UInt64)
    (fit : off.toNat + 8 ≤ (S.slots.acct i).data.size) (hk : S.slots.key i = key := by rfl) :
    byteArrayReadU64 ((commitTx c metas signers t).acctOrEmpty key).data off.toNat =
      t.readU64 (AccountView.dataPtr (S.slots.slotPtr i) + off) :=
  hk ▸ TxForward.commitSlot_readU64 (p.readback i hi) fit

theorem readPubkey {i : Fin metas.length} (hi : i ∈ dirty) (key : Pubkey) (off : UInt64)
    (fit : off.toNat + 32 ≤ (S.slots.acct i).data.size) (hk : S.slots.key i = key := by rfl) :
    byteArrayReadPubkey ((commitTx c metas signers t).acctOrEmpty key).data off.toNat =
      Verify.readPubkey t (AccountView.dataPtr (S.slots.slotPtr i) + off) :=
  hk ▸ TxForward.commitSlot_readPubkey (p.readback i hi) fit

/-- The committed SPL Token `amount` of a dirty token slot. -/
theorem splAmount {i : Fin metas.length} (hi : i ∈ dirty) (key : Pubkey) (fit : 72 ≤ (S.slots.acct i).data.size)
    (hk : S.slots.key i = key := by rfl) :
    ((commitTx c metas signers t).acctOrEmpty key).splAmount = splBalance t (S.slots.slotPtr i) :=
  p.readU64 hi key SPL_TOKEN_AMOUNT_OFF fit hk

end StepPost

end Step

/-! ### 6. Constructive chain traces -/

/-- Advance the clock slot without touching accounts. -/
def advanceSlot (c : Chain) (slot : UInt64) : Chain := { c with slot := slot }

/-- A trace carrying exact database equality outside its transaction keys and sizes for the next setup. -/
structure ConstructiveLocalTrace (P : AgavePolicy) (progId : Pubkey) (prog : SvmProgram)
    (touched : List Pubkey) (c c' : Chain) : Prop where
  trace : P.Trace progId prog c c'
  slotLe : c.slot.toNat ≤ c'.slot.toNat
  lookup : ∀ key ∉ touched, c'.accts key = c.accts key
  shape : ∀ key, AcctShape (c.acctOrEmpty key) (c'.acctOrEmpty key)

namespace ConstructiveLocalTrace

variable {P : AgavePolicy} {pid : Pubkey} {prog : SvmProgram} {ks js : List Pubkey} {c₀ c c' : Chain}

theorem refl : ConstructiveLocalTrace P pid prog [] c c :=
  ⟨.refl c, Nat.le_refl _, fun _ _ => rfl, fun k => AcctShape.refl (c.acctOrEmpty k)⟩

theorem trans (h : ConstructiveLocalTrace P pid prog ks c₀ c) (g : ConstructiveLocalTrace P pid prog js c c') :
    ConstructiveLocalTrace P pid prog (ks ++ js) c₀ c' :=
  ⟨h.trace.trans g.trace, Nat.le_trans h.slotLe g.slotLe,
    fun k hk => (g.lookup k fun hj => hk (List.mem_append_right _ hj)).trans
      (h.lookup k fun hi => hk (List.mem_append_left _ hi)),
    fun k => (h.shape k).trans (g.shape k)⟩

theorem tick {slot : UInt64} (hs : c.slot.toNat ≤ slot.toNat) :
    ConstructiveLocalTrace P pid prog [] c (advanceSlot c slot) :=
  ⟨.single (ProgramAgaveStep.tick hs rfl), hs, fun _ _ => rfl, fun k => AcctShape.refl (c.acctOrEmpty k)⟩

/-- Transport any next transaction's local setup, even when its account list changes. -/
theorem setup (h : ConstructiveLocalTrace P pid prog ks c c') {ms sg ix nextPid}
    (S : LocalTxSetup c ms sg ix nextPid) : LocalTxSetup c' ms sg ix nextPid :=
  ⟨fun m hm => (h.shape m.key).size ▸ S.sizes m hm, S.count, S.packet, S.keys⟩

end ConstructiveLocalTrace

theorem LocalStepPost.chain {c ms sg ix pid P prog dirty t} {S : LocalTxSetup c ms sg ix pid}
    (p : LocalStepPost P pid prog S dirty t) :
    ConstructiveLocalTrace P pid prog (ms.map TxAccMeta.key) c (commitTx c ms sg t) :=
  ⟨.single p.step, Nat.le_refl _, fun _ => p.lookup, p.shape⟩

theorem ConstructiveLocalTrace.snoc {c₀ c ks ms sg ix pid P prog dirty t} {S : LocalTxSetup c ms sg ix pid}
    (h : ConstructiveLocalTrace P pid prog ks c₀ c) (p : LocalStepPost P pid prog S dirty t) :
    ConstructiveLocalTrace P pid prog (ks ++ ms.map TxAccMeta.key) c₀ (commitTx c ms sg t) :=
  h.trans p.chain

/-- A `ProgramAgaveTrace` that carries data bounds, slot monotonicity, the unchanged view of every
    untouched key, account presence and account shape. -/
structure ConstructiveChainTrace (P : AgavePolicy) (progId : Pubkey) (prog : SvmProgram)
    (touched : List Pubkey) (c c' : Chain) : Prop where
  trace : P.Trace progId prog c c'
  bounded : ChainDataBounded c'
  slotLe : c.slot.toNat ≤ c'.slot.toNat
  view : ∀ key ∉ touched, c'.acctOrEmpty key = c.acctOrEmpty key
  shape : ∀ key, AcctShape (c.acctOrEmpty key) (c'.acctOrEmpty key)
  present : ∀ key a, c.accts key = some a → a.lamports ≠ 0 → ∃ a', c'.accts key = some a' ∧ a'.lamports ≠ 0

namespace ConstructiveChainTrace

variable {P : AgavePolicy} {progId : Pubkey} {prog : SvmProgram} {touched t₁ t₂ : List Pubkey}
  {c c₀ c₁ c₂ : Chain}

/-- The empty trace. -/
theorem refl (hc : ChainDataBounded c) : ConstructiveChainTrace P progId prog [] c c :=
  ⟨.refl c, hc, Nat.le_refl _, fun _ _ => rfl, fun _ => AcctShape.refl _, fun _ _ ha hLam => ⟨_, ha, hLam⟩⟩

/-- Concatenate two traces. The touched keys accumulate. -/
theorem trans (h₁ : ConstructiveChainTrace P progId prog t₁ c₀ c₁)
    (h₂ : ConstructiveChainTrace P progId prog t₂ c₁ c₂) :
    ConstructiveChainTrace P progId prog (t₁ ++ t₂) c₀ c₂ :=
  ⟨h₁.trace.trans h₂.trace, h₂.bounded, Nat.le_trans h₁.slotLe h₂.slotLe,
    fun key hk => (h₂.view key fun m => hk (List.mem_append_right _ m)).trans
      (h₁.view key fun m => hk (List.mem_append_left _ m)),
    fun key => (h₁.shape key).trans (h₂.shape key),
    fun key a ha hLam =>
      let ⟨a₁, ha₁, hl₁⟩ := h₁.present key a ha hLam
      h₂.present key a₁ ha₁ hl₁⟩

/-- Enlarge the touched set. -/
theorem widen (h : ConstructiveChainTrace P progId prog t₁ c c') (sub : ∀ k ∈ t₁, k ∈ t₂) :
    ConstructiveChainTrace P progId prog t₂ c c' :=
  ⟨h.trace, h.bounded, h.slotLe, fun key hk => h.view key fun m => hk (sub key m), h.shape, h.present⟩

/-- A slot advance with unchanged accounts (`ProgramAgaveStep.tick`). -/
theorem tick (hc : ChainDataBounded c) {slot : UInt64} (hs : c.slot.toNat ≤ slot.toNat) :
    ConstructiveChainTrace P progId prog [] c (advanceSlot c slot) :=
  ⟨.single (ProgramAgaveStep.tick hs rfl), hc, hs, fun _ _ => rfl, fun _ => AcctShape.refl _,
    fun _ _ ha hLam => ⟨_, ha, hLam⟩⟩

/-- Append a slot advance. -/
theorem snocTick (h : ConstructiveChainTrace P progId prog touched c₀ c) {slot : UInt64}
    (hs : c.slot.toNat ≤ slot.toNat) : ConstructiveChainTrace P progId prog touched c₀ (advanceSlot c slot) := by
  simpa using h.trans (tick (P := P) (progId := progId) (prog := prog) h.bounded hs)

/-- An untouched live present account keeps its exact database entry. -/
theorem lookup (h : ConstructiveChainTrace P progId prog touched c c') {key : Pubkey} {a : ChainAcct}
    (hk : key ∉ touched) (ha : c.accts key = some a) (hLam : a.lamports ≠ 0) :
    c'.accts key = some a :=
  lookup_of_acctOrEmpty_eq (h.view key hk) ha hLam

/-- A live present account stays present with the same owner, executable bit and data length. -/
theorem lookup_some (h : ConstructiveChainTrace P progId prog touched c c') {key : Pubkey} {a : ChainAcct}
    (ha : c.accts key = some a) (hLam : a.lamports ≠ 0) :
    ∃ a', c'.accts key = some a' ∧ AcctShape a a' := by
  obtain ⟨a', ha', _⟩ := h.present key a ha hLam
  have s := h.shape key
  unfold Chain.acctOrEmpty at s
  simp only [ha, ha'] at s
  exact ⟨a', ha', s⟩

/-- The setup of the next transaction: the trace already supplies `ChainDataBounded`. -/
theorem setup (h : ConstructiveChainTrace P progId prog touched c₀ c) {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {pid : Pubkey} (count : metas.length ≤ MAX_TX_ACCOUNTS)
    (packet : ix.size ≤ PACKET_DATA_SIZE) (keys : (metas.map TxAccMeta.key).Nodup) :
    ChainTxSetup c metas signers ix pid :=
  ⟨h.bounded, count, packet, keys⟩

end ConstructiveChainTrace

namespace StepPost

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
  {progId : Pubkey} {P : AgavePolicy} {prog : SvmProgram} {dirty : List (Fin metas.length)} {t : SvmState}
  {S : ChainTxSetup c metas signers ix progId}

/-- One constructive transaction as a chain trace. -/
theorem chain (p : StepPost P progId prog S dirty t) :
    ConstructiveChainTrace P progId prog (dirtyKeys S.slots dirty) c (commitTx c metas signers t) :=
  ⟨.single p.step, p.bounded, Nat.le_refl _, p.view, p.shape, fun key a ha hLam => by
    have hLam' : ((commitTx c metas signers t).acctOrEmpty key).lamports ≠ 0 := by
      rw [p.lamports_all]
      simpa [Chain.acctOrEmpty, ha] using hLam
    cases hc' : (commitTx c metas signers t).accts key with
    | none =>
      unfold Chain.acctOrEmpty at hLam'
      rw [hc'] at hLam'
      exact absurd rfl hLam'
    | some a' =>
      exact ⟨a', rfl, by simpa [Chain.acctOrEmpty, hc'] using hLam'⟩⟩

end StepPost

namespace ConstructiveChainTrace

variable {P : AgavePolicy} {progId : Pubkey} {prog : SvmProgram} {touched : List Pubkey} {c₀ c : Chain}
  {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {dirty : List (Fin metas.length)}
  {t : SvmState} {S : ChainTxSetup c metas signers ix progId}

/-- Append a constructive transaction. -/
theorem snoc (h : ConstructiveChainTrace P progId prog touched c₀ c) (p : StepPost P progId prog S dirty t) :
    ConstructiveChainTrace P progId prog (touched ++ dirtyKeys S.slots dirty) c₀ (commitTx c metas signers t) :=
  h.trans p.chain

end ConstructiveChainTrace

/-! ### 7. Composition tactics -/

/-- A proof that can be read as a `ConstructiveChainTrace` (a trace or a `StepPost`). -/
class ChainPiece (h : Prop) (P : outParam AgavePolicy) (progId : outParam Pubkey) (prog : outParam SvmProgram)
    (touched : outParam (List Pubkey)) (c c' : outParam Chain) : Prop where
  toTrace : h → ConstructiveChainTrace P progId prog touched c c'

instance {P : AgavePolicy} {progId : Pubkey} {prog : SvmProgram} {touched : List Pubkey} {c c' : Chain} :
    ChainPiece (ConstructiveChainTrace P progId prog touched c c') P progId prog touched c c' :=
  ⟨id⟩

instance {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    {P : AgavePolicy} {prog : SvmProgram} {dirty : List (Fin metas.length)} {t : SvmState}
    {S : ChainTxSetup c metas signers ix progId} :
    ChainPiece (StepPost P progId prog S dirty t) P progId prog (dirtyKeys S.slots dirty) c
      (commitTx c metas signers t) :=
  ⟨StepPost.chain⟩

/-- Read a chain piece as a trace. -/
theorem ChainPiece.lift {h : Prop} {P : AgavePolicy} {progId : Pubkey} {prog : SvmProgram}
    {touched : List Pubkey} {c c' : Chain} [inst : ChainPiece h P progId prog touched c c'] (x : h) :
    ConstructiveChainTrace P progId prog touched c c' :=
  inst.toTrace x

/-- Close `∀ k ∈ t₁, k ∈ t₂` between touched-key lists. -/
macro "svm_touched_sub" : tactic =>
  `(tactic| (intro k hk
             simp only [dirtyKeys, List.map_cons, List.map_nil, List.mem_append, List.mem_cons,
               List.not_mem_nil, or_false, false_or, List.nil_append, List.append_nil] at hk ⊢
             first | assumption | grind))

/-- Compose constructive transactions, slot advances and traces into one `ConstructiveChainTrace`
    (or its `ProgramAgaveTrace`), widening the touched set when the goal names a larger one. -/
macro "svm_agave_chain" " [" ps:term,+ "]" : tactic => do
  let ps := ps.getElems
  let mut acc ← `(ChainPiece.lift $(ps[0]!))
  for p in ps[1:] do
    acc ← `(ConstructiveChainTrace.trans $acc (ChainPiece.lift $p))
  `(tactic| first
    | exact $acc
    | exact ($acc).trace
    | exact ($acc).widen (by svm_touched_sub))

/-- Forward-execute a handler from the serialized pre-state of a setup. The pre-state and the
    instruction slice are first made opaque (`generalize … at *`), so branch and guard selection
    keeps `serializeTx` opaque. State the needed facts (and rule instances such as
    `TxForward.fwd_parse6 S.slots _`) as hypotheses before calling it. -/
macro "svm_chain_fwd " S:term : tactic =>
  `(tactic| (try generalize TxSlotBundle.sPre ($S).slots = sPre at *
             try generalize TxBuilderAuto.ixSlice ($S).slots = ixs at *
             svm_fwd))

macro "svm_chain_fwd " S:term " using " "[" rules:term,* "]" : tactic =>
  `(tactic| (try generalize TxSlotBundle.sPre ($S).slots = sPre at *
             try generalize TxBuilderAuto.ixSlice ($S).slots = ixs at *
             svm_fwd using [$rules,*]))

/-- Close `∀ i ∈ [⟨k₁, _⟩, …], metaIsWritable metas (S.slots.key i) = true` for literal metas whose
    listed entries are writable. -/
macro "svm_slots_writable" : tactic =>
  `(tactic| (simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, imp_true_iff, and_true,
               forall_const]
             repeat' apply And.intro
             all_goals exact ChainLiveness.metaIsWritable_of_getElem _ _ rfl))

/-! ### 8. Raw-write frames -/

section RawWrites

variable {s₀ s : SvmState} {W : Ptr → Prop} {p : Ptr}

private theorem extend (h : MemStackOr s₀ s W) {n : Nat} (hp : ∀ x, WSpan p n x → W x) {s' : SvmState}
    (outside : ∀ x, ¬ WSpan p n x → s'.mem x = s.mem x) : MemStackOr s₀ s' W :=
  fun x hx => (outside x fun hw => hx (Or.inr (hp x hw))).trans (h x hx)

/-- A raw byte write inside the footprint keeps a `MemStackOr` frame. -/
theorem MemStackOr.writeU8 (h : MemStackOr s₀ s W) (hp : ∀ x, WSpan p 1 x → W x) (v : UInt8) :
    MemStackOr s₀ (s.writeU8 p v) W :=
  extend h hp fun _ hx => SymExec.mem_writeU8_of_not_wspan _ _ hx

theorem MemStackOr.writeU16 (h : MemStackOr s₀ s W) (hp : ∀ x, WSpan p 2 x → W x) (v : UInt16) :
    MemStackOr s₀ (s.writeU16 p v) W :=
  extend h hp fun _ hx => SymExec.mem_writeU16_of_not_wspan _ _ hx

theorem MemStackOr.writeU32 (h : MemStackOr s₀ s W) (hp : ∀ x, WSpan p 4 x → W x) (v : UInt32) :
    MemStackOr s₀ (s.writeU32 p v) W :=
  extend h hp fun _ hx => SymExec.mem_writeU32_of_not_wspan _ _ hx

theorem MemStackOr.writeU64 (h : MemStackOr s₀ s W) (hp : ∀ x, WSpan p 8 x → W x) (v : UInt64) :
    MemStackOr s₀ (s.writeU64 p v) W :=
  extend h hp fun _ hx => SymExec.mem_writeU64_of_not_wspan _ _ hx

theorem MemStackOr.writePubkey (h : MemStackOr s₀ s W) (hp : ∀ x, WSpan p 32 x → W x) (k : Pubkey) :
    MemStackOr s₀ (Verify.writePubkey s p k) W :=
  extend h hp fun _ hx => SymExec.mem_writePubkey_of_not_wspan _ _ hx

/-- Raw writes as `StepFrame`s, for `svm_step_compose`. -/
theorem StepFrame.writeU8 (s : SvmState) (p : Ptr) (v : UInt8) : StepFrame (WSpan p 1) 0 s (s.writeU8 p v) :=
  StepFrame.of_symexec (SymExec.SymFrame.of_writeU8 s p v) ⟨Nat.sub_le _ _, Nat.le_refl _⟩

theorem StepFrame.writeU16 (s : SvmState) (p : Ptr) (v : UInt16) :
    StepFrame (WSpan p 2) 0 s (s.writeU16 p v) :=
  StepFrame.of_symexec (SymExec.SymFrame.of_writeU16 s p v) ⟨Nat.sub_le _ _, Nat.le_refl _⟩

theorem StepFrame.writeU32 (s : SvmState) (p : Ptr) (v : UInt32) :
    StepFrame (WSpan p 4) 0 s (s.writeU32 p v) :=
  StepFrame.of_symexec (SymExec.SymFrame.of_writeU32 s p v) ⟨Nat.sub_le _ _, Nat.le_refl _⟩

theorem StepFrame.writeU64 (s : SvmState) (p : Ptr) (v : UInt64) :
    StepFrame (WSpan p 8) 0 s (s.writeU64 p v) :=
  StepFrame.of_symexec (SymExec.SymFrame.of_writeU64 s p v) ⟨Nat.sub_le _ _, Nat.le_refl _⟩

theorem StepFrame.writePubkey (s : SvmState) (p : Ptr) (k : Pubkey) :
    StepFrame (WSpan p 32) 0 s (Verify.writePubkey s p k) :=
  StepFrame.of_symexec (SymExec.SymFrame.of_writePubkey s p k) ⟨Nat.sub_le _ _, Nat.le_refl _⟩

end RawWrites

section RawTactics

open Lean Meta Elab Tactic

private def rawWriteFns : List (Name × Name) :=
  [(``SvmState.writeU8, ``MemStackOr.writeU8), (``SvmState.writeU16, ``MemStackOr.writeU16),
   (``SvmState.writeU32, ``MemStackOr.writeU32), (``SvmState.writeU64, ``MemStackOr.writeU64),
   (``writePubkey, ``MemStackOr.writePubkey)]

private def isRawWrite (e : Expr) : Bool :=
  rawWriteFns.any fun (n, _) => e.isAppOfArity n 3

/-- A closed raw write whose arguments contain no further raw write. -/
private def innermostWrite? (e : Expr) : Option Expr :=
  e.find? fun sub => isRawWrite sub && !sub.hasLooseBVars &&
    sub.getAppArgs.all fun a => (a.find? isRawWrite).isNone

/-- Name every inline raw write chain in the goal (`sRaw = s.writeU64 p v`, innermost first) and close
    the read or frame goal with `svm_frame_close`. -/
elab "svm_raw_close" : tactic => do
  let mut fuel := 64
  while fuel > 0 do
    fuel := fuel - 1
    let g ← getMainGoal
    let some w := innermostWrite? (← instantiateMVars (← g.getType)) | break
    let (fvars, g) ← g.generalize #[{ expr := w, xName? := some `sRaw, hName? := some `hRaw }]
    let g ← g.withContext do
      let flipped ← mkEqSymm (mkFVar fvars[1]!)
      let (_, g) ← (← g.assert `hRaw (← inferType flipped) flipped).intro1P
      g.clear fvars[1]!
    replaceMainGoal [g]
  evalTactic (← `(tactic| svm_frame_close))

/-- Peel the outermost raw write of a `MemStackOr s₀ t W` goal, closing its footprint inclusion with
    `svm_wall_sub`. It stops at `t = s₀` (syntactic, so the serialized pre-state is never unfolded). -/
private partial def dirtyFrame (g : MVarId) : TacticM Unit := g.withContext do
  let t := (← instantiateMVars (← g.getType)).consumeMData
  unless t.isAppOfArity ``MemStackOr 3 do throwError "svm_dirty_frame: expected `MemStackOr s₀ t W`"
  let (s₀, st, W) := (t.getArg! 0, (t.getArg! 1).consumeMData, t.getArg! 2)
  if st == s₀ then
    g.assign (mkApp2 (mkConst ``MemStackOr.refl) s₀ W)
    return
  let some (_, thm) := rawWriteFns.find? fun (n, _) => st.isAppOfArity n 3 |
    throwError "svm_dirty_frame: {st} is not a raw write chain over {s₀}"
  let inner := st.getArg! 0
  let frame ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``MemStackOr #[s₀, inner, W])
  let width : Nat := if thm == ``MemStackOr.writeU8 then 1 else if thm == ``MemStackOr.writeU16 then 2
    else if thm == ``MemStackOr.writeU32 then 4 else if thm == ``MemStackOr.writeU64 then 8 else 32
  let inclTy ← withLocalDeclD `x (mkConst ``UInt64) fun x => do
    mkForallFVars #[x] (← mkArrow (mkApp3 (mkConst ``WSpan) (st.getArg! 1) (mkNatLit width) x)
      (← whnfCore (mkApp W x)))
  let incl ← mkFreshExprSyntheticOpaqueMVar inclTy
  g.assign (mkAppN (mkConst thm) #[s₀, inner, W, st.getArg! 1, frame, incl, st.getArg! 2])
  let saved ← getGoals
  setGoals [incl.mvarId!]
  evalTactic (← `(tactic| svm_wall_sub))
  setGoals saved
  dirtyFrame frame.mvarId!

/-- Close `MemStackOr s₀ t W` when `t` is a chain of raw `writeU8/16/32/64`/`writePubkey`s over `s₀`,
    where each write's footprint inclusion is closed by `svm_wall_sub` (dirty slot data, `WallOf` regions). -/
elab "svm_dirty_frame" : tactic => do
  dirtyFrame (← getMainGoal)
  replaceMainGoal []

end RawTactics

/-! ### Constructive dispatch combinators -/

section Forward

open TxForward TypedArrayAuto

/-- Select the tuple-valued SDK parser for 1 through 8 accounts. The strict form checks the prefix markers. -/
syntax "fwd_parseAccounts_N " num term:max term:max (" strict " term:max)? : term

macro_rules
  | `(fwd_parseAccounts_N $n:num $S $len $[strict $err]?) => do
    let arity := n.getNat
    unless 1 ≤ arity && arity ≤ 8 do
      Lean.Macro.throwErrorAt n "expected a parser arity from 1 through 8"
    let stem := if err.isSome then "fwd_parseStrict" else "fwd_parse"
    let rule := Lean.mkIdentFrom n (`LeanSVM.Verify.TxForward ++ Lean.Name.mkSimple s!"{stem}{arity}")
    match err with
    | some code => `($rule ($S).slots $code $len (fun _ _ => rfl))
    | none => `($rule ($S).slots $len)

/-- Prepend an exact state-preserving action to a framed continuation. -/
theorem fwd_read_bind {α β : Type} {m : SolanaM α} {k : α → SolanaM β} {s : SvmState}
    {v : α} {W : Ptr → Prop} {Q : β → SvmState → Prop}
    (read : TxExecState (fun _ => False) m s v s) (next : ExecAuto.ExecFramed (k v) s W Q) :
    ExecAuto.ExecFramed (m >>= k) s W Q := by
  obtain ⟨r, t, run, post⟩ := next
  exact ⟨r, t, (bind_ok_iff ..).mpr ⟨v, s, read.run, run⟩, post⟩

/-- The standard owned state account and signing authority checks in execution order. -/
@[inline] def checkHeader (state auth : AccountView) (pid : Ptr) (len : UInt64) (magic : UInt32)
    (err : UInt64 := Err.invalidAccountData) (sigErr : UInt64 := Err.missingRequiredSignature) : SolanaM Unit := do
  checkOwnedMagic state pid len magic err
  checkWritable state err
  checkSigner auth sigErr

/-- Run the owner, length and discriminator checks on the state account, check its writable bit
and check the signer on a possibly different authority slot. All input facts refer to chain data. -/
theorem fwd_checkHeader {c ms sg ix pid n} {b : TxSlotBundle c ms sg ix pid n} {i j : Nat} {hi hj}
    (state : SlotFacts b i hi) (auth : SlotFacts b j hj) {len : UInt64} {magic : UInt32}
    (owner : (b.acct ⟨i, hi⟩).owner = pid) (size : (b.acct ⟨i, hi⟩).data.size = len.toNat)
    (fit : 4 ≤ len.toNat) (tag : byteArrayReadU32 (b.acct ⟨i, hi⟩).data 0 = magic)
    (wr : metaIsWritable ms (b.key ⟨i, hi⟩) = true) (sign : b.key ⟨j, hj⟩ ∈ sg)
    (err : UInt64 := Err.invalidAccountData) (sigErr : UInt64 := Err.missingRequiredSignature) :
    TxExecState (fun _ => False)
      (checkHeader (b.slotPtr i) (b.slotPtr j) b.progIdPtr len magic err sigErr) b.sPre () b.sPre := by
  have length := state.dataLen.trans ((congrArg UInt64.ofNat size).trans UInt64.ofNat_toNat)
  have word := (state.readU32 0 (size ▸ fit)).trans tag
  simp only [u64_add_0] at word
  have owned := fwd_checkOwned _ _ _ _ (state.owned owner) length
  have magicOk := fwd_checkMagic _ _ err _ word
  have writable := fwd_checkWritable _ err _ (state.writable_ne wr)
  have signer := fwd_checkSigner _ sigErr _ (auth.signer_ne sign)
  apply fwd_of_eq
  have header := (bind_ok_iff (checkOwned (b.slotPtr i) b.progIdPtr len)
    (fun _ => checkMagic (b.slotPtr i) magic err) ..).mpr ⟨(), _, owned.run, magicOk.run⟩
  exact (bind_ok_iff ..).mpr ⟨(), _, header, (bind_ok_iff ..).mpr ⟨(), _, writable.run, signer.run⟩⟩

/-- Compose a generated struct getter and setter. The setter's exact record update and span frame
flow through the bind. Supply its generated `set_*_succeeds` lemma at the computed value. -/
theorem fwd_struct_load_store {α : Type} {get : SolanaM α} {set : α → SolanaM Unit} {v : α}
    {s : SvmState} {W : Ptr → Prop} {Q : SvmState → Prop}
    (load : get s = .ok v s)
    (store : ∃ t, set v s = .ok () t ∧ Q t ∧ MemStackOr s t W ∧ t.stackSp = s.stackSp) :
    ExecAuto.ExecFramed (get >>= set) s W (fun _ t => Q t) := by
  obtain ⟨t, run, post, frame, sp⟩ := store
  exact fwd_read_bind (fwd_of_eq load) (ExecAuto.ExecFramed.of_eq run frame sp post)

/-- Run a read-only first-match scan. Matching at `k` and missing at all preceding indices
determines the exact result. The predicate only needs to execute through the first hit. -/
theorem fwd_array_scan_hit {L : ArrayLayout} {base : Ptr} {pred : UInt64 → Ptr → SolanaM Bool}
    {s : SvmState} {k : Nat} (hit : k < L.cap)
    (test : ∀ i ≤ k, pred (UInt64.ofNat i) (L.elemPtr base i) s = .ok (decide (i = k)) s) :
    TxExecState (fun _ => False) (arrayFindFirst L base pred) s (UInt64.ofNat k) s := by
  obtain ⟨idx, run, _, _, eq, _⟩ := array_findFirst_pure_constructive (· = k) s hit rfl
    (fun i hi => ⟨_, test i hi, decide_eq_true_iff⟩)
  rw [← eq, UInt64.ofNat_toNat]
  exact fwd_of_eq run

/-- Prepend checked add, subtract or multiply to a framed continuation. The chosen arithmetic
rule proves the exact result at the same state and consumes only its arithmetic side condition. -/
macro "fwd_checked_arith " op:term:max s:term:max bound:term:max next:term:max : term =>
  `(fwd_read_bind (m := $op) (s := $s) (by
      first
      | exact TxForward.fwd_checkedAdd64 _ _ _ $bound
      | exact TxForward.fwd_checkedSub64 _ _ _ _ $bound
      | exact TxForward.fwd_checkedMul64 _ _ _ $bound) $next)

end Forward


end LeanSVM.Verify.ConstructiveChainAuto
