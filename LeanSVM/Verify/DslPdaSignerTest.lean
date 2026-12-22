import LeanSVM.Verify.DslPdaSignerRun
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.TxBuilderAuto
import LeanSVM.Verify.Hygiene
import LeanSVM.Compiler.CertifyDriver

/-!
# LeanSVM.Verify.DslPdaSignerTest

Sign a CPI with the seeds of the check (`lean-svm#137`):
1. `payEntry` and `payFromPoolEntry` pass the strict certificate gate with 0 heap. The pool holds seeds of its own
   authority, and `payFromPoolEntry` changes its total in the same call.
2. `payEntry_signs`, `payFromPoolEntry_signs`: a successful run signs for the checked authority and for no other key,
   for every callee. A handler that writes over a seed does not type-check (`seed_write_not_apart`), and a signer
   cannot be written down.
3. On a real transaction, the signer group is valid for the authority account and not for the other accounts.

`DslPdaSignerRunTest` has transactions on which the entry points succeed and fail.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslPdaSignerTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward TxCommitFrame
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.DslPdaQuery
open LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslGenericEntry
open LeanSVM.Verify.DslEvent LeanSVM.Verify.CpiInvokeAuto

/-! ### 1. The program -/

/-- The authority (account 2) of a vault (account 0). -/
def vaultAuthority : PdaCheck (Fin 4) where
  tag     := 0x54554156
  seed1   := .account 0
  account := 2

/-- The authority (account 2) of an insurance pool (account 0): market key, cooldown and withdraw delay, the last two
    from the pool data. -/
def poolAuthority : PdaCheck (Fin 4) where
  tag     := 0x4c4f4f50
  seed1   := .account 0
  seed2   := .u64Field 0 16
  seed3   := .u64Field 0 24
  account := 2

/-- Accounts: the pool or vault, and the receipt. -/
def paySpecs : List (Fin 4 × AccountSpec (Fin 4)) :=
  [(0, { writable := true, owner := .program, minSize := 64 }),
   (1, { writable := true, owner := .program, minSize := 16 })]

/-- Record the amount in the receipt (account 1), then pay through the program in account 3, signed by the authority. -/
def pay : SignedCpiHandler (Fin 4) 8 UInt64 Unit where
  authority := vaultAuthority
  first     := 0
  second    := 1
  specs     := paySpecs
  distinct  := [(0, 1)]
  read      := Query.arg 0
  compute   := fun _ _ => Query.Scalar.pure ()
  fields₁   := fun _ _ _ => Writes.nil
  fields₂   := fun amount _ _ => Writes.put 0 amount Writes.nil
  target    := .field 0 32
  progSlot  := 3
  data      := fun amount _ _ => .u8 3 (.u64 amount .nil)
  entries   := fun _ _ _ => .cons 1 true false (.cons 2 false true .nil)
  reserve   := 184
  ixReserve := 16

/-- Take the amount from the total of the pool (at `+8`, next to the seeds at `+16` and `+24`), record it with the
    slot in the receipt, then pay. -/
def payFromPool : SignedCpiHandler (Fin 4) 8 (UInt64 × UInt64) UInt64 where
  authority := poolAuthority
  first     := 0
  second    := 1
  specs     := paySpecs
  distinct  := [(0, 1)]
  read      := do
    let amount ← Query.arg 0
    let total ← Query.word 0 8
    return (amount, total)
  compute   := fun a _ => Query.Scalar.sub a.2 a.1
  fields₁   := fun _ _ left => Writes.put 8 left Writes.nil
  fields₂   := fun a slot _ => Writes.put 0 a.1 (Writes.put 8 slot Writes.nil)
  target    := .field 0 32
  progSlot  := 3
  data      := fun a _ _ => .u8 3 (.u64 a.1 .nil)
  entries   := fun _ _ _ => .cons 1 true false (.cons 2 false true .nil)
  reserve   := 184
  ixReserve := 16

def payEntry (input : Ptr) : SolanaM Unit := unroll_entry (pay.entry noClock input)

def payFromPoolEntry (input : Ptr) : SolanaM Unit := unroll_entry (payFromPool.entry noClock input)

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← Lean.getEnv
  for entry in [``payEntry, ``payFromPoolEntry] do
    match LeanSVM.Compiler.compileEntrypointCertifiedStrict env entry with
    | .ok res =>
      if !res.lowerValid then throwError "lowerValid=false for {entry}"
      if res.heapBytes != 0 then throwError "{res.heapBytes}B heap for {entry}"
      IO.println s!"[STRICT-CERT OK] {entry}: heap={res.heapBytes}B lowerValid={res.lowerValid}"
    | .error err => throwError "compileEntrypointCertifiedStrict failed for {entry}: {err}"

/-! ### 2. A successful run signs for the checked authority only -/

private theorem pay_bounded (signer : PdaSigner (Fin 4)) : (pay.handler signer).toCpiUpdate2.Bounded :=
  pay.bounded (by simp [pay, paySpecs, AccountSpec.WellFormed]) (fun _ _ _ _ => trivial) signer

private theorem pay_safe (signer : PdaSigner (Fin 4)) : (pay.handler signer).toCpiUpdate2.Safe :=
  pay.safe (signer := signer) (spec₁ := { writable := true, owner := .program, minSize := 64 })
    (spec₂ := { writable := true, owner := .program, minSize := 16 })
    (Or.inl (by simp [pay])) (by simp [pay, paySpecs]) rfl rfl (by simp [pay, paySpecs]) rfl rfl
    (fun _ _ _ _ _ _ _ _ _ => by
      refine ⟨fun f hf => ?_, fun f hf => ?_⟩
      · simp [pay, Writes.nil] at hf
      · simp only [pay, Writes.put, Writes.nil, List.mem_cons, List.not_mem_nil, or_false] at hf
        rw [hf]
        exact (by decide : (0 : UInt64).toNat + 8 ≤ (16 : UInt64).toNat))

private theorem payFromPool_bounded (signer : PdaSigner (Fin 4)) :
    (payFromPool.handler signer).toCpiUpdate2.Bounded :=
  payFromPool.bounded (signer := signer) (by simp [payFromPool, paySpecs, AccountSpec.WellFormed])
    fun x _ hSpecs _ => by
    have hSize := (hSpecs (0, { writable := true, owner := .program, minSize := 64 })
      (by simp [payFromPool, paySpecs])).minSize (by decide)
    have hSize' : 64 ≤ (UInt64.ofNat (x.acct 0).data.size).toNat := UInt64.le_iff_toNat_le.mp hSize
    exact ⟨trivial, fun _ _ => ⟨(by
      change 8 + 8 ≤ _
      omega : Query.Fits x 0 8 8), fun _ _ => trivial⟩⟩

private theorem payFromPool_safe (signer : PdaSigner (Fin 4)) : (payFromPool.handler signer).toCpiUpdate2.Safe :=
  payFromPool.safe (signer := signer) (spec₁ := { writable := true, owner := .program, minSize := 64 })
    (spec₂ := { writable := true, owner := .program, minSize := 16 })
    (Or.inl (by simp [payFromPool])) (by simp [payFromPool, paySpecs]) rfl rfl (by simp [payFromPool, paySpecs])
    rfl rfl (fun _ _ _ _ _ _ _ _ _ => by
      refine ⟨fun f hf => ?_, fun f hf => ?_⟩
      · simp only [payFromPool, Writes.put, Writes.nil, List.mem_cons, List.not_mem_nil, or_false] at hf
        rw [hf]
        exact (by decide : (8 : UInt64).toNat + 8 ≤ (64 : UInt64).toNat)
      · simp only [payFromPool, Writes.put, Writes.nil, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with hf | hf
        · rw [hf]
          exact (by decide : (0 : UInt64).toNat + 8 ≤ (16 : UInt64).toNat)
        · rw [hf]
          exact (by decide : (8 : UInt64).toNat + 8 ≤ (16 : UInt64).toNat))

section Runs

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- One CPI was sent. In the state `u` in which the runtime received it, the signer group is valid for `key` and for no
    other key. -/
def SignsOnlyFor (key : Pubkey) (post : SvmState) : Prop :=
  ∃ (call : CpiCallArgs) (u : SvmState), SignedCpiCallSpec call u post ∧ post.cpiTrace = [call.inv u] ∧
    ∀ keyPtr : Ptr, cpiSignedBySeeds u.mem (call.inv u).callerProgramId keyPtr (call.inv u).seedsPtr
      (call.inv u).seedsLen = true ↔ readPubkey u keyPtr = key

private theorem room (b : TxSlotBundle c ms sg ix pid ms.length) (callee : VerifyCpiHandler) :
    STACK_MEM_LO.toNat + 200 ≤ (b.sPreCpi callee).stackSp.toNat ∧
      (b.sPreCpi callee).stackSp.toNat ≤ STACK_MEM_HI.toNat :=
  (by decide : STACK_MEM_LO.toNat + 200 ≤ STACK_MEM_HI.toNat ∧ STACK_MEM_HI.toNat ≤ STACK_MEM_HI.toNat)

/-- If `payEntry` succeeds on a serialized transaction, account 2 is the canonical authority of the vault, and the
    program signed for it and for no other key. `callee` is any CPI handler. -/
theorem payEntry_signs (b : TxSlotBundle c ms sg ix pid ms.length) (hLen : 4 ≤ ms.length)
    (hNd : ∀ j : Fin 4, b.nonDup (prefixIndex 4 hLen j) = true) (callee : VerifyCpiHandler) {post : SvmState}
    (hRun : payEntry ACC_MEM_LO (b.sPreCpi callee) = .ok () post) :
    vaultAuthority.matchesPda (Query.inputs c ms sg ix pid (prefixIndex 4 hLen)) = true ∧
    SignsOnlyFor ((Query.inputs c ms sg ix pid (prefixIndex 4 hLen)).key 2) post := by
  have hEntry : payEntry = fun input => pay.entry noClock input := funext fun _ => verifiedBody_eq _ _
  rw [hEntry] at hRun
  exact pay.entry_signs pay_safe pay_bounded b hLen hNd callee (noClock_reads (room b callee).1) hRun

/-- The handler changes the total of the pool, the account that holds two of the seeds. -/
theorem payFromPoolEntry_signs (b : TxSlotBundle c ms sg ix pid ms.length) (hLen : 4 ≤ ms.length)
    (hNd : ∀ j : Fin 4, b.nonDup (prefixIndex 4 hLen j) = true) (callee : VerifyCpiHandler) {post : SvmState}
    (hRun : payFromPoolEntry ACC_MEM_LO (b.sPreCpi callee) = .ok () post) :
    poolAuthority.matchesPda (Query.inputs c ms sg ix pid (prefixIndex 4 hLen)) = true ∧
    SignsOnlyFor ((Query.inputs c ms sg ix pid (prefixIndex 4 hLen)).key 2) post := by
  have hEntry : payFromPoolEntry = fun input => payFromPool.entry noClock input :=
    funext fun _ => verifiedBody_eq _ _
  rw [hEntry] at hRun
  exact payFromPool.entry_signs payFromPool_safe payFromPool_bounded b hLen hNd callee
    (noClock_reads (room b callee).1) hRun

/-- The same with the real clock. This is about the source entry point: the strict certificate check does not accept a
    PDA check, an inlined clock read and a CPI in one entry point yet (`lean-svm#198`). -/
theorem payFromPool_clock_signs (b : TxSlotBundle c ms sg ix pid ms.length) (hLen : 4 ≤ ms.length)
    (hNd : ∀ j : Fin 4, b.nonDup (prefixIndex 4 hLen j) = true) (callee : VerifyCpiHandler) {post : SvmState}
    (hRun : payFromPool.entry getClockSlot ACC_MEM_LO Err.invalidAccountData (b.sPreCpi callee) = .ok () post) :
    poolAuthority.matchesPda (Query.inputs c ms sg ix pid (prefixIndex 4 hLen)) = true ∧
    SignsOnlyFor ((Query.inputs c ms sg ix pid (prefixIndex 4 hLen)).key 2) post :=
  payFromPool.entry_signs payFromPool_safe payFromPool_bounded b hLen hNd callee
    (getClockSlot_reads (room b callee) (by decide : STACK_MEM_HI.toNat % 8 = 0)) hRun

end Runs

/-- A seed that is a key in the data of account 0, at `+32`. -/
private def keySeed : PdaCheck (Fin 4) where
  tag     := 1
  seed1   := .key (.field 0 32)
  account := 2

/-- The condition of `SignedCpiHandler` is false for a write that overlaps a seed, also if only in part. The seeds
    of the pool are the bytes 16 to 31 of account 0, and `keySeed` has the bytes 32 to 63. -/
theorem seed_write_not_apart (v : UInt64) :
    ([9, 16, 20, 24, 31].any fun off =>
      poolAuthority.apartFrom 0 ((Writes.put off v Writes.nil).words.map Prod.fst)) = false ∧
    ([25, 32, 56, 63].any fun off =>
      keySeed.apartFrom 0 ((Writes.put off v Writes.nil).words.map Prod.fst)) = false ∧
    poolAuthority.apartFrom 0 ((Writes.put 8 v (Writes.put 24 v Writes.nil)).words.map Prod.fst) = false :=
  ⟨rfl, rfl, rfl⟩

/-- Next to a seed is allowed, and so is the same offset in another account. -/
theorem next_to_seed_apart :
    poolAuthority.apartFrom 0 [0, 8, 32] = true ∧ poolAuthority.apartFrom 1 [16, 24] = true ∧
    keySeed.apartFrom 0 [24, 64] = true ∧ keySeed.apartFrom 1 [32] = true := by
  decide

/-- A handler that writes over a seed of its authority does not type-check. -/
example : True := by
  fail_if_success
    have : SignedCpiHandler (Fin 4) 8 (UInt64 × UInt64) UInt64 :=
      { payFromPool with
        fields₁ := fun _ _ left => Writes.put 16 left Writes.nil
        apart₁ := by exact fun _ _ _ => rfl }
  have : SignedCpiHandler (Fin 4) 8 (UInt64 × UInt64) UInt64 :=
    { payFromPool with
      fields₁ := fun _ _ left => Writes.put 0 left Writes.nil
      apart₁ := by exact fun _ _ _ => rfl }
  trivial

/--
error: Invalid `⟨...⟩` notation: Constructor for `LeanSVM.Verify.DslPdaExt.PdaSigner` is marked as private
-/
#guard_msgs in
example : PdaSigner (Fin 4) := ⟨vaultAuthority.toPdaSeeds, 254⟩

/-! ### 3. A real transaction -/

private def progId : Pubkey :=
  ⟨0x4142434445464748, 0x5152535455565758, 0x6162636465666768, 0x7172737475767778⟩
private def vault : Pubkey :=
  ⟨0x0102030405060708, 0x1112131415161718, 0x2122232425262728, 0x3132333435363738⟩
private def receipt : Pubkey := ⟨7, 7, 7, 7⟩
private def payProgram : Pubkey := ⟨9, 9, 9, 9⟩

private def seedBytes : List UInt8 := u32ToLeBytes 0x54554156 ++ pubkeyToBytes vault

@[irreducible] private def authority : Pubkey := createProgramAddress (seedBytes ++ [250]) progId

/-- Kernel-decided: the search finds `authority` with bump `250`. Bumps `251` to `255` give no valid address. -/
theorem authority_canonical : tryFindPda seedBytes (pubkeyToBytes progId) = some (pubkeyToBytes authority, 250) := by
  decide +kernel

private def keys : Fin 4 → Pubkey
  | 0 => vault
  | 1 => receipt
  | 2 => authority
  | 3 => payProgram

private theorem keys_distinct : ∀ i j, keys i = keys j → i = j := by decide +kernel

private def chain : Chain := { accts := fun _ => none, keysConsistent := fun _ _ h => (by cases h) }

private def metas : List TxAccMeta :=
  [⟨keys 0, true⟩, ⟨keys 1, true⟩, ⟨keys 2, false⟩, ⟨keys 3, false⟩]

private theorem metas_nodup : (metas.map TxAccMeta.key).Nodup := by decide +kernel

private def slots : TxSlotBundle chain metas [] (ByteArray.mk #[]) progId metas.length :=
  TxBuilderAuto.mkBundle (c := chain) (metas := metas) (signers := []) (ix := ByteArray.mk #[]) (pid := progId)
    metas_nodup (by simp [metas, MAX_TX_ACCOUNTS]) (by decide)
    (fun m _ => by simp [Chain.acctOrEmpty, chain, ByteArray.size, MAX_PERMITTED_DATA_LENGTH])

private abbrev index : Fin 4 → Fin metas.length := prefixIndex 4 (Nat.le_refl 4)

private theorem nonDup (i : Fin 4) : slots.nonDup (index i) = true := by
  simp [slots, TxBuilderAuto.mkBundle, AgaveConstructiveStep.ofBounds]

private abbrev inputs : Query.Inputs (Fin 4) := Query.inputs chain metas [] (ByteArray.mk #[]) progId index

private theorem inputs_key : ∀ i, inputs.key i = keys i
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl

private theorem canonical_eq : vaultAuthority.canonical inputs = some (pubkeyToBytes authority, 250) := by
  have hSeeds : vaultAuthority.flatBytes inputs = seedBytes :=
    (List.append_nil _).trans (List.append_nil seedBytes)
  unfold PdaSeeds.canonical
  rw [hSeeds]
  exact authority_canonical

/-- The signer group, written at the start of the transaction, is valid for the authority account only. -/
theorem group_signs_authority_only :
    ∃ group t, (vaultAuthority.signer inputs).write (Query.slotCursor slots index) slots.sPre = .ok group t ∧
      ∀ i, cpiSignedBySeeds t.mem t.callerProgramId (AccountView.keyPtr ((Query.slotCursor slots index).slot i))
        group 1 = decide (i = 2) := by
  have hBump : vaultAuthority.bump inputs = 250 := by
    unfold PdaCheck.bump
    rw [canonical_eq]
    rfl
  have hChk : vaultAuthority.matchesPda inputs = true := by
    rw [PdaCheck.matchesPda_iff, canonical_eq, hBump]
    rfl
  have hBnd : vaultAuthority.bounded inputs := ⟨trivial, trivial, trivial, trivial⟩
  have hRoom : STACK_MEM_LO.toNat + 160 ≤ slots.sPre.stackSp.toNat ∧
      slots.sPre.stackSp.toNat ≤ STACK_MEM_HI.toNat := ⟨by decide, by decide⟩
  obtain ⟨t, hRun, hT, hAbove⟩ :=
    (vaultAuthority.signer inputs).write_frame (Query.slotCursor slots index) slots.sPre hRoom
  refine ⟨_, t, hRun, fun i => ?_⟩
  have hCaller : t.callerProgramId = pubkeyToBytes progId := by
    generalize t.mem = m at hT
    rw [hT]
    rfl
  have hDec := Query.decodeSlots (l := 0) slots index nonDup (MemStackOr.refl slots.sPre (fun _ => False))
    (Nat.zero_le _)
  have hDecT := Query.decodeSlots (l := 0) slots index nonDup (t := t)
    (fun a hNot => hAbove a (Nat.le_of_not_lt fun hLt => hNot (Or.inl hLt))) (Nat.zero_le _)
  have hSign := (vaultAuthority.signer inputs).write_signs hDec hBnd hRoom
    (vaultAuthority.gate.ptrsAbove_slotCursor slots index nonDup (Nat.le_refl _) hBnd).1 hRun (fun _ _ => rfl)
    (AccountView.keyPtr ((Query.slotCursor slots index).slot i))
  have hKey : memReadPubkey t.mem (AccountView.keyPtr ((Query.slotCursor slots index).slot i)) = keys i :=
    (hDecT.key (.account i) trivial).trans (inputs_key i)
  have hOnly := vaultAuthority.signer_only hChk (keys i)
  rw [hCaller, Bool.eq_iff_iff, decide_eq_true_iff]
  have hSign' := hSign.trans (congrArg _ hKey)
  refine (iff_of_eq (congrArg (· = true) hSign')).trans (hOnly.trans ?_)
  exact ⟨fun h => keys_distinct i 2 h, fun h => h ▸ rfl⟩

end LeanSVM.Verify.DslPdaSignerTest

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslPdaSignerTest."
