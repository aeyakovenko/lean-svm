import LeanSVM.Verify.DslPdaCanonical
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.Hygiene
import LeanSVM.Compiler.CertifyDriver

/-!
# LeanSVM.Verify.DslPdaCanonicalTest

A vote record that must be unique for its proposal and voter (`lean-svm#137`):
1. `castVoteEntry` passes the strict certificate gate with 0 heap.
2. The seeds have two real valid addresses, with bumps `255` and `254`. The canonical check accepts the account at
   the first and rejects the account at the second. The check with a given bump accepts the second, so with it the
   voter could vote twice.
3. `castVote_verified`: the whole entry point against its contract on `serializeTx`, for any record account.
4. `canonical_record_accepted`, `second_record_rejected`, `second_record_accepted_by_given_bump`: the two entry
   points on concrete serialized transactions, up to the committed accounts.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslPdaCanonicalTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward TxCommitFrame
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslPdaQuery LeanSVM.Verify.DslPdaExt
open LeanSVM.Verify.DslEvent LeanSVM.Verify.VerifiedCpiHandler

/-! ### 1. The program -/

/-- The one vote record of a proposal (account 0) and a voter (account 2). -/
def voteRecord : PdaCheck (Fin 3) where
  tag     := 0x45544f56
  seed1   := .account 0
  seed2   := .account 2
  account := 1

/-- Store the choice, and the canonical bump for later signing. -/
def castVote (bump : UInt8) : VerifiedHandler (Fin 3) 8 UInt64 Unit where
  target  := 1
  specs   := [(1, { writable := true, owner := .program, minSize := 16 }), (2, { signer := true })]
  read    := Query.arg 0
  compute := fun _ _ => Query.Scalar.pure ()
  fields  := fun choice _ _ => Writes.put 0 choice (Writes.put 8 bump.toUInt64 Writes.nil)
  event   := fun choice _ _ => ⟨1, choice, 0, 0, 0⟩

def castVoteEntry (input : Ptr) : SolanaM Unit :=
  unroll_entry (entryWithPda 3 voteRecord (fun bump => (castVote bump).run noClock) input)

theorem castVoteEntry_eq :
    castVoteEntry = fun input => entryWithPda 3 voteRecord (fun bump => (castVote bump).run noClock) input :=
  funext fun _ => verifiedBody_eq _ _

/-- The unsafe variant: the caller sends the bump in instruction byte 8. -/
def voteRecordGivenBump : VerifiedPdaCheckExt (Fin 3) where
  spec     := { voteRecord.toPdaSeeds with bump := .ix 8 }
  expected := .account 1

def castVoteGivenBumpEntry (input : Ptr) : SolanaM Unit :=
  unroll_entry (entryWithPda 3 voteRecordGivenBump (fun bump => (castVote bump).run noClock) input)

theorem castVoteGivenBumpEntry_eq : castVoteGivenBumpEntry = fun input =>
    entryWithPda 3 voteRecordGivenBump (fun bump => (castVote bump).run noClock) input :=
  funext fun _ => verifiedBody_eq _ _

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← Lean.getEnv
  for entry in [``castVoteEntry, ``castVoteGivenBumpEntry] do
    match LeanSVM.Compiler.compileEntrypointCertifiedStrict env entry with
    | .ok res =>
      if !res.lowerValid then throwError "lowerValid=false for {entry}"
      if res.heapBytes != 0 then throwError "{res.heapBytes}B heap for {entry}"
      IO.println s!"[STRICT-CERT OK] {entry}: insns={res.insns.size} heap={res.heapBytes}B lowerValid={res.lowerValid}"
    | .error err => throwError "compileEntrypointCertifiedStrict failed for {entry}: {err}"

/-! ### 2. Two real addresses for the same seeds -/

private def progId : Pubkey :=
  ⟨0x4142434445464748, 0x5152535455565758, 0x6162636465666768, 0x7172737475767778⟩
private def proposal : Pubkey :=
  ⟨0x0102030405060708, 0x1112131415161718, 0x2122232425262728, 0x3132333435363738⟩
private def voter : Pubkey :=
  ⟨1, 0x191a1b1c1d1e1f20, 0x292a2b2c2d2e2f30, 0x393a3b3c3d3e3f40⟩

private def seedBytes : List UInt8 := u32ToLeBytes 0x45544f56 ++ pubkeyToBytes proposal ++ pubkeyToBytes voter

/-- The canonical record address (bump `255`). -/
@[irreducible] private def record : Pubkey := createProgramAddress (seedBytes ++ [255]) progId

/-- A second valid address of the same seeds (bump `254`). -/
@[irreducible] private def secondRecord : Pubkey := createProgramAddress (seedBytes ++ [254]) progId

/-- Kernel-decided: the search finds `record` with bump `255`. -/
theorem record_canonical : tryFindPda seedBytes (pubkeyToBytes progId) = some (pubkeyToBytes record, 255) := by
  decide +kernel

/-- Kernel-decided: `secondRecord` is a real valid program address of the same seeds, and a different one. -/
theorem secondRecord_valid :
    pdaMatchesBytes [ByteArray.mk (u32ToLeBytes 0x45544f56).toArray, ByteArray.mk (pubkeyToBytes proposal).toArray,
      ByteArray.mk (pubkeyToBytes voter).toArray, ByteArray.mk #[254]] progId secondRecord = true ∧
    secondRecord ≠ record := by
  decide +kernel

/-- Instruction: the choice `7` as `u64`, then the bump `254` that only the unsafe variant reads. -/
private def voteIx : ByteArray := ByteArray.mk ((u64ToLeBytes 7).toArray ++ #[254])

private def chain (rec : Pubkey) : Chain where
  accts := fun k =>
    if k = proposal then some ⟨proposal, progId, 1000, ByteArray.empty, false⟩
    else if k = rec then some ⟨rec, progId, 1000, ByteArray.mk (Array.replicate 16 0), false⟩
    else if k = voter then some ⟨voter, systemProgId, 500, ByteArray.empty, false⟩
    else none
  keysConsistent := fun k a h => by
    split at h
    · rename_i h1
      cases h
      exact h1.symm
    · split at h
      · rename_i h2
        cases h
        exact h2.symm
      · split at h
        · rename_i h3
          cases h
          exact h3.symm
        · cases h

private def metas (rec : Pubkey) : List TxAccMeta := [⟨proposal, false⟩, ⟨rec, true⟩, ⟨voter, false⟩]

private abbrev Distinct (rec : Pubkey) : Prop := proposal ≠ rec ∧ proposal ≠ voter ∧ rec ≠ voter

private theorem record_distinct : Distinct record := by decide +kernel
private theorem secondRecord_distinct : Distinct secondRecord := by decide +kernel

private def slots (rec : Pubkey) (hNe : Distinct rec) :
    TxSlotBundle (chain rec) (metas rec) [voter] voteIx progId (metas rec).length :=
  TxBuilderAuto.mkBundle (c := chain rec) (metas := metas rec) (signers := [voter]) (ix := voteIx) (pid := progId)
    (by simp [metas, hNe.1, hNe.2.1, hNe.2.2])
    (by simp [metas, MAX_TX_ACCOUNTS])
    (by decide)
    (fun m hm => by
      simp only [metas, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl
      · simp [Chain.acctOrEmpty, chain, ByteArray.size, MAX_PERMITTED_DATA_LENGTH]
      · simp [Chain.acctOrEmpty, chain, Ne.symm hNe.1, ByteArray.size, MAX_PERMITTED_DATA_LENGTH]
      · simp [Chain.acctOrEmpty, chain, Ne.symm hNe.2.1, Ne.symm hNe.2.2, ByteArray.size,
          MAX_PERMITTED_DATA_LENGTH])

private abbrev idx (rec : Pubkey) : Fin 3 → Fin (metas rec).length := prefixIndex 3 (Nat.le_refl 3)

private theorem nonDup (rec : Pubkey) (hNe : Distinct rec) : ∀ i : Fin 3, (slots rec hNe).nonDup (idx rec i) = true :=
  fun i => by simp [slots, TxBuilderAuto.mkBundle, AgaveConstructiveStep.ofBounds, idx]

private abbrev inputs (rec : Pubkey) : Query.Inputs (Fin 3) :=
  Query.inputs (chain rec) (metas rec) [voter] voteIx progId (idx rec)

private abbrev start (rec : Pubkey) (hNe : Distinct rec) : SvmState :=
  { (slots rec hNe).sPre with stackSp := STACK_MEM_HI }

private theorem decodes (rec : Pubkey) (hNe : Distinct rec) :
    Query.Decodes 0 (inputs rec) (Query.slotCursor (slots rec hNe) (idx rec)) (start rec hNe) :=
  Query.decodeSlots (slots rec hNe) (idx rec) (nonDup rec hNe) (MemStackOr.refl _ (fun _ => False)) (Nat.zero_le _)

private theorem bounded (rec : Pubkey) : voteRecord.bounded (inputs rec) := ⟨trivial, trivial, trivial, trivial⟩

private theorem canonical_eq (rec : Pubkey) :
    voteRecord.canonical (inputs rec) = some (pubkeyToBytes record, 255) := by
  have hSeeds : voteRecord.flatBytes (inputs rec) = seedBytes := List.append_nil seedBytes
  unfold PdaSeeds.canonical
  rw [hSeeds]
  exact record_canonical

private theorem second_no_match : voteRecord.matchesPda (inputs secondRecord) = false := by
  refine Bool.eq_false_iff.mpr fun h => secondRecord_valid.2 ?_
  rw [PdaCheck.matchesPda_iff, canonical_eq] at h
  exact (pubkeyToBytes_injective (congrArg Prod.fst (Option.some.inj h))).symm

private theorem given_bounded (rec : Pubkey) : voteRecordGivenBump.bounded (inputs rec) := by
  refine ⟨⟨trivial, trivial, trivial, trivial, ?_⟩, trivial⟩
  change (8 : UInt64).toNat + 1 ≤ (UInt64.ofNat voteIx.size).toNat
  decide

private theorem voteIx_bump : byteArrayRead voteIx 8 = 254 := by decide +kernel

private theorem second_given_match : voteRecordGivenBump.matchesPda (inputs secondRecord) = true := by
  have hSeeds : voteRecordGivenBump.spec.seedList (inputs secondRecord) =
      [ByteArray.mk (u32ToLeBytes 0x45544f56).toArray, ByteArray.mk (pubkeyToBytes proposal).toArray,
        ByteArray.mk (pubkeyToBytes voter).toArray, ByteArray.mk #[byteArrayRead voteIx 8]] := rfl
  unfold VerifiedPdaCheckExt.matchesPda
  rw [hSeeds, voteIx_bump]
  exact secondRecord_valid.1

/-! ### 3. The whole entry point -/

private theorem castVote_bounded (bump : UInt8) : (castVote bump).toUpdate.Bounded :=
  (castVote bump).bounded (by simp [castVote, AccountSpec.WellFormed]) (fun _ _ _ _ => trivial)

private theorem castVote_safe (bump : UInt8) : (castVote bump).toUpdate.Safe :=
  (castVote bump).safe (specT := { writable := true, owner := .program, minSize := 16 })
    (by simp [castVote]) rfl rfl (fun _ _ _ _ _ _ _ _ _ f hf => by
      simp only [castVote, Writes.put, Writes.nil, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact (by decide : (0 : UInt64).toNat + 8 ≤ (16 : UInt64).toNat)
      · exact (by decide : (8 : UInt64).toNat + 8 ≤ (16 : UInt64).toNat))

/-- `castVoteEntry` on `serializeTx`, for any account in the record slot: it commits the vote exactly when the
    contract is enabled, and the contract requires the canonical address. -/
theorem castVote_verified (rec : Pubkey) (hNe : Distinct rec) :
    let x := inputs rec
    Verified (guardContract (voteRecord.matchesPda x) ((castVote (voteRecord.bump x)).model x 0))
      (fun _ _ => False) ⟨progId, metas rec, [voter]⟩ (chain rec) (start rec hNe) (castVoteEntry ACC_MEM_LO)
      (dirtyData (slots rec hNe) [idx rec 1])
      (fun t => voteRecord.matchesPda x = true ∧
        (castVote (voteRecord.bump x)).toUpdate.Written x 0 ((slots rec hNe).dataPtr (idx rec 1))
          (slots rec hNe).sPre t) :=
  verifySlots_withPdaExt voteRecord.gate (fun bump => (castVote bump).toUpdate) castVote_safe castVote_bounded
    (slots rec hNe) (idx rec) (nonDup rec hNe) (bounded rec) STACK_MEM_HI 0 ⟨by decide, by decide⟩ (by decide)
    (fun s1 _ _ _ => ⟨s1, noClock_exec s1⟩)
    ((congrFun (congrFun castVoteEntry_eq ACC_MEM_LO) _).trans
      (entryWithPda_route voteRecord.gate (fun bump => (castVote bump).run noClock) _ _ (slots rec hNe)
        (Nat.le_refl 3) (nonDup rec hNe)))

/-- The unsafe entry point against its contract, which only requires a valid address for the bump of the caller. -/
theorem castVoteGivenBump_verified (rec : Pubkey) (hNe : Distinct rec) :
    let x := inputs rec
    let bump := voteRecordGivenBump.spec.bump.byte x
    Verified (guardContract (voteRecordGivenBump.matchesPda x) ((castVote bump).model x 0))
      (fun _ _ => False) ⟨progId, metas rec, [voter]⟩ (chain rec) (start rec hNe) (castVoteGivenBumpEntry ACC_MEM_LO)
      (dirtyData (slots rec hNe) [idx rec 1])
      (fun t => voteRecordGivenBump.matchesPda x = true ∧
        (castVote bump).toUpdate.Written x 0 ((slots rec hNe).dataPtr (idx rec 1)) (slots rec hNe).sPre t) :=
  verifySlots_withPdaExt voteRecordGivenBump.gate (fun bump => (castVote bump).toUpdate) castVote_safe castVote_bounded
    (slots rec hNe) (idx rec) (nonDup rec hNe) (given_bounded rec) STACK_MEM_HI 0 ⟨by decide, by decide⟩ (by decide)
    (fun s1 _ _ _ => ⟨s1, noClock_exec s1⟩)
    ((congrFun (congrFun castVoteGivenBumpEntry_eq ACC_MEM_LO) _).trans
      (entryWithPda_route voteRecordGivenBump.gate (fun bump => (castVote bump).run noClock) _ _ (slots rec hNe)
        (Nat.le_refl 3) (nonDup rec hNe)))

/-! ### 4. Concrete transactions

Each theorem runs an entry point on the serialized transaction of a chain with one record account, and commits the
result. The kernel does not run the bump search inside the entry point. It decides `record_canonical` and
`secondRecord_valid`, and the two theorems of section 3 carry them to the entry points. -/

/-- The transaction that votes with `rec` as the record account. -/
private abbrev voteTx (rec : Pubkey) : SvmState := serializeTx (chain rec) (metas rec) [voter] voteIx progId

private abbrev committed (rec : Pubkey) (entry : Ptr → SolanaM Unit) : Chain :=
  commitStep (chain rec) ⟨progId, metas rec, [voter]⟩ (entry ACC_MEM_LO (voteTx rec))

/-- The record account after the vote: the choice `7`, then the bump. -/
private def voted (rec : Pubkey) (bump : UInt64) : ChainAcct :=
  ⟨rec, progId, 1000, ByteArray.mk (u64ToLeBytes 7 ++ u64ToLeBytes bump).toArray, false⟩

private theorem chain_rec (rec : Pubkey) (hNe : Distinct rec) :
    (chain rec).acctOrEmpty rec = ⟨rec, progId, 1000, ByteArray.mk (Array.replicate 16 0), false⟩ := by
  simp [Chain.acctOrEmpty, chain, Ne.symm hNe.1]

private theorem vote_eval (rec : Pubkey) (hNe : Distinct rec) (bump : UInt8) :
    (castVote bump).toUpdate.eval (inputs rec) 0 = .ok [(0, 7), (8, bump.toUInt64)] := by
  rw [Query.Update.eval_ok]
  refine ⟨(by decide : (8 : UInt64).toNat ≤ voteIx.size), 7,
    (guardedRead_eval_ok_iff ..).mpr ⟨fun p hp => ?_, by simp [castVote], ?_⟩, (), rfl, rfl⟩
  · simp only [castVote, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact {
        writable := fun _ => by simp [Query.inputs, metas, idx, prefixIndex, metaIsWritable]
        signer   := fun h => (by cases h)
        owner    := by
          change ((chain rec).acctOrEmpty rec).owner = progId
          rw [chain_rec rec hNe]
        minSize  := fun _ => by
          change (16 : UInt64) ≤ UInt64.ofNat ((chain rec).acctOrEmpty rec).data.size
          rw [chain_rec rec hNe]
          exact (by decide : (16 : UInt64) ≤ UInt64.ofNat 16)
        magic    := fun _ _ h => (by cases h)
        tag      := fun _ _ h => (by cases h)
        lamports := fun _ => by
          change ((chain rec).acctOrEmpty rec).lamports ≠ 0
          rw [chain_rec rec hNe]
          exact (by decide : (1000 : UInt64) ≠ 0) }
    · exact {
        writable := fun h => (by cases h)
        signer   := fun _ => by simp [Query.inputs, metas, idx, prefixIndex]
        owner    := trivial
        minSize  := fun h => absurd h (by decide)
        magic    := fun _ _ h => (by cases h)
        tag      := fun _ _ h => (by cases h)
        lamports := fun h => (by cases h) }
  · exact congrArg Except.ok (by decide +kernel : byteArrayReadU64 voteIx 0 = 7)

private theorem vote_commits (rec : Pubkey) (hNe : Distinct rec) (bump : UInt8) {entry : Ptr → SolanaM Unit}
    {W : Ptr → Prop} {view : SvmState → Prop}
    (h : Verified (guardContract true ((castVote bump).model (inputs rec) 0)) (fun _ _ => False)
      ⟨progId, metas rec, [voter]⟩ (chain rec) (voteTx rec) (entry ACC_MEM_LO) W view) :
    (∃ s', entry ACC_MEM_LO (voteTx rec) = .ok () s') ∧
    (committed rec entry).accts rec = some (voted rec bump.toUInt64) := by
  have hModel : (castVote bump).model (inputs rec) 0 = .words rec [(0, 7), (8, bump.toUInt64)] := by
    unfold VerifiedHandler.model Query.Update.model
    rw [vote_eval rec hNe bump]
    rfl
  rw [hModel] at h
  have hWr : metaIsWritable (metas rec) rec = true := by simp [metas, metaIsWritable]
  have hOk : (guardContract true (.words rec [(0, 7), (8, bump.toUInt64)])).Enabled (fun _ _ => False)
      ⟨progId, metas rec, [voter]⟩ (chain rec).acctOrEmpty := by
    refine ⟨rfl, Contract.words_enabled (db := (chain rec).acctOrEmpty) hWr (by rw [chain_rec rec hNe]) ?_⟩
    rw [chain_rec rec hNe]
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact (by decide : (0 : UInt64).toNat + 8 ≤ 16)
    · exact (by decide : (8 : UInt64).toNat + 8 ≤ 16)
  obtain ⟨_, s', hExec, _⟩ := h.forward hOk
  refine ⟨⟨s', hExec.run⟩, ?_⟩
  have hOut := (outcome_of_validates h.valid).2
  rw [hExec.run] at hOut
  unfold committed
  rw [hExec.run, hOut]
  have hAcct : (Contract.words rec [(0, 7), (8, bump.toUInt64)]).apply (chain rec).acctOrEmpty rec =
      voted rec bump.toUInt64 := by
    simp only [Contract.words, Contract.apply, ↓reduceIte, chain_rec rec hNe]
    refine congrArg (fun data => (⟨rec, progId, 1000, data, false⟩ : ChainAcct)) (congrArg ByteArray.mk ?_)
    rfl
  change (if metaIsWritable (metas rec) rec = true then _ else _) = _
  rw [ite_eq_left hWr]
  change (if ((Contract.words rec [(0, 7), (8, bump.toUInt64)]).apply (chain rec).acctOrEmpty rec).lamports == 0
    then none else some ((Contract.words rec [(0, 7), (8, bump.toUInt64)]).apply (chain rec).acctOrEmpty rec)) = _
  rw [hAcct]
  rfl

/-- `castVoteEntry` accepts the canonical record and commits the choice `7` and the canonical bump `255`. -/
theorem canonical_record_accepted :
    (∃ s', castVoteEntry ACC_MEM_LO (voteTx record) = .ok () s') ∧
    (committed record castVoteEntry).accts record = some (voted record 255) := by
  have hBump : voteRecord.bump (inputs record) = 255 := by
    unfold PdaCheck.bump
    rw [canonical_eq]
    rfl
  have hMatch : voteRecord.matchesPda (inputs record) = true := by
    rw [PdaCheck.matchesPda_iff, hBump]
    exact canonical_eq record
  have h := castVote_verified record record_distinct
  dsimp only at h
  rw [hMatch, hBump] at h
  exact vote_commits record record_distinct 255 h

/-- `castVoteEntry` rejects the second valid address of the same seeds, and the chain does not change. -/
theorem second_record_rejected :
    (∃ s', castVoteEntry ACC_MEM_LO (voteTx secondRecord) = .err Err.invalidSeeds s') ∧
    committed secondRecord castVoteEntry = chain secondRecord := by
  obtain ⟨s', hErr, _, _, hChain⟩ := runWithPda_reject_before_mutation voteRecord
    (fun bump => (castVote bump).run noClock) (chain secondRecord) ⟨progId, metas secondRecord, [voter]⟩
    (decodes secondRecord secondRecord_distinct) (bounded _) ⟨by decide, by decide⟩ (by decide)
    (voteRecord.gate.ptrsAbove_slotCursor _ (idx _) (nonDup _ _) (Nat.le_refl _) (bounded _)) second_no_match
  have hRoute : castVoteEntry ACC_MEM_LO (voteTx secondRecord) = _ :=
    (congrFun (congrFun castVoteEntry_eq ACC_MEM_LO) _).trans
      (entryWithPda_route voteRecord.gate (fun bump => (castVote bump).run noClock) _ STACK_MEM_HI
        (slots secondRecord secondRecord_distinct) (Nat.le_refl 3) (nonDup _ _))
  unfold committed
  rw [hRoute]
  exact ⟨⟨s', hErr⟩, hChain⟩

/-- **The attack on a bump from the instruction.** `castVoteGivenBumpEntry` accepts the second address and commits a
    vote there, at an address that is not the canonical record of this proposal and voter. -/
theorem second_record_accepted_by_given_bump :
    (∃ s', castVoteGivenBumpEntry ACC_MEM_LO (voteTx secondRecord) = .ok () s') ∧
    (committed secondRecord castVoteGivenBumpEntry).accts secondRecord = some (voted secondRecord 254) := by
  have h := castVoteGivenBump_verified secondRecord secondRecord_distinct
  dsimp only at h
  rw [second_given_match, show voteRecordGivenBump.spec.bump.byte (inputs secondRecord) = 254 from voteIx_bump] at h
  exact vote_commits secondRecord secondRecord_distinct 254 h

end LeanSVM.Verify.DslPdaCanonicalTest

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslPdaCanonicalTest."
