import LeanSVM.Verify.DslPdaEntry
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
  pda_entry voteRecord (fun bump => (castVote bump).run noClock) input

theorem castVoteEntry_eq :
    castVoteEntry = fun input => entryWithPda voteRecord.gate (fun bump => (castVote bump).run noClock) input :=
  funext fun _ => verifiedBody_eq _ _

/-- The unsafe variant: the caller sends the bump in instruction byte 8. -/
def voteRecordGivenBump : VerifiedPdaCheckExt (Fin 3) where
  spec     := { tag := 0x45544f56, seed1 := .account 0, seed2 := .account 2, bump := .ix 8 }
  expected := .account 1

def castVoteGivenBumpEntry (input : Ptr) : SolanaM Unit :=
  pda_entry voteRecordGivenBump (fun bump => (castVote bump).run noClock) input

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← Lean.getEnv
  for entry in [``castVoteEntry, ``castVoteGivenBumpEntry] do
    match LeanSVM.Compiler.compileEntrypointCertifiedStrict env entry with
    | .ok res =>
      if !res.lowerValid then throwError "lowerValid=false for {entry}"
      if res.heapBytes != 0 then throwError "{res.heapBytes}B heap for {entry}"
      IO.println s!"[STRICT-CERT OK] {entry}: heap={res.heapBytes}B lowerValid={res.lowerValid}"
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
    pdaMatchesBytes [ByteArray.mk (seedBytes ++ [254]).toArray] progId secondRecord = true ∧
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

/-- The canonical check accepts the canonical record and returns its bump. -/
theorem canonical_record_accepted :
    ∃ s', voteRecord.run (Query.slotCursor (slots record record_distinct) (idx _)) (start record record_distinct) =
      .ok 255 s' :=
  (voteRecord.ok_iff (decodes _ _) (bounded _) ⟨by decide, by decide⟩ (by decide)
    (voteRecord.gate.ptrsAbove_slotCursor _ (idx _) (nonDup _ _) (Nat.le_refl _) (bounded _))).mpr (canonical_eq record)

private theorem second_no_match : voteRecord.matchesPda (inputs secondRecord) = false := by
  refine Bool.eq_false_iff.mpr fun h => secondRecord_valid.2 ?_
  rw [PdaCheck.matchesPda_iff, canonical_eq] at h
  exact (pubkeyToBytes_injective (congrArg Prod.fst (Option.some.inj h))).symm

/-- The canonical check rejects the second valid address, before the vote is stored: the chain does not change. -/
theorem second_record_rejected :
    let run := runUpdateWithPdaExt voteRecord (fun bump => (castVote bump).toUpdate) noClock
      (Query.slotCursor (slots secondRecord secondRecord_distinct) (idx _)) (start secondRecord secondRecord_distinct)
    (∃ s', run = .err Err.invalidSeeds s') ∧
    commitStep (chain secondRecord) ⟨progId, metas secondRecord, [voter]⟩ run = chain secondRecord := by
  obtain ⟨s', hErr, _, _, hChain⟩ := runWithPda_reject_before_mutation voteRecord
    (fun bump => (castVote bump).toUpdate.run noClock) (chain secondRecord) ⟨progId, metas secondRecord, [voter]⟩
    (decodes secondRecord secondRecord_distinct) (bounded _) ⟨by decide, by decide⟩ (by decide)
    (voteRecord.gate.ptrsAbove_slotCursor _ (idx _) (nonDup _ _) (Nat.le_refl _) (bounded _)) second_no_match
  exact ⟨⟨s', hErr⟩, hChain⟩

private theorem given_bounded : voteRecordGivenBump.bounded (inputs secondRecord) := by
  refine ⟨⟨trivial, trivial, trivial, trivial, ?_⟩, trivial⟩
  change (8 : UInt64).toNat + 1 ≤ (UInt64.ofNat voteIx.size).toNat
  decide

/-- The check with a given bump accepts the second address. This is why it is not safe for unique records. -/
theorem second_record_accepted_by_given_bump :
    ∃ s', voteRecordGivenBump.run (Query.slotCursor (slots secondRecord secondRecord_distinct) (idx _))
      (start secondRecord secondRecord_distinct) = .ok () s' := by
  refine (voteRecordGivenBump.ok_iff (decodes _ _) given_bounded ⟨by decide, by decide⟩ (by decide)
    (voteRecordGivenBump.ptrsAbove_slotCursor _ (idx _) (nonDup _ _) (Nat.le_refl _) given_bounded)).mpr ?_
  have hBump : byteArrayRead voteIx 8 = 254 := by decide +kernel
  have hBytes : voteRecordGivenBump.spec.flatBytes (inputs secondRecord) = seedBytes ++ [254] := by
    rw [← hBump]
    exact congrArg (· ++ [byteArrayRead voteIx 8]) (List.append_nil seedBytes)
  have hValid := secondRecord_valid.1
  unfold VerifiedPdaCheckExt.matchesPda
  unfold pdaMatchesBytes
  unfold pdaMatchesBytes at hValid
  rw [PdaSeedSpecExt.flattenSeedBytes_seedList, hBytes]
  change ((Sha256.hash (seedBytes ++ [254] ++ pubkeyToBytes progId ++ pdaMarkerBytes) == pubkeyToBytes secondRecord) &&
    Ed25519.isOffCurveBytes (Sha256.hash (seedBytes ++ [254] ++ pubkeyToBytes progId ++ pdaMarkerBytes))) = true
  simpa [flattenSeedBytes] using hValid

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

end LeanSVM.Verify.DslPdaCanonicalTest

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslPdaCanonicalTest."
