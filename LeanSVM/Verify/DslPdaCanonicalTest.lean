import LeanSVM.Verify.Arguments
import LeanSVM.Verify.DslPdaCanonical
import LeanSVM.Verify.TransactionHandlerPda
import LeanSVM.Verify.DslAuto
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.Hygiene
import LeanSVM.Compiler.CertifyDriver

/-!
# LeanSVM.Verify.DslPdaCanonicalTest

A vote record that must be unique for its proposal and voter (`lean-svm#137`):
1. `castVoteEntry` passes the strict certificate gate with 0 heap.
2. The seeds have two real valid addresses, with bumps `255` and `254`. The canonical check accepts the account at
   the first and rejects the account at the second. This is what the check is for: a second record for the same
   proposal and voter would be a second vote.
3. `castVote_did`: what a successful vote did, for any record account.
4. `canonical_record_accepted`, `second_record_rejected`: the entry point on concrete serialized transactions, up to
   the committed accounts.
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

arguments VoteArgs where
  choice : u64 @ 0

/-- Store the choice, and the canonical bump for later signing. -/
def castVote (check : PdaSigner (Fin 3)) (_ : UInt64) : Handler 1 (Fin 3) 8 UInt64 Unit where
  targets := fun _ => 1
  specs   := [(1, { writable := true, owner := .program, minSize := 16 }), (2, { signer := true })]
  read    := VoteArgs.arg.choice
  compute := fun _ _ => Query.Scalar.pure ()
  fields  := fun _ choice _ _ => Writes.put 0 choice (Writes.put 8 check.bump.toUInt64 Writes.nil)
  event   := fun choice _ _ => ⟨1, choice, 0, 0, 0⟩

def castVoteEntry (input : Ptr) : SolanaM Unit :=
  unroll_entry (Handler.entryPda voteRecord castVote (input := input))

theorem castVoteEntry_eq : castVoteEntry = fun input => Handler.entryPda voteRecord castVote (input := input) :=
  funext fun _ => verifiedBody_eq _ _

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← Lean.getEnv
  for entry in [``castVoteEntry] do
    match LeanSVM.Compiler.compileEntrypointCertifiedStrict env entry with
    | .ok res =>
      if !res.lowerValid then throwError "lowerValid=false for {entry}"
      if res.heapBytes != 0 then throwError "{res.heapBytes}B heap for {entry}"
      IO.println s!"[STRICT-CERT OK] {entry}: insns={res.insns.size} heap={res.heapBytes}B lowerValid={res.lowerValid}"
    | .error err => throwError "compileEntrypointCertifiedStrict failed for {entry}: {err}"

/-! ### 2. Two real addresses for the same seeds -/

def progId : Pubkey :=
  ⟨0x4142434445464748, 0x5152535455565758, 0x6162636465666768, 0x7172737475767778⟩
def proposal : Pubkey :=
  ⟨0x0102030405060708, 0x1112131415161718, 0x2122232425262728, 0x3132333435363738⟩
def voter : Pubkey :=
  ⟨1, 0x191a1b1c1d1e1f20, 0x292a2b2c2d2e2f30, 0x393a3b3c3d3e3f40⟩

def seedBytes : List UInt8 := u32ToLeBytes 0x45544f56 ++ pubkeyToBytes proposal ++ pubkeyToBytes voter

/-- The canonical record address (bump `255`). -/
@[irreducible] def record : Pubkey := createProgramAddress (seedBytes ++ [255]) progId

/-- A second valid address of the same seeds (bump `254`). -/
@[irreducible] def secondRecord : Pubkey := createProgramAddress (seedBytes ++ [254]) progId

/-- Kernel-decided: the search finds `record` with bump `255`. -/
theorem record_canonical : tryFindPda seedBytes (pubkeyToBytes progId) = some (pubkeyToBytes record, 255) := by
  decide +kernel

/-- Kernel-decided: `secondRecord` is a real valid program address of the same seeds, and a different one. -/
theorem secondRecord_valid :
    pdaMatchesBytes [ByteArray.mk (u32ToLeBytes 0x45544f56).toArray, ByteArray.mk (pubkeyToBytes proposal).toArray,
      ByteArray.mk (pubkeyToBytes voter).toArray, ByteArray.mk #[254]] progId secondRecord = true ∧
    secondRecord ≠ record := by
  decide +kernel

/-- Instruction: the choice `7` as `u64`. -/
private def voteIx : ByteArray := ByteArray.mk (u64ToLeBytes 7).toArray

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

private theorem record_bump : voteRecord.bump (inputs record) = 255 := by
  unfold PdaCheck.bump
  rw [canonical_eq]
  rfl

private theorem record_match : voteRecord.matchesPda (inputs record) = true := by
  rw [PdaCheck.matchesPda_iff, record_bump]
  exact canonical_eq record

private theorem ptrsAbove (rec : Pubkey) (hNe : Distinct rec) :
    voteRecord.ptrsAbove (Query.slotCursor (slots rec hNe) (idx rec)) STACK_MEM_HI :=
  voteRecord.gate.ptrsAbove_slotCursor _ (idx rec) (nonDup rec hNe) (Nat.le_refl _) (bounded rec)

private theorem stackHi : (STACK_MEM_LO.toNat + 144 ≤ STACK_MEM_HI.toNat ∧ STACK_MEM_HI.toNat ≤ STACK_MEM_HI.toNat) ∧
    STACK_MEM_HI.toNat % 8 = 0 := by decide

/-- The check alone accepts the canonical record, returns its bump, and changes only stack memory. -/
theorem check_accepts_record :
    ∃ s', voteRecord.run (Query.slotCursor (slots record record_distinct) (idx record)) (start record record_distinct) =
        .ok 255 s' ∧ MemStackOr (start record record_distinct) s' (fun _ => False) := by
  obtain ⟨s', hOk⟩ := (voteRecord.ok_iff (decodes record record_distinct) (bounded _) stackHi.1 stackHi.2
    (ptrsAbove _ _)).mpr (canonical_eq record)
  exact ⟨s', hOk, (voteRecord.ok_frame (decodes record record_distinct) (bounded _) stackHi.1 stackHi.2
    (ptrsAbove _ _) hOk).2.2.1⟩

/-- If the check accepts any account as the record of this proposal and voter, it is `record`, with bump `255`. -/
theorem accepted_record_unique (rec : Pubkey) (hNe : Distinct rec) {b : UInt8} {s' : SvmState}
    (hOk : voteRecord.run (Query.slotCursor (slots rec hNe) (idx rec)) (start rec hNe) = .ok b s') :
    rec = record ∧ b = 255 := by
  obtain ⟨_, hRecord, _⟩ := check_accepts_record
  exact voteRecord.run_unique voteRecord (x₁ := inputs rec) (x₂ := inputs record) rfl rfl
    (decodes rec hNe) (bounded _) stackHi.1 stackHi.2 (ptrsAbove _ _)
    (decodes record record_distinct) (bounded _) stackHi.1 stackHi.2 (ptrsAbove _ _) hOk hRecord

/-! ### 3. The whole entry point -/

private theorem castVote_bounded (check : PdaSigner (Fin 3)) (now : UInt64) :
    (castVote check now).toUpdateN.Bounded := by
  dsl_bounded castVote check now

private theorem castVote_safe (check : PdaSigner (Fin 3)) (now : UInt64) : (castVote check now).toUpdateN.Safe := by
  dsl_safe castVote check now

/-- What a successful vote did, on any accounts: the record is at the one address of its proposal and voter, and got
    the choice and the bump of that address. -/
theorem castVote_did {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {calls : List CpiCall} (bounds : AgaveTxBounds c ms sg ix)
    (ran : RanCalling castVoteEntry c ms sg ix pid c' calls) :
    ∃ (x : Query.Inputs (Fin 3)) (choice : UInt64), Saw x c ms sg ix pid ∧ voteRecord.matchesPda x = true ∧
      calls = [] ∧ Wrote c c' pid [(x.key 1, [(0, choice), (8, (voteRecord.bump x).toUInt64)])] := by
  rw [castVoteEntry_eq] at ran
  obtain ⟨_, choice, _, saw, checked, -, -, -, -, none, wrote⟩ :=
    Handler.ran_pda_no_call castVote (fun _ => castVote_safe _ _) (fun _ => castVote_bounded _ _)
      (fun _ _ _ _ => rfl) bounds ran
  exact ⟨_, choice, saw, checked, none, wrote⟩

/-! ### 4. Concrete transactions: the kernel runs the entry point, with its search -/

deriving instance DecidableEq for Except

/-- The bytes of the record after the vote with `rec` as the record account, or the error code. -/
private def voted (rec : Pubkey) : Except UInt64 (Option (List UInt8)) :=
  match castVoteEntry ACC_MEM_LO (serializeTx (chain rec) (metas rec) [voter] voteIx progId) with
  | .ok _ s => .ok (((commitStep (chain rec) ⟨progId, metas rec, [voter]⟩ (.ok () s)).accts rec).map
      fun a => a.data.data.toList)
  | .err e _ => .error e

/-- `castVoteEntry` accepts the canonical record and commits the choice `7` and the canonical bump `255`. -/
theorem canonical_record_accepted : voted record = .ok (some (u64ToLeBytes 7 ++ u64ToLeBytes 255)) := by
  decide +kernel

/-- `castVoteEntry` rejects the second valid address of the same seeds. -/
theorem second_record_rejected : voted secondRecord = .error Err.invalidSeeds := by decide +kernel

end LeanSVM.Verify.DslPdaCanonicalTest

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslPdaCanonicalTest."
