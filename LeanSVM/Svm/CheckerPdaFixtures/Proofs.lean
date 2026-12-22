import LeanSVM.Svm.CheckerPdaFixtures.Audit

/-!
# LeanSVM.Svm.CheckerPdaFixtures.Proofs

Proof half of the fixture.
-/

set_option autoImplicit false

namespace LeanSVM.Svm.CheckerPdaFixtures.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.DslPdaExt
open LeanSVM.Verify.VerifiedHandler LeanSVM.Svm.CheckerPdaFixtures

def progId : Pubkey := ⟨9, 0, 0, 0⟩
def proposal : Pubkey := ⟨1, 0, 0, 0⟩
def voter : Pubkey := ⟨2, 0, 0, 0⟩

def seedBytes : List UInt8 := u32ToLeBytes 0x45544f56 ++ pubkeyToBytes proposal ++ pubkeyToBytes voter

/-- The address that the search finds, as four words. -/
@[irreducible] def record : Pubkey :=
  match tryFindPda seedBytes (pubkeyToBytes progId) with
  | some (address, _) => memReadPubkey (fun a => address.getD a.toNat 0) 0
  | none => ⟨0, 0, 0, 0⟩

theorem record_found :
    (tryFindPda seedBytes (pubkeyToBytes progId)).any (fun found => found.1 == pubkeyToBytes record) = true := by
  decide +kernel

/-- The bump that the search finds. -/
@[irreducible] def foundBump : UInt8 := ((tryFindPda seedBytes (pubkeyToBytes progId)).map Prod.snd).getD 0

def account : ChainAcct :=
  ⟨record, progId, 1, ByteArray.mk #[0, 0, 0, 0, 0, 0, 0, 0, foundBump, 0, 0, 0, 0, 0, 0, 0], false⟩

/-- A vote for choice 7, signed by the voter. -/
def inputs : Query.Inputs (Fin 3) where
  key := fun i => match i with
    | 0 => proposal
    | 1 => record
    | 2 => voter
  acct := fun _ => account
  signer := fun _ => true
  writable := fun _ => true
  ix := ByteArray.mk (u64ToLeBytes 7).toArray
  pid := progId

theorem accepted : Impl.voteRecord.matchesPda inputs = true := by
  have hSeeds : Impl.voteRecord.flatBytes inputs = seedBytes := List.append_nil seedBytes
  unfold PdaCheck.matchesPda PdaSeeds.canonical
  rw [hSeeds]
  exact record_found

theorem bump_found : Impl.voteRecord.bump inputs = foundBump := by
  have hSeeds : Impl.voteRecord.flatBytes inputs = seedBytes := List.append_nil seedBytes
  unfold PdaCheck.bump PdaSeeds.canonical foundBump
  rw [hSeeds]
  rfl

theorem stored : (Impl.voteRecord.canonical inputs).map Prod.snd = some foundBump := by
  rw [(PdaCheck.matchesPda_iff _ _).mp accepted, bump_found, Option.map_some]

theorem holds : Audit.HoldsFoundBump inputs (inputs.acct 1) := stored

theorem hot_path_accepted : (Impl.voteRecord.storedBump (holder := 1) (off := 8)).matchesPda inputs = true := by
  refine PdaCheck.storedBump_of_matchesPda _ rfl ?_ accepted
  rw [bump_found]
  rfl

theorem read_new_bump {pda : Pubkey → Pubkey → Prop} {scope : Scope} {db : AccountDb} {k : Pubkey} {choice : UInt64}
    {bump : UInt8} (hOk : (Contract.words k [(0, choice), (8, bump.toUInt64)]).Enabled pda scope db) :
    byteArrayRead ((Contract.words k [(0, choice), (8, bump.toUInt64)]).apply db k).data 8 = bump := by
  have hSize := hOk.2.1.2.2
  simp only [Contract.words, Contract.apply, ↓reduceIte] at hSize ⊢
  have hPos : 0 < (u64ToLeBytes bump.toUInt64).length := by simp [u64ToLeBytes]
  have hLt : 8 < (patch (db k).data (0 : UInt64).toNat (u64ToLeBytes choice)).size :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hPos) hSize
  rw [patch_byte hLt]
  simp [u64ToLeBytes]

theorem read_old_bump (db : AccountDb) (k : Pubkey) (choice : UInt64) :
    byteArrayRead ((Contract.words k [(0, choice)]).apply db k).data 8 = byteArrayRead (db k).data 8 := by
  simp only [Contract.words, Contract.apply, ↓reduceIte]
  by_cases hSize : 8 < (db k).data.size
  · rw [patch_byte hSize]
    simp [u64ToLeBytes, byteArrayRead, hSize]
  · simp [byteArrayRead, hSize]

theorem vote_stores (pda : Pubkey → Pubkey → Prop) (scope : Scope) (x : Query.Inputs (Fin 3)) (slot : UInt64)
    (db : AccountDb) (hMatch : Impl.voteRecord.matchesPda x = true)
    (hOk : ((Impl.castVote (Impl.voteRecord.bump x)).model x slot).Enabled pda scope db) :
    Audit.HoldsFoundBump x (((Impl.castVote (Impl.voteRecord.bump x)).model x slot).apply db (x.key 1)) := by
  unfold Audit.HoldsFoundBump
  rw [(PdaCheck.matchesPda_iff _ _).mp hMatch, Option.map_some]
  generalize Impl.voteRecord.bump x = bump at hOk ⊢
  unfold VerifiedHandler.model Query.Update.model at hOk ⊢
  cases hEval : (Impl.castVote bump).toUpdate.eval x slot with
  | error _ =>
    rw [hEval] at hOk
    exact absurd hOk Bool.false_ne_true
  | ok fs =>
    rw [hEval] at hOk
    obtain ⟨_, choice, _, _, _, rfl⟩ := (Query.Update.eval_ok ..).mp hEval
    exact congrArg some (read_new_bump hOk).symm

theorem vote_runs (bump : UInt8) : ∃ fs, (Impl.castVote bump).toUpdate.eval inputs 0 = .ok fs := by
  refine ⟨[(0, 7), (8, bump.toUInt64)], (Query.Update.eval_ok ..).mpr
    ⟨(by decide), 7, (guardedRead_eval_ok_iff ..).mpr ⟨fun q hq => ?_, by simp [Impl.castVote], ?_⟩, (), rfl, rfl⟩⟩
  · simp only [Impl.castVote, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact {
        writable := fun _ => rfl
        signer   := fun h => (by cases h)
        owner    := rfl
        minSize  := fun _ => (by decide : (16 : UInt64) ≤ UInt64.ofNat 16)
        magic    := fun _ _ h => (by cases h)
        tag      := fun _ _ h => (by cases h)
        lamports := fun _ => (by decide : account.lamports ≠ 0) }
    · exact {
        writable := fun h => (by cases h)
        signer   := fun _ => rfl
        owner    := trivial
        minSize  := fun h => absurd h (by decide)
        magic    := fun _ _ h => (by cases h)
        tag      := fun _ _ h => (by cases h)
        lamports := fun h => (by cases h) }
  · exact congrArg Except.ok (by decide +kernel : byteArrayReadU64 (ByteArray.mk (u64ToLeBytes 7).toArray) 0 = 7)

theorem vote_possible : ((Impl.castVote (Impl.voteRecord.bump inputs)).model inputs 0).Enabled (fun _ _ => False)
    ⟨progId, [⟨record, true⟩], [voter]⟩ (fun _ => account) := by
  generalize Impl.voteRecord.bump inputs = bump
  obtain ⟨fs, hEval⟩ := vote_runs bump
  unfold VerifiedHandler.model Query.Update.model
  rw [hEval]
  obtain ⟨_, choice, _, _, _, rfl⟩ := (Query.Update.eval_ok ..).mp hEval
  refine Contract.words_enabled (db := fun _ => account) ?_ rfl fun f hf => ?_
  · change metaIsWritable [⟨record, true⟩] record = true
    simp [metaIsWritable]
  · change f ∈ [((0 : UInt64), choice), (8, bump.toUInt64)] at hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact (by decide : (0 : UInt64).toNat + 8 ≤ 16)
    · exact (by decide : (8 : UInt64).toNat + 8 ≤ 16)

theorem change_keeps (x : Query.Inputs (Fin 3)) (slot : UInt64) (db : AccountDb)
    (h : Audit.HoldsFoundBump x (db (x.key 1))) :
    Audit.HoldsFoundBump x ((Impl.changeVote.model x slot).apply db (x.key 1)) := by
  unfold Audit.HoldsFoundBump at h ⊢
  rw [h]
  unfold VerifiedHandler.model Query.Update.model
  cases hEval : Impl.changeVote.toUpdate.eval x slot with
  | error _ => rfl
  | ok fs =>
    obtain ⟨_, choice, _, _, _, rfl⟩ := (Query.Update.eval_ok ..).mp hEval
    exact congrArg some (read_old_bump db (x.key 1) choice).symm

theorem hot_path (x : Query.Inputs (Fin 3)) (hHolds : Audit.HoldsFoundBump x (x.acct 1))
    (h : (Impl.voteRecord.storedBump (holder := 1) (off := 8)).matchesPda x = true) :
    Impl.voteRecord.matchesPda x = true :=
  Impl.voteRecord.matchesPda_of_storedBump (holder := 1) (off := 8) hHolds h

theorem same_record (x y : Query.Inputs (Fin 3)) (h0 : x.key 0 = y.key 0) (h2 : x.key 2 = y.key 2)
    (hPid : x.pid = y.pid)
    (hx : Impl.voteRecord.matchesPda x = true) (hy : Impl.voteRecord.matchesPda y = true) : x.key 1 = y.key 1 := by
  refine PdaCheck.unique Impl.voteRecord Impl.voteRecord ?_ hPid hx hy
  change u32ToLeBytes 0x45544f56 ++ pubkeyToBytes (x.key 0) ++ pubkeyToBytes (x.key 2) ++ [] = _
  rw [h0, h2]
  rfl

theorem audit_complete : Audit.AllPromises :=
  ⟨⟨⟨fun _ => DslEvent.verifiedBody_eq _ _, fun _ => DslEvent.verifiedBody_eq _ _⟩, same_record⟩,
    ⟨inputs, by decide, accepted⟩, ⟨vote_stores, change_keeps⟩,
    ⟨_, _, inputs, 0, _, accepted, vote_possible⟩, hot_path, inputs, holds, hot_path_accepted⟩

end LeanSVM.Svm.CheckerPdaFixtures.Proofs
