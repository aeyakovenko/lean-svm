import LeanSVM.Svm.CheckerPdaFixtures.Audit

/-!
# LeanSVM.Svm.CheckerPdaFixtures.Proofs

Proof half of the fixture.
-/

set_option autoImplicit false

namespace LeanSVM.Svm.CheckerPdaFixtures.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.DslPdaExt
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite LeanSVM.Svm.CheckerPdaFixtures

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
  unfold VerifiedHandlerN.model UpdateN.model at hOk ⊢
  cases hEval : (Impl.castVote bump).toUpdateN.eval x slot with
  | error _ =>
    rw [hEval] at hOk
    exact absurd hOk Bool.false_ne_true
  | ok fs =>
    rw [hEval] at hOk
    obtain ⟨_, choice, _, _, _, rfl⟩ := (UpdateN.eval_ok ..).mp hEval
    exact congrArg some (read_new_bump hOk.2).symm

theorem change_keeps (x : Query.Inputs (Fin 3)) (slot : UInt64) (db : AccountDb)
    (h : Audit.HoldsFoundBump x (db (x.key 1))) :
    Audit.HoldsFoundBump x ((Impl.changeVote.model x slot).apply db (x.key 1)) := by
  unfold Audit.HoldsFoundBump at h ⊢
  rw [h]
  unfold VerifiedHandlerN.model UpdateN.model
  cases hEval : Impl.changeVote.toUpdateN.eval x slot with
  | error _ => rfl
  | ok fs =>
    obtain ⟨_, choice, _, _, _, rfl⟩ := (UpdateN.eval_ok ..).mp hEval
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

/-! ### Two transactions that succeed -/

/-- The data of a record: the choice, then the bump. -/
def recordData (choice : UInt64) (bump : UInt8) : ByteArray :=
  ByteArray.mk (u64ToLeBytes choice ++ u64ToLeBytes bump.toUInt64).toArray

def accounts (data : ByteArray) (k : Pubkey) : Option ChainAcct :=
  if k = proposal then some ⟨proposal, progId, 1, ByteArray.empty, false⟩
  else if k = record then some ⟨record, progId, 1, data, false⟩
  else if k = voter then some ⟨voter, ⟨0, 0, 0, 0⟩, 1, ByteArray.empty, false⟩
  else none

theorem accounts_key (data : ByteArray) (k : Pubkey) (a : ChainAcct) (h : accounts data k = some a) : a.key = k := by
  unfold accounts at h
  split at h
  · rename_i eq
    cases h
    exact eq.symm
  split at h
  · rename_i eq
    cases h
    exact eq.symm
  split at h
  · rename_i eq
    cases h
    exact eq.symm
  · cases h

def bank (data : ByteArray) : Chain := { accts := accounts data, keysConsistent := accounts_key data }

def metas : List TxAccMeta := [⟨proposal, false⟩, ⟨record, true⟩, ⟨voter, false⟩]

/-- The instruction: the choice. -/
def choose (choice : UInt64) : ByteArray := ByteArray.mk (u64ToLeBytes choice).toArray

def start (data : ByteArray) (choice : UInt64) : SvmState :=
  { serializeTxWithCpi (bank data) metas [voter] (choose choice) progId defaultCpiHandler with
    linkedCalleeProgs := [], cpiReturnDataHandler := fun _ _ => none }

/-- The choice and the bump in the record after the transaction, and the number of calls, if the run succeeds. -/
def result (entry : Ptr → SolanaM Unit) (data : ByteArray) (choice : UInt64) : Option (UInt64 × UInt8 × Nat) :=
  match entry ACC_MEM_LO (start data choice) with
  | .ok _ post =>
    if EndAccepted (bank data) metas [voter] progId post then
      ((reapZeroLamportAccounts (commitIx (bank data) metas [voter] post)).accts record).map fun a =>
        (byteArrayReadU64 a.data 0, byteArrayRead a.data 8, post.cpiCalls.length)
    else none
  | .err _ _ => none

theorem changes {program : Pubkey → Pubkey → Deployment} {entry : Ptr → SolanaM Unit}
    (is : ∀ pid key, program pid key = .anyone pid entry (fun k => k = key) (fun k => k = key))
    {data : ByteArray} {choice : UInt64} {before : ChainAcct → Prop}
    {old : UInt64} (done : result entry data choice = some (choice, foundBump, 0))
    (bounds : AgaveTxBounds (bank data) metas [voter] (choose choice))
    (held : before ⟨record, progId, 1, data, false⟩) (was : byteArrayReadU64 data 0 = old) :
    Audit.Changes program inputs before old choice := by
  have here : (bank data).accts record = some ⟨record, progId, 1, data, false⟩ := by
    have ne : record ≠ proposal := by decide +kernel
    change accounts data record = _
    unfold accounts
    rw [ite_eq_right ne, ite_eq_left rfl]
  unfold result at done
  split at done
  case h_2 => cases done
  case h_1 post run =>
    have signed : ExtendedSignerOk (fun k => k = record) (fun _ => True) (fun k => ¬ k = record) [voter] :=
      fun k member => by
        obtain rfl := List.mem_singleton.mp member
        exact Or.inl ⟨trivial, by decide +kernel⟩
    split at done
    case isFalse => cases done
    case isTrue accepted =>
    obtain ⟨a, get, facts⟩ := Option.map_eq_some_iff.mp done
    simp only [Prod.mk.injEq] at facts
    have silent := List.eq_nil_of_length_eq_zero facts.2.2
    have step : EntryStep (.anyone progId entry (fun k => k = record) (fun k => k = record)) (bank data)
        (.ours metas [voter] (choose choice) post.cpiCalls) (commitIx (bank data) metas [voter] post) :=
      .ours (linked := []) (returns := fun _ _ => none) (defaultCpiHandler_satisfies_cpiPolicyNested progId)
        signed bounds unlinked_nil run rfl accepted
    have run : Transactions (.anyone progId entry (fun k => k = record) (fun k => k = record)) (bank data) _ _ :=
      .cons (.transaction (.cons step (.nil _))) (.nil _)
    rw [← is, silent] at run
    refine ⟨bank data, _, _, _, _, _, a, run, here, rfl, held, was, get, ?_, facts.1⟩
    unfold Audit.HoldsFoundBump
    rw [facts.2.1]
    exact stored

theorem vote_done : result Program.voteEntry (recordData 0 0) 7 = some (7, foundBump, 0) := by decide +kernel

theorem change_done : result Program.changeVoteEntry (recordData 7 foundBump) 9 = some (9, foundBump, 0) := by
  decide +kernel

theorem vote_changes :
    Audit.Changes Program.voteProgram inputs (fun a => ¬ Audit.HoldsFoundBump inputs a) 0 7 := by
  refine changes (fun _ _ => rfl) vote_done (by
    unfold AgaveTxBounds
    decide +kernel) ?_ (by decide +kernel)
  unfold Audit.HoldsFoundBump
  rw [stored]
  exact (by decide +kernel : ¬ some foundBump = some (byteArrayRead (recordData 0 0) 8))

theorem change_changes : Audit.Changes Program.changeVoteProgram inputs (Audit.HoldsFoundBump inputs) 7 9 := by
  refine changes (fun _ _ => rfl) change_done (by
    unfold AgaveTxBounds
    decide +kernel) ?_ (by decide +kernel)
  unfold Audit.HoldsFoundBump
  rw [stored]
  exact (by decide +kernel : some foundBump = some (byteArrayRead (recordData 7 foundBump) 8))

theorem audit_complete : Audit.AllPromises :=
  ⟨⟨⟨fun _ => DslEvent.verifiedBody_eq _ _, fun _ => DslEvent.verifiedBody_eq _ _,
    fun _ => DslEvent.verifiedBody_eq _ _, fun _ => DslEvent.verifiedBody_eq _ _,
    fun _ => DslEvent.verifiedBody_eq _ _⟩, same_record⟩,
    ⟨inputs, by decide, accepted⟩, ⟨vote_stores, change_keeps⟩,
    ⟨inputs, accepted, vote_changes, change_changes⟩, hot_path, inputs, holds, hot_path_accepted⟩

end LeanSVM.Svm.CheckerPdaFixtures.Proofs
