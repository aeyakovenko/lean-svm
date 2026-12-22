import LeanSVM.Verify.TransactionBetween
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Compiler.CertifyDriver

/-!
# A vote mark counts once (`lean-svm#196`)

A ballot with an end slot and a vote mark. `cast` counts one vote while the ballot is open and the mark is unused.
`clear` frees the mark once the ballot it was used for has ended. `markCountsOnce`: no history holds two successful
`cast` instructions on the same ballot and mark.

This is NOT "nobody counts twice": whoever brings a second mark account counts again. That needs the mark's address
to be checked against (ballot, voter) (`lean-svm#137`).
-/
set_option autoImplicit false

namespace LeanSVM.Verify.TransactionBallotTest
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.CheckedDispatch LeanSVM.Verify.DslGenericEntry LeanSVM.Verify.DslPubkeyQuery
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.HandlerContract.Contract LeanSVM.Verify.HandlerCpiWriteback

/-! ### The program -/

def BALLOT : UInt64 := 0xBA110
def MARK : UInt64 := 0x3A2C

/-- Tag, count, end slot. -/
def ballotSpec : AccountSpec (Fin 2) where
  writable := true
  owner    := .program
  minSize  := 24
  magic    := some (0, BALLOT)

/-- Tag, voted, ballot key. -/
def markSpec : AccountSpec (Fin 2) where
  writable := true
  owner    := .program
  minSize  := 48
  magic    := some (0, MARK)

def cast : VerifiedHandler2 (Fin 2) 1 (UInt64 × UInt64 × UInt64 × Pubkey) UInt64 where
  first    := 0
  second   := 1
  specs    := [(0, ballotSpec), (1, markSpec)]
  distinct := [(0, 1)]
  read     := do
    let count ← Query.word 0 8
    let stop ← Query.word 0 16
    let voted ← Query.word 1 8
    let ballot ← readKey 0
    return (count, stop, voted, ballot)
  compute  := fun v slot => do
    Scalar.require (decide (slot < v.2.1)) 1
    Scalar.require (v.2.2.1 == 0) 2
    Scalar.add v.1 1
  fields₁  := fun _ _ count => Writes.put 8 count Writes.nil
  fields₂  := fun v _ _ => Writes.put 8 1 (putPubkey 16 v.2.2.2 Writes.nil)
  event    := fun _ _ count => ⟨1, count, 0, 0, 0⟩

def clear : VerifiedHandler (Fin 2) 1 (UInt64 × Bool) Unit where
  target   := 1
  specs    := [(0, ballotSpec), (1, markSpec)]
  distinct := [(0, 1)]
  read     := do
    let stop ← Query.word 0 16
    let same ← Query.same (.field 1 16) (.account 0)
    return (stop, same)
  compute  := fun v slot => do
    Scalar.require v.2 3
    Scalar.require (decide (v.1 ≤ slot)) 4
  fields   := fun _ _ _ => Writes.put 8 0 Writes.nil
  event    := fun _ _ _ => ⟨2, 0, 0, 0, 0⟩

def castEntry (input : Ptr) : SolanaM Unit := dsl_entry cast getClockSlot Err.invalidAccountData input
def clearEntry (input : Ptr) : SolanaM Unit := dsl_entry clear getClockSlot Err.invalidAccountData input

def rows : OpcodeRows := [(0, castEntry), (1, clearEntry)]

def entry (input : Ptr) : SolanaM Unit := unroll_entry (dispatchRows rows Err.invalidInstructionData input)

def programId : Pubkey := ⟨1, 0, 0, 0⟩

def deployment : Deployment := Deployment.anyone programId entry (fun _ => False) (fun _ => False)

/-! ### The promise -/

/-- One mark counts at most once on one ballot: no history holds two instructions with tag 0 (`cast`) on the same
    ballot and mark. A history lists only instructions that succeeded. Nothing is assumed about the accounts: the
    first vote shows what they are. -/
def MarkCountsOnce : Prop :=
  ∀ (ballot mark : Pubkey) (c c' : Chain) (history : List (List TxEntry)) (before middle after : List TxEntry)
    (ms ms' : List TxAccMeta) (sg sg' : List Pubkey) (ix ix' : ByteArray) (calls calls' : List CpiCall),
    Transactions deployment c c' history →
    (ms.take 2).map TxAccMeta.key = [ballot, mark] → (ms'.take 2).map TxAccMeta.key = [ballot, mark] →
    byteArrayRead ix 0 = 0 → byteArrayRead ix' 0 = 0 →
    history.flatten = before ++ [.ours ms sg ix calls] ++ middle ++ [.ours ms' sg' ix' calls'] ++ after → False

/-! ### The proof -/

/-- The ballot ends at `stop`. -/
abbrev Ends (stop : Nat) : Nat → ByteArray → Prop := fun _ data =>
  byteArrayReadU64 data 0 = BALLOT ∧ 24 ≤ data.size ∧ (byteArrayReadU64 data 16).toNat = stop

/-- The mark says it has voted on `ballot`. -/
abbrev Voted (ballot : Pubkey) : Nat → ByteArray → Prop := fun _ data =>
  byteArrayReadU64 data 0 = MARK ∧ 48 ≤ data.size ∧ byteArrayReadU64 data 8 ≠ 0 ∧ byteArrayReadPubkey data 16 = ballot

private theorem cast_safe : cast.toUpdate2.Safe :=
  cast.safe (spec₁ := ballotSpec) (spec₂ := markSpec) (.inl (by simp [cast])) (by simp [cast]) rfl rfl
    (by simp [cast]) rfl rfl (fun _ _ _ _ _ _ _ _ _ => by
      simp only [cast, putPubkey, Writes.put, Writes.nil, Contract.Fits, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro f rfl
        dsimp only
        decide
      · rintro f (rfl | rfl | rfl | rfl | rfl)
        all_goals dsimp only
        all_goals decide)

private theorem clear_safe : clear.toUpdate.Safe :=
  clear.safe (specT := markSpec) (by simp [clear]) rfl rfl (fun _ _ _ _ _ _ _ _ _ f hf => by
    simp only [clear, Writes.put, Writes.nil, List.mem_cons, List.not_mem_nil, or_false] at hf
    rw [hf]
    dsimp only
    decide)

private theorem fitsAccounts (x : Query.Inputs (Fin 2))
    (sat : ∀ p ∈ [((0 : Fin 2), ballotSpec), (1, markSpec)], p.2.Sat x p.1) :
    24 ≤ (x.acct 0).data.size ∧ 48 ≤ (x.acct 1).data.size :=
  ⟨(sat (0, ballotSpec) (by simp)).minSize_le, (sat (1, markSpec) (by simp)).minSize_le⟩

private theorem cast_bounded : cast.toUpdate2.Bounded :=
  cast.bounded
    (fun p hp => by
      simp only [cast, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      all_goals decide)
    (fun x _ sat _ => by
      have own0 : ballotSpec.Sat x 0 := sat (0, ballotSpec) (by simp [cast])
      have own1 : markSpec.Sat x 1 := sat (1, markSpec) (by simp [cast])
      exact ⟨own0.fits (by decide) (by decide), fun _ _ => ⟨own0.fits (by decide) (by decide), fun _ _ =>
        ⟨own1.fits (by decide) (by decide), fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩⟩⟩)

private theorem clear_bounded : clear.toUpdate.Bounded :=
  clear.bounded
    (fun p hp => by
      simp only [clear, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      all_goals decide)
    (fun x _ sat _ => by
      have own0 : ballotSpec.Sat x 0 := sat (0, ballotSpec) (by simp [clear])
      have own1 : markSpec.Sat x 1 := sat (1, markSpec) (by simp [clear])
      exact ⟨own0.fits (by decide) (by decide), fun _ _ =>
        ⟨⟨own1.fits (by decide) (by decide), trivial⟩, fun _ _ => trivial⟩⟩)

private theorem entry_eq : entry = dispatchRows rows Err.invalidInstructionData :=
  funext fun _ => DslEvent.verifiedBody_eq _ _

private theorem castEntry_eq : castEntry = cast.entry getClockSlot :=
  funext fun _ => DslEvent.verifiedBody_eq _ _

private theorem clearEntry_eq : clearEntry = clear.entry getClockSlot :=
  funext fun _ => DslEvent.verifiedBody_eq _ _

/-- Writing the vote keeps the tag and leaves a voted mark for `pk`. -/
private theorem marked (data : ByteArray) (size : 48 ≤ data.size) (pk : Pubkey) :
    let new := patch (patch (patch (patch (patch data 8 (u64ToLeBytes 1)) 16 (u64ToLeBytes pk.w0))
      24 (u64ToLeBytes pk.w1)) 32 (u64ToLeBytes pk.w2)) 40 (u64ToLeBytes pk.w3)
    byteArrayReadU64 new 0 = byteArrayReadU64 data 0 ∧ byteArrayReadU64 new 8 = 1 ∧
      byteArrayReadPubkey new 16 = pk := by
  have fit (p : Nat) (le : p ≤ 40) : p + 8 ≤ data.size := by omega
  simp [byteArrayReadPubkey, byteArrayReadU64_patch_disjoint, byteArrayReadU64_patch_u64, patch_size, fit]

/-- Each instruction of the program keeps the record at `ballot` or `mark`, if both handlers do. -/
private theorem both {known : Chain → Prop} {key : Pubkey} {size : Nat} {P : Nat → ByteArray → Prop}
    (vote : EntryKeepsGiven known programId key size P (cast.entry getClockSlot))
    (free : EntryKeepsGiven known programId key size P (clear.entry getClockSlot)) :
    EntryKeepsGiven known deployment.progId key size P deployment.entrypoint := by
  intro c ms sg ix st post now record _ bounds same stack slot run
  change entry ACC_MEM_LO st = .ok () post at run
  rw [entry_eq] at run
  obtain ⟨_, handler, member, done⟩ := dispatchRows_row bounds same run
  simp only [rows, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at member
  rcases member with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · rw [castEntry_eq] at done
    exact vote c ms sg ix st post now record trivial bounds same stack slot done
  · rw [clearEntry_eq] at done
    exact free c ms sg ix st post now record trivial bounds same stack slot done

private theorem ballot_kept (ballot : Pubkey) (size stop : Nat) :
    EntryKeeps deployment.progId ballot size (Ends stop) deployment.entrypoint := by
  refine (both (known := fun _ => True) ?_ ?_).entryKeeps
  · refine cast.entryKeepsGiven cast_safe cast_bounded _
      (fun _ _ x _ _ _ _ _ _ _ _ _ _ _ ends => ?_) (fun _ _ x _ _ _ _ _ _ sat _ _ _ _ ends => ?_)
    · obtain ⟨tag, long, last⟩ := ends
      change byteArrayReadU64 (x.acct 0).data 0 = BALLOT at tag
      change 24 ≤ (x.acct 0).data.size at long
      change (byteArrayReadU64 (x.acct 0).data 16).toNat = stop at last
      change byteArrayReadU64 (patch (x.acct 0).data 8 (u64ToLeBytes _)) 0 = BALLOT ∧
        24 ≤ (patch (x.acct 0).data 8 (u64ToLeBytes _)).size ∧
        (byteArrayReadU64 (patch (x.acct 0).data 8 (u64ToLeBytes _)) 16).toNat = stop
      rw [byteArrayReadU64_patch_disjoint (by omega) (.inl (by decide)), patch_size,
        byteArrayReadU64_patch_disjoint (by omega) (.inr (by decide))]
      exact ⟨tag, long, last⟩
    · have mark : byteArrayReadU64 (x.acct 1).data 0 = MARK := (sat (1, markSpec) (by simp [cast])).magic 0 MARK rfl
      have tag := ends.1
      change byteArrayReadU64 (x.acct 1).data 0 = BALLOT at tag
      rw [mark] at tag
      exact absurd tag (by decide)
  · refine clear.entryKeepsGiven clear_safe clear_bounded _ (fun _ _ x _ _ _ _ _ _ sat _ _ _ _ ends => ?_)
    have mark : byteArrayReadU64 (x.acct 1).data 0 = MARK := (sat (1, markSpec) (by simp [clear])).magic 0 MARK rfl
    have tag := ends.1
    change byteArrayReadU64 (x.acct 1).data 0 = BALLOT at tag
    rw [mark] at tag
    exact absurd tag (by decide)

private theorem voted_kept (ballot mark : Pubkey) (ballotSize size stop : Nat) :
    EntryKeepsGiven (fun c => Record programId ballot ballotSize (Ends stop) c ∧ c.slot.toNat < stop) deployment.progId
      mark size (Voted ballot) deployment.entrypoint := by
  refine both ?_ ?_
  · refine cast.entryKeepsGiven cast_safe cast_bounded _
      (fun _ _ x _ _ _ _ _ _ sat _ _ _ _ voted => ?_) (fun _ _ x _ v _ _ _ _ _ read compute _ _ voted => ?_)
    · have tag : byteArrayReadU64 (x.acct 0).data 0 = BALLOT := (sat (0, ballotSpec)
      (by simp [cast])).magic 0 BALLOT rfl
      rw [show x.acct cast.first = x.acct 0 from rfl] at voted
      rw [voted.1] at tag
      exact absurd tag (by decide)
    · simp only [cast, Query.query_bind, Query.word] at read compute
      obtain ⟨_, _, _, _, _, third, _, _, pair⟩ := read
      cases third
      cases pair
      rw [Scalar.eval_ok_bind] at compute
      obtain ⟨_, _, rest⟩ := compute
      rw [Scalar.eval_ok_bind] at rest
      obtain ⟨_, unused, _⟩ := rest
      rw [Scalar.eval_ok_require, beq_iff_eq] at unused
      exact absurd unused voted.2.2.1
  · refine clear.entryKeepsGiven clear_safe clear_bounded _
      (fun _ _ x slot v _ known _ _ _ read compute _ _ voted => ?_)
    obtain ⟨c, ⟨ends, early⟩, now, seen⟩ := known
    simp only [clear, Query.query_bind, Query.word, Query.same] at read compute
    obtain ⟨_, first, _, same, pair⟩ := read
    cases first
    cases same
    cases pair
    rw [Scalar.eval_ok_bind] at compute
    obtain ⟨_, stored, later⟩ := compute
    rw [Scalar.eval_ok_require] at stored
    rw [Scalar.eval_ok_require, decide_eq_true_eq, UInt64.le_iff_toNat_le] at later
    change decide (byteArrayReadPubkey (x.acct 1).data 16 = x.key 0) = true at stored
    rw [show x.acct clear.target = x.acct 1 from rfl] at voted
    rw [decide_eq_true_eq, voted.2.2.2] at stored
    have end_ := (ends.seen (seen 0) stored.symm).2.2.2.2
    change (byteArrayReadU64 (x.acct 0).data 16).toNat ≤ slot.toNat at later
    rw [end_, ← now] at later
    omega

/-- What a successful `cast` on `ballot` and `mark` says: what the two accounts were, and that it voted. -/
private theorem cast_step {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {calls : List CpiCall} {ballot mark : Pubkey} (step : EntryStep deployment c (.ours ms sg ix calls) c')
    (keys : (ms.take 2).map TxAccMeta.key = [ballot, mark]) (tag : byteArrayRead ix 0 = 0) :
    ∃ stop ballotSize size, c.slot.toNat < stop ∧ byteArrayReadU64 (c.acctOrEmpty mark).data 8 = 0 ∧
      Record programId ballot ballotSize (Ends stop) c ∧ Record programId mark size (Voted ballot) c' := by
  cases step with
  | ours _ _ bounds _ run _ =>
    rw [show deployment.entrypoint = entry from rfl, entry_eq] at run
    obtain ⟨_, handler, member, done⟩ := dispatchRows_row bounds (by exact rfl) run
    rw [tag] at member
    simp only [rows, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at member
    rcases member with ⟨_, rfl⟩ | ⟨one, _⟩
    case inr => exact absurd one (by decide)
    rw [castEntry_eq] at done
    obtain ⟨count, v, new, sat, read, compute, distinct, accts⟩ :=
      cast.ran cast_safe cast_bounded _ bounds (by exact rfl) (by exact rfl) (by exact rfl) done
    have key : ∀ i : Fin 2, (Query.inputs c ms sg ix deployment.progId (prefixIndex 2 count)).key i =
        if i = 0 then ballot else mark := by
      match ms, count, keys with
      | a :: b :: _, _, keys =>
        simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, List.cons.injEq,
          and_true] at keys
        intro i
        match i with
        | 0 => exact keys.1
        | 1 => exact keys.2
    generalize eq : Query.inputs c ms sg ix deployment.progId (prefixIndex 2 count) = x at sat read accts key distinct
    have acct : ∀ i, x.acct i = c.acctOrEmpty (x.key i) := by
      subst eq
      exact fun _ => rfl
    have flag : ∀ i, x.writable i = metaIsWritable ms (x.key i) := by
      subst eq
      exact fun _ => rfl
    have key0 : x.key 0 = ballot := key 0
    have key1 : x.key 1 = mark := key 1
    simp only [cast, Query.query_bind, Query.word] at read compute
    obtain ⟨_, _, _, stopEq, _, votedEq, _, keyEq, pair⟩ := read
    cases stopEq
    cases votedEq
    cases keyEq
    have value := (Except.ok.inj pair).symm
    rw [value] at compute
    rw [Scalar.eval_ok_bind] at compute
    obtain ⟨_, inTime, rest⟩ := compute
    rw [Scalar.eval_ok_require, decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at inTime
    rw [Scalar.eval_ok_bind] at rest
    obtain ⟨_, unused, _⟩ := rest
    rw [Scalar.eval_ok_require, beq_iff_eq] at unused
    change c.slot.toNat < (byteArrayReadU64 (x.acct 0).data 16).toNat at inTime
    change byteArrayReadU64 (x.acct 1).data 8 = 0 at unused
    have funded : ∀ (i : Fin 2) (spec : AccountSpec (Fin 2)), spec.owner = .program → spec.Sat x i →
        ∃ a, c.accts (x.key i) = some a ∧ x.acct i = a ∧ a.owner = programId ∧ a.lamports ≠ 0 := by
      intro i spec program own
      have lam : (x.acct i).lamports ≠ 0 := own.lamports (by rw [program]; rfl)
      have owner : (x.acct i).owner = x.pid := by simpa [program] using own.owner
      have pid : x.pid = programId := by
        subst eq
        rfl
      have here := acct i
      unfold Chain.acctOrEmpty at here
      split at here
      · next a found => exact ⟨a, found, here, here ▸ owner.trans pid, here ▸ lam⟩
      · exact absurd (here ▸ rfl : (x.acct i).lamports = 0) lam
    have sat0 : ballotSpec.Sat x 0 := sat (0, ballotSpec) (by simp [cast])
    have sat1 : markSpec.Sat x 1 := sat (1, markSpec) (by simp [cast])
    obtain ⟨b, getB, seenB, ownB, lamB⟩ := funded 0 ballotSpec rfl sat0
    obtain ⟨a, get, seenA, own, lam⟩ := funded 1 markSpec rfl sat1
    rw [key0] at getB
    rw [key1] at get
    have old : c.acctOrEmpty mark = a := by simp [Chain.acctOrEmpty, get]
    have size : 48 ≤ a.data.size := seenA ▸ sat1.minSize_le
    refine ⟨_, b.data.size, a.data.size, seenB ▸ inTime, by rwa [acct 1, key1] at unused,
      ⟨b, getB, ownB, rfl, lamB, seenB ▸ sat0.magic 0 BALLOT rfl, seenB ▸ sat0.minSize_le, seenB ▸ rfl⟩, ?_⟩
    have writable : metaIsWritable ms mark = true :=
      key1 ▸ (flag 1) ▸ (sat (1, markSpec) (by simp [cast])).writable rfl
    have magic : byteArrayReadU64 a.data 0 = MARK := seenA ▸ sat1.magic 0 MARK rfl
    have written := accts mark
    rw [ite_eq_left writable] at written
    have other : mark ≠ x.key cast.first := fun h => distinct ((h.symm.trans key1.symm))
    have voter : v.2.2.2 = ballot := (congrArg (fun t => t.2.2.2) value).trans key0
    have data : (((Contract.words (x.key cast.second) (cast.fields₂ v c.slot new).words).apply
        ((Contract.words (x.key cast.first) (cast.fields₁ v c.slot new).words).apply c.acctOrEmpty)) mark).data =
        patch (patch (patch (patch (patch a.data 8 (u64ToLeBytes 1)) 16 (u64ToLeBytes ballot.w0))
          24 (u64ToLeBytes ballot.w1)) 32 (u64ToLeBytes ballot.w2)) 40 (u64ToLeBytes ballot.w3) := by
      rw [show x.key cast.second = mark from key1]
      have keep := Query.Update2.words_other _ _ (cast.fields₁ v c.slot new).words c.acctOrEmpty other
      simp only [cast, putPubkey, Writes.put, Writes.nil, Contract.words, Contract.apply, ↓reduceIte, voter]
        at keep ⊢
      rw [keep, old]
      rfl
    obtain ⟨tagged, set, keyed⟩ := marked a.data size ballot
    rw [← data] at tagged set keyed
    refine ⟨_, written, ?_, ?_, ?_, ?_⟩
    · exact ((Contract.words _ _).metadata _ mark).2.1.trans (((Contract.words _ _).metadata _ mark).2.1.trans
        (old ▸ own))
    · exact ((Contract.words _ _).metadata _ mark).2.2.2.trans (((Contract.words _ _).metadata _ mark).2.2.2.trans
        (old ▸ rfl))
    · rw [Contract.words_lamports, Contract.words_lamports, old]
      exact lam
    · refine ⟨tagged.trans magic, ?_, ?_, keyed⟩
      · rw [data]
        simpa only [patch_size] using size
      rw [set]
      decide

theorem markCountsOnce : MarkCountsOnce := by
  intro ballot mark c c' history before middle after ms ms' sg sg' ix ix' calls calls' run keys keys' tag tag' split
  obtain ⟨c1, c1', c2, c2', first, second, carry⟩ := run.between split
  obtain ⟨stop, n, m, _, _, ends, voted⟩ := cast_step first keys tag
  have still : ∀ s s' data, s ≤ s' → Ends stop s data → Ends stop s' data := fun _ _ _ _ h => h
  have ballots := Kept.record (d := deployment) still (ballot_kept ballot n stop)
  have votes := ballots.until stop (fun _ _ _ _ h => h) (voted_kept ballot mark n m stop)
  have at1 := ballots.entry _ _ _ (TxEntry.all_allowed _) ends first
  have at2 := (carry _ _ votes).2 (fun e _ => TxEntry.all_allowed e) ⟨at1, .inr voted⟩
  obtain ⟨stop', n', _, early, unused, ends', _⟩ := cast_step second keys' tag'
  have same : stop' = stop := by
    obtain ⟨b, get, _, _, _, _, _, last⟩ := at2.1
    obtain ⟨b', get', _, _, _, _, _, last'⟩ := ends'
    cases get.symm.trans get'
    exact last'.symm.trans last
  obtain ⟨a, get, _, _, _, holds⟩ := at2.2.resolve_left (Nat.not_le.mpr (same ▸ early))
  have acct : c2.acctOrEmpty mark = a := by simp [Chain.acctOrEmpty, get]
  exact holds.2.2.1 (acct ▸ unused)

/-! ### A vote does succeed -/

private def ballotKey : Pubkey := ⟨2, 0, 0, 0⟩
private def markKey : Pubkey := ⟨3, 0, 0, 0⟩

private def account (key : Pubkey) (words : List UInt64) : ChainAcct :=
  { key, owner := programId, lamports := 1, data := ByteArray.mk (words.flatMap u64ToLeBytes).toArray,
    executable := false }

private def start : Chain :=
  { accts := fun k => if k = ballotKey then some (account ballotKey [BALLOT, 0, 10])
      else if k = markKey then some (account markKey [MARK, 0, 0, 0, 0, 0]) else none
    keysConsistent := fun k a h => by
      split at h
      · cases h
        simp [account, *]
      · split at h
        · cases h
          simp [account, *]
        · cases h }

private def metas : List TxAccMeta := [{ key := ballotKey, isWritable := true }, { key := markKey, isWritable := true }]

private def before : SvmState :=
  { serializeTxWithCpi start metas [] (ByteArray.mk #[0]) programId defaultCpiHandler with
    linkedCalleeProgs := [], cpiReturnDataHandler := fun _ _ => none }

private def counted : Option (UInt64 × UInt64) :=
  match entry ACC_MEM_LO before with
  | .ok _ post => some
      (byteArrayReadU64 ((commitIx start metas [] post).acctOrEmpty ballotKey).data 8,
        byteArrayReadU64 ((commitIx start metas [] post).acctOrEmpty markKey).data 8)
  | .err _ _ => none

/-- The first vote is a step of a history: both accounts exist, and it counts. -/
theorem one_vote : counted = some (1, 1) := by decide +kernel

#eval show Lean.Elab.Command.CommandElabM Unit from do
  match LeanSVM.Compiler.compileEntrypointCertifiedStrict (← Lean.getEnv) ``entry with
  | .ok res =>
    if !res.lowerValid || res.heapBytes != 0 then
      throwError "entry: valid={res.lowerValid} heap={res.heapBytes}"
  | .error err => throwError "compileEntrypointCertifiedStrict failed: {err}"

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.TransactionBallotTest."

end LeanSVM.Verify.TransactionBallotTest
