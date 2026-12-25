import LeanSVM.Verify.World

/-!
# What Solana asks of the owners and lengths that a program writes (lean-svm#180, #209)

A program writes into its own memory. Solana takes the writes over when the program calls another one, for the
accounts of that call, and when the instruction ends, for all accounts, and it refuses the instruction if a change is
not allowed. `post.cpiCalls` records what the program showed at each call (`sent`) and what it got back (`returned`),
so both moments are checked here, after the run, with one rule.
-/

namespace LeanSVM.Verify

/-- The account `a` as a call shows it. -/
def CpiAccountSnapshot.of (a : ChainAcct) : CpiAccountSnapshot :=
  { key := pubkeyToBytes a.key, lamports := a.lamports, owner := pubkeyToBytes a.owner, data := a.data.data.toList }

/-- Only the owner changes a length, and not beyond 10 KiB over the length at the start of the instruction. `start`,
`seen` and `shown` are the account at the start, as Solana last saw it, and as `program` now shows it. -/
def GrowsWithinLimit (program : List UInt8) (start seen shown : CpiAccountSnapshot) : Prop :=
  shown.data.length ≠ seen.data.length →
    seen.owner = program ∧ shown.data.length ≤ start.data.length + MAX_PERMITTED_DATA_INCREASE.toNat ∧
      shown.data.length ≤ MAX_ACCOUNT_DATA_LEN.toNat

/-- Only the owner gives an account to another owner, and only with all data zero. -/
def GivesAwayOnlyEmpty (program : List UInt8) (seen shown : CpiAccountSnapshot) : Prop :=
  shown.owner ≠ seen.owner → seen.owner = program ∧ ∀ byte ∈ shown.data, byte = 0

/-- Both rules, for one moment at which Solana takes over the account. -/
def SyncAccepted (program : List UInt8) (start seen shown : CpiAccountSnapshot) : Prop :=
  GrowsWithinLimit program start seen shown ∧ GivesAwayOnlyEmpty program seen shown

/-- The account as Solana last saw it: as the newest of the `calls` returned it, else as at the start. -/
def lastSynced (calls : List CpiCall) (start : CpiAccountSnapshot) : CpiAccountSnapshot :=
  (calls.reverse.findSome? fun call => call.returned.find? (·.key == start.key)).getD start

/-- One account of an instruction of `program` that started as `start`, made `calls` and left it as `last`: every call
that shows it, and the end of the instruction, find only allowed changes. -/
def SyncsAccepted (program : List UInt8) (start : CpiAccountSnapshot) (calls : List CpiCall)
    (last : CpiAccountSnapshot) : Prop :=
  (∀ made ∈ calls.zipIdx, ∀ shown ∈ made.1.sent, shown.key = start.key →
    SyncAccepted program start (lastSynced (calls.take made.2) start) shown) ∧
  SyncAccepted program start (lastSynced calls start) last

/-- Solana accepts what the instruction of `program` on `c`, which ran to `post`, did with owners and lengths. An
account that the metas name twice counts once, by its first slot. The end is read from that slot in `post.mem`, not from
the committed chain: Solana checks before it removes an account without lamports, and `commitIx` shows such an account
as empty. -/
def EndAccepted (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (program : Pubkey) (post : SvmState) :
    Prop :=
  ∀ slot ∈ (metas.zip (txAccSpecs c metas signers)).zipIdx, slot.1.2.isDup = false →
    SyncsAccepted (pubkeyToBytes program) (CpiAccountSnapshot.of (c.acctOrEmpty slot.1.1.key)) post.cpiCalls
      (CpiAccountSnapshot.of (readChainAcctFromSlot post slot.1.1.key
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) slot.2) false))

instance (program : List UInt8) (start seen shown : CpiAccountSnapshot) :
    Decidable (SyncAccepted program start seen shown) := by
  unfold SyncAccepted GrowsWithinLimit GivesAwayOnlyEmpty
  infer_instance

instance (program : List UInt8) (start : CpiAccountSnapshot) (calls : List CpiCall) (last : CpiAccountSnapshot) :
    Decidable (SyncsAccepted program start calls last) := by
  unfold SyncsAccepted
  infer_instance

instance (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (program : Pubkey) (post : SvmState) :
    Decidable (EndAccepted c metas signers program post) := by
  unfold EndAccepted
  infer_instance

/-- `EndAccepted` of the state in which a run `step` ends, to decide it for a run on given accounts. -/
def acceptedAfter (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (program : Pubkey) :
    SvmStep Unit → Bool
  | .ok _ post => decide (EndAccepted c metas signers program post)
  | .err _ _ => false

theorem EndAccepted.of_step {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {program : Pubkey}
    {step : SvmStep Unit} {post : SvmState} (check : acceptedAfter c metas signers program step = true)
    (run : step = .ok () post) : EndAccepted c metas signers program post := by
  subst run
  exact of_decide_eq_true check

/-! ## Handlers that change no owner and no length

A shortcut: if the program shows, at every call and at the end, the owner and the length that Solana last saw, both
rules hold whatever they ask. `EndAccepted` itself accepts more, such as a program that shrinks its own account. -/

/-- The owner and the length are as last seen. -/
def SameShape (seen shown : CpiAccountSnapshot) : Prop :=
  shown.owner = seen.owner ∧ shown.data.length = seen.data.length

theorem SameShape.accepted {program : List UInt8} {start seen shown : CpiAccountSnapshot}
    (same : SameShape seen shown) :
    SyncAccepted program start seen shown :=
  ⟨fun changed => absurd same.2 changed, fun changed => absurd same.1 changed⟩

/-- Every call of `post` and its end show, for every account of the instruction, the owner and length last seen. -/
def Synced (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (post : SvmState) : Prop :=
  ∀ slot ∈ (metas.zip (txAccSpecs c metas signers)).zipIdx, slot.1.2.isDup = false →
    let start := CpiAccountSnapshot.of (c.acctOrEmpty slot.1.1.key)
    (∀ made ∈ post.cpiCalls.zipIdx, ∀ shown ∈ made.1.sent, shown.key = start.key →
      SameShape (lastSynced (post.cpiCalls.take made.2) start) shown) ∧
    SameShape (lastSynced post.cpiCalls start) (CpiAccountSnapshot.of (readChainAcctFromSlot post slot.1.1.key
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) slot.2) false))

theorem Synced.endAccepted {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {program : Pubkey}
    {post : SvmState} (synced : Synced c metas signers post) : EndAccepted c metas signers program post :=
  fun slot listed first =>
    have ⟨calls, last⟩ := synced slot listed first
    ⟨fun made among shown seen same => (calls made among shown seen same).accepted, last.accepted⟩

/-- Without a call, only the owner and the length fields of the slots matter. -/
theorem Synced.of_no_call {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {post : SvmState}
    (none : post.cpiCalls = [])
    (kept : ∀ slot ∈ (metas.zip (txAccSpecs c metas signers)).zipIdx, slot.1.2.isDup = false →
      let p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) slot.2
      readPubkey post (AccountView.ownerPtr p) = (c.acctOrEmpty slot.1.1.key).owner ∧
        (post.readU64 (p + ABI.accDataLenOffset)).toNat = (c.acctOrEmpty slot.1.1.key).data.size) :
    Synced c metas signers post := by
  intro slot listed first
  refine ⟨fun made among => by simp [none] at among, ?_⟩
  obtain ⟨owner, length⟩ := kept slot listed first
  constructor
  · simp [none, lastSynced, CpiAccountSnapshot.of, readChainAcctFromSlot, owner]
  · rw [none]
    show (readByteArray post _ (post.readU64 _).toNat).data.toList.length =
        (c.acctOrEmpty slot.1.1.key).data.data.toList.length
    rw [Array.length_toList, Array.length_toList]
    exact (Array.size_ofFn ..).trans length

/-- The account in the slot at `p`, as the memory of `t` holds it. -/
def slotSnapshot (t : SvmState) (key : Pubkey) (p : Ptr) : CpiAccountSnapshot :=
  CpiAccountSnapshot.of (readChainAcctFromSlot t key p false)

theorem SameShape.trans {a b d : CpiAccountSnapshot} (first : SameShape a b) (second : SameShape b d) :
    SameShape a d :=
  ⟨second.1.trans first.1, second.2.trans first.2⟩

theorem lastSynced_snoc (calls : List CpiCall) (made : CpiCall) (start : CpiAccountSnapshot) :
    lastSynced (calls ++ [made]) start =
      ((made.returned.find? (·.key == start.key)).getD (lastSynced calls start)) := by
  unfold lastSynced
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.findSome?_cons]
  cases made.returned.find? (·.key == start.key) <;> rfl

/-- One more call. For every account: what the call was shown is what the memory held, and what it returned is what the
memory holds afterwards; an account that it did not return keeps its owner and length. -/
theorem Synced.call {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {s t : SvmState} {made : CpiCall}
    (before : Synced c metas signers s) (calls : t.cpiCalls = s.cpiCalls ++ [made])
    (each : ∀ slot ∈ (metas.zip (txAccSpecs c metas signers)).zipIdx, slot.1.2.isDup = false →
      let start := CpiAccountSnapshot.of (c.acctOrEmpty slot.1.1.key)
      let p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) slot.2
      (∀ x ∈ made.sent, x.key = start.key → SameShape (slotSnapshot s slot.1.1.key p) x) ∧
      (∀ x ∈ made.returned, x.key = start.key → SameShape x (slotSnapshot t slot.1.1.key p)) ∧
      ((∀ x ∈ made.returned, x.key ≠ start.key) →
        SameShape (slotSnapshot s slot.1.1.key p) (slotSnapshot t slot.1.1.key p))) :
    Synced c metas signers t := by
  intro slot listed first start
  obtain ⟨sent, returned, kept⟩ := each slot listed first
  obtain ⟨old, now⟩ := before slot listed first
  change SameShape (lastSynced s.cpiCalls start) (slotSnapshot s slot.1.1.key _) at now
  refine ⟨fun m among shown seen same => ?_, ?_⟩
  · rw [calls, List.zipIdx_append, List.mem_append] at among
    rcases among with earlier | last
    · have short : m.2 ≤ s.cpiCalls.length := Nat.le_of_lt (by
        have := (List.mem_zipIdx earlier).2.1
        omega)
      rw [calls, List.take_append_of_le_length short]
      exact old m earlier shown seen same
    · simp only [List.zipIdx_cons, List.zipIdx_nil, List.mem_cons, List.not_mem_nil, or_false, Nat.zero_add] at last
      subst last
      rw [calls, List.take_left]
      exact now.trans (sent shown seen same)
  · change SameShape (lastSynced t.cpiCalls start) (slotSnapshot t slot.1.1.key _)
    rw [calls, lastSynced_snoc]
    cases found : made.returned.find? (·.key == start.key) with
    | none =>
      have absent : ∀ x ∈ made.returned, x.key ≠ start.key := fun x among same =>
        List.find?_eq_none.mp found x among (beq_iff_eq.mpr same)
      exact now.trans (kept absent)
    | some x =>
      exact returned x (List.mem_of_find?_eq_some found) (beq_iff_eq.mp (List.find?_some found :))

end LeanSVM.Verify
