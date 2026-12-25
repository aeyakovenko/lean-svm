import LeanSVM.Verify.HandlerClosesForm
import LeanSVM.Verify.PromiseHandler
import LeanSVM.Verify.TransactionHandlerWorks
import LeanSVM.Verify.TransactionHandler
import LeanSVM.Verify.HandlerCpiWriteback
import LeanSVM.Verify.DslPdaExt
import LeanSVM.Verify.Hygiene

/-!
# What a successful instruction of a closing handler did (`lean-svm#199`)

`Handler.ran_closes`: a successful instruction of `h.closes target dest` is a successful instruction of `h` followed by
the close. So `ran`, `ran_call`, `ran_transfer` and the other theorems apply to `h` unchanged.

`ClosedInto` says what the close leaves. Right after the instruction the closed address holds no lamports and no data,
and belongs to the System program. The runtime removes it at the end of the transaction. Until then, and afterwards,
anybody may send lamports there again, which gives a plain empty account. A `dest` that did not exist before must end up
rent exempt, or the runtime refuses the whole transaction. This is not covered.
-/
set_option autoImplicit false

namespace LeanSVM.Verify
open LeanSVM LeanSVM.Verify ConstructiveChainAuto HandlerContract TxForward TxCommitFrame
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.CallRecord
open LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.CpiInvokeAuto

namespace Handler

/-- The declared specs make account `i` writable. -/
def Writable {k : Nat} {ι α β : Type} {len : UInt64} (h : Handler k ι len α β) (i : ι) : Prop :=
  ∃ p ∈ h.specs, p.1 = i ∧ p.2.writable = true

/-- The data of `k` is not longer in `c₁` than the runtime's limit of growth allows. -/
def InLimit (c c₁ : Chain) (k : Pubkey) : Prop :=
  (c₁.acctOrEmpty k).data.size ≤ (c.acctOrEmpty k).data.size + ABI.maxPermittedDataIncrease.toNat

/-- `c'` is `c₁` with the account `t` closed and its lamports moved to `d`. `c` is the chain before the instruction:
    an account that grew beyond the runtime's limit is not spoken about. -/
structure ClosedInto (c c₁ c' : Chain) (t d : Pubkey) : Prop where
  apart : t ≠ d
  gone : c'.accts t = some { c₁.acctOrEmpty t with owner := Pubkey.zero, lamports := 0, data := ByteArray.empty }
  lamports : (c'.acctOrEmpty d).lamports.toNat = (c₁.acctOrEmpty d).lamports.toNat +
    (c₁.acctOrEmpty t).lamports.toNat
  dest : InLimit c c₁ d →
    c'.acctOrEmpty d = { c₁.acctOrEmpty d with lamports := (c'.acctOrEmpty d).lamports }
  others : ∀ k, k ≠ t → k ≠ d → InLimit c c₁ k → c'.accts k = c₁.accts k
  slot : c'.slot = c₁.slot

private theorem emitTargets_step {ι : Type} (p : Query.Cursor ι) (s : SvmState) :
    ∀ (k : Nat) (ts : Fin k → ι) (fs : Fin k → LeanSVM.Writes),
      ∃ s', ∀ cont : SolanaM Unit, emitTargets k ts fs p cont s = cont s'
  | 0, _, _ => ⟨s, fun _ => rfl⟩
  | k + 1, ts, fs => by
    suffices every : ∀ s, ∃ s', ∀ cont : SolanaM Unit, emitTargets (k + 1) ts fs p cont s = cont s' from every s
    intro s
    obtain ⟨s', rest⟩ := emitTargets_step p
      (Contract.writeWords (AccountView.dataPtr (p.slot (ts 0))) s (fs 0).words) k (fun i => ts i.succ)
      (fun i => fs i.succ)
    refine ⟨s', fun cont => ?_⟩
    change (fs 0).emit _ _ s = _
    rw [(fs 0).valid, DslPdaExt.wordStores_eq_local]
    exact rest cont

/-- A successful run of the closing handler is a successful run of `h`, followed by the close. -/
theorem run_closes {k : Nat} {ι α β : Type} {len : UInt64} (h : Handler k ι len α β) (target : Fin k)
    (dest : ι) (slot : UInt64) (p : Query.Cursor ι) {s post : SvmState}
    (run : (h.closes target dest).run (pure slot) p s = .ok () post) :
    ∃ (done closed : SvmState) (logs : List String),
      h.run (pure slot) p s = .ok () { done with logs := logs } ∧
      closeTo (p.slot (h.targets target)) (p.slot dest) done = .ok () closed ∧
      post.mem = closed.mem ∧ post.cpiCalls = closed.cpiCalls ∧ ∃ l, post = { closed with logs := l } := by
  unfold Handler.run closes at run
  obtain ⟨_, s1, enough, run⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp run
  obtain ⟨a, s2, read, run⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp run
  obtain ⟨now, s3, clock, run⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp run
  obtain ⟨new, s4, computed, run⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp run
  obtain ⟨s5, step⟩ := emitTargets_step p s4 k h.targets (fun i => h.fields i a now new)
  rw [step] at run
  obtain ⟨_, closed, stepped, logged⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp run
  obtain ⟨_, done, after, close⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp stepped
  have silent : ∀ t : SvmState, ∃ l, (h.event a now new).emit t = .ok () { t with logs := l } := fun _ => ⟨_, rfl⟩
  obtain ⟨l, emitted⟩ := silent done
  obtain ⟨l', emitted'⟩ := silent closed
  have same : post = { closed with logs := l' } := by
    have eq := logged.symm.trans emitted'
    exact (SvmStep.ok.inj eq).2
  refine ⟨done, closed, l, ?_, close, by rw [same], by rw [same], l', same⟩
  unfold Handler.run
  refine (LeanSVM.Verify.bind_ok_iff ..).mpr ⟨_, s1, enough, ?_⟩
  refine (LeanSVM.Verify.bind_ok_iff ..).mpr ⟨_, s2, read, ?_⟩
  refine (LeanSVM.Verify.bind_ok_iff ..).mpr ⟨_, s3, clock, ?_⟩
  refine (LeanSVM.Verify.bind_ok_iff ..).mpr ⟨_, s4, computed, ?_⟩
  rw [step]
  exact (LeanSVM.Verify.bind_ok_iff ..).mpr ⟨_, done, after, emitted⟩

/-- Memory after a close: all lamports of `target` moved to `dest`, whose balance is now `total`, and `target` has
    length 0 and the System program as its owner. -/
def closedState (target dest : AccountView) (total : UInt64) (w : SvmState) : SvmState :=
  writePubkey (((w.writeU64 (dest + ABI.accLamportsOffset) total).writeU64 (target + ABI.accLamportsOffset) 0).writeU64
    (target + ABI.accDataLenOffset) 0) (target + ABI.accOwnerOffset) Pubkey.zero

/-- The stores of `closeTo` always succeed. -/
private theorem stores_run (target dest : AccountView) (total : UInt64) (w : SvmState) :
    (do
      AccountView.setLamports dest total
      AccountView.setLamports target 0
      storeU64 target ABI.accDataLenOffset 0
      storePubkeyAt target ABI.accOwnerOffset Pubkey.zero : SolanaM Unit) w =
      .ok () (closedState target dest total w) := by
  unfold storePubkeyAt closedState writePubkey
  simp only [AccountView.setLamports, storeU64, rawStoreU64, Bind.bind, SolanaM.bind, u64_add_assoc]

/-- What a successful `closeTo` did. -/
theorem closeTo_ok {target dest : AccountView} {s t : SvmState} (run : closeTo target dest s = .ok () t) :
    ∃ total : UInt64,
      total.toNat = (s.readU64 (dest + ABI.accLamportsOffset)).toNat +
        (s.readU64 (target + ABI.accLamportsOffset)).toNat ∧
      t = closedState target dest total s := by
  unfold closeTo AccountView.lamports at run
  obtain ⟨lam, s1, first, run⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp run
  obtain ⟨rfl, rfl⟩ := (rawLoadU64_ok_iff ..).mp first
  obtain ⟨held, s2, second, run⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp run
  obtain ⟨rfl, rfl⟩ := (rawLoadU64_ok_iff ..).mp second
  obtain ⟨total, s3, added, run⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp run
  obtain ⟨_, rfl, exact_, rfl⟩ := (checkedAdd64_ok_iff ..).mp added
  rw [stores_run] at run
  cases run
  exact ⟨_, exact_, rfl⟩

variable {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- What `closeTo` leaves alone: all but the closed record's owner, lamports and length, and the other account's
lamports. -/
private theorem closed_mem (b : TxSlotBundle c ms sg ix pid ms.length) {i j : Fin ms.length}
    (hi : b.nonDup i = true) (hj : b.nonDup j = true) (done : SvmState) (total : UInt64) (x : Ptr)
    (no : ¬ ((b.slotPtr i).toNat + 40 ≤ x.toNat ∧ x.toNat < (b.slotPtr i).toNat + 88))
    (nd : ¬ ((b.slotPtr j).toNat + 72 ≤ x.toNat ∧ x.toNat < (b.slotPtr j).toNat + 80)) :
    (closedState (b.slotPtr i) (b.slotPtr j) total done).mem x = done.mem x := by
  have at' (q : Fin ms.length) (hq : b.nonDup q = true) (off : UInt64) (fit : off.toNat ≤ 88) :
      (b.slotPtr q + off).toNat = (b.slotPtr q).toNat + off.toNat := by
    have info := (b.slot_info hq).2.1
    exact u64_add_toNat_noWrap (by omega)
  have ownI : (b.slotPtr i + ABI.accOwnerOffset).toNat = (b.slotPtr i).toNat + 40 := at' i hi _ (by decide)
  have lamI : (b.slotPtr i + ABI.accLamportsOffset).toNat = (b.slotPtr i).toNat + 72 := at' i hi _ (by decide)
  have lenI : (b.slotPtr i + ABI.accDataLenOffset).toNat = (b.slotPtr i).toNat + 80 := at' i hi _ (by decide)
  have lamJ : (b.slotPtr j + ABI.accLamportsOffset).toNat = (b.slotPtr j).toNat + 72 := at' j hj _ (by decide)
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have boundI := (b.slot_info hi).2.1
  have boundJ := (b.slot_info hj).2.1
  change (writePubkey _ _ _).mem x = _
  rw [mem_writePubkey_outside_span _ _ _ _ (by omega) (by unfold inSpan
                                                          omega),
    mem_writeU64_outside_span _ _ _ _ (by omega) (by unfold inSpan
                                                     omega),
    mem_writeU64_outside_span _ _ _ _ (by omega) (by unfold inSpan
                                                     omega),
    mem_writeU64_outside_span _ _ _ _ (by omega) (by unfold inSpan
                                                     omega)]

/-- A record of the program's can be closed after any run that Solana accepts, if Solana last saw the record as the
program's: an account without data may go to another owner. `short`: no call was made, or no account had grown by
more than 10 KiB. -/
private theorem EndAccepted.closed {b : TxSlotBundle c ms sg ix pid ms.length} {i j : Fin ms.length}
    (hi : b.nonDup i = true) (hj : b.nonDup j = true) {done post : SvmState} {total : UInt64} {logs : List String}
    (accepted : EndAccepted c ms sg pid done)
    (mine : (lastSynced done.cpiCalls (CpiAccountSnapshot.of (c.acctOrEmpty (b.key i)))).owner = pubkeyToBytes pid)
    (short : ∀ J : Fin ms.length, (PassedCall.every b).nonDup J = true → done.cpiCalls = [] ∨
      (done.readU64 (b.slotPtr J.val + ABI.accDataLenOffset)).toNat ≤ (b.acct J).data.size + 10240)
    (is : post = { closedState (b.slotPtr i) (b.slotPtr j) total done with logs := logs }) :
    EndAccepted c ms sg pid post := by
  intro slot listed first
  have calls : post.cpiCalls = done.cpiCalls := by
    rw [is]
    rfl
  obtain ⟨sends, ended⟩ := accepted slot listed first
  refine ⟨calls ▸ sends, ?_⟩
  obtain ⟨J, nd, meta_, at_⟩ := slot_of_first_mention b listed first
  rw [calls, meta_, at_]
  rw [meta_, at_] at ended
  change SyncAccepted _ _ (lastSynced _ (CpiAccountSnapshot.of (c.acctOrEmpty (b.key J))))
    (slotSnapshot post (b.key J) (b.slotPtr J.val))
  change SyncAccepted _ _ (lastSynced _ (CpiAccountSnapshot.of (c.acctOrEmpty (b.key J))))
    (slotSnapshot done (b.key J) (b.slotPtr J.val)) at ended
  have fi := PassedCall.every_full hi
  have fj := PassedCall.every_full hj
  have limJ := ((PassedCall.every b).slot_info nd).2.1
  change (b.slotPtr J.val).toNat + 88 + (b.acct J).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 at limJ
  have cap : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have off (o : UInt64) (small : o.toNat ≤ 88) : (b.slotPtr J.val + o).toNat = (b.slotPtr J.val).toNat + o.toNat :=
    u64_add_toNat_noWrap (by omega)
  have postMem : post.mem = (closedState (b.slotPtr i) (b.slotPtr j) total done).mem := by
    rw [is]
  by_cases same : J = i
  · -- the closed record: no data, and it was the program's
    subst same
    have length : post.readU64 (b.slotPtr J.val + ABI.accDataLenOffset) = 0 := by
      have boundI := (b.slot_info hi).2.1
      have lenI : (b.slotPtr J.val + ABI.accDataLenOffset).toNat = (b.slotPtr J.val).toNat + 80 := off _ (by decide)
      have ownI : (b.slotPtr J.val + ABI.accOwnerOffset).toNat = (b.slotPtr J.val).toNat + 40 := off _ (by decide)
      have h32 : (32 : UInt64).toNat = 32 := rfl
      have h8 : (8 : UInt64).toNat = 8 := rfl
      rw [readU64_eq_of_memEqRange (s2 := closedState (b.slotPtr J.val) (b.slotPtr j) total done) (by omega)
        fun x _ => by rw [postMem]]
      change (writePubkey _ _ _).readU64 _ = _
      rw [readU64_eq_of_memEqRange (by omega) fun x hx => mem_writePubkey_outside_span _ _ x _ (by omega) (by
          unfold inSpan at hx ⊢
          omega),
        readU64_writeU64_same']
    have empty : (slotSnapshot post (b.key J) (b.slotPtr J.val)).data = [] := by
      apply List.eq_nil_of_length_eq_zero
      change (readByteArray post _ (post.readU64 _).toNat).data.toList.length = 0
      rw [length, Array.length_toList]
      exact Array.size_ofFn ..
    refine ⟨fun _ => ⟨mine, ?_, ?_⟩, fun _ => ⟨mine, fun byte member => ?_⟩⟩
    all_goals
      rw [empty] at *
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · cases member
  · -- every other account: the close writes nothing that Solana looks at
    have apartI := (PassedCall.every b).disj_hdr same nd fi
    have headerI := apartI.1
    have dataI := (PassedCall.every b).disj_hdr (i := i) (j := J) (Ne.symm same) fi nd
    have lengthSame : post.readU64 (b.slotPtr J.val + ABI.accDataLenOffset) =
        done.readU64 (b.slotPtr J.val + ABI.accDataLenOffset) ∧
        readPubkey post (b.slotPtr J.val + ABI.accOwnerOffset) =
          readPubkey done (b.slotPtr J.val + ABI.accOwnerOffset) := by
      have kept (x : Ptr) (lo : (b.slotPtr J.val).toNat + 40 ≤ x.toNat) (hi' : x.toNat < (b.slotPtr J.val).toNat + 88)
          (notLamports : ¬ ((b.slotPtr J.val).toNat + 72 ≤ x.toNat ∧ x.toNat < (b.slotPtr J.val).toNat + 80)) :
          post.mem x = done.mem x := by
        rw [postMem]
        refine closed_mem b hi hj done total x (fun inside => ?_) (fun inside => ?_)
        · change spansDisjoint (b.slotPtr J.val) 88 (b.slotPtr i.val) 88 at headerI
          unfold spansDisjoint at headerI
          have h88 : (88 : UInt64).toNat = 88 := rfl
          omega
        · by_cases dest : J = j
          · exact notLamports (dest ▸ inside)
          · have other := ((PassedCall.every b).disj_hdr dest nd fj).1
            change spansDisjoint (b.slotPtr J.val) 88 (b.slotPtr j.val) 88 at other
            unfold spansDisjoint at other
            have h88 : (88 : UInt64).toNat = 88 := rfl
            omega
      have lenAt : (b.slotPtr J.val + ABI.accDataLenOffset).toNat = (b.slotPtr J.val).toNat + 80 := off _ (by decide)
      have ownAt : (b.slotPtr J.val + ABI.accOwnerOffset).toNat = (b.slotPtr J.val).toNat + 40 := off _ (by decide)
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have h32 : (32 : UInt64).toNat = 32 := rfl
      refine ⟨readU64_eq_of_memEqRange (by omega) fun x hx => ?_, readPubkey_eq_of_memEqRange (by omega) fun x hx => ?_⟩
      all_goals
        unfold inSpan at hx
        exact kept x (by omega) (by omega) (by omega)
    obtain ⟨length, owner⟩ := lengthSame
    -- the data lies before the next slot
    have short : (done.readU64 (b.slotPtr J.val + ABI.accDataLenOffset)).toNat ≤
        (b.acct J).data.size + 10240 := by
      rcases short J nd with quiet | held
      case inr => exact held
      rw [quiet] at ended
      have shown : (slotSnapshot done (b.key J) (b.slotPtr J.val)).data.length =
          (done.readU64 (b.slotPtr J.val + ABI.accDataLenOffset)).toNat := by
        change (readByteArray done _ (done.readU64 _).toNat).data.toList.length = _
        rw [Array.length_toList]
        exact Array.size_ofFn ..
      have before : (CpiAccountSnapshot.of (c.acctOrEmpty (b.key J))).data.length = (b.acct J).data.size :=
        Array.length_toList
      by_cases grew : (slotSnapshot done (b.key J) (b.slotPtr J.val)).data.length =
          (CpiAccountSnapshot.of (c.acctOrEmpty (b.key J))).data.length
      · omega
      · have most : (slotSnapshot done (b.key J) (b.slotPtr J.val)).data.length ≤
            (CpiAccountSnapshot.of (c.acctOrEmpty (b.key J))).data.length + 10240 := (ended.1 grew).2.1
        omega
    have data : readByteArray post (AccountView.dataPtr (b.slotPtr J.val))
          (done.readU64 (b.slotPtr J.val + ABI.accDataLenOffset)).toNat =
        readByteArray done (AccountView.dataPtr (b.slotPtr J.val))
          (done.readU64 (b.slotPtr J.val + ABI.accDataLenOffset)).toNat := by
      have dataAt : (AccountView.dataPtr (b.slotPtr J.val)).toNat = (b.slotPtr J.val).toNat + 88 := off 88 (by decide)
      refine byteArray_ext_of_read_eq (by simp only [readByteArray_size]) fun k lt => ?_
      rw [readByteArray_size] at lt
      rw [byteArrayRead_readByteArray _ _ _ _ lt, byteArrayRead_readByteArray _ _ _ _ lt]
      have here : (AccountView.dataPtr (b.slotPtr J.val) + UInt64.ofNat k).toNat =
          (b.slotPtr J.val).toNat + 88 + k := by
        rw [u64_add_ofNat_toNat_noWrap (by omega), dataAt]
      have length_ : (UInt64.ofNat (b.acct J).data.size + ABI.maxPermittedDataIncrease).toNat =
          (b.acct J).data.size + 10240 := by
        rw [u64_add_toNat_noWrap, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        · rfl
        · rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
          omega
      have h88 : (88 : UInt64).toNat = 88 := rfl
      rw [postMem]
      refine closed_mem b hi hj done total _ (fun inside => ?_) (fun inside => ?_)
      · have apart := dataI.2
        change spansDisjoint (b.slotPtr i.val) 88 (AccountView.dataPtr (b.slotPtr J.val))
          (UInt64.ofNat (b.acct J).data.size + ABI.maxPermittedDataIncrease) at apart
        unfold spansDisjoint at apart
        omega
      · by_cases dest : J = j
        · subst dest
          omega
        · have apart := ((PassedCall.every b).disj_hdr (i := j) (j := J) (Ne.symm dest) fj nd).2
          change spansDisjoint (b.slotPtr j.val) 88 (AccountView.dataPtr (b.slotPtr J.val))
            (UInt64.ofNat (b.acct J).data.size + ABI.maxPermittedDataIncrease) at apart
          unfold spansDisjoint at apart
          omega
    have ownerSame : (slotSnapshot post (b.key J) (b.slotPtr J.val)).owner =
        (slotSnapshot done (b.key J) (b.slotPtr J.val)).owner := congrArg pubkeyToBytes owner
    have dataSame : (slotSnapshot post (b.key J) (b.slotPtr J.val)).data =
        (slotSnapshot done (b.key J) (b.slotPtr J.val)).data := by
      change (readByteArray post _ (post.readU64 _).toNat).data.toList = (readByteArray done _ _).data.toList
      rw [length, data]
    unfold SyncAccepted GrowsWithinLimit GivesAwayOnlyEmpty at ended ⊢
    rw [ownerSame, dataSame]
    exact ended

/-- A record of the program's can be closed after a run that shows Solana every owner and length (`Synced`) and leaves
the record the program's: `before`, which is `done` but for its logs. -/
theorem EndAccepted.closed_synced {b : TxSlotBundle c ms sg ix pid ms.length} {i j : Fin ms.length}
    (hi : b.nonDup i = true) (hj : b.nonDup j = true) (writable : metaIsWritable ms (b.key i) = true)
    {before done post : SvmState} {total : UInt64} {logs logs' : List String} (synced : Synced c ms sg before)
    (lengths : SlotsHeld b before) (still : ((commitIx c ms sg before).acctOrEmpty (b.key i)).owner = pid)
    (shape : before = { done with logs := logs' })
    (is : post = { closedState (b.slotPtr i) (b.slotPtr j) total done with logs := logs }) :
    EndAccepted c ms sg pid post := by
  have synced_ : Synced c ms sg done := by
    rw [shape] at synced
    exact synced
  have lengths_ : SlotsHeld b done := by
    rw [shape] at lengths
    exact lengths
  refine EndAccepted.closed hi hj (Synced.endAccepted synced_) ?_ (fun J nd => .inr (lengths_ J nd).2) is
  have slot : (commitIx c ms sg before).accts (b.key i) =
      some (readChainAcctFromSlot before (b.key i) (b.slotPtr i.val) (c.acctOrEmpty (b.key i)).executable) := by
    refine commitIx_slot before _ writable _ fun q' hq' key' nodup' => ?_
    have eq : q' = i.val := txAccSpecs_nonDup_unique c ms sg hq' i.isLt nodup' (b.hNonDup _ hi) key'
    subst eq
    rfl
  unfold Chain.acctOrEmpty at still
  rw [slot, shape] at still
  exact (Synced.at_slot b synced_ _ (PassedCall.every_full hi)).1.symm.trans (congrArg pubkeyToBytes still)

/-- The commit of the closed memory, seen from the commit of the memory before the close. -/
theorem closed_commit (b : TxSlotBundle c ms sg ix pid ms.length) {i j : Fin ms.length}
    (hi : b.nonDup i = true) (hj : b.nonDup j = true) (ne : b.key i ≠ b.key j)
    (writableI : metaIsWritable ms (b.key i) = true) (writableJ : metaIsWritable ms (b.key j) = true)
    {done : SvmState} {total : UInt64}
    (sum : total.toNat = (done.readU64 (b.slotPtr j + ABI.accLamportsOffset)).toNat +
      (done.readU64 (b.slotPtr i + ABI.accLamportsOffset)).toNat) :
    ClosedInto c (commitIx c ms sg done)
      (commitIx c ms sg (closedState (b.slotPtr i) (b.slotPtr j) total done)) (b.key i) (b.key j) := by
  let post := closedState (b.slotPtr i) (b.slotPtr j) total done
  have neFin : i ≠ j := fun h => ne (congrArg b.key h)
  have at' (q : Fin ms.length) (hq : b.nonDup q = true) (off : UInt64) (fit : off.toNat ≤ 88) :
      (b.slotPtr q + off).toNat = (b.slotPtr q).toNat + off.toNat := by
    have info := (b.slot_info hq).2.1
    exact u64_add_toNat_noWrap (by omega)
  have ownI : (b.slotPtr i + ABI.accOwnerOffset).toNat = (b.slotPtr i).toNat + 40 := at' i hi _ (by decide)
  have lamI : (b.slotPtr i + ABI.accLamportsOffset).toNat = (b.slotPtr i).toNat + 72 := at' i hi _ (by decide)
  have lenI : (b.slotPtr i + ABI.accDataLenOffset).toNat = (b.slotPtr i).toNat + 80 := at' i hi _ (by decide)
  have lamJ : (b.slotPtr j + ABI.accLamportsOffset).toNat = (b.slotPtr j).toNat + 72 := at' j hj _ (by decide)
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have boundI := (b.slot_info hi).2.1
  have boundJ := (b.slot_info hj).2.1
  have agree (x : Ptr)
      (no : ¬ ((b.slotPtr i).toNat + 40 ≤ x.toNat ∧ x.toNat < (b.slotPtr i).toNat + 88))
      (nd : ¬ ((b.slotPtr j).toNat + 72 ≤ x.toNat ∧ x.toNat < (b.slotPtr j).toNat + 80)) :
      post.mem x = done.mem x := closed_mem b hi hj done total x no nd
  -- the closed account
  have ownerT : readPubkey post (b.slotPtr i + ABI.accOwnerOffset) = Pubkey.zero :=
    readPubkey_writePubkey_same _ _ _ (by omega)
  have lenT : post.readU64 (b.slotPtr i + ABI.accDataLenOffset) = 0 := by
    change (writePubkey _ _ _).readU64 _ = _
    rw [readU64_eq_of_memEqRange (by omega) fun x hx => mem_writePubkey_outside_span _ _ x _ (by omega) (by
        unfold inSpan at hx ⊢
        omega),
      readU64_writeU64_same']
  have lamT : post.readU64 (b.slotPtr i + ABI.accLamportsOffset) = 0 := by
    change (writePubkey _ _ _).readU64 _ = _
    rw [readU64_eq_of_memEqRange (by omega) fun x hx => mem_writePubkey_outside_span _ _ x _ (by omega) (by
        unfold inSpan at hx ⊢
        omega),
      readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by unfold spansDisjoint
                                                                       omega),
      readU64_writeU64_same']
  -- the account that is paid
  have disj : SlotDisjoint b i j := TxCommitFrame.slotDisjoint neFin hi hj
  unfold SlotDisjoint at disj
  have lamD : post.readU64 (b.slotPtr j + ABI.accLamportsOffset) = total := by
    have far : post.readU64 (b.slotPtr j + ABI.accLamportsOffset) =
        (done.writeU64 (b.slotPtr j + ABI.accLamportsOffset) total).readU64
          (b.slotPtr j + ABI.accLamportsOffset) :=
      readU64_eq_of_memEqRange (by omega) fun x hx => by
        unfold inSpan at hx
        change (writePubkey _ _ _).mem x = _
        rw [mem_writePubkey_outside_span _ _ _ _ (by omega) (by unfold inSpan
                                                                omega),
          mem_writeU64_outside_span _ _ _ _ (by omega) (by unfold inSpan
                                                           omega),
          mem_writeU64_outside_span _ _ _ _ (by omega) (by unfold inSpan
                                                           omega)]
    rw [far, readU64_writeU64_same']
  -- both commits write back the one slot of each writable key
  have size (q : Fin ms.length) (hq : b.nonDup q = true) (k : Pubkey) (key : b.key q = k)
      (limit : InLimit c (commitIx c ms sg done) k) (writable : metaIsWritable ms (b.key q) = true) :
      (done.readU64 (b.slotPtr q + ABI.accDataLenOffset)).toNat ≤
        (b.acct q).data.size + ABI.maxPermittedDataIncrease.toNat := by
    have slot : (commitIx c ms sg done).accts k =
        some (readChainAcctFromSlot done k (b.slotPtr q) (c.acctOrEmpty k).executable) := by
      refine commitIx_slot done k (key ▸ writable) _ fun q' hq' key' nodup' => ?_
      have same : q' = q.val := txAccSpecs_nonDup_unique c ms sg hq' q.isLt nodup' (b.hNonDup q hq)
        (key'.trans key.symm)
      subst same
      rfl
    unfold InLimit Chain.acctOrEmpty at limit
    rw [slot] at limit
    change (readByteArray done _ _).size ≤ (c.acctOrEmpty k).data.size + _ at limit
    rw [readByteArray_size] at limit
    have data : (b.acct q).data.size = (c.acctOrEmpty k).data.size := by
      rw [← key]
      rfl
    rw [data]
    exact limit
  have both (q : Fin ms.length) (k : Pubkey) (key : b.key q = k) (writable : metaIsWritable ms k = true)
      (hq : b.nonDup q = true) (s : SvmState) :
      (commitIx c ms sg s).accts k =
        some (readChainAcctFromSlot s k (b.slotPtr q) (c.acctOrEmpty k).executable) := by
    refine commitIx_slot s k writable _ fun q' hq' key' nodup' => ?_
    have same : q' = q.val := txAccSpecs_nonDup_unique c ms sg hq' q.isLt nodup' (b.hNonDup q hq)
      (key'.trans key.symm)
    subst same
    rfl
  have doneI := both i _ rfl writableI hi done
  have doneJ := both j _ rfl writableJ hj done
  have postI := both i _ rfl writableI hi post
  have postJ := both j _ rfl writableJ hj post
  have orEmpty (d : Chain) (k : Pubkey) (a : ChainAcct) (h : d.accts k = some a) : d.acctOrEmpty k = a := by
    unfold Chain.acctOrEmpty
    rw [h]
  have lamports : ((commitIx c ms sg post).acctOrEmpty (b.key j)).lamports = total := by
    rw [orEmpty _ _ _ postJ]
    exact lamD
  refine ⟨ne, ?_, ?_, ?_, ?_, rfl⟩
  · change (commitIx c ms sg post).accts _ = _
    rw [postI, orEmpty _ _ _ doneI]
    unfold readChainAcctFromSlot AccountView.ownerPtr
    dsimp only
    rw [ownerT, lenT, lamT]
    rfl
  · change ((commitIx c ms sg post).acctOrEmpty _).lamports.toNat = _
    rw [lamports, orEmpty _ _ _ doneJ, orEmpty _ _ _ doneI]
    exact sum
  · intro limit
    change (commitIx c ms sg post).acctOrEmpty _ = _
    have short := size j hj _ rfl limit writableJ
    rw [orEmpty _ _ _ postJ, orEmpty _ _ _ doneJ]
    have owner : readPubkey post (b.slotPtr j + ABI.accOwnerOffset) =
        readPubkey done (b.slotPtr j + ABI.accOwnerOffset) := by
      have own : (b.slotPtr j + ABI.accOwnerOffset).toNat = (b.slotPtr j).toNat + 40 := at' j hj _ (by decide)
      exact readPubkey_eq_of_memEqRange (by omega) fun x hx => by
        unfold inSpan at hx
        exact agree x (by omega) (by omega)
    have len : post.readU64 (b.slotPtr j + ABI.accDataLenOffset) =
        done.readU64 (b.slotPtr j + ABI.accDataLenOffset) := by
      have l : (b.slotPtr j + ABI.accDataLenOffset).toNat = (b.slotPtr j).toNat + 80 := at' j hj _ (by decide)
      exact readU64_eq_of_memEqRange (by omega) fun x hx => by
        unfold inSpan at hx
        exact agree x (by omega) (by omega)
    have data : readByteArray post (b.slotPtr j + ABI.accDataOffset)
        (done.readU64 (b.slotPtr j + ABI.accDataLenOffset)).toNat =
        readByteArray done (b.slotPtr j + ABI.accDataOffset)
          (done.readU64 (b.slotPtr j + ABI.accDataLenOffset)).toNat := by
      apply byteArray_ext_of_read_eq (by rw [readByteArray_size, readByteArray_size])
      intro n hn
      rw [readByteArray_size] at hn
      rw [byteArrayRead_readByteArray _ _ _ _ hn, byteArrayRead_readByteArray _ _ _ _ hn]
      have d : (b.slotPtr j + ABI.accDataOffset).toNat = (b.slotPtr j).toNat + 88 := at' j hj _ (by decide)
      have byte : (b.slotPtr j + ABI.accDataOffset + UInt64.ofNat n).toNat = (b.slotPtr j).toNat + 88 + n := by
        rw [u64_add_ofNat_toNat_noWrap (by omega), d]
      exact agree _ (by omega) (by omega)
    rw [show readChainAcctFromSlot post (b.key j) (b.slotPtr j) (c.acctOrEmpty (b.key j)).executable =
        { readChainAcctFromSlot done (b.key j) (b.slotPtr j) (c.acctOrEmpty (b.key j)).executable with
          lamports := post.readU64 (b.slotPtr j + ABI.accLamportsOffset) } from by
      unfold readChainAcctFromSlot AccountView.ownerPtr AccountView.dataPtr
      dsimp only
      rw [owner, len, data]]
  · intro k notI notJ limit
    change (commitIx c ms sg post).accts k = (commitIx c ms sg done).accts k
    cases writable : metaIsWritable ms k with
    | false =>
      have kept (s : SvmState) : (commitIx c ms sg s).accts k = c.accts k := by
        rcases commitIx_accts_cases c ms sg s k with same | ⟨_, _, _, w, _⟩
        · exact same
        · rw [writable] at w
          cases w
      rw [kept, kept]
    | true =>
      obtain ⟨n, hn, key, nodup, _⟩ := commitTx_writable_slot c ms sg done writable
      let q : Fin ms.length := ⟨n, hn⟩
      let full := canonical (c := c) b.hB pid
      have fq : full.nonDup q = true := by simp only [full, canonical, q, nodup, Bool.not_false]
      have fi : full.nonDup i = true := by simp only [full, canonical, b.hNonDup i hi, Bool.not_false]
      have fj : full.nonDup j = true := by simp only [full, canonical, b.hNonDup j hj, Bool.not_false]
      have keyQ : full.key q = k := key
      have neqI : q ≠ i := fun e => notI (by
        rw [← keyQ, e]
        rfl)
      have neqJ : q ≠ j := fun e => notJ (by
        rw [← keyQ, e]
        rfl)
      have dI : SlotDisjoint full q i := TxCommitFrame.slotDisjoint neqI fq fi
      have dJ : SlotDisjoint full q j := TxCommitFrame.slotDisjoint neqJ fq fj
      unfold SlotDisjoint at dI dJ
      have slot (s : SvmState) : (commitIx c ms sg s).accts k =
          some (readChainAcctFromSlot s k (full.slotPtr q) (c.acctOrEmpty k).executable) := by
        refine commitIx_slot s k writable _ fun q' hq' key' nodup' => ?_
        have same : q' = n := txAccSpecs_nonDup_unique c ms sg hq' hn nodup' nodup (key'.trans key.symm)
        subst same
        rfl
      have limitQ := (show (done.readU64 (full.slotPtr q + ABI.accDataLenOffset)).toNat ≤
          (full.acct q).data.size + ABI.maxPermittedDataIncrease.toNat from by
        have s := slot done
        unfold InLimit Chain.acctOrEmpty at limit
        rw [s] at limit
        change (readByteArray done _ _).size ≤ (c.acctOrEmpty k).data.size + _ at limit
        rw [readByteArray_size] at limit
        have data : (full.acct q).data.size = (c.acctOrEmpty k).data.size := by
          rw [← keyQ]
          rfl
        rw [data]
        exact limit)
      have boundQ := (full.slot_info fq).2.1
      rw [slot, slot]
      refine congrArg some (HandlerCpiWriteback.readChainAcctFromSlot_eq_of_mem (by omega) fun x lo hi' => ?_)
      change (b.slotPtr i).toNat + 88 + (b.acct i).data.size + _ < 2 ^ 64 at boundI
      have sameI : full.slotPtr i = b.slotPtr i := rfl
      have sameJ : full.slotPtr j = b.slotPtr j := rfl
      have dataI : (full.acct i).data.size = (b.acct i).data.size := rfl
      have dataJ : (full.acct j).data.size = (b.acct j).data.size := rfl
      rw [sameI, dataI] at dI
      rw [sameJ, dataJ] at dJ
      exact agree x (by omega) (by omega)

/-! ### The closing handler works if `h` does -/

/-- Writing data moves no lamports. So for a handler without calls the sum that `works_closes` asks for is the one of
    the chain before the instruction. -/
theorem Wrote.lamports {c c' : Chain} {pid : Pubkey} {writes : List (Pubkey × Contract.Words)}
    (wrote : Wrote c c' pid writes) (funded : ∀ p ∈ writes, (c.acctOrEmpty p.1).lamports ≠ 0) (k : Pubkey) :
    (c'.acctOrEmpty k).lamports = (c.acctOrEmpty k).lamports := by
  by_cases listed : k ∈ writes.map Prod.fst
  · obtain ⟨p, member, rfl⟩ := List.mem_map.mp listed
    have held := funded p member
    cases found : c.accts p.1 with
    | none =>
      unfold Chain.acctOrEmpty at held
      rw [found] at held
      exact absurd rfl held
    | some a =>
      unfold Chain.acctOrEmpty
      rw [wrote.written p member a found, found]
  · rw [wrote.others k listed]

/-- On the state a transaction starts in, `entry g` is `g` run on the parsed accounts after the clock. -/
private theorem route {k n : Nat} {len : UInt64} {α β : Type} {st : SvmState} {dupErr : UInt64}
    (bounds : AgaveTxBounds c ms sg ix) (same : st.mem = (serializeTx c ms sg ix pid).mem)
    (stack : st.stackSp = STACK_MEM_HI) (distinct : StrictInput.Prefix n c ms sg ix pid) (count : n ≤ ms.length) :
    ∃ w, ∀ g : UInt64 → Handler k (Fin n) len α β, entry g getClockSlot dupErr ACC_MEM_LO st =
      (g st.slot).run (pure st.slot) (trailingCursor distinct.slots (prefixIndex n count) n) w := by
  have valid : ValidSerializedInput st ACC_MEM_LO distinct.slots.specs (UInt64.ofNat ix.size) := by
    have v := validSerializedInput_of_mem_eq same (serializeTx_valid_input_of_bounds c ms sg ix pid bounds)
    rwa [TxSlotBundle.specs]
  obtain ⟨value, w, clock, rfl⟩ := fwd_getClockSlot_at_entry st stack
  refine ⟨w, fun g => ?_⟩
  unfold entry
  rw [withPrefixTrailing_run n dupErr _ distinct.slots valid count fun j => distinct.full _ j.isLt]
  exact CheckedDispatch.bind_ok clock.run

/-- What `closeTo` needs: only that the two balances fit in 64 bits together. -/
private theorem closeTo_run (target dest : AccountView) (s : SvmState)
    (room : (s.readU64 (dest + ABI.accLamportsOffset)).toNat +
      (s.readU64 (target + ABI.accLamportsOffset)).toNat < 2 ^ 64) :
    ∃ t, closeTo target dest s = .ok () t ∧ t.cpiCalls = s.cpiCalls := by
  refine ⟨closedState target dest
    (s.readU64 (dest + ABI.accLamportsOffset) + s.readU64 (target + ABI.accLamportsOffset)) s, ?_, rfl⟩
  unfold closeTo AccountView.lamports
  refine (LeanSVM.Verify.bind_ok_iff ..).mpr ⟨_, s, (rawLoadU64_ok_iff ..).mpr ⟨rfl, rfl⟩, ?_⟩
  refine (LeanSVM.Verify.bind_ok_iff ..).mpr ⟨_, s, (rawLoadU64_ok_iff ..).mpr ⟨rfl, rfl⟩, ?_⟩
  refine (LeanSVM.Verify.bind_ok_iff ..).mpr ⟨_, s, checkedAdd64_succeeds _ _ s room, ?_⟩
  exact stores_run ..

/-- A run of `h` whose end lets the close succeed is a run of the closing handler. -/
theorem closes_of_run {k : Nat} {ι α β : Type} {len : UInt64} (h : Handler k ι len α β) (target : Fin k)
    (dest : ι) (slot : UInt64) (p : Query.Cursor ι) {s post : SvmState} (run : h.run (pure slot) p s = .ok () post)
    (room : ∀ done : SvmState, (∃ l, post = { done with logs := l }) →
      (done.readU64 (p.slot dest + ABI.accLamportsOffset)).toNat +
        (done.readU64 (p.slot (h.targets target) + ABI.accLamportsOffset)).toNat < 2 ^ 64) :
    ∃ post' done total logs logs', post = { done with logs := logs } ∧
      post' = { closedState (p.slot (h.targets target)) (p.slot dest) total done with logs := logs' } ∧
      (h.closes target dest).run (pure slot) p s = .ok () post' ∧ post'.cpiCalls = post.cpiCalls := by
  unfold Handler.run at run
  obtain ⟨_, s1, enough, run⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp run
  obtain ⟨a, s2, read, run⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp run
  obtain ⟨now, s3, clock, run⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp run
  obtain ⟨new, s4, computed, run⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp run
  obtain ⟨s5, step⟩ := emitTargets_step p s4 k h.targets (fun i => h.fields i a slot new)
  have now_ : now = slot := by
    cases clock
    rfl
  subst now
  rw [step] at run
  obtain ⟨_, done, stepped, logged⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp run
  have silent : ∀ t : SvmState, ∃ l, (h.event a slot new).emit t = .ok () { t with logs := l } := fun _ => ⟨_, rfl⟩
  obtain ⟨l, emitted⟩ := silent done
  have shape : post = { done with logs := l } := (SvmStep.ok.inj (logged.symm.trans emitted)).2
  obtain ⟨closed, close, calls⟩ := closeTo_run _ _ done (room done ⟨l, shape⟩)
  obtain ⟨l', emitted'⟩ := silent closed
  obtain ⟨total, -, is⟩ := closeTo_ok close
  refine ⟨{ closed with logs := l' }, done, total, l, l', shape, is ▸ rfl, ?_, by rw [shape]; exact calls⟩
  unfold Handler.run closes
  refine (LeanSVM.Verify.bind_ok_iff ..).mpr ⟨_, s1, enough, ?_⟩
  refine (LeanSVM.Verify.bind_ok_iff ..).mpr ⟨_, s2, read, ?_⟩
  refine (LeanSVM.Verify.bind_ok_iff ..).mpr ⟨_, s3, clock, ?_⟩
  refine (LeanSVM.Verify.bind_ok_iff ..).mpr ⟨_, s4, computed, ?_⟩
  rw [step]
  refine (LeanSVM.Verify.bind_ok_iff ..).mpr ⟨(), closed, ?_, emitted'⟩
  exact (LeanSVM.Verify.bind_ok_iff ..).mpr ⟨(), done, stepped, close⟩

/-- `ran_closes` on one given start state. -/
private theorem ran_closes_at {k n : Nat} {len : UInt64} {α β : Type}
    (h : UInt64 → Handler k (Fin n) len α β) (target : Fin k) (dest : Fin n) (safe : (h c.slot).toUpdateN.Safe)
    (bound : (h c.slot).toUpdateN.Bounded) (writableTarget : (h c.slot).Writable ((h c.slot).targets target))
    (writableDest : (h c.slot).Writable dest) (separate : (h c.slot).targets target ≠ dest) {dupErr : UInt64}
    (bounds : AgaveTxBounds c ms sg ix) {st post : SvmState} (same : st.mem = (serializeTx c ms sg ix pid).mem)
    (stack : st.stackSp = STACK_MEM_HI) (now : st.slot = c.slot)
    (step : ∀ post₀, entry h getClockSlot dupErr ACC_MEM_LO st = .ok () post₀ →
      RanCalling (entry h getClockSlot dupErr) c ms sg ix pid (commitIx c ms sg post₀) post₀.cpiCalls)
    (run : entry (fun now => (h now).closes target dest) getClockSlot dupErr ACC_MEM_LO st = .ok () post)
    (fits : n < 2 ^ 64) :
    ∃ (post₀ : SvmState) (count : n ≤ ms.length),
      let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
      entry h getClockSlot dupErr ACC_MEM_LO st = .ok () post₀ ∧ post₀.cpiCalls = post.cpiCalls ∧
      ClosedInto c (commitIx c ms sg post₀) (commitIx c ms sg post) (x.key ((h c.slot).targets target))
        (x.key dest) := by
  obtain ⟨count, distinct⟩ := StrictInput.Prefix.of_ok dupErr bounds same fits run
  obtain ⟨w, routed⟩ := route (k := k) (len := len) (α := α) (β := β) (dupErr := dupErr) bounds same stack distinct
    count
  let b := distinct.slots
  have full : ∀ j : Fin n, b.nonDup (prefixIndex n count j) = true := fun j => distinct.full _ j.isLt
  rw [routed, now] at run
  obtain ⟨done, closed, logs, ranH, close, _, sameCalls, l, rfl⟩ :=
    run_closes (h c.slot) target dest c.slot _ run
  have first : entry h getClockSlot dupErr ACC_MEM_LO st = .ok () { done with logs := logs } := by
    rw [routed, now]
    exact ranH
  obtain ⟨total, sum, rfl⟩ : ∃ total : UInt64, _ ∧ closed = closedState _ _ total done := closeTo_ok close
  obtain ⟨_, _, _, _, _, _, saw, sat, _⟩ := Handler.ran h safe bound bounds (step _ first) fits
  let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
  let idx := prefixIndex n count
  have writable (i : Fin n) (w : (h c.slot).Writable i) : metaIsWritable ms (x.key i) = true := by
    obtain ⟨p, listed, rfl, flag⟩ := w
    exact saw.writable _ ▸ (sat p listed).writable flag
  have neKey : b.key (idx ((h c.slot).targets target)) ≠ b.key (idx dest) := fun e => by
    have same_ := txAccSpecs_nonDup_unique c ms sg (idx _).isLt (idx _).isLt (b.hNonDup _ (full _))
      (b.hNonDup _ (full _)) e
    exact separate (Fin.ext same_)
  refine ⟨_, count, first, sameCalls.symm, ?_⟩
  have shut := closed_commit b (full _) (full dest) neKey (writable _ writableTarget) (writable _ writableDest) sum
  have logged (s : SvmState) (l' : List String) : commitIx c ms sg { s with logs := l' } = commitIx c ms sg s := by
    unfold commitIx
    simp only [commitIxAcctsGo_logs]
  rw [logged done logs]
  exact (logged (closedState (b.slotPtr (idx ((h c.slot).targets target))) (b.slotPtr (idx dest)) total done)
    l).symm ▸ shut

/-- **A successful instruction of `h.closes target dest` is one of `h`, followed by the close.** `c₁` is what `h`
    alone leaves, with the same calls, and `c'` is `c₁` with the record closed. -/
theorem ran_closes {k n : Nat} {len : UInt64} {α β : Type} (h : UInt64 → Handler k (Fin n) len α β)
    (target : Fin k) (dest : Fin n) (safe : (h c.slot).toUpdateN.Safe) (bound : (h c.slot).toUpdateN.Bounded)
    (writableTarget : (h c.slot).Writable ((h c.slot).targets target)) (writableDest : (h c.slot).Writable dest)
    (separate : (h c.slot).targets target ≠ dest) {dupErr : UInt64}
    {calls : List CpiCall} (bounds : AgaveTxBounds c ms sg ix)
    (success : RanCalling (entry (fun now => (h now).closes target dest) getClockSlot dupErr) c ms sg ix pid c' calls)
    (fits : n < 2 ^ 64 := by decide) :
    ∃ (c₁ : Chain) (count : n ≤ ms.length),
      let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
      RanCalling (entry h getClockSlot dupErr) c ms sg ix pid c₁ calls ∧
      ClosedInto c c₁ c' (x.key ((h c.slot).targets target)) (x.key dest) := by
  obtain ⟨st, post, same, stack, now, time, none, caller, privileges, lens, rent, policy, unlinked, run, rfl,
    recorded⟩ := success
  obtain ⟨post₀, count, first, calls_, shut⟩ := ran_closes_at h target dest safe bound writableTarget writableDest
    separate bounds same stack now (fun _ ran₀ =>
      ⟨st, _, same, stack, now, time, none, caller, privileges, lens, rent, policy, unlinked, ran₀, rfl, rfl⟩) run fits
  exact ⟨_, count, ⟨st, post₀, same, stack, now, time, none, caller, privileges, lens, rent, policy, unlinked, first,
    rfl, calls_.trans recorded⟩, shut⟩

/-- **If `h` succeeds, so does `h.closes target dest`.** On one and the same start of a transaction: the same called
    programs, the same calls, and the accounts are those that `h` alone leaves with the record closed. `shown`: `h` made
    no call, or its calls left every owner and length as the runtime last saw them and the record still belongs to the
    program. A called program that may change the record's owner is what this excludes. `room`: the lamports of the two
    accounts, as `h` leaves them, fit in 64 bits together. -/
theorem works_closes {k n : Nat} {len : UInt64} {α β : Type} (h : UInt64 → Handler k (Fin n) len α β)
    (target : Fin k) (dest : Fin n) (safe : (h c.slot).toUpdateN.Safe) (bound : (h c.slot).toUpdateN.Bounded)
    (writableTarget : (h c.slot).Writable ((h c.slot).targets target)) (writableDest : (h c.slot).Writable dest)
    (separate : (h c.slot).targets target ≠ dest) {dupErr : UInt64} (bounds : AgaveTxBounds c ms sg ix)
    {cpi : VerifyCpiHandler} {linked : List (List UInt8)} {returns : ReturnData}
    (policy : CpiPolicyNested pid cpi) (unlinked : PinnedUnlinked linked) {post : SvmState}
    (run : entry h getClockSlot dupErr ACC_MEM_LO (Handler.start c ms sg ix pid cpi linked returns) = .ok () post)
    (count : n ≤ ms.length)
    (shown : let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
      post.cpiCalls = [] ∧ EndAccepted c ms sg pid post ∨
        Synced c ms sg post ∧ SlotsHeld (canonical (ix := ix) (sg := sg) bounds pid) post ∧
          ((commitIx c ms sg post).acctOrEmpty (x.key ((h c.slot).targets target))).owner = pid)
    (room : let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
      ((commitIx c ms sg post).acctOrEmpty (x.key dest)).lamports.toNat +
        ((commitIx c ms sg post).acctOrEmpty (x.key ((h c.slot).targets target))).lamports.toNat < 2 ^ 64)
    (fits : n < 2 ^ 64 := by decide) :
    let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
    ∃ post', entry (fun now => (h now).closes target dest) getClockSlot dupErr ACC_MEM_LO
        (Handler.start c ms sg ix pid cpi linked returns) = .ok () post' ∧ post'.cpiCalls = post.cpiCalls ∧
      EndAccepted c ms sg pid post' ∧
      ClosedInto c (commitIx c ms sg post) (commitIx c ms sg post') (x.key ((h c.slot).targets target))
        (x.key dest) := by
  let st := Handler.start c ms sg ix pid cpi linked returns
  have same : st.mem = (serializeTx c ms sg ix pid).mem := rfl
  have stack : st.stackSp = STACK_MEM_HI := rfl
  have now : st.slot = c.slot := rfl
  obtain ⟨_, distinct⟩ := StrictInput.Prefix.of_ok dupErr bounds same fits run
  obtain ⟨w, routed⟩ := route (α := α) (β := β) (k := k) (len := len) (dupErr := dupErr) bounds same stack distinct
    count
  have first : RanCalling (entry h getClockSlot dupErr) c ms sg ix pid (commitIx c ms sg post) post.cpiCalls :=
    ⟨st, post, same, stack, rfl, rfl, rfl, rfl, rfl, rfl, rfl, policy, unlinked, run, rfl, rfl⟩
  obtain ⟨_, _, _, _, _, _, saw, sat, _⟩ := Handler.ran h safe bound bounds first fits
  let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
  let b := distinct.slots
  let idx := prefixIndex n count
  have full : ∀ j : Fin n, b.nonDup (idx j) = true := fun j => distinct.full _ j.isLt
  have writable (i : Fin n) (w : (h c.slot).Writable i) : metaIsWritable ms (x.key i) = true := by
    obtain ⟨p, listed, rfl, flag⟩ := w
    exact saw.writable _ ▸ (sat p listed).writable flag
  have held (i : Fin n) (flag : (h c.slot).Writable i) (done : SvmState) (l : List String)
      (shape : post = { done with logs := l }) :
      (done.readU64 (b.slotPtr (idx i) + ABI.accLamportsOffset)).toNat =
        ((commitIx c ms sg post).acctOrEmpty (x.key i)).lamports.toNat := by
    have slot : (commitIx c ms sg post).accts (b.key (idx i)) =
        some (readChainAcctFromSlot post (b.key (idx i)) (b.slotPtr (idx i))
          (c.acctOrEmpty (b.key (idx i))).executable) := by
      refine commitIx_slot post _ (writable i flag) _ fun q' hq' key' nodup' => ?_
      have eq : q' = (idx i).val := txAccSpecs_nonDup_unique c ms sg hq' (idx i).isLt nodup'
        (b.hNonDup _ (full _)) key'
      subst eq
      rfl
    change _ = ((commitIx c ms sg post).acctOrEmpty (b.key (idx i))).lamports.toNat
    unfold Chain.acctOrEmpty
    rw [slot, shape]
    rfl
  have h_run : (h c.slot).run (pure c.slot) (trailingCursor b idx n) w = .ok () post := by
    rw [← now, ← routed h]
    exact run
  obtain ⟨post', done, total, logs, logs', shape, closedIs, shutRun, calls⟩ :=
    closes_of_run (h c.slot) target dest c.slot (trailingCursor b idx n) h_run
    fun done ⟨l, shape⟩ => by
      change (done.readU64 (b.slotPtr (idx dest) + ABI.accLamportsOffset)).toNat +
        (done.readU64 (b.slotPtr (idx ((h c.slot).targets target)) + ABI.accLamportsOffset)).toNat < 2 ^ 64
      rw [held dest writableDest done l shape, held _ writableTarget done l shape]
      exact room
  have ran' : entry (fun now => (h now).closes target dest) getClockSlot dupErr ACC_MEM_LO st = .ok () post' := by
    rw [routed, now]
    exact shutRun
  have owned : (b.acct (idx ((h c.slot).targets target))).owner = pid := by
    obtain ⟨_, v, new, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, wrote, -⟩ :=
      Handler.ran h safe bound bounds first fits
    exact wrote.owned _ (List.mem_ofFn.mpr ⟨target, rfl⟩)
  have shut_ : EndAccepted c ms sg pid post' := by
    rcases shown with ⟨silent, accepted⟩ | ⟨synced, lengths, still⟩
    · have quiet : done.cpiCalls = [] := by
        rw [shape] at silent
        exact silent
      have done_ : EndAccepted c ms sg pid done := by
        rw [shape] at accepted
        exact accepted
      refine EndAccepted.closed (full _) (full _) done_ ?_ (fun _ _ => .inl quiet) closedIs
      rw [quiet]
      exact congrArg pubkeyToBytes owned
    · exact EndAccepted.closed_synced (full _) (full _) (writable _ writableTarget) synced lengths still shape closedIs
  refine ⟨post', ran', calls, shut_, ?_⟩
  obtain ⟨post₀, _, first', _, shut⟩ := ran_closes_at h target dest safe bound writableTarget writableDest separate
    bounds same stack now (fun _ ran₀ =>
      ⟨st, _, same, stack, rfl, rfl, rfl, rfl, rfl, rfl, rfl, policy, unlinked, ran₀, rfl, rfl⟩) ran' fits
  have eq : post₀ = post := (SvmStep.ok.inj (first'.symm.trans run)).2
  exact eq ▸ shut

/-- `works_closes` for a step of a history that made no call: what is known about the program without the close holds
    for the program with it. -/
theorem works_closes_step {k n : Nat} {len : UInt64} {α β : Type} (h : UInt64 → Handler k (Fin n) len α β)
    (target : Fin k) (dest : Fin n) (safe : (h c.slot).toUpdateN.Safe) (bound : (h c.slot).toUpdateN.Bounded)
    (writableTarget : (h c.slot).Writable ((h c.slot).targets target)) (writableDest : (h c.slot).Writable dest)
    (separate : (h c.slot).targets target ≠ dest) {dupErr : UInt64} {d : Deployment} {calls : List CpiCall}
    {c₁ : Chain} (is : d.entrypoint = entry h getClockSlot dupErr)
    (step : EntryStep d c (.ours ms sg ix calls) c₁) (count : n ≤ ms.length)
    (silent : calls = [])
    (room : let x := trailingInputs c ms sg ix d.progId (prefixIndex n count) n
      (c₁.acctOrEmpty (x.key dest)).lamports.toNat +
        (c₁.acctOrEmpty (x.key ((h c.slot).targets target))).lamports.toNat < 2 ^ 64)
    (fits : n < 2 ^ 64 := by decide) :
    let x := trailingInputs c ms sg ix d.progId (prefixIndex n count) n
    ∃ c', EntryStep { d with entrypoint := entry (fun now => (h now).closes target dest) getClockSlot dupErr } c
        (.ours ms sg ix calls) c' ∧
      ClosedInto c c₁ c' (x.key ((h c.slot).targets target)) (x.key dest) := by
  cases step with
  | ours policy signed bounds unlinked ok recorded accepted =>
    rw [is] at ok
    obtain ⟨post', ran', calls_, accepted', shut⟩ := works_closes h target dest safe bound writableTarget writableDest
      separate bounds policy unlinked ok count (.inl ⟨recorded.trans silent, accepted⟩) room fits
    exact ⟨_, EntryStep.ours policy signed bounds unlinked ran' (calls_.trans recorded) accepted', shut⟩

/-- In the words of promises: the account in position `i` of an attempted call, if it is the closed one, is `Closed`,
    and `dest` holds what it held before the close plus exactly the lamports of the closed account. `c₁` is what the
    handler without the close leaves. -/
theorem ClosedInto.closed {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n)
    {c₁ : Chain} {t dest : Pubkey} (shut : ClosedInto d.c c₁ d.committed t dest) {R : Type} (i : Fin n)
    (read : ByteArray → R) (here : d.key i = t) :
    (d.account i read).Closed ∧
      (d.committed.acctOrEmpty dest).lamports.toNat =
        (c₁.acctOrEmpty dest).lamports.toNat + (c₁.acctOrEmpty t).lamports.toNat := by
  refine ⟨?_, shut.lamports⟩
  have gone : (d.account i read).committed =
      { c₁.acctOrEmpty t with owner := Pubkey.zero, lamports := 0, data := ByteArray.empty } := by
    change d.committed.acctOrEmpty (d.key i) = _
    rw [here]
    unfold Chain.acctOrEmpty
    rw [shut.gone]
    rfl
  unfold AttemptAccount.Closed
  rw [gone]
  exact ⟨rfl, rfl, rfl⟩

/-- A handler that writes no words and makes no call leaves every account as it was. -/
theorem ran_idle {k n : Nat} {len : UInt64} {α β : Type} (h : UInt64 → Handler k (Fin n) len α β)
    (safe : (h c.slot).toUpdateN.Safe) (bound : (h c.slot).toUpdateN.Bounded)
    (quiet : ∀ v new p, (h c.slot).after v c.slot new p = Pure.pure ())
    (silent : ∀ i v new, ((h c.slot).fields i v c.slot new).words = []) {dupErr : UInt64} {calls : List CpiCall}
    (bounds : AgaveTxBounds c ms sg ix) (ran : RanCalling (entry h getClockSlot dupErr) c ms sg ix pid c' calls)
    (funded : ∀ (count : n ≤ ms.length) i, (c.acctOrEmpty
      ((trailingInputs c ms sg ix pid (prefixIndex n count) n).key ((h c.slot).targets i))).lamports ≠ 0)
    (fits : n < 2 ^ 64 := by decide) (q : Pubkey) : c'.acctOrEmpty q = c.acctOrEmpty q := by
  obtain ⟨count, v, new, _, start, done, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, wrote, stepped, agree, _, _⟩ :=
    Handler.ran h safe bound bounds ran fits
  rw [quiet] at stepped
  have unmoved : done = start := by
    cases stepped
    rfl
  rw [unmoved] at agree
  have here : c'.acctOrEmpty q = (commitIx c ms sg start).acctOrEmpty q := by
    unfold Chain.acctOrEmpty
    rw [agree]
  rw [here]
  by_cases listed : q ∈ (List.ofFn fun i => ((trailingInputs c ms sg ix pid (prefixIndex n count) n).key
      ((h c.slot).targets i), ((h c.slot).fields i v c.slot new).words)).map Prod.fst
  · obtain ⟨p, member, rfl⟩ := List.mem_map.mp listed
    obtain ⟨i, is⟩ := List.mem_ofFn.mp member
    have none_ : p.2 = [] := is ▸ silent i v new
    have held : (c.acctOrEmpty p.1).lamports ≠ 0 := is ▸ funded count i
    cases found : c.accts p.1 with
    | none =>
      unfold Chain.acctOrEmpty at held
      rw [found] at held
      exact absurd rfl held
    | some a =>
      have written := wrote.written p member a found
      rw [none_] at written
      unfold Chain.acctOrEmpty
      rw [written, found]
      rfl
  · exact wrote.others q listed

/-- **What a successful close says, for a handler that only closes**: no words written, no call. The record is
    `Closed`; `dest` holds what it held, plus exactly the lamports of the record, also at the end of the transaction;
    no other address changed; and the two balances fit in 64 bits, which a promise about success has to ask. `ran` is
    `d.ran ok`, or `d.row` behind a dispatch table. -/
theorem closes_effect {k n : Nat} {len : UInt64} {α β : Type} (h : UInt64 → Handler k (Fin n) len α β)
    (target : Fin k) (dest : Fin n) {entryPoint : Ptr → SolanaM Unit} {op : UInt8} (d : Attempt entryPoint op n)
    (safe : (h d.c.slot).toUpdateN.Safe) (bound : (h d.c.slot).toUpdateN.Bounded)
    (writableTarget : (h d.c.slot).Writable ((h d.c.slot).targets target))
    (writableDest : (h d.c.slot).Writable dest) (separate : (h d.c.slot).targets target ≠ dest)
    (quiet : ∀ v new p, (h d.c.slot).after v d.c.slot new p = Pure.pure ())
    (silent : ∀ i v new, ((h d.c.slot).fields i v d.c.slot new).words = [])
    (funded : ∀ i, (d.c.acctOrEmpty (d.key ((h d.c.slot).targets i))).lamports ≠ 0) {dupErr : UInt64}
    (ok : d.ok)
    (ran : RanCalling (entry (fun now => (h now).closes target dest) getClockSlot dupErr) d.c d.metas d.sg d.ix d.pid
      d.committed d.calls)
    (fits : n < 2 ^ 64 := by decide) :
    let t := d.key ((h d.c.slot).targets target)
    let e := d.key dest
    (∀ {R : Type} (read : ByteArray → R), (d.account ((h d.c.slot).targets target) read).Closed) ∧
    d.after.acctOrEmpty e = { d.c.acctOrEmpty e with lamports := (d.after.acctOrEmpty e).lamports } ∧
    (d.after.acctOrEmpty e).lamports.toNat =
      (d.c.acctOrEmpty e).lamports.toNat + (d.c.acctOrEmpty t).lamports.toNat ∧
    d.OnlyChanges [t, e] ∧
    (d.c.acctOrEmpty e).lamports.toNat + (d.c.acctOrEmpty t).lamports.toNat < 2 ^ 64 := by
  intro t e
  obtain ⟨c₁, count, before, shut⟩ :=
    ran_closes h target dest safe bound writableTarget writableDest separate d.fits ran fits
  obtain ⟨_, _, _, _, _, _, saw, _⟩ := Handler.ran h safe bound d.fits before fits
  have keys : ∀ i, (trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex n count) n).key i = d.key i :=
    fun i => (d.key_eq saw i).symm
  have unchanged : ∀ q, c₁.acctOrEmpty q = d.c.acctOrEmpty q :=
    ran_idle h safe bound quiet silent d.fits before (fun _ i => by
      rw [keys]
      exact funded i) fits
  have limit : ∀ q, InLimit d.c c₁ q := fun q => by
    unfold InLimit
    rw [unchanged]
    omega
  have sum : (d.committed.acctOrEmpty e).lamports.toNat =
      (d.c.acctOrEmpty e).lamports.toNat + (d.c.acctOrEmpty t).lamports.toNat := by
    have l := shut.lamports
    rw [keys, keys, unchanged, unchanged] at l
    exact l
  have stays : (d.committed.acctOrEmpty e).lamports ≠ 0 := fun zero => by
    have held : (d.c.acctOrEmpty t).lamports ≠ 0 := funded target
    rw [zero] at sum
    simp only [UInt64.toNat_zero] at sum
    exact held (UInt64.toNat_inj.mp (by rw [UInt64.toNat_zero]; omega))
  have kept := d.after_acct ok (.inl stays)
  refine ⟨fun read => ?_, ?_, ?_, ?_, ?_⟩
  · exact (ClosedInto.closed d shut _ read (keys _).symm).1
  · have same := shut.dest (keys dest ▸ limit _)
    rw [keys, unchanged] at same
    rw [kept]
    exact same
  · rw [kept]
    exact sum
  · intro q out
    have notT : q ≠ t := fun eq => out (eq ▸ List.mem_cons_self ..)
    have notE : q ≠ e := fun eq => out (eq ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have same := shut.others q (by rw [keys]; exact notT) (by rw [keys]; exact notE) (limit q)
    have both : d.committed.acctOrEmpty q = c₁.acctOrEmpty q := by
      unfold Chain.acctOrEmpty
      rw [same]
    rw [both, unchanged]
  · rw [← sum]
    exact UInt64.toNat_lt _

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.Handler."

end Handler
end LeanSVM.Verify
