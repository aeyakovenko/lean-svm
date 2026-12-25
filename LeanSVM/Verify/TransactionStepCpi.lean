import LeanSVM.Verify.CallRecordAccounts
import LeanSVM.Verify.PassedCall
import LeanSVM.Verify.DslPostStage
import LeanSVM.Verify.HandlerCpiWriteback
import LeanSVM.Verify.TransactionStepFacts

/-!
# What a successful instruction with one call says about its accounts (`lean-svm#206`)

What the theorems about handlers with a call share: a run with the calls that it recorded (`RanCalling`), and what it
left of the accounts (`WroteBut`). About the accounts that were passed writable to the call nothing is said here. An
account that was passed only read-only, signer or not, is as before.
-/
set_option autoImplicit false

namespace LeanSVM.Verify
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.DslCpiBind LeanSVM.Verify.DslCpiEffect LeanSVM.Verify.MathSpecs
open LeanSVM LeanSVM.Verify ConstructiveChainAuto HandlerContract TxForward TxCommitFrame
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.CallRecord

variable {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- `Ran`, with the calls that the instruction recorded, and what `EntryStep` says about the calls it can make. -/
def RanCalling (entry : Ptr → SolanaM Unit) (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (pid : Pubkey) (c' : Chain) (calls : List CpiCall) : Prop :=
  ∃ st post : SvmState, st.mem = (serializeTx c ms sg ix pid).mem ∧ st.stackSp = STACK_MEM_HI ∧ st.slot = c.slot ∧
    st.unixTimestamp = c.unixTimestamp ∧ st.cpiCalls = [] ∧ st.callerProgramId = pubkeyToBytes pid ∧
    st.callerSlotPrivileges = (serializeTx c ms sg ix pid).callerSlotPrivileges ∧
    st.callerSlotOrigDataLens = (serializeTx c ms sg ix pid).callerSlotOrigDataLens ∧ st.rent = c.rent ∧
    CpiPolicyNested pid st.cpiHandler ∧ PinnedUnlinked st.linkedCalleeProgs ∧
    entry ACC_MEM_LO st = .ok () post ∧ c' = commitIx c ms sg post ∧ post.cpiCalls = calls

/-- An instruction changes no sysvar. -/
theorem RanCalling.sysvars {entry : Ptr → SolanaM Unit} {calls : List CpiCall}
    (ran : RanCalling entry c ms sg ix pid c' calls) : c'.sysvars = c.sysvars := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ := ran
  rfl

/-- `RanCalling` with the handler of the calls known, such as `defaultCpiHandler` for `executeChainTxn`. -/
def RanWith (cpi : VerifyCpiHandler) (entry : Ptr → SolanaM Unit) (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) (c' : Chain) (calls : List CpiCall) : Prop :=
  ∃ st post : SvmState, st.cpiHandler = cpi ∧ st.mem = (serializeTx c ms sg ix pid).mem ∧
    st.stackSp = STACK_MEM_HI ∧ st.slot = c.slot ∧ st.unixTimestamp = c.unixTimestamp ∧ st.cpiCalls = [] ∧
    st.callerProgramId = pubkeyToBytes pid ∧
    st.callerSlotPrivileges = (serializeTx c ms sg ix pid).callerSlotPrivileges ∧
    st.callerSlotOrigDataLens = (serializeTx c ms sg ix pid).callerSlotOrigDataLens ∧ st.rent = c.rent ∧
    CpiPolicyNested pid st.cpiHandler ∧ PinnedUnlinked st.linkedCalleeProgs ∧
    entry ACC_MEM_LO st = .ok () post ∧ c' = commitIx c ms sg post ∧ post.cpiCalls = calls

theorem RanWith.ranCalling {cpi : VerifyCpiHandler} {entry : Ptr → SolanaM Unit} {calls : List CpiCall}
    (ran : RanWith cpi entry c ms sg ix pid c' calls) : RanCalling entry c ms sg ix pid c' calls := by
  obtain ⟨st, post, _, rest⟩ := ran
  exact ⟨st, post, rest⟩

theorem EntryStep.ranCalling {d : Deployment} {calls : List CpiCall}
    (step : EntryStep d c (.ours ms sg ix calls) c') :
    AgaveTxBounds c ms sg ix ∧ RanCalling d.entrypoint c ms sg ix d.progId c' calls := by
  cases step with
  | ours policy _ bounds unlinked ok recorded _ =>
    exact ⟨bounds, _, _, by exact rfl, by exact rfl, by exact rfl, by exact rfl, by exact rfl, by exact rfl,
      by exact rfl, by exact rfl, by exact rfl, policy, unlinked, ok, rfl, recorded⟩

/-- The signers of an instruction of ours are users with a key on the curve, or our addresses off it. -/
theorem EntryStep.signed {d : Deployment} {calls : List CpiCall}
    (step : EntryStep d c (.ours ms sg ix calls) c') :
    ExtendedSignerOk d.isOffCurve d.userSigns d.pdaSigns sg := by
  cases step with
  | ours _ signed => exact signed

/-- `m` makes no call and leaves the memory of the accounts. -/
def KeepsAccounts {α : Type} (m : SolanaM α) : Prop :=
  ∀ s v t, m s = .ok v t → t.cpiCalls = s.cpiCalls ∧ ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → t.mem x = s.mem x

theorem KeepsAccounts.pure {α : Type} (a : α) : KeepsAccounts (Pure.pure a : SolanaM α) := fun _ _ _ run => by
  cases run
  exact ⟨rfl, fun _ _ => rfl⟩

theorem KeepsAccounts.bind {α β : Type} {m : SolanaM α} {k : α → SolanaM β} (hm : KeepsAccounts m)
    (hk : ∀ a, KeepsAccounts (k a)) : KeepsAccounts (m >>= k) := fun _ _ _ run => by
  obtain ⟨a, _, first, rest⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp run
  obtain ⟨calls, mem⟩ := hm _ _ _ first
  obtain ⟨calls', mem'⟩ := hk a _ _ _ rest
  exact ⟨calls'.trans calls, fun x high => (mem' x high).trans (mem x high)⟩

theorem KeepsAccounts.log64 (a b c d e : UInt64) : KeepsAccounts (LeanSVM.log64 a b c d e) := fun _ _ _ run => by
  cases run
  exact ⟨rfl, fun _ _ => rfl⟩

/-- The row of the dispatch table whose tag is the first data byte is what ran. -/
theorem RanCalling.row {rows : CheckedDispatch.OpcodeRows} {bad : UInt64} {calls : List CpiCall}
    (bounds : AgaveTxBounds c ms sg ix)
    (ran : RanCalling (CheckedDispatch.dispatchRows rows bad) c ms sg ix pid c' calls)
    (unique : (rows.map Prod.fst).Nodup := by decide) :
    0 < ix.size ∧ ∃ handler, (byteArrayRead ix 0, handler) ∈ rows ∧ RanCalling handler c ms sg ix pid c' calls := by
  obtain ⟨st, post, same, stack, now, time, none, caller, privileges, lens, rent, policy, unlinked, ok, after,
    recorded⟩ := ran
  obtain ⟨long, handler, member, done⟩ := dispatchRows_row bounds same ok unique
  exact ⟨long, handler, member, st, post, same, stack, now, time, none, caller, privileges, lens, rent,
    policy, unlinked, done, after, recorded⟩

/-- As `Wrote`, for an instruction that also made a call which was passed the accounts `passed` writable: nothing is
    said here about those. -/
structure WroteBut (c c' : Chain) (pid : Pubkey) (writes : List (Pubkey × Contract.Words))
    (passed : List Pubkey) : Prop where
  owned : ∀ p ∈ writes, (c.acctOrEmpty p.1).owner = pid
  written : ∀ p ∈ writes, p.1 ∉ passed → ∀ a, c.accts p.1 = some a →
    c'.accts p.1 = some { a with data := afterWrites a p.2 }
  kept : ∀ k a, c.accts k = some a → k ∉ writes.map Prod.fst → k ∉ passed → c'.accts k = some a
  others : ∀ k, k ∉ writes.map Prod.fst → k ∉ passed → c'.acctOrEmpty k = c.acctOrEmpty k
  slot : c'.slot = c.slot

/-- `mid` is what `Wrote` describes, and `c'` agrees with it on every account that was not passed. -/
theorem WroteBut.of_agree {mid : Chain} {writes : List (Pubkey × Contract.Words)} {passed : List Pubkey}
    (wrote : Wrote c mid pid writes) (agree : ∀ k, k ∉ passed → c'.accts k = mid.accts k) (slot : c'.slot = c.slot) :
    WroteBut c c' pid writes passed := by
  refine ⟨wrote.owned, fun p listed out a get => ?_, fun k a get out free => ?_, fun k out free => ?_, slot⟩
  · rw [agree _ out]
    exact wrote.written p listed a get
  · rw [agree _ free]
    exact wrote.kept k a get out
  · have same := wrote.others k out
    unfold Chain.acctOrEmpty at same ⊢
    rw [agree _ free]
    exact same

/-- A handler that wrote accounts and stack left the length in every slot. `b` need not mark the slot: this goes
    through the bundle that marks every one. -/
theorem len_after_writes (b : TxSlotBundle c ms sg ix pid ms.length) {mid : SvmState} {dirty : List (Fin ms.length)}
    (same : MemStackOr b.sPre mid (TxCommitFrame.dirtyData b dirty)) {j : Nat} (hj : j < ms.length)
    (nodup : ((txAccSpecs c ms sg)[j]'(txAccSpecs_length c ms sg ▸ hj)).isDup = false) :
    mid.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accDataLenOffset) =
      UInt64.ofNat (c.acctOrEmpty (ms[j]'hj).key).data.size := by
  let S := canonical (c := c) b.hB pid
  have own : S.nonDup ⟨j, hj⟩ = true := by
    simp only [S, canonical, nodup, Bool.not_false]
  have marked : MemStackOr S.sPre mid (TxCommitFrame.dirtyData S dirty) :=
    same.weaken fun x ⟨i, member, nd, hit⟩ => ⟨i, member, by
      simp only [S, canonical, b.hNonDup i nd, Bool.not_false], hit⟩
  exact (S.slot_hdr_info_of_unchanged own (S.hdr_unchanged_of_inDirtyDataSlots marked own)).2.2.1

/-- A call leaves the slot of an account that it was not passed writable. -/
theorem slot_kept {ι : Type} {b : TxSlotBundle c ms sg ix pid ms.length} {idx : ι → Fin ms.length}
    {target : TargetKey ι} {reserve ixReserve : UInt64} {program : ι} {data : IxBytes} {entries : BoundEntries ι}
    {signer : Option (CallSigner ι)} {err : UInt64} {mid post : SvmState} {dirty : List (Fin ms.length)}
    (full : ∀ i, b.nonDup (idx i) = true) (ixAligned : ((ixReserve + 7) &&& 0xfffffffffffffff8) = ixReserve)
    (ixFits : data.byteLen ≤ ixReserve.toNat) (aligned : ((reserve + 7) &&& 0xfffffffffffffff8) = reserve)
    (fits : 40 + 72 * entries.list.length ≤ reserve.toNat)
    (room : STACK_MEM_LO.toNat + ixReserve.toNat + (CallSigner.optReserve signer).toNat + reserve.toNat ≤
      mid.stackSp.toNat ∧ mid.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (same : MemStackOr b.sPre mid (dirtyData b dirty))
    (run : invokeBoundExt target reserve ixReserve ((Query.slotCursor b idx).slot program) data entries signer
      (Query.slotCursor b idx) err mid = .ok () post)
    {k : Pubkey} (free : ∀ e ∈ entries.list, e.2.1 = true → b.key (idx e.1) ≠ k) {j : Nat} (hj : j < ms.length)
    (key : (ms[j]'hj).key = k)
    (nodup : ((txAccSpecs c ms sg)[j]'(txAccSpecs_length c ms sg ▸ hj)).isDup = false)
    (bounds : AgaveTxBounds c ms sg ix)
    (x : Ptr) (lo : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat ≤ x.toNat)
    (hi : x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat + 88 + (c.acctOrEmpty k).data.size) :
    post.mem x = mid.mem x := by
  have above : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have at_ (i : ι) : ACC_MEM_LO.toNat ≤ (b.slotPtr (idx i).val).toNat ∧
      (b.slotPtr (idx i).val).toNat + 88 + (b.acct (idx i)).data.size + 10240 < 2 ^ 64 := by
    have info := b.slot_info (full i)
    exact ⟨info.1, by
      have := info.2.1
      have room : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      omega⟩
  have len (i : ι) : (mid.readU64 (b.slotPtr (idx i).val + ABI.accDataLenOffset)).toNat =
      (b.acct (idx i)).data.size := by
    rw [(b.slot_hdr_info_of_unchanged (full i) (b.hdr_unchanged_of_inDirtyDataSlots same (full i))).2.2.1,
      UInt64.toNat_ofNat', Nat.mod_eq_of_lt]
    have := at_ i
    omega
  have keyAt : (AccountView.keyPtr (b.slotPtr (idx program).val)).toNat =
      (b.slotPtr (idx program).val).toNat + 8 := by
    have := at_ program
    exact keyPtr_toNat_of_lt (by omega)
  have mine : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat :=
    (serializeTx_slot_info c ms sg ix pid bounds hj nodup).1
  have named (i : ι) : accKey mid (b.slotPtr (idx i).val) = b.key (idx i) :=
    (b.slot_hdr_info_of_unchanged (full i) (b.hdr_unchanged_of_inDirtyDataSlots same (full i))).1
  refine call_keeps_readonly (s := mid) ixAligned ixFits aligned fits room (fun e _ => ⟨(at_ e.1).1, ?_⟩) (by
      change mid.stackSp.toNat ≤ (AccountView.keyPtr (b.slotPtr (idx program).val)).toNat ∧
        (AccountView.keyPtr (b.slotPtr (idx program).val)).toNat + 32 ≤ 2 ^ 64
      have := at_ program
      omega) run (by omega) (fun e listed ⟨e', listed', writable, alias⟩ => ?_)
  · change (b.slotPtr (idx e.1).val).toNat + 88 +
      (mid.readU64 (b.slotPtr (idx e.1).val + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64
    have room : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
    rw [len, room]
    exact (at_ e.1).2
  · change x.toNat < (b.slotPtr (idx e.1).val).toNat + 40 ∨ (b.slotPtr (idx e.1).val).toNat + 88 +
      (mid.readU64 (b.slotPtr (idx e.1).val + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat ≤ x.toNat
    have room : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
    have room' : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    rw [len, room]
    have other : (idx e.1).val ≠ j := fun same => free e' listed' writable (by
      refine (named e'.1).symm.trans (alias.trans ((named e.1).trans ?_))
      change (ms[(idx e.1).val]'(idx e.1).isLt).key = k
      subst same
      exact key)
    have apart := inSlotFull_disjoint_of_ne c ms sg ix pid bounds (idx e.1).isLt hj other (b.hNonDup _ (full e.1))
      nodup (x := x) (by
      change (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat ≤ x.toNat ∧ x.toNat <
        (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat +
          (88 + (c.acctOrEmpty (ms[j]'hj).key).data.size + ABI.maxPermittedDataIncrease.toNat)
      rw [key, room']
      omega)
    change ¬ ((b.slotPtr (idx e.1).val).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr (idx e.1).val).toNat +
      (88 + (b.acct (idx e.1)).data.size + ABI.maxPermittedDataIncrease.toNat)) at apart
    rw [room'] at apart
    omega

/-- `slot_kept` from the tables of the call, wherever they were written: the accounts are named by their position in
the transaction, and `w` is the state in which the tables were written. -/
theorem slot_kept_of_tables {b : TxSlotBundle c ms sg ix pid ms.length} {entries : List (Fin ms.length × Bool × Bool)}
    {call : CpiCallArgs} {program : AccountView} {data : ByteSlice} {w u post : SvmState} {dirty : List (Fin ms.length)}
    (wire : CpiInvokeSpec w u call program data
      (entries.map fun e => (b.slotPtr e.1.val, if e.2.1 then 1 else 0, if e.2.2 then 1 else 0))
      (entries.map fun e => b.slotPtr e.1.val))
    (signed : SignedCpiCallSpec call u post) (full : ∀ e ∈ entries, b.nonDup e.1 = true)
    (same : MemStackOr b.sPre w (dirtyData b dirty)) (low : w.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (infosLow : call.infosPtr.toNat + 56 * entries.length ≤ STACK_MEM_HI.toNat)
    {k : Pubkey} (free : ∀ e ∈ entries, e.2.1 = true → b.key e.1 ≠ k) {j : Nat} (hj : j < ms.length)
    (key : (ms[j]'hj).key = k)
    (nodup : ((txAccSpecs c ms sg)[j]'(txAccSpecs_length c ms sg ▸ hj)).isDup = false)
    (bounds : AgaveTxBounds c ms sg ix)
    (x : Ptr) (lo : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat ≤ x.toNat)
    (hi : x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat + 88 + (c.acctOrEmpty k).data.size) :
    post.mem x = w.mem x := by
  have above : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have at_ (i : Fin ms.length) (nd : b.nonDup i = true) : ACC_MEM_LO.toNat ≤ (b.slotPtr i.val).toNat ∧
      (b.slotPtr i.val).toNat + 88 + (b.acct i).data.size + 10240 < 2 ^ 64 := by
    have info := b.slot_info nd
    exact ⟨info.1, by
      have := info.2.1
      have room : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      omega⟩
  have len (i : Fin ms.length) (nd : b.nonDup i = true) :
      (w.readU64 (b.slotPtr i.val + ABI.accDataLenOffset)).toNat = (b.acct i).data.size := by
    rw [(b.slot_hdr_info_of_unchanged nd (b.hdr_unchanged_of_inDirtyDataSlots same nd)).2.2.1,
      UInt64.toNat_ofNat', Nat.mod_eq_of_lt]
    have := at_ i nd
    omega
  have named (i : Fin ms.length) (nd : b.nonDup i = true) : accKey w (b.slotPtr i.val) = b.key i :=
    (b.slot_hdr_info_of_unchanged nd (b.hdr_unchanged_of_inDirtyDataSlots same nd)).1
  have room : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  have mine : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat :=
    (serializeTx_slot_info c ms sg ix pid bounds hj nodup).1
  refine (CallRecord.unwritten wire signed ?_ (Or.inr ?_) ?_).trans (wire.above x (by omega))
  · intro a member
    obtain ⟨e, listed, rfl⟩ := List.mem_map.mp member
    have nd := full e listed
    rw [len e.1 nd, room]
    exact (at_ e.1 nd).2
  · rw [List.length_map]
    omega
  · intro a member q allows
    obtain ⟨e, listed, rfl⟩ := List.mem_map.mp member
    have nd := full e listed
    rw [len e.1 nd]
    have keys (e' : Fin ms.length × Bool × Bool) (member' : e' ∈ entries) :
        readPubkey u (AccountView.keyPtr (b.slotPtr e'.1.val)) = b.key e'.1 := by
      have nd' := full e' member'
      have here := at_ e'.1 nd'
      have at8 : (AccountView.keyPtr (b.slotPtr e'.1.val)).toNat = (b.slotPtr e'.1.val).toNat + 8 :=
        keyPtr_toNat_of_lt (by omega)
      have kept : memEqRange u.mem w.mem (AccountView.keyPtr (b.slotPtr e'.1.val)) 32 := fun y hy => by
        have := hy.1
        exact wire.above y (by omega)
      exact (readPubkey_eq_of_memEqRange (by omega) kept).trans (named e'.1 nd')
    unfold cpiMetaAllowsWrite at allows
    split at allows
    · cases allows
    obtain ⟨m, listedMeta, both⟩ := List.any_eq_true.mp allows
    obtain ⟨writable, equal⟩ := Bool.and_eq_true_iff.mp both
    have byMeta : ∀ es : List (Fin ms.length × Bool × Bool), m ∈ expectedCpiMetasList
          (es.map fun e => (b.slotPtr e.1.val, if e.2.1 then 1 else 0, if e.2.2 then 1 else 0)) →
        ∃ e' ∈ es, m = expectedCpiMeta (b.slotPtr e'.1.val) (if e'.2.1 then 1 else 0) (if e'.2.2 then 1 else 0) := by
      intro es
      induction es with
      | nil => exact fun none => nomatch none
      | cons head tail ih =>
        intro found
        rcases List.mem_cons.mp found with first | later
        · exact ⟨head, List.mem_cons_self, first⟩
        · obtain ⟨e', member', is⟩ := ih later
          exact ⟨e', List.mem_cons_of_mem _ member', is⟩
    obtain ⟨e', member', rfl⟩ := byMeta _ (wire.metas ▸ listedMeta)
    have flag : e'.2.1 = true := by
      cases flag : e'.2.1 with
      | true => rfl
      | false =>
        rw [flag] at writable
        cases writable
    have alias : b.key e'.1 = b.key e.1 :=
      (keys e' member').symm.trans (((memEq32_iff_readPubkey u _ _).mp equal).symm.trans (keys e listed))
    have other : e.1.val ≠ j := fun eq => free e' member' flag (by
      refine alias.trans ?_
      change (ms[e.1.val]'e.1.isLt).key = k
      subst eq
      exact key)
    have room' : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have apart := inSlotFull_disjoint_of_ne c ms sg ix pid bounds e.1.isLt hj other (b.hNonDup _ nd)
      nodup (x := x) (by
      change (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat ≤ x.toNat ∧ x.toNat <
        (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat +
          (88 + (c.acctOrEmpty (ms[j]'hj).key).data.size + ABI.maxPermittedDataIncrease.toNat)
      rw [key, room']
      omega)
    change ¬ ((b.slotPtr e.1.val).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr e.1.val).toNat +
      (88 + (b.acct e.1).data.size + ABI.maxPermittedDataIncrease.toNat)) at apart
    rw [room'] at apart
    rw [room]
    omega

/-- Two final states that hold the same bytes in the slot of `k` commit the same account there. -/
theorem commitIx_agree {s t : SvmState} {k : Pubkey} (bounds : AgaveTxBounds c ms sg ix)
    (same : ∀ j (hj : j < ms.length), (ms[j]'hj).key = k →
      ((txAccSpecs c ms sg)[j]'(txAccSpecs_length c ms sg ▸ hj)).isDup = false → ∀ x : Ptr,
      (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat ≤ x.toNat →
      x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat + 88 + (c.acctOrEmpty k).data.size →
      s.mem x = t.mem x)
    (len : ∀ j (hj : j < ms.length), (ms[j]'hj).key = k →
      ((txAccSpecs c ms sg)[j]'(txAccSpecs_length c ms sg ▸ hj)).isDup = false →
      t.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accDataLenOffset) =
        UInt64.ofNat (c.acctOrEmpty k).data.size) :
    (commitIx c ms sg s).accts k = (commitIx c ms sg t).accts k := by
  cases writable : metaIsWritable ms k with
  | false =>
    have kept (u : SvmState) : (commitIx c ms sg u).accts k = c.accts k := by
      rcases commitIx_accts_cases c ms sg u k with same | ⟨_, _, _, w, _⟩
      · exact same
      · rw [writable] at w
        cases w
    rw [kept, kept]
  | true =>
    obtain ⟨j, hj, key, nodup, _⟩ := commitTx_writable_slot c ms sg t writable
    refine (commitIx_slot s k writable (readChainAcctFromSlot t k (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j)
      (c.acctOrEmpty k).executable) fun i hi ikey inodup => ?_).trans
      (commitIx_slot t k writable _ fun i hi ikey inodup => ?_).symm
    all_goals
      have one : i = j := Classical.byContradiction fun ne =>
        absurd (ikey.trans key.symm) (txAccSpecs_nonDup_key_ne c ms sg hi hj ne inodup nodup)
      subst one
    · have info := serializeTx_slot_info c ms sg ix Pubkey.zero bounds hj nodup
      have small : (c.acctOrEmpty k).data.size < 2 ^ 64 := by
        have := info.2.1
        rw [key] at this
        omega
      have size : (t.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) i + ABI.accDataLenOffset)).toNat =
          (c.acctOrEmpty k).data.size := by
        rw [len i hj key nodup, UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]
      refine HandlerCpiWriteback.readChainAcctFromSlot_eq_of_mem ?_ fun x lo hi' => ?_
      · rw [size]
        have := info.2.1
        rw [key] at this
        omega
      · rw [size] at hi'
        exact same i hj key nodup x lo hi'
    · rfl

private theorem writeWords_caller (p : Ptr) (fs : Contract.Words) (s : SvmState) :
    (Contract.writeWords p s fs).callerProgramId = s.callerProgramId ∧
    (Contract.writeWords p s fs).callerSlotPrivileges = s.callerSlotPrivileges := by
  induction fs generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons f rest ih => exact ih (s.writeU64 (p + f.1) f.2)

end LeanSVM.Verify
