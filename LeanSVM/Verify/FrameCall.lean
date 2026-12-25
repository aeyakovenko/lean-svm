import LeanSVM.Verify.AskHandlerAccounts
import LeanSVM.Verify.EndAcceptedHandler
import LeanSVM.Verify.CallLength

/-!
# A call whose data lies in the caller's stack frame (`lean-svm#188`)

A handler that builds the data of a call piece by piece keeps it in its own frame and passes the address: `frameCall`.
`ran` says what such a call did if it returned, `runs` that it returns if the called program accepts it, and
`answer_read` that a query then reads the accounts of the chain that the call left. `taken` puts them together. The
program does not sign the call, and wrote nothing but its stack before it (`Ready`).
-/
set_option autoImplicit false

namespace LeanSVM.Verify.FrameCall

open LeanSVM LeanSVM.Verify ConstructiveChainAuto HandlerContract TxForward TxCommitFrame
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslStageRunKit LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.AskHandler (Outside Touched kept_by_call kept_of_unchanged)

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {n : Nat}

/-- The passed accounts with their flags: writable or not, never a signer. -/
def flags (accounts : List (Fin n × Bool)) : List (Fin n × Bool × Bool) := accounts.map fun a => (a.1, a.2, false)

/-- An unsigned call whose data already lies in the caller's stack frame: `len` bytes at `data`. -/
@[inline] def frameCall (reserve : UInt64) (program : Fin n) (accounts : List (Fin n × Bool)) (p : Query.Cursor (Fin n))
    (data len : UInt64) : SolanaM Unit :=
  CpiInvokeAuto.invokeSigned reserve (p.slot program) ⟨data, len⟩ (toMetaEntries p (flags accounts))
    (toAccountViews p (flags accounts)) 0 0

/-- The state in which the call is made. `inputs` is a condition on the handler: it has written no account before the
call, only its stack. The data lies above the stack pointer, and the tables of the call have room below it. -/
structure Ready (bounds : AgaveTxBounds c ms sg ix) (pid : Pubkey) (reserve data len : UInt64) (s : SvmState) :
    Prop where
  inputs : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat →
    s.mem x = (canonical (ix := ix) (sg := sg) bounds pid).sPre.mem x
  rights : s.callerSlotPrivileges = (canonical (ix := ix) (sg := sg) bounds pid).sPre.callerSlotPrivileges
  lens : s.callerSlotOrigDataLens = (canonical (ix := ix) (sg := sg) bounds pid).sPre.callerSlotOrigDataLens
  room : STACK_MEM_LO.toNat + reserve.toNat ≤ s.stackSp.toNat
  above : s.stackSp.toNat ≤ data.toNat
  top : data.toNat + len.toNat ≤ STACK_MEM_HI.toNat
  /-- Slot, unix time and rent are the chain's. -/
  clock : s.sysvars = c.sysvars

variable {pid : Pubkey} {reserve data len : UInt64} {program : Fin n} {accounts : List (Fin n × Bool)}

/-- The chain before the call is the one the instruction started on. -/
theorem Ready.chain {bounds : AgaveTxBounds c ms sg ix} {s : SvmState} (ready : Ready bounds pid reserve data len s) :
    Wrote c (commitIx c ms sg s) pid [] := by
  have frame : MemStackOr (canonical (ix := ix) (sg := sg) bounds pid).sPre s (fun _ => False) :=
    fun x out => ready.inputs x (Nat.le_of_not_lt fun small => out (Or.inl small))
  have none_ : ∀ i : Fin 0, False := fun i => absurd i.isLt (Nat.not_lt_zero _)
  have bytes := encode_wordsN (s := ⟨pid, ms, sg⟩) (b := canonical (ix := ix) (sg := sg) bounds pid) (k := 0)
    (idx := fun i => (none_ i).elim) (fs := fun i => (none_ i).elim) (w := s) (post := s)
    (fun i => (none_ i).elim) (fun i => (none_ i).elim) (fun i => (none_ i).elim) frame rfl
  exact Wrote.of_many (k := 0) (ks := fun i => (none_ i).elim) (fs := fun i => (none_ i).elim)
    (fun i => (none_ i).elim) (fun i => (none_ i).elim) (fun i => (none_ i).elim)
    (fun q => commitIx_of_encodes bytes q) rfl rfl

private def raw : List UInt8 → IxBytes
  | [] => .nil
  | v :: rest => .u8 v (raw rest)

private theorem raw_bytes : ∀ l : List UInt8, (raw l).toBytes = l
  | [] => rfl
  | v :: rest => congrArg (v :: ·) (raw_bytes rest)

/-- The call shows every owner and length as at the start, and Solana has them as the memory holds them afterwards.
`post` may differ from the state right after the call on the stack. -/
theorem synced (bounds : AgaveTxBounds c ms sg ix) (count : n ≤ ms.length)
    (unique : ((ms.take n).map TxAccMeta.key).Nodup)
    (aligned : ((reserve + 7) &&& 0xfffffffffffffff8) = reserve)
    (sized : 40 + 72 * accounts.length ≤ reserve.toNat)
    {before after post : SvmState} (ready : Ready bounds pid reserve data len before) (none : before.cpiCalls = [])
    (called : frameCall reserve program accounts
      (trailingCursor (canonical (ix := ix) (sg := sg) bounds pid) (prefixIndex n count) n) data len before =
        .ok () after)
    (above : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → post.mem x = after.mem x)
    (calls : post.cpiCalls = after.cpiCalls) :
    Synced c ms sg post ∧ SlotsHeld (canonical bounds pid) post := by
  let b : TxSlotBundle c ms sg ix pid ms.length := canonical bounds pid
  have full : ∀ j : Fin n, b.nonDup (prefixIndex n count j) = true := fun j =>
    (⟨bounds, unique⟩ : StrictInput.Prefix n c ms sg ix pid).full _ j.isLt
  have memory : MemStackOr b.sPre before (dirtyData b []) :=
    fun y out => ready.inputs y (Nat.le_of_not_lt fun under => out (Or.inl under))
  have counted : (flags accounts).length = accounts.length := List.length_map _
  have stack : MathSpecs.StackRoom before reserve.toNat := by
    have := ready.above
    have := ready.top
    have := ready.room
    exact ⟨by omega, by omega⟩
  have made := Synced.of_invokeSigned (b := b) (Synced.of_data_writes memory none) (SlotsHeld.of_data_writes memory)
    (fun a member => by
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp member
      exact ⟨prefixIndex n count e.1, PassedCall.every_full (full e.1), rfl⟩)
    ready.lens aligned (by
      simp only [toMetaEntries, toAccountViews, List.length_map, counted]
      omega)
    stack called
  refine made.1.frame made.2 calls fun J nd x lo _ _ => above x ?_
  have slot := ((PassedCall.every b).slot_info nd).1
  change ACC_MEM_LO.toNat ≤ (b.slotPtr J.val).toNat at slot
  change (b.slotPtr J.val).toNat ≤ x.toNat at lo
  have below : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  exact Nat.le_trans below (Nat.le_trans slot lo)

/-- What the call did, if it returned. -/
theorem ran (bounds : AgaveTxBounds c ms sg ix) (count : n ≤ ms.length)
    (unique : ((ms.take n).map TxAccMeta.key).Nodup)
    (aligned : ((reserve + 7) &&& 0xfffffffffffffff8) = reserve)
    (sized : 40 + 72 * accounts.length ≤ reserve.toNat)
    {before after : SvmState} (ready : Ready bounds pid reserve data len before)
    (called : frameCall reserve program accounts
      (trailingCursor (canonical (ix := ix) (sg := sg) bounds pid) (prefixIndex n count) n) data len before =
        .ok () after) :
    let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
    let bytes := memReadBytes before.mem data len.toNat
    let passed := accounts.map fun a => (x.key a.1, a.2, false)
    -- the chain it left
    AfterCall before.cpiHandler (x.key program) bytes passed c (commitIx c ms sg after) ∧
    (∀ key a, c.accts key = some a → (∀ signer, (key, true, signer) ∉ passed) →
      (commitIx c ms sg after).accts key = some a) ∧
    (∃ made : CpiCall, after.cpiCalls = before.cpiCalls ++ [made] ∧ made.Is (x.key program) passed bytes) ∧
    (∀ a ∈ accounts, a.2 = true → metaIsWritable ms (x.key a.1) = true ∧ (x.acct a.1).executable = false) ∧
    -- the memory it left: queries can read the accounts, and all the rest is as before, the frame included
    KeptAfterCall bounds pid n after ∧
    (∀ y : Ptr, before.stackSp.toNat ≤ y.toNat →
      (∀ a ∈ accounts, a.2 = true → Outside bounds pid (prefixIndex n count a.1) y) → after.mem y = before.mem y) ∧
    before.stackSp.toNat - reserve.toNat ≤ after.stackSp.toNat ∧ after.stackSp.toNat ≤ before.stackSp.toNat := by
  intro x bytes passed
  let b : TxSlotBundle c ms sg ix pid ms.length := canonical bounds pid
  let idx := prefixIndex n count
  let p := trailingCursor b idx n
  have full : ∀ j : Fin n, b.nonDup (idx j) = true := fun j =>
    (⟨bounds, unique⟩ : StrictInput.Prefix n c ms sg ix pid).full _ j.isLt
  have hi : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have low := ready.above
  have top := ready.top
  have space := ready.room
  have small : ∀ i, ACC_MEM_LO.toNat ≤ (p.slot i).toNat ∧ (p.slot i).toNat + 88 < 2 ^ 64 := fun i => by
    have info := b.slot_info (full i)
    refine ⟨info.1, ?_⟩
    have := info.2.1
    change (b.slotPtr (idx i).val).toNat + 88 < 2 ^ 64
    omega
  have memory : MemStackOr b.sPre before (dirtyData b []) :=
    fun y out => ready.inputs y (Nat.le_of_not_lt fun under => out (Or.inl under))
  have room : MathSpecs.StackRoom before reserve.toNat := ⟨by omega, by omega⟩
  have counted : (flags accounts).length = accounts.length := List.length_map _
  have fit : 40 + 16 * (toMetaEntries p (flags accounts)).length + 56 * (toAccountViews p (flags accounts)).length ≤
      reserve.toNat := by
    simp only [toMetaEntries, toAccountViews, List.length_map, counted]
    omega
  obtain ⟨u, marshalled, wire, signed, frame⟩ := CpiInvokeAuto.invokeSigned_spec aligned fit room (fun a member => by
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp member
    have := small e.1
    exact ⟨this.1, Nat.le_of_lt this.2⟩) called
  have sent : memReadBytes u.mem data len.toNat = bytes := by
    have limit : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    refine memReadBytes_congr_ext (by omega) fun k inside => wire.above _ ?_
    rw [add_ofNat_toNat_ext (by omega)]
    omega
  have accounts_ : ((flags accounts).map fun e => (x.key e.1, e.2)) = passed := by
    simp only [flags, List.map_map]
    rfl
  obtain ⟨mem', shown, accepted, answered, -⟩ := Handler.answered_of_tables (program := x.key program) bounds idx
    (fun _ _ => DslPdaExt.prefixIndex_injective) n full (es := flags accounts) (prog := program) (dirty := [])
    (fun _ none_ => nomatch none_) rfl memory ready.lens (fun _ _ => rfl) room.2 ready.rights ready.lens
    ready.clock wire signed
    sent
  rw [accounts_] at shown answered
  rw [wire.handler] at accepted
  let entries : List (Fin ms.length × Bool × Bool) := (flags accounts).map fun e => (idx e.1, e.2)
  have views : toAccountViews p (flags accounts) = entries.map fun e => b.slotPtr e.1.val := by
    unfold toAccountViews
    rw [List.map_map]
    rfl
  have metas : toMetaEntries p (flags accounts) =
      entries.map fun e => (b.slotPtr e.1.val, if e.2.1 then 1 else 0, if e.2.2 then 1 else 0) := by
    unfold toMetaEntries
    rw [List.map_map]
    rfl
  have infosEnd := CpiInvokeAuto.callArgs_infos_below (s := before) (groups := 0) (count := 0) fit room
  have quiet : CallRecord.KeepsCalls (CpiInvokeAuto.marshal (CpiInvokeAuto.callArgs (before.stackSp - reserve)
      (toMetaEntries p (flags accounts)) (toAccountViews p (flags accounts)) 0 0) (p.slot program) ⟨data, len⟩
      (toMetaEntries p (flags accounts)) (toAccountViews p (flags accounts))) :=
    (CallRecord.keeps_writeInfosList _ _).bind fun _ => (CallRecord.keeps_writeMetasList _ _).bind fun _ =>
      CallRecord.keeps_writeInstruction _ _ _ _ _ _
  have calls := quiet _ _ _ marshalled
  obtain ⟨made, recorded, is, -⟩ := CallRecord.recorded_of_step wire signed.run sent (by
      have := small program
      have at8 : (AccountView.keyPtr (p.slot program)).toNat = (p.slot program).toNat + 8 :=
        keyPtr_toNat_of_lt (by omega)
      change before.stackSp.toNat ≤ (AccountView.keyPtr (p.slot program)).toNat ∧
        (AccountView.keyPtr (p.slot program)).toNat + 32 ≤ 2 ^ 64
      omega) (fun e member => by
      obtain ⟨d, -, rfl⟩ := List.mem_map.mp member
      have := small d.1
      change before.stackSp.toNat ≤ (p.slot d.1).toNat ∧ (p.slot d.1).toNat + 40 ≤ 2 ^ 64
      omega)
  have named : ∀ i, accKey before (p.slot i) = x.key i := fun i =>
    (b.slot_hdr_info_of_unchanged (full i) (b.hdr_unchanged_of_inDirtyDataSlots memory (full i))).1
  rw [views, metas] at wire signed infosEnd
  have entriesFull : ∀ e ∈ entries, b.nonDup e.1 = true := fun e member => by
    obtain ⟨d, -, rfl⟩ := List.mem_map.mp member
    exact full d.1
  have listed : ∀ e ∈ entries, e.2.1 = true → ∃ a ∈ accounts, a.2 = true ∧ e.1 = idx a.1 := fun e member yes => by
    obtain ⟨d, inFlags, rfl⟩ := List.mem_map.mp member
    obtain ⟨a, inList, rfl⟩ := List.mem_map.mp inFlags
    exact ⟨a, inList, yes, rfl⟩
  have member_ : ∀ a ∈ accounts, (idx a.1, a.2, false) ∈ entries := fun a inList =>
    List.mem_map.mpr ⟨(a.1, a.2, false), List.mem_map.mpr ⟨a, inList, rfl⟩, rfl⟩
  have below : (CpiInvokeAuto.callArgs (before.stackSp - reserve)
      (entries.map fun e => (b.slotPtr e.1.val, if e.2.1 then 1 else 0, if e.2.2 then 1 else 0))
      (entries.map fun e => b.slotPtr e.1.val) 0 0).infosPtr.toNat + 56 * entries.length ≤ before.stackSp.toNat := by
    rwa [List.length_map] at infosEnd
  have same : ∀ y : Ptr, before.stackSp.toNat ≤ y.toNat →
      (∀ a ∈ accounts, a.2 = true → Outside bounds pid (idx a.1) y) → after.mem y = before.mem y :=
    fun y far outside => kept_by_call (may := fun i => ∃ a ∈ accounts, a.2 = true ∧ i = idx a.1) bounds entriesFull
      (fun e member yes _ => listed e member yes) memory room.2 ready.rights wire signed y far
      (Nat.le_trans below far) fun i ⟨a, inList, yes, eq⟩ => eq ▸ outside a inList yes
  have plain : ∀ a ∈ accounts, a.2 = true →
      metaIsWritable ms (x.key a.1) = true ∧ (x.acct a.1).executable = false := fun a inList yes => by
    have some_ : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) a.1.isLt
    exact CallPassedWritable.writable_plain (dirty := []) wire signed entriesFull (Nat.lt_of_lt_of_le some_ count)
      ((⟨bounds, unique⟩ : StrictInput.Prefix n c ms sg ix pid).full _ some_) memory room.2 ready.rights ready.lens
      (member_ a inList) yes
  have untouched : ∀ key, (∀ signer, (key, true, signer) ∉ passed) →
      (commitIx c ms sg after).accts key = (commitIx c ms sg before).accts key := by
    intro key free
    refine commitIx_agree bounds (fun j hj keyJ nodup y lo hi_ => ?_) (fun j hj keyJ nodup => ?_)
    · refine slot_kept_of_tables (b := b) wire signed entriesFull memory room.2
        (Nat.le_trans below room.2) (k := key) (fun e member yes is_ => ?_) hj keyJ nodup bounds y lo hi_
      obtain ⟨a, inList, yes, eq⟩ := listed e member yes
      refine free false (List.mem_map.mpr ⟨a, inList, ?_⟩)
      rw [← is_, eq, yes]
      rfl
    · exact (len_after_writes b memory hj nodup).trans (by rw [keyJ])
  refine ⟨?_, fun key a get free => (untouched key free).trans (ready.chain.kept key a get fun none_ => nomatch none_),
    ⟨made, recorded.trans (congrArg (· ++ [made]) calls), ?_⟩, plain, ?_, same, frame.stack.1, frame.stack.2⟩
  · exact AfterCall.of_same (fun key => ready.chain.others key (fun none_ => nomatch none_)) ready.chain.sysvars.symm
      ⟨u.mem, _, mem', shown, accepted, fun key free => congrArg (fun a => match a with
        | some a => a
        | none => { key, owner := Pubkey.zero, lamports := 0, data := ByteArray.empty }) (untouched key free), answered⟩
  · have key_ : (accKey before (p.slot program)) = x.key program := named program
    have list_ : ((toMetaEntries p (flags accounts)).map fun e => (accKey before e.1, e.2.1 != 0, e.2.2 != 0)) =
        passed := by
      simp only [toMetaEntries, flags, List.map_map]
      refine List.map_congr_left fun a _ => ?_
      obtain ⟨i, w⟩ := a
      refine Prod.ext (named i) ?_
      cases w
      all_goals rfl
    rw [key_, list_] at is
    exact is
  · refine kept_of_unchanged bounds fun y high outside => (same y (by omega) fun a inList yes => ?_).trans
      (ready.inputs y (by omega))
    exact outside _ ⟨full a.1, a.1.isLt, (plain a inList yes).1⟩

/-- The whole record of an account that was not passed writable is as before the call. `i` may be any account of the
instruction, also one after the first `n`. `same` is what `ran` says of the memory. -/
theorem record_kept (bounds : AgaveTxBounds c ms sg ix) (count : n ≤ ms.length)
    (unique : ((ms.take n).map TxAccMeta.key).Nodup) {before after : SvmState}
    (ready : Ready bounds pid reserve data len before)
    (same : ∀ y : Ptr, before.stackSp.toNat ≤ y.toNat →
      (∀ a ∈ accounts, a.2 = true → Outside bounds pid (prefixIndex n count a.1) y) → after.mem y = before.mem y)
    {i : Fin ms.length} (full : (canonical (ix := ix) (sg := sg) bounds pid).nonDup i = true)
    (other : ∀ a ∈ accounts, a.2 = true → prefixIndex n count a.1 ≠ i) (y : Ptr)
    (lo : ((canonical (ix := ix) (sg := sg) bounds pid).slotPtr i.val).toNat ≤ y.toNat)
    (hi : y.toNat < ((canonical (ix := ix) (sg := sg) bounds pid).slotPtr i.val).toNat + 88 +
      ((canonical (ix := ix) (sg := sg) bounds pid).acct i).data.size + 10240) : after.mem y = before.mem y := by
  let b : TxSlotBundle c ms sg ix pid ms.length := canonical bounds pid
  have above : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have low := ready.above
  have top := ready.top
  have here : ACC_MEM_LO.toNat ≤ (b.slotPtr i.val).toNat := (b.slot_info full).1
  change (b.slotPtr i.val).toNat ≤ y.toNat at lo
  change y.toNat < (b.slotPtr i.val).toNat + 88 + (b.acct i).data.size + 10240 at hi
  refine same y (by omega) fun a inList yes => ?_
  have nd : b.nonDup (prefixIndex n count a.1) = true :=
    (⟨bounds, unique⟩ : StrictInput.Prefix n c ms sg ix pid).full _ a.1.isLt
  have apart := inSlotFull_disjoint_of_ne c ms sg ix pid bounds (prefixIndex n count a.1).isLt i.isLt
    (fun eq => other a inList yes (Fin.ext eq)) (b.hNonDup _ nd) (b.hNonDup _ full) (x := y)
    (by
      change (b.slotPtr i.val).toNat ≤ y.toNat ∧
        y.toNat < (b.slotPtr i.val).toNat + (88 + (b.acct i).data.size + 10240)
      omega)
  change ¬ ((b.slotPtr (prefixIndex n count a.1).val).toNat ≤ y.toNat ∧
    y.toNat < (b.slotPtr (prefixIndex n count a.1).val).toNat +
      (88 + (b.acct (prefixIndex n count a.1)).data.size + 10240)) at apart
  change y.toNat < (b.slotPtr (prefixIndex n count a.1).val).toNat + 40 ∨
    (b.slotPtr (prefixIndex n count a.1).val).toNat + 88 + (b.acct (prefixIndex n count a.1)).data.size + 10240 ≤
      y.toNat
  omega

/-- The call makes no account of the called program more than 10240 bytes longer. -/
theorem grown (bounds : AgaveTxBounds c ms sg ix) (count : n ≤ ms.length)
    (unique : ((ms.take n).map TxAccMeta.key).Nodup)
    (aligned : ((reserve + 7) &&& 0xfffffffffffffff8) = reserve)
    (sized : 40 + 72 * accounts.length ≤ reserve.toNat)
    {before after : SvmState} (ready : Ready bounds pid reserve data len before)
    (called : frameCall reserve program accounts
      (trailingCursor (canonical (ix := ix) (sg := sg) bounds pid) (prefixIndex n count) n) data len before =
        .ok () after) {i : Fin ms.length} (full : (canonical (ix := ix) (sg := sg) bounds pid).nonDup i = true)
    (owned : ((canonical (ix := ix) (sg := sg) bounds pid).acct i).owner =
      (trailingInputs c ms sg ix pid (prefixIndex n count) n).key program) :
    (after.readU64 ((canonical (ix := ix) (sg := sg) bounds pid).slotPtr i.val + ABI.accDataLenOffset)).toNat ≤
      ((canonical (ix := ix) (sg := sg) bounds pid).acct i).data.size + 10240 := by
  let b : TxSlotBundle c ms sg ix pid ms.length := canonical bounds pid
  let p := trailingCursor b (prefixIndex n count) n
  have first : ∀ j : Fin n, b.nonDup (prefixIndex n count j) = true := fun j =>
    (⟨bounds, unique⟩ : StrictInput.Prefix n c ms sg ix pid).full _ j.isLt
  have low := ready.above
  have top := ready.top
  have space := ready.room
  have memory : MemStackOr b.sPre before (dirtyData b []) :=
    fun y out => ready.inputs y (Nat.le_of_not_lt fun under => out (Or.inl under))
  have fit : 40 + 16 * (toMetaEntries p (flags accounts)).length + 56 * (toAccountViews p (flags accounts)).length ≤
      reserve.toNat := by
    simp only [toMetaEntries, toAccountViews, flags, List.length_map]
    omega
  obtain ⟨u, marshalled, wire, signed, -⟩ := CpiInvokeAuto.invokeSigned_spec aligned fit ⟨by omega, by omega⟩
    (fun a member => by
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp member
      have info := b.slot_info (first e.1)
      refine ⟨info.1, ?_⟩
      have := info.2.1
      change (b.slotPtr (prefixIndex n count e.1).val).toNat + 88 ≤ 2 ^ 64
      omega) called
  have header : ∀ j : Fin ms.length, b.nonDup j = true →
      accKey u (b.slotPtr j.val) = b.key j ∧ accOwner u (b.slotPtr j.val) = (b.acct j).owner := fun j nd => by
    have all := b.slot_hdr_info_of_unchanged (s := u) nd fun y inside => by
      have here := (b.slot_info nd).1
      have above : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      have := inside.1
      exact ((wire.above y (by omega)).trans (ready.inputs y (by omega))).symm
    exact ⟨all.1, all.2.1⟩
  refine CallLength.length_after b memory (fun _ _ => rfl) (by omega) wire (fun a member => ?_) signed i full ?_
  · obtain ⟨e, -, rfl⟩ := List.mem_map.mp member
    exact ⟨_, first e.1, rfl⟩
  · refine (memEq32_iff_memReadPubkey ..).mpr ?_
    rw [wire.programPtr]
    exact (header i full).2.trans (owned.trans (header _ (first program)).1.symm)

/-- `grown` for the chain that the call left. -/
theorem sizes (bounds : AgaveTxBounds c ms sg ix) (count : n ≤ ms.length)
    (unique : ((ms.take n).map TxAccMeta.key).Nodup)
    (aligned : ((reserve + 7) &&& 0xfffffffffffffff8) = reserve)
    (sized : 40 + 72 * accounts.length ≤ reserve.toNat)
    {before after : SvmState} (ready : Ready bounds pid reserve data len before)
    (called : frameCall reserve program accounts
      (trailingCursor (canonical (ix := ix) (sg := sg) bounds pid) (prefixIndex n count) n) data len before =
        .ok () after) (key : Pubkey)
    (owned : (c.acctOrEmpty key).owner = (trailingInputs c ms sg ix pid (prefixIndex n count) n).key program) :
    ((commitIx c ms sg after).acctOrEmpty key).data.size ≤ (c.acctOrEmpty key).data.size + 10240 := by
  let b : TxSlotBundle c ms sg ix pid ms.length := canonical bounds pid
  cases writes : metaIsWritable ms key with
  | false =>
    have same : (commitIx c ms sg after).accts key = c.accts key := by
      rcases commitIx_accts_cases c ms sg after key with same | ⟨_, _, _, w, _⟩
      · exact same
      · rw [writes] at w
        cases w
    unfold Chain.acctOrEmpty
    rw [same]
    exact Nat.le_add_right _ _
  | true =>
    obtain ⟨j, hj, keyJ, nodup, _⟩ := commitTx_writable_slot c ms sg after writes
    have nd : b.nonDup ⟨j, hj⟩ = true := by simp [b, canonical, nodup]
    have keyB : b.key ⟨j, hj⟩ = key := keyJ
    have acct : b.acct ⟨j, hj⟩ = c.acctOrEmpty key := congrArg c.acctOrEmpty keyB
    have small := grown bounds count unique aligned sized ready called nd ((congrArg (·.owner) acct).trans owned)
    have held := AskHandler.commit_record bounds after nd keyB writes
    have is : (commitIx c ms sg after).acctOrEmpty key =
        readChainAcctFromSlot after key (b.slotPtr j) (c.acctOrEmpty key).executable := by
      unfold Chain.acctOrEmpty at held ⊢
      rw [held]
    rw [is]
    change (readByteArray after _ _).size ≤ _
    rw [readByteArray_size, ← acct]
    exact small

/-- A called program that accepts the call makes it return. With `ran` this says what it left. -/
theorem runs (bounds : AgaveTxBounds c ms sg ix) (count : n ≤ ms.length)
    (unique : ((ms.take n).map TxAccMeta.key).Nodup)
    (aligned : ((reserve + 7) &&& 0xfffffffffffffff8) = reserve)
    (sized : 40 + 72 * accounts.length ≤ reserve.toNat) (apart : (accounts.map Prod.fst).Nodup)
    {before : SvmState} (ready : Ready bounds pid reserve data len before)
    (allocated : before.txDataAllocated = 0) (base : before.cpiBaselineMem = none) :
    let p := trailingCursor (canonical (ix := ix) (sg := sg) bounds pid) (prefixIndex n count) n
    let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
    (∀ a ∈ accounts, a.2 = true → x.writable a.1 = true ∧ (x.acct a.1).executable = false) →
    Accepts before.cpiHandler (x.key program) (memReadBytes before.mem data len.toNat)
      (accounts.map fun a => (x.key a.1, a.2, false)) c →
    ∃ after, frameCall reserve program accounts p data len before = .ok () after := by
  intro p x allowed accepts
  let b : TxSlotBundle c ms sg ix pid ms.length := canonical bounds pid
  let idx := prefixIndex n count
  let bytes := memReadBytes before.mem data len.toNat
  have full : ∀ j : Fin n, b.nonDup (idx j) = true := fun j =>
    (⟨bounds, unique⟩ : StrictInput.Prefix n c ms sg ix pid).full _ j.isLt
  have low := ready.above
  have top := ready.top
  have space := ready.room
  have memory : MemStackOr b.sPre before (dirtyData b []) :=
    fun y out => ready.inputs y (Nat.le_of_not_lt fun under => out (Or.inl under))
  have counted : (flags accounts).length = accounts.length := List.length_map _
  have length : (raw bytes).byteLen = len.toNat := by
    rw [← IxBytes.toBytes_length, raw_bytes]
    exact (congrArg List.length (Handler.bytes_ofFn ..)).trans List.length_ofFn
  have lenIs : (raw bytes).len = len := by
    rw [(raw bytes).lenEq]
    change UInt64.ofNat (raw bytes).byteLen = len
    rw [length, UInt64.ofNat_toNat]
  have accounts_ : ((flags accounts).map fun e => (x.key e.1, e.2)) =
      accounts.map fun a => (x.key a.1, a.2, false) := by
    simp only [flags, List.map_map]
    rfl
  have different : ∀ i j : Fin n, x.key i = x.key j → i = j := fun i j same =>
    DslPdaExt.prefixIndex_injective (hLen := count) (Fin.ext (Classical.byContradiction fun ne =>
      txAccSpecs_nonDup_key_ne c ms sg (idx i).isLt (idx j).isLt ne (by simpa [b, canonical] using full i)
        (by simpa [b, canonical] using full j) same))
  have keys : ((flags accounts).map fun e => x.key e.1).Nodup := by
    have is : ((flags accounts).map fun e => x.key e.1) = (accounts.map Prod.fst).map x.key := by
      simp only [flags, List.map_map]
      rfl
    rw [is]
    exact List.pairwise_map.mpr (apart.imp fun ne same => ne (different _ _ same))
  obtain ⟨after, run⟩ := Handler.invoke_tables (pid := pid) (program := x.key program) bounds idx n full
    (es := flags accounts) (prog := program) (data := raw bytes) (gap := 0) (dirty := []) (writes := []) aligned
    (by omega) (fun _ none_ => nomatch none_) rfl keys (fun e member yes => by
      obtain ⟨a, inList, rfl⟩ := List.mem_map.mp member
      exact allowed a inList yes)
    (fun c₁ wrote => by
      rw [accounts_, raw_bytes]
      exact accepts.of_same (fun key => wrote.others key fun none_ => nomatch none_) wrote.sysvars.symm)
    memory ready.chain ready.lens ready.clock rfl allocated base ready.rights ready.lens (fun _ _ => rfl)
      space (by omega)
    (buf := data) low (by omega) (by rw [length, raw_bytes]) (groups := 0) (count := 0) (fun u wire => rfl)
    (fun u _ _ e member yes => by
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp member
      cases yes)
  rw [lenIs] at run
  refine ⟨after, ?_⟩
  have same : (toMetaEntries p (flags accounts)).length = (flags accounts).length + 0 := List.length_map _
  rw [← same] at run
  exact run

/-- The answer is read from the accounts of the chain that the call left. Both directions. -/
theorem answer_read {γ : Type} {l : Nat} (bounds : AgaveTxBounds c ms sg ix) (count : n ≤ ms.length)
    (unique : ((ms.take n).map TxAccMeta.key).Nodup) (long : l ≤ ix.size)
    (specs : List (Fin n × AccountSpec (Fin n))) (err : UInt64) (q : Query (Fin n) l γ) {after t : SvmState}
    (kept : KeptAfterCall bounds pid n after)
    (bounded : (guardedRead specs err [] q).bounded
      (trailingInputs (commitIx c ms sg after) ms sg ix pid (prefixIndex n count) n)) (g : γ) :
    let y := trailingInputs (commitIx c ms sg after) ms sg ix pid (prefixIndex n count) n
    (guardedRead specs err [] q).run
        (trailingCursor (canonical (ix := ix) (sg := sg) bounds pid) (prefixIndex n count) n) after = .ok g t ↔
      t = after ∧ (∀ e ∈ specs, e.2.Sat y e.1) ∧ q.eval y = .ok g := by
  intro y
  have full : ∀ j : Fin n, (canonical (ix := ix) (sg := sg) bounds pid).nonDup (prefixIndex n count j) = true :=
    fun j => (⟨bounds, unique⟩ : StrictInput.Prefix n c ms sg ix pid).full _ j.isLt
  rw [(guardedRead specs err [] q).valid (decode_after_call bounds kept (prefixIndex n count) full long count)
    bounded]
  change Query.result after ((guardedRead specs err [] q).eval y) = .ok g t ↔ _
  have means := guardedRead_eval_ok_iff specs err [] q y g
  cases read : (guardedRead specs err [] q).eval y with
  | error e => exact ⟨fun bad => (nomatch bad), fun met => by
      cases read.symm.trans (means.mpr ⟨met.2.1, fun _ none_ => (List.not_mem_nil none_).elim, met.2.2⟩)⟩
  | ok g' =>
    constructor
    · intro same
      cases same
      obtain ⟨sat, -, good⟩ := means.mp read
      exact ⟨rfl, sat, good⟩
    · rintro ⟨rfl, sat, good⟩
      cases read.symm.trans (means.mpr ⟨sat, fun _ none_ => (List.not_mem_nil none_).elim, good⟩)
      rfl

/-- A good answer is taken: if the called program accepts the call, and the answer can be read on every chain it can
leave, then the call and the reading of the answer succeed. -/
theorem taken {γ : Type} {l : Nat} (bounds : AgaveTxBounds c ms sg ix) (count : n ≤ ms.length)
    (unique : ((ms.take n).map TxAccMeta.key).Nodup) (long : l ≤ ix.size)
    (aligned : ((reserve + 7) &&& 0xfffffffffffffff8) = reserve)
    (sized : 40 + 72 * accounts.length ≤ reserve.toNat) (apart : (accounts.map Prod.fst).Nodup)
    (specs : List (Fin n × AccountSpec (Fin n))) (err : UInt64) (q : Query (Fin n) l γ)
    (bounded : ∀ y : Query.Inputs (Fin n), l ≤ y.ix.size → (guardedRead specs err [] q).bounded y)
    {before : SvmState} (ready : Ready bounds pid reserve data len before)
    (allocated : before.txDataAllocated = 0) (base : before.cpiBaselineMem = none) :
    let p := trailingCursor (canonical (ix := ix) (sg := sg) bounds pid) (prefixIndex n count) n
    let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
    let y := fun c₂ => trailingInputs c₂ ms sg ix pid (prefixIndex n count) n
    let bytes := memReadBytes before.mem data len.toNat
    let passed := accounts.map fun a => (x.key a.1, a.2, false)
    (∀ a ∈ accounts, a.2 = true → x.writable a.1 = true ∧ (x.acct a.1).executable = false) →
    Accepts before.cpiHandler (x.key program) bytes passed c →
    (∀ c₂, AfterCall before.cpiHandler (x.key program) bytes passed c c₂ →
      (∀ e ∈ specs, e.2.Sat (y c₂) e.1) ∧ ∃ g, q.eval (y c₂) = .ok g) →
    ∃ after g, frameCall reserve program accounts p data len before = .ok () after ∧
      (guardedRead specs err [] q).run p after = .ok g after ∧ q.eval (y (commitIx c ms sg after)) = .ok g := by
  intro p x y bytes passed allowed accepts good
  obtain ⟨after, called⟩ := runs bounds count unique aligned sized apart ready allocated base allowed accepts
  obtain ⟨left, -, -, -, kept, -⟩ := ran bounds count unique aligned sized ready called
  obtain ⟨sat, g, read⟩ := good _ left
  exact ⟨after, g, called,
    (answer_read bounds count unique long specs err q kept (bounded _ long) g).mpr ⟨rfl, sat, read⟩, read⟩

end LeanSVM.Verify.FrameCall

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.FrameCall."
