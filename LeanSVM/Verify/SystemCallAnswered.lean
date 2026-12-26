import LeanSVM.Verify.SystemCallAccepted
import LeanSVM.Verify.DslCreateRecordSlots

/-!
# LeanSVM.Verify.SystemCallAnswered

When the System program accepts `Allocate` and `Assign`, what it sees of the accounts passed to it, and that a call
for one account signed with seeds succeeds when the program accepts it (`one_signed`).
-/
set_option autoImplicit false

namespace LeanSVM.Verify.SystemCall

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.CpiCallerFrame LeanSVM.Verify.CpiCallerTransport LeanSVM.Verify.CallAccepted
open LeanSVM.Verify.SplTokenSpecs

/-! ### The System program -/

/-- `Allocate` succeeds for an unused account that signs, up to the limits of the runtime. -/
theorem allocate_accepted {mem : Ptr → UInt8} {inv : CpiInvocation} {acc : CpiAccountInfo}
    {rest : List CpiAccountInfo} {space : UInt64} (system : isSystemProgInv mem inv) (length : inv.dataLen = 12)
    (op : memReadU32 mem inv.dataPtr = 8) (amount : memReadU64 mem (inv.dataPtr + 4) = space)
    (resolved : resolveDefaultCpiInfos mem inv = some (acc :: rest)) (signer : cpiCalleeIsSigner mem inv 0 acc = true)
    (writable : cpiCalleeIsWritable mem inv 0 acc = true) (empty : acc.dataLen = 0)
    (owner : memIsZero32 mem acc.ownerPtr = true) (small : space ≤ MAX_PERMITTED_DATA_INCREASE)
    (room : inv.txDataAllocated.toNat + space.toNat ≤ MAX_TX_DATA_ALLOC.toNat) :
    defaultCpiHandler mem inv = (0, memZeroBytes (memWriteU64 (memWriteU64 mem (acc.infoPtr + 16) space)
      (acc.lamportsPtr + 8) space) acc.dataPtr space.toNat) := by
  have zero : ((memReadU64 mem inv.progKeyPtr ||| memReadU64 mem (inv.progKeyPtr + 8) |||
      memReadU64 mem (inv.progKeyPtr + 16) ||| memReadU64 mem (inv.progKeyPtr + 24)) == 0) = true := system
  have max : MAX_TX_DATA_ALLOC.toNat = 20971520 := rfl
  have sum := u64_add_toNat_noWrap (a := inv.txDataAllocated) (b := space) (by omega)
  have fits : ¬ inv.txDataAllocated + space < inv.txDataAllocated := fun h => by
    have := UInt64.lt_iff_toNat_lt.mp h
    omega
  have below : ¬ inv.txDataAllocated + space > MAX_TX_DATA_ALLOC := fun h => by
    have := UInt64.lt_iff_toNat_lt.mp h
    omega
  have small' : ¬ space > MAX_PERMITTED_DATA_INCREASE := UInt64.not_lt.mpr small
  unfold defaultCpiHandler
  simp only [zero, length, op, resolved, amount, signer, writable, empty, owner, small', fits, below,
    Bool.false_eq_true, ↓reduceIte, show ¬ ((12 : UInt64) < 4) by decide, show ¬ ((12 : UInt64) < 12) by decide,
    show ((8 : UInt32) == 2) = false by decide, beq_self_eq_true, Bool.not_true, bne_self_eq_false,
    decide_false, Bool.or_false]

/-- `Assign` succeeds for an account of the System program that signs and holds only zeros. If it already belongs to
the new owner, nothing changes. -/
theorem assign_accepted {mem : Ptr → UInt8} {inv : CpiInvocation} {acc : CpiAccountInfo}
    {rest : List CpiAccountInfo} (system : isSystemProgInv mem inv) (length : inv.dataLen = 36)
    (op : memReadU32 mem inv.dataPtr = 1) (resolved : resolveDefaultCpiInfos mem inv = some (acc :: rest))
    (signer : cpiCalleeIsSigner mem inv 0 acc = true) (writable : cpiCalleeIsWritable mem inv 0 acc = true)
    (owner : memIsZero32 mem acc.ownerPtr = true) (zeros : memAllZero mem acc.dataPtr acc.dataLen.toNat = true) :
    ∃ prop, defaultCpiHandler mem inv = (0, prop) ∧
      (prop = mem ∨ prop = memCopyBytes mem acc.ownerPtr (inv.dataPtr + 4) 32) := by
  have zero : ((memReadU64 mem inv.progKeyPtr ||| memReadU64 mem (inv.progKeyPtr + 8) |||
      memReadU64 mem (inv.progKeyPtr + 16) ||| memReadU64 mem (inv.progKeyPtr + 24)) == 0) = true := system
  unfold defaultCpiHandler
  simp only [zero, length, op, resolved, signer, writable, owner, zeros, Bool.false_eq_true,
    ↓reduceIte, show ¬ ((36 : UInt64) < 4) by decide, show ¬ ((36 : UInt64) < 36) by decide,
    show ((1 : UInt32) == 2) = false by decide, show ((1 : UInt32) == 8) = false by decide, beq_self_eq_true,
    Bool.not_true, Bool.false_or]
  split
  · exact ⟨_, rfl, .inl rfl⟩
  · exact ⟨_, rfl, .inr rfl⟩

/-! ### What the called program sees -/

section Sees
variable {mem prop : Ptr → UInt8} {inv : CpiInvocation} {info : CpiAccountInfo} {k : Nat} {m : CpiAccountMeta}

theorem callee_writable (len : inv.metasLen ≠ 0) (ptr : inv.metasPtr ≠ 0)
    (at_ : (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat)[k]? = some m) (key : m.pubkeyPtr = info.keyPtr)
    (flag : m.isWritable = true) (allowed : (cpiCallerPrivileges inv.callerSlotPrivileges mem info).2 = true) :
    cpiCalleeIsWritable mem inv k info = true := by
  unfold cpiCalleeIsWritable
  simp only [allowed, beq_false_of_ne len, beq_false_of_ne ptr, at_, key, memEq32_self, Bool.not_true, Bool.or_false,
    Bool.false_eq_true, ↓reduceIte, Bool.true_and]
  exact List.any_eq_true.mpr ⟨m, List.mem_of_getElem? at_, by simp [flag, key, memEq32_self]⟩

theorem callee_signer (len : inv.metasLen ≠ 0) (ptr : inv.metasPtr ≠ 0)
    (at_ : (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat)[k]? = some m) (key : m.pubkeyPtr = info.keyPtr)
    (flag : m.isSigner = true) (allowed : (cpiCallerPrivileges inv.callerSlotPrivileges mem info).1 = true ∨
      cpiSignedBySeeds mem inv.callerProgramId info.keyPtr inv.seedsPtr inv.seedsLen = true) :
    cpiCalleeIsSigner mem inv k info = true := by
  have auth : ((cpiCallerPrivileges inv.callerSlotPrivileges mem info).1 ||
      cpiSignedBySeeds mem inv.callerProgramId info.keyPtr inv.seedsPtr inv.seedsLen) = true := by
    rw [Bool.or_eq_true]
    exact allowed
  unfold cpiCalleeIsSigner
  simp only [auth, beq_false_of_ne len, beq_false_of_ne ptr, at_, key, memEq32_self, Bool.or_false,
    Bool.false_eq_true, ↓reduceIte, Bool.true_and]
  exact List.any_eq_true.mpr ⟨m, List.mem_of_getElem? at_, by simp [flag, key, memEq32_self]⟩

/-- The runtime accepts the data lengths of a proposal that sets both copies of a length alike, at most 10240 bytes
above the old one. -/
theorem lens_valid (same : ∀ info ∈ inv.infos, info.dataLen = memReadU64 mem (info.lamportsPtr + 8) ∧
      info.dataLen ≤ MAX_ACCOUNT_DATA_LEN ∧
      memReadU64 prop (info.infoPtr + 16) = memReadU64 prop (info.lamportsPtr + 8) ∧
      (memReadU64 prop (info.infoPtr + 16)).toNat ≤ info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat ∧
      memReadU64 prop (info.infoPtr + 16) ≤ MAX_ACCOUNT_DATA_LEN ∧
      (memReadU64 prop (info.infoPtr + 16) ≤ info.dataLen ∨
        (memReadU64 prop (info.infoPtr + 16)).toNat ≤ MAX_PERMITTED_DATA_INCREASE.toNat))
    (recorded : ∀ info ∈ inv.infos, ∀ cs, cpiSlotAt inv.callerSlots info.lamportsPtr = some cs →
      info.dataLen.toNat ≤ cs.info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat) :
    cpiDataLensValid mem prop inv (cpiActiveInfos mem inv) = true := by
  refine List.all_eq_true.mpr fun info listed => ?_
  obtain ⟨now, size, both, grows, max, small⟩ := same info (cpiActiveInfos_mem listed)
  have kept := cpiGrowthOk_of_small inv info _ small
  rw [← now, beq_self_eq_true, Bool.true_or, Bool.true_and]
  refine Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩
  · split
    · rfl
    · exact decide_eq_true (recorded info (cpiActiveInfos_mem listed) _ (by assumption))
  split
  · rfl
  · simp only [kept, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split
    · simp only [cpiLensAgree, both, beq_self_eq_true, Bool.true_or]
    · have agree : cpiLensAgree mem prop info = true := by
        simp only [cpiLensAgree, both, beq_self_eq_true, Bool.true_or]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨size, agree⟩, grows⟩, max⟩

/-- Infos of caller accounts are within the growth bound of the recorded lengths. -/
theorem recorded_of {s : SvmState} (slots : inv.callerSlots = s.callerSlots)
    (caller : ∀ info ∈ inv.infos, ∃ q a, info = expectedCpiInfo s q a ∧ CallerAccount s a) :
    ∀ info ∈ inv.infos, ∀ cs, cpiSlotAt inv.callerSlots info.lamportsPtr = some cs →
      info.dataLen.toNat ≤ cs.info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat := by
  intro info listed cs found
  obtain ⟨q, a, rfl, account⟩ := caller info listed
  rw [slots] at found
  exact account.2.2.2.length found

/-- A group that signs for a key is a valid group. -/
theorem seeds_valid {key group : Ptr} (one : inv.seedsLen = 1) (at_ : inv.seedsPtr = group)
    (signs : cpiSignedBySeeds mem inv.callerProgramId key group 1 = true) : cpiSignerSeedsValid mem inv = true := by
  unfold cpiSignedBySeeds at signs
  split at signs
  · cases signs
  rename_i shape
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at shape
  unfold cpiSignerSeedsValid
  rw [one, at_]
  simp only [shape, Bool.false_eq_true, ↓reduceIte, Bool.or_false]
  simp only [show (1 : UInt64).toNat = 1 from rfl, cpiSignedBySeedsLoop, cpiSignerSeedsValidLoop, Bool.or_false,
    Bool.and_true] at signs ⊢
  split at signs
  · cases signs
  rename_i fits
  rw [ite_eq_right fits]
  split at signs
  · cases signs
  · exact (Bool.and_eq_true_iff.mp signs).2

end Sees

/-! ### The calls -/

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ixd : ByteArray} {pid : Pubkey}
  {b : TxSlotBundle c ms sg ixd pid ms.length} {s : SvmState} {i j : Fin ms.length}

section Tables
variable {es : List (Passed ms)} {groups count : Ptr} {ix : LeanSVM.ByteSlice} {u : SvmState}

/-- The state above the tables, and what the call sees there, are those before the tables were written. -/
theorem kept (fit : (aboveTables s es.length).stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (wire : CpiInvokeSpec (aboveTables s es.length) u (layoutOf b s es groups count).call (b.slotPtr j.val) ix
      (metasOf b es) (viewsOf b es)) (x : Ptr) (high : STACK_MEM_HI.toNat ≤ x.toNat) : u.mem x = s.mem x :=
  wire.above x (Nat.le_trans fit high)

theorem rights_of (R : Ready b s)
    (wire : CpiInvokeSpec (aboveTables s es.length) u (layoutOf b s es groups count).call (b.slotPtr j.val) ix
      (metasOf b es) (viewsOf b es)) (full : b.nonDup i = true) (mem : Ptr → UInt8) (p : Ptr) :
    cpiCallerPrivileges ((layoutOf b s es groups count).call.inv u).callerSlotPrivileges mem
      (expectedCpiInfo (aboveTables s es.length) p (b.slotPtr i.val)) =
      (decide (b.key i ∈ sg), metaIsWritable ms (b.key i)) := by
  have table : ((layoutOf b s es groups count).call.inv u).callerSlotPrivileges = b.sPre.callerSlotPrivileges :=
    wire.privileges.trans R.privileges
  have entry := b.bundle_callerSlotPrivileges_at full
  unfold cpiCallerPrivileges
  rw [table]
  change (match b.sPre.callerSlotPrivileges (b.slotPtr i.val + ABI.accLamportsOffset) with
    | some p => p
    | none => _) = _
  rw [entry]

theorem system_of (R : Ready b s) (full : b.nonDup j = true) (system : accKey s (b.slotPtr j.val) = systemProgId)
    (fit : (aboveTables s es.length).stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (wire : CpiInvokeSpec (aboveTables s es.length) u (layoutOf b s es groups count).call (b.slotPtr j.val) ix
      (metasOf b es) (viewsOf b es)) : isSystemProgInv u.mem ((layoutOf b s es groups count).call.inv u) := by
  have window := (R.slot full).2.2
  have w1 := window.1
  have w2 := window.2
  rw [isSystemProgInv_iff_readPubkey, wire.programPtr]
  have at_ : (AccountView.keyPtr (b.slotPtr j.val)).toNat = (b.slotPtr j.val).toNat + 8 := keyPtr_toNat_of_lt (by omega)
  have e32 : (32 : UInt64).toNat = 32 := rfl
  refine Eq.trans (readPubkey_eq_of_memEqRange (by omega) fun x hx => kept fit wire x ?_) system
  have := hx.1
  omega

theorem table_at (some_ : es ≠ []) (few : es.length ≤ 255)
    (wire : CpiInvokeSpec (aboveTables s es.length) u (layoutOf b s es groups count).call (b.slotPtr j.val) ix
      (metasOf b es) (viewsOf b es))
    (valid : cpiPrivilegesValid u.mem ((layoutOf b s es groups count).call.inv u) = true) :
    ((layoutOf b s es groups count).call.inv u).metasLen = UInt64.ofNat es.length ∧
      ((layoutOf b s es groups count).call.inv u).metasLen ≠ 0 ∧
      ((layoutOf b s es groups count).call.inv u).metasPtr ≠ 0 := by
  have length : ((layoutOf b s es groups count).call.inv u).metasLen.toNat = es.length := by
    have h := congrArg List.length wire.metas
    rw [decodeCpiMetas_length, metas_length] at h
    exact h.trans (List.length_map _)
  have pos : 0 < es.length := List.length_pos_iff.mpr some_
  have len : ((layoutOf b s es groups count).call.inv u).metasLen ≠ 0 := fun zero => by
    rw [zero] at length
    change 0 = _ at length
    omega
  refine ⟨UInt64.toNat_inj.mp (length.trans (Nat.mod_eq_of_lt (by omega)).symm), len, ?_⟩
  exact ((cpiMetasResolveOk_eq_true_iff _ _).mp valid).2.2.1 len

end Tables

/-- What the System program is asked when one account `a` signs and is writable: the facts that `answer` may use. -/
structure Asked (s : SvmState) (a : AccountView) (ix : LeanSVM.ByteSlice) (mem : Ptr → UInt8) (inv : CpiInvocation)
    (p : Ptr) : Prop where
  above : ∀ x, s.stackSp.toNat + 112 ≤ x.toNat → mem x = s.mem x
  system : isSystemProgInv mem inv
  dataPtr : inv.dataPtr = ix.ptr
  dataLen : inv.dataLen = ix.len
  resolved : resolveDefaultCpiInfos mem inv = some [expectedCpiInfo s p a]
  signer : cpiCalleeIsSigner mem inv 0 (expectedCpiInfo s p a) = true
  writable : cpiCalleeIsWritable mem inv 0 (expectedCpiInfo s p a) = true
  allocated : inv.txDataAllocated = s.txDataAllocated
  /-- The account table lies on the stack, and holds the length. -/
  table : p.toNat = s.stackSp.toNat + 56
  length : memReadU64 mem (p + 16) = s.readU64 (a + ABI.accDataLenOffset)

private theorem asked_one (R : Ready b s) (full : b.nonDup j = true)
    (system : accKey s (b.slotPtr j.val) = systemProgId) (G : Granted b i true false) {group len : Ptr}
    (fit : s.stackSp.toNat + 112 ≤ STACK_MEM_HI.toNat) {u : SvmState}
    (scratch : CpiScratchFrame s.stackSp (aboveTables s 1).stackSp (aboveTables s 1) u)
    (signed : cpiSignedBySeeds u.mem u.callerProgramId (AccountView.keyPtr (b.slotPtr i.val)) group 1 = true)
    (wire : CpiInvokeSpec (aboveTables s 1) u (layoutOf b s [(i, 1, 1)] group 1).call (b.slotPtr j.val)
      ⟨s.stackSp + 112, len⟩ (metasOf b [(i, 1, 1)]) (viewsOf b [(i, 1, 1)]))
    (valid : cpiPrivilegesValid u.mem ((layoutOf b s [(i, 1, 1)] group 1).call.inv u) = true) :
    ((layoutOf b s [(i, 1, 1)] group 1).call.inv u).infos = [expectedCpiInfo s (s.stackSp + 56) (b.slotPtr i.val)] ∧
      Asked s (b.slotPtr i.val) ⟨s.stackSp + 112, len⟩ u.mem ((layoutOf b s [(i, 1, 1)] group 1).call.inv u)
        (s.stackSp + 56) := by
  have wide : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  let es : List (Passed ms) := [(i, 1, 1)]
  have at_ : (aboveTables s es.length).stackSp.toNat = s.stackSp.toNat + 112 :=
    ptr_add (b := s.stackSp) 112 112 (by omega)
  have fit' : (aboveTables s es.length).stackSp.toNat ≤ STACK_MEM_HI.toNat := by omega
  obtain ⟨len_, some_, ptr⟩ := table_at (es := es) (List.cons_ne_nil _ _) (show 1 ≤ 255 by decide) wire valid
  let inv := (layoutOf b s es group 1).call.inv u
  let info := expectedCpiInfo s (s.stackSp + 56) (b.slotPtr i.val)
  have infos : inv.infos = [info] := wire.infos
  have rights := rights_of (es := es) (groups := group) (count := 1) R wire G.full u.mem (s.stackSp + 56)
  have first : (decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat)[0]? =
      some (expectedCpiMeta (b.slotPtr i.val) 1 1) := by
    rw [wire.metas]
    rfl
  have h56 := ptr_add (b := s.stackSp) 56 56 (by omega)
  have h72 : (s.stackSp + 56 + 16).toNat = s.stackSp.toNat + 72 := by
    rw [ptr_add 16 16 (by omega), h56]
  refine ⟨infos, fun x hx => wire.above x (Nat.le_trans (Nat.le_of_eq at_) hx),
    system_of (es := es) (groups := group) (count := 1) R full system fit' wire, wire.dataPtr, wire.dataLen, ?_,
    ?_, ?_, scratch.txAlloc, h56, ?_⟩
  · refine resolveDefaultCpiInfos_metas1 u.mem inv info [] infos len_ ptr ?_
    have key : memReadU64 u.mem inv.metasPtr = AccountView.keyPtr (b.slotPtr i.val) := by
      have h := wire.metas
      change decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat = _ at h
      rw [len_] at h
      exact congrArg CpiAccountMeta.pubkeyPtr (List.cons.inj h).1
    rw [key]
    exact memEq32_self ..
  · exact callee_signer some_ ptr first rfl rfl (.inr signed)
  · refine callee_writable some_ ptr first rfl rfl ?_
    exact (congrArg Prod.snd rights).trans (G.write rfl).1
  · have member : info ∈ decodeCpiInfos u.mem (layoutOf b s es group 1).call.infosPtr
        (layoutOf b s es group 1).call.infosLen.toNat := by
      change info ∈ inv.infos
      rw [infos]
      exact List.mem_singleton.mpr rfl
    have same : memReadU64 u.mem (info.infoPtr + 16) = info.dataLen := lens_at _ _ member
    exact same

/-- The step written out, in the form of `Ready.builtin_call`. -/
private theorem tail_eq (system a : AccountView) (buf len group : Ptr) :
    DslCreateRecord.groupTail system a buf len group =
      (writeMetasList (buf + 40) [(a, 1, 1)] >>= fun _ => writeInfosList (buf + 56) [a] >>= fun _ =>
        CPI.writeInstruction buf (AccountView.keyPtr system) (buf + 40) 1 (buf + 112) len >>= fun _ => do
          let rc ← sysInvokeSignedC buf (buf + 56) 1 group 1
          SolanaM.require (rc == 0) rc) := by
  unfold DslCreateRecord.groupTail
  simp only [writeMetasList, writeInfosList, bind_assoc, pure_bind]

/-- A call to the System program that passes one writable account and signs for it succeeds when the program accepts it
and leaves the account its lamports (`answer`). `s` is the state after the instruction data was written, at 112 bytes above the stack pointer. -/
theorem one_signed (R : Ready b s) (full : b.nonDup j = true)
    (system : accKey s (b.slotPtr j.val) = systemProgId) (G : Granted b i true false) {group len : Ptr}
    (low : 0 < s.stackSp.toNat) (fit : s.stackSp.toNat + 112 ≤ STACK_MEM_HI.toNat)
    (signs : ∀ u : SvmState, (∀ x, s.stackSp.toNat + 112 ≤ x.toNat → u.mem x = s.mem x) →
      cpiSignedBySeeds u.mem (pubkeyToBytes pid) (AccountView.keyPtr (b.slotPtr i.val)) group 1 = true)
    (allocated : s.txDataAllocated.toNat + 10240 ≤ MAX_TX_DATA_ALLOC.toNat)
    (short : (s.readU64 (b.slotPtr i.val + ABI.accDataLenOffset)).toNat ≤ 10240)
    (answer : ∀ mem inv p, Asked s (b.slotPtr i.val) ⟨s.stackSp + 112, len⟩ mem inv p →
      ∃ (prop : Ptr → UInt8) (new : UInt64), s.cpiHandler mem inv = (0, prop) ∧ new.toNat ≤ 10240 ∧
        memReadU64 prop (p + 16) = new ∧ memReadU64 prop (b.slotPtr i.val + ABI.accDataLenOffset) = new ∧
        memReadU64 prop (b.slotPtr i.val + ABI.accLamportsOffset) =
          memReadU64 mem (b.slotPtr i.val + ABI.accLamportsOffset)) :
    ∃ t, DslCreateRecord.groupTail (b.slotPtr j.val) (b.slotPtr i.val) s.stackSp len group s = .ok () t ∧
      (STACK_MEM_LO.toNat ≤ s.stackSp.toNat → ∀ x : Ptr, s.stackSp.toNat + 112 ≤ x.toNat →
        x.toNat < STACK_MEM_HI.toNat → t.mem x = s.mem x) := by
  have high : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have wide : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have bounds := DslCreateRecord.slot_bounds b G.full
  let es : List (Passed ms) := [(i, 1, 1)]
  have at_ : (aboveTables s es.length).stackSp.toNat = s.stackSp.toNat + 112 :=
    ptr_add (b := s.stackSp) 112 112 (by omega)
  have fit' : (aboveTables s es.length).stackSp.toNat ≤ STACK_MEM_HI.toNat := by omega
  have signed (u : SvmState) (scratch : CpiScratchFrame s.stackSp (aboveTables s es.length).stackSp
      (aboveTables s es.length) u) :
      cpiSignedBySeeds u.mem u.callerProgramId (AccountView.keyPtr (b.slotPtr i.val)) group 1 = true := by
    rw [scratch.caller]
    change cpiSignedBySeeds u.mem s.callerProgramId _ _ _ = true
    rw [R.caller]
    exact signs u fun x hx => scratch.outside x (.inr (by omega))
  obtain ⟨t, run, stack⟩ := R.builtin_call (es := es) (groups := group) (count := 1) (ix := ⟨s.stackSp + 112, len⟩)
    full
    (R.system_unlinked system) low fit (show 1 ≤ 255 by decide) allocated (List.nodup_cons.mpr ⟨List.not_mem_nil,
      List.nodup_nil⟩)
    (fun e h => by
      obtain rfl := List.mem_singleton.mp h
      exact ⟨show (1 : UInt8) ≤ 1 by decide, show (1 : UInt8) ≤ 1 by decide, G⟩)
    (fun u scratch => seeds_valid rfl rfl (signed u scratch))
    (fun e h _ => by
      obtain rfl := List.mem_singleton.mp h
      exact .inr signed)
    (fun u scratch wire valid _ => by
      obtain ⟨infos, asked⟩ := asked_one R full system G fit scratch (signed u scratch) wire valid
      obtain ⟨prop, new, answered, small, one, two, lamports⟩ := answer u.mem _ _ asked
      have balanced : cpiLamportsBalanced u.mem prop ((layoutOf b s es group 1).call.inv u) = true := by
        refine beq_iff_eq.mpr (ConstructiveAuto.cpiLamportsSumDedup_eq_of_pointwise _ fun i' active _ => ?_).symm
        have h := cpiActiveInfos_mem active
        rw [infos] at h
        obtain rfl := List.mem_singleton.mp h
        exact lamports
      have recorded := recorded_of (s := s) (inv := (layoutOf b s es group 1).call.inv u) wire.origDataLens
        (fun info h => by
          rw [infos] at h
          obtain rfl := List.mem_singleton.mp h
          exact ⟨_, _, rfl, (R.slot G.full).2.1⟩)
      refine ⟨prop, lens_valid (fun i' h => ?_) recorded, answered, balanced⟩
      rw [infos] at h
      obtain rfl := List.mem_singleton.mp h
      have h80 := ptr_add (b := b.slotPtr i.val) ABI.accDataLenOffset 80 (by omega)
      have at80 : b.slotPtr i.val + ABI.accLamportsOffset + 8 = b.slotPtr i.val + ABI.accDataLenOffset := by
        rw [u64_add_assoc]
        rfl
      have e8 : (8 : UInt64).toNat = 8 := rfl
      have max : MAX_ACCOUNT_DATA_LEN.toNat = 10485760 := rfl
      have cap : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
      change s.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = memReadU64 u.mem (b.slotPtr i.val +
        ABI.accLamportsOffset + 8) ∧ _ ∧ memReadU64 prop (s.stackSp + 56 + 16) = memReadU64 prop (b.slotPtr i.val +
        ABI.accLamportsOffset + 8) ∧ (memReadU64 prop (s.stackSp + 56 + 16)).toNat ≤ (s.readU64 (b.slotPtr i.val +
        ABI.accDataLenOffset)).toNat + _ ∧ memReadU64 prop (s.stackSp + 56 + 16) ≤ _ ∧
        (memReadU64 prop (s.stackSp + 56 + 16) ≤ s.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) ∨
          (memReadU64 prop (s.stackSp + 56 + 16)).toNat ≤ MAX_PERMITTED_DATA_INCREASE.toNat)
      rw [at80, one, two]
      refine ⟨?_, UInt64.le_iff_toNat_le.mpr ?_, rfl, by omega, UInt64.le_iff_toNat_le.mpr (by omega),
        .inr (by omega)⟩
      · refine (readU64_eq_of_memEqRange (s1 := u) (s2 := s) (by omega) fun x hx => kept (es := es) (groups := group)
          (count := 1) fit' wire x ?_).symm
        have := hx.1
        omega
      · change (s.readU64 (b.slotPtr i.val + ABI.accDataLenOffset)).toNat ≤ _
        omega)
  exact ⟨t, (congrFun (tail_eq ..) s).trans run, fun room x low => stack room x (Nat.le_trans (Nat.le_of_eq at_) low)⟩

end LeanSVM.Verify.SystemCall

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.SystemCall."
