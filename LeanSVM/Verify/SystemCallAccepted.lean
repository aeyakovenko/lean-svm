import LeanSVM.Verify.CallAccepted
import LeanSVM.Verify.CpiCallerResized
import LeanSVM.Verify.CpiPolicyNested

/-!
# LeanSVM.Verify.SystemCallAccepted

`Ready.builtin_call`: a call to a program that is not linked, as the System program and SPL Token, succeeds when the
program accepts it. It is
`CallAccepted.call_accepted` for calls that change accounts, that a program-derived address signs, and that
follow other such calls.

`KeepsCaller` says what a call leaves alone, so that the next call can be made: `Ready` after the first call gives
`Ready` for the second.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.SystemCall

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.CpiCallerFrame LeanSVM.Verify.CpiCallerTransport LeanSVM.Verify.CallAccepted

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ixd : ByteArray} {pid : Pubkey}

/-! ### What a call leaves alone -/

/-- `t` has the caller's side of `s`, and at most `n` more bytes of account data were allocated. -/
structure SameCaller (n : Nat) (s t : SvmState) : Prop where
  handler : t.cpiHandler = s.cpiHandler
  caller : t.callerProgramId = s.callerProgramId
  privileges : t.callerSlotPrivileges = s.callerSlotPrivileges
  lens : t.callerSlots = s.callerSlots
  linked : t.linkedCalleeProgs = s.linkedCalleeProgs
  rent : t.rent = s.rent
  slot : t.slot = s.slot
  baseline : s.cpiBaselineMem = none → t.cpiBaselineMem = none
  grown : t.txDataAllocated.toNat ≤ s.txDataAllocated.toNat + n

theorem SameCaller.refl (s : SvmState) : SameCaller 0 s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, Nat.le_refl _⟩

theorem SameCaller.trans {n m : Nat} {s t u : SvmState} (h : SameCaller n s t) (g : SameCaller m t u) :
    SameCaller (n + m) s u :=
  ⟨g.handler.trans h.handler, g.caller.trans h.caller, g.privileges.trans h.privileges, g.lens.trans h.lens,
    g.linked.trans h.linked, g.rent.trans h.rent, g.slot.trans h.slot, fun none => g.baseline (h.baseline none), by
      have := h.grown
      have := g.grown
      omega⟩

theorem SameCaller.mono {n m : Nat} {s t : SvmState} (h : SameCaller n s t) (le : n ≤ m) : SameCaller m s t :=
  ⟨h.handler, h.caller, h.privileges, h.lens, h.linked, h.rent, h.slot, h.baseline, Nat.le_trans h.grown (by omega)⟩

/-- A successful `m` leaves the caller's side alone and allocates at most `n` bytes. -/
def KeepsCaller {α : Type} (n : Nat) (m : SolanaM α) : Prop := ∀ s v t, m s = .ok v t → SameCaller n s t

theorem KeepsCaller.bind {α β : Type} {n m : Nat} {f : SolanaM α} {g : α → SolanaM β} (hf : KeepsCaller n f)
    (hg : ∀ a, KeepsCaller m (g a)) : KeepsCaller (n + m) (f >>= g) := fun _ _ _ run => by
  obtain ⟨a, _, first, rest⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp run
  exact (hf _ _ _ first).trans (hg a _ _ _ rest)

/-- `f` allocates nothing. -/
theorem KeepsCaller.then {α β : Type} {m : Nat} {f : SolanaM α} {g : α → SolanaM β} (hf : KeepsCaller 0 f)
    (hg : ∀ a, KeepsCaller m (g a)) : KeepsCaller m (f >>= g) := by
  have h := hf.bind hg
  rwa [Nat.zero_add] at h

theorem KeepsCaller.pure {α : Type} {n : Nat} (a : α) : KeepsCaller n (Pure.pure a : SolanaM α) := fun s _ _ run => by
  cases run
  exact (SameCaller.refl s).mono (Nat.zero_le _)

theorem keeps_require {n : Nat} (p : Bool) (e : UInt64) : KeepsCaller n (SolanaM.require p e) := fun s _ _ run => by
  rw [((require_ok_iff ..).mp run).2]
  exact (SameCaller.refl s).mono (Nat.zero_le _)

theorem keeps_stackAlloc (n : UInt64) : KeepsCaller 0 (stackAlloc n) := fun _ _ _ run => by
  cases run
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, Nat.le_refl _⟩

/-- A step whose only effect is on memory. -/
private theorem of_mem {s : SvmState} {mem : Ptr → UInt8} : SameCaller 0 s { s with mem := mem } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, Nat.le_refl _⟩

theorem keeps_storeU32 (p off : UInt64) (v : UInt32) : KeepsCaller 0 (storeU32 p off v) := fun _ _ _ run => by
  cases run
  exact of_mem

theorem keeps_storeU64 (p off v : UInt64) : KeepsCaller 0 (storeU64 p off v) := fun _ _ _ run => by
  cases run
  exact of_mem

theorem keeps_pubkeyCopy (p q : Ptr) : KeepsCaller 0 (pubkeyCopy p q) := fun _ _ _ run => by
  cases run
  exact of_mem

theorem keeps_writeMeta (p : Ptr) (a : AccountView) (w g : UInt8) : KeepsCaller 0 (CPI.writeMeta p a w g) :=
  fun _ _ _ run => by
    cases (writeMeta_ok run).2
    exact of_mem

theorem keeps_writeAccountInfo (p : Ptr) (a : AccountView) : KeepsCaller 0 (CPI.writeAccountInfo p a) :=
  fun _ _ _ run => by
    cases run
    exact of_mem

theorem keeps_writeInstruction (p k m n d l : UInt64) : KeepsCaller 0 (CPI.writeInstruction p k m n d l) :=
  fun _ _ _ run => by
    cases run
    exact of_mem

private theorem growth_le (orig prop : Ptr → UInt8) (inv : CpiInvocation) : ∀ infos : List CpiAccountInfo,
    infos.length ≤ 255 → (cpiTotalDataIncrease orig prop inv infos).toNat ≤ 10240 * infos.length
  | [], _ => Nat.le_refl 0
  | info :: rest, few => by
    have fewer : rest.length + 1 ≤ 255 := few
    have ih := growth_le orig prop inv rest (by omega)
    have cap : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
    have zero : (0 : UInt64).toNat = 0 := rfl
    unfold cpiTotalDataIncrease
    dsimp only
    rw [UInt64.toNat_add, List.length_cons]
    refine Nat.le_trans (Nat.mod_le ..) ?_
    have one : (if !cpiMetaAllowsWrite orig inv info || !memEq32 orig info.ownerPtr inv.progKeyPtr then (0 : UInt64)
        else if memReadU64 prop (info.infoPtr + 16) > info.dataLen then
          if memReadU64 prop (info.infoPtr + 16) - info.dataLen ≤ MAX_PERMITTED_DATA_INCREASE then
            memReadU64 prop (info.infoPtr + 16) - info.dataLen
          else MAX_PERMITTED_DATA_INCREASE
        else 0).toNat ≤ 10240 := by
      split
      · exact Nat.zero_le _
      · split
        · split
          · rename_i le
            exact UInt64.le_iff_toNat_le.mp le
          · exact Nat.le_refl _
        · exact Nat.zero_le _
    omega

theorem active_length (mem : Ptr → UInt8) (inv : CpiInvocation) :
    (cpiActiveInfos mem inv).length ≤ inv.infos.length := (cpiActiveInfos_sublist mem inv).length_le

/-- A call allocates at most 10240 bytes for each account it was given. -/
theorem keeps_invoke {ip ap n sp sl : UInt64} {s t : SvmState} (run : sysInvokeSignedC ip ap n sp sl s = .ok 0 t) :
    SameCaller (10240 * n.toNat) s t := by
  unfold sysInvokeSignedC at run
  split at run
  · cases run
  rename_i shape
  dsimp only at run
  split at run
  · cases run
  split at run
  · cases run
  split at run
  · cases run
  split at run
  · cases run
  split at run
  · cases run
  split at run
  · cases run
  rename_i room
  cases run
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun none => ?_, ?_⟩
  · change (if s.cpiBaselineMem.isSome then _ else s.cpiBaselineMem) = _
    rw [none]
    rfl
  · have few : n.toNat ≤ 255 := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, gt_iff_lt] at shape
      exact UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp shape.1.2)
    change (s.txDataAllocated + _).toNat ≤ _
    rw [UInt64.toNat_add]
    refine Nat.le_trans (Nat.mod_le ..) (Nat.add_le_add_left ?_ _)
    have active := active_length s.mem (decodeCpiInvocation s.mem ip ap n sp sl s.callerProgramId s.txDataAllocated
      s.callerSlotPrivileges s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch s.unixTimestamp s.rent
      s.callerSlots)
    have total : (decodeCpiInvocation s.mem ip ap n sp sl s.callerProgramId s.txDataAllocated
      s.callerSlotPrivileges s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch s.unixTimestamp s.rent
      s.callerSlots).infos.length = n.toNat := decodeCpiInfos_length ..
    rw [total] at active
    exact Nat.le_trans (growth_le _ _ _ _ (Nat.le_trans active few)) (Nat.mul_le_mul_left _ active)

/-- The syscall with the check of its result, as every step here ends. -/
theorem keeps_call (ip ap n sp sl : UInt64) : KeepsCaller (10240 * n.toNat) (do
    let rc ← sysInvokeSignedC ip ap n sp sl
    SolanaM.require (rc == 0) rc) := fun s _ t run => by
  obtain ⟨rc, u, call, rest⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp run
  obtain ⟨zero, rfl⟩ := (require_ok_iff ..).mp rest
  obtain rfl : rc = 0 := beq_iff_eq.mp zero
  exact keeps_invoke call

theorem keeps_writeMetasList (p : Ptr) (es : List MetaEntry) : KeepsCaller 0 (writeMetasList p es) := by
  induction es generalizing p with
  | nil => exact .pure _
  | cons e es ih => exact (keeps_writeMeta _ _ _ _).then fun _ => ih _

theorem keeps_writeInfosList (p : Ptr) (views : List AccountView) : KeepsCaller 0 (writeInfosList p views) := by
  induction views generalizing p with
  | nil => exact .pure _
  | cons a views ih => exact (keeps_writeAccountInfo _ _).then fun _ => ih _

theorem metas_length : ∀ es : List MetaEntry, (expectedCpiMetasList es).length = es.length
  | [] => rfl
  | _ :: es => congrArg (· + 1) (metas_length es)

private theorem mem_infosList {s : SvmState} {info : CpiAccountInfo} : ∀ (views : List AccountView) (p : Ptr),
    info ∈ expectedCpiInfosList s p views →
      ∃ n < views.length, ∃ a ∈ views, info = expectedCpiInfo s (p + UInt64.ofNat (56 * n)) a
  | a :: views, p, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨0, Nat.zero_lt_succ _, a, List.mem_cons_self .., by simp⟩
    · obtain ⟨n, hn, x, hx, rfl⟩ := mem_infosList views (p + 56) h
      refine ⟨n + 1, Nat.succ_lt_succ hn, x, List.mem_cons_of_mem _ hx, ?_⟩
      congr 1
      rw [u64_add_assoc]
      congr 1
      rw [show (56 : UInt64) = UInt64.ofNat 56 from rfl, ← UInt64.ofNat_add]
      congr 1
      omega

/-- The caller's stack above the tables of the call. -/
def StackKept (s t : SvmState) : Prop := ∀ x : Ptr, s.stackSp.toNat ≤ x.toNat → x.toNat < STACK_MEM_HI.toNat →
  t.mem x = s.mem x

/-- The called program can write nothing on the caller's stack but the two words of each account table entry. -/
theorem stack_unwritable {mem prop : Ptr → UInt8} {inv : CpiInvocation} {mode : CpiWritebackMode} {x : Ptr}
    (low : STACK_MEM_LO.toNat ≤ x.toNat) (high : x.toNat < STACK_MEM_HI.toNat)
    (apart : ∀ info ∈ inv.infos, STACK_MEM_HI.toNat ≤ info.lamportsPtr.toNat ∧
      STACK_MEM_HI.toNat ≤ (info.lamportsPtr + 8).toNat ∧ STACK_MEM_HI.toNat ≤ info.ownerPtr.toNat ∧
      STACK_MEM_HI.toNat ≤ info.dataPtr.toNat ∧ (info.infoPtr + 16).toNat + 8 ≤ x.toNat) :
    cpiAddrWritable mem prop inv x mode = false := by
  have e1 : STACK_MEM_LO.toNat = 8589934592 := rfl
  have e3 : MAX_ACCOUNT_DATA_LEN.toNat = 10485760 := rfl
  have far (p n : UInt64) (h : STACK_MEM_HI.toNat ≤ p.toNat) (small : n.toNat ≤ 10485760) : ¬ x - p < n := fun lt => by
    have hp := p.toNat_lt
    have hx := x.toNat_lt
    have lt' := UInt64.lt_iff_toNat_lt.mp lt
    rw [UInt64.toNat_sub] at lt'
    omega
  unfold cpiAddrWritable
  refine Bool.eq_false_iff.mpr fun some_ => ?_
  obtain ⟨info, listed, writes⟩ := List.any_eq_true.mp some_
  obtain ⟨one, two, three, four, five⟩ := apart info (cpiActiveInfos_mem listed)
  have own : ¬ x - (info.infoPtr + 16) < 8 := fun lt => by
    have lt' := UInt64.lt_iff_toNat_lt.mp lt
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))] at lt'
    have e8 : (8 : UInt64).toNat = 8 := rfl
    omega
  unfold cpiAccountWritable cpiWriteWindowOf at writes
  split at writes
  · cases writes
  rename_i window found
  split at found
  · cases found
  · cases found
    have len (a b : UInt64) : (cpiWritebackDataLen a b).toNat ≤ 10485760 :=
      e3 ▸ UInt64.le_iff_toNat_le.mp (by
        unfold cpiWritebackDataLen
        split
        · assumption
        · exact UInt64.le_refl _)
    simp only [CpiWriteWindow.contains, far _ 8 one (by decide), far _ 8 two (by decide),
      far _ 32 three (by decide), own, decide_false, Bool.false_or, Bool.or_self, Bool.and_false, Bool.and_eq_true,
      decide_eq_true_eq] at writes
    refine far _ _ four ?_ writes.2
    split
    · exact len _ _
    · exact Nat.zero_le _

/-! ### When a call can be made -/

/-- A state from which the program can call: the accounts still have their addresses and flags, the runtime's tables are
those of the start, and the System program is the real one. -/
structure Ready (b : TxSlotBundle c ms sg ixd pid ms.length) (s : SvmState) : Prop where
  top : s.stackSp.toNat ≤ STACK_MEM_HI.toNat
  keys : ∀ x, CallerKeyByte ACC_MEM_LO b.specs x → s.mem x = b.sPre.mem x
  caller : s.callerProgramId = pubkeyToBytes pid
  privileges : s.callerSlotPrivileges = b.sPre.callerSlotPrivileges
  lens : s.callerSlots = b.sPre.callerSlots
  unlinked : PinnedUnlinked s.linkedCalleeProgs
  baseline : s.cpiBaselineMem = none
  sizes : ∀ i : Fin ms.length, b.nonDup i = true →
    (s.readU64 (b.slotPtr i.val + ABI.accDataLenOffset)).toNat ≤
      (b.acct i).data.size + MAX_PERMITTED_DATA_INCREASE.toNat

variable {b : TxSlotBundle c ms sg ixd pid ms.length} {s t : SvmState} {i j : Fin ms.length} {wr si : Bool}

/-- The header of an account passed as writable says that it is no program. -/
theorem Ready.notProgram (R : Ready b s) (G : Granted b i true si) :
    s.readU8 (b.slotPtr i.val + ABI.accIsExecutableOffset) = 0 := by
  have hI := b.slot_info G.full
  have hiS : i.val < b.specs.length := (txAccSpecs_length c ms sg).symm ▸ i.isLt
  have h3 : (b.slotPtr i.val + ABI.accIsExecutableOffset).toNat = (b.slotPtr i.val).toNat + 3 :=
    u64_add_ofNat_toNat_noWrap (k := 3) (by omega)
  refine Eq.trans ?_ (ConstructiveAuto.notProgram_of_bundle b G.full (G.write rfl).2)
  refine R.keys _ (Or.inr ⟨i.val, hiS, ?_⟩)
  refine (ite_eq_right fun hDup => ?_).mpr ?_
  · have hNd : (b.specs[i.val]'hiS).isDup = false := b.hNonDup i G.full
    rw [hNd] at hDup
    cases hDup
  · change inSpanNat (b.slotPtr i.val) 40 _
    unfold inSpanNat
    rw [h3]
    omega

/-- After a step that left the caller's side alone, the next call can be made. -/
theorem Ready.next (R : Ready b s) {n : Nat} (same : SameCaller n s t) (top : t.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (keys : ∀ x, CallerKeyByte ACC_MEM_LO b.specs x → t.mem x = s.mem x)
    (sizes : ∀ i : Fin ms.length, b.nonDup i = true →
      (t.readU64 (b.slotPtr i.val + ABI.accDataLenOffset)).toNat ≤
        (b.acct i).data.size + MAX_PERMITTED_DATA_INCREASE.toNat) : Ready b t :=
  ⟨top, fun x hx => (keys x hx).trans (R.keys x hx), same.caller.trans R.caller, same.privileges.trans R.privileges,
    same.lens.trans R.lens, by
      rw [same.linked]
      exact R.unlinked, same.baseline R.baseline, sizes⟩

/-- A step that writes below the accounts keeps every account's length. -/
theorem Ready.sizes_above (R : Ready b s) {t : SvmState}
    (above : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → t.mem x = s.mem x) (i : Fin ms.length)
    (full : b.nonDup i = true) :
    (t.readU64 (b.slotPtr i.val + ABI.accDataLenOffset)).toNat ≤
      (b.acct i).data.size + MAX_PERMITTED_DATA_INCREASE.toNat := by
  have info := b.slot_info full
  have h80 : (b.slotPtr i.val + ABI.accDataLenOffset).toNat = (b.slotPtr i.val).toNat + 80 :=
    u64_add_ofNat_toNat_noWrap (k := 80) (by omega)
  have high : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have same : t.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = s.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) :=
    readU64_eq_of_memEqRange (by omega) fun x hx => above x (by
      have := hx.1
      omega)
  rw [same]
  exact R.sizes i full

theorem Ready.slot (R : Ready b s) (full : b.nonDup i = true) :
    accKey s (b.slotPtr i.val) = b.key i ∧ CallerAccount s (b.slotPtr i.val) ∧ AccWindow (b.slotPtr i.val) := by
  have info := b.slot_info full
  have facts := ConstructiveChainAuto.slotFacts b i.isLt full
  have at_ : (AccountView.keyPtr (b.slotPtr i.val)).toNat = (b.slotPtr i.val).toNat + 8 :=
    keyPtr_toNat_of_lt (by omega)
  have e32 : (32 : UInt64).toNat = 32 := rfl
  have high : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have listed : i.val < b.specs.length := (txAccSpecs_length c ms sg).symm ▸ i.isLt
  have notDup : (b.specs[i.val]'listed).isDup = false := b.hNonDup i full
  have key : readPubkey s (AccountView.keyPtr (b.slotPtr i.val)) =
      readPubkey b.sPre (AccountView.keyPtr (b.slotPtr i.val)) := by
    refine readPubkey_eq_of_memEqRange (by omega) fun x hx => R.keys x (.inr ⟨i.val, listed, ?_⟩)
    rw [ite_eq_right (by simp [notDup])]
    unfold inSpan at hx
    exact ⟨by
      change (b.slotPtr i.val).toNat ≤ _
      omega, by
      change _ < (b.slotPtr i.val).toNat + 40
      omega⟩
  have recorded : CallerRecorded s (b.slotPtr i.val) := by
    unfold CallerRecorded
    rw [R.lens, show b.sPre.callerSlots = callerSlotsOfSpecs ACC_MEM_LO b.specs from rfl]
    change match cpiSlotAt (callerSlotsOfSpecs ACC_MEM_LO b.specs)
        (accPtr ACC_MEM_LO b.specs i.val + ABI.accLamportsOffset) with
      | some cs => _
      | none => _
    rw [b.validInput.cpiSlotAt_accPtr listed notDup]
    have fields := txAccSpecs_nonDup_fields c ms sg i.isLt notDup
    refine ⟨?_, ?_⟩
    · change pubkeyToBytes (b.specs[i.val]'listed).key = memReadBytes s.mem (AccountView.keyPtr (b.slotPtr i.val)) 32
      rw [memReadBytes_32_eq_pubkeyToBytes_mem]
      refine congrArg pubkeyToBytes (Eq.symm (key.trans (facts.key.trans ?_)))
      exact fields.1.symm
    · change _ ≤ (b.specs[i.val]'listed).dataLen.toNat + _
      have whole : (b.specs[i.val]'listed).dataLen.toNat = (b.acct i).data.size := by
        rw [show (b.specs[i.val]'listed).dataLen = UInt64.ofNat (b.acct i).data.size from fields.2.2.2.2.2.2,
          UInt64.toNat_ofNat']
        refine Nat.mod_eq_of_lt ?_
        have := info.2.1
        omega
      rw [whole]
      exact R.sizes i full
  refine ⟨key.trans facts.key, ⟨info.1, by omega, ?_, recorded⟩, ⟨by omega, by omega⟩⟩
  rw [R.privileges, b.bundle_callerSlotPrivileges_at full]
  simp

theorem Ready.rights (R : Ready b s) (G : Granted b i wr si) :
    AgaveAuto.CallerSlotConsistent s (b.slotPtr i.val) wr ∧
      (wr = true → SplTokenSpecs.accCallerWritable s (b.slotPtr i.val) = true) ∧
      (b.key i ∈ sg → SplTokenSpecs.accCallerSigner s (b.slotPtr i.val) = true) := by
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · refine (callerSlotCert_of_serialized (b := b) (i := i) (m := wr) G.full ?_).resized R.lens R.keys
    · cases wr with
      | false => rfl
      | true => simp [(G.write rfl).2]
  · unfold SplTokenSpecs.accCallerWritable
    rw [R.privileges, b.bundle_callerSlotPrivileges_at G.full]
    exact (G.write h).1
  · unfold SplTokenSpecs.accCallerSigner
    rw [R.privileges, b.bundle_callerSlotPrivileges_at G.full]
    simp [h]

/-- An account passed to a call: which one, and the flags `writable` and `signer` as the table has them. -/
abbrev Passed (ms : List TxAccMeta) := Fin ms.length × UInt8 × UInt8

abbrev metasOf (b : TxSlotBundle c ms sg ixd pid ms.length) (es : List (Passed ms)) : List MetaEntry :=
  es.map fun e => (b.slotPtr e.1.val, e.2)

abbrev viewsOf (b : TxSlotBundle c ms sg ixd pid ms.length) (es : List (Passed ms)) : List AccountView :=
  es.map fun e => b.slotPtr e.1.val

/-- The tables of the call, from the stack pointer up: the instruction, the metas, the accounts. -/
abbrev layoutOf (b : TxSlotBundle c ms sg ixd pid ms.length) (s : SvmState) (es : List (Passed ms))
    (groups count : Ptr) : CpiBufLayout := metasFirstLayout s.stackSp (metasOf b es) (viewsOf b es) groups count

/-- `s` as it is above the tables. -/
abbrev aboveTables (s : SvmState) (n : Nat) : SvmState :=
  { s with stackSp := s.stackSp + UInt64.ofNat (40 + 16 * n + 56 * n) }

theorem Ready.system_unlinked (R : Ready b s) {a : AccountView} (system : accKey s a = systemProgId) :
    pubkeyToBytes (accKey s a) ∉ s.linkedCalleeProgs := system ▸ R.unlinked.2

/-- **A call to a program that is not linked succeeds when that program accepts it.** `s` is the state after the
instruction data
was written, the tables go to the stack pointer of `s`. `accepts` is asked for the state `u` in which the call is made.
The accounts are distinct, and the call asks for no right that the transaction or the signer seeds do not give. -/
theorem Ready.builtin_call (R : Ready b s) (full : b.nonDup j = true)
    (unlinked : pubkeyToBytes (accKey s (b.slotPtr j.val)) ∉ s.linkedCalleeProgs) {es : List (Passed ms)} {groups
      count : Ptr}
    {ix : LeanSVM.ByteSlice} (low : 0 < s.stackSp.toNat)
    (fit : s.stackSp.toNat + (40 + 16 * es.length + 56 * es.length) ≤ STACK_MEM_HI.toNat) (few : es.length ≤ 255)
    (small : s.txDataAllocated.toNat + 10240 * es.length ≤ MAX_TX_DATA_ALLOC.toNat)
    (distinct : (es.map fun e => b.key e.1).Nodup)
    (granted : ∀ e ∈ es, e.2.1 ≤ 1 ∧ e.2.2 ≤ 1 ∧ Granted b e.1 (e.2.1 != 0) false)
    (seeds : ∀ u : SvmState, CpiScratchFrame s.stackSp (aboveTables s es.length).stackSp (aboveTables s es.length) u →
      cpiSignerSeedsValid u.mem ((layoutOf b s es groups count).call.inv u) = true)
    (signs : ∀ e ∈ es, e.2.2 ≠ 0 → b.key e.1 ∈ sg ∨ ∀ u : SvmState,
      CpiScratchFrame s.stackSp (aboveTables s es.length).stackSp (aboveTables s es.length) u →
      cpiSignedBySeeds u.mem u.callerProgramId (AccountView.keyPtr (b.slotPtr e.1.val)) groups count = true)
    (accepts : ∀ u : SvmState, CpiScratchFrame s.stackSp (aboveTables s es.length).stackSp (aboveTables s es.length) u →
      CpiInvokeSpec (aboveTables s es.length) u (layoutOf b s es groups count).call (b.slotPtr j.val) ix (metasOf b es)
        (viewsOf b es) →
      cpiPrivilegesValid u.mem ((layoutOf b s es groups count).call.inv u) = true → u.rent = s.rent →
      ∃ prop, cpiDataLensValid u.mem prop ((layoutOf b s es groups count).call.inv u)
          (cpiActiveInfos u.mem ((layoutOf b s es groups count).call.inv u)) = true ∧
        s.cpiHandler u.mem ((layoutOf b s es groups count).call.inv u) = (0, prop) ∧
        cpiLamportsBalanced u.mem prop ((layoutOf b s es groups count).call.inv u) = true) :
    ∃ t, (writeMetasList (layoutOf b s es groups count).metasPtr (metasOf b es) >>= fun _ =>
      writeInfosList (layoutOf b s es groups count).infosPtr (viewsOf b es) >>= fun _ =>
      CPI.writeInstruction s.stackSp (AccountView.keyPtr (b.slotPtr j.val)) (layoutOf b s es groups count).metasPtr
        (UInt64.ofNat (metasOf b es).length) ix.ptr ix.len >>= fun _ => do
          let rc ← sysInvokeSignedC s.stackSp (layoutOf b s es groups count).infosPtr
            (UInt64.ofNat (viewsOf b es).length) groups count
          SolanaM.require (rc == 0) rc) s = .ok () t ∧
      (STACK_MEM_LO.toNat ≤ s.stackSp.toNat → StackKept (aboveTables s es.length) t) := by
  let L := layoutOf b s es groups count
  let s₀ := aboveTables s es.length
  let reserve : UInt64 := UInt64.ofNat (40 + 16 * es.length + 56 * es.length)
  have top : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have high : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have size : reserve.toNat = 40 + 16 * es.length + 56 * es.length := Nat.mod_eq_of_lt (by omega)
  have metasLen : (metasOf b es).length = es.length := List.length_map _
  have viewsLen : (viewsOf b es).length = es.length := List.length_map _
  have above : s₀.stackSp.toNat = s.stackSp.toNat + reserve.toNat :=
    u64_add_toNat_noWrap (by
      change s.stackSp.toNat + reserve.toNat < _
      omega)
  have budget : CpiScratchBudget s₀ reserve s.stackSp := by
    refine ⟨⟨by omega, by omega⟩, UInt64.lt_iff_toNat_lt.mpr (by omega), ?_⟩
    apply UInt64.toNat_inj.mp
    rw [u64_sub_toNat_noWrap (by omega)]
    omega
  have start : CpiScratchFrame s.stackSp s₀.stackSp s₀ s :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, rfl⟩
  have room : 40 + 16 * (metasOf b es).length + 56 * (viewsOf b es).length ≤ reserve.toNat := by
    rw [metasLen, viewsLen]
    omega
  have fits : L.Fits s.stackSp s₀.stackSp := budget.fits_metasFirst room (metasLen ▸ few) (viewsLen ▸ few)
  have slot (e : Passed ms) (h : e ∈ es) := R.slot (granted e h).2.2.full
  have windows : ∀ a ∈ L.views, AccWindow a := fun a h => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    exact (slot e he).2.2
  have entryWindows : ∀ e ∈ L.entries, AccWindow e.1 := fun a h => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    exact (slot e he).2.2
  have plain : CpiInvokeAuto.PlainWrites s L.entries := fun a h => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    by_cases read : e.2.1 = 0
    · exact Or.inl read
    · have G := (granted e he).2.2
      rw [show (e.2.1 != 0) = true from bne_iff_ne.mpr read] at G
      exact Or.inr (R.notProgram G)
  obtain ⟨sM, writeM⟩ := writeMetasList_ok L.entries L.metasPtr s (by
    have e40 : L.metasPtr.toNat = s.stackSp.toNat + 40 := u64_add_ofNat_toNat_noWrap (k := 40) (by omega)
    have count : L.entries.length = es.length := metasLen
    omega) entryWindows plain
  obtain ⟨sI, writeI⟩ := writeInfosList_ok L.views L.infosPtr sM
  obtain ⟨u, writeX⟩ := writeInstruction_ok L.ixPtr (AccountView.keyPtr (b.slotPtr j.val)) L.metasPtr
    (UInt64.ofNat L.entries.length) ix.ptr ix.len sI
  have caller : SameCaller 0 s u := ((keeps_writeMetasList _ _ _ _ _ writeM).trans
    (keeps_writeInfosList _ _ _ _ _ writeI)).trans (keeps_writeInstruction _ _ _ _ _ _ _ _ _ writeX)
  have e40 : (40 : UInt64).toNat = 40 := rfl
  have infosAt : (UInt64.ofNat (40 + 16 * (metasOf b es).length)).toNat = 40 + 16 * es.length := by
    rw [metasLen]
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨wire, metasAt, scratch, -⟩ := budget.marshal_metasFirst_within (wM := 16 * L.entries.length)
    (wI := 56 * L.views.length) (wAll := reserve.toNat) (b.slotPtr j.val) ix fits start windows rfl rfl rfl rfl rfl
    (Nat.le_refl _) (by omega) (by
      change 40 + 16 * (metasOf b es).length ≤ _
      omega) (by
      change (UInt64.ofNat (40 + 16 * (metasOf b es).length)).toNat + 56 * (viewsOf b es).length ≤ _
      omega) writeM writeI writeX
  have flags := CpiMarshalForward.marshalLayout_metaFlags .metasFirst L (b.slotPtr j.val) ix fits windows start
    (fun a h => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
      exact ⟨(granted e he).1, (granted e he).2.1⟩) (bind_unit_ok writeM (bind_unit_ok writeI writeX))
  have count_ : (L.call.inv u).metasLen.toNat = L.entries.length := by
    have h := congrArg List.length wire.metas
    rwa [decodeCpiMetas_length, metas_length] at h
  have direct : (cpiModeOf u (L.call.inv u) == .committed) = false := by
    have key : memReadBytes u.mem (L.call.inv u).progKeyPtr 32 = pubkeyToBytes (accKey s (b.slotPtr j.val)) := by
      rw [wire.programPtr]
      have window := (R.slot full).2.2
      have at_ : (AccountView.keyPtr (b.slotPtr j.val)).toNat = (b.slotPtr j.val).toNat + 8 :=
        keyPtr_toNat_of_lt (by
          have := window.2
          omega)
      have w1 := window.1
      have w2 := window.2
      refine (memReadBytes_32_eq_pubkeyToBytes u _).trans (congrArg pubkeyToBytes ?_)
      refine readPubkey_eq_of_memEqRange (s2 := s) (by
        have e32 : (32 : UInt64).toNat = 32 := rfl
        omega) fun x hx => wire.above x ?_
      have := hx.1
      change s₀.stackSp.toNat ≤ _
      omega
    unfold cpiModeOf
    rw [key, caller.linked, ite_eq_right (by
      rw [List.contains_iff_mem]
      exact unlinked)]
    rfl
  obtain ⟨t, call, -, -, frame⟩ := CpiMarshalForward.of_wire_forward (reserve := reserve.toNat) (err := id) wire
    (by omega) scratch.sp scratch.slot scratch.txAlloc budget.spBounds (by
      change s.stackSp ≠ 0
      intro zero
      rw [zero] at low
      exact Nat.lt_irrefl _ low)
    (fun _ => metasAt ▸ budget.off_ne_zero (k := 40) (by omega))
    (fun _ => budget.off_ne_zero (k := UInt64.ofNat (40 + 16 * (metasOf b es).length)) (by omega))
    (seeds u scratch) (by
      rw [metasAt, count_]
      exact flags) (metasLen ▸ few) (viewsLen ▸ few) entryWindows windows
    (by
      have keys : (viewsOf b es).map (accKey s₀) = es.map fun e => b.key e.1 := by
        rw [List.map_map]
        exact List.map_congr_left fun e h => (slot e h).1
      change ((viewsOf b es).map (accKey s₀)).Nodup
      rw [keys]
      exact distinct)
    (fun a h => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
      obtain ⟨found, writes, signed⟩ := R.rights (granted e he).2.2
      refine ⟨_, List.mem_map.mpr ⟨e, he, rfl⟩, rfl, found, fun w => writes (bne_iff_ne.mpr w), fun g => ?_⟩
      exact (signs e he g).imp signed fun f => f u scratch)
    (fun some_ => by
      rw [caller.baseline R.baseline] at some_
      cases some_)
    (fun privileges => by
      obtain ⟨prop, lens, answer, balanced⟩ := accepts u scratch wire privileges caller.rent
      refine ⟨prop, lens, answer, balanced, ?_⟩
      have active := active_length u.mem (L.call.inv u)
      have infos : (L.call.inv u).infos.length = es.length := by
        rw [wire.infos, expectedCpiInfosList_length]
        exact viewsLen
      rw [infos] at active
      have grows := Nat.le_trans (growth_le u.mem prop (L.call.inv u) _ (Nat.le_trans active few))
        (Nat.mul_le_mul_left _ active)
      have max : MAX_TX_DATA_ALLOC.toNat = 20971520 := rfl
      have sum := u64_add_toNat_noWrap (a := s₀.txDataAllocated) (b := cpiTotalDataIncrease u.mem prop (L.call.inv u)
        (cpiActiveInfos u.mem (L.call.inv u))) (by
          change s.txDataAllocated.toNat + _ < _
          omega)
      have now : s₀.txDataAllocated.toNat = s.txDataAllocated.toNat := rfl
      exact ⟨UInt64.le_iff_toNat_le.mpr (by
        omega), UInt64.le_iff_toNat_le.mpr (by
        omega)⟩)
    (callerSlots := fun a h => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
      exact (slot e he).2.1)
  refine ⟨t, bind_unit3_ok writeM writeI writeX call, fun room x low' high' => ?_⟩
  have low' : s₀.stackSp.toNat ≤ x.toNat := low'
  refine frame.mem x fun h => ?_
  rcases h with below | writes
  · exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le below low')
  · unfold writableByte at writes
    rw [stack_unwritable (Nat.le_trans room (by omega)) high' fun info h => ?_] at writes
    · cases writes
    · rw [wire.infos] at h
      obtain ⟨n, hn, a, ha, rfl⟩ := mem_infosList _ _ h
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
      have info := b.slot_info (granted e he).2.2.full
      have hn : n < es.length := Nat.lt_of_lt_of_eq hn viewsLen
      have p1 : (L.infosPtr).toNat = s.stackSp.toNat + 40 + 16 * es.length := by
        refine (u64_add_toNat_noWrap (by
          rw [infosAt]
          omega)).trans ?_
        rw [infosAt, Nat.add_assoc]
      have p2 := u64_add_ofNat_toNat_noWrap (a := L.infosPtr) (k := 56 * n) (by omega)
      have p3 := u64_add_ofNat_toNat_noWrap (a := L.infosPtr + UInt64.ofNat (56 * n)) (k := 16) (by omega)
      have q (o : UInt64) (ho : o.toNat ≤ 88) : (b.slotPtr e.1.val + o).toNat = (b.slotPtr e.1.val).toNat + o.toNat :=
        u64_add_toNat_noWrap (by omega)
      have q1 := q ABI.accLamportsOffset (by decide)
      have q3 := ownerPtr_toNat_of_lt (a := b.slotPtr e.1.val) (by omega)
      have q4 := dataPtr_toNat_of_lt (a := b.slotPtr e.1.val) (by omega)
      have e72 : ABI.accLamportsOffset.toNat = 72 := rfl
      have q2 := u64_add_ofNat_toNat_noWrap (a := b.slotPtr e.1.val + ABI.accLamportsOffset) (k := 8) (by omega)
      change STACK_MEM_HI.toNat ≤ (b.slotPtr e.1.val + ABI.accLamportsOffset).toNat ∧
        STACK_MEM_HI.toNat ≤ (b.slotPtr e.1.val + ABI.accLamportsOffset + UInt64.ofNat 8).toNat ∧
        STACK_MEM_HI.toNat ≤ (AccountView.ownerPtr (b.slotPtr e.1.val)).toNat ∧
        STACK_MEM_HI.toNat ≤ (AccountView.dataPtr (b.slotPtr e.1.val)).toNat ∧
        (L.infosPtr + UInt64.ofNat (56 * n) + UInt64.ofNat 16).toNat + 8 ≤ x.toNat
      omega

end LeanSVM.Verify.SystemCall

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.SystemCall."
