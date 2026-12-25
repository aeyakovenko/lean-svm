import LeanSVM.Verify.TransactionHandlerCall
import LeanSVM.Verify.PromiseWords

/-!
`Handler.works_of_call_step` is not vacuous for a program that is neither System nor SPL Token: a handler that calls
such a program, a behaviour `callee` of that program that accepts exactly this call and satisfies `CpiPolicyNested`,
the premise about the call step proved, and a step of the transaction model on a concrete chain that records the call.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.TransactionHandlerWorksTest

open LeanSVM LeanSVM.Verify ConstructiveChainAuto TxForward HandlerContract
open LeanSVM.Verify.Query LeanSVM.Verify.CallRecord LeanSVM.Verify.DslBoundCpiExt
open LeanSVM.Verify.VerifiedHandler (prefixIndex)
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.VerifiedHandler

private def programId : Pubkey := ⟨1, 0, 0, 0⟩
private def calleeId : Pubkey := ⟨99, 0, 0, 0⟩

/-- The program in slot 0 gets the one data byte 7 and no account. -/
def pingCall : BoundCpiSpecExt (Fin 1) Unit Unit :=
  BoundCpiSpecExt.unsigned (.const calleeId) 0 40 8 (fun _ _ _ => IxBytes.u8 7 IxBytes.nil)
    (fun _ _ _ => BoundEntries.nil)

def ping (_ : UInt64) : Handler 0 (Fin 1) 0 Unit Unit where
  targets := Fin.elim0
  specs := []
  errAlias := Err.invalidAccountData
  read := Query.pure ()
  compute := fun _ _ => Pure.pure ()
  fields := Fin.elim0
  event := fun _ _ _ => ⟨8, 0, 0, 0, 0⟩
  after := fun a slot b p => pingCall.toAfter a slot b p

/-- What the called program does: it accepts its own call with data 7 and no account, and changes nothing. -/
def callee : VerifyCpiHandler := fun mem inv =>
  if memReadBytes mem inv.progKeyPtr 32 = pubkeyToBytes calleeId ∧ inv.dataLen = 1 ∧ mem inv.dataPtr = 7 ∧
      inv.infos = [] then (0, mem)
  else defaultCpiHandler mem inv

private theorem word (mem : UInt64 → UInt8) (p : UInt64) (same : memReadBytes mem p 32 = pubkeyToBytes calleeId) :
    memReadU64 mem p = 99 ∧ memReadU64 mem (p + 8) = 0 ∧ memReadU64 mem (p + 16) = 0 ∧
      memReadU64 mem (p + 24) = 0 := by
  rw [memReadBytes_32_eq_pubkeyToBytes_mem] at same
  have key := pubkeyToBytes_injective same
  exact ⟨congrArg Pubkey.w0 key, congrArg Pubkey.w1 key, congrArg Pubkey.w2 key, congrArg Pubkey.w3 key⟩

theorem callee_policy (pid : Pubkey) : CpiPolicyNested pid callee := by
  refine ⟨fun mem inv known => ?_, fun mem mem' inv other self run => ?_⟩
  · refine ite_eq_right fun accepted => ?_
    obtain ⟨w0, w1, w2, w3⟩ := word mem _ accepted.1
    rcases known with ⟨system, -⟩ | ⟨spl, -⟩
    · have zero : memIsZero32 mem inv.progKeyPtr = true := system
      simp only [memIsZero32, w0, w1, w2, w3] at zero
      exact absurd zero (by decide)
    · exact absurd (spl.1.symm.trans w0) (by decide)
  unfold callee at run
  split at run
  · cases run
    exact ⟨fun _ _ => rfl, fun _ _ _ _ _ _ _ => Nat.le_refl _, fun _ _ _ _ => rfl,
      fun _ _ _ notOurs ours _ _ => absurd ours notOurs⟩
  · exfalso
    have fails : (defaultCpiHandler mem inv).1 = 1 := by
      by_cases builtin : isSplTokenV1Inv mem inv ∨ isSystemProgInv mem inv
      · exact defaultCpiHandler_unmodelled_fails builtin other
      have system : ((memReadU64 mem inv.progKeyPtr ||| memReadU64 mem (inv.progKeyPtr + 8) |||
          memReadU64 mem (inv.progKeyPtr + 16) ||| memReadU64 mem (inv.progKeyPtr + 24)) == 0) = false := by
        refine Bool.eq_false_iff.mpr fun yes => builtin (Or.inr ?_)
        exact yes
      have spl : (memReadU64 mem inv.progKeyPtr == 0x93a165d7e1f6dd06 &&
          memReadU64 mem (inv.progKeyPtr + 8) == 0xac79ebce46e1cbd9 &&
          memReadU64 mem (inv.progKeyPtr + 16) == 0x91375b5fed85b41c &&
          memReadU64 mem (inv.progKeyPtr + 24) == 0xa900ff7e85f58c3a) = false := by
        refine Bool.eq_false_iff.mpr fun yes => builtin (Or.inl ?_)
        simp only [Bool.and_eq_true, beq_iff_eq] at yes
        exact ⟨yes.1.1.1, yes.1.1.2, yes.1.2, yes.2⟩
      unfold defaultCpiHandler
      split
      · rfl
      simp only [system, spl, Bool.false_eq_true, ↓reduceIte]
    rw [run] at fails
    exact absurd (show (0 : UInt64) = 1 from fails) (by decide)

private def metas : List TxAccMeta := [⟨calleeId, false⟩]

private def program : ChainAcct :=
  { key := calleeId, owner := ⟨2, 0, 0, 0⟩, lamports := 1, data := ByteArray.empty, executable := true }

private def start : Chain :=
  { slot := 100
    accts := fun k => [program].find? (·.key == k)
    keysConsistent := fun k a found => by
      have := List.find?_some found
      exact beq_iff_eq.mp this }

private def packet : ByteArray := ByteArray.empty

private def deployment : Deployment :=
  { progId := programId, entrypoint := Handler.entry ping getClockSlot 1, isOffCurve := fun _ => False,
    isProgPda := fun _ => False, userSigns := fun _ => True, pdaSigns := fun _ => False }

private theorem count : 1 ≤ metas.length := by decide

private theorem bounds : AgaveTxBounds start metas [] packet := by
  unfold AgaveTxBounds
  decide +kernel

private theorem sized : Handler.WellSized pingCall :=
  { ixAligned := by decide
    ixFits := fun _ _ _ => by
      change 1 ≤ 8
      decide
    aligned := by decide
    sized := fun _ _ _ => by
      change 40 ≤ 40
      decide
    room := fun _ _ _ => by
      change STACK_MEM_LO.toNat + 8 + 0 + 40 ≤ (STACK_MEM_HI - 40).toNat
      decide }

/-- The call step succeeds in every state that `works` can reach with this callee. -/
private theorem call_step (s : SvmState)
    (at_ : Handler.AtCall (canonical bounds deployment.progId) [] [] callee [] (fun _ _ => none) s) :
    ∃ done, pingCall.toAfter () start.slot ()
      (trailingCursor (canonical bounds deployment.progId) (prefixIndex 1 count) 1) s = .ok () done := by
  let b : TxSlotBundle start metas [] packet programId metas.length := canonical bounds programId
  let p : Query.Cursor (Fin 1) := trailingCursor b (prefixIndex 1 count) 1
  have own : b.nonDup (prefixIndex 1 count 0) = true := by decide +kernel
  have memory : MemStackOr b.sPre s (TxCommitFrame.dirtyData b []) := at_.memory
  have key : accKey s (p.slot 0) = calleeId := by
    have here := (b.slot_hdr_info_of_unchanged own (b.hdr_unchanged_of_inDirtyDataSlots memory own)).1
    refine here.trans ?_
    decide +kernel
  have above : ACC_MEM_LO.toNat ≤ (p.slot 0).toNat ∧ (p.slot 0).toNat + 88 ≤ 2 ^ 64 := by
    have info := b.slot_info own
    exact ⟨info.1, by
      have := info.2
      change (b.slotPtr (prefixIndex 1 count 0).val).toNat + 88 ≤ 2 ^ 64
      omega⟩
  have stack : s.stackSp = STACK_MEM_HI - 40 := at_.stack
  have target : requireProgTarget (p.slot 0) (.const calleeId) p Err.incorrectProgramId s = .ok () s :=
    (requireProgTarget_ok_iff ..).mpr ⟨rfl, key⟩
  let s1 : SvmState := { s with stackSp := s.stackSp - 8 }
  have first : stackAlloc 8 s = .ok (s.stackSp - 8) s1 := stackAlloc_ok_ext s 8 (by decide)
  have bufNat : (s.stackSp - 8).toNat = STACK_MEM_HI.toNat - 48 := by
    rw [stack]
    decide
  let data := IxBytes.u8 7 IxBytes.nil
  have len : data.byteLen = 1 := rfl
  have high : STACK_MEM_HI.toNat < 2 ^ 63 := by decide
  have big : 4096 ≤ STACK_MEM_HI.toNat := by decide
  obtain ⟨u, emitted, bytes, kept, sp, handler, -, -, -, -, -, alloc, -⟩ :=
    IxBytes.write_spec (s.stackSp - 8) 0 data (Pure.pure ()) s1 (by
      rw [u64_add_0, len]
      omega) (by
      rw [len]
      decide)
  have unchanged : u.linkedCalleeProgs = [] ∧ u.cpiBaselineMem = none ∧ u.txDataAllocated = 0 := by
    have written : data.emit (s.stackSp - 8) 0 (Pure.pure ()) s1 = .ok () u := emitted
    cases written
    exact ⟨at_.linked, at_.baseline, at_.allocated⟩
  have uStack : u.stackSp = s.stackSp - 8 := sp
  have uNat : u.stackSp.toNat = STACK_MEM_HI.toNat - 48 := by rw [uStack, bufNat]
  have byte : u.mem (s.stackSp - 8) = 7 := by
    rw [u64_add_0, len] at bytes
    have one := congrArg (fun l : List UInt8 => l.head?) bytes
    simpa [memReadBytes, data, IxBytes.toBytes, IxBytes.u8, IxBytes.nil, ixAtomsToBytes, IxAtom.toBytes] using one
  obtain ⟨v, t, run, -⟩ := CpiInvokeAuto.CpiMarshalForward.invokeSigned_forward (reserve := 40) (s := u)
    (program := p.slot 0) (ix := ⟨s.stackSp - 8, 1⟩) (entries := []) (views := []) (groups := 0) (count := 0)
    (by decide) (by decide) ⟨by
      change 40 ≤ u.stackSp.toNat
      omega, by omega⟩ (UInt64.lt_iff_toNat_lt.mpr (by
      change 40 < u.stackSp.toNat
      omega)) (by decide) (by decide) (fun _ no => nomatch no) (fun _ _ => rfl) (fun _ no => nomatch no)
    (fun _ no => nomatch no) List.nodup_nil (fun _ _ _ no => nomatch no) (fun w _ same _ some_ => by
      rw [same, unchanged.2.1] at some_
      cases some_) (fun w wire => by
      intro _
      refine ⟨w.mem, ?_, ?_, ?_, ?_⟩
      all_goals
        have infos : ((CpiInvokeAuto.callArgs (u.stackSp - 40) [] [] 0 0).inv w).infos = [] := wire.infos
        have active : cpiActiveInfos w.mem ((CpiInvokeAuto.callArgs (u.stackSp - 40) [] [] 0 0).inv w) = [] := by
          unfold cpiActiveInfos
          rw [infos]
          rfl
      · rw [active]
        rfl
      · have program : memReadBytes w.mem (p.slot 0).keyPtr 32 = pubkeyToBytes calleeId := by
          rw [memReadBytes_32_eq_pubkeyToBytes_mem]
          refine congrArg pubkeyToBytes (Eq.trans ?_ key)
          have at8 : (p.slot 0).keyPtr.toNat = (p.slot 0).toNat + 8 := keyPtr_toNat_of_lt (by omega)
          have low : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
          have mid : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = s.mem x := by
            intro x high_
            have h8 : (s.stackSp - 8).toNat + 1 ≤ ACC_MEM_LO.toNat := by
              rw [bufNat]
              have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
              omega
            refine kept x (Or.inr ?_)
            rw [u64_add_0, len]
            omega
          refine readPubkey_eq_of_memEqRange (by omega) fun x inside => ?_
          have := inside.1
          exact (wire.above x (by omega)).trans (mid x (by omega))
        have handler_ : u.cpiHandler = callee := handler.trans at_.handler
        rw [handler_]
        unfold callee
        refine ite_eq_left ⟨by
          rw [wire.programPtr]
          exact program, wire.dataLen, by
          rw [wire.dataPtr]
          refine (wire.above _ ?_).trans byte
          change u.stackSp.toNat ≤ (s.stackSp - 8).toNat
          rw [uStack]
          exact Nat.le_refl _, infos⟩
      · intro _ linked committed
        have direct : cpiModeOf w ((CpiInvokeAuto.callArgs (u.stackSp - 40) [] [] 0 0).inv w) = .direct := by
          unfold cpiModeOf
          rw [linked, unchanged.1]
          rfl
        rw [direct] at committed
        exact absurd committed (by decide)
      · rw [active]
        change u.txDataAllocated ≤ u.txDataAllocated + 0 ∧ u.txDataAllocated + 0 ≤ MAX_TX_DATA_ALLOC
        rw [unchanged.2.2]
        exact ⟨by decide, by decide⟩) (fun _ no => nomatch no)
  refine ⟨t, ?_⟩
  change pingCall.toAfter () start.slot () p s = .ok () t
  have body : pingCall.toAfter () start.slot () p s =
      (requireProgTarget (p.slot 0) (.const calleeId) p Err.incorrectProgramId >>= fun _ =>
        stackAlloc 8 >>= fun buf => data.emit buf 0
          (CpiInvokeAuto.invokeSigned 40 (p.slot 0) ⟨buf, data.len⟩ [] [] 0 0)) s := by
    unfold BoundCpiSpecExt.toAfter invokeBoundExt
    simp only [pingCall, BoundCpiSpecExt.unsigned, invokeBody_eq_invokeSigned]
    rfl
  rw [body, CheckedDispatch.bind_ok target, CheckedDispatch.bind_ok first]
  have step : data.emit (s.stackSp - 8) 0
      (CpiInvokeAuto.invokeSigned 40 (p.slot 0) ⟨s.stackSp - 8, data.len⟩ [] [] 0 0) s1 =
      CpiInvokeAuto.invokeSigned 40 (p.slot 0) ⟨s.stackSp - 8, 1⟩ [] [] 0 0 u := by
    have written : data.emit (s.stackSp - 8) 0 (Pure.pure ()) s1 = .ok () u := emitted
    cases written
    rfl
  exact step.trans run

/-- On a chain with that program the handler's instruction is a step of the transaction model, and it made one call. -/
theorem works : ∃ made c', EntryStep deployment start (.ours metas [] packet [made]) c' := by
  have signed : ExtendedSignerOk deployment.isOffCurve deployment.userSigns deployment.pdaSigns [] :=
    fun _ no => nomatch no
  have done := Handler.works_of_call_step (c := start) (ms := metas) (sg := []) (ix := packet) ping
    (fun _ _ _ _ => by
      refine ⟨?_, fun i => i.elim0⟩
      exact fun i => i.elim0)
    ((ping start.slot).toVerifiedHandlerN.bounded (fun _ no => nomatch no) (fun _ _ _ _ => trivial))
    (spec := pingCall) (when_ := fun _ _ _ => true) sized (fun _ _ _ _ => rfl) (dupErr := 1)
    deployment (cpi := callee) (linked := []) (returns := fun _ _ => none) (callee_policy _) unlinked_nil rfl signed
    bounds count (by decide) (by decide) (v := ()) (new := ()) (fun _ no => nomatch no) (fun _ no => nomatch no) rfl
    rfl (fun _ => call_step)
  obtain ⟨calls, c', step, called, -⟩ := done
  obtain ⟨made, one, -⟩ := called
  exact ⟨made, c', one ▸ step⟩

/-- The same callee accepts this call, whatever the chain: the premise `works_call` asks for can be met. -/
private theorem callee_accepts (c : Chain) : Accepts callee calleeId [7] [] c := by
  intro mem inv shown
  have length : inv.dataLen.toNat = 1 := by
    have size : ∀ (n : Nat) (q : Ptr), (memReadBytes mem q n).length = n := fun n => by
      induction n with
      | zero => exact fun _ => rfl
      | succ n ih => exact fun q => congrArg (· + 1) (ih (q + 1))
    exact (size _ _).symm.trans (congrArg List.length shown.data)
  have one : inv.dataLen = 1 := UInt64.toNat_inj.mp length
  have byte : mem inv.dataPtr = 7 := by
    have := shown.data
    rw [length] at this
    exact (List.cons.inj this).1
  have none_ : inv.infos = [] := List.map_eq_nil_iff.mp shown.infos
  have active : cpiActiveInfos mem inv = [] := by
    unfold cpiActiveInfos
    rw [none_]
    rfl
  refine ⟨mem, ite_eq_left ⟨shown.program, one, byte, none_⟩, ?_, ?_, ?_⟩
  · rw [active]
    rfl
  · unfold cpiCommittedWritebackOk
    rw [active]
    simp [cpiLamportsSumDedup]
  · rw [active]
    exact Nat.zero_le _

/-- `works` again, from `works_call`: no premise about the call step. -/
theorem works_from_accepts : ∃ made c', EntryStep deployment start (.ours metas [] packet [made]) c' := by
  have signed : ExtendedSignerOk deployment.isOffCurve deployment.userSigns deployment.pdaSigns [] :=
    fun _ no => nomatch no
  have done := Handler.works_call (c := start) (ms := metas) (sg := []) (ix := packet) ping
    (fun _ _ _ _ => by
      refine ⟨?_, fun i => i.elim0⟩
      exact fun i => i.elim0)
    ((ping start.slot).toVerifiedHandlerN.bounded (fun _ no => nomatch no) (fun _ _ _ _ => trivial))
    (spec := pingCall) (when_ := fun _ _ _ => true) sized (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (dupErr := 1)
    deployment (cpi := callee) (linked := []) (returns := fun _ _ => none)
    (callee_policy _) unlinked_nil rfl signed bounds count (by decide) (by decide) (v := ()) (new := ())
    (fun _ no => nomatch no) (fun _ no => nomatch no) rfl rfl
    (fun _ => ⟨by decide +kernel, List.nodup_nil, fun _ no => (nomatch no), fun _ no => (nomatch no)⟩)
    (fun _ c₁ _ => callee_accepts c₁)
  obtain ⟨calls, c', step, called, -⟩ := done
  obtain ⟨made, one, -⟩ := called
  exact ⟨made, c', one ▸ step⟩

/-! ### A target read from account data (`kept`) -/

/-- A key at offset 40 is kept by writes at 8 and 16, and not by a write at 64 or by one to the bytes it starts in. -/
theorem field_kept : (TargetKey.field (0 : Fin 1) 40).apartFrom 0 [8, 16, 72] = true ∧
    (TargetKey.field (0 : Fin 1) 40).apartFrom 0 [64] = false ∧
    (TargetKey.field (0 : Fin 1) 40).apartFrom 0 [40] = false := by decide

/-! ### A program named by an account field, and an `Allowed d → d.ok` -/

/-- As `pingCall`, for the program whose key is at the start of account 1. -/
def fieldCall : BoundCpiSpecExt (Fin 2) Unit Unit :=
  BoundCpiSpecExt.unsigned (.field 1 0) 0 40 8 (fun _ _ _ => IxBytes.u8 7 IxBytes.nil) (fun _ _ _ => BoundEntries.nil)

def fieldPing (_ : UInt64) : Handler 0 (Fin 2) 0 Unit Unit where
  targets := Fin.elim0
  specs := [(1, { minSize := 32 })]
  errAlias := Err.invalidAccountData
  read := Query.pure ()
  compute := fun _ _ => Pure.pure ()
  fields := Fin.elim0
  event := fun _ _ _ => ⟨8, 0, 0, 0, 0⟩
  after := fun a slot b p => fieldCall.toAfter a slot b p

private theorem field_sized : Handler.WellSized fieldCall :=
  { ixAligned := by decide
    ixFits := fun _ _ _ => by
      change 1 ≤ 8
      decide
    aligned := by decide
    sized := fun _ _ _ => by
      change 40 ≤ 40
      decide
    room := fun _ _ _ => by
      change STACK_MEM_LO.toNat + 8 + 0 + 40 ≤ (STACK_MEM_HI - 40).toNat
      decide }

/-- What a call of `fieldPing` asks: two different accounts, the second with room for a key, the first the program
that the key names, and that program accepts the data 7 and no account. -/
structure Allowed (d : Attempt (Handler.entry fieldPing getClockSlot 1) 7 2) : Prop where
  unique : ((d.metas.take 2).map TxAccMeta.key).Nodup
  holds : ∀ p ∈ (fieldPing d.c.slot).specs,
    p.2.Sat (trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 2 d.enough) 2) p.1
  program : (trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 2 d.enough) 2).key 0 =
    fieldCall.target.eval (trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 2 d.enough) 2)
  accepts : ∀ c, Accepts d.cpi (fieldCall.target.eval
    (trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 2 d.enough) 2)) [7] [] c

/-- An allowed call succeeds: `works_call` ends with the run on the start of the attempt. -/
theorem allowed_ok (d : Attempt (Handler.entry fieldPing getClockSlot 1) 7 2) (allowed : Allowed d) : d.ok := by
  have inside := (allowed.holds _ (List.Mem.head _)).fits (off := 0) (w := 32) (by decide) (by decide)
  have done := Handler.works_call (c := d.c) (ms := d.metas) (sg := d.sg) (ix := d.ix) fieldPing
    (fun _ _ _ _ => by
      refine ⟨?_, fun i => i.elim0⟩
      exact fun i => i.elim0)
    ((fieldPing d.c.slot).toVerifiedHandlerN.bounded (fun p member => by
      simp only [fieldPing, List.mem_singleton] at member
      subst member
      exact ⟨trivial, trivial⟩) (fun _ _ _ _ => trivial))
    (spec := fieldCall) (when_ := fun _ _ _ => true) field_sized (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (dupErr := 1)
    ⟨d.pid, Handler.entry fieldPing getClockSlot 1, fun _ => False, fun _ => False, fun _ => True, fun _ => True⟩
    (cpi := d.cpi) (linked := d.linked) (returns := d.returns) d.policy d.unlinked rfl
    (fun _ _ => Or.inl ⟨trivial, not_false⟩) d.fits d.enough allowed.unique (Nat.zero_le _) (v := ()) (new := ())
    allowed.holds (fun _ no => nomatch no) rfl rfl
    (fun _ => ⟨allowed.program, List.nodup_nil, fun _ no => (nomatch no), fun _ no => (nomatch no)⟩)
    (fun _ c₁ _ => allowed.accepts c₁) (inside := inside)
  obtain ⟨_, _, _, _, _, post, run, -, -, accepted⟩ := done
  exact ⟨post, run, accepted⟩

private def vaultKey : Pubkey := ⟨5, 0, 0, 0⟩

private def holder : ChainAcct :=
  { key := vaultKey, owner := programId, lamports := 1, data := ByteArray.mk (pubkeyToBytes calleeId).toArray,
    executable := false }

private def fieldStart : Chain :=
  { slot := 100
    accts := fun k => [program, holder].find? (·.key == k)
    keysConsistent := fun k a found => by
      have := List.find?_some found
      exact beq_iff_eq.mp this }

private def fieldPacket : ByteArray := ByteArray.mk #[7]

private def attempt : Attempt (Handler.entry fieldPing getClockSlot 1) 7 2 :=
  { c := fieldStart, pid := programId, sg := [], ix := fieldPacket,
    metas := [⟨calleeId, false⟩, ⟨vaultKey, false⟩], cpi := callee, linked := [], returns := fun _ _ => none,
    enough := by decide,
    fits := by
      unfold AgaveTxBounds
      decide +kernel,
    opcode := by decide +kernel,
    policy := callee_policy _, unlinked := unlinked_nil }

/-- `Allowed` can be met, so the call succeeds on a concrete chain. -/
theorem attempt_ok : attempt.ok := by
  refine allowed_ok attempt ⟨by decide, fun p member => ?_, by decide +kernel, fun c => ?_⟩
  · simp only [fieldPing, List.mem_singleton] at member
    subst member
    refine ⟨fun no => (nomatch no), fun no => (nomatch no), trivial, fun _ => ?_, fun _ _ no => (nomatch no),
      fun _ _ no => (nomatch no), fun no => (nomatch no), fun _ no => (nomatch no)⟩
    decide +kernel
  · have key : fieldCall.target.eval (trailingInputs attempt.c attempt.metas attempt.sg attempt.ix attempt.pid
        (prefixIndex 2 attempt.enough) 2) = calleeId := by decide +kernel
    rw [key]
    exact callee_accepts c

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.TransactionHandlerWorksTest."

end LeanSVM.Verify.TransactionHandlerWorksTest
