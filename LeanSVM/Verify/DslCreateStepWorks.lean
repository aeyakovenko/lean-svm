import LeanSVM.Verify.DslCreateStep
import LeanSVM.Verify.DslCreateRecordWorks
import LeanSVM.Verify.DslPdaSignerApart
import LeanSVM.Verify.DslPdaSignerRun

/-!
# LeanSVM.Verify.DslCreateStepWorks

`CreateCall.run` succeeds when the chain allows the creation (`CreateCall.CanCreate`), from the state in which it
starts. For a whole instruction see `Handler.works_create`. What a successful run did is `CreateCall.ran`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify

open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.Query LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslPdaQuery LeanSVM.Verify.DslCreateRecord
open LeanSVM.Verify.SystemCall LeanSVM.Verify.CallAccepted LeanSVM.Verify.SplTokenSpecs
open LeanSVM.Verify.CpiCallerFrame LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslStageRunKit
open LeanSVM.Verify.CpiCallerTransport

namespace CreateCall
variable {ι α β : Type}

/-- What a creation needs, besides the checks and reads of the handler. -/
structure CanCreate (create : CreateCall ι α β) (x : Inputs ι) (sg : List Pubkey) (rent : RentSysvar) : Prop where
  /-- The new account is at the one address of its seeds. -/
  atItsAddress : create.address.matchesPda x = true
  /-- Seeds that are read from accounts or from the instruction lie inside them. -/
  seedsInside : create.address.bounded x
  system : x.key create.system = systemProgId
  signs : x.key create.payer ∈ sg
  different : x.key create.payer ≠ x.key create.address.account
  writable : x.writable create.payer = true ∧ x.writable create.address.account = true
  /-- Nothing is at the address yet, except perhaps lamports. -/
  unused : (x.acct create.address.account).owner = systemProgId ∧ (x.acct create.address.account).data.size = 0 ∧
    (x.acct create.address.account).executable = false
  /-- If the address lacks lamports, the payer has them. Only the System program can take them from the payer, and only
  if it is a wallet: an account of the System program without data. -/
  pays : (x.acct create.address.account).lamports.toNat < rentExemptMinBalance rent create.size.toNat →
    (x.acct create.payer).owner = systemProgId ∧ (x.acct create.payer).data.size = 0 ∧
    (x.acct create.payer).executable = false ∧ rentExemptMinBalance rent create.size.toNat ≤
      (x.acct create.address.account).lamports.toNat + (x.acct create.payer).lamports.toNat
  rent : UsualRent rent

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-! ### The seeds are where the calls change nothing -/

section Seeds
variable (b : TxSlotBundle c ms sg ix pid ms.length) (idx : ι → Fin ms.length)
  (full : ∀ i, b.nonDup (idx i) = true)

/-- Everything that lies in the address, owner or data of an account, or after the accounts, stays as it was. -/
private theorem not_moved {i k : Fin ms.length} (fullI : b.nonDup i = true) (fullK : b.nonDup k = true)
    (empty : (b.acct k).data.size = 0) {space : UInt64} (small : space.toNat ≤ 10240) {x : Ptr}
    (place : (∃ l, b.nonDup l = true ∧ ((b.slotPtr l.val).toNat + 8 ≤ x.toNat ∧ x.toNat < (b.slotPtr l.val).toNat + 72 ∨
        (b.slotPtr l.val).toNat + 88 ≤ x.toNat ∧ x.toNat < (b.slotPtr l.val).toNat + 88 + (b.acct l).data.size)) ∨
      (afterAccsPtr ACC_MEM_LO b.specs).toNat ≤ x.toNat) :
    ¬ Moved (b.slotPtr i.val) (b.slotPtr k.val) space x := by
  have boundsI := slot_bounds b fullI
  have boundsK := slot_bounds b fullK
  have i72 := SplTokenSpecs.ptr_add (b := b.slotPtr i.val) ABI.accLamportsOffset 72 (by omega)
  have k72 := SplTokenSpecs.ptr_add (b := b.slotPtr k.val) ABI.accLamportsOffset 72 (by omega)
  have k80 := SplTokenSpecs.ptr_add (b := b.slotPtr k.val) ABI.accDataLenOffset 80 (by omega)
  have kData := dataPtr_toNat_of_lt (a := b.slotPtr k.val) (by omega)
  have e8 : (8 : UInt64).toNat = 8 := rfl
  -- `x` is outside bytes 72 to 88 + 10240 of `k`, and outside bytes 72 to 80 of `i`.
  have apart (m : Fin ms.length) (hm : b.nonDup m = true) : x.toNat < (b.slotPtr m.val).toNat + 72 ∨
      (b.slotPtr m.val).toNat + 88 ≤ x.toNat ∧ (m = k → (b.slotPtr m.val).toNat + 88 + 10240 ≤ x.toNat) := by
    rcases place with ⟨l, hl, at_⟩ | after
    · by_cases same : l = m
      · subst same
        by_cases isK : l = k
        · subst isK
          omega
        · omega
      · have d := slots_apart b same hl hm
        omega
    · have listed : m.val < b.specs.length := (txAccSpecs_length c ms sg).symm ▸ m.isLt
      have valid := b.validInput
      have stride := nonDup_stride_ge valid listed (b.hNonDup m hm)
      have total := accOffsetNat_add_stride_le_total listed
      have here : (b.slotPtr m.val).toNat = _ := valid.accPtr_toNat (Nat.le_of_lt listed)
      have end_ := afterAccsPtr_toNat valid
      have cap : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      omega
  have one := apart i fullI
  have two := apart k fullK
  unfold Moved inSpan inSpanNat
  omega

private theorem key_not_data {dirty : List (Fin ms.length)} {x : Ptr} (key : CallerKeyByte ACC_MEM_LO b.specs x) :
    ¬ dirtyData b dirty x := by
  rintro ⟨j, _, fullJ, h⟩
  have listed : j.val < b.specs.length := (txAccSpecs_length c ms sg).symm ▸ j.isLt
  have bounds := slot_bounds b fullJ
  have data := dataPtr_toNat_of_lt (a := b.slotPtr j.val) (by omega)
  have len : (b.specs[j.val]'listed).dataLen.toNat = (b.acct j).data.size := by
    have valid := b.validInput.slotsValid j.val listed
    have notDup : (b.specs[j.val]'listed).isDup = false := b.hNonDup j fullJ
    unfold ValidAccSlot at valid
    simp only [notDup, Bool.false_eq_true, ↓reduceIte] at valid
    rw [valid.2.2.2.2.2.2.2.1.symm.trans (b.slot_info fullJ).2.2.2.2.2.2.1, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (slot_size_lt b j)]
  change inSpanNat (AccountView.dataPtr (b.slotPtr j.val)) ((b.acct j).data.size + 10240) x at h
  unfold inSpanNat at h
  rw [data] at h
  have cap : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have here : (accPtr ACC_MEM_LO b.specs j.val).toNat = (b.slotPtr j.val).toNat := rfl
  refine CallerHeaderByte.not_body b.validInput listed (b.hNonDup j fullJ) (.inr ?_) key.header
  rw [here, len, cap]
  exact ⟨h.1, Nat.lt_of_lt_of_eq h.2 (Nat.add_assoc _ _ _).symm⟩

private theorem ix_after : (afterAccsPtr ACC_MEM_LO b.specs).toNat + 8 = b.ixSlice.ptr.toNat ∧
    b.progIdPtr.toNat = b.ixSlice.ptr.toNat + ix.size := by
  have e8 : (8 : UInt64).toNat = 8 := rfl
  have bound := b.validInput.noWrap
  have after := afterAccsPtr_toNat b.validInput
  have len : (UInt64.ofNat ix.size).toNat = ix.size := b.ixSlice_len_toNat
  have start : b.ixSlice.ptr.toNat = (afterAccsPtr ACC_MEM_LO b.specs).toNat + 8 := by
    change (afterAccsPtr ACC_MEM_LO b.specs + 8).toNat = _
    rw [u64_add_toNat_noWrap (by omega), e8]
  refine ⟨start.symm, ?_⟩
  change (b.ixSlice.ptr + UInt64.ofNat ix.size).toNat = _
  rw [u64_add_toNat_noWrap (by omega), len]

include full in
/-- A seed reads alike in two memories that differ only where the calls of the creation write. -/
private theorem seed_same {payer target : ι} (empty : (b.acct (idx target)).data.size = 0) {space : UInt64}
    (small : space.toNat ≤ 10240) {m₁ m₂ : Ptr → UInt8} (same : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ Moved (b.slotPtr (idx payer).val) (b.slotPtr (idx target).val) space x → m₁ x = m₂ x)
    (item : PdaSeedItem ι) (fits : item.fits (Query.inputs c ms sg ix pid idx)) :
    item.SameIn (Query.slotCursor b idx) m₁ m₂ := by
  have e32 : (32 : UInt64).toNat = 32 := rfl
  have e8 : (8 : UInt64).toNat = 8 := rfl
  have after := ix_after b
  have afterLow := afterAccsPtr_toNat b.validInput
  have free {x : Ptr} := not_moved b (full payer) (full target) empty small (x := x)
  have field (i : ι) (off : UInt64) (n : Nat) (h : Query.Fits (Query.inputs c ms sg ix pid idx) i off n) :
      off.toNat + n ≤ (b.acct (idx i)).data.size ∧ (AccountView.dataPtr (b.slotPtr (idx i).val) + off).toNat =
        (b.slotPtr (idx i).val).toNat + 88 + off.toNat := by
    have bounds := slot_bounds b (full i)
    have h' : off.toNat + n ≤ (UInt64.ofNat (b.acct (idx i)).data.size).toNat := h
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (slot_size_lt b _)] at h'
    have data := dataPtr_toNat_of_lt (a := b.slotPtr (idx i).val) (by omega)
    exact ⟨h', by rw [u64_add_toNat_noWrap (by omega), data]⟩
  cases item with
  | none => trivial
  | u64Const _ => trivial
  | u64Ix off =>
    intro a ha
    have h' : off.toNat + 8 ≤ (UInt64.ofNat ix.size).toNat := fits
    have len : (UInt64.ofNat ix.size).toNat = ix.size := b.ixSlice_len_toNat
    have bound := b.validInput.noWrap
    have at_ : (b.ixSlice.ptr + off).toNat = b.ixSlice.ptr.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    change inSpan (b.ixSlice.ptr + off) 8 a at ha
    unfold inSpan at ha
    exact same a (by omega) (free (.inr (by omega)))
  | u64Field i off =>
    intro a ha
    obtain ⟨inside, at_⟩ := field i off 8 fits
    have bounds := slot_bounds b (full i)
    change inSpan (AccountView.dataPtr (b.slotPtr (idx i).val) + off) 8 a at ha
    unfold inSpan at ha
    exact same a (by omega) (free (.inl ⟨idx i, full i, .inr (by omega)⟩))
  | key key =>
    cases key with
    | program =>
      intro a ha
      change inSpan b.progIdPtr 32 a at ha
      unfold inSpan at ha
      exact same a (by omega) (free (.inr (by omega)))
    | account i =>
      intro a ha
      have bounds := slot_bounds b (full i)
      have at_ := keyPtr_toNat_of_lt (a := b.slotPtr (idx i).val) (by omega)
      change inSpan (AccountView.keyPtr (b.slotPtr (idx i).val)) 32 a at ha
      unfold inSpan at ha
      exact same a (by omega) (free (.inl ⟨idx i, full i, .inl (by omega)⟩))
    | owner i =>
      intro a ha
      have bounds := slot_bounds b (full i)
      have at_ := ownerPtr_toNat_of_lt (a := b.slotPtr (idx i).val) (by omega)
      change inSpan (AccountView.ownerPtr (b.slotPtr (idx i).val)) 32 a at ha
      unfold inSpan at ha
      exact same a (by omega) (free (.inl ⟨idx i, full i, .inl (by omega)⟩))
    | field i off =>
      intro a ha
      obtain ⟨inside, at_⟩ := field i off 32 fits
      have bounds := slot_bounds b (full i)
      change inSpan (AccountView.dataPtr (b.slotPtr (idx i).val) + off) 32 a at ha
      unfold inSpan at ha
      exact same a (by omega) (free (.inl ⟨idx i, full i, .inr (by omega)⟩))

end Seeds

/-! ### The step -/

private theorem emit_works (w : Writes) (p : Ptr) (s : SvmState) :
    w.emit p (pure ()) s = .ok () (Contract.writeWords p s w.words) := by
  rw [w.valid]
  generalize w.words = fs
  induction fs generalizing s with
  | nil => rfl
  | cons f rest ih => exact ih (s.writeU64 (p + f.1) f.2)

/-- The group on the stack signs for the new account, in every memory `m` that differs from the one after
`signer.write` only below the stack pointer and where the calls of the creation write. -/
private theorem signs (create : CreateCall ι α β) (b : TxSlotBundle c ms sg ix pid ms.length)
    (idx : ι → Fin ms.length) (full : ∀ i, b.nonDup (idx i) = true) {dirty : List (Fin ms.length)} {s w : SvmState}
    (memory : MemStackOr b.sPre s (dirtyData b dirty))
    (room : STACK_MEM_LO.toNat + 1024 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {x : Inputs ι} (pidIs : x.pid = pid)
    (keyIs : x.key create.address.account = b.key (idx create.address.account))
    (inside : create.address.toPdaSeeds.fits (Query.inputs c ms sg ix pid idx))
    (seeds : create.address.toPdaSeeds.flatBytes (midInputs b idx s) = create.address.toPdaSeeds.flatBytes x)
    (atIts : create.address.matchesPda x = true) (empty : (b.acct (idx create.address.account)).data.size = 0)
    {group : Ptr} (write : (create.address.gate.signer x).write (Query.slotCursor b idx) s = .ok group w)
    (sp : w.stackSp.toNat ≤ s.stackSp.toNat) (above : ∀ a : Ptr, s.stackSp.toNat ≤ a.toNat → w.mem a = s.mem a)
    (m : Ptr → UInt8) (same : ∀ a : Ptr, w.stackSp.toNat ≤ a.toNat →
      ¬ Moved (b.slotPtr (idx create.payer).val) (b.slotPtr (idx create.address.account).val) create.size a →
      m a = w.mem a) :
    cpiSignedBySeeds m (pubkeyToBytes pid)
      (AccountView.keyPtr (b.slotPtr (idx create.address.account).val)) group 1 = true := by
  let signer := create.address.gate.signer x
  let y := midInputs b idx s
  have high : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have e32 : (32 : UInt64).toNat = 32 := rfl
  have small : create.size.toNat ≤ 10240 := UInt64.le_iff_toNat_le.mp create.small
  have insideY : create.address.toPdaSeeds.fits y :=
    create.address.toPdaSeeds.fits_congr (x := Query.inputs c ms sg ix pid idx)
      (fun i => midAcct_data_size b s (idx i)) rfl inside
  have ptrs : signer.toPdaSeeds.ptrsAbove (Query.slotCursor b idx) s.stackSp :=
    create.address.toPdaSeeds.ptrsAbove_slotCursor b idx full room.2 inside
  have free {a : Ptr} := not_moved b (full create.payer) (full create.address.account) empty small (x := a)
  have onStack (a : Ptr) (low : w.stackSp.toNat ≤ a.toNat) (up : a.toNat < s.stackSp.toNat) : m a = w.mem a := by
    refine same a low fun h => ?_
    have boundsI := slot_bounds b (full create.payer)
    have boundsK := slot_bounds b (full create.address.account)
    have i72 := SplTokenSpecs.ptr_add (b := b.slotPtr (idx create.payer).val) ABI.accLamportsOffset 72 (by omega)
    have k72 := SplTokenSpecs.ptr_add (b := b.slotPtr (idx create.address.account).val) ABI.accLamportsOffset 72
      (by omega)
    have k80 := SplTokenSpecs.ptr_add (b := b.slotPtr (idx create.address.account).val) ABI.accDataLenOffset 80
      (by omega)
    have kData := dataPtr_toNat_of_lt (a := b.slotPtr (idx create.address.account).val) (by omega)
    unfold Moved inSpan inSpanNat at h
    omega
  have onSeeds (a : Ptr) (low : ACC_MEM_LO.toNat ≤ a.toNat) (h : ¬ Moved (b.slotPtr (idx create.payer).val)
      (b.slotPtr (idx create.address.account).val) create.size a) : m a = w.mem a := same a (by omega) h
  have item := seed_same b idx full (payer := create.payer) (target := create.address.account) empty small onSeeds
  have bounds := slot_bounds b (full create.address.account)
  have keyAt := keyPtr_toNat_of_lt (a := b.slotPtr (idx create.address.account).val) (by omega)
  have address : memReadBytes m (AccountView.keyPtr (b.slotPtr (idx create.address.account).val)) 32 =
      memReadBytes w.mem (AccountView.keyPtr (b.slotPtr (idx create.address.account).val)) 32 :=
    memReadBytes_congr 32 fun i hi => by
      have at_ := u64_add_ofNat_toNat_noWrap
        (a := AccountView.keyPtr (b.slotPtr (idx create.address.account).val)) (k := i) (by omega)
      exact same _ (by omega) (free (.inl ⟨_, full create.address.account, .inl (by omega)⟩))
  rw [signer.signs_apart ⟨by omega, room.2⟩ ptrs write onStack (fun _ _ _ => rfl) (item _ inside.2.1)
    (item _ inside.2.2.1) (item _ inside.2.2.2) address]
  have own : signer.prog.get y = pid := by
    change create.address.prog.get y = pid
    rw [create.owned]
    rfl
  have ownX : create.address.prog.get x = pid := by
    rw [create.owned]
    exact pidIs
  have accepts := signer.write_signs (decodes_mid b idx full memory fun _ _ => rfl) insideY
    ⟨by omega, room.2⟩ ptrs write (fun _ _ => rfl) (AccountView.keyPtr (b.slotPtr (idx create.address.account).val))
  rw [own] at accepts
  have memoryW : MemStackOr b.sPre w (dirtyData b dirty) := fun a ha =>
    (above a (Nat.le_trans room.2 (Nat.le_of_not_lt fun h => ha (.inl h)))).trans (memory a ha)
  have read : memReadPubkey w.mem (AccountView.keyPtr (b.slotPtr (idx create.address.account).val)) =
      b.key (idx create.address.account) :=
    (b.slot_hdr_info_of_unchanged (full create.address.account)
      (b.hdr_unchanged_of_inDirtyDataSlots memoryW (full create.address.account))).1
  rw [accepts, read]
  have checked := (create.address.gate.signer_only atIts (b.key (idx create.address.account))).mpr keyIs.symm
  rw [pdaMatchesBytes_eq_true_iff, PdaSeedSpecExt.flattenSeedBytes_seedList] at checked ⊢
  have flat : signer.spec.flatBytes y = signer.spec.flatBytes x :=
    congrArg (· ++ [create.address.gate.bump x]) seeds
  rw [flat]
  change _ ∧ _ at checked
  rwa [show create.address.gate.seeds.prog.get x = pid from ownX] at checked

/-- **The step succeeds.** `s` is the state after the writes of the handler to the data of its own accounts, `x` what
the instruction was given. `seeds`: the writes left the seeds of the new address as they were. -/
theorem works (create : CreateCall ι α β) (b : TxSlotBundle c ms sg ix pid ms.length) (idx : ι → Fin ms.length)
    (full : ∀ i, b.nonDup (idx i) = true) {dirty : List (Fin ms.length)} {s : SvmState}
    (memory : MemStackOr b.sPre s (dirtyData b dirty)) (caller : s.callerProgramId = pubkeyToBytes pid)
    (privileges : s.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (lens : s.callerSlotOrigDataLens = b.sPre.callerSlotOrigDataLens) (unlinked : PinnedUnlinked s.linkedCalleeProgs)
    (baseline : s.cpiBaselineMem = none) (allocated : s.txDataAllocated = 0)
    (policy : CpiPolicyNested pid s.cpiHandler) (rent : s.rent = c.rent)
    (room : STACK_MEM_LO.toNat + 1024 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (aligned : s.stackSp.toNat % 8 = 0) {rest : List Query.TrailEntry} :
    let x : Inputs ι := { Query.inputs c ms sg ix pid idx with rest := rest }
    create.address.toPdaSeeds.flatBytes (midInputs b idx s) = create.address.toPdaSeeds.flatBytes x →
    create.CanCreate x sg c.rent → ∀ (v : α) (slot : UInt64) (new : β),
      ∃ done, create.run (create.address.gate.signer x) v slot new (Query.slotCursor b idx) s = .ok () done := by
  intro x seeds can v slot new
  have high : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have top : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have low : STACK_MEM_LO.toNat = 8589934592 := rfl
  have h160 : (160 : UInt64).toNat = 160 := rfl
  have max : MAX_TX_DATA_ALLOC.toNat = 20971520 := rfl
  have small : create.size.toNat ≤ 10240 := UInt64.le_iff_toNat_le.mp create.small
  have payerFull := full create.payer
  have targetFull := full create.address.account
  have empty : (b.acct (idx create.address.account)).data.size = 0 := can.unused.2.1
  -- The signature of the payer.
  have flag : AccountView.isSigner (b.slotPtr (idx create.payer).val) s = .ok true s := by
    have kept := b.hdr_unchanged_of_inDirtyDataSlots memory payerFull
    have info := b.slot_info payerFull
    have at1 : (b.slotPtr (idx create.payer) + ABI.accIsSignerOffset).toNat =
        (b.slotPtr (idx create.payer)).toNat + 1 := u64_add_toNat_noWrap (by
      change _ + 1 < _
      omega)
    have nonzero := info.2.2.2.2.2.2.2.1.mpr can.signs
    rw [kept _ (by
      have h88 : (88 : UInt64).toNat = 88 := rfl
      unfold inSpan
      omega)] at nonzero
    exact congrArg (SvmStep.ok · s) (bne_iff_ne.mpr nonzero)
  -- The seeds on the stack.
  obtain ⟨w, write, shape, above⟩ := (create.address.gate.signer x).write_frame (Query.slotCursor b idx) s
    ⟨by omega, room.2⟩
  have sp : w.stackSp.toNat = s.stackSp.toNat - 160 := by
    rw [shape]
    exact (u64_sub_toNat_noWrap (by omega)).trans (by rw [h160])
  have rentW : w.rent = c.rent := (congrArg SvmState.rent shape).trans rent
  -- The rent.
  obtain ⟨lamports, r, read, stack⟩ := rentMinimum_works create.small (s := w) ⟨by omega, by omega⟩ (by omega)
    (rentW ▸ can.rent)
  obtain ⟨amount, -, spR, handler, frame⟩ := rentMinimum_ok create.small ⟨by omega, by omega⟩ (by omega) read
  have keeps := keeps_rentMinimum create.small _ _ _ read
  have grown := keeps.grown
  have allocatedW : w.txDataAllocated.toNat = 0 := by
    rw [shape]
    exact congrArg UInt64.toNat allocated
  have roomR : STACK_MEM_LO.toNat + 480 < r.stackSp.toNat := by
    have start := room.1
    rw [spR, sp]
    generalize s.stackSp.toNat = n at start
    generalize STACK_MEM_LO.toNat = m at start
    omega
  have allocatedR : r.txDataAllocated.toNat + 40960 ≤ MAX_TX_DATA_ALLOC.toNat := by
    rw [max]
    clear amount small
    omega
  have memory' : MemStackOr b.sPre r (dirtyData b dirty) := fun y hy => by
    have hy' : STACK_MEM_HI.toNat ≤ y.toNat := Nat.le_of_not_lt fun h => hy (.inl h)
    exact (frame y fun h => h.elim (fun h => absurd h (Nat.not_lt.mpr hy')) id).trans
      ((above y (by omega)).trans (memory y hy))
  have toW (a : Ptr) (h : w.stackSp.toNat ≤ a.toNat) : r.mem a = w.mem a := by
    by_cases below : a.toNat < STACK_MEM_HI.toNat
    · exact stack a h below
    · exact frame a fun h => h.elim below id
  have ready : Ready b r := by
    refine ⟨by omega, fun y hy => ?_, keeps.caller.trans ((congrArg SvmState.callerProgramId shape).trans caller),
      keeps.privileges.trans ((congrArg SvmState.callerSlotPrivileges shape).trans privileges),
      keeps.lens.trans ((congrArg SvmState.callerSlotOrigDataLens shape).trans lens), ?_,
      keeps.baseline ((congrArg SvmState.cpiBaselineMem shape).trans baseline)⟩
    · have := CallerHeaderByte.input_le b.validInput hy.header
      exact memory' y fun h => h.elim (fun h => by omega) fun h => key_not_data b hy h
    · rw [keeps.linked, shape]
      exact unlinked
  -- What the accounts hold.
  have header (i : ι) := b.hdr_unchanged_of_inDirtyDataSlots memory' (full i)
  have info (i : ι) := b.slot_hdr_info_of_unchanged (full i) (header i)
  have balance (i : ι) : r.readU64 (b.slotPtr (idx i).val + ABI.accLamportsOffset) = (b.acct (idx i)).lamports := by
    have facts := b.slot_info (full i)
    have h88 : (88 : UInt64).toNat = 88 := rfl
    exact ((header i).readU64 ⟨by omega, by omega⟩ (by decide)).symm.trans facts.2.2.2.2.2.1
  obtain ⟨t, create_⟩ := allocateRecord_works (group := s.stackSp - 160) ready (full create.system) can.system
    payerFull can.writable.1 ⟨targetFull, Nat.le_trans (Nat.le_of_eq empty) (Nat.zero_le _),
      fun _ => ⟨can.writable.2, can.unused.2.2⟩, nofun⟩ can.different
    (lamports := lamports) (space := create.size) roomR (by
      rw [handler, shape]
      exact policy) ((info create.address.account).2.2.1.trans (congrArg UInt64.ofNat empty))
    ((info create.address.account).2.1.trans can.unused.1) (fun less => by
      rw [balance] at less
      have less' := UInt64.lt_iff_toNat_lt.mp less
      rw [amount, rentW] at less'
      obtain ⟨owner, none, plain, enough⟩ := can.pays less'
      have none' : (b.acct (idx create.payer)).data.size = 0 := none
      refine ⟨⟨payerFull, Nat.le_trans (Nat.le_of_eq none') (Nat.zero_le _), fun _ => ⟨can.writable.1, plain⟩,
        fun _ => can.signs⟩, ?_, (info create.payer).2.1.trans owner, ?_⟩
      · exact (info create.payer).2.2.1.trans (congrArg UInt64.ofNat none')
      · rw [balance, balance, amount, rentW]
        exact enough) create.small allocatedR fun m same =>
    signs create b idx full memory room rfl rfl can.seedsInside seeds can.atItsAddress empty write (by omega) above m
      fun a h still => (same a (by omega) still).trans (toW a h)
  refine ⟨Contract.writeWords (AccountView.dataPtr (b.slotPtr (idx create.address.account).val)) t
    (create.contents v slot new (create.address.bump x)).words, ?_⟩
  unfold CreateCall.run
  have need (t : SvmState) : SolanaM.require true Err.missingRequiredSignature t = .ok () t := rfl
  have made : allocateRentExempt (b.slotPtr (idx create.system).val) (b.slotPtr (idx create.payer).val)
      (b.slotPtr (idx create.address.account).val) b.progIdPtr create.size create.small (s.stackSp - 160) w =
      .ok () t := by
    unfold allocateRentExempt
    rw [CheckedDispatch.bind_ok read]
    exact create_
  exact (CheckedDispatch.bind_ok flag).trans ((CheckedDispatch.bind_ok (need s)).trans
    ((CheckedDispatch.bind_ok write).trans ((CheckedDispatch.bind_ok made).trans (emit_works ..))))

end CreateCall
end LeanSVM.Verify

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CreateCall."
