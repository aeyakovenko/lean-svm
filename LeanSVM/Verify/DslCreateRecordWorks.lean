import LeanSVM.Verify.DslCreateRecordAccepted
import LeanSVM.Verify.PromiseWords
import LeanSVM.Verify.DslCreateRecordFunded
import LeanSVM.Verify.DslCreateRecordRun
import LeanSVM.Verify.DslCreateRecordRent

/-!
# LeanSVM.Verify.DslCreateRecordWorks

`allocateRecord` succeeds: the checks pass, and the System program accepts the transfer, `Allocate` and `Assign`.
`rentMinimum` succeeds for a usual rent. What they did is proved in `DslCreateRecordRun` and `DslCreateRecordRent`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.SystemCall

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.CpiCallerFrame LeanSVM.Verify.CpiCallerTransport LeanSVM.Verify.CallAccepted
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.DslCreateRecord

/-! ### The rent -/

/-- `rentMinimum` succeeds when the program can compute with the rent of the chain. -/
theorem rentMinimum_works {space : UInt64} (small : space ≤ 10240) {s : SvmState}
    (room : 32 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (aligned : s.stackSp.toNat % 8 = 0)
    (usual : UsualRent s.rent) : ∃ v t, rentMinimum space small s = .ok v t ∧ StackKept s t := by
  obtain ⟨positive, small_, threshold⟩ := usual
  have rate : 0 < s.rent.lamportsPerByteYear.toNat ∧ s.rent.lamportsPerByteYear.toNat ≤ 2 ^ 39 := ⟨positive, small_⟩
  have e24 : (24 : UInt64).toNat = 24 := rfl
  have high : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have sp : (s.stackSp - 24).toNat = s.stackSp.toNat - 24 := by
    rw [u64_sub_toNat_noWrap (by omega), e24]
  have ne : s.stackSp - 24 ≠ 0 := fun h => by
    rw [h] at sp
    change 0 = _ at sp
    omega
  obtain ⟨u, run, -, one, two, -, -, frame⟩ :=
    (sysGetRent_spec (s.stackSp - 24) { s with stackSp := s.stackSp - 24 }).2 ne (by omega) (by omega)
  have stack : StackKept s u := fun x low _ => frame x (.inr (by omega))
  have alloc : stackAlloc 24 s = .ok (s.stackSp - 24) { s with stackSp := s.stackSp - 24 } := rfl
  have load1 : loadU64 (s.stackSp - 24) 0 u = .ok s.rent.lamportsPerByteYear u := by
    change SvmStep.ok (u.readU64 (s.stackSp - 24 + 0)) u = _
    rw [UInt64.add_zero, one]
  have load2 : loadU64 (s.stackSp - 24) 8 u = .ok s.rent.exemptionThresholdBits u := by
    change SvmStep.ok (u.readU64 (s.stackSp - 24 + 8)) u = _
    rw [two]
  have bound : decide (s.rent.lamportsPerByteYear - 1 < 0x8000000000) = true := by
    refine decide_eq_true (UInt64.lt_iff_toNat_lt.mpr ?_)
    have e1 : (1 : UInt64).toNat = 1 := rfl
    rw [u64_sub_toNat_noWrap (by omega), e1]
    change _ < 549755813888
    omega
  have need (p : Bool) (e : UInt64) (h : p = true) : SolanaM.require p e u = .ok () u :=
    (require_ok_iff ..).mpr ⟨h, rfl⟩
  have read : getRent (s.stackSp - 24) { s with stackSp := s.stackSp - 24 } = .ok 0 u := run
  unfold rentMinimum
  rw [CheckedDispatch.bind_ok alloc, CheckedDispatch.bind_ok read,
    CheckedDispatch.bind_ok (need ((0 : UInt64) == 0) _ rfl),
    CheckedDispatch.bind_ok load1, CheckedDispatch.bind_ok load2, CheckedDispatch.bind_ok (need _ _ bound)]
  rcases threshold with h | h
  · rw [h]
    exact ⟨_, _, rfl, stack⟩
  · rw [h]
    exact ⟨_, _, rfl, stack⟩

theorem keeps_rentMinimum {space : UInt64} (small : space ≤ 10240) : KeepsCaller 0 (rentMinimum space small) := by
  have rent (p : Ptr) : KeepsCaller 0 (getRent p) := fun _ _ _ h => by
    unfold getRent sysGetRent at h
    repeat' split at h
    all_goals
      cases h
      try exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, Nat.le_refl _⟩
  have load (p off : UInt64) : KeepsCaller 0 (loadU64 p off) := fun s _ _ h => by
    cases h
    exact .refl s
  refine (keeps_stackAlloc _).then fun buf => (rent buf).then fun _ => (keeps_require _ _).then fun _ =>
    (load _ _).then fun _ => (load _ _).then fun _ => (keeps_require _ _).then fun _ => ?_
  dsimp only
  split
  · exact .pure _
  · exact (keeps_require _ _).then fun _ => .pure _

/-! ### The checks -/

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ixd : ByteArray} {pid : Pubkey}
  {b : TxSlotBundle c ms sg ixd pid ms.length} {s : SvmState} {i j k : Fin ms.length}

/-- The length word of a slot, apart from the lamports word of any slot. -/
theorem len_apart_lamports {l i : Fin ms.length} (lfull : b.nonDup l = true) (ifull : b.nonDup i = true) {x : Ptr}
    (hx : inSpan (b.slotPtr l.val + ABI.accDataLenOffset) 8 x) :
    ¬ inSpan (b.slotPtr i.val + ABI.accLamportsOffset) 8 x := by
  intro h
  have boundsL := DslCreateRecord.slot_bounds b lfull
  have boundsI := DslCreateRecord.slot_bounds b ifull
  have h80 := ptr_add (b := b.slotPtr l.val) ABI.accDataLenOffset 80 (by omega)
  have h72 := ptr_add (b := b.slotPtr i.val) ABI.accLamportsOffset 72 (by omega)
  have e8 : (8 : UInt64).toNat = 8 := rfl
  unfold inSpan at hx h
  by_cases same : l = i
  · subst same
    omega
  · have := DslCreateRecord.slots_apart b same lfull ifull
    omega

/-- The length word of a slot, apart from the first 10 KiB of data of another one. -/
theorem len_apart_data {l k : Fin ms.length} (lfull : b.nonDup l = true) (kfull : b.nonDup k = true) (differ : l ≠ k)
    {n : Nat} (small : n ≤ 10240) {x : Ptr} (hx : inSpan (b.slotPtr l.val + ABI.accDataLenOffset) 8 x) :
    ¬ inSpanNat (AccountView.dataPtr (b.slotPtr k.val)) n x := by
  intro h
  have boundsL := DslCreateRecord.slot_bounds b lfull
  have boundsK := DslCreateRecord.slot_bounds b kfull
  have h80 := ptr_add (b := b.slotPtr l.val) ABI.accDataLenOffset 80 (by omega)
  have data := dataPtr_toNat_of_lt (a := b.slotPtr k.val) (by omega)
  have e8 : (8 : UInt64).toNat = 8 := rfl
  have apart := DslCreateRecord.slots_apart b differ lfull kfull
  unfold inSpan at hx
  unfold inSpanNat at h
  omega

/-- The bytes of an account after its address hold no key byte of any account. -/
theorem key_not_rest (full : b.nonDup k = true) {x : Ptr} (low : (b.slotPtr k.val).toNat + 40 ≤ x.toNat)
    (high : x.toNat < (b.slotPtr k.val).toNat + 88 + 10240) : ¬ CallerKeyByte ACC_MEM_LO b.specs x := by
  have listed : k.val < b.specs.length := (txAccSpecs_length c ms sg).symm ▸ k.isLt
  have notDup : (b.specs[k.val]'listed).isDup = false := b.hNonDup k full
  have valid := b.validInput
  have at_ := valid.accPtr_toNat (Nat.le_of_lt listed)
  have stride := nonDup_stride_ge valid listed notDup
  have cap : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have e8 : (8 : UInt64).toNat = 8 := rfl
  change (accPtr ACC_MEM_LO b.specs k.val).toNat + 40 ≤ x.toNat at low
  change x.toNat < (accPtr ACC_MEM_LO b.specs k.val).toNat + 88 + 10240 at high
  rintro (h | ⟨j, hj, h⟩)
  · unfold inSpan at h
    omega
  · by_cases same : j = k.val
    · subst same
      rw [ite_eq_right (by simp [notDup])] at h
      unfold inSpanNat at h
      omega
    · have disjoint := valid.slots_disjoint hj listed same
      unfold spansDisjoint at disjoint
      cases dup : (b.specs[j]'hj).isDup
      · have stride' := nonDup_stride_ge valid hj dup
        rw [ite_eq_right (by simp [dup])] at h
        unfold inSpanNat at h
        omega
      · rw [ite_eq_left dup] at h
        subst h
        omega

private theorem writable_flag (R : Ready b s) (full : b.nonDup k = true)
    (writable : metaIsWritable ms (b.key k) = true) :
    AccountView.isWritable (b.slotPtr k.val) s = .ok true s := by
  have info := b.slot_info full
  have listed : k.val < b.specs.length := (txAccSpecs_length c ms sg).symm ▸ k.isLt
  have notDup : (b.specs[k.val]'listed).isDup = false := b.hNonDup k full
  have at_ := ptr_add (b := b.slotPtr k.val) ABI.accIsWritableOffset 2 (by omega)
  have same : s.mem (b.slotPtr k.val + ABI.accIsWritableOffset) = _ := R.keys _ (.inr ⟨k.val, listed, by
    rw [ite_eq_right (by simp [notDup])]
    exact ⟨by
      change (b.slotPtr k.val).toNat ≤ _
      omega, by
      change _ < (b.slotPtr k.val).toNat + 40
      omega⟩⟩)
  change SvmStep.ok (s.mem (b.slotPtr k.val + ABI.accIsWritableOffset) != 0) s = _
  rw [same, bne_iff_ne.mpr (info.2.2.2.2.2.2.2.2.1.mpr writable)]

/-- `CPI.checkSystemProg` passes at the address of the System program. -/
private theorem checkSystemProg_works {a : AccountView} (system : accKey s a = systemProgId) :
    CPI.checkSystemProg a s = .ok () s := by
  have zero : readPubkey s (AccountView.keyPtr a) = Pubkey.zero := system
  unfold readPubkey Pubkey.zero at zero
  obtain ⟨z0, z1, z2, z3⟩ := Pubkey.mk.inj zero
  unfold CPI.checkSystemProg
  have l0 : loadU64 (AccountView.keyPtr a) 0 s = .ok 0 s := by
    change SvmStep.ok (s.readU64 (AccountView.keyPtr a + 0)) s = _
    rw [UInt64.add_zero, z0]
  have l1 : loadU64 (AccountView.keyPtr a) 8 s = .ok 0 s := congrArg (SvmStep.ok · s) z1
  have l2 : loadU64 (AccountView.keyPtr a) 16 s = .ok 0 s := congrArg (SvmStep.ok · s) z2
  have l3 : loadU64 (AccountView.keyPtr a) 24 s = .ok 0 s := congrArg (SvmStep.ok · s) z3
  rw [CheckedDispatch.bind_ok l0, CheckedDispatch.bind_ok l1, CheckedDispatch.bind_ok l2, CheckedDispatch.bind_ok l3]
  rfl

private theorem systemOwned_works {a : AccountView} (owner : accOwner s a = systemProgId) :
    systemOwned a s = .ok true s := by
  have zero : readPubkey s (AccountView.ownerPtr a) = Pubkey.zero := owner
  unfold readPubkey Pubkey.zero at zero
  obtain ⟨z0, z1, z2, z3⟩ := Pubkey.mk.inj zero
  change SvmStep.ok ((s.readU64 (AccountView.ownerPtr a) ||| s.readU64 (AccountView.ownerPtr a + 8) |||
    s.readU64 (AccountView.ownerPtr a + 16) ||| s.readU64 (AccountView.ownerPtr a + 24)) == 0) s = _
  rw [z0, z1, z2, z3]
  rfl

theorem requireCreatable_works (R : Ready b s) (full : b.nonDup j = true) (system : b.key j = systemProgId)
    (fullP : b.nonDup i = true) (writeP : metaIsWritable ms (b.key i) = true) (T : Granted b k true false)
    (differ : b.key i ≠ b.key k) (empty : s.readU64 (b.slotPtr k.val + ABI.accDataLenOffset) = 0)
    (owner : accOwner s (b.slotPtr k.val) = systemProgId) :
    requireCreatable (b.slotPtr j.val) (b.slotPtr i.val) (b.slotPtr k.val) s = .ok () s := by
  have need (p : Bool) (e : UInt64) (h : p = true) : SolanaM.require p e s = .ok () s :=
    (require_ok_iff ..).mpr ⟨h, rfl⟩
  have keys : pubkeyEq (AccountView.keyPtr (b.slotPtr i.val)) (AccountView.keyPtr (b.slotPtr k.val)) s =
      .ok false s := by
    refine (pubkeyEq_ok_iff ..).mpr ⟨(decide_eq_false fun same => differ ?_).symm, rfl⟩
    exact (R.slot fullP).1.symm.trans (same.trans (R.slot T.full).1)
  have len : AccountView.dataLen (b.slotPtr k.val) s = .ok 0 s := congrArg (SvmStep.ok · s) empty
  unfold requireCreatable
  rw [CheckedDispatch.bind_ok (checkSystemProg_works ((R.slot full).1.trans system)),
    CheckedDispatch.bind_ok (writable_flag R fullP writeP),
    CheckedDispatch.bind_ok (writable_flag R T.full (T.write rfl).1),
    CheckedDispatch.bind_ok (need (true && true) _ rfl),
    CheckedDispatch.bind_ok keys, CheckedDispatch.bind_ok (need (!false) _ rfl), CheckedDispatch.bind_ok len,
    CheckedDispatch.bind_ok (systemOwned_works owner)]
  exact need _ _ rfl

/-- The bytes that the calls before `Assign` may change. -/
def Moved (payer target : AccountView) (space : UInt64) (x : Ptr) : Prop :=
  inSpan (payer + ABI.accLamportsOffset) 8 x ∨ inSpan (target + ABI.accLamportsOffset) 8 x ∨
  inSpan (target + ABI.accDataLenOffset) 8 x ∨ inSpanNat (AccountView.dataPtr target) space.toNat x

theorem keeps_fundRecord (sys payer target : AccountView) (lamports : UInt64) :
    KeepsCaller 20480 (fundRecord sys payer target lamports) := by
  have held : KeepsCaller 0 (AccountView.lamports target) := fun s _ _ h => by
    cases h
    exact .refl s
  unfold fundRecord
  refine held.then fun x => ?_
  split
  · unfold CPI.systemTransfer
    exact (keeps_stackAlloc _).then fun _ => (keeps_storeU32 _ _ _).then fun _ => (keeps_storeU64 _ _ _).then fun _ =>
      (keeps_writeMeta _ _ _ _).then fun _ => (keeps_writeMeta _ _ _ _).then fun _ =>
      (keeps_writeAccountInfo _ _).then fun _ => (keeps_writeAccountInfo _ _).then fun _ =>
      (keeps_writeInstruction _ _ _ _ _ _).then fun _ => keeps_call _ _ 2 _ _
  · exact .pure _

theorem keeps_allocate (sys a : AccountView) (space : UInt64) (group : Ptr) :
    KeepsCaller 10240 (cpiExecAllocate sys a space group) := by
  unfold cpiExecAllocate
  exact (keeps_stackAlloc _).then fun _ => (keeps_storeU32 _ _ _).then fun _ => (keeps_storeU64 _ _ _).then fun _ =>
    (keeps_writeMeta _ _ _ _).then fun _ => (keeps_writeAccountInfo _ _).then fun _ =>
    (keeps_writeInstruction _ _ _ _ _ _).then fun _ => keeps_call _ _ 1 _ _

theorem keeps_assign (sys a : AccountView) (owner group : Ptr) :
    KeepsCaller 10240 (cpiExecAssign sys a owner group) := by
  unfold cpiExecAssign
  exact (keeps_stackAlloc _).then fun _ => (keeps_storeU32 _ _ _).then fun _ => (keeps_pubkeyCopy _ _).then fun _ =>
    (keeps_writeMeta _ _ _ _).then fun _ => (keeps_writeAccountInfo _ _).then fun _ =>
    (keeps_writeInstruction _ _ _ _ _ _).then fun _ => keeps_call _ _ 1 _ _

/-- **The three calls succeed.** If the target lacks lamports, the payer signed, is a wallet and has them (`pays`). The
target is unused. `payerRec` says that a program recorded under the payer's address is the payer, which holds in every
transaction.
The seeds sign for it (`signs`) also after the first two calls have changed the accounts. -/
theorem allocateRecord_works (R : Ready b s) (full : b.nonDup j = true) (system : b.key j = systemProgId)
    (fullP : b.nonDup i = true) (writeP : metaIsWritable ms (b.key i) = true) (T : Granted b k true false)
    (differ : b.key i ≠ b.key k) (payerRec : OwnRecord s (b.slotPtr i.val))
    {lamports space : UInt64} {group owner_ : Ptr}
    (ownerSafe : DslCreateRecord.KeySafe (b.slotPtr i.val) (b.slotPtr k.val) owner_)
    (room : STACK_MEM_LO.toNat + 480 < s.stackSp.toNat) (policy : CpiPolicyNested pid s.cpiHandler)
    (empty : s.readU64 (b.slotPtr k.val + ABI.accDataLenOffset) = 0)
    (owner : accOwner s (b.slotPtr k.val) = systemProgId)
    (pays : s.readU64 (b.slotPtr k.val + ABI.accLamportsOffset) < lamports →
      Granted b i true true ∧ s.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = 0 ∧
      accOwner s (b.slotPtr i.val) = systemProgId ∧
      lamports.toNat ≤ (s.readU64 (b.slotPtr k.val + ABI.accLamportsOffset)).toNat +
        (s.readU64 (b.slotPtr i.val + ABI.accLamportsOffset)).toNat)
    (small : space ≤ 10240) (allocated : s.txDataAllocated.toNat + 40960 ≤ MAX_TX_DATA_ALLOC.toNat)
    (signs : ∀ m : Ptr → UInt8, (∀ x, s.stackSp.toNat ≤ x.toNat →
      ¬ Moved (b.slotPtr i.val) (b.slotPtr k.val) space x → m x = s.mem x) →
      cpiSignedBySeeds m (pubkeyToBytes pid) (AccountView.keyPtr (b.slotPtr k.val)) group 1 = true) :
    ∃ t, allocateRecord (b.slotPtr j.val) (b.slotPtr i.val) (b.slotPtr k.val) owner_ lamports space group s =
      .ok () t ∧ SameCaller 40960 s t := by
  have top := R.top
  have high : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have low : STACK_MEM_LO.toNat = 8589934592 := rfl
  have e8 : (8 : UInt64).toNat = 8 := rfl
  have e32 : (32 : UInt64).toNat = 32 := rfl
  have e128 : (128 : UInt64).toNat = 128 := rfl
  have max : MAX_TX_DATA_ALLOC.toNat = 20971520 := rfl
  have ne : i ≠ k := fun h => differ (congrArg b.key h)
  have L := layout_of_slots b full fullP T.full ne
  have boundsP := slot_bounds b fullP
  have boundsT := slot_bounds b T.full
  have apart := slots_apart b ne fullP T.full
  have p72 := ptr_add (b := b.slotPtr i.val) ABI.accLamportsOffset 72 (by omega)
  have t72 := ptr_add (b := b.slotPtr k.val) ABI.accLamportsOffset 72 (by omega)
  have t80 := ptr_add (b := b.slotPtr k.val) ABI.accDataLenOffset 80 (by omega)
  have ownerAt := ownerPtr_toNat_of_lt (a := b.slotPtr k.val) (by omega)
  have dataAt := dataPtr_toNat_of_lt (a := b.slotPtr k.val) (by omega)
  have small' : space.toNat ≤ 10240 := UInt64.le_iff_toNat_le.mp small
  have sysId := (R.slot full).1.trans system
  have checks := requireCreatable_works R full system fullP writeP T differ empty owner
  -- The transfer.
  obtain ⟨s1, fund, stack1⟩ : ∃ s1, fundRecord (b.slotPtr j.val) (b.slotPtr i.val) (b.slotPtr k.val) lamports s =
      .ok () s1 ∧ StackKept s s1 := by
    have held : AccountView.lamports (b.slotPtr k.val) s =
        .ok (s.readU64 (b.slotPtr k.val + ABI.accLamportsOffset)) s := rfl
    unfold fundRecord
    rw [CheckedDispatch.bind_ok held]
    by_cases less : s.readU64 (b.slotPtr k.val + ABI.accLamportsOffset) < lamports
    · rw [ite_eq_left less]
      obtain ⟨P, wallet, walletOwner, enough⟩ := pays less
      have less' := UInt64.lt_iff_toNat_lt.mp less
      have amount : (lamports - s.readU64 (b.slotPtr k.val + ABI.accLamportsOffset)).toNat =
          lamports.toNat - (s.readU64 (b.slotPtr k.val + ABI.accLamportsOffset)).toNat :=
        u64_sub_toNat_noWrap (Nat.le_of_lt less')
      have fits := lamports.toNat_lt
      obtain ⟨t, run, stack⟩ := transfer_works R full sysId P T differ (by omega) policy wallet
        (by rw [empty]; decide) walletOwner (by
          rw [amount]
          omega) (by
          rw [amount]
          omega) (by omega)
      exact ⟨t, run, stack (by omega)⟩
    · rw [ite_eq_right less]
      exact ⟨s, rfl, fun _ _ _ => rfl⟩
  have caller1 := keeps_fundRecord _ _ _ _ _ _ _ fund
  obtain ⟨down1, up1, -, -, -, -, -, -, -, frame1⟩ := topUp_ok policy rfl (by omega) top L sysId
    (fun h => differ ((R.slot fullP).1.symm.trans (h.trans (R.slot T.full).1))) payerRec (.of_noProgramRecord
        (R.noRecord T fun _ _ => rfl)) fund
  have kept1 (x : Ptr) (hx : s.stackSp.toNat ≤ x.toNat) (h1 : ¬ inSpan (b.slotPtr i.val + ABI.accLamportsOffset) 8 x)
      (h2 : ¬ inSpan (b.slotPtr k.val + ABI.accLamportsOffset) 8 x) : s1.mem x = s.mem x := by
    by_cases below : x.toNat < STACK_MEM_HI.toNat
    · exact stack1 x hx below
    · exact frame1 x (Nat.le_of_not_lt below) h1 h2
  have ready1 : Ready b s1 := by
    refine R.next caller1 (by omega) (fun x hx => ?_) fun l lfull => ?_
    · have above := CallerHeaderByte.input_le b.validInput hx.header
      refine frame1 x (by omega) (fun h => ?_) fun h => ?_
      · unfold inSpan at h
        exact key_not_rest fullP (by omega) (by omega) hx
      · unfold inSpan at h
        exact key_not_rest T.full (by omega) (by omega) hx
    · have boundsL := DslCreateRecord.slot_bounds b lfull
      have h80 := ptr_add (b := b.slotPtr l.val) ABI.accDataLenOffset 80 (by omega)
      have far : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      have same : s1.readU64 (b.slotPtr l.val + ABI.accDataLenOffset) =
          s.readU64 (b.slotPtr l.val + ABI.accDataLenOffset) :=
        readU64_eq_of_memEqRange (by omega) fun x hx => by
          have low := hx.1
          exact kept1 x (by omega) (len_apart_lamports lfull fullP hx) (len_apart_lamports lfull T.full hx)
      rw [same]
      exact R.sizes l lfull
  -- `Allocate`.
  have empty1 : s1.readU64 (b.slotPtr k.val + ABI.accDataLenOffset) = 0 := by
    refine (readU64_eq_of_memEqRange (by omega) fun x hx => ?_).trans empty
    unfold inSpan at hx
    refine kept1 x (by omega) (fun h => ?_) fun h => ?_
    all_goals
      unfold inSpan at h
      omega
  have owner1 : accOwner s1 (b.slotPtr k.val) = systemProgId := by
    refine Eq.trans (readPubkey_eq_of_memEqRange (by omega) fun x hx => ?_) owner
    unfold inSpan at hx
    refine kept1 x (by omega) (fun h => ?_) fun h => ?_
    all_goals
      unfold inSpan at h
      omega
  have grown1 := caller1.grown
  have policy1 : CpiPolicyNested pid s1.cpiHandler := caller1.handler.symm ▸ policy
  obtain ⟨s2, allocate, stack2⟩ := allocate_works (group := group) (space := space) ready1 full
    ((ready1.slot full).1.trans system) T (by omega) (fun u agree => signs u.mem fun x hx still =>
      (agree x (by omega)).trans (kept1 x hx (fun h => still (.inl h)) fun h => still (.inr (.inl h))))
    policy1 empty1 owner1 small (by omega)
  have caller2 := keeps_allocate _ _ _ _ _ _ _ allocate
  have A := cpiExecAllocate_ok policy1 rfl (by omega) (by omega) L.system ((ready1.slot full).1.trans system) L.target
    (.of_noProgramRecord (ready1.noRecord T fun _ _ => rfl)) L.targetRoom allocate
  have down2 : s2.stackSp.toNat = s1.stackSp.toNat - 128 := by
    rw [A.stack, u64_sub_toNat_noWrap (by omega), e128]
  have kept2 (x : Ptr) (hx : s1.stackSp.toNat ≤ x.toNat) (h1 : ¬ inSpan (b.slotPtr k.val + ABI.accDataLenOffset) 8 x)
      (h2 : ¬ inSpanNat (AccountView.dataPtr (b.slotPtr k.val)) space.toNat x) : s2.mem x = s1.mem x := by
    by_cases below : x.toNat < STACK_MEM_HI.toNat
    · exact stack2 (by omega) x hx below
    · exact A.frame x (Nat.le_of_not_lt below) h1 h2
  have ready2 : Ready b s2 := by
    refine ready1.next caller2 (by omega) (fun x hx => ?_) fun l lfull => ?_
    · have above := CallerHeaderByte.input_le b.validInput hx.header
      refine A.frame x (by omega) (fun h => ?_) fun h => ?_
      · unfold inSpan at h
        exact key_not_rest T.full (by omega) (by omega) hx
      · unfold inSpanNat at h
        exact key_not_rest T.full (by omega) (by omega) hx
    · by_cases is : l = k
      · subst is
        rw [A.length]
        exact Nat.le_trans small' (Nat.le_add_left _ _)
      have boundsL := DslCreateRecord.slot_bounds b lfull
      have h80 := ptr_add (b := b.slotPtr l.val) ABI.accDataLenOffset 80 (by omega)
      have far : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      have same : s2.readU64 (b.slotPtr l.val + ABI.accDataLenOffset) =
          s1.readU64 (b.slotPtr l.val + ABI.accDataLenOffset) :=
        readU64_eq_of_memEqRange (by omega) fun x hx => by
          have low := hx.1
          refine kept2 x (by omega) (fun h => ?_) (len_apart_data lfull T.full is small' hx)
          have boundsK := DslCreateRecord.slot_bounds b T.full
          have k80 := ptr_add (b := b.slotPtr k.val) ABI.accDataLenOffset 80 (by omega)
          have e8 : (8 : UInt64).toNat = 8 := rfl
          have apart := DslCreateRecord.slots_apart b is lfull T.full
          unfold inSpan at h hx
          omega
      rw [same]
      exact ready1.sizes l lfull
  -- `Assign`.
  have owner2 : accOwner s2 (b.slotPtr k.val) = systemProgId := by
    refine Eq.trans (readPubkey_eq_of_memEqRange (by omega) fun x hx => ?_) owner1
    unfold inSpan at hx
    refine kept2 x (by omega) (fun h => ?_) fun h => ?_
    · unfold inSpan at h
      omega
    · unfold inSpanNat at h
      omega
  have grown2 := caller2.grown
  obtain ⟨s3, assign, -⟩ := assign_works (group := group) (new := owner_) ready2 full
    ((ready2.slot full).1.trans system) T (by omega) (fun u agree => signs u.mem fun x hx still =>
      (agree x (by omega)).trans ((kept2 x (by omega) (fun h => still (.inr (.inr (.inl h))))
        fun h => still (.inr (.inr (.inr h)))).trans
        (kept1 x hx (fun h => still (.inl h)) fun h => still (.inr (.inl h)))))
    (caller2.handler.symm ▸ policy1) (by
      rw [A.length]
      exact small') (fun x hx => by
      rw [A.length] at hx
      exact A.zeroed x hx) owner2 ownerSafe.lo ownerSafe.noWrap (by omega)
  have caller3 := keeps_assign _ _ _ _ _ _ _ assign
  refine ⟨s3, ?_, (caller1.trans caller2).trans caller3⟩
  unfold allocateRecord
  rw [CheckedDispatch.bind_ok checks, CheckedDispatch.bind_ok fund, CheckedDispatch.bind_ok allocate]
  exact assign

end LeanSVM.Verify.SystemCall

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.SystemCall."
