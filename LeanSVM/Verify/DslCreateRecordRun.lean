import LeanSVM.Verify.DslCreateRecordCpi
import LeanSVM.Verify.DslCreateRecordCalls
import LeanSVM.Verify.TypedCpi
import LeanSVM.Verify.SymExec

/-!
# LeanSVM.Verify.DslCreateRecordRun

What a successful `allocateRecord` did to machine memory: owner, data length, zeroed data, lamports,
payer debit, and an exact frame above the stack. Nothing about the CPIs is assumed. The premises are
where the accounts lie (`CreateRecordLayout`), stack room, and a CPI handler satisfying
`CpiPolicyNested`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslCreateRecord

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.SvmPeel
open LeanSVM.AccountView (dataPtr)

/-- The exact amount `payer` sends to a target that holds `held`. -/
def topUp (held lamports : UInt64) : UInt64 := if held < lamports then lamports - held else 0

/-- Afterwards the target holds the larger of the two amounts, with no overflow. -/
theorem topUp_toNat (held lamports : UInt64) :
    held.toNat + (topUp held lamports).toNat = max held.toNat lamports.toNat := by
  unfold topUp
  split
  · rename_i h
    have hN := UInt64.lt_iff_toNat_lt.mp h
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt hN)),
      Nat.max_eq_right (Nat.le_of_lt hN)]
    omega
  · rename_i h
    have hN : ¬ held.toNat < lamports.toNat := fun hh => h (UInt64.lt_iff_toNat_lt.mpr hh)
    have h0 : (0 : UInt64).toNat = 0 := rfl
    rw [Nat.max_eq_left (by omega)]
    omega

/-- The only bytes above the stack that `allocateRecord` can change. -/
def createFootprint (payerAcc pdaAcc : AccountView) (space : UInt64) (x : Ptr) : Prop :=
  inSpan (payerAcc + ABI.accLamportsOffset) 8 x ∨ inSpan (pdaAcc + ABI.accLamportsOffset) 8 x ∨
  inSpan (pdaAcc + ABI.accDataLenOffset) 8 x ∨ inSpanNat (AccountView.ownerPtr pdaAcc) 32 x ∨
  inSpanNat (dataPtr pdaAcc) space.toNat x

/-- The 32-byte key at `p` is readable and creation never overwrites it before `Assign` reads it. -/
structure KeySafe (payerAcc pdaAcc : AccountView) (p : Ptr) : Prop where
  lo : ACC_MEM_LO.toNat ≤ p.toNat
  noWrap : p.toNat + 32 < 2 ^ 64
  apart : ∀ x, inSpan p 32 x → ¬ inSpan (payerAcc + ABI.accLamportsOffset) 8 x ∧
    ¬ inSpan (pdaAcc + ABI.accLamportsOffset) 8 x ∧ ¬ inSpan (pdaAcc + ABI.accDataLenOffset) 8 x ∧
    ¬ inSpanNat (dataPtr pdaAcc) MAX_PERMITTED_DATA_INCREASE.toNat x

/-- Where the accounts lie at the call. This is about addresses only, not account contents or CPIs.
    The target's extent is its header plus the growth room the runtime reserves. -/
structure CreateRecordLayout (sysAcc payerAcc pdaAcc : AccountView) (ownerKey : Ptr) : Prop where
  system : HeaderOk sysAcc
  systemSafe : KeySafe payerAcc pdaAcc (AccountView.keyPtr sysAcc)
  payer : HeaderOk payerAcc
  target : HeaderOk pdaAcc
  targetRoom : pdaAcc.toNat + 88 + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64
  /-- The payer header and the target's extent do not overlap. -/
  apart : payerAcc.toNat + 88 ≤ pdaAcc.toNat ∨
    pdaAcc.toNat + 88 + MAX_PERMITTED_DATA_INCREASE.toNat ≤ payerAcc.toNat
  ownerSafe : KeySafe payerAcc pdaAcc ownerKey

/-- Result of a successful `allocateRecord`, from `s` to `t`. `delta` is the exact top-up. The first
    group is what the step checked, so callers need not assume it. -/
structure CreateRecordPost (s t : SvmState) (sysAcc payerAcc pdaAcc : AccountView) (ownerKey : Ptr)
    (space delta : UInt64) : Prop where
  systemId : accKey s sysAcc = systemProgId
  payerWritable : s.mem (payerAcc + ABI.accIsWritableOffset) ≠ 0
  targetWritable : s.mem (pdaAcc + ABI.accIsWritableOffset) ≠ 0
  distinct : accKey s payerAcc ≠ accKey s pdaAcc
  handler : t.cpiHandler = s.cpiHandler
  caller : t.callerProgramId = s.callerProgramId
  wasEmpty : s.readU64 (pdaAcc + ABI.accDataLenOffset) = 0
  wasSystem : accOwner s pdaAcc = systemProgId
  funded : delta.toNat ≤ (s.readU64 (payerAcc + ABI.accLamportsOffset)).toNat
  noOverflow : (s.readU64 (pdaAcc + ABI.accLamportsOffset)).toNat + delta.toNat < 2 ^ 64
  spaceLe : space ≤ MAX_PERMITTED_DATA_INCREASE
  payerLamports : t.readU64 (payerAcc + ABI.accLamportsOffset) =
    s.readU64 (payerAcc + ABI.accLamportsOffset) - delta
  targetLamports : t.readU64 (pdaAcc + ABI.accLamportsOffset) =
    s.readU64 (pdaAcc + ABI.accLamportsOffset) + delta
  length : t.readU64 (pdaAcc + ABI.accDataLenOffset) = space
  owner : accOwner t pdaAcc = readPubkey s ownerKey
  zeroed : ∀ x, inSpanNat (dataPtr pdaAcc) space.toNat x → t.mem x = 0
  frame : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → ¬ createFootprint payerAcc pdaAcc space x →
    t.mem x = s.mem x
  calls : OnlySystemCalls s t
  /-- The step takes at most 480 bytes of stack. -/
  stack : s.stackSp.toNat ≤ t.stackSp.toNat + 480 ∧ t.stackSp.toNat ≤ s.stackSp.toNat
  /-- System takes lamports only from an account without data. -/
  payerEmpty : delta ≠ 0 → s.readU64 (payerAcc + ABI.accDataLenOffset) = 0
  /-- And only from an account of the System program: a wallet. -/
  payerSystem : delta ≠ 0 → accOwner s payerAcc = systemProgId
  /-- A program recorded under the new account's key is that account, for the calls that follow. -/
  record : OwnRecord t pdaAcc

theorem topUp_ok {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyNested progId hCpi)
    {s t : SvmState} {sysAcc payerAcc pdaAcc : AccountView} {ownerKey : Ptr} {lamports : UInt64}
    (hHand : s.cpiHandler = hCpi)
    (hLo : 200 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (L : CreateRecordLayout sysAcc payerAcc pdaAcc ownerKey) (hSysId : accKey s sysAcc = systemProgId)
    (hDistinct : accKey s payerAcc ≠ accKey s pdaAcc)
    (hOwnP : OwnRecord s payerAcc) (hOwnT : OwnRecord s pdaAcc)
    (hRun : fundRecord sysAcc payerAcc pdaAcc lamports s = .ok () t) :
    let delta := topUp (s.readU64 (pdaAcc + ABI.accLamportsOffset)) lamports
    s.stackSp.toNat ≤ t.stackSp.toNat + 200 ∧ t.stackSp.toNat ≤ s.stackSp.toNat ∧
    t.cpiHandler = s.cpiHandler ∧ t.callerProgramId = s.callerProgramId ∧
    delta.toNat ≤ (s.readU64 (payerAcc + ABI.accLamportsOffset)).toNat ∧
    (s.readU64 (pdaAcc + ABI.accLamportsOffset)).toNat + delta.toNat < 2 ^ 64 ∧
    t.readU64 (payerAcc + ABI.accLamportsOffset) =
      s.readU64 (payerAcc + ABI.accLamportsOffset) - delta ∧
    t.readU64 (pdaAcc + ABI.accLamportsOffset) =
      s.readU64 (pdaAcc + ABI.accLamportsOffset) + delta ∧
    (delta ≠ 0 → s.readU64 (payerAcc + ABI.accDataLenOffset) = 0 ∧ accOwner s payerAcc = systemProgId) ∧
    ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → ¬ inSpan (payerAcc + ABI.accLamportsOffset) 8 x →
      ¬ inSpan (pdaAcc + ABI.accLamportsOffset) 8 x → t.mem x = s.mem x := by
  dsimp only
  unfold fundRecord at hRun
  obtain ⟨_, _, hHeld, hRun⟩ := (bind_ok_iff ..).mp hRun
  change SvmStep.ok (s.readU64 (pdaAcc + ABI.accLamportsOffset)) s = _ at hHeld
  cases hHeld
  by_cases hC : s.readU64 (pdaAcc + ABI.accLamportsOffset) < lamports
  · have hD : topUp (s.readU64 (pdaAcc + ABI.accLamportsOffset)) lamports =
        lamports - s.readU64 (pdaAcc + ABI.accLamportsOffset) := by
      simp [topUp, hC]
    rw [ite_eq_left hC] at hRun
    rw [hD]
    obtain ⟨pLo, pNW⟩ := L.payer
    obtain ⟨tLo, tNW⟩ := L.target
    have h200 : (200 : UInt64).toNat = 200 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hP := ptr_add (b := payerAcc) ABI.accLamportsOffset 72 (by omega)
    have hT := ptr_add (b := pdaAcc) ABI.accLamportsOffset 72 (by omega)
    have hApart := L.apart
    obtain ⟨hSp, hH, hCa, -, -, -, -, hBal, hOv, hP', hT', hFr, hData, hOwner⟩ :=
      systemTransfer_ok_of_model (fun mem inv system op =>
          hPol.1 mem inv (Or.inl ⟨system, by simp [op, modelledSystemOps]⟩)) hHand
        hLo hHi L.system.lo (Nat.le_of_lt L.system.noWrap) hSysId
        pLo (Nat.le_of_lt pNW) tLo (Nat.le_of_lt tNW)
        (by
          unfold spansDisjoint
          omega) hDistinct hOwnP hOwnT hRun
    have hSpN : t.stackSp.toNat = s.stackSp.toNat - 200 := by
      rw [hSp, u64_sub_toNat_noWrap (by omega), h200]
    have hStack : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    refine ⟨by omega, by omega, hH, hCa, hBal, hOv, hP', hT', fun nonzero => ⟨hData, hOwner nonzero⟩, fun x hx h1 h2 => hFr x ?_⟩
    rintro (h | h | h)
    · omega
    · exact h1 h
    · exact h2 h
  · have hD : topUp (s.readU64 (pdaAcc + ABI.accLamportsOffset)) lamports = 0 := by
      simp [topUp, hC]
    rw [ite_eq_right hC] at hRun
    obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp hRun
    rw [hD]
    have h0 : (0 : UInt64).toNat = 0 := rfl
    have hLt := (t.readU64 (pdaAcc + ABI.accLamportsOffset)).toNat_lt
    exact ⟨by omega, Nat.le_refl _, rfl, rfl, by omega, by omega, by simp, by simp, fun h => absurd rfl h,
      fun _ _ _ _ => rfl⟩

/-- What the checks in front of the first CPI establish. -/
theorem requireCreatable_ok {s t : SvmState} {sysAcc payerAcc pdaAcc : AccountView}
    (hOk : requireCreatable sysAcc payerAcc pdaAcc s = .ok () t) :
    t = s ∧ accKey s sysAcc = systemProgId ∧ s.mem (payerAcc + ABI.accIsWritableOffset) ≠ 0 ∧
    s.mem (pdaAcc + ABI.accIsWritableOffset) ≠ 0 ∧ accKey s payerAcc ≠ accKey s pdaAcc := by
  unfold requireCreatable at hOk
  obtain ⟨hSys, hOk⟩ := SymExec.step_checkSystemProg hOk
  change (SolanaM.require (s.mem (payerAcc + ABI.accIsWritableOffset) != 0 &&
    s.mem (pdaAcc + ABI.accIsWritableOffset) != 0) _ >>= _) s = _ at hOk
  obtain ⟨hW, hOk⟩ := bind_require_ok hOk
  have hNe := bind_require_ok (bind_pubkeyEq_ok hOk)
  have hLast := ((require_ok_iff ..).mp hNe.2).2
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hW
  exact ⟨hLast, hSys, hW.1, hW.2, by simpa [accKey] using hNe.1⟩

/-- **A successful `allocateRecord` created exactly the declared record.** -/
theorem allocateRecord_ok {progId : Pubkey} {hCpi : VerifyCpiHandler}
    (hPol : CpiPolicyNested progId hCpi) {sysAcc payerAcc pdaAcc : AccountView} {ownerKey sig : Ptr}
    {lamports space : UInt64} {s t : SvmState} (hHand : s.cpiHandler = hCpi)
    (hRoom : 480 < s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (L : CreateRecordLayout sysAcc payerAcc pdaAcc ownerKey)
    (hOwnP : OwnRecord s payerAcc) (hOwnT : OwnRecord s pdaAcc)
    (hOk : allocateRecord sysAcc payerAcc pdaAcc ownerKey lamports space sig s = .ok () t) :
    CreateRecordPost s t sysAcc payerAcc pdaAcc ownerKey space
      (topUp (s.readU64 (pdaAcc + ABI.accLamportsOffset)) lamports) := by
  obtain ⟨_, _, hGuards, hOk⟩ := (bind_ok_iff ..).mp hOk
  obtain ⟨hSame, hSysId, hPW, hTW, hDist⟩ := requireCreatable_ok hGuards
  rw [hSame] at hOk
  obtain ⟨_, sTop, hTop, hOk⟩ := (bind_ok_iff ..).mp hOk
  obtain ⟨_, sAlloc, hAlloc, hAssign⟩ := (bind_ok_iff ..).mp hOk
  obtain ⟨sp1, sp1', h1, c1, hFund, hOv, hP1, hT1, hEmpty, f1⟩ :=
    topUp_ok hPol hHand (by omega) hRoom.2 L hSysId hDist hOwnP hOwnT hTop
  have hStack : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  obtain ⟨sysLo, sysNW⟩ := L.system
  obtain ⟨pLo, pNW⟩ := L.payer
  obtain ⟨tLo, tNW⟩ := L.target
  have hTR := L.targetRoom
  have hAp := L.apart
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h128 : (128 : UInt64).toNat = 128 := rfl
  have hPL := ptr_add (b := payerAcc) ABI.accLamportsOffset 72 (by omega)
  have hTL := ptr_add (b := pdaAcc) ABI.accLamportsOffset 72 (by omega)
  have hTD := ptr_add (b := pdaAcc) ABI.accDataLenOffset 80 (by omega)
  have hTO := ownerPtr_toNat_of_lt (a := pdaAcc) (by omega)
  have hTB := dataPtr_toNat_of_lt (a := pdaAcc) (by omega)
  have key1 : ∀ p, KeySafe payerAcc pdaAcc p → readPubkey sTop p = readPubkey s p :=
    fun p K => readPubkey_eq_of_memEqRange (Nat.le_of_lt K.noWrap) fun x hx =>
      f1 x (Nat.le_trans hStack (Nat.le_trans K.lo hx.1)) (K.apart x hx).1 (K.apart x hx).2.1
  have topSlots : sTop.callerSlots = s.callerSlots := by
    unfold fundRecord at hTop
    obtain ⟨_, _, held, rest⟩ := (bind_ok_iff ..).mp hTop
    cases held
    split at rest
    · exact (CallLinked.tables_systemTransfer _ _ _ _ _ _ _ rest).2
    · obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp rest
      rfl
  have ownTop : OwnRecord sTop pdaAcc := hOwnT.of_header topSlots (by omega) fun x from_ to_ outside =>
    f1 x (by omega) (fun h => by
      unfold inSpan at h
      omega) (fun h => by
      unfold inSpan at h
      omega)
  have A := cpiExecAllocate_ok hPol (h1.trans hHand) (by omega) (by omega) L.system
    ((key1 _ L.systemSafe).trans hSysId) L.target ownTop hTR hAlloc
  have sp3N : sAlloc.stackSp.toNat = sTop.stackSp.toNat - 128 := by
    rw [A.stack, u64_sub_toNat_noWrap (by omega), h128]
  have hSpN := UInt64.le_iff_toNat_le.mp A.spaceLe
  have key3 : ∀ p, KeySafe payerAcc pdaAcc p → readPubkey sAlloc p = readPubkey s p :=
    fun p K => (readPubkey_eq_of_memEqRange (Nat.le_of_lt K.noWrap) fun x hx =>
      A.frame x (Nat.le_trans hStack (Nat.le_trans K.lo hx.1)) (K.apart x hx).2.2.1 fun h =>
        (K.apart x hx).2.2.2 ⟨h.1, Nat.lt_of_lt_of_le h.2 (Nat.add_le_add_left hSpN _)⟩).trans (key1 p K)
  -- The allocation changed the length, so what is known of the record is that there is none.
  have ownAlloc : OwnRecord sAlloc pdaAcc := by
    refine .of_noProgramRecord ?_
    rw [A.slots]
    refine ownTop.noProgramRecord A.plain ?_
    have at_ : (AccountView.keyPtr pdaAcc).toNat = pdaAcc.toNat + 8 := ptr_add ABI.accKeyOffset 8 (by omega)
    rw [memReadBytes_32_eq_pubkeyToBytes_mem, memReadBytes_32_eq_pubkeyToBytes_mem,
      memReadPubkey_eq_readPubkey sAlloc, memReadPubkey_eq_readPubkey sTop]
    refine congrArg pubkeyToBytes (readPubkey_eq_of_memEqRange (by omega) fun x hx => ?_)
    unfold inSpan at hx
    refine A.frame x (by omega) (fun h => by
      unfold inSpan at h
      omega) (fun h => by
      unfold inSpanNat at h
      omega)
  have B := cpiExecAssign_ok hPol (A.handler.trans (h1.trans hHand)) (by omega) (by omega)
    L.system ((key3 _ L.systemSafe).trans hSysId) L.target ownAlloc L.ownerSafe.lo L.ownerSafe.noWrap hAssign
  -- Words written by the transfer survive the later steps.
  have word : ∀ p : Ptr, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 8 ≤ 2 ^ 64 →
      (∀ x, inSpan p 8 x → ¬ inSpan (pdaAcc + ABI.accDataLenOffset) 8 x ∧
        ¬ inSpanNat (AccountView.ownerPtr pdaAcc) 32 x ∧ ¬ inSpanNat (dataPtr pdaAcc) space.toNat x) →
      t.readU64 p = sTop.readU64 p := fun p lo nw d =>
    readU64_eq_of_memEqRange nw fun x hx => by
      have hx' := Nat.le_trans hStack (Nat.le_trans lo hx.1)
      exact (B.frame x hx' (d x hx).2.1).trans (A.frame x hx' (d x hx).1 (d x hx).2.2)
  refine ⟨hSysId, hPW, hTW, hDist, B.handler.trans (A.handler.trans h1),
    B.caller.trans (A.caller.trans c1), ?_, ?_, hFund, hOv, A.spaceLe, ?_, ?_, ?_,
    B.owner.trans (key3 _ L.ownerSafe), fun x hx => ?_, fun x hx hN => ?_, ?_, ?_, fun h => (hEmpty h).1, fun h =>
      (hEmpty h).2, ownAlloc.of_header B.slots (by omega) fun x _ to_ outside =>
        B.frame x (by omega) fun h => by
          unfold inSpanNat at h
          omega⟩
  · refine (readU64_eq_of_memEqRange (by omega) fun x hx => ?_).trans A.wasEmpty
    unfold inSpan at hx
    refine (f1 x (by omega) ?_ ?_).symm
    · unfold inSpan
      omega
    · unfold inSpan
      omega
  · refine (readPubkey_eq_of_memEqRange (by omega) fun x hx => ?_).trans A.wasSystem
    unfold inSpan at hx
    refine (f1 x (by omega) ?_ ?_).symm
    · unfold inSpan
      omega
    · unfold inSpan
      omega
  · refine (word _ (by omega) (by omega) fun x hx => ?_).trans hP1
    unfold inSpan at hx
    unfold inSpan inSpanNat
    omega
  · refine (word _ (by omega) (by omega) fun x hx => ?_).trans hT1
    unfold inSpan at hx
    unfold inSpan inSpanNat
    omega
  · refine (readU64_eq_of_memEqRange (by omega) fun x hx => ?_).trans A.length
    unfold inSpan at hx
    refine B.frame x (by omega) ?_
    unfold inSpanNat
    omega
  · refine (B.frame x ?_ ?_).trans (A.zeroed x hx)
    · unfold inSpanNat at hx
      omega
    · unfold inSpanNat at hx ⊢
      omega
  · unfold createFootprint at hN
    simp only [not_or] at hN
    exact (B.frame x hx hN.2.2.2.1).trans ((A.frame x hx hN.2.2.1 hN.2.2.2.2).trans
      (f1 x hx hN.1 hN.2.1))
  · exact ((fundRecord_calls ⟨by omega, hRoom.2⟩ L.system hSysId hTop).trans
      (cpiExecAllocate_calls ⟨by omega, by omega⟩ L.system ((key1 _ L.systemSafe).trans hSysId) hAlloc)).trans
      (cpiExecAssign_calls ⟨by omega, by omega⟩ L.system ((key3 _ L.systemSafe).trans hSysId)
        ⟨L.ownerSafe.lo, Nat.le_of_lt L.ownerSafe.noWrap⟩ hAssign)
  · have h152 : (152 : UInt64).toNat = 152 := rfl
    have last : t.stackSp.toNat = sAlloc.stackSp.toNat - 152 := by
      rw [B.stack, u64_sub_toNat_noWrap (by omega), h152]
    omega

end LeanSVM.Verify.DslCreateRecord

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslCreateRecord."
