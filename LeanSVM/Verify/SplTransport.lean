import LeanSVM.Verify.ConstructiveAuto
import LeanSVM.Verify.Hygiene

/-! Transport and amount-retargeting for the classic SPL Token transfer contract
`TransferInputsGeneral`. -/

namespace LeanSVM.Verify.SplTransport

open LeanSVM WireAuto.CpiBufAuto ConstructiveAuto

/-- The non-memory state fields the SPL CPI transfer contract reads. -/
def TailMeta (s t : SvmState) : Prop :=
  t.cpiHandler = s.cpiHandler ∧
  t.callerProgramId = s.callerProgramId ∧
  t.txDataAllocated = s.txDataAllocated ∧
  t.callerSlotPrivileges = s.callerSlotPrivileges ∧
  t.cpiBaselineMem = s.cpiBaselineMem ∧
  t.linkedCalleeProgs = s.linkedCalleeProgs ∧
  t.callerSlots = s.callerSlots ∧
  ∀ acc mustBeNonExec,
    AgaveAuto.CallerSlotConsistent s acc mustBeNonExec →
      AgaveAuto.CallerSlotConsistent t acc mustBeNonExec

theorem TailMeta.refl (s : SvmState) : TailMeta s s := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ h => h⟩

theorem TailMeta.trans {s t u : SvmState} (h1 : TailMeta s t) (h2 : TailMeta t u) : TailMeta s u :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1,
    h2.2.2.2.2.1.trans h1.2.2.2.2.1, h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1,
    h2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1,
    fun acc m h => h2.2.2.2.2.2.2.2 acc m (h1.2.2.2.2.2.2.2 acc m h)⟩

/-- A state differing only in memory and stack pointer keeps the CPI metadata. -/
theorem TailMeta.of_plain {s t : SvmState} (h : ∃ m sp, t = { s with mem := m, stackSp := sp })
    (hSlots : ∀ acc mustBeNonExec,
      AgaveAuto.CallerSlotConsistent s acc mustBeNonExec →
        AgaveAuto.CallerSlotConsistent t acc mustBeNonExec) :
    TailMeta s t := by
  obtain ⟨m, sp, e⟩ := h
  subst e
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hSlots⟩

/-- Account-window reads of `t` agree with `s` on the five SPL CPI accounts. -/
theorem acct_reads {s t : SvmState} {tp qv qm dt au : AccountView}
    (aT : AccMemUnchanged t s tp 88) (aV : AccMemUnchanged t s qv 253)
    (aM : AccMemUnchanged t s qm 170) (aD : AccMemUnchanged t s dt 253)
    (aA : AccMemUnchanged t s au 88)
    (iT : inAccMem tp 88) (iV : inAccMem qv 253) (iM : inAccMem qm 170) (iD : inAccMem dt 253)
    (iA : inAccMem au 88) :
    accKey t tp = accKey s tp ∧ accKey t qv = accKey s qv ∧ accKey t qm = accKey s qm ∧
    accKey t dt = accKey s dt ∧ accKey t au = accKey s au ∧
    accOwner t qv = accOwner s qv ∧ accOwner t qm = accOwner s qm ∧ accOwner t dt = accOwner s dt ∧
    t.readU64 (qv + ABI.accDataLenOffset) = s.readU64 (qv + ABI.accDataLenOffset) ∧
    t.readU64 (qm + ABI.accDataLenOffset) = s.readU64 (qm + ABI.accDataLenOffset) ∧
    t.readU64 (dt + ABI.accDataLenOffset) = s.readU64 (dt + ABI.accDataLenOffset) ∧
    t.mem (qv + ABI.accIsWritableOffset) = s.mem (qv + ABI.accIsWritableOffset) ∧
    t.mem (dt + ABI.accIsWritableOffset) = s.mem (dt + ABI.accIsWritableOffset) ∧
    t.mem (qm.dataPtr + 45) = s.mem (qm.dataPtr + 45) ∧
    t.mem (qm.dataPtr + 44) = s.mem (qm.dataPtr + 44) ∧
    t.mem (qv.dataPtr + 108) = s.mem (qv.dataPtr + 108) ∧
    t.mem (dt.dataPtr + 108) = s.mem (dt.dataPtr + 108) ∧
    readPubkey t qv.dataPtr = readPubkey s qv.dataPtr ∧
    readPubkey t dt.dataPtr = readPubkey s dt.dataPtr ∧
    readPubkey t (qv.dataPtr + 32) = readPubkey s (qv.dataPtr + 32) ∧
    readPubkey t (qv.dataPtr + 76) = readPubkey s (qv.dataPtr + 76) ∧
    t.readU32 (qv.dataPtr + 109) = s.readU32 (qv.dataPtr + 109) ∧
    t.readU32 (dt.dataPtr + 109) = s.readU32 (dt.dataPtr + 109) ∧
    t.readU32 (qv.dataPtr + 72) = s.readU32 (qv.dataPtr + 72) ∧
    splBalance t qv = splBalance s qv ∧ splBalance t dt = splBalance s dt := by
  have rg {a sz : UInt64} (o w : UInt64) (A : AccMemUnchanged t s a sz) (iv : inAccMem a sz.toNat)
      (fit : o.toNat + w.toNat ≤ sz.toNat) :
      (a + o).toNat + w.toNat ≤ 2 ^ 64 ∧ memEqRange s.mem t.mem (a + o) w :=
    have h := (iv.spanValid (Nat.le_refl _)).field_noWrap fit
    ⟨h.2.1, memEqRange_symm (fun x hx => A x ((iv.spanValid (Nat.le_refl _)).inSpan_sub fit hx))⟩
  unfold accKey accOwner splBalance AccountView.keyPtr AccountView.ownerPtr AccountView.dataPtr
  simp only [SPL_TOKEN_AMOUNT_OFF.eq_1, u64_add_assoc]
  and_intros
  all_goals first
    | exact (rg _ 32 (by assumption) (by assumption) (by decide)).elim fun h e =>
        (readPubkey_eq_of_memEqRange h e).symm
    | exact (rg _ 8 (by assumption) (by assumption) (by decide)).elim fun h e =>
        (readU64_eq_of_memEqRange h e).symm
    | exact (rg _ 4 (by assumption) (by assumption) (by decide)).elim fun h e =>
        (readU32_eq_of_memEqRange h e).symm
    | exact ((rg _ 1 (by assumption) (by assumption) (by decide)).2 _
        ⟨Nat.le_refl _, Nat.lt_add_one _⟩).symm

/-- Transport the SPL account checks across direct ledger writes. The runtime recomputes
    the baseline check and four caller slots against the new memory. -/
theorem transfer_after_writes {s t : SvmState} {tp qv qm dt au : AccountView} {amt : UInt64}
    {dec : UInt8} (I : TransferInputsGeneral s tp qv qm dt au amt dec)
    (handler : t.cpiHandler = s.cpiHandler) (budget : t.txDataAllocated = s.txDataAllocated)
    (privileges : t.callerSlotPrivileges = s.callerSlotPrivileges)
    (linked : t.linkedCalleeProgs = s.linkedCalleeProgs) (recorded : t.callerSlots = s.callerSlots)
    (baseline : TransferBaseline t)
    (source : AgaveAuto.CallerSlotConsistent t qv true) (mint : AgaveAuto.CallerSlotConsistent t qm false)
    (dest : AgaveAuto.CallerSlotConsistent t dt true) (authority : AgaveAuto.CallerSlotConsistent t au false)
    (aT : AccMemUnchanged t s tp 88) (aV : AccMemUnchanged t s qv 253)
    (aM : AccMemUnchanged t s qm 170) (aD : AccMemUnchanged t s dt 253)
    (aA : AccMemUnchanged t s au 88) :
    TransferInputsGeneral t tp qv qm dt au amt dec := by
  obtain ⟨kT, kV, kM, kD, kA, oV, oM, oD, zV, zM, zD, wV, wD, mI, mD, vS, dS, vM, dM, vA, vP, vN, dN,
    vDel, bV, bD⟩ := acct_reads aT aV aM aD aA I.tokenSpan I.sourceSpan I.mintSpan I.destSpan
    I.authoritySpan
  have wr (a : AccountView)
      (h : t.mem (a + ABI.accIsWritableOffset) = s.mem (a + ABI.accIsWritableOffset))
      (hs : SplTokenSpecs.accCallerWritable s a = true) :
      SplTokenSpecs.accCallerWritable t a = true := by
    unfold SplTokenSpecs.accCallerWritable at hs ⊢
    rw [privileges, h]
    exact hs
  have ca (a : AccountView)
      (same : ∀ x : UInt64, a.toNat ≤ x.toNat → x.toNat < a.toNat + 88 → t.mem x = s.mem x)
      (h : CallerAccount s a) : CallerAccount t a := by
    obtain ⟨lo, fits, priv, rec⟩ := h
    exact ⟨lo, fits, by rw [privileges]; exact priv, rec.of_header recorded fits same⟩
  have windows : ∀ a ∈ [qv, qm, dt, au],
      a.toNat + 88 ≤ 2 ^ 64 ∧ ∀ x : UInt64, a.toNat ≤ x.toNat → x.toNat < a.toNat + 88 → t.mem x = s.mem x := by
    intro a ha
    have sub {b : AccountView} {n : UInt64} (kept : AccMemUnchanged t s b n) (long : 88 ≤ n.toNat) :
        ∀ x : UInt64, b.toNat ≤ x.toNat → x.toNat < b.toNat + 88 → t.mem x = s.mem x :=
      fun x lo hi => kept x ⟨lo, Nat.lt_of_lt_of_le hi (Nat.add_le_add_left long _)⟩
    refine ⟨(I.callerSlots a ha).2.1, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl <;>
      first
        | exact sub aV (by decide) | exact sub aM (by decide)
        | exact sub aD (by decide) | exact sub aA (by decide)
  have plain (a : AccountView) (ha : a ∈ [qv, qm, dt, au])
      (byte : s.readU8 (a + ABI.accIsExecutableOffset) = 0) : t.readU8 (a + ABI.accIsExecutableOffset) = 0 := by
    have small : (ABI.accIsExecutableOffset : UInt64).toNat = 3 := rfl
    have at_ : (a + ABI.accIsExecutableOffset).toNat = a.toNat + 3 := by
      have := (windows a ha).1
      rw [u64_add_toNat_noWrap (by omega), small]
    exact ((windows a ha).2 _ (by omega) (by omega)).trans byte
  exact
    { records := fun a ha => (I.records a ha).of_header recorded (windows a ha).1
        fun x from_ to_ _ => (windows a ha).2 x from_ to_
      sourcePlain := plain qv (by simp) I.sourcePlain
      destPlain := plain dt (by simp) I.destPlain
      handler := handler.trans I.handler
      budget := budget.symm ▸ I.budget
      tokenSpan := I.tokenSpan, sourceSpan := I.sourceSpan, mintSpan := I.mintSpan
      destSpan := I.destSpan, authoritySpan := I.authoritySpan
      tokenKey := kT.trans I.tokenKey
      sourceOwner := oV.trans I.sourceOwner, mintOwner := oM.trans I.mintOwner
      destOwner := oD.trans I.destOwner
      sourceSize := zV.trans I.sourceSize, mintSize := zM.trans I.mintSize
      destSize := zD.trans I.destSize
      sourceWritable := wr _ wV I.sourceWritable, destWritable := wr _ wD I.destWritable
      mintInitialized := mI.trans I.mintInitialized, mintDecimals := mD.trans I.mintDecimals
      sourceInitialized := vS.trans I.sourceInitialized
      destInitialized := dS.trans I.destInitialized
      sourceMint := vM.trans (I.sourceMint.trans kM.symm)
      destMint := dM.trans (I.destMint.trans kM.symm)
      sourceNonNative := vN.trans I.sourceNonNative, destNonNative := dN.trans I.destNonNative
      sourceAuthority := vA.trans (I.sourceAuthority.trans kA.symm)
      noMatchingDelegate := by
        rw [vDel, vP, kA]
        exact I.noMatchingDelegate
      distinct := by
        rw [kV, kD]
        exact I.distinct
      mintDistinct := by
        rw [kM, kD]
        exact I.mintDistinct
      srcMintDistinct := by
        rw [kV, kM]
        exact I.srcMintDistinct
      authCanonical := by
        rw [kA, kV, kD, kM]
        exact I.authCanonical
      balanceDisjoint := I.balanceDisjoint, srcDstDisjoint := I.srcDstDisjoint
      srcMintDisjoint := I.srcMintDisjoint, dstMintDisjoint := I.dstMintDisjoint
      debit := bV.symm ▸ I.debit
      credit := bD.symm ▸ I.credit
      baseline := baseline
      directMode := by
        rw [linked]
        exact I.directMode
      callerSlots := fun a ha => ca a (by
        have sub {b : AccountView} {n : UInt64} (kept : AccMemUnchanged t s b n) (long : 88 ≤ n.toNat) :
            ∀ x : UInt64, b.toNat ≤ x.toNat → x.toNat < b.toNat + 88 → t.mem x = s.mem x :=
          fun x lo hi => kept x ⟨lo, Nat.lt_of_lt_of_le hi (Nat.add_le_add_left long _)⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl <;>
          first
            | exact sub aV (by decide) | exact sub aM (by decide)
            | exact sub aD (by decide) | exact sub aA (by decide)) (I.callerSlots a ha)
      sourceSlotOk := source, mintSlotOk := mint, destSlotOk := dest, authSlotOk := authority }

/-- A caller without a snapshot only needs to preserve the metadata and the five account windows. -/
theorem transfer_transport_core {s t : SvmState} {tp qv qm dt au : AccountView} {amt : UInt64}
    {dec : UInt8} (I : TransferInputsGeneral s tp qv qm dt au amt dec) (M : TailMeta s t)
    (hBase : s.cpiBaselineMem = none)
    (aT : AccMemUnchanged t s tp 88) (aV : AccMemUnchanged t s qv 253)
    (aM : AccMemUnchanged t s qm 170) (aD : AccMemUnchanged t s dt 253)
    (aA : AccMemUnchanged t s au 88) :
    TransferInputsGeneral t tp qv qm dt au amt dec := by
  obtain ⟨handler, _, budget, privileges, base, linked, recorded, slots⟩ := M
  exact transfer_after_writes I handler budget privileges linked recorded (fun h => absurd h (by simp [base, hBase]))
    (slots _ _ I.sourceSlotOk) (slots _ _ I.mintSlotOk) (slots _ _ I.destSlotOk) (slots _ _ I.authSlotOk)
    aT aV aM aD aA

/-- Transport the SPL transfer contract across a state that kept the five account windows and the
CPI metadata, with no baseline snapshot and no linked callee (drop-in form, `hLinked` is redundant,
see `transfer_transport_core`). -/
theorem transfer_transport
    {s t : SvmState} {tp qv qm dt au : AccountView} {amt : UInt64} {dec : UInt8}
    (I : TransferInputsGeneral s tp qv qm dt au amt dec)
    (M : TailMeta s t)
    (hBase : s.cpiBaselineMem = none)
    (hLinked : s.linkedCalleeProgs = [])
    (aT : AccMemUnchanged t s tp 88)
    (aV : AccMemUnchanged t s qv 253)
    (aM : AccMemUnchanged t s qm 170)
    (aD : AccMemUnchanged t s dt 253)
    (aA : AccMemUnchanged t s au 88) :
    TransferInputsGeneral t tp qv qm dt au amt dec := by
  have _unused := hLinked
  exact transfer_transport_core I M hBase aT aV aM aD aA

/-- Only `debit` and `credit` mention the transfer amount. -/
theorem reamount
    {s : SvmState} {tp qv qm dt au : AccountView} {a0 a1 : UInt64} {dec : UInt8}
    (I : TransferInputsGeneral s tp qv qm dt au a0 dec)
    (debit : a1.toNat ≤ (splBalance s qv).toNat)
    (credit : (splBalance s dt).toNat + a1.toNat < 2 ^ 64) :
    TransferInputsGeneral s tp qv qm dt au a1 dec :=
  ⟨I.handler, I.budget, I.tokenSpan, I.sourceSpan, I.mintSpan, I.destSpan, I.authoritySpan,
    I.tokenKey, I.sourceOwner, I.mintOwner, I.destOwner, I.sourceSize, I.mintSize, I.destSize,
    I.sourceWritable, I.destWritable, I.mintInitialized, I.mintDecimals, I.sourceInitialized,
    I.destInitialized, I.sourceMint, I.destMint, I.sourceNonNative, I.destNonNative,
    I.sourceAuthority, I.noMatchingDelegate, I.distinct, I.mintDistinct, I.srcMintDistinct,
    I.authCanonical, I.balanceDisjoint, I.srcDstDisjoint, I.srcMintDisjoint, I.dstMintDisjoint,
    debit, credit, I.baseline, I.directMode, I.callerSlots,
    I.sourceSlotOk, I.mintSlotOk, I.destSlotOk, I.authSlotOk, I.records, I.sourcePlain, I.destPlain⟩

end LeanSVM.Verify.SplTransport

/-- Dot-notation alias on `TransferInputsGeneral` so clients can write `spl.reamount debit credit`. -/
theorem LeanSVM.Verify.ConstructiveAuto.TransferInputsGeneral.reamount
    {s : SvmState} {tp qv qm dt au : AccountView} {a0 a1 : UInt64} {dec : UInt8}
    (I : LeanSVM.Verify.ConstructiveAuto.TransferInputsGeneral s tp qv qm dt au a0 dec)
    (debit : a1.toNat ≤ (LeanSVM.Verify.splBalance s qv).toNat)
    (credit : (LeanSVM.Verify.splBalance s dt).toNat + a1.toNat < 2 ^ 64) :
    LeanSVM.Verify.ConstructiveAuto.TransferInputsGeneral s tp qv qm dt au a1 dec :=
  LeanSVM.Verify.SplTransport.reamount I debit credit

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.SplTransport."
