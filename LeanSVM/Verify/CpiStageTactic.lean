/-
  LeanSVM.Verify.CpiStageTactic
  Tier-2 generic CPI staging, PDA-signer framing, and post-CPI `commitTx` readback tactics
  (`CpiStagePlan`, `CpiStageFrame`, `CpiInvokeOutcome`, `ScratchConfined`, `svm_stage_cpi`,
  `svm_cpi_commit`).
  Strictly pure Lean 4 kernel proofs (`[propext, Classical.choice, Quot.sound]` only).
-/
import LeanSVM.Verify.CpiInvokeAuto
import LeanSVM.Verify.CpiStaging
import LeanSVM.Verify.CpiCommitAuto
import LeanSVM.Verify.MultiAccountFrameAuto
import LeanSVM.Verify.DispatchFrameTactic
import LeanSVM.Compiler.RuntimeContractCore
import LeanSVM.Verify.Hygiene

set_option autoImplicit false
namespace LeanSVM.Verify.CpiStageTactic
open LeanSVM LeanSVM.Verify LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.CpiStaging
open LeanSVM.Verify.MultiAccountFrameAuto LeanSVM.Verify.DispatchFrameTactic
open LeanSVM.Verify.MathSpecs
open LeanSVM.Compiler.ExecutionContract (AccMemEq)
open LeanSVM.Verify.AccountFrameAuto (StepFrame)

/-! ### 1. Stack-Confined Staging Actions (`ScratchConfined`) & PDA-Signer Combinators -/
/-- A staging action that preserves runtime metadata and writes only within `[buf, s₀.stackSp)`. -/
def ScratchConfined {α : Type} (s₀ : SvmState) (buf : Ptr) (m : SolanaM α) : Prop :=
  ∀ s r t, CpiScratchFrame buf s₀.stackSp s₀ s → m s = .ok r t → CpiScratchFrame buf s₀.stackSp s₀ t
namespace ScratchConfined
theorem pure {α : Type} {s₀ : SvmState} {buf : Ptr} (a : α) :
    ScratchConfined s₀ buf (Pure.pure a) := fun _ _ _ sc h => by
  cases h
  exact sc
theorem bind {α β : Type} {s₀ : SvmState} {buf : Ptr} {m : SolanaM α} {f : α → SolanaM β}
    (hm : ScratchConfined s₀ buf m) (hf : ∀ a, ScratchConfined s₀ buf (f a)) :
    ScratchConfined s₀ buf (m >>= f) := fun s r t sc h => by
  obtain ⟨a, u, h1, h2⟩ := (bind_ok_iff ..).mp h
  exact hf a u r t (hm s a u sc h1) h2
theorem storeU8 {s₀ : SvmState} {buf ptr off : Ptr} {v : UInt8}
    (hB : buf.toNat ≤ (ptr + off).toNat ∧ (ptr + off).toNat + 1 ≤ s₀.stackSp.toNat) :
    ScratchConfined s₀ buf (LeanSVM.storeU8 ptr off v) := fun s r t sc h => by
  cases r
  have ht := (storeU8_ok_iff ptr off v () s t).mp h
  refine sc.stepSpan hB (ht ▸ rfl) (ht ▸ rfl) (ht ▸ rfl) (ht ▸ rfl) (ht ▸ rfl) (ht ▸ rfl)
    (ht ▸ rfl) (orig := ht ▸ rfl) (sys := ht ▸ rfl) fun x hx => ?_
  have hne : x ≠ ptr + off := fun heq => hx (heq ▸ ⟨Nat.le_refl _, Nat.lt_succ_self _⟩)
  exact ht ▸ by simp [SvmState.writeU8, hne]
theorem storeU32 {s₀ : SvmState} {buf ptr off : Ptr} {v : UInt32}
    (hB : buf.toNat ≤ (ptr + off).toNat ∧ (ptr + off).toNat + 4 ≤ s₀.stackSp.toNat) :
    ScratchConfined s₀ buf (LeanSVM.storeU32 ptr off v) := fun s r t sc h => by
  cases r
  have ht := (storeU32_ok_iff ptr off v () s t).mp h
  exact sc.stepSpan hB (ht ▸ rfl) (ht ▸ rfl) (ht ▸ rfl) (ht ▸ rfl) (ht ▸ rfl) (ht ▸ rfl) (ht ▸ rfl)
    (fun x hx => ht ▸ mem_writeU32_outside s (ptr + off) x v (Nat.le_trans hB.2 (Nat.le_of_lt s₀.stackSp.toNat_lt)) hx)
    (orig := ht ▸ rfl) (sys := ht ▸ rfl)
theorem storeU64 {s₀ : SvmState} {buf ptr off v : Ptr}
    (hB : buf.toNat ≤ (ptr + off).toNat ∧ (ptr + off).toNat + 8 ≤ s₀.stackSp.toNat) :
    ScratchConfined s₀ buf (LeanSVM.storeU64 ptr off v) := fun s r t sc h => by
  cases r
  have ht := (storeU64_ok_iff ptr off v () s t).mp h
  exact sc.stepSpan hB (ht ▸ rfl) (ht ▸ rfl) (ht ▸ rfl) (ht ▸ rfl) (ht ▸ rfl) (ht ▸ rfl) (ht ▸ rfl)
    (fun x hx => ht ▸ mem_writeU64_outside_span s (ptr + off) x v
      (Nat.le_trans hB.2 (Nat.le_of_lt s₀.stackSp.toNat_lt)) hx)
    (orig := ht ▸ rfl) (sys := ht ▸ rfl)
private theorem sub_span {s₀ : SvmState} {buf sbuf off : Ptr} {tot w : Nat}
    (hTot : buf.toNat ≤ sbuf.toNat ∧ sbuf.toNat + tot ≤ s₀.stackSp.toNat) (hFit : off.toNat + w ≤ tot) :
    buf.toNat ≤ (sbuf + off).toNat ∧ (sbuf + off).toNat + w ≤ s₀.stackSp.toNat := by
  have hLt := s₀.stackSp.toNat_lt
  have hAdd : (sbuf + off).toNat = sbuf.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  omega
private theorem step64 {α : Type} {s₀ : SvmState} {buf p off v : Ptr} {tot : Nat} {k : Unit → SolanaM α}
    (hB : buf.toNat ≤ p.toNat ∧ p.toNat + tot ≤ s₀.stackSp.toNat) (hFit : off.toNat + 8 ≤ tot)
    (hk : ScratchConfined s₀ buf (k ())) : ScratchConfined s₀ buf (LeanSVM.storeU64 p off v >>= k) :=
  bind (storeU64 (sub_span hB hFit)) fun _ => hk
private theorem stepTagBump {α : Type} {s₀ : SvmState} {buf p : Ptr} {tag : UInt32} {bump : UInt8}
    {tot : Nat} {k : Unit → SolanaM α} (hB : buf.toNat ≤ p.toNat ∧ p.toNat + tot ≤ s₀.stackSp.toNat)
    (hFit : 5 ≤ tot) (hk : ScratchConfined s₀ buf (k ())) :
    ScratchConfined s₀ buf (LeanSVM.storeU32 p 0 tag >>= fun _ => LeanSVM.storeU8 p 4 bump >>= k) :=
  have h0 : (0 : UInt64).toNat = 0 := rfl
  have h4 : (4 : UInt64).toNat = 4 := rfl
  bind (storeU32 (sub_span hB (by omega))) fun _ => bind (storeU8 (sub_span hB (by omega))) fun _ => hk
theorem writePdaSigner1 {s₀ : SvmState} {buf sbuf seedPtr seedLen : Ptr}
    (hB : buf.toNat ≤ sbuf.toNat ∧ sbuf.toNat + 32 ≤ s₀.stackSp.toNat) :
    ScratchConfined s₀ buf (CPI.writePdaSigner1 sbuf seedPtr seedLen) := by
  unfold CPI.writePdaSigner1
  have h16 := sub_span (off := 16) (tot := 32) (w := 16) hB (by decide)
  exact step64 hB (by decide) (step64 hB (by decide) (step64 h16 (by decide) (step64 h16 (by decide) (pure _))))
theorem writePdaSigner2 {s₀ : SvmState} {buf sbuf : Ptr} {tagU32 : UInt32} {bump : UInt8}
    (hB : buf.toNat ≤ sbuf.toNat ∧ sbuf.toNat + 56 ≤ s₀.stackSp.toNat) :
    ScratchConfined s₀ buf (CPI.writePdaSigner2 sbuf tagU32 bump) := by
  unfold CPI.writePdaSigner2
  have h8 := sub_span (off := 8) (tot := 56) (w := 32) hB (by decide)
  have h40 := sub_span (off := 40) (tot := 56) (w := 16) hB (by decide)
  exact stepTagBump hB (by decide) (step64 h8 (by decide) (step64 h8 (by decide)
    (step64 h8 (by decide) (step64 h8 (by decide) (step64 h40 (by decide) (step64 h40 (by decide) (pure _)))))))
theorem writePdaSigner3 {s₀ : SvmState} {buf sbuf keySeedPtr : Ptr} {tagU32 : UInt32} {bump : UInt8}
    (hB : buf.toNat ≤ sbuf.toNat ∧ sbuf.toNat + 72 ≤ s₀.stackSp.toNat) :
    ScratchConfined s₀ buf (CPI.writePdaSigner3 sbuf tagU32 keySeedPtr bump) := by
  unfold CPI.writePdaSigner3
  have h8 := sub_span (off := 8) (tot := 72) (w := 48) hB (by decide)
  have h56 := sub_span (off := 56) (tot := 72) (w := 16) hB (by decide)
  exact stepTagBump hB (by decide) (step64 h8 (by decide) (step64 h8 (by decide)
    (step64 h8 (by decide) (step64 h8 (by decide) (step64 h8 (by decide) (step64 h8 (by decide)
      (step64 h56 (by decide) (step64 h56 (by decide) (pure _)))))))))
theorem writePdaSigner4 {s₀ : SvmState} {buf sbuf k1 k2 : Ptr} {tagU32 : UInt32} {bump : UInt8}
    (hB : buf.toNat ≤ sbuf.toNat ∧ sbuf.toNat + 88 ≤ s₀.stackSp.toNat) :
    ScratchConfined s₀ buf (CPI.writePdaSigner4 sbuf tagU32 k1 k2 bump) := by
  unfold CPI.writePdaSigner4
  have h8 := sub_span (off := 8) (tot := 88) (w := 64) hB (by decide)
  have h72 := sub_span (off := 72) (tot := 88) (w := 16) hB (by decide)
  exact stepTagBump hB (by decide) (step64 h8 (by decide) (step64 h8 (by decide)
    (step64 h8 (by decide) (step64 h8 (by decide) (step64 h8 (by decide) (step64 h8 (by decide)
      (step64 h8 (by decide) (step64 h8 (by decide) (step64 h72 (by decide) (step64 h72 (by decide) (pure _)))))))))))
theorem budget_sub {s₀ : SvmState} {reserve buf k : Ptr} {w : Nat}
    (b : CpiScratchBudget s₀ reserve buf) (hk : k.toNat + w ≤ reserve.toNat) :
    buf.toNat ≤ (buf + k).toNat ∧ (buf + k).toNat + w ≤ s₀.stackSp.toNat := b.fit hk
end ScratchConfined

/-! ### 2. `CpiStagePlan`, `CpiStageFrame`, and `CpiInvokeOutcome` Combinators -/

theorem accMemEq_of_scratchFrame {lo : Ptr} {s u : SvmState}
    (sc : CpiScratchFrame lo s.stackSp s u) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    AccMemEq u s := by
  have hSep : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  exact fun addr hLo => sc.agreeAbove addr (by omega)
theorem memEqOutside_of_scratchFrame {lo : Ptr} {s u : SvmState}
    (sc : CpiScratchFrame lo s.stackSp s u) :
    memEqOutside u.mem s.mem (fun x => x.toNat < s.stackSp.toNat) :=
  fun x hx => sc.agreeAbove x (Nat.le_of_not_lt hx)

/-- Declarative plan for a stack-staged CPI. -/
structure CpiStagePlan where
  reserve : UInt64
  order : CpiMarshalOrder
  program : AccountView
  entries : List MetaEntry
  views : List AccountView
  ix : Ptr → ByteSlice
  layout : Ptr → Ptr → CpiBufLayout
  ixWriter : Ptr → SolanaM Unit := fun _ => pure ()
  signerWriter : Ptr → SolanaM Ptr := fun _ => pure 0

/-- Canonical `metasFirst` plan with optional instruction-data and PDA-signer writers. -/
def CpiStagePlan.metasFirst (reserve : UInt64) (program : AccountView) (entries : List MetaEntry)
    (views : List AccountView) (ix : Ptr → ByteSlice) (ixWriter : Ptr → SolanaM Unit := fun _ => pure ())
    (signerWriter : Ptr → SolanaM Ptr := fun _ => pure 0) (signerCount : Ptr := 0) : CpiStagePlan :=
  ⟨reserve, .metasFirst, program, entries, views, ix,
    fun buf groups => metasFirstLayout buf entries views groups signerCount, ixWriter, signerWriter⟩

/-- Execute staging (`stackAlloc` + writers + `marshalLayout`) and optional `sysInvokeSignedC`. -/
@[inline] def CpiStagePlan.stage (P : CpiStagePlan) : SolanaM (Ptr × Ptr) := do
  let buf ← stackAlloc P.reserve
  P.ixWriter buf
  let groups ← P.signerWriter buf
  marshalLayout P.order (P.layout buf groups) P.program (P.ix buf)
  return (buf, groups)
@[inline] def CpiStagePlan.stageAndInvoke (P : CpiStagePlan) : SolanaM Unit := do
  let (buf, groups) ← P.stage
  let L := P.layout buf groups
  let rc ← sysInvokeSignedC L.ixPtr L.infosPtr (UInt64.ofNat L.views.length) L.groups L.count
  SolanaM.require (rc == 0) rc

/-- Bundled post-staging certificate (`CpiScratchBudget`, `CpiScratchFrame`, `CpiInvokeSpec`,
    `MetasReady`, `InfosReady`, `IxHdrReady`, `AccMemEq`, and `memEqOutside`). -/
structure CpiStageFrame (P : CpiStagePlan) (s u : SvmState) (buf groups : Ptr) : Prop where
  budget : CpiScratchBudget s P.reserve buf
  scratch : CpiScratchFrame buf s.stackSp s u
  wire : CpiInvokeSpec s u (P.layout buf groups).call P.program (P.ix buf) P.entries P.views
  metas : MetasReady u (P.layout buf groups).metasPtr P.entries
  infos : InfosReady s u (P.layout buf groups).infosPtr P.views
  hdr : IxHdrReady u (P.layout buf groups).ixPtr P.program.keyPtr (P.layout buf groups).metasPtr
    (UInt64.ofNat P.entries.length) (P.ix buf).ptr (P.ix buf).len
  accMemEq : AccMemEq u s
  memOutside : memEqOutside u.mem s.mem (fun x => x.toNat < s.stackSp.toNat)

section MetasFirstProj
variable {r : UInt64} {p : AccountView} {es : List MetaEntry} {vs : List AccountView}
  {ix : Ptr → ByteSlice} {iw : Ptr → SolanaM Unit} {sw : Ptr → SolanaM Ptr}
  {sc buf g k n dp dl : Ptr} {s u : SvmState}
theorem CpiStageFrame.metas_metasFirst
    (fr : CpiStageFrame (CpiStagePlan.metasFirst r p es vs ix iw sw sc) s u buf g) :
    MetasReady u (buf + 40) es := fr.metas
theorem CpiStageFrame.infos_metasFirst
    (fr : CpiStageFrame (CpiStagePlan.metasFirst r p es vs ix iw sw sc) s u buf g)
    (hk : UInt64.ofNat (40 + 16 * es.length) = k) : InfosReady s u (buf + k) vs := hk ▸ fr.infos
theorem CpiStageFrame.hdr_metasFirst
    (fr : CpiStageFrame (CpiStagePlan.metasFirst r p es vs ix iw sw sc) s u buf g)
    (hn : UInt64.ofNat es.length = n) (hdp : (ix buf).ptr = dp) (hdl : (ix buf).len = dl) :
    IxHdrReady u buf p.keyPtr (buf + 40) n dp dl := hn ▸ hdp ▸ hdl ▸ fr.hdr
end MetasFirstProj

/-- Bundled post-invoke certificate for `CpiStagePlan.stageAndInvoke`. -/
def CpiInvokeOutcome (P : CpiStagePlan) (s t : SvmState) : Prop :=
  let buf := s.stackSp - P.reserve
  ∃ u groups, CpiStageFrame P s u buf groups ∧
    SignedCpiCallSpec (P.layout buf groups).call u t ∧
    StepFrame (writableByte (P.layout buf groups).call u) P.reserve.toNat s t

private theorem marshalLayout_ixHdrReady {lo hi : Ptr} {s u : SvmState} {order : CpiMarshalOrder}
    {L : CpiBufLayout} {program : AccountView} {ix : ByteSlice}
    (fit : L.Fits lo hi) (run : marshalLayout order L program ix s = .ok () u) :
    IxHdrReady u L.ixPtr program.keyPtr L.metasPtr (UInt64.ofNat L.entries.length) ix.ptr ix.len := by
  have hIxHi : L.ixPtr.toNat + 40 ≤ STACK_MEM_HI.toNat := Nat.le_trans fit.ixBounds.2 fit.stackLimit
  cases order with
  | metasFirst =>
    obtain ⟨_, _, _, hRest⟩ := (bind_ok_iff ..).mp run
    obtain ⟨_, _, _, hIx⟩ := (bind_ok_iff ..).mp hRest
    exact IxHdrReady.of_write hIxHi hIx
  | infosFirst =>
    obtain ⟨_, _, _, hRest⟩ := (bind_ok_iff ..).mp run
    obtain ⟨_, _, _, hIx⟩ := (bind_ok_iff ..).mp hRest
    exact IxHdrReady.of_write hIxHi hIx

/-- One-shot staging theorem composing `stackAlloc`, `ixWriter`, `signerWriter`, and `marshalLayout`. -/
theorem CpiStagePlan.stage_spec {P : CpiStagePlan} {s u : SvmState} {buf groups : Ptr}
    (hRun : P.stage s = .ok (buf, groups) u) (aligned : ((P.reserve + 7) &&& 0xfffffffffffffff8) = P.reserve)
    (room : StackRoom s P.reserve.toNat) (bufNz : P.reserve < s.stackSp)
    (fit : ∀ g, (P.layout (s.stackSp - P.reserve) g).Fits (s.stackSp - P.reserve) s.stackSp)
    (hEntries : ∀ g, (P.layout (s.stackSp - P.reserve) g).entries = P.entries)
    (hViews : ∀ g, (P.layout (s.stackSp - P.reserve) g).views = P.views)
    (windows : ∀ a ∈ P.views, AccWindow a)
    (hIx : ScratchConfined s (s.stackSp - P.reserve) (P.ixWriter (s.stackSp - P.reserve)))
    (hSg : ScratchConfined s (s.stackSp - P.reserve) (P.signerWriter (s.stackSp - P.reserve))) :
    buf = s.stackSp - P.reserve ∧ CpiStageFrame P s u buf groups := by
  unfold CpiStagePlan.stage at hRun
  obtain ⟨p, s0, hAlloc, hRest⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨hp, rfl⟩ := (stackAlloc_ok_iff ..).mp hAlloc
  rw [aligned] at hp
  subst p
  obtain ⟨_, s1, hW1, hRest⟩ := (bind_ok_iff ..).mp hRest
  obtain ⟨g, s2, hW2, hRest⟩ := (bind_ok_iff ..).mp hRest
  obtain ⟨_, s3, hMar, hRet⟩ := (bind_ok_iff ..).mp hRest
  obtain ⟨hPair, rfl⟩ := (pure_ok_iff ..).mp hRet
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hPair
  have sc0 : CpiScratchFrame (s.stackSp - P.reserve) s.stackSp s
      { s with stackSp := s.stackSp - P.reserve } := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, rfl⟩
  have hFit := fit groups
  have hE := hEntries groups
  have hV := hViews groups
  obtain ⟨wire, sc3⟩ := marshalLayout_spec hFit (hSg _ groups s2 (hIx _ () s1 sc0 hW1) hW2)
    (Nat.le_refl _) (hV.symm ▸ windows) hMar
  have hdr := marshalLayout_ixHdrReady hFit hMar
  have hMetas : MetasReady u (P.layout (s.stackSp - P.reserve) groups).metasPtr
      (P.layout (s.stackSp - P.reserve) groups).entries := by
    have hm := wire.metas
    change decodeCpiMetas u.mem (u.readU64 ((P.layout (s.stackSp - P.reserve) groups).ixPtr + 8))
      (u.readU64 ((P.layout (s.stackSp - P.reserve) groups).ixPtr + 16)).toNat = _ at hm
    rw [hdr.2.2.1, hdr.2.2.2.1, UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt hFit.metasCount (by decide))] at hm
    exact ⟨Nat.le_trans hFit.metasBounds.2 hFit.stackLimit, hm⟩
  have hInfos : InfosReady s u (P.layout (s.stackSp - P.reserve) groups).infosPtr
      (P.layout (s.stackSp - P.reserve) groups).views := by
    have hi := wire.infos
    change decodeCpiInfos u.mem (P.layout (s.stackSp - P.reserve) groups).infosPtr
      (UInt64.ofNat (P.layout (s.stackSp - P.reserve) groups).views.length).toNat = _ at hi
    rw [UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt hFit.viewsCount (by decide))] at hi
    exact ⟨wire.infosEnd, hi⟩
  exact ⟨rfl, ⟨CpiScratchBudget.of_room room bufNz, sc3, hE ▸ hV ▸ wire, hE ▸ hMetas, hV ▸ hInfos,
    hE ▸ hdr, accMemEq_of_scratchFrame sc3 room.2, memEqOutside_of_scratchFrame sc3⟩⟩

/-- One-shot stage + `sysInvokeSignedC` theorem. -/
theorem CpiStagePlan.stageAndInvoke_spec {P : CpiStagePlan} {s t : SvmState}
    (hRun : P.stageAndInvoke s = .ok () t) (aligned : ((P.reserve + 7) &&& 0xfffffffffffffff8) = P.reserve)
    (room : StackRoom s P.reserve.toNat) (bufNz : P.reserve < s.stackSp)
    (fit : ∀ g, (P.layout (s.stackSp - P.reserve) g).Fits (s.stackSp - P.reserve) s.stackSp)
    (hEntries : ∀ g, (P.layout (s.stackSp - P.reserve) g).entries = P.entries)
    (hViews : ∀ g, (P.layout (s.stackSp - P.reserve) g).views = P.views)
    (windows : ∀ a ∈ P.views, AccWindow a)
    (hIx : ScratchConfined s (s.stackSp - P.reserve) (P.ixWriter (s.stackSp - P.reserve)))
    (hSg : ScratchConfined s (s.stackSp - P.reserve) (P.signerWriter (s.stackSp - P.reserve))) :
    CpiInvokeOutcome P s t := by
  unfold CpiStagePlan.stageAndInvoke at hRun
  obtain ⟨⟨buf, groups⟩, u, hStage, hSys⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨rfl, fr⟩ := CpiStagePlan.stage_spec hStage aligned room bufNz fit hEntries hViews windows hIx hSg
  dsimp only at hSys
  have sys : CpiStep (P.layout (s.stackSp - P.reserve) groups).call 0 u t := cpi_require_rc0_elim (err := id) hSys
  have inv := signedCall_of_run sys
  have hSpU : u.stackSp = s.stackSp - P.reserve := fr.scratch.sp
  have hSub : (s.stackSp - P.reserve).toNat = s.stackSp.toNat - P.reserve.toNat := u64_sub_toNat_noWrap room.1
  refine ⟨u, groups, fr, inv, ⟨?_, ?_, inv.frame.slotEq.trans fr.scratch.slot⟩⟩
  · intro x hOut
    have hGe : s.stackSp.toNat ≤ x.toNat := Nat.le_of_not_gt fun hlt => hOut (Or.inl hlt)
    exact (inv.frame.mem x fun hor => hor.elim (fun hlt => by rw [hSpU, hSub] at hlt
                                                              omega)
      (fun hw => hOut (Or.inr hw))).trans (fr.scratch.agreeAbove x hGe)
  · have hs := inv.frame.stack
    unfold StackStep at hs ⊢
    rw [hSpU, hSub] at hs
    omega

section MetasFirstSpecs
variable {reserve : UInt64} {program : AccountView} {entries : List MetaEntry}
  {views : List AccountView} {ix : Ptr → ByteSlice} {ixW : Ptr → SolanaM Unit}
  {sgW : Ptr → SolanaM Ptr} {sgCnt buf groups : Ptr} {s u t : SvmState}
theorem CpiStagePlan.stage_metasFirst_spec
    (hRun : (CpiStagePlan.metasFirst reserve program entries views ix ixW sgW sgCnt).stage s = .ok (buf, groups) u)
    (aligned : ((reserve + 7) &&& 0xfffffffffffffff8) = reserve) (room : StackRoom s reserve.toNat)
    (bufNz : reserve < s.stackSp) (lenFit : 40 + 16 * entries.length + 56 * views.length ≤ reserve.toNat)
    (mc : entries.length ≤ 255) (vc : views.length ≤ 255) (windows : ∀ a ∈ views, AccWindow a)
    (hIx : ScratchConfined s (s.stackSp - reserve) (ixW (s.stackSp - reserve)))
    (hSg : ScratchConfined s (s.stackSp - reserve) (sgW (s.stackSp - reserve))) :
    buf = s.stackSp - reserve ∧
    CpiStageFrame (CpiStagePlan.metasFirst reserve program entries views ix ixW sgW sgCnt) s u buf groups :=
  CpiStagePlan.stage_spec hRun aligned room bufNz
    (fun _ => (CpiScratchBudget.of_room room bufNz).fits_metasFirst lenFit mc vc)
    (fun _ => rfl) (fun _ => rfl) windows hIx hSg
theorem CpiStagePlan.stageAndInvoke_metasFirst_spec
    (hRun : (CpiStagePlan.metasFirst reserve program entries views ix ixW sgW sgCnt).stageAndInvoke s = .ok () t)
    (aligned : ((reserve + 7) &&& 0xfffffffffffffff8) = reserve) (room : StackRoom s reserve.toNat)
    (bufNz : reserve < s.stackSp) (lenFit : 40 + 16 * entries.length + 56 * views.length ≤ reserve.toNat)
    (mc : entries.length ≤ 255) (vc : views.length ≤ 255) (windows : ∀ a ∈ views, AccWindow a)
    (hIx : ScratchConfined s (s.stackSp - reserve) (ixW (s.stackSp - reserve)))
    (hSg : ScratchConfined s (s.stackSp - reserve) (sgW (s.stackSp - reserve))) :
    ∃ u groups,
      CpiStageFrame (CpiStagePlan.metasFirst reserve program entries views ix ixW sgW sgCnt) s u
        (s.stackSp - reserve) groups ∧
      SignedCpiCallSpec (metasFirstLayout (s.stackSp - reserve) entries views groups sgCnt).call u t ∧
      StepFrame (writableByte (metasFirstLayout (s.stackSp - reserve) entries views groups sgCnt).call u)
        reserve.toNat s t :=
  CpiStagePlan.stageAndInvoke_spec hRun aligned room bufNz
    (fun _ => (CpiScratchBudget.of_room room bufNz).fits_metasFirst lenFit mc vc)
    (fun _ => rfl) (fun _ => rfl) windows hIx hSg
end MetasFirstSpecs

/-! ### 3. Post-CPI `commitTx` Bridging Lemmas -/

theorem writesOnlyRanges_of_signedCpi {call : CpiCallArgs} {u t : SvmState} {ranges : List (Ptr × Nat)}
    (hInv : SignedCpiCallSpec call u t)
    (hSub : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → writableByte call u x → InAnyRange ranges x) :
    WritesOnlyRanges u t ranges := by
  intro x hGe hOut
  rw [hInv.writeback x]
  split
  · rename_i hw
    exact absurd (hSub x hGe hw) hOut
  · rfl
theorem writesOnlyRanges_of_stepFrame {W : Ptr → Prop} {k : Nat} {s t : SvmState} {ranges : List (Ptr × Nat)}
    (hFr : StepFrame W k s t) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSub : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → W x → InAnyRange ranges x) :
    WritesOnlyRanges s t ranges :=
  fun x hGe hOut => hFr.mem x fun hor => hor.elim (fun hlt => by omega) (fun hw => hOut (hSub x hGe hw))
theorem writesOnlyRanges_of_scratch_and_cpi {lo : Ptr} {s u t : SvmState} {ranges : List (Ptr × Nat)}
    (sc : CpiScratchFrame lo s.stackSp s u) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hCpi : WritesOnlyRanges u t ranges) : WritesOnlyRanges s t ranges :=
  fun x hGe hOut => (hCpi x hGe hOut).trans (sc.agreeAbove x (by omega))
theorem memEqOutside_of_writesOnlyRanges {s t : SvmState} {ranges : List (Ptr × Nat)}
    (hWr : WritesOnlyRanges s t ranges) :
    memEqOutside t.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat ∨ InAnyRange ranges x) :=
  fun x hx => hWr x (Nat.le_of_not_lt fun hlt => hx (Or.inl hlt)) (fun hin => hx (Or.inr hin))

section PostCpiCommit
variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
  {progId : Pubkey} {sPre t : SvmState} {W : Ptr → Prop} {k dIdx i offNat len : Nat}
  {off : UInt64} {dirty : List Nat} {ranges : List (Ptr × Nat)}
theorem cpi_commitTx_multiSlot_frame (hB : AgaveTxBounds c metas signers ix)
    (hPre : sPre.mem = (serializeTx c metas signers ix progId).mem)
    (hHi : sPre.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hFr : StepFrame W k sPre t)
    (hWSub : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → W x → InAnyRange ranges x)
    (hRSub : ∀ r ∈ ranges, ∃ i ∈ dirty, ∃ (hi : i < metas.length),
      (slotDataPtr c metas signers i).toNat ≤ r.1.toNat ∧
      r.1.toNat + r.2 ≤ (slotDataPtr c metas signers i).toNat + (c.acctOrEmpty (metas[i]'hi).key).data.size)
    (hValid : DirtySlotsValid c metas signers dirty) (hAbsent : DirtyCoversAbsent c metas dirty)
    (hDirtyLive : ∀ i ∈ dirty, ∀ (hi : i < metas.length),
      (c.acctOrEmpty (metas[i]'hi).key).lamports ≠ 0)
    (hLive : ∀ k, metaIsWritable metas k = true → ∀ a, c.accts k = some a → a.lamports ≠ 0) :
    MultiSlotCommitFrame c metas signers t dirty :=
  commitTx_multiSlot_frame_ranges hB hPre
    (writesOnlyRanges_of_stepFrame hFr hHi hWSub) hRSub hValid hAbsent hDirtyLive hLive
theorem cpi_commitTx_singleSlot_frame (hB : AgaveTxBounds c metas signers ix)
    (hPre : sPre.mem = (serializeTx c metas signers ix progId).mem)
    (hHi : sPre.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hFr : StepFrame W k sPre t)
    (hWSub : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → W x → InAnyRange [(slotDataPtr c metas signers dIdx + off, len)] x)
    (hd : dIdx < metas.length) (hNW : (slotDataPtr c metas signers dIdx).toNat + off.toNat < 2 ^ 64)
    (hFit : off.toNat + len ≤ (c.acctOrEmpty (metas[dIdx]'hd).key).data.size)
    (hValid : DirtySlotsValid c metas signers [dIdx]) (hAbsent : DirtyCoversAbsent c metas [dIdx])
    (hDirtyLive : (c.acctOrEmpty (metas[dIdx]'hd).key).lamports ≠ 0)
    (hLive : ∀ k, metaIsWritable metas k = true → ∀ a, c.accts k = some a → a.lamports ≠ 0) :
    MultiSlotCommitFrame c metas signers t [dIdx] := by
  refine cpi_commitTx_multiSlot_frame hB hPre hHi hFr hWSub ?_ hValid hAbsent
    (fun i hiMem hi => (List.mem_singleton.mp hiMem ▸ hDirtyLive)) hLive
  intro r hr
  simp only [List.mem_singleton] at hr
  subst hr
  dsimp only
  have hAdd := u64_add_toNat_noWrap hNW
  exact ⟨dIdx, List.mem_cons_self, hd, by omega, by omega⟩
theorem cpi_commitTx_dirty_unchanged_u64 {hi : i < metas.length} (hB : AgaveTxBounds c metas signers ix)
    (hPre : sPre.mem = (serializeTx c metas signers ix progId).mem)
    (hnd : ((txAccSpecs c metas signers)[i]'(specIdxLt hi)).isDup = false)
    (hFrame : MultiSlotCommitFrame c metas signers t dirty) (hiDirty : i ∈ dirty)
    (hWr : WritesOnlyRanges sPre t ranges) (hFit : offNat + 8 ≤ (c.acctOrEmpty (metas[i]'hi).key).data.size)
    (hDisj : SpanDisjointRanges (slotDataPtr c metas signers i + UInt64.ofNat offNat) 8 ranges) :
    byteArrayReadU64 ((commitTx c metas signers t).acctOrEmpty (metas[i]'hi).key).data offNat =
      byteArrayReadU64 (c.acctOrEmpty (metas[i]'hi).key).data offNat :=
  modifiedSlot_unchanged_u64 hB hPre hnd (hFrame.modified i hiDirty hi) hWr hFit hDisj
theorem cpi_commitTx_dirty_unchanged_pubkey {hi : i < metas.length} (hB : AgaveTxBounds c metas signers ix)
    (hPre : sPre.mem = (serializeTx c metas signers ix progId).mem)
    (hnd : ((txAccSpecs c metas signers)[i]'(specIdxLt hi)).isDup = false)
    (hFrame : MultiSlotCommitFrame c metas signers t dirty) (hiDirty : i ∈ dirty)
    (hWr : WritesOnlyRanges sPre t ranges) (hFit : offNat + 32 ≤ (c.acctOrEmpty (metas[i]'hi).key).data.size)
    (hDisj : SpanDisjointRanges (slotDataPtr c metas signers i + UInt64.ofNat offNat) 32 ranges) :
    byteArrayReadPubkey ((commitTx c metas signers t).acctOrEmpty (metas[i]'hi).key).data offNat =
      byteArrayReadPubkey (c.acctOrEmpty (metas[i]'hi).key).data offNat :=
  modifiedSlot_unchanged_pubkey hB hPre hnd (hFrame.modified i hiDirty hi) hWr hFit hDisj
end PostCpiCommit

/-! ### 4. `svm_stage_cpi` and `svm_cpi_commit` Tactics -/

/-- Discharge `SpanDisjointRanges` goals by splitting the range list and running `svm_disjoint_ptrs`. -/
macro "svm_span_disjoint_ranges" : tactic => `(tactic| (
  simp only [spanDisjointRanges_append, spanDisjointRanges_cons, spanDisjointRanges_nil, and_true, true_and]
  all_goals (first | trivial | svm_disjoint_ptrs)))
macro "svm_fast_assump" : tactic => `(tactic| (
  try dsimp only [UInt64.reduceToNat]
  with_reducible assumption))
macro "svm_pda_budget" : tactic => `(tactic| exact ScratchConfined.budget_sub
  (CpiScratchBudget.of_room (by svm_fast_assump) (by first | svm_fast_assump | omega))
  (by first | svm_fast_assump | decide | omega))
macro "svm_len_arith" : tactic => `(tactic| (
  simp only [List.length_cons, List.length_nil]
  decide))
macro "svm_pda " t:term : tactic => `(tactic| (
  with_reducible apply $t
  svm_pda_budget))
macro "svm_scratch_confined" : tactic => `(tactic| first
  | svm_fast_assump | with_reducible exact ScratchConfined.pure _
  | svm_pda ScratchConfined.writePdaSigner1 | svm_pda ScratchConfined.writePdaSigner2
  | svm_pda ScratchConfined.writePdaSigner3 | svm_pda ScratchConfined.writePdaSigner4)
macro "svm_proj " t:term : tactic => `(tactic| (
  with_reducible apply $t
  all_goals (first | svm_fast_assump | rfl)))
macro "svm_stage_goals" : tactic => `(tactic|
  all_goals (first | svm_fast_assump | decide | svm_scratch_confined | svm_len_arith | omega))
macro "svm_stage_goals_gen" : tactic => `(tactic|
  all_goals (first | svm_fast_assump | exact (fun _ => rfl) | decide | svm_scratch_confined | svm_len_arith | omega))

/-- Close `CpiScratchBudget`, `MetasReady`, `InfosReady`, `IxHdrReady`, `AccMemEq`, `memEqOutside`,
    `CpiInvokeSpec`, `CpiScratchFrame`, `CpiBufLayout.Fits`, and `ScratchConfined` subgoals, OR
    peel a `CpiStagePlan.stage` / `stageAndInvoke` hypothesis `h`, with zero panics on non-matches. -/
syntax "svm_stage_cpi" (colGt ident)? : tactic

macro_rules
  | `(tactic| svm_stage_cpi) => `(tactic| first
      | svm_fast_assump | svm_proj CpiStageFrame.accMemEq | svm_proj CpiStageFrame.metas_metasFirst
      | svm_proj CpiStageFrame.infos_metasFirst | svm_proj CpiStageFrame.hdr_metasFirst
      | svm_proj CpiStageFrame.budget | svm_proj CpiStageFrame.memOutside
      | svm_proj CpiStageFrame.metas | svm_proj CpiStageFrame.infos | svm_proj CpiStageFrame.hdr
      | svm_proj CpiStageFrame.wire | svm_proj CpiStageFrame.scratch | svm_proj memEqOutside_of_scratchFrame
      | (with_reducible apply accMemEq_of_scratchFrame
         all_goals (first | svm_fast_assump | omega))
      | (with_reducible apply CpiScratchBudget.of_room
         all_goals (first | svm_fast_assump | omega))
      | (with_reducible apply CpiScratchBudget.fits_metasFirst
         all_goals (first | svm_fast_assump | decide | svm_len_arith | omega))
      | svm_scratch_confined)
  | `(tactic| svm_stage_cpi $h:ident) => `(tactic| first
      | (replace $h:ident := (by
          with_reducible refine CpiStagePlan.stageAndInvoke_metasFirst_spec $h ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
          svm_stage_goals))
      | (replace $h:ident := (by
          with_reducible refine CpiStagePlan.stage_metasFirst_spec $h ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
          svm_stage_goals)
         obtain ⟨hBuf, $h:ident⟩ := $h
         try subst hBuf)
      | (replace $h:ident := (by
          with_reducible refine CpiStagePlan.stageAndInvoke_spec $h ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
          svm_stage_goals_gen))
      | (replace $h:ident := (by
          with_reducible refine CpiStagePlan.stage_spec $h ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
          svm_stage_goals_gen)
         obtain ⟨hBuf, $h:ident⟩ := $h
         try subst hBuf))

macro "svm_commit_proj " t:term : tactic => `(tactic| (
  apply $t
  all_goals (first | assumption | decide)))
macro "svm_commit_field " t:term : tactic => `(tactic| (
  apply $t
  all_goals (first | assumption | svm_span_disjoint_ranges | omega)))
macro "svm_commit_frame " t:term : tactic => `(tactic| (
  apply $t
  all_goals (first | assumption | svm_disjoint_ptrs | omega)))
macro "svm_commit_wr " t:term : tactic => `(tactic| (
  apply $t
  all_goals (first | assumption | omega)))

/-- Close post-CPI `commitTx` untouched-account, read-only account, unmodified dirty-slot field,
    `MultiSlotCommitFrame`, `WritesOnlyRanges`, and raw post-CPI untouched-field readback goals
    via `MultiAccountFrameAuto` and `DispatchFrameTactic.svm_dispatch_frame`. -/
macro "svm_cpi_commit" : tactic => `(tactic| first
    | assumption | svm_commit_proj MultiSlotCommitFrame.untouched | svm_commit_proj MultiSlotCommitFrame.readOnly
    | svm_commit_proj MultiSlotCommitFrame.untouched_acctOrEmpty
    | svm_commit_proj MultiSlotCommitFrame.readOnly_acctOrEmpty
    | svm_commit_field cpi_commitTx_dirty_unchanged_u64 | svm_commit_field cpi_commitTx_dirty_unchanged_pubkey
    | svm_commit_frame cpi_commitTx_singleSlot_frame | svm_commit_frame cpi_commitTx_multiSlot_frame
    | svm_commit_wr writesOnlyRanges_of_stepFrame | svm_commit_wr writesOnlyRanges_of_signedCpi
    | svm_dispatch_frame)

/-! ### 5. Self-Contained Synthetic Benchmarks (`< 20k` Heartbeats) & Negative Regression -/

namespace SelfTest
open Lean Elab Tactic in
local elab "check_cpi_budget " name:str tac:tacticSeq : tactic => do
  let start ← IO.getNumHeartbeats
  evalTactic tac
  let used := (← IO.getNumHeartbeats) - start
  if used ≥ 20000 * 1000 then throwError "{name.getString} used {used / 1000} heartbeats (limit: 20000)"
  logInfo m!"{name.getString}: {used / 1000} heartbeats"

/-- Benchmark 1: 4-account signed CPI (`writePdaSigner1`) staging + `AccMemEq` + dispatch in 3 lines. -/
private theorem bench_4acct_signed_cpi_stage_and_invoke
    (s t : SvmState) (prog a0 a1 a2 a3 : AccountView) (ix : ByteSlice) (seedPtr seedLen : Ptr)
    (hRoom : StackRoom s 360) (hNz : (360 : UInt64) < s.stackSp) (hWins : ∀ a ∈ [a0, a1, a2, a3], AccWindow a)
    (hRun : (CpiStagePlan.metasFirst 360 prog [(a0, 1, 0), (a1, 1, 0), (a2, 0, 0), (a3, 0, 1)]
      [a0, a1, a2, a3] (fun _ => ix) (fun _ => pure ())
      (fun buf => CPI.writePdaSigner1 (buf + 328) seedPtr seedLen) 1).stageAndInvoke s = .ok () t) :
    let buf := s.stackSp - 360
    ∃ u groups, AccMemEq u s ∧
      MetasReady u (buf + 40) [(a0, 1, 0), (a1, 1, 0), (a2, 0, 0), (a3, 0, 1)] ∧
      InfosReady s u (buf + 104) [a0, a1, a2, a3] ∧ IxHdrReady u buf prog.keyPtr (buf + 40) 4 ix.ptr ix.len ∧
      SignedCpiCallSpec (metasFirstLayout buf [(a0, 1, 0), (a1, 1, 0), (a2, 0, 0), (a3, 0, 1)]
        [a0, a1, a2, a3] groups 1).call u t := by
  check_cpi_budget "4-account signed CPI staging + AccMemEq + dispatch"
    svm_stage_cpi hRun
    obtain ⟨u, groups, hStage, hInv, _⟩ := hRun
    exact ⟨u, groups, by svm_stage_cpi, by svm_stage_cpi, by svm_stage_cpi, by svm_stage_cpi, hInv⟩

/-- Benchmark 2: Post-CPI `commitTx` untouched-account + unmodified dirty-slot fields via `svm_cpi_commit`. -/
private theorem bench_post_cpi_commit_readback
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    {sPre t : SvmState} {W : Ptr → Prop} {k dIdx : Nat} {kClean : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) (hPre : sPre.mem = (serializeTx c metas signers ix progId).mem)
    (hHi : sPre.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hFr : StepFrame W k sPre t)
    (hd : dIdx < metas.length) (hnd : ((txAccSpecs c metas signers)[dIdx]'(specIdxLt hd)).isDup = false)
    (hSz : 128 ≤ (c.acctOrEmpty (metas[dIdx]'hd).key).data.size)
    (hNW : (slotDataPtr c metas signers dIdx).toNat + 128 < 2 ^ 64)
    (hWSub : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → W x → InAnyRange [(slotDataPtr c metas signers dIdx + 64, 8)] x)
    (hValid : DirtySlotsValid c metas signers [dIdx]) (hAbsent : DirtyCoversAbsent c metas [dIdx])
    (hDirtyLive : (c.acctOrEmpty (metas[dIdx]'hd).key).lamports ≠ 0)
    (hLive : ∀ k, metaIsWritable metas k = true → ∀ a, c.accts k = some a → a.lamports ≠ 0)
    (hClean : kClean ∉ dirtyKeysOfMetas metas [dIdx]) :
    (commitTx c metas signers t).accts kClean = c.accts kClean ∧
    byteArrayReadU64 ((commitTx c metas signers t).acctOrEmpty (metas[dIdx]'hd).key).data 0 =
      byteArrayReadU64 (c.acctOrEmpty (metas[dIdx]'hd).key).data 0 ∧
    byteArrayReadPubkey ((commitTx c metas signers t).acctOrEmpty (metas[dIdx]'hd).key).data 8 =
      byteArrayReadPubkey (c.acctOrEmpty (metas[dIdx]'hd).key).data 8 := by
  check_cpi_budget "post-CPI commitTx untouched-account + dirty-field readback"
    have hWr : WritesOnlyRanges sPre t [(slotDataPtr c metas signers dIdx + 64, 8)] := by svm_cpi_commit
    have hCommit : MultiSlotCommitFrame c metas signers t [dIdx] := by svm_cpi_commit
    have hIn : dIdx ∈ [dIdx] := List.mem_cons_self
    refine ⟨by svm_cpi_commit, by svm_cpi_commit, by svm_cpi_commit⟩

/-- Negative regression: `svm_stage_cpi` and `svm_cpi_commit` fail cleanly with zero panics. -/
example {s t : SvmState} {m : SolanaM Unit} (hRun : m s = .ok () t) (hEq : s = t) :
    m s = .ok () t ∧ s = t := by
  fail_if_success svm_stage_cpi missingHyp
  fail_if_success svm_stage_cpi hRun
  fail_if_success svm_stage_cpi hEq
  fail_if_success svm_stage_cpi
  fail_if_success svm_cpi_commit
  exact ⟨hRun, hEq⟩
end SelfTest
end LeanSVM.Verify.CpiStageTactic
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CpiStageTactic."
