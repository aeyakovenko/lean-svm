/-
  LeanSVM.Verify.TxCpiFrameAuto: Program-agnostic `ActFrame`, `TxInv`, and indexed CPI trail specs.
-/
import LeanSVM.Verify.SymExec
import LeanSVM.Verify.CpiInvokeAuto
import LeanSVM.Verify.CpiCallerTransport
import LeanSVM.Verify.LinkedCpiAuto
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace LeanSVM.Verify.TxCpiFrameAuto

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.MathSpecs LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.CpiCallerFrame LeanSVM.Verify.CpiCallerTransport LeanSVM.Verify.LinkedCpiAuto
open LeanSVM.Verify.AgaveAuto LeanSVM.Verify.AccountFrameAuto

/-! ### 1. Config-Preserving Action Framing (`CfgEq`, `ActPost`, `ActFrame`) -/

/-- Half-open `Nat` address interval `[lo, hi)`. -/
def Range (lo hi : Nat) (x : Ptr) : Prop := lo ≤ x.toNat ∧ x.toNat < hi

theorem Range.mono {a b c d : Nat} {x : Ptr} (h1 : c ≤ a) (h2 : b ≤ d) (h : Range a b x) : Range c d x :=
  ⟨Nat.le_trans h1 h.1, Nat.lt_of_lt_of_le h.2 h2⟩

theorem range_disj_of_le {a1 a2 b1 b2 : Nat} {x : Ptr} (h : a2 ≤ b1 ∨ b2 ≤ a1) :
    Range a1 a2 x → ¬ Range b1 b2 x := fun ⟨_, _⟩ ⟨_, _⟩ => by omega

/-- Wrap-aware `n`-byte record span starting at `b`. -/
abbrev Rec := WSpan

theorem Rec.iff_sub {b : Ptr} {n : Nat} {x : Ptr} : Rec b n x ↔ (x - b).toNat < n := by
  unfold Rec WSpan
  rw [UInt64.toNat_sub, Nat.add_comm]

theorem off_rec {m c x : Ptr} {k n : Nat} (le : c.toNat + k ≤ n) (h : WSpan (m + c) k x) : Rec m n x :=
  h.of_shift.mono le

/-- Runtime configuration shared by a transaction and its staged CPI calls. A call can
refresh the memory baseline but cannot switch baseline tracking on or off. -/
def CfgEq (s t : SvmState) : Prop :=
  t.linkedCalleeProgs = s.linkedCalleeProgs ∧ t.callerSlotPrivileges = s.callerSlotPrivileges ∧
  t.cpiHandler = s.cpiHandler ∧ t.callerSlots = s.callerSlots ∧
  t.callerProgramId = s.callerProgramId ∧ t.cpiBaselineMem.isSome = s.cpiBaselineMem.isSome

namespace CfgEq
variable {s u t : SvmState}

theorem refl (s : SvmState) : CfgEq s s := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem linked (h : CfgEq s t) : t.linkedCalleeProgs = s.linkedCalleeProgs := h.1
theorem privileges (h : CfgEq s t) : t.callerSlotPrivileges = s.callerSlotPrivileges := h.2.1
theorem handler (h : CfgEq s t) : t.cpiHandler = s.cpiHandler := h.2.2.1
theorem lengths (h : CfgEq s t) : t.callerSlots = s.callerSlots := h.2.2.2.1
theorem caller (h : CfgEq s t) : t.callerProgramId = s.callerProgramId := h.2.2.2.2.1
theorem baseline (h : CfgEq s t) : t.cpiBaselineMem.isSome = s.cpiBaselineMem.isSome := h.2.2.2.2.2
theorem trans (a : CfgEq s u) (b : CfgEq u t) : CfgEq s t :=
  ⟨b.linked.trans a.linked, b.privileges.trans a.privileges, b.handler.trans a.handler,
    b.lengths.trans a.lengths, b.caller.trans a.caller, b.baseline.trans a.baseline⟩

theorem writeBytes (s : SvmState) (p : Ptr) : ∀ bs, CfgEq s (s.writeBytes p bs)
  | [] => refl s
  | b :: bs => writeBytes (s.writeU8 p b) (p + 1) bs

theorem untracked (h : CfgEq s t) (none : s.cpiBaselineMem = Option.none) :
    t.cpiBaselineMem = Option.none := by
  have off := h.baseline
  simpa [none] using off

theorem mulDiv64 {a b d r} (run : LeanSVM.Math.mulDiv64 a b d s = .ok r t) : CfgEq s t :=
  (MathSpecs.mulDiv64_state_eq _ _ _ _ _ _ run).elim (· ▸ refl _) (· ▸ refl _)

end CfgEq

/-- Postcondition bundle extending `StepFrame` with `CfgEq`. -/
structure ActPost (W : Ptr → Prop) (k : Nat) (s t : SvmState) : Prop extends StepFrame W k s t where
  cfg : CfgEq s t

namespace ActPost
variable {W V : Ptr → Prop} {k k₁ k₂ : Nat} {s u v t : SvmState}

theorem refl (W : Ptr → Prop) (k : Nat) (s : SvmState) : ActPost W k s s :=
  ⟨StepFrame.refl W k s, CfgEq.refl s⟩
theorem mono (p : ActPost W k₁ s t) (hw : ∀ x, W x → V x) (hk : k₁ ≤ k₂) : ActPost V k₂ s t :=
  ⟨p.toStepFrame.mono hw hk, p.cfg⟩
theorem start (p : ActPost W k₁ s t) (hk : k₁ ≤ k₂) : ActPost W k₂ s t := ⟨p.toStepFrame.relax hk, p.cfg⟩
theorem trans (p₁ : ActPost W k₁ s u) (p₂ : ActPost V k₂ u t) : ActPost (fun x => W x ∨ V x) (k₁ + k₂) s t :=
  ⟨p₁.toStepFrame.trans p₂.toStepFrame, p₁.cfg.trans p₂.cfg⟩
theorem trans_same (p₁ : ActPost W k₁ s u) (p₂ : ActPost W k₂ u t) : ActPost W (k₁ + k₂) s t :=
  ⟨p₁.toStepFrame.trans_same p₂.toStepFrame, p₁.cfg.trans p₂.cfg⟩
theorem sp_eq (p : ActPost W 0 u v) : v.stackSp = u.stackSp :=
  UInt64.toNat_inj.mp (Nat.le_antisymm p.spLe (Nat.sub_zero u.stackSp.toNat ▸ p.stack.1))
theorem mem_out (pv : ActPost W k u v) {x : Ptr} (hW : ¬ W x) (hSp : u.stackSp.toNat ≤ x.toNat) :
    v.mem x = u.mem x := pv.mem x fun b => b.elim (fun h => by omega) hW
theorem eq_mem_range (pv : ActPost W k u v) {p : Ptr} {n : Nat} (hSp : u.stackSp.toNat ≤ p.toNat)
    (hd : ∀ x, p.toNat ≤ x.toNat ∧ x.toNat < p.toNat + n → ¬ W x) (x : Ptr)
    (hx : p.toNat ≤ x.toNat ∧ x.toNat < p.toNat + n) : v.mem x = u.mem x := pv.mem_out (hd x hx) (Nat.le_trans hSp hx.1)
theorem memEq_u64 {u v : SvmState} {p : Ptr} (hNW : p.toNat + 8 ≤ 2 ^ 64)
    (hEq : ∀ x : Ptr, p.toNat ≤ x.toNat ∧ x.toNat < p.toNat + 8 → u.mem x = v.mem x) :
    memReadU64 u.mem p = memReadU64 v.mem p :=
  (memReadU64_eq_readU64 u p).trans ((readU64_eq_of_memEqRange hNW fun x hx =>
    hEq x ⟨hx.1, hx.2⟩).trans (memReadU64_eq_readU64 v p).symm)
theorem eq_u64 (pv : ActPost W k u v) {p : Ptr} (hNW : p.toNat + 8 ≤ 2 ^ 64) (hSp : u.stackSp.toNat ≤ p.toNat)
    (hd : ∀ x, inSpan p 8 x → ¬ W x) : memReadU64 v.mem p = memReadU64 u.mem p :=
  (memReadU64_eq_readU64 v p).trans ((pv.readU64_preserved hSp hNW hd).trans (memReadU64_eq_readU64 u p).symm)
theorem readU64_above (pv : ActPost W k u v) {p : Ptr} (hNW : p.toNat + 8 ≤ 2 ^ 64)
    (hSp : u.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hp : STACK_MEM_HI.toNat ≤ p.toNat)
    (hd : ∀ x, W x → x.toNat < STACK_MEM_HI.toNat) : v.readU64 p = u.readU64 p :=
  pv.readU64_preserved (Nat.le_trans hSp hp) hNW fun _ hx hw =>
    absurd (hd _ hw) (Nat.not_lt_of_ge (Nat.le_trans hp hx.1))

end ActPost

/-- Composable action specification: write footprint `W`, stack budget `k`, and `CfgEq`. -/
def ActFrame (W : Ptr → Prop) (k : Nat) {α : Type} (m : SolanaM α) : Prop :=
  ∀ s r t, k ≤ s.stackSp.toNat → m s = .ok r t → ActPost W k s t

namespace ActFrame
variable {α β : Type} {W V : Ptr → Prop} {k k₁ k₂ : Nat}

theorem of_parts {m : SolanaM α}
    (h : ∀ s r t, k ≤ s.stackSp.toNat → m s = .ok r t → SymFrame W s t ∧ StackStep s t k ∧ CfgEq s t) :
    ActFrame W k m := fun s r t hr e => match h s r t hr e with | ⟨f, st, cg⟩ => ⟨StepFrame.of_symexec f st, cg⟩
private theorem actW {p : Ptr} {w : Nat} {m : SolanaM Unit} (sub : ∀ x, WSpan p w x → W x)
    (h : ∀ s t, m s = .ok () t → StepFrame (WSpan p w) 0 s t ∧ CfgEq s t) :
    ActFrame W 0 m := fun _ ⟨⟩ _ _ e => match h _ _ e with | ⟨sf, cg⟩ => ⟨sf.weaken sub, cg⟩
theorem mono {m : SolanaM α} (h : ActFrame W k₁ m) (hw : ∀ x, W x → V x) (hk : k₁ ≤ k₂) : ActFrame V k₂ m :=
  fun s r t hr e => (h s r t (Nat.le_trans hk hr) e).mono hw hk
theorem start {m : SolanaM α} (h : ActFrame W k₁ m) (hk : k₁ ≤ k₂) : ActFrame W k₂ m := h.mono (fun _ x => x) hk
theorem of_pureM {m : SolanaM α} (hp : PureM m) : ActFrame W 0 m := fun s r t _ e => (hp s r t e) ▸ ActPost.refl W 0 s
theorem pureOp (m : SolanaM α) [SvmPeel.PureOp m] : ActFrame W 0 m := of_pureM SvmPeel.PureOp.pureM
theorem bind {m : SolanaM α} {f : α → SolanaM β} (h1 : ActFrame W k₁ m) (h2 : ∀ a, ActFrame W k₂ (f a)) :
    ActFrame W (k₁ + k₂) (m >>= f) := fun s r t hr e => by
  obtain ⟨a, s1, e1, e2⟩ := (bind_ok_iff ..).mp e
  have p1 := h1 s a s1 (by omega) e1
  have := p1.stack.1
  exact p1.trans_same (h2 a s1 r t (by omega) e2)
theorem bind_union {m : SolanaM α} {f : α → SolanaM β} (h1 : ActFrame W k₁ m) (h2 : ∀ a, ActFrame V k₂ (f a)) :
    ActFrame (fun x => W x ∨ V x) (k₁ + k₂) (m >>= f) :=
  bind (h1.mono (fun _ => Or.inl) (Nat.le_refl _)) fun a => (h2 a).mono (fun _ => Or.inr) (Nat.le_refl _)
theorem ite {c : Prop} [Decidable c] {a b : SolanaM α} (h1 : c → ActFrame W k₁ a) (h2 : ¬ c → ActFrame W k₂ b) :
    ActFrame W (max k₁ k₂) (if c then a else b) :=
  if hc : c then by simpa only [ite_eq_left hc] using (h1 hc).start (Nat.le_max_left _ _)
  else by simpa only [ite_eq_right hc] using (h2 hc).start (Nat.le_max_right _ _)
theorem dite {c : Prop} [Decidable c] {a : c → SolanaM α} {b : ¬ c → SolanaM α} (h1 : ∀ hc, ActFrame W k₁ (a hc))
    (h2 : ∀ hnc, ActFrame W k₂ (b hnc)) : ActFrame W (max k₁ k₂) (if h : c then a h else b h) :=
  if hc : c then by simpa only [dite_eq_left hc] using (h1 hc).start (Nat.le_max_left _ _)
  else by simpa only [dite_eq_right hc] using (h2 hc).start (Nat.le_max_right _ _)
theorem storeU8 (p o : UInt64) (v : UInt8) (sub : ∀ x, WSpan (p + o) 1 x → W x) : ActFrame W 0 (storeU8 p o v) :=
  actW sub fun _ _ e => ⟨StepFrame.of_storeU8 e, (storeU8_ok_iff p o v () _ _).mp e ▸ CfgEq.refl _⟩
theorem storeU16 (p o : UInt64) (v : UInt16) (sub : ∀ x, WSpan (p + o) 2 x → W x) : ActFrame W 0 (storeU16 p o v) :=
  actW sub fun _ _ e => ⟨StepFrame.of_storeU16 e, (storeU16_ok_iff p o v () _ _).mp e ▸ CfgEq.refl _⟩
theorem storeU32 (p o : UInt64) (v : UInt32) (sub : ∀ x, WSpan (p + o) 4 x → W x) : ActFrame W 0 (storeU32 p o v) :=
  actW sub fun _ _ e => ⟨StepFrame.of_storeU32 e, (storeU32_ok_iff p o v () _ _).mp e ▸ CfgEq.refl _⟩
theorem storeU64 (p o v : UInt64) (sub : ∀ x, WSpan (p + o) 8 x → W x) : ActFrame W 0 (storeU64 p o v) :=
  actW sub fun _ _ e => ⟨StepFrame.of_storeU64 e, (storeU64_ok_iff p o v () _ _).mp e ▸ CfgEq.refl _⟩
theorem setLamports (acc : AccountView) (v : UInt64) (sub : ∀ x, WSpan (acc + ABI.accLamportsOffset) 8 x → W x) :
    ActFrame W 0 (AccountView.setLamports acc v) :=
  actW sub fun _ _ e =>
    ⟨StepFrame.of_symexec (SymFrame.of_rawStoreU64 e) ((rawStoreU64_ok_iff _ v () _ _).mp e ▸ StackStep.refl _ 0),
     (rawStoreU64_ok_iff _ v () _ _).mp e ▸ CfgEq.refl _⟩
theorem pubkeyCopy (d q : Ptr) (sub : ∀ x, WSpan d 32 x → W x) : ActFrame W 0 (LeanSVM.pubkeyCopy d q) :=
  fun _ ⟨⟩ _ _ e => by
  refine ⟨StepFrame.of_symexec ((SymFrame.of_pubkeyCopy e).weaken sub) (PeelFrameAuto.pubkeyCopy_stackStep 0 e), ?_⟩
  unfold LeanSVM.pubkeyCopy rawLoadU64 rawStoreU64 at e
  simp only [Bind.bind, SolanaM.bind] at e
  cases e
  exact CfgEq.refl _

private theorem zeroWords_cfg (b o n : UInt64) (s t : SvmState) (h : CPI.zeroWords b o n s = .ok () t) : CfgEq s t := by
  rw [CPI.zeroWords.eq_def] at h
  by_cases hz : (n == 0) = true
  · rw [dite_eq_left hz] at h
    exact (SvmStep.ok.inj h).2 ▸ CfgEq.refl _
  · rw [dite_eq_right hz] at h
    rcases (bind_ok_iff ..).mp h with ⟨⟨⟩, _, h1, h2⟩
    cases (storeU64_ok_iff ..).mp h1
    exact zeroWords_cfg b (o + 8) (n - 1) (s.writeU64 (b + o) 0) t h2
termination_by n.toNat
decreasing_by
  have hn : 0 < n.toNat := Nat.pos_of_ne_zero fun h0 => hz (beq_iff_eq.mpr (UInt64.toNat_inj.mp h0))
  have h1 : (1 : UInt64).toNat = 1 := rfl
  rw [u64_sub_toNat_noWrap (by omega)]
  omega

theorem zeroWords (b o n : UInt64) (sub : ∀ x, WSpan (b + o) (n.toNat * 8) x → W x) :
    ActFrame W 0 (CPI.zeroWords b o n) := fun _ ⟨⟩ _ _ e =>
  ⟨StepFrame.of_symexec ((SymFrame.of_zeroWords e).weaken sub) (PeelFrameAuto.zeroWords_stackStep 0 e),
   zeroWords_cfg b o n _ _ e⟩

private theorem sysGetClock_cfg {b rc s t} (h : sysGetClock b s = .ok rc t) : CfgEq s t := by
  unfold sysGetClock at h
  split at h
  · cases h
    exact CfgEq.refl _
  · split at h
    · cases h
    · cases h
      exact CfgEq.refl _

theorem clockWrap {k : Ptr → UInt64 → SolanaM α} (hk : ∀ b rc, PureM (k b rc)) :
    ActFrame W 40 (stackAlloc 40 >>= fun buf => sysGetClock buf >>= k buf) := fun s a t hr e => by
  obtain ⟨buf, s0, alloc, run⟩ := (bind_ok_iff ..).mp e
  have h40a : ((40 : UInt64) + 7 &&& 0xFFFFFFFFFFFFFFF8) = 40 := by decide
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have f0 := StepFrame.of_stackAlloc (W := fun _ => False) (h40a ▸ h40 ▸ hr) alloc
  obtain ⟨rfl, rfl⟩ := (stackAlloc_ok_iff ..).mp alloc
  rw [h40a] at run
  obtain ⟨rc, s1, cRun, -, fr, st, rest⟩ := SymExec.step_sysGetClock run
  cases hk _ _ _ _ _ rest
  have sub := u64_sub_toNat_noWrap (a := s.stackSp) (b := 40) (by omega)
  have := s.stackSp.toNat_lt
  have f1 := (f0.trans (StepFrame.of_symexec fr st)).weaken_below (W₂ := W) fun x hx =>
    hx.elim False.elim fun sp => .inl (by
      have hsp := (WSpan.iff_inSpanNat (by omega)).mp sp
      unfold inSpanNat at hsp
      omega)
  exact ⟨f1, (show CfgEq s { s with stackSp := s.stackSp - 40 } from CfgEq.refl _).trans
    (sysGetClock_cfg cRun)⟩

end ActFrame

theorem CfgEq.pubkeyCopy {d q s t} (run : LeanSVM.pubkeyCopy d q s = .ok () t) : CfgEq s t :=
  (ActFrame.pubkeyCopy (W := fun _ => True) d q (fun _ _ => trivial) _ _ _ (Nat.zero_le _) run).cfg

theorem CfgEq.zeroWords {b o n s t} (run : CPI.zeroWords b o n s = .ok () t) : CfgEq s t :=
  ActFrame.zeroWords_cfg b o n s t run

/-! ### 2. `SerializedTxInv` (`TxInv`) + `SlotHdrFacts` on `serializeTxWithLinkedCpi` -/

theorem txAcc_len {c ms sg j} (h : j < ms.length) : j < (txAccSpecs c ms sg).length := txAccSpecs_length c ms sg ▸ h

/-- Preserved serialized-transaction invariant across non-CPI and CPI-safe steps. -/
structure TxInv (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (progId : Pubkey) (hCpi : VerifyCpiHandler) (linked : List (List UInt8)) (u : SvmState) : Prop where
  bounds : AgaveTxBounds c ms sg ix
  hi : u.stackSp.toNat ≤ STACK_MEM_HI.toNat
  cfg : CfgEq (serializeTxWithLinkedCpi c ms sg ix progId hCpi linked) u
  hdr : ∀ x, CallerHeaderByte ACC_MEM_LO (txAccSpecs c ms sg) x →
    u.mem x = (serializeTxWithLinkedCpi c ms sg ix progId hCpi linked).mem x

abbrev SerializedTxInv := TxInv

/-- Decoded header and no-wrap geometry facts for a non-duplicate serialized slot. -/
structure SlotHdrFacts (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (u : SvmState) (j : Nat) (hj : j < ms.length) : Prop where
  key : readPubkey u (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + 8) = (ms[j]'hj).key
  dataLen : u.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + 80) =
    UInt64.ofNat (c.acctOrEmpty (ms[j]'hj).key).data.size
  dataLen_toNat : (u.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + 80)).toNat =
    (c.acctOrEmpty (ms[j]'hj).key).data.size
  nonDup : u.readU8 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j) = ABI.nonDupMarker
  slot_lt : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat + 88 +
    (c.acctOrEmpty (ms[j]'hj).key).data.size + 10240 < 2 ^ 64
  off8 : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + 8).toNat = (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat + 8
  off40 : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + 40).toNat = (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat + 40
  off72 : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + 72).toNat = (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat + 72
  off80 : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + 80).toNat = (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat + 80
  off88 : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + 88).toNat = (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat + 88

theorem notHdr_range {s₀ : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s₀ ACC_MEM_LO specs ixLen) {a b : Nat} (hle : b ≤ STACK_MEM_HI.toNat)
    {x : Ptr} (hx : Range a b x) : ¬ CallerHeaderByte ACC_MEM_LO specs x := fun h => by
  have := CallerHeaderByte.input_le hv h
  have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  exact absurd hx.2 (by omega)

theorem notHdr_rec {s₀ : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s₀ ACC_MEM_LO specs ixLen) {j m : Nat} (hj : j < specs.length)
    (hnd : (specs[j]'hj).isDup = false) (hm : m ≤ (specs[j]'hj).dataLen.toNat) {x : Ptr}
    (hx : Rec (AccountView.dataPtr (accPtr ACC_MEM_LO specs j)) m x) : ¬ CallerHeaderByte ACC_MEM_LO specs x := by
  have h88 := hdr_add_toNat hv hj hnd (o := ABI.accDataOffset) (by decide)
  have := nonDup_stride_ge hv hj hnd
  have := accOffsetNat_add_stride_le_total hj
  have := hv.accPtr_toNat (Nat.le_of_lt hj)
  have := hv.noWrap
  have e88 : ABI.accDataOffset.toNat = 88 := rfl
  change Rec (accPtr ACC_MEM_LO specs j + ABI.accDataOffset) m x at hx
  have hx' := (WSpan.iff_inSpanNat (by omega)).mp hx
  unfold inSpanNat at hx'
  exact CallerHeaderByte.not_body hv hj hnd (.inr ⟨by omega, by omega⟩)

theorem notHdr_lam {s₀ : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s₀ ACC_MEM_LO specs ixLen) {j : Nat} (hj : j < specs.length)
    (hnd : (specs[j]'hj).isDup = false) {x : Ptr} (hx : WSpan (accPtr ACC_MEM_LO specs j + 72) 8 x) :
    ¬ CallerHeaderByte ACC_MEM_LO specs x := by
  have h72 := hdr_add_toNat hv hj hnd (o := ABI.accLamportsOffset) (by decide)
  have := hv.accPtr_toNat (Nat.le_of_lt hj)
  have := accOffsetNat_add_stride_le_total hj
  have := nonDup_stride_ge hv hj hnd
  have := hv.noWrap
  have e72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have e8 : (8 : UInt64).toNat = 8 := rfl
  rw [e72] at h72
  exact CallerHeaderByte.not_lamports hv hj hnd ((SymExec.WSpan.iff_inSpan (by omega)).mp hx)

theorem notHdr_or {W V : Ptr → Prop} {specs : List SerializedAccSpec}
    (h1 : ∀ x, W x → ¬ CallerHeaderByte ACC_MEM_LO specs x)
    (h2 : ∀ x, V x → ¬ CallerHeaderByte ACC_MEM_LO specs x) :
    ∀ x, (W x ∨ V x) → ¬ CallerHeaderByte ACC_MEM_LO specs x := fun _ hx => hx.elim (h1 _) (h2 _)

namespace TxInv
variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
  {progId : Pubkey} {hCpi : VerifyCpiHandler} {linked : List (List UInt8)}
theorem init (hB : AgaveTxBounds c ms sg ix) :
    TxInv c ms sg ix progId hCpi linked (serializeTxWithLinkedCpi c ms sg ix progId hCpi linked) :=
  ⟨hB, Nat.le_refl _, CfgEq.refl _, fun _ _ => rfl⟩
theorem valid0 {u} (hI : TxInv c ms sg ix progId hCpi linked u) :
    ValidSerializedInput (serializeTxWithLinkedCpi c ms sg ix progId hCpi linked)
      ACC_MEM_LO (txAccSpecs c ms sg) (UInt64.ofNat ix.size) :=
  serializeTxWithLinkedCpi_valid_input_of_bounds c ms sg ix progId hCpi linked hI.bounds
theorem valid {u} (hI : TxInv c ms sg ix progId hCpi linked u) :
    ValidSerializedInput u ACC_MEM_LO (rereadSpecs u ACC_MEM_LO (txAccSpecs c ms sg)) (UInt64.ofNat ix.size) :=
  validSerializedInput_reread hI.valid0 hI.hdr
theorem of_post {W k u v} (hI : TxInv c ms sg ix progId hCpi linked u) (p : ActPost W k u v)
    (hW : ∀ x, W x → ¬ CallerHeaderByte ACC_MEM_LO (txAccSpecs c ms sg) x) : TxInv c ms sg ix progId hCpi linked v :=
  ⟨hI.bounds, Nat.le_trans p.spLe hI.hi, hI.cfg.trans p.cfg, fun x hx =>
    have := CallerHeaderByte.input_le hI.valid0 hx
    have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have := hI.hi
    (p.mem x fun b => b.elim (fun h => by omega) (fun hw => hW x hw hx)).trans (hI.hdr x hx)⟩

theorem slotCert {u} (hI : TxInv c ms sg ix progId hCpi linked u)
    {k : Nat} (hk : k < ms.length) (hnd : ((txAccSpecs c ms sg)[k]'(txAcc_len hk)).isDup = false) :
    CallerSlotConsistent u (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k) false :=
  let b : TxSlotBundle c ms sg ix progId ms.length :=
    ⟨hI.bounds, Nat.le_refl _, fun i => i.val == k, fun i hi => by
      simp only [beq_iff_eq] at hi
      simpa only [hi] using hnd⟩
  (callerSlotCert_of_serialized (m := false) b (i := ⟨k, hk⟩) (beq_self_eq_true k) rfl).of_mem_eq
    hI.cfg.2.2.2.1 hI.hdr

theorem slotHdrFacts {u} (hI : TxInv c ms sg ix progId hCpi linked u)
    {j : Nat} (hj : j < ms.length) (hnd : ((txAccSpecs c ms sg)[j]'(txAcc_len hj)).isDup = false) :
    SlotHdrFacts c ms sg u j hj := by
  have hjS : j < (txAccSpecs c ms sg).length := txAcc_len hj
  rcases serializeTx_slot_info c ms sg ix progId hI.bounds hj hnd with ⟨-, hNW, hU0, hPK0, _, _, hDL0, _⟩
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hSzLt := Nat.lt_of_le_of_lt (Nat.le_add_right _ ABI.accStrideRoundAdd.toNat)
    (hI.bounds.2.1 (ms[j]'hj) (List.getElem_mem hj))
  let p := accPtr ACC_MEM_LO (txAccSpecs c ms sg) j
  have hNWp : p.toNat + 88 + (c.acctOrEmpty (ms[j]'hj).key).data.size + 10240 < 2 ^ 64 := hNW
  have h8 : (p + 8).toNat = p.toNat + 8 := hdr_add_toNat hI.valid0 hjS hnd (o := ABI.accKeyOffset) (by decide)
  have h80 : (p + 80).toNat = p.toNat + 80 := hdr_add_toNat hI.valid0 hjS hnd (o := ABI.accDataLenOffset) (by decide)
  let sPre := serializeTx c ms sg ix progId
  have hMem : (serializeTxWithLinkedCpi c ms sg ix progId hCpi linked).mem = sPre.mem := serializeTxWithLinkedCpi_mem ..
  have hH {x} (hx : p.toNat ≤ x.toNat ∧ x.toNat < p.toNat + 40 ∨ inSpan (p + 80) 8 x) : u.mem x = sPre.mem x :=
    (hI.hdr x (.inr (.inr ⟨j, hjS, by simpa only [hnd, Bool.false_eq_true, ↓reduceIte, inSpanNat] using hx⟩))).trans
      (congrFun hMem x)
  have hPK : readPubkey u (p + 8) = (ms[j]'hj).key :=
    (readPubkey_eq_of_memEqRange (h8.symm ▸ by omega) fun x hx => hH (.inl (by
      unfold inSpan at hx
      rw [show (32 : UInt64).toNat = 32 from rfl, h8] at hx
      exact ⟨by omega, by omega⟩))).trans hPK0
  have hDL : u.readU64 (p + 80) = UInt64.ofNat (c.acctOrEmpty (ms[j]'hj).key).data.size :=
    (readU64_eq_of_memEqRange (h80.symm ▸ by omega) fun _ hx => hH (.inr hx)).trans hDL0
  have hDLn : (u.readU64 (p + 80)).toNat = (c.acctOrEmpty (ms[j]'hj).key).data.size := by
    rw [hDL, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hSzLt]
  exact ⟨hPK, hDL, hDLn, (hH (.inl ⟨Nat.le_refl _, by omega⟩)).trans hU0, by omega, h8,
    hdr_add_toNat hI.valid0 hjS hnd (o := ABI.accOwnerOffset) (by decide),
    hdr_add_toNat hI.valid0 hjS hnd (o := ABI.accLamportsOffset) (by decide), h80,
    hdr_add_toNat hI.valid0 hjS hnd (o := ABI.accDataOffset) (by decide)⟩

theorem nonDup_of_marker {u} (hI : TxInv c ms sg ix progId hCpi linked u) {idx : Nat} (hidx : idx < ms.length)
    (hMark : u.mem (accPtr ACC_MEM_LO (txAccSpecs c ms sg) idx) = ABI.nonDupMarker) :
    ((txAccSpecs c ms sg)[idx]'(txAcc_len hidx)).isDup = false := by
  rw [← accPtr_rereadSpecs (s := u) idx] at hMark
  have h := nonDup_of_marker_on_validInput hI.valid (rereadSpecs_length.symm ▸ txAcc_len hidx) hMark
  rwa [rereadSpecs_getElem] at h

theorem requireNonDup_at {u t} (hI : TxInv c ms sg ix progId hCpi linked u) {idx : Nat} (hidx : idx < ms.length)
    {err : UInt64} (hReq : AccountView.requireNonDup (accPtr ACC_MEM_LO (txAccSpecs c ms sg) idx) err u = .ok () t) :
    t = u ∧ ((txAccSpecs c ms sg)[idx]'(txAcc_len hidx)).isDup = false :=
  let ⟨hMark, hEq⟩ := (AccountView.requireNonDup_ok_iff ..).mp hReq
  ⟨hEq, hI.nonDup_of_marker hidx hMark⟩
end TxInv

/-! ### 3. Indexed CPI Decoders, Scalar Marshal Frames, and Trail-Loop Spec -/

theorem ptr_mul_nat (p i : Ptr) (stride bound : Nat) (hi : i.toNat < bound) (hS : stride < 2 ^ 64)
    (hp : p.toNat + bound * stride < 2 ^ 64) :
    p + i * UInt64.ofNat stride = p + UInt64.ofNat (i.toNat * stride) ∧
      (p + i * UInt64.ofNat stride).toNat = p.toNat + i.toNat * stride := by
  by_cases hs0 : stride = 0
  · subst hs0
    simp
  · have hStr : (UInt64.ofNat stride).toNat = stride := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hS]
    have := Nat.mul_lt_mul_of_pos_right hi (Nat.pos_of_ne_zero hs0)
    have hm : (i * UInt64.ofNat stride).toNat = i.toNat * stride := by
      rw [UInt64.toNat_mul, hStr, Nat.mod_eq_of_lt (by omega)]
    have ha : (p + i * UInt64.ofNat stride).toNat = p.toNat + i.toNat * stride := by
      rw [u64_add_toNat_noWrap (by omega), hm]
    exact ⟨UInt64.toNat_inj.mp (ha.trans (u64_add_ofNat_toNat_noWrap (by omega)).symm), ha⟩

private theorem ptr_step (p : Ptr) (s j : Nat) :
    p + UInt64.ofNat s + UInt64.ofNat (j * s) = p + UInt64.ofNat ((j + 1) * s) := by
  rw [UInt64.add_assoc, ← UInt64.ofNat_add, Nat.add_comm, ← Nat.succ_mul]

theorem decodeCpiMetas_at (mem : Ptr → UInt8) (mp : Ptr) {n i : Nat} (hi : i < n) (hNW : mp.toNat + n * 16 < 2 ^ 64) :
    (decodeCpiMetas mem mp n)[i]? = some
      { pubkeyPtr := memReadU64 mem (mp + UInt64.ofNat (i * 16))
        isWritable := mem (mp + UInt64.ofNat (i * 16) + 8) != 0
        isSigner := mem (mp + UInt64.ofNat (i * 16) + 9) != 0 } := by
  have h16 : (16 : UInt64).toNat = 16 := rfl
  match i, n with
  | _, 0 => omega
  | 0, _ + 1 => simp [decodeCpiMetas]
  | j + 1, k + 1 =>
    have : (mp + 16).toNat = mp.toNat + 16 := u64_add_toNat_noWrap (by omega)
    simp only [decodeCpiMetas, List.getElem?_cons_succ,
      decodeCpiMetas_at mem (mp + 16) (Nat.lt_of_succ_lt_succ hi) (by omega),
      show mp + 16 + UInt64.ofNat (j * 16) = mp + UInt64.ofNat ((j + 1) * 16) from ptr_step mp 16 j]

theorem decodeCpiInfos_at (mem : Ptr → UInt8) (ip : Ptr) {n i : Nat} (hi : i < n) (hNW : ip.toNat + n * 56 < 2 ^ 64) :
    (decodeCpiInfos mem ip n)[i]? = some
      { infoPtr := ip + UInt64.ofNat (i * 56)
        keyPtr := memReadU64 mem (ip + UInt64.ofNat (i * 56))
        lamportsPtr := memReadU64 mem (ip + UInt64.ofNat (i * 56) + 8)
        dataLen := memReadU64 mem (ip + UInt64.ofNat (i * 56) + 16)
        dataPtr := memReadU64 mem (ip + UInt64.ofNat (i * 56) + 24)
        ownerPtr := memReadU64 mem (ip + UInt64.ofNat (i * 56) + 32)
        isSigner := mem (ip + UInt64.ofNat (i * 56) + 48) != 0
        isWritable := mem (ip + UInt64.ofNat (i * 56) + 49) != 0 } := by
  have h56 : (56 : UInt64).toNat = 56 := rfl
  match i, n with
  | _, 0 => omega
  | 0, _ + 1 => simp [decodeCpiInfos]
  | j + 1, k + 1 =>
    have : (ip + 56).toNat = ip.toNat + 56 := u64_add_toNat_noWrap (by omega)
    simp only [decodeCpiInfos, List.getElem?_cons_succ,
      decodeCpiInfos_at mem (ip + 56) (Nat.lt_of_succ_lt_succ hi) (by omega),
      show ip + 56 + UInt64.ofNat (j * 56) = ip + UInt64.ofNat ((j + 1) * 56) from ptr_step ip 56 j]

def InfoSlot (specs : List SerializedAccSpec) (u : SvmState) (minIdx : Nat) (info : CpiAccountInfo) : Prop :=
  info.infoPtr.toNat < STACK_MEM_HI.toNat ∧ ∃ j, ∃ hj : j < specs.length, minIdx ≤ j ∧ (specs[j]'hj).isDup = false ∧
  let p := accPtr ACC_MEM_LO specs j
  info.keyPtr = AccountView.keyPtr p ∧ info.lamportsPtr = p + 72 ∧ info.ownerPtr = AccountView.ownerPtr p ∧
  info.dataPtr = AccountView.dataPtr p ∧ info.dataLen = u.readU64 (p + 80)

private theorem actPost_range_lt {n m : Nat} {p : Ptr} {s t : SvmState} (hm : m ≤ n) (hSp : t.stackSp = s.stackSp)
    (hSl : t.slot = s.slot) (hCfg : CfgEq s t) (hMem : ∀ x : Ptr, ¬ inSpanNat p m x → t.mem x = s.mem x) :
    ActPost (Range p.toNat (p.toNat + n)) 0 s t :=
  ⟨⟨fun x hx => hMem x fun ⟨h1, h2⟩ => hx (.inr ⟨h1, Nat.lt_of_lt_of_le h2 (Nat.add_le_add_left hm p.toNat)⟩),
    StackStep.of_sp_eq 0 hSp, hSl⟩, hCfg⟩

theorem writeMeta_post {p : Ptr} {a : AccountView} {w sg : UInt8} {s t : SvmState}
    (hp : p.toNat + 16 ≤ 2 ^ 64) (h : CPI.writeMeta p a w sg s = .ok () t) :
    ActPost (Range p.toNat (p.toNat + 16)) 0 s t ∧ memReadU64 t.mem p = a.keyPtr ∧
    t.mem (p + 8) = w ∧ t.mem (p + 9) = sg := by
  have hm := writeMeta_ok_spec p a w sg s t hp h
  have hSC : t.slot = s.slot ∧ CfgEq s t := by
    unfold CPI.writeMeta storeU64 rawStoreU64 storeU8 rawStoreU8 at h
    simp only [Bind.bind, SolanaM.bind] at h
    cases h
    exact ⟨rfl, CfgEq.refl _⟩
  exact ⟨actPost_range_lt (by decide) hm.1 hSC.1 hSC.2 hm.2.2.2.2.2.2.2,
    (memReadU64_eq_readU64 t p).trans hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1⟩

theorem writeAccountInfo_post {p : Ptr} {a : AccountView} {s t : SvmState}
    (hp : p.toNat + 56 ≤ 2 ^ 64) (h : CPI.writeAccountInfo p a s = .ok () t) :
    ActPost (Range p.toNat (p.toNat + 56)) 0 s t ∧ memReadU64 t.mem p = a.keyPtr ∧
    memReadU64 t.mem (p + 8) = a + 72 ∧ memReadU64 t.mem (p + 16) = s.readU64 (a + 80) ∧
    memReadU64 t.mem (p + 24) = a.dataPtr ∧ memReadU64 t.mem (p + 32) = a.ownerPtr := by
  have hi := writeAccountInfo_ok_spec p a s t hp h
  have hSC : t.slot = s.slot ∧ CfgEq s t := by
    unfold CPI.writeAccountInfo at h
    replace h := of_inputAddr_bind h
    unfold AccountView.dataLen rawLoadU64 rawLoadU8 storeU64 rawStoreU64 storeU8 rawStoreU8 at h
    simp only [Bind.bind, SolanaM.bind] at h
    cases h
    exact ⟨rfl, CfgEq.refl _⟩
  exact ⟨actPost_range_lt (by decide) hi.1 hSC.1 hSC.2 hi.2.2.2.2.2.2.2.2.2.2.2,
    (memReadU64_eq_readU64 t p).trans hi.2.2.2.2.1, (memReadU64_eq_readU64 t (p + 8)).trans hi.2.2.2.2.2.1,
    (memReadU64_eq_readU64 t (p + 16)).trans hi.2.2.2.2.2.2.1,
    (memReadU64_eq_readU64 t (p + 24)).trans hi.2.2.2.2.2.2.2.1,
    (memReadU64_eq_readU64 t (p + 32)).trans hi.2.2.2.2.2.2.2.2.1⟩

theorem writeInstruction_post {p pk mp nm dp dl : UInt64} {s t : SvmState}
    (hp : p.toNat + 40 ≤ 2 ^ 64) (h : CPI.writeInstruction p pk mp nm dp dl s = .ok () t) :
    ActPost (Range p.toNat (p.toNat + 40)) 0 s t ∧ memReadU64 t.mem p = pk ∧ memReadU64 t.mem (p + 8) = mp ∧
    memReadU64 t.mem (p + 16) = nm ∧ memReadU64 t.mem (p + 24) = dp ∧ memReadU64 t.mem (p + 32) = dl := by
  have hx := writeInstruction_ok_spec p pk mp nm dp dl s t hp h
  have hSC : t.slot = s.slot ∧ CfgEq s t := by
    unfold CPI.writeInstruction storeU64 rawStoreU64 at h
    simp only [Bind.bind, SolanaM.bind] at h
    cases h
    exact ⟨rfl, CfgEq.refl _⟩
  exact ⟨actPost_range_lt (Nat.le_refl 40) hx.1 hSC.1 hSC.2 hx.2.2.2.2.2.2.2.2.2,
    (memReadU64_eq_readU64 t p).trans hx.2.2.2.2.1, (memReadU64_eq_readU64 t (p + 8)).trans hx.2.2.2.2.2.1,
    (memReadU64_eq_readU64 t (p + 16)).trans hx.2.2.2.2.2.2.1,
    (memReadU64_eq_readU64 t (p + 24)).trans hx.2.2.2.2.2.2.2.1,
    (memReadU64_eq_readU64 t (p + 32)).trans hx.2.2.2.2.2.2.2.2.1⟩

/-- Single iteration body of a bounded read-only trailing-account CPI marshaller. -/
def readonlyTrailStep (reqNonDup : AccountView → SolanaM Unit) (mp ip nTrail : Ptr)
    (next : AccountView → UInt64 → SolanaM Unit) (cur : AccountView) (i : UInt64) : SolanaM Unit :=
  reqNonDup cur >>= fun _ => CPI.writeMeta (mp + i * 16) cur 0 0 >>= fun _ =>
  CPI.writeAccountInfo (ip + i * 56) cur >>= fun _ =>
  if i + 1 < nTrail then AccountView.nextCursor cur >>= fun nxt => next nxt (i + 1) else pure ()

/-- Decoded CPI meta/info fields for one trailing slot written at index `t'`. -/
def TrailSlotDecoded (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (s t : SvmState) (mp ip : Ptr) (base idx i0 t' : Nat) : Prop :=
  ∃ j, ∃ hj : j < ms.length, base ≤ j ∧ ((txAccSpecs c ms sg)[j]'(txAcc_len hj)).isDup = false ∧ j = idx + (t' - i0) ∧
    let p := accPtr ACC_MEM_LO (txAccSpecs c ms sg) j
    memReadU64 t.mem (mp + UInt64.ofNat (t' * 16)) = AccountView.keyPtr p ∧
    t.mem (mp + UInt64.ofNat (t' * 16) + 8) = 0 ∧ t.mem (mp + UInt64.ofNat (t' * 16) + 9) = 0 ∧
    memReadU64 t.mem (ip + UInt64.ofNat (t' * 56)) = AccountView.keyPtr p ∧
    memReadU64 t.mem (ip + UInt64.ofNat (t' * 56) + 8) = p + 72 ∧
    memReadU64 t.mem (ip + UInt64.ofNat (t' * 56) + 16) = s.readU64 (p + 80) ∧
    memReadU64 t.mem (ip + UInt64.ofNat (t' * 56) + 24) = AccountView.dataPtr p ∧
    memReadU64 t.mem (ip + UInt64.ofNat (t' * 56) + 32) = AccountView.ownerPtr p

private theorem slotLen_kept_below_stack {c ms sg ix progId hCpi linked W u v}
    (hI : TxInv c ms sg ix progId hCpi linked u) {j : Nat} (hj : j < ms.length)
    (hnd : ((txAccSpecs c ms sg)[j]'(txAcc_len hj)).isDup = false) (pv : ActPost W 0 u v)
    (hSp : u.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hW : ∀ x, W x → x.toNat < STACK_MEM_HI.toNat) :
    v.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + 80) =
      u.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + 80) := by
  have hF := hI.slotHdrFacts hj hnd
  have := hI.valid0.accPtr_toNat (Nat.le_of_lt (txAcc_len hj))
  have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have : (8 : UInt64).toNat = 8 := rfl
  have hlt := hF.slot_lt
  have h80 := hF.off80
  exact pv.readU64_above (by omega) hSp (by omega) hW

private theorem trail_step_preserve {s s2 s3 t : SvmState} {mp ip : Ptr} {i nTrail : UInt64} {maxTrail : Nat}
    (hpm56 : (ip + i * 56).toNat = ip.toNat + i.toNat * 56) (hiNt : i.toNat < nTrail.toNat)
    (hnB : nTrail.toNat ≤ maxTrail) (hSp : s.stackSp.toNat ≤ mp.toNat ∧ mp.toNat + maxTrail * 16 ≤ ip.toNat ∧
      ip.toNat + maxTrail * 56 ≤ STACK_MEM_HI.toNat) (hSpS2 : s2.stackSp = s.stackSp) (hSpS3 : s3.stackSp = s.stackSp)
    (pvI : ActPost (Range (ip + i * 56).toNat ((ip + i * 56).toNat + 56)) 0 s2 s3)
    (pvTail : ActPost (fun x => Range (mp.toNat + (i.toNat + 1) * 16) (mp.toNat + nTrail.toNat * 16) x ∨
      Range (ip.toNat + (i.toNat + 1) * 56) (ip.toNat + nTrail.toNat * 56) x) 0 s3 t) :
    (∀ x : Ptr, mp.toNat + i.toNat * 16 ≤ x.toNat ∧ x.toNat < mp.toNat + i.toNat * 16 + 16 → t.mem x = s2.mem x) ∧
    (∀ x : Ptr, ip.toNat + i.toNat * 56 ≤ x.toNat ∧ x.toNat < ip.toNat + i.toNat * 56 + 56 → t.mem x = s3.mem x) := by
  have ⟨_, _, _, _, _⟩ : i.toNat < maxTrail ∧ nTrail.toNat * 16 ≤ maxTrail * 16 ∧ nTrail.toNat * 56 ≤ maxTrail * 56 ∧
      i.toNat * 16 ≤ nTrail.toNat * 16 ∧ i.toNat * 56 ≤ nTrail.toNat * 56 :=
    ⟨Nat.lt_of_lt_of_le hiNt hnB, Nat.mul_le_mul_right 16 hnB, Nat.mul_le_mul_right 56 hnB,
      Nat.mul_le_mul_right 16 (Nat.le_of_lt hiNt), Nat.mul_le_mul_right 56 (Nat.le_of_lt hiNt)⟩
  have pvITail := (pvI.mono (fun _ hx => Range.mono (c := ip.toNat + i.toNat * 56)
    (d := ip.toNat + nTrail.toNat * 56) (by omega) (by omega) hx) (Nat.le_refl _)).trans pvTail
  refine ⟨fun x hx => pvITail.mem_out (fun hn => hn.elim (range_disj_of_le (.inl (by omega)) hx) fun h =>
      h.elim (range_disj_of_le (.inl (by omega)) hx) (range_disj_of_le (.inl (by omega)) hx))
      (hSpS2.symm ▸ by omega), fun x hx => pvTail.mem_out (fun hn => hn.elim
      (range_disj_of_le (.inr (by omega)) hx) (range_disj_of_le (.inl (by omega)) hx)) (hSpS3.symm ▸ by omega)⟩

private theorem trail_memEq_u64 {s t : SvmState} {p addr : Ptr} {i str : Nat}
    (hp1 : addr = p + UInt64.ofNat (i * str)) (hp2 : addr.toNat = p.toNat + i * str)
    (hEq : ∀ x : Ptr, p.toNat + i * str ≤ x.toNat ∧ x.toNat < p.toNat + i * str + str → t.mem x = s.mem x)
    (o : UInt64) (haNW : addr.toNat + o.toNat + 8 ≤ 2 ^ 64) (ho : o.toNat + 8 ≤ str) :
    memReadU64 t.mem (p + UInt64.ofNat (i * str) + o) = memReadU64 s.mem (addr + o) := by
  rw [← hp1]
  have ha : (addr + o).toNat = p.toNat + i * str + o.toNat :=
    (u64_add_toNat_noWrap (by omega)).trans (congrArg (· + o.toNat) hp2)
  exact ActPost.memEq_u64 (by omega) fun x hx => hEq x (by omega)

theorem appendReadonlyTrail_spec {c ms sg ix progId hCpi linked} (maxTrail : Nat)
    (reqNonDup : AccountView → SolanaM Unit)
    (hReq : ∀ acc s t, reqNonDup acc s = .ok () t → t = s ∧ s.mem acc = ABI.nonDupMarker)
    (loop : AccountView → UInt64 → SolanaM Unit) (cur mp ip : Ptr) (base : Nat) (nTrail : UInt64)
    (hStop : ∀ cur i s t, ¬ (i.toNat < maxTrail ∧ i < nTrail) → loop cur i s = .ok () t → t = s)
    (hStep : ∀ cur i s t, i.toNat < maxTrail → i < nTrail → loop cur i s = .ok () t →
      readonlyTrailStep reqNonDup mp ip nTrail loop cur i s = .ok () t)
    (hnB : nTrail.toNat ≤ maxTrail) (i : UInt64) (idx : Nat) {s t : SvmState}
    (hiLe : i.toNat ≤ nTrail.toNat) (hI : TxInv c ms sg ix progId hCpi linked s)
    (hIdx : base ≤ idx ∧ idx + (nTrail.toNat - i.toNat) ≤ ms.length)
    (hCur : i < nTrail → cur = accPtr ACC_MEM_LO (txAccSpecs c ms sg) idx)
    (hSp : s.stackSp.toNat ≤ mp.toNat ∧ mp.toNat + maxTrail * 16 ≤ ip.toNat ∧
      ip.toNat + maxTrail * 56 ≤ STACK_MEM_HI.toNat) (hRun : loop cur i s = .ok () t) :
    ActPost (fun x => Range (mp.toNat + i.toNat * 16) (mp.toNat + nTrail.toNat * 16) x ∨
      Range (ip.toNat + i.toNat * 56) (ip.toNat + nTrail.toNat * 56) x) 0 s t ∧
    ∀ t', i.toNat ≤ t' → t' < nTrail.toNat → TrailSlotDecoded c ms sg s t mp ip base idx i.toNat t' := by
  suffices hGo : ∀ d cur (i : UInt64) idx {s : SvmState}, d = nTrail.toNat - i.toNat → i.toNat ≤ nTrail.toNat →
      TxInv c ms sg ix progId hCpi linked s → base ≤ idx ∧ idx + d ≤ ms.length → (i < nTrail →
      cur = accPtr ACC_MEM_LO (txAccSpecs c ms sg) idx) → (s.stackSp.toNat ≤ mp.toNat ∧
      mp.toNat + maxTrail * 16 ≤ ip.toNat ∧ ip.toNat + maxTrail * 56 ≤ STACK_MEM_HI.toNat) → loop cur i s = .ok () t →
      ActPost (fun x => Range (mp.toNat + i.toNat * 16) (mp.toNat + nTrail.toNat * 16) x ∨
        Range (ip.toNat + i.toNat * 56) (ip.toNat + nTrail.toNat * 56) x) 0 s t ∧
      ∀ t', i.toNat ≤ t' → t' < nTrail.toNat → TrailSlotDecoded c ms sg s t mp ip base idx i.toNat t' from
    hGo (nTrail.toNat - i.toNat) cur i idx rfl hiLe hI hIdx hCur hSp hRun
  intro d
  induction d with
  | zero =>
    intro cur i idx s hdEq hiLe hI hIdx hCur hSp hRun
    cases hStop cur i s t (fun h => absurd (UInt64.lt_iff_toNat_lt.mp h.2) (by omega)) hRun
    exact ⟨ActPost.refl _ 0 t, fun _ h1 h2 => by omega⟩
  | succ k ih =>
    intro cur i idx s hdEq hiLe hI hIdx hCur hSp hRun
    have hltNat : i.toNat < nTrail.toNat := by omega
    have hlt := UInt64.lt_iff_toNat_lt.mpr hltNat
    have hiMax : i.toNat < maxTrail := by omega
    have ⟨_, _, _, _, _⟩ : i.toNat * 16 ≤ nTrail.toNat * 16 ∧ i.toNat * 56 ≤ nTrail.toNat * 56 ∧
        nTrail.toNat * 16 ≤ maxTrail * 16 ∧ nTrail.toNat * 56 ≤ maxTrail * 56 ∧ (i.toNat + 1) * 56 ≤ maxTrail * 56 :=
      ⟨Nat.mul_le_mul_right 16 (Nat.le_of_lt hltNat), Nat.mul_le_mul_right 56 (Nat.le_of_lt hltNat),
        Nat.mul_le_mul_right 16 hnB, Nat.mul_le_mul_right 56 hnB, Nat.mul_le_mul_right 56 (Nat.succ_le_of_lt hiMax)⟩
    have hStepRun := hStep cur i s t hiMax hlt hRun
    unfold readonlyTrailStep at hStepRun
    obtain ⟨_, s1, hReqOk, hAfterReq⟩ := (bind_ok_iff ..).mp hStepRun
    obtain ⟨hs1Eq, hMark⟩ := hReq cur s s1 hReqOk
    subst s1
    obtain rfl := hCur hlt
    have hidx : idx < ms.length := by omega
    have hnd := hI.nonDup_of_marker hidx hMark
    have := STACK_MEM_HI.toNat_lt
    have hpm16 : mp + i * 16 = mp + UInt64.ofNat (i.toNat * 16) ∧ (mp + i * 16).toNat = mp.toNat + i.toNat * 16 :=
      ptr_mul_nat mp i 16 maxTrail hiMax (by decide) (by omega)
    have hpm56 : ip + i * 56 = ip + UInt64.ofNat (i.toNat * 56) ∧ (ip + i * 56).toNat = ip.toNat + i.toNat * 56 :=
      ptr_mul_nat ip i 56 maxTrail hiMax (by decide) (by omega)
    obtain ⟨_, s2, hWM, hAfterMeta⟩ := (bind_ok_iff ..).mp hAfterReq
    obtain ⟨_, s3, hWI, hAfterInfo⟩ := (bind_ok_iff ..).mp hAfterMeta
    obtain ⟨pvM, hmK, hmW, hmS⟩ := writeMeta_post (p := mp + i * 16) (hpm16.2 ▸ by omega) hWM
    obtain ⟨pvI, hiK, hiL, hiDL, hiD, hiO⟩ := writeAccountInfo_post (p := ip + i * 56) (hpm56.2 ▸ by omega) hWI
    have hSpS3 := pvI.sp_eq.trans pvM.sp_eq
    have hs2_80 := slotLen_kept_below_stack hI hidx hnd pvM hI.hi fun _ hx => Nat.lt_of_lt_of_le hx.2 (by omega)
    have pvMI : ActPost (fun x => Range (mp.toNat + i.toNat * 16) (mp.toNat + nTrail.toNat * 16) x ∨
        Range (ip.toNat + i.toNat * 56) (ip.toNat + nTrail.toNat * 56) x) 0 s s3 :=
      (pvM.mono (fun _ hx => Or.inl (hx.mono (by omega) (by omega))) (Nat.le_refl _)).trans_same
        (pvI.mono (fun _ hx => Or.inr (hx.mono (by omega) (by omega))) (Nat.le_refl _))
    have hI3 := TxInv.of_post hI pvMI (notHdr_or (fun _ h => notHdr_range hI.valid0 (by omega) h)
      (fun _ h => notHdr_range hI.valid0 (by omega) h))
    have c1 : (1 : UInt64).toNat = 1 := rfl
    have hi1 : (i + 1).toNat = i.toNat + 1 := (UInt64.toNat_add i 1).trans (Nat.mod_eq_of_lt (by omega))
    have ⟨pvTail, hTail⟩ : ActPost (fun x => Range (mp.toNat + (i.toNat + 1) * 16) (mp.toNat + nTrail.toNat * 16) x ∨
        Range (ip.toNat + (i.toNat + 1) * 56) (ip.toNat + nTrail.toNat * 56) x) 0 s3 t ∧
        ∀ t', i.toNat + 1 ≤ t' → t' < nTrail.toNat →
          TrailSlotDecoded c ms sg s3 t mp ip base (idx + 1) (i.toNat + 1) t' := by
      by_cases hNext : i + 1 < nTrail
      · rw [ite_eq_left hNext] at hAfterInfo
        obtain ⟨nxt, s4, hNC, hAfterNC⟩ := (bind_ok_iff ..).mp hAfterInfo
        have hlen : idx < (rereadSpecs s3 ACC_MEM_LO (txAccSpecs c ms sg)).length :=
          (rereadSpecs_length ..).symm ▸ (txAccSpecs_length ..).symm ▸ hidx
        have hNC' := hI3.valid.nextCursor_at hlen
        simp only [accPtr_rereadSpecs] at hNC'
        cases (hNC'.symm.trans hNC)
        simpa only [hi1] using ih (accPtr ACC_MEM_LO (txAccSpecs c ms sg) (idx + 1)) (i + 1) (idx + 1)
          (by omega) (by omega) hI3 (by omega) (fun _ => rfl) ⟨hSpS3 ▸ hSp.1, hSp.2.1, hSp.2.2⟩ hAfterNC
      · rw [ite_eq_right hNext] at hAfterInfo
        cases hAfterInfo
        exact ⟨ActPost.refl _ 0 t, fun _ h1 h2 => absurd (UInt64.lt_iff_toNat_lt.mpr (by omega)) hNext⟩
    refine ⟨pvMI.trans_same (pvTail.mono (fun _ hx => hx.elim (fun h1 => .inl (h1.mono (by omega) (Nat.le_refl _)))
      (fun h2 => .inr (h2.mono (by omega) (Nat.le_refl _)))) (Nat.le_refl _)), fun t' h1 h2 => ?_⟩
    by_cases hEq : t' = i.toNat
    · subst hEq
      have ⟨hEqM, hEqI⟩ := trail_step_preserve hpm56.2 hltNat hnB hSp pvM.sp_eq hSpS3 pvI pvTail
      have hMb (o : UInt64) (ho : o.toNat < 16) :
          t.mem (mp + UInt64.ofNat (i.toNat * 16) + o) = s2.mem (mp + i * 16 + o) := by
        rw [← hpm16.1]
        have ha := (u64_add_toNat_noWrap (hpm16.2 ▸ by omega)).trans (congrArg (· + o.toNat) hpm16.2)
        exact hEqM _ ⟨ha ▸ Nat.le_add_right _ _, ha ▸ Nat.add_lt_add_left ho _⟩
      have : (0 : UInt64).toNat = 0 := rfl
      have hM0 := trail_memEq_u64 hpm16.1 hpm16.2 hEqM 0 (by omega) (by decide)
      have hIo (o : UInt64) (ho : o.toNat + 8 ≤ 56) := trail_memEq_u64 hpm56.1 hpm56.2 hEqI o (by omega) ho
      have hIo0 := hIo 0 (by decide)
      simp only [u64_add_0] at hM0 hIo0
      exact ⟨idx, hidx, hIdx.1, hnd, by omega, hM0.trans hmK, (hMb 8 (by decide)).trans hmW,
        (hMb 9 (by decide)).trans hmS, hIo0.trans hiK, (hIo 8 (by decide)).trans hiL,
        (hIo 16 (by decide)).trans (hiDL.trans hs2_80), (hIo 24 (by decide)).trans hiD, (hIo 32 (by decide)).trans hiO⟩
    · obtain ⟨j, hj, hbj, hjnd, hjeq, hInfo⟩ := hTail t' (by omega) h2
      have hs3_80 := slotLen_kept_below_stack hI hj hjnd pvMI hI.hi fun _ hx =>
        hx.elim (fun h => Nat.lt_of_lt_of_le h.2 (by omega)) (fun h => Nat.lt_of_lt_of_le h.2 (by omega))
      exact ⟨j, hj, hbj, hjnd, by omega, by simpa only [hs3_80] using hInfo⟩

end LeanSVM.Verify.TxCpiFrameAuto

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM
  (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.TxCpiFrameAuto.")
