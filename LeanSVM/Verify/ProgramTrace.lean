/-
  LeanSVM.Verify.ProgramTrace
  Program entrypoint type, keys that never sign, and lemmas about traces over any step relation:
    1. `SvmProgram`, `memWritePubkey`, `executeChainTxnWithCpi_slot`, `KeyNeverSigns`.
    2. Telescoping ledger (`TraceLedger`, `ledgerSum`, `trace_telescoping_*`).
    3. Trace composition (`RelTrace`, `Star`, `refinement_lift_multi_step`,
       `disjoint_market_frame_lift`, `TwoProgStep`, `linked_callee_joint_trace_preserves`).

  Strictly pure Lean 4 kernel proofs (`[propext, Classical.choice, Quot.sound]` only):
  ZERO `sorry`, ZERO `axiom`, ZERO `bv_decide`, ZERO `native_decide`, ZERO heartbeat bumps.
-/
import LeanSVM.Verify.MessageLayer
import LeanSVM.Verify.CommitLift

namespace LeanSVM.Verify

open LeanSVM

/-! ===========================================================================
    SECTION 1: PROGRAM TYPE AND KEYS THAT NEVER SIGN
    =========================================================================== -/

/-- Type alias for a compiled Lean 4 Solana program entrypoint (`Ptr → SolanaM Unit`). -/
abbrev SvmProgram := Ptr → SolanaM Unit

/-- Write a 32-byte `Pubkey` into raw memory at `dst`. -/
def memWritePubkey (mem : UInt64 → UInt8) (dst : UInt64) (pk : Pubkey) : UInt64 → UInt8 :=
  memWriteU64 (memWriteU64 (memWriteU64 (memWriteU64 mem dst pk.w0) (dst + 8) pk.w1)
    (dst + 16) pk.w2) (dst + 24) pk.w3

/-- `executeChainTxnWithCpi` never changes `c.slot`. -/
theorem executeChainTxnWithCpi_slot (c : Chain) (progId : Pubkey)
    (entrypoint : Ptr → SolanaM Unit) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (hCpi : VerifyCpiHandler) :
    (executeChainTxnWithCpi c progId entrypoint metas signers ix hCpi).slot = c.slot := by
  unfold executeChainTxnWithCpi
  dsimp only
  cases entrypoint ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) with
  | err _ _ => rfl
  | ok u sPost =>
    cases u
    rfl

/-- Helper: key `u` can never appear as a verified transaction or inbound-CPI signer when
    `¬ allowedSigners u` and `u` is either on-curve or excluded from `allowedInboundPdas`. -/
def KeyNeverSigns (isOffCurve : IsOffCurvePda)
    (allowedSigners allowedInboundPdas : Pubkey → Prop) (u : Pubkey) : Prop :=
  ¬ allowedSigners u ∧ (¬ isOffCurve u ∨ ¬ allowedInboundPdas u)

theorem keyNeverSigns_not_mem_extended
    {isOffCurve : IsOffCurvePda} {allowedSigners allowedInboundPdas : Pubkey → Prop}
    {u : Pubkey} {signers : List Pubkey}
    (hU : KeyNeverSigns isOffCurve allowedSigners allowedInboundPdas u)
    (hSign : ExtendedSignerOk isOffCurve allowedSigners allowedInboundPdas signers) :
    u ∉ signers := fun hMem => by
  rcases hSign u hMem with ⟨hAlw, _⟩ | ⟨hInb, hOff⟩
  · exact hU.1 hAlw
  · rcases hU.2 with hOn | hNotInb
    · exact hOn hOff
    · exact hNotInb hInb

/-! ===========================================================================
    SECTION 2: GENERIC TELESCOPING LEDGER (`TraceLedger`)
    =========================================================================== -/

/-- **Generic Event-Carrying Trace Ledger (`TraceLedger`)**:
    Records an explicit list of per-step events `evs : List E` along a chain trace
    where each transition `c1 → c2` satisfies `Rel c1 c2 e`. -/
inductive TraceLedger {E : Type} (Rel : Chain → Chain → E → Prop) :
    Chain → Chain → List E → Prop where
  | nil (c : Chain) : TraceLedger Rel c c []
  | snoc {c0 c1 c2 : Chain} {evs : List E} {e : E}
      (hL : TraceLedger Rel c0 c1 evs)
      (hStep : Rel c1 c2 e) :
      TraceLedger Rel c0 c2 (evs ++ [e])

theorem TraceLedger.single {E : Type} {Rel : Chain → Chain → E → Prop}
    {c0 c1 : Chain} {e : E} (h : Rel c0 c1 e) :
    TraceLedger Rel c0 c1 [e] := by
  simpa using TraceLedger.snoc (TraceLedger.nil c0) h

theorem TraceLedger.trans {E : Type} {Rel : Chain → Chain → E → Prop}
    {c0 c1 c2 : Chain} {evs1 evs2 : List E}
    (h1 : TraceLedger Rel c0 c1 evs1) (h2 : TraceLedger Rel c1 c2 evs2) :
    TraceLedger Rel c0 c2 (evs1 ++ evs2) := by
  induction h2 with
  | nil => simpa using h1
  | snoc _ hStep ih =>
    rw [← List.append_assoc]
    exact TraceLedger.snoc ih hStep

/-- Sum of a `Nat` projection across a list of ledger events. -/
def ledgerSum {E : Type} (f : E → Nat) (evs : List E) : Nat :=
  (evs.map f).sum

theorem ledgerSum_nil {E : Type} (f : E → Nat) : ledgerSum f [] = 0 := rfl

theorem ledgerSum_snoc {E : Type} (f : E → Nat) (evs : List E) (e : E) :
    ledgerSum f (evs ++ [e]) = ledgerSum f evs + f e := by
  unfold ledgerSum
  simp [List.map_append, List.sum_append]

theorem ledgerSum_append {E : Type} (f : E → Nat) (evs1 evs2 : List E) :
    ledgerSum f (evs1 ++ evs2) = ledgerSum f evs1 + ledgerSum f evs2 := by
  unfold ledgerSum
  simp [List.map_append, List.sum_append]

/-- **Exact Pure-`Nat` Telescoping Balance-Sheet Conservation (`trace_telescoping_sum`)**:
    If every event `e` on `c1 → c2` satisfies `measure c2 + debit e = measure c1 + credit e`
    (zero `Int` casts!), then over ANY `TraceLedger Rel c0 cN evs`:
      `measure cN + ledgerSum debit evs = measure c0 + ledgerSum credit evs`. -/
theorem trace_telescoping_sum {E : Type} {Rel : Chain → Chain → E → Prop}
    (measure : Chain → Nat) (credit debit : E → Nat)
    (hStep : ∀ c1 c2 e, Rel c1 c2 e → measure c2 + debit e = measure c1 + credit e)
    {c0 cN : Chain} {evs : List E} (hL : TraceLedger Rel c0 cN evs) :
    measure cN + ledgerSum debit evs = measure c0 + ledgerSum credit evs := by
  induction hL with
  | nil => simp [ledgerSum]
  | snoc _ hS ih =>
    have hs := hStep _ _ _ hS
    rw [ledgerSum_snoc, ledgerSum_snoc]
    omega

/-- **Pure-`Nat` Telescoping Upper-Bound Conservation (`trace_telescoping_balance_le`)**:
    If every step satisfies `measure c2 + debit e ≤ measure c1 + credit e`, then:
      `measure cN + ledgerSum debit evs ≤ measure c0 + ledgerSum credit evs`. -/
theorem trace_telescoping_balance_le {E : Type} {Rel : Chain → Chain → E → Prop}
    (measure : Chain → Nat) (credit debit : E → Nat)
    (hStep : ∀ c1 c2 e, Rel c1 c2 e → measure c2 + debit e ≤ measure c1 + credit e)
    {c0 cN : Chain} {evs : List E} (hL : TraceLedger Rel c0 cN evs) :
    measure cN + ledgerSum debit evs ≤ measure c0 + ledgerSum credit evs := by
  induction hL with
  | nil => simp [ledgerSum]
  | snoc _ hS ih =>
    have hs := hStep _ _ _ hS
    rw [ledgerSum_snoc, ledgerSum_snoc]
    omega

/-- **Pure-`Nat` Telescoping Growth Bound (`trace_telescoping_nat_le`)**:
    If every step satisfies `measure c2 ≤ measure c1 + stepBound e`, then:
      `measure cN ≤ measure c0 + ledgerSum stepBound evs`. -/
theorem trace_telescoping_nat_le {E : Type} {Rel : Chain → Chain → E → Prop}
    (measure : Chain → Nat) (stepBound : E → Nat)
    (hStep : ∀ c1 c2 e, Rel c1 c2 e → measure c2 ≤ measure c1 + stepBound e)
    {c0 cN : Chain} {evs : List E} (hL : TraceLedger Rel c0 cN evs) :
    measure cN ≤ measure c0 + ledgerSum stepBound evs := by
  induction hL with
  | nil => simp [ledgerSum]
  | snoc _ hS ih =>
    have hs := hStep _ _ _ hS
    rw [ledgerSum_snoc]
    omega

/-- **Pure-`Nat` Telescoping Floor / Drop Bound (`trace_telescoping_nat_ge`)**:
    If every step satisfies `measure c1 ≤ measure c2 + stepDrop e`, then:
      `measure c0 ≤ measure cN + ledgerSum stepDrop evs`. -/
theorem trace_telescoping_nat_ge {E : Type} {Rel : Chain → Chain → E → Prop}
    (measure : Chain → Nat) (stepDrop : E → Nat)
    (hStep : ∀ c1 c2 e, Rel c1 c2 e → measure c1 ≤ measure c2 + stepDrop e)
    {c0 cN : Chain} {evs : List E} (hL : TraceLedger Rel c0 cN evs) :
    measure c0 ≤ measure cN + ledgerSum stepDrop evs := by
  induction hL with
  | nil => simp [ledgerSum]
  | snoc _ hS ih =>
    have hs := hStep _ _ _ hS
    rw [ledgerSum_snoc]
    omega

/-! ===========================================================================
    SECTION 3: GENERIC TRACE COMPOSITION COMBINATORS (PROOFS A, B, D)
    =========================================================================== -/

/-- Labeled multi-step reflexive-transitive trace (`RelTrace`). -/
inductive RelTrace {S L : Type} (Step : S → S → L → Prop) : S → S → Prop where
  | nil (s : S) : RelTrace Step s s
  | snoc {s0 s1 s2 : S} {l : L} : RelTrace Step s0 s1 → Step s1 s2 l → RelTrace Step s0 s2

/-- **Multi-Step Refinement Lift (Proof A)**:
    Lifts a single-step simulation `CStep c1 c2 l → AStep (abs c1) (abs c2) l`
    across arbitrary-length `RelTrace` executions. -/
theorem refinement_lift_multi_step {C A L : Type}
    (CStep : C → C → L → Prop) (AStep : A → A → L → Prop)
    (abs : C → A)
    (hRef : ∀ c1 c2 l, CStep c1 c2 l → AStep (abs c1) (abs c2) l)
    {c0 cN : C} (hTr : RelTrace CStep c0 cN) :
    RelTrace AStep (abs c0) (abs cN) := by
  induction hTr with
  | nil => exact RelTrace.nil _
  | snoc _ hl ih => exact RelTrace.snoc ih (hRef _ _ _ hl)

/-- **Disjoint-Market Frame Lift (Proof B)**:
    Any step that either leaves `projG` unchanged or takes a `GStep` preserving `InvG`
    preserves `InvG (projG c)` across arbitrary-length `RelTrace` executions. -/
theorem disjoint_market_frame_lift {C G L : Type}
    (CStep : C → C → L → Prop) (projG : C → G) (GStep : G → G → Prop)
    (InvG : G → Prop)
    (hFrame : ∀ c1 c2 l, CStep c1 c2 l → projG c2 = projG c1 ∨ GStep (projG c1) (projG c2))
    (hGPres : ∀ g1 g2, GStep g1 g2 → InvG g1 → InvG g2)
    {c0 cN : C} (hTr : RelTrace CStep c0 cN) (hInv0 : InvG (projG c0)) :
    InvG (projG cN) := by
  induction hTr with
  | nil => exact hInv0
  | snoc _ hStep ih =>
    have h := hFrame _ _ _ hStep
    cases h with
    | inl heq => rw [heq]; exact ih
    | inr hg => exact hGPres _ _ hg ih

/-- Joint three-way step relation for two interacting programs (`CoreStep`, `ModStep`) plus
    arbitrary external transactions (`ExtStep`). -/
inductive TwoProgStep {C : Type} (CoreStep ModStep ExtStep : C → C → Prop) : C → C → Prop where
  | core {c1 c2} : CoreStep c1 c2 → TwoProgStep CoreStep ModStep ExtStep c1 c2
  | mod  {c1 c2} : ModStep c1 c2 → TwoProgStep CoreStep ModStep ExtStep c1 c2
  | ext  {c1 c2} : ExtStep c1 c2 → TwoProgStep CoreStep ModStep ExtStep c1 c2

/-- Unlabeled reflexive-transitive closure (`Star`) over a step relation `R`. -/
inductive Star {C : Type} (R : C → C → Prop) : C → C → Prop where
  | refl (c : C) : Star R c c
  | snoc {a b c : C} : Star R a b → R b c → Star R a c

/-- Single-step embedding into `Star`. -/
theorem Star.single {C : Type} {R : C → C → Prop} {a b : C} (h : R a b) : Star R a b :=
  (Star.refl a).snoc h

/-- Transitivity of `Star`. -/
theorem Star.trans {C : Type} {R : C → C → Prop} {a b c : C}
    (h₁ : Star R a b) (h₂ : Star R b c) : Star R a c := by
  induction h₂ with
  | refl => exact h₁
  | snoc _ s ih => exact ih.snoc s

/-- **Linked-Callee Joint Trace Invariant Preservation (Proof D)**:
    Combines core soundness (`CoreContract` + `JointInv` preservation), modular caller preservation
    assuming `CoreContract`, and external-step preservation over any `Star (TwoProgStep ...)`. -/
theorem linked_callee_joint_trace_preserves {C : Type}
    (CoreStep ModStep ExtStep : C → C → Prop)
    (CoreContract : C → C → Prop)
    (JointInv : C → Prop)
    (hCoreSound : ∀ c1 c2, CoreStep c1 c2 → CoreContract c1 c2 ∧ (JointInv c1 → JointInv c2))
    (hModGivenCore : (∀ c1 c2, CoreStep c1 c2 → CoreContract c1 c2) → ∀ c1 c2, ModStep c1 c2 → JointInv c1 → JointInv c2)
    (hExtPres : ∀ c1 c2, ExtStep c1 c2 → JointInv c1 → JointInv c2)
    {c0 cN : C} (hTr : Star (TwoProgStep CoreStep ModStep ExtStep) c0 cN) (hInv0 : JointInv c0) :
    JointInv cN := by
  induction hTr with
  | refl => exact hInv0
  | snoc _ hStep ih =>
    cases hStep with
    | core h => exact (hCoreSound _ _ h).2 ih
    | mod h => exact hModGivenCore (fun c1 c2 h => (hCoreSound c1 c2 h).1) _ _ h ih
    | ext h => exact hExtPres _ _ h ih

end LeanSVM.Verify
