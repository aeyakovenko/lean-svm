import LeanSVM.Verify.OfferCallChecked

/-!
# From the ask loop to the call of an `OfferCall` (`lean-svm#188`)

`ask_pass`: the compiled piece succeeds exactly when the checks of the model do. `afterCall` is what comes after the
call, see `OfferCallAnswers`.
-/
set_option autoImplicit false
namespace LeanSVM.Verify.OfferCall.Join
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.PassedWalk (Window Table)
open LeanSVM.Verify.OfferCall.OfferCall LeanSVM.Verify.OfferCall.Rep

variable {n : Nat} {len : UInt64} {la lr lm ll : Nat} {α M P L A γ σ o ρ τ φ π μ κ : Type}
  [InMemory α] [InMemory σ] [InMemory γ]
  (h : OfferCall n len la lr lm ll α M P L A γ σ o ρ τ φ π μ κ)

/-- `main` after `settle`: the top-ups, the sums, the check and the headers. -/
def ending (top : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → SolanaM Unit) (a : α) (g : γ)
    (first taker maker firstT firstM run : UInt64) : SolanaM Unit := do
  match h.atEnd.topUp with
  | Option.none => pure ()
  | Option.some _ => top first firstT firstM run 0
  finish h a g taker maker firstT firstM run

/-- `main` after the call: the pass over the answers, and the end. -/
def afterCall (step top : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → SolanaM Unit) (a : α)
    (first taker maker firstT firstM run : UInt64) : SolanaM Unit := do
  step first firstT firstM run 0
  let g ← InMemory.load (α := γ) (run + 288)
  let s ← (h.atEnd.settle (← InMemory.load (run + 192)) a g).run
  InMemory.store (run + 192) s
  ending h top a g first taker maker firstT firstM run

section
variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  (C : Ctx n c ms sg ix pid)

/-- From the ask loop to the call. -/
theorem ask_pass {ask step top : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → SolanaM Unit}
    {reply : α → Query.Cursor (Fin n) → UInt64 → Ptr → SolanaM Unit} {room : Nat} (fits : Fits h room)
    {work : Ptr → Ptr → Ptr → Ptr → Ptr → Ptr → Ptr → SolanaM Unit} (works : Ask.AskWorks h room work)
    (isLoop : Loop (askBody h work) ask) (need : Ask.Needs h C) (most : C.x.rest.length ≤ h.reads.max)
    {a : α} {slot : UInt64} {s : SvmState} (rep : AskRep h C room s s ⟨⟨a, [], h.asks.start a slot⟩, 0, 0, 0⟩)
    (cl : Ask.Clean h C s) {cur : Query.Cursor (Fin n)} (start : cur.rest.start = C.b.slotPtr n)
    (taker maker : UInt64) :
    match askAll h C a slot with
    | .ok st => ∃ s₁, afterSetup h ask step top reply slot a cur taker maker (C.table h.reads.taker)
          (C.table h.reads.maker) C.run s =
        (reply a cur slot C.run >>= fun _ => storeU64 C.run 32 0 >>= fun _ =>
          afterCall h step top a cur.rest.start taker maker (C.table h.reads.taker) (C.table h.reads.maker) C.run) s₁ ∧
        AskRep h C room s s₁ st ∧ Ask.Clean h C s₁
    | .error _ => ∃ code s', afterSetup h ask step top reply slot a cur taker maker (C.table h.reads.taker)
          (C.table h.reads.maker) C.run s = .err code s' := by
  have sixteen : C.x.rest.length ≤ 16 := Nat.le_trans most fits.most
  have loop := Ask.loop h C need room 0 ask s s _ work works isLoop fits (Nat.zero_le _) most rep cl
  rw [List.drop_zero, Nat.add_zero] at loop
  cases fold : C.x.rest.zipIdx.foldlM (askStep h C) ⟨⟨a, [], h.asks.start a slot⟩, 0, 0, 0⟩ with
  | error e =>
    rw [fold] at loop
    obtain ⟨code, s', ran⟩ := loop
    have no : askAll h C a slot = .error e := by
      unfold askAll
      rw [fold]
      rfl
    have ran' : ask cur.rest.start (C.table h.reads.taker) (C.table h.reads.maker) C.run 0 s = .err code s' := by
      rw [start]
      exact ran
    rw [no]
    exact ⟨code, s', Rep.bind_err ran'⟩
  | ok st =>
    rw [fold] at loop
    obtain ⟨⟨⟩, s₁, ran, rep₁, cl₁⟩ := loop
    obtain ⟨-, -, -, -, -, ts, mks⟩ := fold_ok h C _ _ _ _ fold
    dsimp only at ts mks
    rw [Nat.zero_add] at ts mks
    have few : ∀ t : Table n, C.x.rest.countP (recorded h C.x t) < 2 ^ 64 := fun t =>
      Nat.lt_of_le_of_lt (Nat.le_trans List.countP_le_length sixteen) (by decide)
    have ran' : ask (C.b.slotPtr n) (C.table h.reads.taker) (C.table h.reads.maker) C.run 0 s = .ok () s₁ := ran
    have one := fun k => counted (run := C.run) (off := 48) (err := h.reads.err) (all := h.reads.takerAll) (k := k)
      rep₁.taker.2 rep₁.fixed.static.takerRoom fits.taker.shape (by
          rw [ts]
          exact few _) rep₁.foundT
    have two := fun k => counted (run := C.run) (off := 56) (err := h.reads.err) (all := h.reads.makerAll) (k := k)
      rep₁.maker.2 rep₁.fixed.static.makerRoom fits.maker.shape (by
          rw [mks]
          exact few _) rep₁.foundM
    let after : SolanaM Unit := reply a cur slot C.run >>= fun _ => storeU64 C.run 32 0 >>= fun _ =>
      afterCall h step top a cur.rest.start taker maker (C.table h.reads.taker) (C.table h.reads.maker) C.run
    have split : afterSetup h ask step top reply slot a cur taker maker (C.table h.reads.taker)
        (C.table h.reads.maker) C.run s =
        if (h.reads.takerAll && usedIn C.x h.reads.taker != st.foundT) = true then .err h.reads.err s₁
        else if (h.reads.makerAll && usedIn C.x h.reads.maker != st.foundM) = true then .err h.reads.err s₁
        else after s₁ := by
      have rest : after = reply a cur slot C.run >>= fun _ => storeU64 C.run 32 0 >>= fun _ =>
          afterCall h step top a cur.rest.start taker maker (C.table h.reads.taker) (C.table h.reads.maker) C.run := rfl
      rw [rest]
      unfold afterSetup
      rw [start]
      exact (CheckedDispatch.bind_ok ran').trans ((one _).trans (congrArg (ite _ _) (two _)))
    have model : askAll h C a slot =
        if (h.reads.takerAll && usedIn C.x h.reads.taker != st.foundT) = true then .error h.reads.err
        else if (h.reads.makerAll && usedIn C.x h.reads.maker != st.foundM) = true then .error h.reads.err
        else .ok st := by
      unfold askAll
      rw [fold]
      change (if _ then _ else _) = _
      split
      · rfl
      · split
        · rfl
        · rfl
    rw [split, model]
    by_cases t : (h.reads.takerAll && usedIn C.x h.reads.taker != st.foundT) = true
    · simp only [t, ↓reduceIte]
      exact ⟨_, _, rfl⟩
    by_cases m : (h.reads.makerAll && usedIn C.x h.reads.maker != st.foundM) = true
    · simp only [t, m, ↓reduceIte]
      exact ⟨_, _, rfl⟩
    simp only [t, m]
    exact ⟨s₁, rfl, rep₁, cl₁⟩

end
end LeanSVM.Verify.OfferCall.Join
