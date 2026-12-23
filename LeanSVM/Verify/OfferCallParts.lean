import LeanSVM.Verify.OfferCallRep

/-!
# The parts of the proof about `OfferCall` (DRAFT: statements only, nothing is proved)

A (wwalk) set-up of `main`, the checks before the loop, `covered` (the two `countUsed`), joining everything.
B (wwalk) the ask loop. C (w137) the call, `send`: see `wip-w137/FrameCall.lean`. D (wsteps) the step loop.
E (wpin) the top-up loop. F (wmain) `settle`, sums, check, table headers.

Each of B, D, E: one turn of the loop body, then the loop from account `k` on. The loop follows from the body by
induction; prove the body first.
-/
set_option autoImplicit false
namespace LeanSVM.Verify.OfferCall.Parts
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.PassedWalk (Window Table)
open LeanSVM.Verify.OfferCall.OfferCall LeanSVM.Verify.OfferCall.Rep

variable {n : Nat} {len : UInt64} {la lr lm ll : Nat} {α M P L A γ σ o ρ τ φ π μ κ : Type}
  [InMemory α] [InMemory σ] [InMemory γ]
  (h : OfferCall n len la lr lm ll α M P L A γ σ o ρ τ φ π μ κ)

/-- A loop of `main`: `body` once per passed account, from number `i`, as long as `i < count` (at `run + 16`). -/
def Loop (body loop : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → SolanaM Unit) : Prop :=
  ∀ acc firstT firstM run i, loop acc firstT firstM run i =
    if i ≥ 16 then Pure.pure () else do
      if i ≥ (← loadU64 run 16) then return ()
      body acc firstT firstM run i
      loop (← AccountView.nextCursor acc) firstT firstM run (i + 1)

/-- `work` of `stepBody` gives what `perAnswer.step` gives and writes only its `room` bytes. -/
def Works (room : Nat) (work : Ptr → σ → γ → L → A → μ → κ → κ → SolanaM ρ) : Prop :=
  ∀ (buf : Ptr) (st : σ) (g : γ) (leg : L) (answer : A) (row : μ) (p q : κ) (s : SvmState),
    buf.toNat + room ≤ STACK_MEM_HI.toNat →
    Matches (work buf st g leg answer row p q s) (h.perAnswer.step st g leg answer row p q).eval
      fun v w s' => w = v ∧ s' = { s with mem := s'.mem } ∧
        ∀ x : Ptr, x.toNat < buf.toNat ∨ buf.toNat + room ≤ x.toNat → s'.mem x = s.mem x

section
variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  (C : Ctx n c ms sg ix pid)

/-! ## B. The ask loop -/

/-- One market: the checks on it, its id, then `askOne`. -/
def askStep (a : Ask α σ) (p : TrailEntry × Nat) : Except UInt64 (Ask α σ) := do
  h.admit C.x p.1
  if !(Decidable.decide (a.lastId.toNat < (h.idOf p.1).toNat)) then .error h.reads.err
  let asked ← h.askOne C.x a.asked p
  if maxOffers < asked.offers.length then .error h.reads.err
  let found (t : Table n) : Nat :=
    match h.find t (C.x.acct t.acc).data (h.idOf p.1) p.1.key with
    | .ok (some _) => 1
    | _ => 0
  return ⟨asked, h.idOf p.1, a.foundT + found h.reads.taker, a.foundM + found h.reads.maker⟩

def B_body : Prop :=
  ∀ (room i : Nat) (base s : SvmState) (a : Ask α σ) (lt : i < C.x.rest.length), Fits h room →
    AskRep h C room base s a →
    Matches (askBody h (C.b.slotPtr (n + i)) (C.table h.reads.taker) (C.table h.reads.maker) C.run
        (UInt64.ofNat i) s) (askStep h C a (C.x.rest[i], i))
      fun a' _ s' => AskRep h C room base s' a'

def B_loop : Prop :=
  ∀ (room k : Nat) (ask : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → SolanaM Unit) (base s : SvmState)
    (a : Ask α σ), Loop (askBody h) ask → Fits h room → k ≤ C.x.rest.length → C.x.rest.length ≤ h.reads.max →
    AskRep h C room base s a →
    Matches (ask (C.b.slotPtr (n + k)) (C.table h.reads.taker) (C.table h.reads.maker) C.run (UInt64.ofNat k) s)
      (((C.x.rest.drop k).zipIdx k).foldlM (askStep h C) a)
      fun a' _ s' => AskRep h C room base s' a'

/-! ## D. The step loop -/

def D_body : Prop :=
  ∀ (room i : Nat) (work : Ptr → σ → γ → L → A → μ → κ → κ → SolanaM ρ) (y : Query.Inputs (Fin n))
    (base s : SvmState) (a : α) (g : γ) (d : Done σ) (lt : i < C.x.rest.length), Fits h room → Works h room work →
    h.asks.answerFirst + maxOffers * la ≤ (y.acct h.asks.answers).data.size →
    C.x.rest[i].dup = false → C.x.rest[i].key ∉ d.markets.map Prod.fst →
    Rep h C room y base s a g d →
    Matches (stepBody h work (C.b.slotPtr (n + i)) (C.table h.reads.taker) (C.table h.reads.maker) C.run
        (UInt64.ofNat i) s) (h.stepOne C.x y g d (C.x.rest[i], i))
      fun d' _ s' => Rep h C room y base s' a g d'

def D_loop : Prop :=
  ∀ (room k : Nat) (work : Ptr → σ → γ → L → A → μ → κ → κ → SolanaM ρ)
    (step : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → SolanaM Unit) (y : Query.Inputs (Fin n))
    (base s : SvmState) (a : α) (g : γ) (d : Done σ), Loop (stepBody h work) step → Fits h room → Works h room work →
    h.asks.answerFirst + maxOffers * la ≤ (y.acct h.asks.answers).data.size →
    k ≤ C.x.rest.length → C.x.rest.length ≤ h.reads.max →
    (∀ e ∈ C.x.rest, e.dup = false) → (C.x.rest.map (·.key)).Nodup →
    (∀ key ∈ d.markets.map Prod.fst, key ∈ (C.x.rest.take k).map (·.key)) →
    Rep h C room y base s a g d →
    Matches (step (C.b.slotPtr (n + k)) (C.table h.reads.taker) (C.table h.reads.maker) C.run (UInt64.ofNat k) s)
      (((C.x.rest.drop k).zipIdx k).foldlM (h.stepOne C.x y g) d)
      fun d' _ s' => Rep h C room y base s' a g d'

/-! ## E. The top-up loop (it reads no answer) -/

def E_body : Prop :=
  ∀ (room i : Nat) (u : TopUp lr σ π τ) (y : Query.Inputs (Fin n)) (base s : SvmState) (a : α) (g : γ) (d : Done σ)
    (lt : i < C.x.rest.length), Fits h room → h.atEnd.topUp = some u → C.x.rest[i].dup = false →
    Rep h C room y base s a g d →
    Matches (topBody u h (C.b.slotPtr (n + i)) (C.table h.reads.taker) (C.table h.reads.maker) C.run
        (UInt64.ofNat i) s) (h.topBoth u C.x d (C.x.rest[i], i))
      fun d' _ s' => Rep h C room y base s' a g d'

def E_loop : Prop :=
  ∀ (room k : Nat) (u : TopUp lr σ π τ) (top : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → SolanaM Unit)
    (y : Query.Inputs (Fin n)) (base s : SvmState) (a : α) (g : γ) (d : Done σ),
    Loop (topBody u h) top → Fits h room → h.atEnd.topUp = some u →
    k ≤ C.x.rest.length → C.x.rest.length ≤ h.reads.max → (∀ e ∈ C.x.rest, e.dup = false) →
    Rep h C room y base s a g d →
    Matches (top (C.b.slotPtr (n + k)) (C.table h.reads.taker) (C.table h.reads.maker) C.run (UInt64.ofNat k) s)
      (((C.x.rest.drop k).zipIdx k).foldlM (h.topBoth u C.x) d)
      fun d' _ s' => Rep h C room y base s' a g d'

/-! ## F. `settle`, then sums, check, headers -/

/-- `settle` as `main` does it. -/
def F_settle : Prop :=
  ∀ (room : Nat) (y : Query.Inputs (Fin n)) (base s : SvmState) (a : α) (g : γ) (d : Done σ), Fits h room →
    Rep h C room y base s a g d →
    Matches ((do
        let g ← InMemory.load (α := γ) (C.run + 288)
        let st ← (h.atEnd.settle (← InMemory.load (C.run + 192)) a g).run
        InMemory.store (C.run + 192) st) s) (h.atEnd.settle d.state a g).eval
      fun st _ s' => Rep h C room y base s' a g { d with state := st }

/-- The end of `after`: what it does with the tables after the top-ups. -/
def finishModel (a : α) (g : γ) (d : Done σ) : Except UInt64 (ByteArray × ByteArray) := do
  let takerSums ← h.atEnd.takerSums.mapM (sumOf h.reads.taker d.taker)
  let makerSums ← h.atEnd.makerSums.mapM (sumOf h.reads.maker d.maker)
  let v ← (h.atEnd.check d.state a g takerSums makerSums).eval
  return (put d.taker 0 (h.atEnd.takerHead v), put d.maker 0 (h.atEnd.makerHead v))

def F_finish : Prop :=
  ∀ (room : Nat) (y : Query.Inputs (Fin n)) (base s : SvmState) (a : α) (g : γ) (d : Done σ), Fits h room →
    Rep h C room y base s a g d →
    Matches (finish h a g (C.b.dataPtr (C.decl h.reads.taker.acc)) (C.b.dataPtr (C.decl h.reads.maker.acc))
        (C.table h.reads.taker) (C.table h.reads.maker) C.run s) (finishModel h a g d)
      fun t _ s' => Holds C s' (C.decl h.reads.taker.acc) t.1 ∧ Holds C s' (C.decl h.reads.maker.acc) t.2 ∧
        (∀ p (lt : p < C.x.rest.length), C.x.rest[p].dup = false →
          Holds C s' (C.passed p lt) (marketNow d C.x.rest[p])) ∧
        Only h C base s'

end
end LeanSVM.Verify.OfferCall.Parts
