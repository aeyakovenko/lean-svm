import LeanSVM.Verify.OfferCallFrame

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

section
variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  (C : Ctx n c ms sg ix pid)

/-! ## B. The ask loop -/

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
    C.x.rest[i].dup = false → C.x.rest[i].key ∉ d.markets.map Prod.fst → (h.traded C.x i → d.used < maxOffers) →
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
    d.used + ((C.x.rest.drop k).zipIdx k).countP (fun e => h.traded C.x e.2) ≤ maxOffers →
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
