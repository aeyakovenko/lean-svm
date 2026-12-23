import LeanSVM.Verify.OfferCallCount
import LeanSVM.Verify.OfferCallAsk
import LeanSVM.Verify.OfferCallSend

/-!
# What the checks before the call give for the rest (`lean-svm#188`)

`asking`: the ask pass leaves what the call needs. `needs`, `clean`: what the ask loop needs.
`traded_few`: at most 8 markets are traded.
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

omit [InMemory α] [InMemory σ] [InMemory γ] in
theorem admit_ok {x : Query.Inputs (Fin n)} {e : TrailEntry} (admitted : h.admit x e = .ok ()) :
    e.dup = false ∧ h.reads.market.Sat (x.extend e) none := by
  unfold OfferCall.admit at admitted
  obtain ⟨once, rest⟩ := guard_ok.mp admitted
  obtain ⟨⟨⟩, checked, -⟩ := bind_ok.mp rest
  exact ⟨Bool.not_eq_true _ ▸ once, (AccountSpec.check_eval_ok_iff none h.reads.market (x.extend e)).mp checked⟩

omit [InMemory α] [InMemory σ] [InMemory γ] in
/-- Every offer is `offerWords` of something, and there is one for every traded market. -/
theorem askFold_offers (x : Query.Inputs (Fin n)) : ∀ (l : List (TrailEntry × Nat)) (a a' : Asked α σ),
    l.foldlM (h.askOne x) a = .ok a' →
    a'.offers.length = a.offers.length + l.countP (fun p => h.traded x p.2) ∧
      ((∀ w ∈ a.offers, ∃ v, w = h.asks.offerWords v) → ∀ w ∈ a'.offers, ∃ v, w = h.asks.offerWords v)
  | [], _, _, ran => by
    cases ran
    exact ⟨rfl, id⟩
  | (e, i) :: l, a, a', ran => by
    rw [List.foldlM_cons] at ran
    obtain ⟨m, first, rest⟩ := bind_ok.mp ran
    obtain ⟨count, all⟩ := askFold_offers x l m a' rest
    unfold OfferCall.askOne at first
    obtain ⟨_, -, first⟩ := bind_ok.mp first
    obtain ⟨_, -, first⟩ := bind_ok.mp first
    obtain ⟨_, -, first⟩ := bind_ok.mp first
    rw [List.countP_cons, count]
    split at first
    · next traded =>
      obtain ⟨w, -, first⟩ := bind_ok.mp first
      cases first
      dsimp only at traded all ⊢
      refine ⟨?_, fun was => all fun v at_ => ?_⟩
      · rw [List.length_append, List.length_singleton, ite_eq_left traded]
        omega
      · rcases List.mem_append.mp at_ with at_ | at_
        · exact was v at_
        · exact ⟨w, List.mem_singleton.mp at_⟩
    · next idle =>
      cases first
      dsimp only at idle all ⊢
      exact ⟨by rw [ite_eq_right idle]; omega, all⟩

section
variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

omit [InMemory α] [InMemory σ] [InMemory γ] in
/-- Passed accounts that are not marked as repeats have different keys. -/
theorem keys_nodup (bounds : AgaveTxBounds c ms sg ix) (count : n ≤ ms.length) (run : Ptr) {room : Nat} {s : SvmState}
    (fixed : Fixed h (Send.ctx bounds pid count run) room s)
    (once : ∀ e ∈ (Send.ctx bounds pid count run).x.rest, e.dup = false) :
    ((Send.ctx bounds pid count run).x.rest.map (·.key)).Nodup := by
  let C : Ctx n c ms sg ix pid := Send.ctx bounds pid count run
  refine List.pairwise_iff_getElem.mpr fun i j iLt jLt lt => ?_
  rw [List.length_map] at iLt jLt
  rw [List.getElem_map, List.getElem_map]
  have full : ∀ p (pLt : p < C.x.rest.length), C.b.nonDup (C.passed p pLt) = true := fun p pLt =>
    ((fixed.passed p pLt).2 (once _ (List.getElem_mem pLt))).1
  have spec : ∀ p (pLt : p < C.x.rest.length),
      ((txAccSpecs c ms sg)[(C.passed p pLt).val]'((txAccSpecs_length c ms sg).symm ▸ (C.passed p pLt).isLt)).isDup =
        false := fun p pLt => by simpa [C, Send.ctx, canonical] using full p pLt
  have ne := txAccSpecs_nonDup_key_ne c ms sg (C.passed i iLt).isLt (C.passed j jLt).isLt (by
    change n + i ≠ n + j
    omega) (spec i iLt) (spec j jLt)
  rw [(fixed.passed i iLt).1, (fixed.passed j jLt).1]
  exact ne

/-- What the ask pass leaves for the call. -/
theorem asking (bounds : AgaveTxBounds c ms sg ix) (count : n ≤ ms.length) (run : Ptr) {room : Nat}
    (fits : Fits h room) {base s : SvmState} {a : α} {slot : UInt64} {st : Ask α σ}
    (owned : ((Send.ctx (ix := ix) bounds pid count run).x.acct h.asks.answers).owner =
      (Send.ctx (ix := ix) bounds pid count run).x.key h.asks.program)
    (rep : AskRep h (Send.ctx bounds pid count run) room base s st)
    (all : askAll h (Send.ctx bounds pid count run) a slot = .ok st) :
    Send.Asking h (Send.ctx bounds pid count run) s st := by
  obtain ⟨done, -, -⟩ := (askAll_ok h _).mp all
  obtain ⟨admits, -, -, fold, -, -, -⟩ := fold_ok h _ _ _ _ _ done
  have once := fun e at_ => (admit_ok h (admits e at_)).1
  refine ⟨fun w at_ => ?_, owned, once, keys_nodup h bounds count run rep.fixed once, fun e at_ => ?_⟩
  · obtain ⟨v, rfl⟩ := (askFold_offers h _ _ _ _ fold).2 (fun _ m => (nomatch m)) w at_
    exact fits.offer v
  · exact (admit_ok h (admits e at_)).2.minSize_le

variable (C : Ctx n c ms sg ix pid)

omit [InMemory α] [InMemory σ] [InMemory γ] in
/-- Only `read` gives `a`. -/
theorem askFold_read (x : Query.Inputs (Fin n)) : ∀ (l : List (TrailEntry × Nat)) (a a' : Asked α σ),
    l.foldlM (h.askOne x) a = .ok a' → a'.read = a.read
  | [], _, _, ran => by
    cases ran
    rfl
  | (e, i) :: l, a, a', ran => by
    rw [List.foldlM_cons] at ran
    obtain ⟨m, first, rest⟩ := bind_ok.mp ran
    refine (askFold_read x l m a' rest).trans ?_
    unfold OfferCall.askOne at first
    obtain ⟨_, -, first⟩ := bind_ok.mp first
    obtain ⟨_, -, first⟩ := bind_ok.mp first
    obtain ⟨_, -, first⟩ := bind_ok.mp first
    split at first
    · obtain ⟨w, -, first⟩ := bind_ok.mp first
      cases first
      rfl
    · cases first
      rfl

omit [InMemory α] [InMemory σ] [InMemory γ] in
/-- Every traded market has an answer place. -/
theorem traded_few {a : α} {slot : UInt64} {st : Ask α σ} (all : askAll h C a slot = .ok st) :
    C.x.rest.zipIdx.countP (fun e => h.traded C.x e.2) ≤ maxOffers := by
  obtain ⟨done, -, -⟩ := (askAll_ok h _).mp all
  obtain ⟨-, -, -, fold, few, -, -⟩ := fold_ok h _ _ _ _ _ done
  have count := (askFold_offers h _ _ _ _ fold).1
  have := few (Nat.zero_le _)
  rw [count] at this
  exact Nat.le_trans (Nat.le_add_left _ _) this

theorem needs {room : Nat} {s : SvmState} (fits : Fits h room) (fixed : Fixed h C room s)
    (rest : C.x.rest = trailingEntries c ms sg n) (small : 0 < C.x.ix.size ∨ STACK_MEM_HI.toNat ≤ C.ixPtr.toNat) :
    Ask.Needs h C where
  rest := rest
  ixHigh := by
    rcases small with some_ | high
    · exact (fixed.static.ixClear C.ixPtr ⟨Nat.le_refl _, by omega⟩).1
    · exact high
  pidHigh := (fixed.static.pidClear C.pidPtr ⟨Nat.le_refl _, by omega⟩).1
  pidSmall := Nat.le_of_lt fixed.static.pidFit
  signer := fits.signer
  magic := fits.magic
  tag := fits.tag
  backRefs := fits.refsIn
  taker := fits.taker.shape
  maker := fits.maker.shape
  takerHolds := fixed.static.takerRoom
  makerHolds := fixed.static.makerRoom

omit [InMemory α] [InMemory σ] [InMemory γ] in
theorem clean {room : Nat} {s : SvmState} (fixed : Fixed h C room s) (same : MemStackOr C.b.sPre s (fun _ => False)) :
    Ask.Clean h C s := ⟨same, fixed.refPtrs⟩

end
end LeanSVM.Verify.OfferCall.Join
