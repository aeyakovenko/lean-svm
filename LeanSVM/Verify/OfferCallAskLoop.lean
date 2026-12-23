import LeanSVM.Verify.OfferCallAsk

/-!
# The ask loop of an `OfferCall` as a whole (`lean-svm#188`)

It succeeds exactly when the fold of `askStep` over the passed accounts does.
-/
set_option autoImplicit false
namespace LeanSVM.Verify.OfferCall.Ask
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract LeanSVM.Verify.VerifiedHandler
  LeanSVM.Verify.DslLifecycle ConstructiveChainAuto
open LeanSVM.Verify.PassedWalk (Window Table checkPassed checkRefs)
open LeanSVM.Verify.OfferCall.OfferCall LeanSVM.Verify.OfferCall.Rep

section
variable {n : Nat} {len : UInt64} {la lr lm ll : Nat} {α M P L A γ σ o ρ τ φ π μ κ : Type}
  [InMemory α] [InMemory σ] [InMemory γ]
  (h : OfferCall n len la lr lm ll α M P L A γ σ o ρ τ φ π μ κ)
  {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  (C : Ctx n c ms sg ix pid)

theorem loop (need : Needs h C) (room k : Nat)
    (ask : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → SolanaM Unit) (base s : SvmState) (a : Ask α σ)
    (work : Ptr → Ptr → Ptr → Ptr → Ptr → Ptr → Ptr → SolanaM Unit) (works : AskWorks h room work)
    (isLoop : Loop (askBody h work) ask) (fits : Fits h room) (le : k ≤ C.x.rest.length)
    (most : C.x.rest.length ≤ h.reads.max) (rep : AskRep h C room base s a) (cl : Clean h C s) :
    Matches (ask (C.b.slotPtr (n + k)) (C.table h.reads.taker) (C.table h.reads.maker) C.run (UInt64.ofNat k) s)
      (((C.x.rest.drop k).zipIdx k).foldlM (askStep h C) a)
      fun a' _ s' => AskRep h C room base s' a' ∧ Clean h C s' := by
  have sixteen : C.x.rest.length ≤ 16 := Nat.le_trans most fits.most
  have all : ∀ (m k : Nat) (s : SvmState) (a : Ask α σ), C.x.rest.length - k = m → k ≤ C.x.rest.length →
      AskRep h C room base s a → Clean h C s →
      Matches (ask (C.b.slotPtr (n + k)) (C.table h.reads.taker) (C.table h.reads.maker) C.run (UInt64.ofNat k) s)
        (((C.x.rest.drop k).zipIdx k).foldlM (askStep h C) a)
        fun a' _ s' => AskRep h C room base s' a' ∧ Clean h C s' := by
    intro m
    induction m with
    | zero =>
      intro k s a hm le rep cl
      have done : k = C.x.rest.length := by omega
      have val : (UInt64.ofNat k).toNat = k := UInt64.toNat_ofNat_of_lt' (by
          change k < 2 ^ 64
          omega)
      rw [List.drop_eq_nil_of_le (by omega), isLoop]
      have countLoad : loadU64 C.run 16 s = .ok (UInt64.ofNat C.x.rest.length) s := by
        rw [← rep.fixed.count]
        rfl
      refine ⟨(), s, ?_, rep, cl⟩
      split
      · rfl
      · rw [CheckedDispatch.bind_ok countLoad, ite_eq_left (show UInt64.ofNat k ≥ UInt64.ofNat C.x.rest.length from
          done ▸ UInt64.le_refl _)]
        rfl
    | succ m ih =>
      intro k s a hm le rep cl
      have lt : k < C.x.rest.length := by omega
      have val : (UInt64.ofNat k).toNat = k := UInt64.toNat_ofNat_of_lt' (by
          change k < 2 ^ 64
          omega)
      have countVal : (UInt64.ofNat C.x.rest.length).toNat = C.x.rest.length :=
        UInt64.toNat_ofNat_of_lt' (by
            change _ < 2 ^ 64
            omega)
      have not16 : ¬ UInt64.ofNat k ≥ 16 := fun x => by
        have := UInt64.le_iff_toNat_le.mp x
        rw [val, show (16 : UInt64).toNat = 16 from rfl] at this
        omega
      have notDone : ¬ UInt64.ofNat k ≥ UInt64.ofNat C.x.rest.length := fun x => by
        have := UInt64.le_iff_toNat_le.mp x
        rw [val, countVal] at this
        omega
      have countLoad : loadU64 C.run 16 s = .ok (UInt64.ofNat C.x.rest.length) s := by
        rw [← rep.fixed.count]
        rfl
      rw [List.drop_eq_getElem_cons lt, List.zipIdx_cons, List.foldlM_cons, isLoop, ite_eq_right not16]
      refine step_ok countLoad ?_
      rw [ite_eq_right notDone]
      refine Matches.bind (body h C need room k base s a lt work works fits rep cl) ?_
      rintro a' ⟨⟩ t - ⟨rep', cl'⟩
      have inMs : n + k < ms.length := by
          have := C.enough
          omega
      refine step_ok (nextCursor_slot C.b cl'.clean inMs) ?_
      rw [show UInt64.ofNat k + 1 = UInt64.ofNat (k + 1) by
          rw [UInt64.ofNat_add]
          rfl]
      exact ih (k + 1) t a' (by omega) (by omega) rep' cl'
  exact all _ k s a rfl le rep cl

end
end LeanSVM.Verify.OfferCall.Ask

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.OfferCall.Ask."
