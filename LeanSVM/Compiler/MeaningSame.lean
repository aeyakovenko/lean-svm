import LeanSVM.Compiler.FrontendDischarge
import LeanSVM.Compiler.MeaningSdk
import LeanSVM.Verify.DslEvent

/-!
The generated function has the shape of the lowered code; a program's own `def` is written with
`require`, account views and `storeU64`. `svm_same` unfolds those, puts both sides in one monad
normal form and compares them a level at a time (lean-svm#173).
-/

set_option autoImplicit false

namespace LeanSVM.Compiler.Meaning

theorem src_bind_assoc {α β γ : Type} (x : SolanaM α) (f : α → SolanaM β) (g : β → SolanaM γ) :
    (x >>= f) >>= g = x >>= fun a => f a >>= g := by
  funext s
  show SolanaM.bind (SolanaM.bind x f) g s = SolanaM.bind x (fun a => SolanaM.bind (f a) g) s
  unfold SolanaM.bind
  cases x s <;> rfl

theorem src_pure_bind {α β : Type} (a : α) (f : α → SolanaM β) : (Pure.pure a : SolanaM α) >>= f = f a := rfl

theorem src_pure_bind' {α β : Type} (a : α) (f : α → SolanaM β) : SolanaM.pure a >>= f = f a := rfl

theorem src_fail_bind {α β : Type} (c : UInt64) (f : α → SolanaM β) :
    (SolanaM.fail c : SolanaM α) >>= f = SolanaM.fail c := rfl

theorem src_ite_bind {α β : Type} (c : Prop) [Decidable c] (x y : SolanaM α) (f : α → SolanaM β) :
    (if c then x else y) >>= f = if c then x >>= f else y >>= f := by split <;> rfl

theorem bind_same {α β : Type} (a : SolanaM α) {f g : α → SolanaM β} (h : ∀ x, f x = g x) :
    (a >>= f) = (a >>= g) := by
  rw [funext h]

theorem ite_same {α : Type} {c d : Prop} [Decidable c] [Decidable d] {a a' b b' : α} (h : c ↔ d)
    (ha : a = b) (hb : a' = b') : (if c then a else a') = if d then b else b' := by
  subst ha hb
  by_cases hc : c
  · rw [ite_eq_left hc, ite_eq_left (h.mp hc)]
  · rw [ite_eq_right hc, ite_eq_right (fun hd => hc (h.mpr hd))]

theorem ite_swap {α : Type} {c d : Prop} [Decidable c] [Decidable d] {a a' b b' : α} (h : c ↔ ¬d)
    (ha : a = b') (hb : a' = b) : (if c then a else a') = if d then b else b' := by
  subst ha hb
  by_cases hc : c
  · rw [ite_eq_left hc, ite_eq_right (h.mp hc)]
  · rw [ite_eq_right hc, ite_eq_left (Classical.byContradiction fun hd => hc (h.mpr hd))]

syntax "svm_same" "[" ident,* "]" : tactic
macro_rules
  | `(tactic| svm_same [$ds,*]) =>
    `(tactic| (delta $(ds.getElems)*
               try simp only [LeanSVM.Verify.DslEvent.verifiedBody, SolanaM.require, Input.numAccounts,
                 Input.firstAccount, AccountView.requireNonDup, AccountView.isWritable, AccountView.ownerPtr,
                 AccountView.lamports, AccountView.dataLen, AccountView.dataPtr, loadU64, storeU64, log64,
                 ABI.accDataOffset, ABI.accIsWritableOffset, ABI.accOwnerOffset, ABI.accLamportsOffset,
                 ABI.accDataLenOffset, UInt64.add_zero, src_bind_assoc, src_pure_bind, src_pure_bind',
                 src_fail_bind, src_ite_bind]
               repeat (any_goals (first
                 | with_reducible rfl
                 | refine bind_same _ fun _ => ?_
                 | (refine ite_swap ?c ?_ ?_; case c => (simp [ABI.nonDupMarker]; done))
                 | (refine ite_same ?c ?_ ?_; case c => (simp [ABI.nonDupMarker]; done))
                 | split
                 | rfl))))

/-! ## The generated function never fails with code `0` -/

open LeanSVM.Compiler.FrontendDischarge

theorem neverErr0_total {α : Type} {m : SolanaM α} (h : ∀ s, ∃ a s', m s = .ok a s') : NeverErr0 m := by
  intro s e s' hm
  obtain ⟨a, t, ha⟩ := h s
  rw [ha] at hm
  cases hm

private theorem total_load {α : Type} (p : Ptr) (f : UInt64 → SolanaM α)
    (h : ∀ w s, ∃ a s', f w s = SvmStep.ok a s') (s : SvmState) :
    ∃ a s', SolanaM.bind (rawLoadU64 p) f s = SvmStep.ok a s' :=
  h (s.readU64 p) s

theorem pubkeyEq_total (p q : Ptr) (s : SvmState) : ∃ a s', pubkeyEq p q s = SvmStep.ok a s' := by
  unfold pubkeyEq
  simp only [bind, pure]
  revert s
  repeat' (first
    | refine total_load _ _ (fun _ => ?_)
    | (intro s; split <;> revert s)
    | exact fun _ => ⟨_, _, rfl⟩)

syntax "svm_codes" "[" ident,* "]" : tactic
macro_rules
  | `(tactic| svm_codes [$ds,*]) =>
    `(tactic| (delta $(ds.getElems)*
               repeat' (first
                 | refine NeverErr0.bindM ?_ (fun _ => ?_)
                 | refine NeverErr0.ite ?_ ?_
                 | exact NeverErr0.fail (by decide)
                 | exact neverErr0_total (next_total _)
                 | exact neverErr0_total (skip_total _ _)
                 | exact neverErr0_total (pubkeyEq_total _ _)
                 | exact neverErr0_total (fun _ => ⟨_, _, rfl⟩))))

end LeanSVM.Compiler.Meaning
