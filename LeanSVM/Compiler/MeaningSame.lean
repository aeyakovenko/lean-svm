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
    (ha : c → a = b) (hb : ¬c → a' = b') : (if c then a else a') = if d then b else b' := by
  by_cases hc : c
  · rw [ite_eq_left hc, ite_eq_left (h.mp hc), ha hc]
  · rw [ite_eq_right hc, ite_eq_right (fun hd => hc (h.mpr hd)), hb hc]

theorem ite_swap {α : Type} {c d : Prop} [Decidable c] [Decidable d] {a a' b b' : α} (h : c ↔ ¬d)
    (ha : c → a = b') (hb : ¬c → a' = b) : (if c then a else a') = if d then b else b' := by
  by_cases hc : c
  · rw [ite_eq_left hc, ite_eq_right (h.mp hc), ha hc]
  · rw [ite_eq_right hc, ite_eq_left (Classical.byContradiction fun hd => hc (h.mpr hd)), hb hc]

/-! `&&`, `||`, `==` and `xor` on `Bool` compile to matches on their operands; `!` swaps the arms. -/

theorem ite_band {α : Type} (a b : Bool) (x y : α) :
    (if (a && b) = true then x else y) = if a = true then (if b = true then x else y) else y := by
  cases a <;> rfl

theorem ite_bor {α : Type} (a b : Bool) (x y : α) :
    (if (a || b) = true then x else y) = if a = true then x else (if b = true then x else y) := by
  cases a <;> rfl

/-- The second operand is matched first. -/
theorem ite_beq {α : Type} (a b : Bool) (x y : α) :
    (if (a == b) = true then x else y)
      = if b = true then (if a = true then x else y) else (if a = true then y else x) := by
  cases a <;> cases b <;> rfl

theorem ite_bxor {α : Type} (a b : Bool) (x y : α) :
    (if (Bool.xor a b) = true then x else y)
      = if b = true then (if a = true then y else x) else (if a = true then x else y) := by
  cases a <;> cases b <;> rfl

/-- Unfolds those of the listed definitions that the goal applies, once: not what their bodies
apply. A function is read back as one block after another, and unfolding them all builds a term as
deep as the function is long, past Lean's recursion depth. -/
syntax (name := svmOpen) "svm_open" "[" ident,* "]" : tactic

open Lean Elab Tactic Meta in
@[tactic svmOpen] def evalSvmOpen : Tactic := fun stx => do
  let `(tactic| svm_open [$ds,*]) := stx | throwUnsupportedSyntax
  let names ← ds.getElems.mapM fun d => realizeGlobalConstNoOverloadWithInfo d
  let names := names.foldl (fun (s : NameSet) n => s.insert n) {}
  liftMetaTactic fun goal => do
    let target ← instantiateMVars (← goal.getType)
    let opened ← Core.transform target (pre := fun e => do
      let .const n levels := e.getAppFn | return .continue
      unless names.contains n do return .continue
      let value ← instantiateValueLevelParams (← getConstInfo n) levels
      return .done (value.beta e.getAppArgs))
    if opened == target then throwError "nothing to open"
    return [← goal.replaceTargetDefEq opened]

syntax "svm_same" "[" ident,* "]" (&"blocks" "[" ident,* "]" (&"calls" "[" ident,* "]")?)? : tactic
macro_rules
  | `(tactic| svm_same [$ds,*] $[blocks [$bs,*] $[calls [$cs,*]]?]?) => do
    let openBlocks ← match bs with
      | some bs => `(tactic| svm_open [$bs,*])
      | none => `(tactic| fail "no blocks")
    -- An opened block shows calls of functions, which are rewritten to their source.
    let toSource ← match cs.join with
      | some cs => `(tactic| try simp only [$[$cs:ident],*])
      | none => `(tactic| skip)
    `(tactic| (try delta $(ds.getElems)*
               try simp only [LeanSVM.Verify.DslEvent.verifiedBody, SolanaM.require, Input.numAccounts,
                 Input.firstAccount, AccountView.requireNonDup, AccountView.isWritable, AccountView.ownerPtr,
                 AccountView.lamports, AccountView.dataLen, AccountView.dataPtr, loadU64, storeU64, log64, setReturnData, getClock,
                 ABI.accDataOffset, ABI.accIsWritableOffset, ABI.accOwnerOffset, ABI.accLamportsOffset,
                 ABI.accDataLenOffset, UInt64.add_zero, src_bind_assoc, src_pure_bind, src_pure_bind',
                 src_fail_bind, src_ite_bind, dite_eq_ite,
                 ite_band, ite_bor, ite_beq, ite_bxor]
               repeat (any_goals (first
                 | with_reducible rfl
                 | ($openBlocks:tactic
                    try simp only [SolanaM.require, loadU64, storeU64, log64, setReturnData, getClock,
                      UInt64.add_zero, src_bind_assoc, src_pure_bind, src_pure_bind', src_fail_bind,
                      src_ite_bind, dite_eq_ite, ite_band, ite_bor, ite_beq, ite_bxor]
                    $toSource:tactic)
                 | refine bind_same _ fun _ => ?_
                 | (refine ite_swap ?c (fun _ => ?_) (fun _ => ?_); case c => (simp [ABI.nonDupMarker]; done))
                 -- A condition that was matched before and passed through a join.
                 | rw [ite_eq_left (by assumption)]
                 | rw [ite_eq_right (by assumption)]
                 | (refine ite_same ?c (fun _ => ?_) (fun _ => ?_); case c => (simp [ABI.nonDupMarker]; done))
                 | split
                 | rfl
                 | simp only [UInt64.add_zero, UInt64.zero_add]
                 -- A `Bool` that the source writes with `==` and `&&`.
                 | (rw [Bool.eq_iff_iff]; simp_all; done)
                 -- A branch that the conditions already matched rule out.
                 | (exfalso; (try simp only [decide_eq_true_eq, beq_iff_eq] at *); first | contradiction | (simp_all; done))))))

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

theorem neverErr0_sysSetReturnData (p len : UInt64) : NeverErr0 (sysSetReturnData p len) := by
  intro s e s' h
  unfold sysSetReturnData at h
  split at h
  · cases h
    decide
  · cases h

theorem neverErr0_sysGetClock (p : UInt64) : NeverErr0 (sysGetClock p) := by
  intro s e s' h
  unfold sysGetClock at h
  split at h
  · cases h
  split at h
  · cases h
    decide
  · cases h

/-- `ite` with its condition in the context of each arm, where a recursive call needs it. -/
theorem neverErr0_ite {α : Type} {c : Prop} [Decidable c] {m n : SolanaM α}
    (hm : c → NeverErr0 m) (hn : ¬c → NeverErr0 n) : NeverErr0 (if c then m else n) := by
  split
  · exact hm ‹_›
  · exact hn ‹_›

/-- One step into a generated function. -/
syntax "svm_code_step" : tactic
macro_rules
  | `(tactic| svm_code_step) =>
    `(tactic| first
                 | refine NeverErr0.bindM ?_ (fun _ => ?_)
                 | refine neverErr0_ite (fun _ => ?_) (fun _ => ?_)
                 | exact NeverErr0.fail (by decide)
                 | exact neverErr0_total (next_total _)
                 | exact neverErr0_total (skip_total _ _)
                 | exact neverErr0_total (pubkeyEq_total _ _)
                 | exact neverErr0_total (fun _ => ⟨_, _, rfl⟩)
                 | exact neverErr0_sysSetReturnData _ _
                 | exact neverErr0_sysGetClock _)

/-- The argument of a recursive call is below that of the function. -/
syntax "svm_down" : tactic
macro_rules
  | `(tactic| svm_down) =>
    `(tactic| first
                 | exact down_lt (by assumption)
                 | exact up_lt (by assumption)
                 | exact up_lt (UInt64.not_le.mp (by assumption))
                 | exact half_lt (by assumption))

/-! ## The generated function of code that cannot fail -/

def Total {α : Type} (m : SolanaM α) : Prop := ∀ s, ∃ a s', m s = .ok a s'

theorem total_bindM {α β : Type} {m : SolanaM α} {f : α → SolanaM β} (hm : Total m) (hf : ∀ a, Total (f a)) :
    Total (m >>= f) := fun s => by
  obtain ⟨a, t, ha⟩ := hm s
  obtain ⟨b, u, hb⟩ := hf a t
  refine ⟨b, u, ?_⟩
  change SolanaM.bind m f s = _
  unfold SolanaM.bind
  rw [ha]
  exact hb

theorem total_ite {α : Type} {c : Prop} [Decidable c] {m n : SolanaM α} (hm : c → Total m) (hn : ¬c → Total n) :
    Total (if c then m else n) := by
  split
  · exact hm ‹_›
  · exact hn ‹_›

/-- One step into a generated function. -/
syntax "svm_total_step" : tactic
macro_rules
  | `(tactic| svm_total_step) =>
    `(tactic| first
                 | refine total_bindM ?_ (fun _ => ?_)
                 | refine total_ite (fun _ => ?_) (fun _ => ?_)
                 | exact next_total _
                 | exact skip_total _ _
                 | exact pubkeyEq_total _ _
                 | exact fun _ => ⟨_, _, rfl⟩)

end LeanSVM.Compiler.Meaning
