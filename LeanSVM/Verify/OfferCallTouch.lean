import LeanSVM.Verify.OfferCallFrame
import LeanSVM.Verify.OfferCallTable
import LeanSVM.Verify.PassedWalkRuns
import LeanSVM.Verify.DslPdaSeedTable

/-!
# Writes to a part of the frame of an `OfferCall` (`lean-svm#188`)

`Touch`: only some bytes of the frame changed. What was read elsewhere is still read.
-/
set_option autoImplicit false
namespace LeanSVM.Verify.OfferCall.Ask
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract LeanSVM.Verify.VerifiedHandler
  LeanSVM.Verify.DslLifecycle ConstructiveChainAuto
open LeanSVM.Verify.PassedWalk (Window Table checkPassed checkRefs)
open LeanSVM.Verify.OfferCall.OfferCall LeanSVM.Verify.OfferCall.Rep

/-! ## Writes to a part of the frame -/

/-- `t` is `s` after writes to the bytes `run + o` with `P o`. -/
structure Touch (run : Ptr) (P : Nat → Prop) (s t : SvmState) : Prop where
  same : t = { s with mem := t.mem }
  mem : ∀ x : Ptr, (∀ o, P o → x.toNat ≠ run.toNat + o) → t.mem x = s.mem x

namespace Touch
variable {run : Ptr} {P Q : Nat → Prop} {s t u : SvmState}

theorem refl (s : SvmState) : Touch run P s s := ⟨rfl, fun _ _ => rfl⟩

theorem trans (a : Touch run P s t) (b : Touch run Q t u) : Touch run (fun o => P o ∨ Q o) s u := by
  refine ⟨?_, fun x h => ?_⟩
  · exact b.same.trans (by rw [a.same])
  · rw [b.mem x fun o q => h o (.inr q), a.mem x fun o p => h o (.inl p)]

theorem mono (a : Touch run P s t) (sub : ∀ o, P o → Q o) : Touch run Q s t :=
  ⟨a.same, fun x h => a.mem x fun o p => h o (sub o p)⟩

/-- Bytes of the frame that were not written. -/
theorem keep (a : Touch run P s t) {lo len : Nat} (apart : ∀ o, P o → o < lo ∨ lo + len ≤ o)
    (x : Ptr) (low : run.toNat + lo ≤ x.toNat) (high : x.toNat < run.toNat + lo + len) : t.mem x = s.mem x :=
  a.mem x fun o p h => by
    rcases apart o p with h' | h'
    all_goals omega

/-- Everything above the stack. -/
theorem above (a : Touch run P s t) {size : Nat} (within : ∀ o, P o → o < size)
    (on : run.toNat + size ≤ STACK_MEM_HI.toNat) (x : Ptr) (high : STACK_MEM_HI.toNat ≤ x.toNat) :
    t.mem x = s.mem x :=
  a.mem x fun o p h => by
    have := within o p
    omega

end Touch

theorem at_run {run : Ptr} {o : Nat} (small : run.toNat + o ≤ STACK_MEM_HI.toNat) :
    (run + UInt64.ofNat o).toNat = run.toNat + o := by
  have : STACK_MEM_HI.toNat < 2 ^ 63 := by decide
  exact u64_add_ofNat_toNat_noWrap (by omega)

theorem touch_word {run : Ptr} {o : Nat} (s : SvmState) (v : UInt64)
    (small : run.toNat + (o + 8) ≤ STACK_MEM_HI.toNat) :
    Touch run (fun k => o ≤ k ∧ k < o + 8) s (s.writeU64 (run + UInt64.ofNat o) v) := by
  refine ⟨rfl, fun x h => ?_⟩
  have at_ := at_run (run := run) (o := o) (by omega)
  have : STACK_MEM_HI.toNat < 2 ^ 63 := by decide
  have out := word_outside s (run + UInt64.ofNat o) x 8 0 (by omega) (by omega) v (by
    rintro ⟨lo, hi⟩
    exact h (x.toNat - run.toNat) ⟨by omega, by omega⟩ (by omega))
  rwa [show run + UInt64.ofNat o + UInt64.ofNat 0 = run + UInt64.ofNat o from UInt64.add_zero _] at out

theorem touch_value {β : Type} [InMemory β] {run : Ptr} {o : Nat} (s : SvmState) (v : β)
    (small : run.toNat + (o + InMemory.bytes β) ≤ STACK_MEM_HI.toNat) :
    Touch run (fun k => o ≤ k ∧ k < o + InMemory.bytes β) s (InMemory.write s (run + UInt64.ofNat o) v) := by
  refine ⟨InMemory.frame s _ v, fun x h => ?_⟩
  have at_ := at_run (run := run) (o := o) (by omega)
  have : STACK_MEM_HI.toNat < 2 ^ 63 := by decide
  refine InMemory.outside s _ v x (by omega) ?_
  rcases Nat.lt_or_ge x.toNat (run + UInt64.ofNat o).toNat with lo | lo
  · exact .inl lo
  · refine .inr (Nat.le_of_not_lt fun hi => ?_)
    exact h (x.toNat - run.toNat) ⟨by omega, by omega⟩ (by omega)

theorem writeWords_only (p : Ptr) : ∀ (fs : Contract.Words) (s : SvmState),
    Contract.writeWords p s fs = { s with mem := (Contract.writeWords p s fs).mem }
  | [], _ => rfl
  | f :: rest, s => by
    rw [Contract.writeWords]
    exact (writeWords_only p rest (s.writeU64 (p + f.1) f.2)).trans rfl

theorem touch_words {run : Ptr} {o size : Nat} (s : SvmState) (fs : Contract.Words)
    (fits : Contract.Fits size fs) (small : run.toNat + (o + size) ≤ STACK_MEM_HI.toNat) :
    Touch run (fun k => o ≤ k ∧ k < o + size) s (Contract.writeWords (run + UInt64.ofNat o) s fs) := by
  refine ⟨writeWords_only _ _ _, fun x h => ?_⟩
  have at_ := at_run (run := run) (o := o) (by omega)
  have : STACK_MEM_HI.toNat < 2 ^ 63 := by decide
  refine DslCreateRecord.writeWords_outside (n := size) (by omega) ?_ fs s fits
  rintro ⟨lo, hi⟩
  exact h (x.toNat - run.toNat) ⟨by omega, by omega⟩ (by omega)

/-! ### Reading what was not written -/

section
variable {run : Ptr} {P : Nat → Prop} {s t : SvmState}

theorem word_kept (a : Touch run P s t) {o : Nat} (small : run.toNat + (o + 8) ≤ STACK_MEM_HI.toNat)
    (apart : ∀ k, P k → k < o ∨ o + 8 ≤ k) :
    t.readU64 (run + UInt64.ofNat o) = s.readU64 (run + UInt64.ofNat o) := by
  have at_ := at_run (run := run) (o := o) (by omega)
  have : STACK_MEM_HI.toNat < 2 ^ 63 := by decide
  have z : run + UInt64.ofNat o + 0 = run + UInt64.ofNat o := UInt64.add_zero _
  have := InMemory.word.read_local t s (run + UInt64.ofNat o) (by
      change _ + 8 < _
      omega)
    (fun x lo hi => a.keep apart x (by omega) (by
        change _ < _ + 8 at hi
        omega))
  change t.readU64 (run + UInt64.ofNat o + 0) = s.readU64 (run + UInt64.ofNat o + 0) at this
  rwa [z] at this

theorem value_kept {β : Type} [InMemory β] (a : Touch run P s t) {o : Nat}
    (small : run.toNat + (o + InMemory.bytes β) ≤ STACK_MEM_HI.toNat)
    (apart : ∀ k, P k → k < o ∨ o + InMemory.bytes β ≤ k) :
    (InMemory.read t (run + UInt64.ofNat o) : β) = InMemory.read s (run + UInt64.ofNat o) := by
  have at_ := at_run (run := run) (o := o) (by omega)
  have : STACK_MEM_HI.toNat < 2 ^ 63 := by decide
  exact InMemory.read_local t s _ (by omega) (fun x lo hi => a.keep apart x (by omega) (by omega))

theorem bytes_kept (a : Touch run P s t) {o len : Nat} (small : run.toNat + (o + len) ≤ STACK_MEM_HI.toNat)
    (apart : ∀ k, P k → k < o ∨ o + len ≤ k) :
    readByteArray t (run + UInt64.ofNat o) len = readByteArray s (run + UInt64.ofNat o) len := by
  have at_ := at_run (run := run) (o := o) (by omega)
  have : STACK_MEM_HI.toNat < 2 ^ 63 := by decide
  refine byteArray_ext_of_read_eq (by simp only [readByteArray_size]) fun i lt => ?_
  rw [readByteArray_size] at lt
  rw [byteArrayRead_readByteArray _ _ _ _ lt, byteArrayRead_readByteArray _ _ _ _ lt]
  have here : (run + UInt64.ofNat o + UInt64.ofNat i).toNat = run.toNat + o + i := by
    rw [u64_add_ofNat_toNat_noWrap (by omega), at_]
  exact a.keep apart _ (by omega) (by omega)

theorem window_kept (a : Touch run P s t) {size : Nat} (within : ∀ o, P o → o < size)
    (on : run.toNat + size ≤ STACK_MEM_HI.toNat) {p : Ptr} {d : ByteArray} (w : Window s p d)
    (high : STACK_MEM_HI.toNat ≤ p.toNat) : Window t p d := by
  refine ⟨w.fit, ?_⟩
  have e : readByteArray t p d.size = readByteArray s p d.size := by
    refine byteArray_ext_of_read_eq (by simp only [readByteArray_size]) fun i lt => ?_
    rw [readByteArray_size] at lt
    rw [byteArrayRead_readByteArray _ _ _ _ lt, byteArrayRead_readByteArray _ _ _ _ lt]
    refine a.above within on _ ?_
    have := w.fit
    rw [u64_add_ofNat_toNat_noWrap (by omega)]
    omega
  exact e.trans w.held

theorem key_kept (a : Touch run P s t) {size : Nat} (within : ∀ o, P o → o < size)
    (on : run.toNat + size ≤ STACK_MEM_HI.toNat) {p : Ptr} (high : STACK_MEM_HI.toNat ≤ p.toNat)
    (small : p.toNat + 32 ≤ 2 ^ 64) : readPubkey t p = readPubkey s p :=
  DslPdaExt.readPubkey_congr small fun x lo _ => a.above within on x (by omega)

end

/-! ## Succeeding and failing together, one step at a time -/

theorem step_ok {β γ' δ : Type} {x : SolanaM β} {f : β → SolanaM γ'} {s s' : SvmState} {v : β}
    {m : Except UInt64 δ} {R : δ → γ' → SvmState → Prop} (run : x s = .ok v s') (rest : Matches (f v s') m R) :
    Matches ((x >>= f) s) m R := by
  rw [show (x >>= f) s = f v s' from CheckedDispatch.bind_ok run]
  exact rest

theorem step_err {β γ' δ : Type} {x : SolanaM β} {f : β → SolanaM γ'} {s s' : SvmState} {code e : UInt64}
    {R : δ → γ' → SvmState → Prop} (run : x s = .err code s') : Matches ((x >>= f) s) (.error e : Except _ δ) R :=
  ⟨code, s', by simp only [Bind.bind, SolanaM.bind, run]⟩

theorem step_require {γ' δ : Type} {cond : Bool} {code : UInt64} {f : Unit → SolanaM γ'} {s : SvmState}
    {m : Except UInt64 δ} {R : δ → γ' → SvmState → Prop} (yes : cond = true → Matches (f () s) m R)
    (no : cond = false → ∃ e, m = .error e) : Matches ((SolanaM.require cond code >>= f) s) m R := by
  cases cond with
  | true => exact step_ok (TxForward.fwd_require true _ s rfl).run (yes rfl)
  | false =>
    obtain ⟨e, rfl⟩ := no rfl
    exact step_err rfl

end LeanSVM.Verify.OfferCall.Ask
