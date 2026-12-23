import LeanSVM.Verify.OfferCallParts
import LeanSVM.Verify.OfferCallTable
import LeanSVM.Verify.PassedWalkRuns
import LeanSVM.Verify.DslPdaSeedTable

/-!
# Part B of the proof about `OfferCall`: the ask loop

`askBody` succeeds exactly when `askStep` does, and then the stack holds what `askStep` gives. `Needs` lists what
`Parts.B_body` does not say and part A has to supply.
-/
set_option autoImplicit false
namespace LeanSVM.Verify.OfferCall.Ask
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract LeanSVM.Verify.VerifiedHandler
  LeanSVM.Verify.DslLifecycle ConstructiveChainAuto
open LeanSVM.Verify.PassedWalk (Window Table checkPassed checkRefs)
open LeanSVM.Verify.OfferCall.OfferCall LeanSVM.Verify.OfferCall.Rep LeanSVM.Verify.OfferCall.Parts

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
    rcases apart o p with h' | h' <;> omega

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
  have := InMemory.word.read_local t s (run + UInt64.ofNat o) (by change _ + 8 < _; omega)
    (fun x lo hi => a.keep apart x (by omega) (by change _ < _ + 8 at hi; omega))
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

/-! ## What part A has to supply -/

structure Needs {n : Nat} {len : UInt64} {la lr lm ll : Nat} {α M P L A γ σ o ρ τ φ π μ κ : Type}
    [InMemory α] [InMemory σ] [InMemory γ] (h : OfferCall n len la lr lm ll α M P L A γ σ o ρ τ φ π μ κ)
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (C : Ctx n c ms sg ix pid) : Prop where
  rest : C.x.rest = trailingEntries c ms sg n
  ixHigh : STACK_MEM_HI.toNat ≤ C.ixPtr.toNat
  pidHigh : STACK_MEM_HI.toNat ≤ C.pidPtr.toNat
  pidSmall : C.pidPtr.toNat + 32 ≤ 2 ^ 64
  signer : h.reads.market.signer = false
  magic : h.reads.market.magic = none
  tag : ∀ off v, h.reads.market.tag = some (off, v) → off.toNat + 4 ≤ h.reads.market.minSize.toNat
  backRefs : ∀ r ∈ h.reads.backRefs, r.1.toNat + 32 ≤ h.reads.market.minSize.toNat
  taker : Shape h.reads.taker
  maker : Shape h.reads.maker
  takerHolds : OfferCall.Holds h.reads.taker (C.x.acct h.reads.taker.acc).data
  makerHolds : OfferCall.Holds h.reads.maker (C.x.acct h.reads.maker.acc).data

/-- Nothing in the accounts has been written, and the frame holds the pointers to the `backRefs` keys. -/
structure Clean {n : Nat} {len : UInt64} {la lr lm ll : Nat} {α M P L A γ σ o ρ τ φ π μ κ : Type}
    (h : OfferCall n len la lr lm ll α M P L A γ σ o ρ τ φ π μ κ)
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (C : Ctx n c ms sg ix pid) (s : SvmState) : Prop where
  clean : MemStackOr C.b.sPre s (fun _ => False)
  refs : ∀ j (lt : j < h.reads.backRefs.length),
    s.readU64 (C.run + UInt64.ofNat (64 + 8 * j)) =
      AccountView.keyPtr (C.b.slotPtr (C.decl h.reads.backRefs[j].2))

/-! ## The checks on one market -/

section
variable {n : Nat} {len : UInt64} {la lr lm ll : Nat} {α M P L A γ σ o ρ τ φ π μ κ : Type}
  [InMemory α] [InMemory σ] [InMemory γ]
  (h : OfferCall n len la lr lm ll α M P L A γ σ o ρ τ φ π μ κ)
  {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  (C : Ctx n c ms sg ix pid)

theorem refs_model (x : Query.Inputs (Fin n)) (e : TrailEntry) : ∀ refs : List (UInt64 × Fin n),
    (forIn refs PUnit.unit (fun r _ =>
      if (byteArrayReadPubkey e.acct.data r.1.toNat != x.key r.2) = true then
        (do let _ ← (.error Err.invalidAccountData : Except UInt64 PUnit); pure (ForInStep.yield PUnit.unit))
      else pure (ForInStep.yield PUnit.unit)) : Except UInt64 PUnit) =
      if ∀ r ∈ refs, byteArrayReadPubkey e.acct.data r.1.toNat = x.key r.2 then .ok PUnit.unit
      else .error Err.invalidAccountData
  | [] => by simp; rfl
  | r :: rest => by
    rw [List.forIn_cons]
    by_cases here : byteArrayReadPubkey e.acct.data r.1.toNat = x.key r.2
    · have no : (byteArrayReadPubkey e.acct.data r.1.toNat != x.key r.2) = false := by
        rw [bne, PassedWalk.key_beq, decide_eq_true here]
        rfl
      rw [no]
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, forall_eq_or_imp, here, true_and]
      exact refs_model x e rest
    · have yes : (byteArrayReadPubkey e.acct.data r.1.toNat != x.key r.2) = true := by
        rw [bne, PassedWalk.key_beq, decide_eq_false here]
        rfl
      rw [yes]
      simp only [↓reduceIte, List.mem_cons, forall_eq_or_imp, here, false_and]
      rfl

theorem admit_eq (x : Query.Inputs (Fin n)) (e : TrailEntry) (full : e.dup = false) :
    h.admit x e = match (h.reads.market.check (l := len.toNat) none).eval (x.extend e) with
      | .error c => .error c
      | .ok () => if ∀ r ∈ h.reads.backRefs, byteArrayReadPubkey e.acct.data r.1.toNat = x.key r.2 then .ok ()
          else .error Err.invalidAccountData := by
  unfold OfferCall.admit
  rw [full]
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases (h.reads.market.check (l := len.toNat) none).eval (x.extend e) with
  | error _ => rfl
  | ok u =>
    have m := refs_model x e h.reads.backRefs
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at m ⊢
    by_cases all : ∀ r ∈ h.reads.backRefs, byteArrayReadPubkey e.acct.data r.1.toNat = x.key r.2
    · simp only [if_pos all] at m ⊢
      rw [m]
    · simp only [if_neg all] at m ⊢
      rw [m]

theorem passed_matches (need : Needs h C) (owner : h.reads.market.owner = .program)
    (writable : h.reads.market.writable = true) {s : SvmState} {acc pidPtr : Ptr} {e : TrailEntry}
    (reads : ReadsAs s acc e) (pidIs : readPubkey s pidPtr = C.x.pid) (small : e.acct.data.size < 2 ^ 64) :
    Matches (checkPassed h.reads.market acc pidPtr s) ((h.reads.market.check (l := len.toNat) none).eval (C.x.extend e))
      (fun _ _ t => t = s ∧ h.reads.market.minSize.toNat ≤ e.acct.data.size) := by
  have tagFits : ∀ off v, h.reads.market.tag = some (off, v) → off.toNat + 4 ≤ h.reads.market.minSize.toNat := need.tag
  have back : ∀ post, checkPassed h.reads.market acc pidPtr s = .ok () post →
      post = s ∧ h.reads.market.Sat (C.x.extend e) none := by
    intro post run
    obtain ⟨same, lamports, w, own, least, exact_, tag⟩ :=
      PassedWalk.checkPassed_ok reads pidIs h.reads.market small tagFits run
    refine ⟨same, ?_⟩
    constructor
    · exact fun _ => w
    · intro f
      rw [need.signer] at f
      cases f
    · rw [owner]
      exact own
    · exact fun _ => least
    · intro off v f
      rw [need.magic] at f
      cases f
    · exact tag
    · exact fun _ => lamports
    · exact exact_
  cases ev : (h.reads.market.check (l := len.toNat) none).eval (C.x.extend e) with
  | ok u =>
    cases u
    have sat := (AccountSpec.check_eval_ok_iff none h.reads.market (C.x.extend e)).mp ev
    have least : h.reads.market.minSize ≤ UInt64.ofNat e.acct.data.size := by
      by_cases z : h.reads.market.minSize > 0
      · exact sat.minSize z
      · refine UInt64.le_iff_toNat_le.mpr (Nat.le_trans (Nat.le_of_not_lt ?_) (Nat.zero_le _))
        exact fun p => z (UInt64.lt_iff_toNat_lt.mpr p)
    have size : h.reads.market.minSize.toNat ≤ e.acct.data.size := sat.minSize_le
    refine ⟨(), s, PassedWalk.checkPassed_runs reads pidIs h.reads.market
      (sat.lamports (by rw [owner]; rfl)) (sat.writable writable) ?_ least sat.exactSize (fun off v f => ?_), rfl, size⟩
    · have own := sat.owner
      rw [owner] at own
      exact own
    · refine ⟨sat.tag off v f, ?_⟩
      have := tagFits off v f
      change off.toNat + 4 ≤ _
      rw [UInt64.toNat_ofNat_of_lt' small]
      omega
  | error code =>
    cases run : checkPassed h.reads.market acc pidPtr s with
    | ok u post =>
      cases u
      have := (AccountSpec.check_eval_ok_iff (l := len.toNat) none h.reads.market (C.x.extend e)).mpr (back post run).2
      rw [ev] at this
      cases this
    | err code' s' => exact ⟨code', s', rfl⟩

theorem refs_matches (slot : Fin n → Ptr) (x : Query.Inputs (Fin n)) {s : SvmState} {data run : Ptr}
    {e : TrailEntry} (refs : List (UInt64 × Fin n))
    (keys : ∀ (k : Nat) (lt : k < refs.length), s.readU64 (run + (64 + UInt64.ofNat (8 * k))) =
      AccountView.keyPtr (slot refs[k].2))
    (same : ∀ r ∈ refs, readPubkey s (data + r.1) = byteArrayReadPubkey e.acct.data r.1.toNat ∧
      readPubkey s (AccountView.keyPtr (slot r.2)) = x.key r.2) :
    Matches (checkRefs refs 64 data run s)
      (if ∀ r ∈ refs, byteArrayReadPubkey e.acct.data r.1.toNat = x.key r.2 then .ok ()
        else .error Err.invalidAccountData : Except UInt64 Unit)
      (fun _ _ t => t = s) := by
  split
  · rename_i all
    refine ⟨(), s, PassedWalk.checkRefs_runs slot refs 64 keys (fun r m => ?_), rfl⟩
    rw [(same r m).1, (same r m).2, all r m]
  · rename_i not
    cases done : checkRefs refs 64 data run s with
    | ok u post =>
      cases u
      obtain ⟨_, eq⟩ := PassedWalk.checkRefs_ok slot refs 64 keys done
      refine absurd (fun r m => ?_) not
      rw [← (same r m).1, ← (same r m).2]
      exact eq r m
    | err code s' => exact ⟨code, s', rfl⟩

/-! ## Where the passed account is -/

theorem slot_high (k : Nat) (le : k ≤ ms.length) :
    STACK_MEM_HI.toNat ≤ (C.b.slotPtr k).toNat ∧ (C.b.slotPtr k).toNat + 40 ≤ 2 ^ 64 := by
  have spec : k ≤ C.b.specs.length := by rw [TxSlotBundle.specs, txAccSpecs_length]; exact le
  have at_ : (C.b.slotPtr k).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat C.b.specs k :=
    C.b.validInput.accPtr_toNat spec
  have total := accOffsetNat_le_total spec
  have bound := C.b.validInput.noWrap
  change ACC_MEM_LO.toNat + 8 + totalAccsBytes C.b.specs + 8 + (UInt64.ofNat ix.size).toNat + 32 < 2 ^ 64 at bound
  have stack : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  omega

theorem key_at (k : Nat) (le : k ≤ ms.length) :
    STACK_MEM_HI.toNat ≤ (AccountView.keyPtr (C.b.slotPtr k)).toNat ∧
      (AccountView.keyPtr (C.b.slotPtr k)).toNat + 32 ≤ 2 ^ 64 := by
  have h := slot_high C k le
  have e : (AccountView.keyPtr (C.b.slotPtr k)).toNat = (C.b.slotPtr k).toNat + 8 := by
    change (C.b.slotPtr k + 8).toNat = _
    exact u64_add_toNat_noWrap (by change _ + 8 < _; omega)
  omega

/-! ## What the ask loop writes -/

/-- The offsets of the frame that a turn of the ask loop may write. -/
def Writable (h : OfferCall n len la lr lm ll α M P L A γ σ o ρ τ φ π μ κ) (o : Nat) : Prop :=
  (24 ≤ o ∧ o < 40) ∨ (48 ≤ o ∧ o < 64) ∨ (192 ≤ o ∧ o < 288) ∨ (384 + h.asks.headSize ≤ o ∧ o < zeroAt h)

theorem writable_within {o : Nat} (w : Writable h o) : o < stackSize h := by
  unfold Writable at w
  unfold stackSize zeroAt at *
  omega

/-- What writes to those offsets keep. -/
theorem carried {room : Nat} {base s t : SvmState} {a : Ask α σ} (need : Needs h C) (fits : Fits h room)
    (rep : AskRep h C room base s a) (cl : Clean h C s) {Q : Nat → Prop} (touch : Touch C.run Q s t)
    (inside : ∀ o, Q o → Writable h o) :
    Fixed h C room t ∧ Clean h C t ∧ Only h C base t ∧
      (∀ p (lt : p < C.x.rest.length), C.x.rest[p].dup = false →
        Rep.Holds C t (C.passed p lt) C.x.rest[p].acct.data) ∧
      Rep.Holds C t (C.decl h.reads.taker.acc) (C.x.acct h.reads.taker.acc).data ∧
      Rep.Holds C t (C.decl h.reads.maker.acc) (C.x.acct h.reads.maker.acc).data := by
  have on := rep.fixed.onStack
  have within : ∀ o, Q o → o < stackSize h := fun o q => writable_within h (inside o q)
  have on' : C.run.toNat + stackSize h ≤ STACK_MEM_HI.toNat := by omega
  have size : zeroAt h + lr ≤ stackSize h := by unfold stackSize; omega
  have z384 : 384 ≤ zeroAt h := by unfold zeroAt; omega
  have above : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → t.mem x = s.mem x :=
    touch.above within on'
  have few := fits.backRefs
  have word : ∀ o, o + 8 ≤ stackSize h → (∀ k, Writable h k → k < o ∨ o + 8 ≤ k) →
      t.readU64 (C.run + UInt64.ofNat o) = s.readU64 (C.run + UInt64.ofNat o) :=
    fun o le apart => word_kept touch (by omega) (fun k q => apart k (inside k q))
  have low : ∀ o, o + 8 ≤ 24 ∨ (40 ≤ o ∧ o + 8 ≤ 48) ∨ (64 ≤ o ∧ o + 8 ≤ 96) →
      t.readU64 (C.run + UInt64.ofNat o) = s.readU64 (C.run + UInt64.ofNat o) := by
    intro o ho
    refine word o (by omega) (fun k w => ?_)
    unfold Writable at w
    omega
  have held : ∀ (j : Fin ms.length) d, Rep.Holds C s j d → Rep.Holds C t j d := fun j d ⟨nd, w⟩ =>
    ⟨nd, window_kept touch within on' w (PassedWalk.data_bounds nd).1⟩
  have refWord : ∀ j (lt : j < h.reads.backRefs.length),
      t.readU64 (C.run + UInt64.ofNat (64 + 8 * j)) = s.readU64 (C.run + UInt64.ofNat (64 + 8 * j)) :=
    fun j lt => low _ (by omega)
  have declKey : ∀ i : Fin n, readPubkey t (AccountView.keyPtr (C.b.slotPtr (C.decl i))) =
      readPubkey s (AccountView.keyPtr (C.b.slotPtr (C.decl i))) := by
    intro i
    have k := key_at C (C.decl i).val (Nat.le_of_lt (C.decl i).isLt)
    exact key_kept touch within on' k.1 k.2
  refine ⟨?_, ?_, ?_, fun p lt nd => held _ _ (rep.markets p lt nd), held _ _ rep.taker, held _ _ rep.maker⟩
  · refine ⟨on, rep.fixed.passed, fun p lt => ?_, (low 0 (by omega)).trans rep.fixed.pidWord,
      (low 8 (by omega)).trans rep.fixed.answers, (low 16 (by omega)).trans rep.fixed.count,
      (low 40 (by omega)).trans rep.fixed.ixWord, fun j lt => ?_, ?_, ?_, ?_, rep.fixed.ixRoom⟩
    · have le : n + p ≤ ms.length := by have := C.enough; omega
      have k := key_at C (n + p) le
      rw [key_kept touch within on' k.1 k.2]
      exact rep.fixed.keys p lt
    · have before := rep.fixed.refs j lt
      rw [cl.refs j lt] at before
      rw [refWord j lt, cl.refs j lt, declKey]
      exact before
    · rw [bytes_kept touch (o := zeroAt h) (len := lr) (by omega)]
      · exact rep.fixed.zero
      · intro k q
        have w := inside k q
        unfold Writable at w
        omega
    · exact window_kept touch within on' rep.fixed.ix need.ixHigh
    · rw [key_kept touch within on' need.pidHigh need.pidSmall]
      exact rep.fixed.pid
  · refine ⟨fun x out => ?_, fun j lt => (refWord j lt).trans (cl.refs j lt)⟩
    rw [above x (Nat.le_of_not_lt fun below => out (.inl below))]
    exact cl.clean x out
  · refine ⟨?_, fun y high apart => (above y high).trans (rep.only.mem y high apart)⟩
    rw [touch.same, rep.only.same]

end

end LeanSVM.Verify.OfferCall.Ask
