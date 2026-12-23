import LeanSVM.Verify.OfferCallFrame
import LeanSVM.Verify.OfferCallTable
import LeanSVM.Verify.PassedWalkRuns
import LeanSVM.Verify.DslPdaSeedTable

/-!
# Part B of the proof about `OfferCall`: the ask loop

`askBody` succeeds exactly when `askStep` does, and then the stack holds what `askStep` gives. `Needs` lists what
the set-up has to supply besides `AskRep`.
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
  takerHolds : OfferCall.Inside h.reads.taker (C.x.acct h.reads.taker.acc).data
  makerHolds : OfferCall.Inside h.reads.maker (C.x.acct h.reads.maker.acc).data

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

omit [InMemory α] [InMemory σ] [InMemory γ] in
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
    · simp only [ite_eq_left all] at m ⊢
      rw [m]
    · simp only [ite_eq_right all] at m ⊢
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

/-- Passed account `p` as `x` says, in every state that has the accounts as they were. -/
theorem passed_reads (need : Needs h C) {t : SvmState} (cl : Clean h C t) {p : Nat} (lt : p < C.x.rest.length) :
    (∀ err, AccountView.requireNonDup (C.b.slotPtr (n + p)) err t =
      if C.x.rest[p].dup then .err err t else .ok () t) ∧
      (C.x.rest[p].dup = false → ReadsAs t (C.b.slotPtr (n + p)) C.x.rest[p]) := by
  have inMs : n + p < ms.length := by have := C.enough; omega
  have entry : C.x.rest[p] = trailingEntry c ms sg ⟨n + p, inMs⟩ := by simp [need.rest, trailingEntries]
  have split : trailingEntries c ms sg (n + p) = C.x.rest[p] :: trailingEntries c ms sg (n + p + 1) := by
    rw [entry]
    unfold trailingEntries
    rw [List.drop_eq_getElem_cons (by simpa using inMs), List.map_cons, List.getElem_finRange]
    rfl
  have walk := (decodeTrailing (l := 0) C.b (fun z : Empty => z.elim) (fun z => z.elim) cl.clean (Nat.zero_le _)
    (n + p) (Nat.le_of_lt inMs)).restWalk
  change Walks t (C.b.slotPtr (n + p)) (trailingEntries c ms sg (n + p)) at walk
  rw [split] at walk
  exact ⟨walk.1, walk.2.1⟩

/-! ## What the ask loop writes -/

/-- The offsets of the frame that a turn of the ask loop may write. -/
def Writable (h : OfferCall n len la lr lm ll α M P L A γ σ o ρ τ φ π μ κ) (o : Nat) : Prop :=
  (24 ≤ o ∧ o < 40) ∨ (48 ≤ o ∧ o < 64) ∨ (192 ≤ o ∧ o < 288) ∨ (384 + h.asks.headSize ≤ o ∧ o < zeroAt h)

omit [InMemory α] [InMemory σ] [InMemory γ] in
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
  have clean : Clean h C t := by
    refine ⟨fun x out => ?_, fun j lt => (refWord j lt).trans (cl.refs j lt)⟩
    rw [above x (Nat.le_of_not_lt fun below => out (.inl below))]
    exact cl.clean x out
  refine ⟨?_, clean, ?_, fun p lt nd => held _ _ (rep.markets p lt nd), held _ _ rep.taker, held _ _ rep.maker⟩
  · refine ⟨on, rep.fixed.passed, fun p lt nd => ?_, fun p lt => (passed_reads h C need clean lt).1,
      fun p lt => nextCursor_slot C.b clean.clean (by have := C.enough; omega),
      (low 0 (by omega)).trans rep.fixed.pidWord,
      (low 8 (by omega)).trans rep.fixed.answers, (low 16 (by omega)).trans rep.fixed.count,
      (low 40 (by omega)).trans rep.fixed.ixWord, fun j lt => (refWord j lt).trans (cl.refs j lt),
      fun i => (declKey i).trans (rep.fixed.declKeys i), ?_, rep.fixed.static, ?_, ?_, rep.fixed.ixRoom⟩
    · have le : n + p ≤ ms.length := by have := C.enough; omega
      have k := key_at C (n + p) le
      rw [key_kept touch within on' k.1 k.2]
      exact rep.fixed.keys p lt nd
    · rw [bytes_kept touch (o := zeroAt h) (len := lr) (by omega)]
      · exact rep.fixed.zero
      · intro k q
        have w := inside k q
        unfold Writable at w
        omega
    · exact window_kept touch within on' rep.fixed.ix need.ixHigh
    · rw [key_kept touch within on' need.pidHigh need.pidSmall]
      exact rep.fixed.pid
  · refine ⟨?_, fun y high apart => (above y high).trans (rep.only.mem y high apart)⟩
    rw [touch.same, rep.only.same]

/-! ## One turn of the loop -/

/-- What `findAt` returns for the model's `found`. -/
def slotOr (found : Option Nat) (count : UInt64) : UInt64 :=
  match found with
  | some j => UInt64.ofNat j
  | Option.none => count

/-- 1 if there is a record. -/
def one (found : Option Nat) : Nat :=
  match found with
  | some _ => 1
  | Option.none => 0

omit [InMemory α] [InMemory σ] [InMemory γ] in
/-- A position as it lies in memory: a record of the table, or the zero record of the frame. -/
theorem position_window {s : SvmState} {t : Table n} {head none : Ptr} {T : ByteArray} (w : Window s head T)
    (holds : OfferCall.Inside t T) (hl : lr = t.size.toNat) (zero : readByteArray s none lr = zeros lr)
    (fit : none.toNat + lr < 2 ^ 64) {found : Option Nat} (lt : ∀ j, found = some j → j < t.count.toNat) :
    h.reads.position.run (if slotOr found t.count < t.count then head + t.first + slotOr found t.count * t.size
      else none) s = .ok (h.positionAt t T found) s := by
  have size : (zeros lr).size = lr := Array.size_replicate ..
  cases found with
  | none =>
    have e : (if slotOr Option.none t.count < t.count then head + t.first + slotOr Option.none t.count * t.size
        else none) = none := by
      have no : ¬ t.count < t.count := fun x => by have := UInt64.lt_iff_toNat_lt.mp x; omega
      exact ite_eq_right no
    rw [e]
    have window : Window s none (zeros t.size.toNat) := by
      rw [← hl]
      exact ⟨by rw [size]; exact fit, by rw [size]; exact zero⟩
    exact PassedWalk.View.run_window h.reads.position window (by rw [← hl, size]; exact Nat.le_refl _)
  | some j =>
    have l := lt j rfl
    have val : (UInt64.ofNat j).toNat = j := UInt64.toNat_ofNat_of_lt' (Nat.lt_trans l t.count.toNat_lt)
    have less : UInt64.ofNat j < t.count := UInt64.lt_iff_toNat_lt.mpr (by omega)
    have e : (if slotOr (some j) t.count < t.count then head + t.first + slotOr (some j) t.count * t.size
        else none) = head + UInt64.ofNat (recAt t j) := by
      change (if UInt64.ofNat j < t.count then head + t.first + UInt64.ofNat j * t.size else none) = _
      rw [ite_eq_left less, record_ptr, val]
    rw [e]
    have inside := rec_le holds l
    have window := w.sub (recAt t j) t.size.toNat inside
    refine PassedWalk.View.run_window h.reads.position window (Nat.le_of_eq ?_)
    change lr = (T.extract (recAt t j) (recAt t j + t.size.toNat)).size
    rw [ByteArray.size_extract]
    omega

theorem found_count {found : Option Nat} {count : UInt64} (lt : ∀ j, found = some j → j < count.toNat) :
    pick (slotOr found count) count 1 0 = UInt64.ofNat (one found) := by
  cases found with
  | none =>
    have no : ¬ count < count := fun x => by have := UInt64.lt_iff_toNat_lt.mp x; omega
    change (if count < count then (1 : UInt64) else 0) = 0
    rw [ite_eq_right no]
  | some j =>
    have l := lt j rfl
    have val : (UInt64.ofNat j).toNat = j := UInt64.toNat_ofNat_of_lt' (Nat.lt_trans l count.toNat_lt)
    have less : UInt64.ofNat j < count := UInt64.lt_iff_toNat_lt.mpr (by omega)
    change (if UInt64.ofNat j < count then (1 : UInt64) else 0) = 1
    rw [ite_eq_left less]

omit [InMemory α] [InMemory σ] [InMemory γ] in
/-- `askStep` in the order of the compiled checks. -/
theorem askStep_eq (a : Ask α σ) (e : TrailEntry) (i : Nat) (full : e.dup = false) :
    askStep h C a (e, i) =
      (h.reads.market.check (l := len.toNat) none).eval (C.x.extend e) >>= fun _ =>
      (if ∀ r ∈ h.reads.backRefs, byteArrayReadPubkey e.acct.data r.1.toNat = C.x.key r.2 then .ok ()
        else .error Err.invalidAccountData) >>= fun _ =>
      if !(Decidable.decide (a.lastId.toNat < (h.idOf e).toNat)) then .error h.reads.err else
        h.askOne C.x a.asked (e, i) >>= fun asked =>
        if maxOffers < asked.offers.length then .error h.reads.err else
          .ok ⟨asked, h.idOf e,
            a.foundT + (match h.find h.reads.taker (C.x.acct h.reads.taker.acc).data (h.idOf e) e.key with
              | .ok (some _) => 1 | _ => 0),
            a.foundM + (match h.find h.reads.maker (C.x.acct h.reads.maker.acc).data (h.idOf e) e.key with
              | .ok (some _) => 1 | _ => 0)⟩ := by
  unfold askStep
  rw [admit_eq h C.x e full]
  cases (h.reads.market.check (l := len.toNat) none).eval (C.x.extend e) with
  | error _ => rfl
  | ok u =>
    by_cases all : ∀ r ∈ h.reads.backRefs, byteArrayReadPubkey e.acct.data r.1.toNat = C.x.key r.2
    · simp only [ite_eq_left all]
      cases Decidable.decide (a.lastId.toNat < (h.idOf e).toNat) <;> rfl
    · simp only [ite_eq_right all]
      rfl

omit [InMemory α] [InMemory σ] [InMemory γ] in
theorem askStep_dup (a : Ask α σ) (e : TrailEntry) (i : Nat) (dup : e.dup = true) :
    askStep h C a (e, i) = .error h.reads.market.errWritable := by
  unfold askStep OfferCall.admit
  simp only [dup, ↓reduceIte]
  rfl

theorem body (need : Needs h C) (room i : Nat) (base s : SvmState) (a : Ask α σ) (lt : i < C.x.rest.length)
    (fits : Fits h room) (rep : AskRep h C room base s a) (cl : Clean h C s) :
    Matches (askBody h (C.b.slotPtr (n + i)) (C.table h.reads.taker) (C.table h.reads.maker) C.run
        (UInt64.ofNat i) s) (askStep h C a (C.x.rest[i], i))
      fun a' _ s' => AskRep h C room base s' a' ∧ Clean h C s' := by
  generalize he : C.x.rest[i] = e
  have inMs : n + i < ms.length := by have := C.enough; omega
  have here := passed_reads h C need cl lt
  rw [he] at here
  obtain ⟨marker, readsOf⟩ := here
  unfold askBody
  dsimp only
  cases full : e.dup with
  | true =>
    rw [askStep_dup h C a e i full]
    refine step_err (code := h.reads.err) (s' := s) ?_
    rw [marker, full]
    rfl
  | false =>
  have reads := readsOf full
  refine step_ok (v := ()) (s' := s) (by rw [marker, full]; rfl) ?_
  have pidWord : loadU64 C.run 0 s = .ok C.pidPtr s := by
    rw [← rep.fixed.pidWord]
    rfl
  refine step_ok pidWord ?_
  have passedAt := (rep.fixed.passed i lt).2
  rw [he] at passedAt
  obtain ⟨-, acctIs⟩ := passedAt full
  have marketHeld := rep.markets i lt (by rw [he]; exact full)
  rw [he] at marketHeld
  obtain ⟨passedFull, dataW⟩ := marketHeld
  have small : e.acct.data.size < 2 ^ 64 := by
    have := dataW.fit
    omega
  have market := fits.market
  rw [askStep_eq h C a e i full]
  refine Matches.bind (passed_matches h C need market.2.1 market.1 reads rep.fixed.pid small) ?_
  rintro _ _ t - ⟨same, least⟩
  rw [same]
  clear same t
  have few := fits.backRefs
  have refSlot : ∀ (k : Nat) (lt : k < h.reads.backRefs.length),
      s.readU64 (C.run + (64 + UInt64.ofNat (8 * k))) =
        AccountView.keyPtr (C.b.slotPtr (C.decl h.reads.backRefs[k].2)) := by
    intro k lt
    have := cl.refs k lt
    rwa [UInt64.ofNat_add, show UInt64.ofNat 64 = 64 from rfl] at this
  refine Matches.bind (refs_matches (fun j => C.b.slotPtr (C.decl j)) C.x (e := e) h.reads.backRefs refSlot
    (fun r mem => ?_)) ?_
  · have off := need.backRefs r mem
    refine ⟨reads.field r.1 ?_, ?_⟩
    · change r.1.toNat + 32 ≤ _
      rw [UInt64.toNat_ofNat_of_lt' small]
      omega
    · obtain ⟨k, klt, rfl⟩ := List.getElem_of_mem mem
      have := Fixed.refs h C rep.fixed k klt
      rwa [cl.refs k klt] at this
  rintro _ _ t - same
  rw [same]
  clear same t
  have idFits : h.reads.taker.accId.toNat + 8 ≤ e.acct.data.size := by
    have := market.2.2.2
    omega
  have idLoad : loadU64 (AccountView.dataPtr (C.b.slotPtr (n + i))) h.reads.taker.accId s =
      .ok (h.idOf e) s := by
    refine reads.word _ ?_
    change _ + 8 ≤ _
    rw [UInt64.toNat_ofNat_of_lt' small]
    exact idFits
  refine step_ok idLoad ?_
  have lastLoad : loadU64 C.run 24 s = .ok a.lastId s := by
    rw [← rep.lastId]
    rfl
  refine step_ok lastLoad (step_require (fun more => ?_) (fun not => ?_))
  case refine_2 =>
    have : ¬ a.lastId.toNat < (h.idOf e).toNat := fun x =>
      of_decide_eq_false not (UInt64.lt_iff_toNat_lt.mpr x)
    rw [decide_eq_false this]
    exact ⟨_, rfl⟩
  have moreNat : a.lastId.toNat < (h.idOf e).toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true more)
  simp only [decide_eq_true moreNat, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have on := rep.fixed.onStack
  have z384 : 384 ≤ zeroAt h := by unfold zeroAt; omega
  have size : zeroAt h + lr ≤ stackSize h := by unfold stackSize; omega
  have stack := fits.stack
  have runSmall : ∀ o, o ≤ stackSize h → C.run.toNat + o ≤ STACK_MEM_HI.toNat := fun o le => by omega
  -- the id
  obtain ⟨s1, hs1⟩ : ∃ t, t = s.writeU64 (C.run + UInt64.ofNat 24) (h.idOf e) := ⟨_, rfl⟩
  have store1 : storeU64 C.run 24 (h.idOf e) s = .ok () s1 := by rw [hs1]; rfl
  refine step_ok store1 ?_
  have t1 : Touch C.run (fun k => 24 ≤ k ∧ k < 32) s s1 := hs1 ▸ touch_word s _ (runSmall _ (by omega))
  have w1 : ∀ o, (fun k => 24 ≤ k ∧ k < 32) o → Writable h o := fun o q => .inl ⟨q.1, by omega⟩
  have at1 := carried h C need fits rep cl t1 w1
  -- the two records
  have keyHere := key_at C (n + i) (Nat.le_of_lt inMs)
  have find1 : ∀ (t : SvmState), Touch C.run (Writable h) s t →
      readPubkey t (AccountView.keyPtr (C.b.slotPtr (n + i))) = e.key := fun t touch => by
    rw [key_kept touch (fun o w => writable_within h w) (runSmall _ (Nat.le_refl _)) keyHere.1 keyHere.2]
    exact reads.key
  have touch1 := t1.mono w1
  have findT := findAt_run (h := h) (at1.2.2.2.2.1.2) need.takerHolds need.taker (h.idOf e)
    (acc := C.b.slotPtr (n + i)) (find1 s1 touch1)
  cases ft : h.find h.reads.taker (C.x.acct h.reads.taker.acc).data (h.idOf e) e.key with
  | error code =>
    rw [ft] at findT
    have no : h.askOne C.x a.asked (e, i) = .error code := by
      unfold OfferCall.askOne
      dsimp only
      rw [ft]
      rfl
    rw [no]
    exact step_err (code := code) (s' := s1) findT
  | ok jt =>
  rw [ft] at findT
  have jtLt : ∀ j, jt = some j → j < h.reads.taker.count.toNat := fun j q => find_lt h (q ▸ ft)
  have findT' : findAt h h.reads.taker (C.table h.reads.taker) (h.idOf e) (C.b.slotPtr (n + i)) s1 =
      .ok (slotOr jt h.reads.taker.count) s1 := by
    refine findT.trans ?_
    cases jt <;> rfl
  refine step_ok findT' ?_
  have findM := findAt_run (h := h) (at1.2.2.2.2.2.2) need.makerHolds need.maker (h.idOf e)
    (acc := C.b.slotPtr (n + i)) (find1 s1 touch1)
  cases fm : h.find h.reads.maker (C.x.acct h.reads.maker.acc).data (h.idOf e) e.key with
  | error code =>
    rw [fm] at findM
    have no : h.askOne C.x a.asked (e, i) = .error code := by
      unfold OfferCall.askOne
      dsimp only
      rw [ft, fm]
      rfl
    rw [no]
    exact step_err (code := code) (s' := s1) findM
  | ok jm =>
  rw [fm] at findM
  have jmLt : ∀ j, jm = some j → j < h.reads.maker.count.toNat := fun j q => find_lt h (q ▸ fm)
  have findM' : findAt h h.reads.maker (C.table h.reads.maker) (h.idOf e) (C.b.slotPtr (n + i)) s1 =
      .ok (slotOr jm h.reads.maker.count) s1 := by
    refine findM.trans ?_
    cases jm <;> rfl
  refine step_ok findM' ?_
  -- the two counts
  obtain ⟨cT, hcT⟩ : ∃ x, x = one jt := ⟨_, rfl⟩
  obtain ⟨cM, hcM⟩ : ∃ x, x = one jm := ⟨_, rfl⟩
  have pickT : pick (slotOr jt h.reads.taker.count) h.reads.taker.count 1 0 = UInt64.ofNat cT := hcT ▸ found_count jtLt
  have pickM : pick (slotOr jm h.reads.maker.count) h.reads.maker.count 1 0 = UInt64.ofNat cM := hcM ▸ found_count jmLt
  have foundTLoad : loadU64 C.run 48 s1 = .ok (UInt64.ofNat a.foundT) s1 := by
    rw [← rep.foundT, show s.readU64 (C.run + 48) = s1.readU64 (C.run + 48) from
      (word_kept t1 (o := 48) (runSmall _ (by omega)) (fun k q => by omega)).symm]
    rfl
  refine step_ok foundTLoad ?_
  obtain ⟨s2, hs2⟩ : ∃ t, t = s1.writeU64 (C.run + UInt64.ofNat 48) (UInt64.ofNat (a.foundT + cT)) := ⟨_, rfl⟩
  have store2 : storeU64 C.run 48
      (UInt64.ofNat a.foundT + pick (slotOr jt h.reads.taker.count) h.reads.taker.count 1 0) s1 =
      .ok () s2 := by
    rw [pickT, ← UInt64.ofNat_add, hs2]
    rfl
  refine step_ok store2 ?_
  have t2 : Touch C.run (fun k => 48 ≤ k ∧ k < 56) s1 s2 := hs2 ▸ touch_word s1 _ (runSmall _ (by omega))
  have foundMLoad : loadU64 C.run 56 s2 = .ok (UInt64.ofNat a.foundM) s2 := by
    rw [← rep.foundM, show s.readU64 (C.run + 56) = s2.readU64 (C.run + 56) from
      (word_kept (t1.trans t2) (o := 56) (runSmall _ (by omega)) (fun k q => by omega)).symm]
    rfl
  refine step_ok foundMLoad ?_
  obtain ⟨s3, hs3⟩ : ∃ t, t = s2.writeU64 (C.run + UInt64.ofNat 56) (UInt64.ofNat (a.foundM + cM)) := ⟨_, rfl⟩
  have store3 : storeU64 C.run 56
      (UInt64.ofNat a.foundM + pick (slotOr jm h.reads.maker.count) h.reads.maker.count 1 0) s2 =
      .ok () s3 := by
    rw [pickM, ← UInt64.ofNat_add, hs3]
    rfl
  refine step_ok store3 ?_
  have t3 : Touch C.run (fun k => 56 ≤ k ∧ k < 64) s2 s3 := hs3 ▸ touch_word s2 _ (runSmall _ (by omega))
  have t13 := (t1.trans t2).trans t3
  have w13 : ∀ o, ((24 ≤ o ∧ o < 32) ∨ (48 ≤ o ∧ o < 56)) ∨ (56 ≤ o ∧ o < 64) → Writable h o := by
    intro o q
    unfold Writable
    omega
  have at3 := carried h C need fits rep cl t13 w13
  have touch3 := t13.mono w13
  have within3 : ∀ o, Writable h o → o < stackSize h := fun o w => writable_within h w
  have on' := runSmall _ (Nat.le_refl (stackSize h))
  -- the leg
  have ixLoad : loadU64 C.run 40 s3 = .ok C.ixPtr s3 := by
    rw [← rep.fixed.ixWord, show s.readU64 (C.run + 40) = s3.readU64 (C.run + 40) from
      (word_kept t13 (o := 40) (runSmall _ (by omega)) (fun k q => by omega)).symm]
    rfl
  have ixW : Window s3 C.ixPtr C.x.ix := window_kept touch3 within3 on' rep.fixed.ix need.ixHigh
  have legIn : h.reads.legFirst + i * ll + ll ≤ C.x.ix.size := by
    have := Nat.mul_le_mul_right ll (show i + 1 ≤ C.x.rest.length by omega)
    rw [Nat.add_one_mul] at this
    have := rep.fixed.ixRoom
    omega
  have legRun : legAt h C.run (UInt64.ofNat i) s3 = .ok (h.legOf C.x i) s3 := by
    unfold legAt
    rw [CheckedDispatch.bind_ok ixLoad]
    rw [show C.ixPtr + UInt64.ofNat h.reads.legFirst + UInt64.ofNat i * UInt64.ofNat ll =
      C.ixPtr + UInt64.ofNat (h.reads.legFirst + i * ll) by
        rw [UInt64.ofNat_add, UInt64.ofNat_mul, UInt64.add_assoc]]
    refine PassedWalk.View.run_window h.reads.leg (ixW.sub _ ll legIn) ?_
    rw [ByteArray.size_extract]
    omega
  refine step_ok legRun ?_
  have readLoad : InMemory.load (α := α) (C.run + 96) s3 = .ok a.asked.read s3 := by
    rw [InMemory.load_eq, ← rep.read]
    have := fits.read
    exact congrArg (SvmStep.ok · s3) (value_kept t13 (o := 96) (runSmall _ (by omega)) (fun k q => by omega))
  refine step_ok readLoad ?_
  have dataHere : Window s3 (AccountView.dataPtr (C.b.slotPtr (n + i))) e.acct.data := by
    have := (at3.2.2.2.1 i lt (by rw [he]; exact full)).2
    rwa [he] at this
  have rowRun : h.reads.row.run (AccountView.dataPtr (C.b.slotPtr (n + i))) s3 =
      .ok (h.reads.row.eval e.acct.data) s3 :=
    PassedWalk.View.run_window _ dataHere (by have := market.2.2.1; omega)
  refine step_ok rowRun ?_
  have zeroKept : readByteArray s3 (C.run + UInt64.ofNat (zeroAt h)) lr = zeros lr := by
    rw [bytes_kept t13 (o := zeroAt h) (len := lr) (runSmall _ size) (fun k q => by omega)]
    exact rep.fixed.zero
  have zeroFit : (C.run + UInt64.ofNat (zeroAt h)).toNat + lr < 2 ^ 64 := by
    rw [at_run (runSmall _ (by omega))]
    have : STACK_MEM_HI.toNat < 2 ^ 63 := by decide
    have := runSmall _ size
    omega
  have posT := position_window h at3.2.2.2.2.1.2 need.takerHolds fits.taker.size.1 zeroKept zeroFit jtLt
  have posM := position_window h at3.2.2.2.2.2.2 need.makerHolds fits.maker.size.1 zeroKept zeroFit jmLt
  refine step_ok posT ?_
  refine step_ok posM ?_
  have stateLoad : InMemory.load (α := σ) (C.run + 192) s3 = .ok a.asked.state s3 := by
    rw [InMemory.load_eq, ← rep.state]
    have := fits.state
    exact congrArg (SvmStep.ok · s3) (value_kept t13 (o := 192) (runSmall _ (by omega)) (fun k q => by omega))
  refine step_ok stateLoad ?_
  have model : h.askOne C.x a.asked (e, i) =
      (h.asks.look a.asked.state a.asked.read (h.legOf C.x i) (h.reads.row.eval e.acct.data)
        (h.positionAt h.reads.taker (C.x.acct h.reads.taker.acc).data jt)
        (h.positionAt h.reads.maker (C.x.acct h.reads.maker.acc).data jm)).eval >>= fun st =>
      if h.traded C.x i then
        (h.asks.offer st a.asked.read (h.legOf C.x i) (h.reads.row.eval e.acct.data)
          (h.positionAt h.reads.taker (C.x.acct h.reads.taker.acc).data jt)
          (h.positionAt h.reads.maker (C.x.acct h.reads.maker.acc).data jm)).eval >>= fun w =>
        .ok { a.asked with offers := a.asked.offers ++ [h.asks.offerWords w], state := st }
      else .ok { a.asked with state := st } := by
    unfold OfferCall.askOne
    dsimp only
    rw [ft, fm]
    rfl
  rw [model]
  cases looked : (h.asks.look a.asked.state a.asked.read (h.legOf C.x i) (h.reads.row.eval e.acct.data)
      (h.positionAt h.reads.taker (C.x.acct h.reads.taker.acc).data jt)
      (h.positionAt h.reads.maker (C.x.acct h.reads.maker.acc).data jm)).eval with
  | error code =>
    refine step_err (code := code) (s' := s3) ?_
    rw [Scalar.valid, looked]
    rfl
  | ok st =>
  refine step_ok (v := st) (s' := s3) (by rw [Scalar.valid, looked]; rfl) ?_
  have bindOk : ∀ {β δ : Type} (x : β) (f : β → Except UInt64 δ), (Except.ok x >>= f) = f x := fun _ _ => rfl
  simp only [bindOk]
  have stateFits := fits.state
  obtain ⟨s4, hs4⟩ : ∃ t, t = InMemory.write s3 (C.run + UInt64.ofNat 192) st := ⟨_, rfl⟩
  have store4 : InMemory.store (C.run + 192) st s3 = .ok () s4 := by
    rw [InMemory.store_eq, hs4]
    rfl
  refine step_ok store4 ?_
  have t4 : Touch C.run (fun k => 192 ≤ k ∧ k < 192 + InMemory.bytes σ) s3 s4 :=
    hs4 ▸ touch_value s3 st (runSmall _ (by omega))
  have stored : (InMemory.read s4 (C.run + 192) : σ) = st := by
    rw [hs4]
    refine InMemory.read_write s3 _ st ?_
    change (C.run + UInt64.ofNat 192).toNat + _ < _
    rw [at_run (runSmall _ (by omega))]
    have : STACK_MEM_HI.toNat < 2 ^ 63 := by decide
    have := runSmall (192 + InMemory.bytes σ) (by omega)
    omega
  -- the words written so far
  have idWord : s1.readU64 (C.run + 24) = h.idOf e := by
    rw [hs1]
    exact SvmState.readU64_writeU64_same ..
  have foundTWord : s2.readU64 (C.run + 48) = UInt64.ofNat (a.foundT + cT) := by
    rw [hs2]
    exact SvmState.readU64_writeU64_same ..
  have foundMWord : s3.readU64 (C.run + 56) = UInt64.ofNat (a.foundM + cM) := by
    rw [hs3]
    exact SvmState.readU64_writeU64_same ..
  have foundTIs : a.foundT + (match (Except.ok jt : Except UInt64 (Option Nat)) with
      | .ok (some _) => 1 | _ => 0) = a.foundT + cT := by
    rw [hcT]
    cases jt <;> rfl
  have foundMIs : a.foundM + (match (Except.ok jm : Except UInt64 (Option Nat)) with
      | .ok (some _) => 1 | _ => 0) = a.foundM + cM := by
    rw [hcM]
    cases jm <;> rfl
  have headSize : 384 + h.asks.headSize ≤ zeroAt h := by unfold zeroAt; omega
  have same : (h.reads.size (h.legOf C.x i) != 0) = h.traded C.x i := rfl
  rw [same]
  cases traded : h.traded C.x i with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have few' : ¬ maxOffers < a.asked.offers.length := Nat.not_lt.mpr rep.few
    change Matches (.ok () s4) (if maxOffers < a.asked.offers.length then .error h.reads.err else .ok _) _
    rw [ite_eq_right few']
    have all := t13.trans t4
    have inside : ∀ o, (((24 ≤ o ∧ o < 32) ∨ (48 ≤ o ∧ o < 56)) ∨ (56 ≤ o ∧ o < 64)) ∨
        (192 ≤ o ∧ o < 192 + InMemory.bytes σ) → Writable h o := by
      intro o q
      unfold Writable
      omega
    have after := carried h C need fits rep cl all inside
    refine ⟨(), s4, rfl, ⟨after.1, ?_, ?_, rep.few, rep.placed, ?_, ?_, ?_, stored, ?_, ?_, after.2.2.2.1,
      fun p lt nd => (passed_reads h C need after.2.1 lt).2 nd,
      after.2.2.2.2.1, after.2.2.2.2.2, after.2.2.1⟩, after.2.1⟩
    · exact (word_kept ((t2.trans t3).trans t4) (o := 24) (runSmall _ (by omega)) (fun k q => by omega)).trans
        idWord
    · exact (word_kept all (o := 32) (runSmall _ (by omega)) (fun k q => by omega)).trans rep.used
    · refine Eq.trans ?_ (congrArg UInt64.ofNat foundTIs.symm)
      exact (word_kept (t3.trans t4) (o := 48) (runSmall _ (by omega)) (fun k q => by omega)).trans foundTWord
    · refine Eq.trans ?_ (congrArg UInt64.ofNat foundMIs.symm)
      exact (word_kept t4 (o := 56) (runSmall _ (by omega)) (fun k q => by omega)).trans foundMWord
    · have := fits.read
      exact (value_kept all (o := 96) (runSmall _ (by omega)) (fun k q => by omega)).trans rep.read
    · intro j lt8
      have := Nat.mul_le_mul_right h.asks.offerSize (show j + 1 ≤ maxOffers from lt8)
      rw [Nat.add_one_mul] at this
      have z : zeroAt h = 384 + h.asks.headSize + maxOffers * h.asks.offerSize := rfl
      rw [bytes_kept all (o := 384 + h.asks.headSize + j * h.asks.offerSize) (len := h.asks.offerSize)
        (runSmall _ (by omega)) (fun k q => by omega)]
      exact rep.offers j lt8
    · exact (bytes_kept all (o := 384) (len := h.asks.headSize) (runSmall _ (by omega))
        (fun k q => by omega)).trans rep.head
  | true =>
    simp only [↓reduceIte]
    have usedLoad : loadU64 C.run 32 s4 = .ok (UInt64.ofNat a.asked.offers.length) s4 := by
      rw [← rep.used, show s.readU64 (C.run + 32) = s4.readU64 (C.run + 32) from
        (word_kept (t13.trans t4) (o := 32) (runSmall _ (by omega)) (fun k q => by omega)).symm]
      rfl
    refine step_ok usedLoad (step_require (fun room8 => ?_) (fun full8 => ?_))
    case refine_2 =>
      have : ¬ a.asked.offers.length < maxOffers := by
        intro x
        have := rep.few
        have : UInt64.ofNat a.asked.offers.length < UInt64.ofNat maxOffers := by
          refine UInt64.lt_iff_toNat_lt.mpr ?_
          have b1 : a.asked.offers.length < 2 ^ 64 := by
            have : maxOffers = 8 := rfl
            omega
          have b2 : maxOffers < 2 ^ 64 := by decide
          rw [UInt64.toNat_ofNat_of_lt' b1, UInt64.toNat_ofNat_of_lt' b2]
          exact x
        exact of_decide_eq_false full8 this
      cases offered : (h.asks.offer st a.asked.read (h.legOf C.x i) (h.reads.row.eval e.acct.data)
          (h.positionAt h.reads.taker (C.x.acct h.reads.taker.acc).data jt)
          (h.positionAt h.reads.maker (C.x.acct h.reads.maker.acc).data jm)).eval with
      | error code => exact ⟨code, rfl⟩
      | ok w =>
        refine ⟨h.reads.err, ?_⟩
        simp only [Bind.bind, Except.bind]
        rw [ite_eq_left (by rw [List.length_append, List.length_singleton]; omega)]
    have lenLt : a.asked.offers.length < maxOffers := by
      have lt' := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true room8)
      have b1 : a.asked.offers.length < 2 ^ 64 := by
        have : maxOffers = 8 := rfl
        have := rep.few
        omega
      have b2 : maxOffers < 2 ^ 64 := by decide
      rwa [UInt64.toNat_ofNat_of_lt' b1, UInt64.toNat_ofNat_of_lt' b2] at lt'
    cases offered : (h.asks.offer st a.asked.read (h.legOf C.x i) (h.reads.row.eval e.acct.data)
        (h.positionAt h.reads.taker (C.x.acct h.reads.taker.acc).data jt)
        (h.positionAt h.reads.maker (C.x.acct h.reads.maker.acc).data jm)).eval with
    | error code =>
      refine step_err (code := code) (s' := s4) ?_
      rw [Scalar.valid, offered]
      rfl
    | ok w =>
    refine step_ok (v := w) (s' := s4) (by rw [Scalar.valid, offered]; rfl) ?_
    have lenNext : ¬ maxOffers < (a.asked.offers ++ [h.asks.offerWords w]).length := by
      rw [List.length_append, List.length_singleton]
      omega
    simp only [Bind.bind, Except.bind]
    rw [ite_eq_right lenNext]
    generalize hlen : a.asked.offers.length = k at lenLt usedLoad ⊢
    have kIn := Nat.mul_le_mul_right h.asks.offerSize (show k + 1 ≤ maxOffers from lenLt)
    rw [Nat.add_one_mul] at kIn
    have z : zeroAt h = 384 + h.asks.headSize + maxOffers * h.asks.offerSize := rfl
    obtain ⟨at_, hat⟩ : ∃ x, x = 384 + h.asks.headSize + k * h.asks.offerSize := ⟨_, rfl⟩
    have atIn : at_ + h.asks.offerSize ≤ zeroAt h := by omega
    have address : C.run + UInt64.ofNat (384 + h.asks.headSize) +
        UInt64.ofNat k * UInt64.ofNat h.asks.offerSize = C.run + UInt64.ofNat at_ := by
      rw [hat, UInt64.ofNat_add (384 + h.asks.headSize), UInt64.ofNat_mul, UInt64.add_assoc]
    obtain ⟨s5, hs5⟩ : ∃ t, t = Contract.writeWords (C.run + UInt64.ofNat at_) s4 (h.asks.offerWords w).words :=
      ⟨_, rfl⟩
    have emitted : (h.asks.offerWords w).emit (C.run + UInt64.ofNat (384 + h.asks.headSize) +
        UInt64.ofNat k * UInt64.ofNat h.asks.offerSize) (pure ()) s4 = .ok () s5 := by
      rw [address, hs5]
      exact PassedWalk.emit_run _ _ _
    refine step_ok emitted ?_
    have t5 : Touch C.run (fun o => at_ ≤ o ∧ o < at_ + h.asks.offerSize) s4 s5 :=
      hs5 ▸ touch_words s4 _ (fits.offer w) (runSmall _ (by omega))
    obtain ⟨s6, hs6⟩ : ∃ t, t = s5.writeU64 (C.run + UInt64.ofNat 32) (UInt64.ofNat (k + 1)) := ⟨_, rfl⟩
    have store6 : storeU64 C.run 32 (UInt64.ofNat k + 1) s5 = .ok () s6 := by
      rw [hs6, UInt64.ofNat_add]
      rfl
    have t6 : Touch C.run (fun o => 32 ≤ o ∧ o < 40) s5 s6 := hs6 ▸ touch_word s5 _ (runSmall _ (by omega))
    have all := ((t13.trans t4).trans t5).trans t6
    have inside : ∀ o, (((((24 ≤ o ∧ o < 32) ∨ (48 ≤ o ∧ o < 56)) ∨ (56 ≤ o ∧ o < 64)) ∨
        (192 ≤ o ∧ o < 192 + InMemory.bytes σ)) ∨ (at_ ≤ o ∧ o < at_ + h.asks.offerSize)) ∨
        (32 ≤ o ∧ o < 40) → Writable h o := by
      intro o q
      unfold Writable
      omega
    have after := carried h C need fits rep cl all inside
    have placed : ∀ v ∈ a.asked.offers ++ [h.asks.offerWords w], Rep.Inside v h.asks.offerSize := fun v at_ => by
      rcases List.mem_append.mp at_ with at_ | at_
      · exact rep.placed v at_
      · rw [List.mem_singleton.mp at_]
        exact fits.offer w
    refine ⟨(), s6, store6, ⟨after.1, ?_, ?_, ?_, placed, ?_, ?_, ?_, ?_, ?_, ?_, after.2.2.2.1,
      fun p lt nd => (passed_reads h C need after.2.1 lt).2 nd,
      after.2.2.2.2.1, after.2.2.2.2.2, after.2.2.1⟩, after.2.1⟩
    · exact (word_kept ((((t2.trans t3).trans t4).trans t5).trans t6) (o := 24) (runSmall _ (by omega))
        (fun k q => by omega)).trans idWord
    · change s6.readU64 (C.run + 32) = UInt64.ofNat (a.asked.offers ++ [h.asks.offerWords w]).length
      rw [List.length_append, List.length_singleton, hlen, hs6]
      exact SvmState.readU64_writeU64_same ..
    · change (a.asked.offers ++ [h.asks.offerWords w]).length ≤ maxOffers
      exact Nat.le_of_not_lt lenNext
    · refine Eq.trans ?_ (congrArg UInt64.ofNat foundTIs.symm)
      exact (word_kept (((t3.trans t4).trans t5).trans t6) (o := 48) (runSmall _ (by omega))
        (fun k q => by omega)).trans foundTWord
    · refine Eq.trans ?_ (congrArg UInt64.ofNat foundMIs.symm)
      exact (word_kept ((t4.trans t5).trans t6) (o := 56) (runSmall _ (by omega))
        (fun k q => by omega)).trans foundMWord
    · have := fits.read
      exact (value_kept all (o := 96) (runSmall _ (by omega)) (fun k q => by omega)).trans rep.read
    · exact (value_kept (t5.trans t6) (o := 192) (runSmall _ (by omega)) (fun k q => by omega)).trans stored
    · intro j lt8
      change readByteArray s6 _ _ = match (a.asked.offers ++ [h.asks.offerWords w])[j]? with
        | some w => put (zeros h.asks.offerSize) 0 w
        | none => zeros h.asks.offerSize
      have jIn := Nat.mul_le_mul_right h.asks.offerSize (show j + 1 ≤ maxOffers from lt8)
      rw [Nat.add_one_mul] at jIn
      by_cases here : j = k
      · subst here
        rw [← hat]
        have got : (a.asked.offers ++ [h.asks.offerWords w])[j]? = some (h.asks.offerWords w) := by
          rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
          rfl
        rw [got]
        have empty : readByteArray s4 (C.run + UInt64.ofNat at_) h.asks.offerSize = zeros h.asks.offerSize := by
          rw [bytes_kept (t13.trans t4) (o := at_) (len := h.asks.offerSize) (runSmall _ (by omega))
            (fun k q => by omega), hat, rep.offers j lt8, List.getElem?_eq_none (by omega)]
        have zs : (zeros h.asks.offerSize).size = h.asks.offerSize := Array.size_replicate ..
        have fit : (C.run + UInt64.ofNat at_).toNat + (zeros h.asks.offerSize).size < 2 ^ 64 := by
          rw [zs, at_run (runSmall _ (by omega))]
          have : STACK_MEM_HI.toNat < 2 ^ 63 := by decide
          have := runSmall (at_ + h.asks.offerSize) (by omega)
          omega
        have written := DslCreateRecord.writeWords_read (p := C.run + UInt64.ofNat at_)
          (h.asks.offerWords w).words s4 (zeros h.asks.offerSize) fit (by rw [zs]; exact fits.offer w)
          (by rw [zs]; exact empty)
        rw [zs, ← hs5] at written
        refine (bytes_kept t6 (o := at_) (len := h.asks.offerSize) (runSmall _ (by omega))
          (fun k q => by omega)).trans (written.trans ?_)
        change _ = applyWordsBytes _ ((h.asks.offerWords w).words.map fun p => (p.1 + UInt64.ofNat 0, p.2))
        rw [List.map_congr_left (g := id) (fun p _ => by
          rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero]
          rfl), List.map_id]
      · have got : (a.asked.offers ++ [h.asks.offerWords w])[j]? = a.asked.offers[j]? := by
          rcases Nat.lt_or_ge j k with lo | hi
          · exact List.getElem?_append_left (by omega)
          · rw [List.getElem?_eq_none (by rw [List.length_append, List.length_singleton]; omega),
              List.getElem?_eq_none (by omega)]
        rw [got]
        have apart : j * h.asks.offerSize + h.asks.offerSize ≤ k * h.asks.offerSize ∨
            k * h.asks.offerSize + h.asks.offerSize ≤ j * h.asks.offerSize := by
          rcases Nat.lt_or_gt_of_ne here with lo | hi
          · have := Nat.mul_le_mul_right h.asks.offerSize (show j + 1 ≤ k from lo)
            rw [Nat.add_one_mul] at this
            exact .inl this
          · have := Nat.mul_le_mul_right h.asks.offerSize (show k + 1 ≤ j from hi)
            rw [Nat.add_one_mul] at this
            exact .inr this
        rw [bytes_kept all (o := 384 + h.asks.headSize + j * h.asks.offerSize) (len := h.asks.offerSize)
          (runSmall _ (by omega)) (fun k q => by omega)]
        exact rep.offers j lt8
    · exact (bytes_kept all (o := 384) (len := h.asks.headSize) (runSmall _ (by omega))
        (fun k q => by omega)).trans rep.head

/-! ## The loop -/

theorem loop (need : Needs h C) (room k : Nat)
    (ask : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → SolanaM Unit) (base s : SvmState) (a : Ask α σ)
    (isLoop : Loop (askBody h) ask) (fits : Fits h room) (le : k ≤ C.x.rest.length)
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
      have val : (UInt64.ofNat k).toNat = k := UInt64.toNat_ofNat_of_lt' (by change k < 2 ^ 64; omega)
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
      have val : (UInt64.ofNat k).toNat = k := UInt64.toNat_ofNat_of_lt' (by change k < 2 ^ 64; omega)
      have countVal : (UInt64.ofNat C.x.rest.length).toNat = C.x.rest.length :=
        UInt64.toNat_ofNat_of_lt' (by change _ < 2 ^ 64; omega)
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
      refine Matches.bind (body h C need room k base s a lt fits rep cl) ?_
      rintro a' ⟨⟩ t - ⟨rep', cl'⟩
      have inMs : n + k < ms.length := by have := C.enough; omega
      refine step_ok (nextCursor_slot C.b cl'.clean inMs) ?_
      rw [show UInt64.ofNat k + 1 = UInt64.ofNat (k + 1) by rw [UInt64.ofNat_add]; rfl]
      exact ih (k + 1) t a' (by omega) (by omega) rep' cl'
  exact all _ k s a rfl le rep cl

end

end LeanSVM.Verify.OfferCall.Ask
