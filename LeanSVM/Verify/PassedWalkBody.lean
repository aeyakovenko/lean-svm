import LeanSVM.Verify.PassedWalkMem
import LeanSVM.Verify.VerifiedHandler

/-! One passed account, in each of the two passes: what a turn of the loop that succeeds has checked and done. -/
set_option autoImplicit false
namespace LeanSVM.Verify.PassedWalk
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.HandlerContract
  ConstructiveChainAuto LeanSVM.Verify.DslLifecycle

theorem key_beq (a b : Pubkey) : (a == b) = decide (a = b) := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  rw [Bool.eq_iff_iff, decide_eq_true_iff, Pubkey.mk.injEq]
  change (a0 == b0 && (a1 == b1 && (a2 == b2 && a3 == b3))) = true ↔ _
  simp only [Bool.and_eq_true, beq_iff_eq]

/-! ### The words the steps keep on the stack -/

/-- The block of `main`: the state, the last id, the program id pointer and the keys of `backRefs`. -/
structure Block (s : SvmState) (run : Ptr) (st : State) (last pidPtr : UInt64) (keys : List Ptr) : Prop where
  a : s.readU64 (run + 0) = st.a
  b : s.readU64 (run + 8) = st.b
  c : s.readU64 (run + 16) = st.c
  d : s.readU64 (run + 24) = st.d
  last : s.readU64 (run + 32) = last
  pid : s.readU64 (run + 48) = pidPtr
  key : ∀ (k : Nat) (lt : k < keys.length), s.readU64 (run + UInt64.ofNat (56 + 8 * k)) = keys[k]

/-- `run` has room for the block below the accounts. -/
def OnStack (run : Ptr) : Prop := run.toNat + 120 ≤ STACK_MEM_HI.toNat

theorem OnStack.at_ {run : Ptr} (on : OnStack run) (o : Nat) (le : o ≤ 112) :
    (run + UInt64.ofNat o).toNat = run.toNat + o := by
  have : STACK_MEM_HI.toNat < 2 ^ 63 := by decide
  unfold OnStack at on
  exact u64_add_ofNat_toNat_noWrap (by omega)

/-- A word written into the block leaves the other words of the block. -/
theorem OnStack.other {run : Ptr} (on : OnStack run) (s : SvmState) (v : UInt64) {o q : Nat} (lo : o ≤ 112)
    (lq : q ≤ 112) (apart : o + 8 ≤ q ∨ q + 8 ≤ o) :
    (s.writeU64 (run + UInt64.ofNat o) v).readU64 (run + UInt64.ofNat q) = s.readU64 (run + UInt64.ofNat q) := by
  have : STACK_MEM_HI.toNat < 2 ^ 63 := by decide
  have eo := on.at_ o lo
  have eq := on.at_ q lq
  unfold OnStack at on
  refine readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) ?_
  unfold spansDisjoint
  rw [eo, eq, show (8 : UInt64).toNat = 8 from rfl]
  omega

/-- Nor anything above the stack. -/
theorem OnStack.above {run : Ptr} (on : OnStack run) (s : SvmState) (v : UInt64) {o : Nat} (lo : o ≤ 112)
    {x : Ptr} (hx : STACK_MEM_HI.toNat ≤ x.toNat) : (s.writeU64 (run + UInt64.ofNat o) v).mem x = s.mem x := by
  have : STACK_MEM_HI.toNat < 2 ^ 63 := by decide
  have eo := on.at_ o lo
  unfold OnStack at on
  refine mem_writeU64_outside_span _ _ _ _ (by omega) fun h => ?_
  unfold inSpan at h
  rw [eo, show (8 : UInt64).toNat = 8 from rfl] at h
  omega

def stateWords (st : State) : Contract.Words := [(0, st.a), (8, st.b), (16, st.c), (24, st.d)]

theorem saveState_run (run : Ptr) (st : State) (s : SvmState) :
    saveState run st s = .ok () (Contract.writeWords run s (stateWords st)) := by
  unfold saveState
  rfl

theorem loadState_run (run : Ptr) (s : SvmState) : loadState run s =
    .ok ⟨s.readU64 (run + 0), s.readU64 (run + 8), s.readU64 (run + 16), s.readU64 (run + 24)⟩ s := rfl

theorem loadState_block {s : SvmState} {run : Ptr} {st : State} {last pidPtr : UInt64} {keys : List Ptr}
    (h : Block s run st last pidPtr keys) : loadState run s = .ok st s := by
  rw [loadState_run, h.a, h.b, h.c, h.d]

/-- Saving a new state keeps the rest of the block. -/
theorem Block.save {s : SvmState} {run : Ptr} {st : State} {last pidPtr : UInt64} {keys : List Ptr}
    (h : Block s run st last pidPtr keys) (on : OnStack run) (few : keys.length ≤ 8) (new : State) :
    Block (Contract.writeWords run s (stateWords new)) run new last pidPtr keys ∧
      ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → (Contract.writeWords run s (stateWords new)).mem x = s.mem x := by
  have z : (0 : UInt64) = UInt64.ofNat 0 := rfl
  have e8 : (8 : UInt64) = UInt64.ofNat 8 := rfl
  have e16 : (16 : UInt64) = UInt64.ofNat 16 := rfl
  have e24 : (24 : UInt64) = UInt64.ofNat 24 := rfl
  have e32 : (32 : UInt64) = UInt64.ofNat 32 := rfl
  have e48 : (48 : UInt64) = UInt64.ofNat 48 := rfl
  have keep (q : Nat) (lo : 32 ≤ q) (hi : q ≤ 112) :
      (Contract.writeWords run s (stateWords new)).readU64 (run + UInt64.ofNat q)
          = s.readU64 (run + UInt64.ofNat q) := by
    simp only [stateWords, Contract.writeWords, z, e8, e16, e24]
    rw [on.other _ _ (by omega) hi (by omega), on.other _ _ (by omega) hi (by omega),
      on.other _ _ (by omega) hi (by omega), on.other _ _ (by omega) hi (by omega)]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, fun k lt => ?_⟩, fun x hx => ?_⟩
  · simp only [stateWords, Contract.writeWords, z, e8, e16, e24]
    rw [on.other _ _ (by omega) (by omega) (by omega), on.other _ _ (by omega) (by omega) (by omega),
      on.other _ _ (by omega) (by omega) (by omega), readU64_writeU64_same']
  · simp only [stateWords, Contract.writeWords, z, e8, e16, e24]
    rw [on.other _ _ (by omega) (by omega) (by omega), on.other _ _ (by omega) (by omega) (by omega),
      readU64_writeU64_same']
  · simp only [stateWords, Contract.writeWords, z, e8, e16, e24]
    rw [on.other _ _ (by omega) (by omega) (by omega), readU64_writeU64_same']
  · simp only [stateWords, Contract.writeWords, z, e8, e16, e24]
    rw [readU64_writeU64_same']
  · rw [e32, keep 32 (by omega) (by omega), ← e32, h.last]
  · rw [e48, keep 48 (by omega) (by omega), ← e48, h.pid]
  · rw [keep _ (by omega) (by omega), h.key k lt]
  · simp only [stateWords, Contract.writeWords, z, e8, e16, e24]
    rw [on.above _ _ (by omega) hx, on.above _ _ (by omega) hx, on.above _ _ (by omega) hx,
      on.above _ _ (by omega) hx]

variable {n : Nat} {len : UInt64} {la lr : Nat} {α γ δ ρ : Type} {w : Walk n len la lr α γ δ ρ}

/-! ### Finding the record -/

theorem findRecord_ok {s post : SvmState} {head acc p : Ptr} {T : ByteArray} (z : Sizes w)
    (held : Records w s head T) (keyLe : w.table.key.toNat + 32 ≤ w.table.size.toNat) {e : TrailEntry}
    (key : readPubkey s (AccountView.keyPtr acc) = e.key)
    (run : findRecord w acc (head + w.table.first) (w.idOf e) s = .ok p post) :
    post = s ∧ ∃ j : Nat, j < w.table.count.toNat ∧ w.place T e = .ok j ∧ p = head + UInt64.ofNat (w.recAt j) := by
  unfold findRecord at run
  rw [CheckedDispatch.bind_ok (findId_run z held (w.idOf e))] at run
  unfold Walk.place
  cases found : (List.range w.table.count.toNat).find? (fun j =>
      w.inUse T j && byteArrayReadU64 T (w.recAt j + w.table.id.toNat) == w.idOf e) with
  | none =>
    rw [found] at run
    obtain ⟨_, s1, check, -⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp run
    obtain ⟨lt, -⟩ := (require_ok_iff ..).mp check
    dsimp only at lt
    have := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true lt)
    omega
  | some j =>
    rw [found] at run
    have lt : j < w.table.count.toNat := List.mem_range.mp (List.mem_of_find?_eq_some found)
    have small : j < 2 ^ 64 := Nat.lt_trans lt w.table.count.toNat_lt
    have val : (UInt64.ofNat j).toNat = j := UInt64.toNat_ofNat_of_lt' small
    obtain ⟨_, s1, check, tail1⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp run
    obtain ⟨-, rfl⟩ := (require_ok_iff ..).mp check
    obtain ⟨same, s2, compare, tail2⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp tail1
    obtain ⟨eq, rfl⟩ := (pubkeyEq_ok_iff ..).mp compare
    obtain ⟨_, s3, check, tail3⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp tail2
    obtain ⟨is, rfl⟩ := (require_ok_iff ..).mp check
    cases tail3
    have ptr := Records.ptr w head (UInt64.ofNat j)
    rw [val] at ptr
    have at_ : head + w.table.first + UInt64.ofNat j * w.table.size + w.table.key =
        head + UInt64.ofNat (w.recAt j + w.table.key.toNat) := by
      rw [ptr, UInt64.ofNat_add (w.recAt j), UInt64.ofNat_toNat, UInt64.add_assoc]
    have inside := held.rec_le lt
    refine ⟨rfl, j, lt, ?_, ptr⟩
    have held_ : byteArrayReadPubkey T (w.recAt j + w.table.key.toNat) = e.key := by
      rw [eq, at_, held.window.pubkey _ (by omega), key] at is
      exact of_decide_eq_true is
    simp only [key_beq, held_, decide_true, ↓reduceIte]

/-- The window of record `j`, as the views take it. -/
theorem Records.record {s : SvmState} {head : Ptr} {T : ByteArray} (h : Records w s head T) {j : Nat}
    (lt : j < w.table.count.toNat) : Window s (head + UInt64.ofNat (w.recAt j)) (w.record T j) :=
  h.window.sub _ _ (h.rec_le lt)

theorem Records.record_size {s : SvmState} {head : Ptr} {T : ByteArray} (h : Records w s head T) {j : Nat}
    (lt : j < w.table.count.toNat) : (w.record T j).size = w.table.size.toNat := by
  have := h.rec_le lt
  unfold Walk.record
  rw [ByteArray.size_extract]
  omega

theorem View.run_window {l : Nat} {α' : Type} (v : View l α') {s : SvmState} {p : Ptr} {d : ByteArray}
    (h : Window s p d) (le : l ≤ d.size) : v.run p s = .ok (v.eval d) s :=
  v.valid s p d le (Nat.le_of_lt h.fit) h.held.symm

/-! ### The checks of pass 1 -/

theorem checkRefs_ok {data run : Ptr} {s post : SvmState} (slot : Fin n → Ptr) :
    ∀ (refs : List (UInt64 × Fin n)) (at_ : UInt64),
      (∀ (k : Nat) (lt : k < refs.length), s.readU64 (run + (at_ + UInt64.ofNat (8 * k))) =
        AccountView.keyPtr (slot refs[k].2)) →
      checkRefs refs at_ data run s = .ok () post →
      post = s ∧ ∀ r ∈ refs, readPubkey s (data + r.1) = readPubkey s (AccountView.keyPtr (slot r.2))
  | [], _, _, run => by
    cases run
    exact ⟨rfl, fun _ h => nomatch h⟩
  | (off, i) :: rest, at_, keys, ok => by
    rw [checkRefs] at ok
    obtain ⟨p, s1, load, tail1⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp ok
    have first := keys 0 (by simp)
    rw [show UInt64.ofNat (8 * 0) = 0 from rfl, UInt64.add_zero] at first
    cases load
    obtain ⟨q0, s0, inside, tail1⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp tail1
    obtain ⟨rfl, rfl⟩ := inputAddr_inv inside
    change (pubkeyEq (data + off) (s0.readU64 (run + at_)) >>= _) s0 = _ at tail1
    rw [first] at tail1
    obtain ⟨same, s2, compare, tail2⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp tail1
    obtain ⟨eq, rfl⟩ := (pubkeyEq_ok_iff ..).mp compare
    obtain ⟨_, s3, check, tail3⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp tail2
    obtain ⟨is, rfl⟩ := (require_ok_iff ..).mp check
    have more : ∀ (k : Nat) (lt : k < rest.length), s3.readU64 (run + (at_ + 8 + UInt64.ofNat (8 * k))) =
        AccountView.keyPtr (slot rest[k].2) := by
      intro k lt
      have here := keys (k + 1) (by simpa using lt)
      have shift : at_ + UInt64.ofNat (8 * (k + 1)) = at_ + 8 + UInt64.ofNat (8 * k) := by
        rw [Nat.mul_add, Nat.add_comm, UInt64.ofNat_add, ← UInt64.add_assoc]
        rfl
      rw [shift] at here
      exact here
    obtain ⟨rfl, others⟩ := checkRefs_ok slot rest (at_ + 8) more tail3
    refine ⟨rfl, fun r mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | later
    · rw [eq] at is
      exact of_decide_eq_true is
    · exact others r later

theorem checkPassed_ok {acc pidPtr : Ptr} {s post : SvmState} {e : TrailEntry} (reads : ReadsAs s acc e)
    {program : Pubkey} (pid : readPubkey s pidPtr = program) (spec : AccountSpec (Option (Fin n)))
    (small : e.acct.data.size < 2 ^ 64)
        (tagFits : ∀ off v, spec.tag = some (off, v) → off.toNat + 4 ≤ spec.minSize.toNat)
    (run : checkPassed spec acc pidPtr s = .ok () post) :
    post = s ∧ e.acct.lamports ≠ 0 ∧ e.writable = true ∧ e.acct.owner = program ∧
      spec.minSize ≤ UInt64.ofNat e.acct.data.size ∧
      (∀ l, spec.exactSize = some l → UInt64.ofNat e.acct.data.size = l) ∧
      (∀ off v, spec.tag = some (off, v) → byteArrayReadU32 e.acct.data off.toNat = v) := by
  unfold checkPassed at run
  rw [CheckedDispatch.bind_ok reads.lamports] at run
  obtain ⟨_, s1, check, tail1⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp run
  obtain ⟨lamports, rfl⟩ := (require_ok_iff ..).mp check
  rw [CheckedDispatch.bind_ok reads.writable] at tail1
  obtain ⟨_, s2, check, tail2⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp tail1
  obtain ⟨writable, rfl⟩ := (require_ok_iff ..).mp check
  obtain ⟨same, s3, compare, tail3⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp tail2
  obtain ⟨eq, rfl⟩ := (pubkeyEq_ok_iff ..).mp compare
  obtain ⟨_, s4, check, tail4⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp tail3
  obtain ⟨owner, rfl⟩ := (require_ok_iff ..).mp check
  rw [eq, reads.owner, pid] at owner
  rw [CheckedDispatch.bind_ok reads.size] at tail4
  obtain ⟨_, s5, check, tail5⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp tail4
  obtain ⟨size, rfl⟩ := (require_ok_iff ..).mp check
  have least : spec.minSize ≤ UInt64.ofNat e.acct.data.size := of_decide_eq_true size
  have tagged : ∀ (u : SvmState), (match spec.tag with
      | none => Pure.pure ()
      | some (off, v) => do
        let have_ ← loadU32 (AccountView.dataPtr acc) off
        SolanaM.require (have_ == v) spec.errTag) s5 = .ok () u →
      u = s5 ∧ ∀ off v, spec.tag = some (off, v) → byteArrayReadU32 e.acct.data off.toNat = v := by
    intro u done
    cases h : spec.tag with
    | none =>
      rw [h] at done
      cases done
      exact ⟨rfl, fun _ _ h => nomatch h⟩
    | some t =>
      obtain ⟨off, v⟩ := t
      rw [h] at done
      have fits : off.toNat + 4 ≤ e.acct.data.size := by
        have := tagFits off v h
        have := UInt64.le_iff_toNat_le.mp least
        rw [UInt64.toNat_ofNat_of_lt' small] at this
        omega
      have load := reads.tag off (by
        rw [UInt64.toNat_ofNat_of_lt' small]
        exact fits)
      change (loadU32 (AccountView.dataPtr acc) off >>= fun x => SolanaM.require (x == v) spec.errTag) s5 = _ at done
      rw [CheckedDispatch.bind_ok load] at done
      obtain ⟨is, rfl⟩ := (require_ok_iff ..).mp done
      refine ⟨rfl, fun off' v' h' => ?_⟩
      cases h'
      exact beq_iff_eq.mp is
  have exact_ : post = s5 ∧ (∀ l, spec.exactSize = some l → UInt64.ofNat e.acct.data.size = l) ∧
      (∀ off v, spec.tag = some (off, v) → byteArrayReadU32 e.acct.data off.toNat = v) := by
    cases h : spec.exactSize with
    | none =>
      rw [h] at tail5
      obtain ⟨same, tags⟩ := tagged post tail5
      exact ⟨same, fun _ h => (nomatch h), tags⟩
    | some l =>
      rw [h] at tail5
      obtain ⟨_, s6, first, rest⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp tail5
      obtain ⟨is, rfl⟩ := (require_ok_iff ..).mp first
      obtain ⟨same, tags⟩ := tagged post rest
      exact ⟨same, fun _ hl => Option.some.inj hl ▸ beq_iff_eq.mp is, tags⟩
  exact ⟨exact_.1, bne_iff_ne.mp lamports, writable, of_decide_eq_true owner, least, exact_.2⟩

end LeanSVM.Verify.PassedWalk
