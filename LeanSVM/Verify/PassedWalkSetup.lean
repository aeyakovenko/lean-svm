import LeanSVM.Verify.PassedWalkSteps

/-!
# What both directions of the whole call set up: the block on the stack, and the passed accounts by position
-/
set_option autoImplicit false
namespace LeanSVM.Verify.PassedWalk
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.HandlerContract
  ConstructiveChainAuto LeanSVM.Verify.DslLifecycle LeanSVM.Verify.DslMultiWrite

variable {n : Nat} {len : UInt64} {la lr : Nat} {α γ δ ρ : Type} {w : Walk n len la lr α γ δ ρ}
  {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- The state on the stack after `saveState`, the last id, the program id and the keys of `backRefs`. -/
theorem block_start {run pidPtr : Ptr} (on : OnStack run) (slot : Fin n → AccountView)
    (refs : List (UInt64 × Fin n)) (few : refs.length ≤ 8) (st : State) (u0 u : SvmState)
    (saved : saveKeys slot refs 56 run
      (((Contract.writeWords run u0 (stateWords st)).writeU64 (run + UInt64.ofNat 32) 0).writeU64
        (run + UInt64.ofNat 48) pidPtr) = .ok () u) :
    Block u run st 0 pidPtr (refs.map fun r => AccountView.keyPtr (slot r.2)) ∧
      ∀ a : Ptr, STACK_MEM_HI.toNat ≤ a.toNat → u.mem a = u0.mem a := by
  obtain ⟨keyWords, keptWords, keyAbove⟩ := saveKeys_ok on slot refs 56 _ _ (by omega) (Nat.le_refl _) saved
  have before (q : Nat) (le : q + 8 ≤ 32) :
      u.readU64 (run + UInt64.ofNat q) =
        (Contract.writeWords run u0 (stateWords st)).readU64 (run + UInt64.ofNat q) := by
    rw [keptWords q (by omega), on.other _ _ (by omega) (by omega) (by omega),
      on.other _ _ (by omega) (by omega) (by omega)]
  have words (q : Nat) (v : UInt64) (le : q + 8 ≤ 32)
      (held : (Contract.writeWords run u0 (stateWords st)).readU64 (run + UInt64.ofNat q) = v) :
      u.readU64 (run + UInt64.ofNat q) = v := (before q le).trans held
  have z : (0 : UInt64) = UInt64.ofNat 0 := rfl
  have e8 : (8 : UInt64) = UInt64.ofNat 8 := rfl
  have e16 : (16 : UInt64) = UInt64.ofNat 16 := rfl
  have e24 : (24 : UInt64) = UInt64.ofNat 24 := rfl
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, fun k lt => ?_⟩, fun a ha => ?_⟩
  · rw [z]
    refine words 0 _ (by omega) ?_
    simp only [stateWords, Contract.writeWords, z, e8, e16, e24]
    rw [on.other _ _ (by omega) (by omega) (by omega), on.other _ _ (by omega) (by omega) (by omega),
      on.other _ _ (by omega) (by omega) (by omega), readU64_writeU64_same']
  · rw [e8]
    refine words 8 _ (by omega) ?_
    simp only [stateWords, Contract.writeWords, z, e8, e16, e24]
    rw [on.other _ _ (by omega) (by omega) (by omega), on.other _ _ (by omega) (by omega) (by omega),
      readU64_writeU64_same']
  · rw [e16]
    refine words 16 _ (by omega) ?_
    simp only [stateWords, Contract.writeWords, z, e8, e16, e24]
    rw [on.other _ _ (by omega) (by omega) (by omega), readU64_writeU64_same']
  · rw [e24]
    refine words 24 _ (by omega) ?_
    simp only [stateWords, Contract.writeWords, z, e8, e16, e24]
    rw [readU64_writeU64_same']
  · rw [show (32 : UInt64) = UInt64.ofNat 32 from rfl, keptWords 32 (by omega),
      on.other _ _ (by omega) (by omega) (by omega), readU64_writeU64_same']
  · rw [show (48 : UInt64) = UInt64.ofNat 48 from rfl, keptWords 48 (by omega), readU64_writeU64_same']
  · have : k < refs.length := by simpa using lt
    rw [keyWords k this]
    simp only [List.getElem_map]
  · rw [keyAbove a ha, on.above _ _ (by omega) ha, on.above _ _ (by omega) ha]
    simp only [stateWords, Contract.writeWords]
    rw [show (0 : UInt64) = UInt64.ofNat 0 from rfl, show (8 : UInt64) = UInt64.ofNat 8 from rfl,
      show (16 : UInt64) = UInt64.ofNat 16 from rfl, show (24 : UInt64) = UInt64.ofNat 24 from rfl,
      on.above _ _ (by omega) ha, on.above _ _ (by omega) ha, on.above _ _ (by omega) ha,
      on.above _ _ (by omega) ha]

/-! ### The passed accounts by their position `k` in `trailingEntries` -/

theorem passed_lt {k : Nat} (lt : k < (trailingEntries c ms sg n).length) : n + k < ms.length := by
  simp only [trailingEntries, List.length_map, List.length_drop, List.length_finRange] at lt
  omega

theorem passed_get {k : Nat} (lt : k < (trailingEntries c ms sg n).length) :
    (trailingEntries c ms sg n)[k] = trailingEntry c ms sg ⟨n + k, passed_lt lt⟩ := by
  simp only [trailingEntries, List.getElem_map, List.getElem_drop, List.getElem_finRange]
  rfl

theorem passed_small (bounds : AgaveTxBounds c ms sg ix) :
    ∀ e ∈ trailingEntries c ms sg n, e.acct.data.size < 2 ^ 64 := by
  intro e me
  obtain ⟨k, lt, rfl⟩ := List.mem_iff_getElem.mp me
  rw [passed_get lt]
  let b := HandlerContract.canonical (ix := ix) bounds Pubkey.zero
  have big := b.hB.2.1 (b.accMeta ⟨n + k, passed_lt lt⟩) (List.getElem_mem (passed_lt lt))
  change (b.acct ⟨n + k, passed_lt lt⟩).data.size < 2 ^ 64
  exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) big

/-- A passed account that is no repeat has a full record. -/
theorem passed_full (bounds : AgaveTxBounds c ms sg ix) {k : Nat} (lt : k < (trailingEntries c ms sg n).length)
    (first : (trailingEntries c ms sg n)[k].dup = false) :
    (HandlerContract.canonical (ix := ix) bounds pid).nonDup ⟨n + k, passed_lt lt⟩ = true := by
  have len_ : n + k < (txAccSpecs c ms sg).length := by rw [txAccSpecs_length]; exact passed_lt lt
  have spec_ := isDup_eq (c := c) (sg := sg) ⟨n + k, passed_lt lt⟩ len_
  rw [← passed_get lt, first] at spec_
  simp only [HandlerContract.canonical, spec_, Bool.not_false]

/-- What a turn of either loop finds, in every state that differs from the input on the stack only. -/
theorem passed_facts (bounds : AgaveTxBounds c ms sg ix) (count : n ≤ ms.length)
    (prefixFull : ∀ j : Fin n, (HandlerContract.canonical (ix := ix) bounds pid).nonDup (prefixIndex n count j) = true)
    (long : len.toNat ≤ ix.size) {h : Fin ms.length}
    (hFull : (HandlerContract.canonical (ix := ix) bounds pid).nonDup h = true)
    (inside : w.table.first.toNat + w.table.count.toNat * w.table.size.toNat ≤
      ((HandlerContract.canonical (ix := ix) bounds pid).acct h).data.size)
    {k : Nat} (lt : k < (trailingEntries c ms sg n).length) {u : SvmState}
    (uFrame : MemStackOr (HandlerContract.canonical (ix := ix) bounds pid).sPre u (fun _ => False)) :
    let b := HandlerContract.canonical (ix := ix) bounds pid
    let cur : Query.Cursor (Fin n) := trailingCursor b (prefixIndex n count) n
    Entry w (trailingInputs c ms sg ix pid (prefixIndex n count) n) (trailingEntries c ms sg n)[k] u
        (b.slotPtr (n + k)) (b.dataPtr h) cur.pid (b.acct h).data cur.slot ∧
      ((trailingEntries c ms sg n)[k].dup = false →
        AccountView.nextPassed (b.slotPtr (n + k)) u = .ok (b.slotPtr (n + (k + 1))) u) := by
  intro b cur
  have inMs := passed_lt lt
  have dec := decodeTrailing (l := len.toNat) b (prefixIndex n count) prefixFull (t := u) uFrame long n count
  have walks := (decodeTrailing (l := len.toNat) b (prefixIndex n count) prefixFull (t := u) uFrame long (n + k)
    (by omega)).restWalk
  have split : (trailingInputs c ms sg ix pid (prefixIndex n count) (n + k)).rest =
      (trailingEntries c ms sg n)[k] :: trailingEntries c ms sg (n + k + 1) := by
    change trailingEntries c ms sg (n + k) = _
    rw [passed_get lt]
    unfold trailingEntries
    rw [List.drop_eq_getElem_cons (by simpa using inMs), List.map_cons, List.getElem_finRange]
    rfl
  rw [split] at walks
  obtain ⟨marker, reads, _⟩ := walks
  have uMem : Mem b (fun j => (b.acct j).data) u := Mem.start uFrame
  refine ⟨⟨marker, fun nd => ?_, reads, fun nd => ?_, ⟨uMem.window hFull, inside⟩, ?_, fun r _ => ?_, ?_, fun r _ => ?_⟩, fun nd => ?_⟩
  · have info := b.slot_info (passed_full (pid := pid) bounds lt nd)
    rw [passed_get lt]
    exact ⟨info.1, Nat.lt_of_le_of_lt (Nat.le_add_right _ _) info.2.1⟩
  · have win := uMem.window (passed_full (pid := pid) bounds lt nd)
    rw [passed_get lt]
    exact win
  · exact dec.key .program trivial
  · exact dec.key (.account r.2) trivial
  · have info := b.slot_info hFull
    have after := b.disj_progId hFull
    have pid : cur.pid = b.progIdPtr := rfl
    have acc : ACC_MEM_LO.toNat = 0x400000000 := rfl
    rw [pid]
    omega
  · have full := prefixFull r.2
    have info := b.slot_info full
    have acc : ACC_MEM_LO.toNat = 0x400000000 := rfl
    have key : (AccountView.keyPtr (cur.slot r.2)).toNat = (b.slotPtr (prefixIndex n count r.2).val).toNat + 8 :=
      u64_add_toNat_noWrap (show (b.slotPtr (prefixIndex n count r.2).val).toNat + 8 < 2 ^ 64 by omega)
    rw [key]
    omega
  · have info := b.slot_info (passed_full (pid := pid) bounds lt nd)
    have high : (b.slotPtr (n + k)).toNat + (88 : UInt64).toNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) info.2.1
    rw [AccountView.nextPassed_bind]
    exact (LeanSVM.Verify.bind_ok_iff ..).mpr ⟨_, _, inputAddr_ok info.1 (by decide) high u,
      nextCursor_slot b uFrame inMs⟩

end LeanSVM.Verify.PassedWalk
