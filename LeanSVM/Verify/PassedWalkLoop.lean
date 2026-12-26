import LeanSVM.Verify.PassedWalkWrite

/-! The two loops over the passed accounts, against the two folds of `Walk.eval`. -/
set_option autoImplicit false
namespace LeanSVM.Verify.PassedWalk
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.HandlerContract
  ConstructiveChainAuto LeanSVM.Verify.DslLifecycle

variable {n : Nat} {len : UInt64} {la lr : Nat} {α γ δ ρ : Type} {w : Walk n len la lr α γ δ ρ}

/-- Account writes do not touch a record's duplicate marker. -/
theorem Mem.marker {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {b : TxSlotBundle c ms sg ix pid ms.length} {D : Fin ms.length → ByteArray} {s : SvmState} (m : Mem b D s)
    {j : Fin ms.length} (full : b.nonDup j = true) : s.readU8 (b.slotPtr j) = b.sPre.readU8 (b.slotPtr j) := by
  have hdr := header_span (b := b) full
  have apart := header_apart (b := b) full
  have one : SpanValid (b.slotPtr j) 1 := ⟨hdr.1, by
    have := hdr.2
    change (b.slotPtr j.val).toNat + 88 < 2 ^ 64 at this
    change (b.slotPtr j.val).toNat + 1 < 2 ^ 64
    omega⟩
  have := m.rest.readU8_outside one (off := 0) (by decide) fun inside => ?_
  · rwa [u64_add_0] at this
  · rw [u64_add_0] at inside
    exact apart _ (Nat.le_refl _) (by omega) inside

/-- A full account's `next` pointer comes from its own record, which account writes do not touch. -/
theorem Mem.next {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {b : TxSlotBundle c ms sg ix pid ms.length} {D : Fin ms.length → ByteArray} {s : SvmState} (m : Mem b D s)
    {j : Fin ms.length} (full : b.nonDup j = true) :
    AccountView.nextPassed (b.slotPtr j) s = .ok (b.slotPtr (j.val + 1)) s := by
  have hdr := header_span (b := b) full
  have apart := header_apart (b := b) full
  have marker := m.marker full
  have size : s.readU64 (b.slotPtr j + ABI.accDataLenOffset) = b.sPre.readU64 (b.slotPtr j + ABI.accDataLenOffset) := by
    refine m.rest.readU64_outside hdr (off := ABI.accDataLenOffset) (by decide) fun x hx => ?_
    have room : (b.slotPtr j + ABI.accDataLenOffset).toNat = (b.slotPtr j).toNat + 80 := by
      have := hdr.2
      change (b.slotPtr j.val).toNat + 88 < 2 ^ 64 at this
      refine u64_add_toNat_noWrap ?_
      change (b.slotPtr j.val).toNat + 80 < 2 ^ 64
      omega
    unfold inSpan at hx
    rw [room, show (8 : UInt64).toNat = 8 from rfl] at hx
    exact apart x (by omega) (by omega)
  have pre := (nextCursor_ok_iff ..).mp (b.nextCursor_at j.isLt)
  have low : (0x400000000 : UInt64).toNat ≤ (b.slotPtr j).toNat := (b.slot_info full).1
  have high : (b.slotPtr j).toNat + (88 : UInt64).toNat < 2 ^ 64 := by
    have := (b.slot_info full).2.1
    change (b.slotPtr j.val).toNat + 88 < 2 ^ 64
    omega
  rw [AccountView.nextPassed_bind]
  refine (LeanSVM.Verify.bind_ok_iff ..).mpr ⟨_, _, inputAddr_ok low (by decide) high s, ?_⟩
  refine (nextCursor_ok_iff ..).mpr ⟨rfl, ?_⟩
  rw [pre.2, marker, size]

/-- The ids of `es` rise from above `last`. -/
def Rise (w : Walk n len la lr α γ δ ρ) (last : UInt64) (es : List TrailEntry) : Prop :=
  (∀ e ∈ es, last.toNat < (w.idOf e).toNat) ∧ (es.map w.idOf).Pairwise (fun a b => a.toNat < b.toNat)

theorem Rise.rising {es : List TrailEntry} (h : Rise w 0 es) : w.rising es = true := by
  unfold Walk.rising
  rw [Bool.and_eq_true]
  refine ⟨List.all_eq_true.mpr fun id mem => ?_, decide_eq_true h.2⟩
  obtain ⟨e, me, rfl⟩ := List.mem_map.mp mem
  have := h.1 e me
  exact bne_iff_ne.mpr fun zero => by rw [zero] at this; exact Nat.lt_irrefl _ this

private theorem drop_head {β : Type} {es : List β} {k : Nat} (lt : k < es.length) :
    es.drop k = es[k] :: es.drop (k + 1) := List.drop_eq_getElem_cons lt

theorem lookLoop_ok (wf : w.WellFormed) {x : Query.Inputs (Fin n)} {es : List TrailEntry} {t0 : SvmState}
    {ptr : Nat → Ptr} {head run pidPtr : Ptr} {T : ByteArray} {slot : Fin n → Ptr} {count : UInt64}
    (on : OnStack run) (all : count.toNat = es.length) (small : ∀ e ∈ es, e.acct.data.size < 2 ^ 64)
    (facts : ∀ (k : Nat) (lt : k < es.length) (u : SvmState),
      (∀ a : Ptr, STACK_MEM_HI.toNat ≤ a.toNat → u.mem a = t0.mem a) →
      Entry w x es[k] u (ptr k) head pidPtr T slot ∧ (es[k].dup = false → AccountView.nextPassed (ptr k) u = .ok (ptr (k + 1)) u)) :
    ∀ (m k : Nat) (i last : UInt64) (S : State) (t post : SvmState), es.length - k = m → i.toNat = k → k ≤ es.length →
      Block t run S last pidPtr (w.backRefs.map fun r => AccountView.keyPtr (slot r.2)) →
      (∀ a : Ptr, STACK_MEM_HI.toNat ≤ a.toNat → t.mem a = t0.mem a) →
      lookLoop w (ptr k) (head + w.table.first) run count i t = .ok () post →
      (∀ e ∈ es.drop k, w.admit x e = .ok ()) ∧ Rise w last (es.drop k) ∧ ∃ (S' : State) (last' : UInt64),
        (es.drop k).foldlM (w.lookOne T) S = .ok S' ∧
        Block post run S' last' pidPtr (w.backRefs.map fun r => AccountView.keyPtr (slot r.2)) ∧
        ∀ a : Ptr, STACK_MEM_HI.toNat ≤ a.toNat → post.mem a = t0.mem a := by
  intro m
  induction m with
  | zero =>
    intro k i last S t post hm hi hk blk same ok
    have done : i ≥ count := UInt64.le_iff_toNat_le.mpr (by omega)
    rw [lookLoop, dite_eq_left done] at ok
    cases ok
    rw [List.drop_eq_nil_of_le (by omega)]
    exact ⟨fun _ h => (nomatch h), ⟨fun _ h => (nomatch h), List.Pairwise.nil⟩, S, last, rfl, blk, same⟩
  | succ m ih =>
    intro k i last S t post hm hi hk blk same ok
    have lt : k < es.length := by omega
    have more : ¬ i ≥ count := fun h => by have := UInt64.le_iff_toNat_le.mp h; omega
    have step : (i + 1).toNat = k + 1 := by
      have := count.toNat_lt
      rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega), hi]
    rw [lookLoop, dite_eq_right more] at ok
    obtain ⟨_, t1, body, tail1⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp ok
    obtain ⟨admitted, rises, S1, looked, blk1, same1⟩ := lookBody_ok wf on blk
      (fun u keep => (facts k lt u fun a ha => (keep a ha).trans (same a ha)).1)
      (small _ (List.getElem_mem lt)) body
    have same' : ∀ a : Ptr, STACK_MEM_HI.toNat ≤ a.toNat → t1.mem a = t0.mem a :=
      fun a ha => (same1 a ha).trans (same a ha)
    obtain ⟨next_, t2, move, tail2⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp tail1
    have full : (es[k]).dup = false := by
      cases d : (es[k]).dup with
      | false => rfl
      | true =>
        unfold Walk.admit at admitted
        dsimp only at admitted
        rw [d] at admitted
        cases admitted
    rw [(facts k lt t1 same').2 full] at move
    cases move
    obtain ⟨admits, rest, S2, last2, folded, blk2, same2⟩ :=
      ih (k + 1) (i + 1) (w.idOf es[k]) S1 t1 post (by omega) step (by omega) blk1 same' tail2
    rw [drop_head lt]
    refine ⟨fun e me => ?_, ⟨fun e me => ?_, ?_⟩, S2, last2, ?_, blk2, same2⟩
    · rcases List.mem_cons.mp me with rfl | later
      · exact admitted
      · exact admits e later
    · rcases List.mem_cons.mp me with rfl | later
      · exact rises
      · exact Nat.lt_trans rises (rest.1 e later)
    · rw [List.map_cons, List.pairwise_cons]
      refine ⟨fun id me => ?_, rest.2⟩
      obtain ⟨e, inRest, rfl⟩ := List.mem_map.mp me
      exact rest.1 e inRest
    · rw [List.foldlM_cons, looked]
      exact folded

/-- What pass 2 has done with the passed accounts from position `k` on. -/
structure Written {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c ms sg ix pid ms.length) (w : Walk n len la lr α γ δ ρ) (h : Fin ms.length)
    (es : List TrailEntry) (index : Nat → Fin ms.length) (k : Nat) (g g' : Walk.Done)
    (D D' : Fin ms.length → ByteArray) (avs : List Contract.Words) (rvs : Contract.Words) : Prop where
  count : avs.length = es.length - k
  passed : g'.passed = g.passed ++ ((es.drop k).map (·.key)).zip avs
  head : g'.head = g.head ++ rvs
  table : g'.table = applyWordsBytes g.table rvs
  headFits : Contract.Fits (b.acct h).data.size rvs
  account : ∀ (p : Nat) (_ : k ≤ p) (lt : p < es.length) (la_ : p - k < avs.length),
    D' (index p) = applyWordsBytes es[p].acct.data avs[p - k] ∧ Contract.Fits es[p].acct.data.size avs[p - k]
  table_ : D' h = g'.table
  others : ∀ j, j ≠ h → (∀ p, k ≤ p → p < es.length → j ≠ index p) → D' j = D j

theorem writeLoop_ok {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {b : TxSlotBundle c ms sg ix pid ms.length} (wf : w.WellFormed) {es : List TrailEntry}
    {index : Nat → Fin ms.length} {h : Fin ms.length} {run pidPtr : Ptr} {keys : List Ptr} {count : UInt64}
    (on : OnStack run) (few : keys.length ≤ 8) (all : count.toNat = es.length) (tableFull : b.nonDup h = true)
    (inside : w.table.first.toNat + w.table.count.toNat * w.table.size.toNat ≤ (b.acct h).data.size)
    (full : ∀ p, p < es.length → b.nonDup (index p) = true) (apart : ∀ p, p < es.length → index p ≠ h)
    (distinct : ∀ p q, p < es.length → q < es.length → index p = index q → p = q)
    (step_ : ∀ p, p < es.length → (index (p + 1)).val = (index p).val + 1 ∨ p + 1 = es.length)
    (key : ∀ (p : Nat) (lt : p < es.length), es[p].key = b.key (index p))
    (size : ∀ e ∈ es, la ≤ e.acct.data.size) :
    ∀ (m k : Nat) (i last : UInt64) (g : Walk.Done) (D : Fin ms.length → ByteArray) (s post : SvmState),
      es.length - k = m → i.toNat = k → k ≤ es.length →
      Block s run g.state last pidPtr keys → Mem b D s → D h = g.table →
      (∀ (p : Nat), k ≤ p → ∀ lt : p < es.length, D (index p) = es[p].acct.data) →
      ∀ cur : Ptr, (k < es.length → cur = b.slotPtr (index k).val) →
      writeLoop w cur (b.dataPtr h + w.table.first) run count i s = .ok () post →
      ∃ (g' : Walk.Done) (D' : Fin ms.length → ByteArray) (avs : List Contract.Words) (rvs : Contract.Words),
        (es.drop k).foldlM w.writeStep g = .ok g' ∧ Written b w h es index k g g' D D' avs rvs ∧
        Mem b D' post ∧ Block post run g'.state last pidPtr keys := by
  intro m
  induction m with
  | zero =>
    intro k i last g D s post hm hi hk blk mem table unwritten cur at_ ok
    have done : i ≥ count := UInt64.le_iff_toNat_le.mpr (by omega)
    rw [writeLoop, dite_eq_left done] at ok
    cases ok
    refine ⟨g, D, [], [], by rw [List.drop_eq_nil_of_le (by omega)]; rfl, ?_, mem, blk⟩
    refine ⟨by simp; omega, ?_, by simp, rfl, fun _ h => (nomatch h), fun p le lt _ => by omega, table,
      fun _ _ _ => rfl⟩
    rw [List.drop_eq_nil_of_le (by omega)]
    simp
  | succ m ih =>
    intro k i last g D s post hm hi hk blk mem table unwritten cur at_ ok
    have lt : k < es.length := by omega
    have more : ¬ i ≥ count := fun h => by have := UInt64.le_iff_toNat_le.mp h; omega
    have next_i : (i + 1).toNat = k + 1 := by
      have := count.toNat_lt
      rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega), hi]
    rw [writeLoop, dite_eq_right more, at_ lt] at ok
    obtain ⟨_, s1, body, tail1⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp ok
    obtain ⟨g1, av, rv, stepped, passed1, head1, table1, fitA, fitR, mem1, blk1⟩ :=
      writeBody_ok wf on few blk mem (full k lt) tableFull (apart k lt) (key k lt) (unwritten k (Nat.le_refl _) lt)
        (size _ (List.getElem_mem lt)) table (by rw [mem.size]; exact inside) body
    obtain ⟨next_, s2, move, tail2⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp tail1
    rw [mem1.next (full k lt)] at move
    cases move
    have later (p : Nat) (le : k + 1 ≤ p) (lp : p < es.length) : index p ≠ index k := fun eq => by
      have := distinct p k lp lt eq
      omega
    obtain ⟨g2, D2, avs, rvs, folded, rest, mem2, blk2⟩ := ih (k + 1) (i + 1) last g1 _ s1 post (by omega) next_i
      (by omega) blk1 mem1 (by simp) (fun p le lp => by
        simp only [apart p lp, later p le lp, ↓reduceIte]
        exact unwritten p (by omega) lp) _ (fun lk => by
        rcases step_ k lt with adj | last_
        · rw [adj]
        · omega) tail2
    refine ⟨g2, D2, av :: avs, rv ++ rvs, ?_, ?_, mem2, blk2⟩
    · rw [drop_head lt, List.foldlM_cons, stepped]
      exact folded
    refine ⟨?_, ?_, ?_, ?_, ?_, fun p le lp la_ => ?_, rest.table_, fun j jh away => ?_⟩
    · rw [List.length_cons, rest.count]
      omega
    · rw [rest.passed, passed1, drop_head lt, List.map_cons, List.zip_cons_cons, List.append_assoc]
      rfl
    · rw [rest.head, head1, List.append_assoc]
    · rw [rest.table, table1, applyWordsBytes_append]
    · intro f mf
      rcases List.mem_append.mp mf with mf | mf
      · exact fitR f mf
      · exact rest.headFits f mf
    · by_cases here : p = k
      · subst here
        have zero : p - p = 0 := Nat.sub_self p
        simp only [zero, List.getElem_cons_zero]
        refine ⟨?_, fitA⟩
        rw [rest.others (index p) (apart p lp) (fun q le_ lq eq => later q le_ lq eq.symm)]
        simp only [apart p lp, ↓reduceIte]
      · have le' : k + 1 ≤ p := by omega
        have shift : p - k = (p - (k + 1)) + 1 := by omega
        have la' : p - (k + 1) < avs.length := by
          rw [rest.count]
          omega
        have both := rest.account p le' lp la'
        simp only [shift, List.getElem_cons_succ]
        exact both
    · rw [rest.others j jh (fun q le_ lq => away q (by omega) lq)]
      simp only [jh, away k (Nat.le_refl _) lt, ↓reduceIte]

end LeanSVM.Verify.PassedWalk
