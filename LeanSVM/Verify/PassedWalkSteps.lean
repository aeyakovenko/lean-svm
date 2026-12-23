import LeanSVM.Verify.PassedWalkLoop
import LeanSVM.Verify.TransactionHandler

/-! The steps of `main` outside the two loops, and the words of the whole call as one write per account. -/
set_option autoImplicit false
namespace LeanSVM.Verify.PassedWalk
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.HandlerContract
  ConstructiveChainAuto LeanSVM.Verify.DslLifecycle LeanSVM.Verify.DslMultiWrite

variable {n : Nat} {len : UInt64} {la lr : Nat} {α γ δ ρ : Type} {w : Walk n len la lr α γ δ ρ}
  {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-! ### The keys of `backRefs` onto the stack -/

theorem saveKeys_ok {run : Ptr} (on : OnStack run) (slot : Fin n → AccountView) :
    ∀ (refs : List (UInt64 × Fin n)) (at_ : Nat) (s post : SvmState), at_ + 8 * refs.length ≤ 120 → 56 ≤ at_ →
      saveKeys slot refs (UInt64.ofNat at_) run s = .ok () post →
      (∀ (k : Nat) (lt : k < refs.length),
        post.readU64 (run + UInt64.ofNat (at_ + 8 * k)) = AccountView.keyPtr (slot refs[k].2)) ∧
      (∀ q, q + 8 ≤ at_ → post.readU64 (run + UInt64.ofNat q) = s.readU64 (run + UInt64.ofNat q)) ∧
      ∀ a : Ptr, STACK_MEM_HI.toNat ≤ a.toNat → post.mem a = s.mem a
  | [], _, _, _, _, _, ok => by
    cases ok
    exact ⟨fun _ lt => absurd lt (Nat.not_lt_zero _), fun _ _ => rfl, fun _ _ => rfl⟩
  | (off, i) :: rest, at_, s, post, room, low, ok => by
    rw [saveKeys] at ok
    obtain ⟨_, s1, store, tail1⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp ok
    have stored : storeU64 run (UInt64.ofNat at_) (AccountView.keyPtr (slot i)) s =
        .ok () (s.writeU64 (run + UInt64.ofNat at_) (AccountView.keyPtr (slot i))) := rfl
    rw [stored] at store
    cases store
    have here : at_ ≤ 112 := by
      simp only [List.length_cons] at room
      omega
    rw [show UInt64.ofNat at_ + 8 = UInt64.ofNat (at_ + 8) by rw [UInt64.ofNat_add]; rfl] at tail1
    obtain ⟨keys, others, above⟩ := saveKeys_ok on slot rest (at_ + 8) _ post
      (by simp only [List.length_cons] at room; omega) (by omega) tail1
    refine ⟨fun k lt => ?_, fun q le => ?_, fun a ha => (above a ha).trans (on.above _ _ here ha)⟩
    · cases k with
      | zero =>
        rw [Nat.mul_zero, Nat.add_zero, others at_ (Nat.le_refl _), readU64_writeU64_same']
        rfl
      | succ k =>
        rw [show at_ + 8 * (k + 1) = at_ + 8 + 8 * k by omega]
        exact keys k (by simpa using lt)
    · rw [others q (by omega), on.other _ _ here (by omega) (by omega)]

/-! ### The sums over the table -/

theorem sumAll_ok {s post : SvmState} {head : Ptr} {T : ByteArray} (held : Records w s head T) :
    ∀ (offs : List UInt64), (∀ off ∈ offs, off.toNat + 8 ≤ w.table.size.toNat) →
      ∀ (k : List UInt64 → SolanaM Unit), sumAll (head + w.table.first) w.table.size w.table.count offs
          k s = .ok () post →
      ∃ sums : List UInt64, offs.mapM (fun off =>
          let v := ((List.range w.table.count.toNat).map fun j =>
            (byteArrayReadU64 T (w.recAt j + off.toNat)).toNat).sum
          if v < 2 ^ 64 then (.ok (UInt64.ofNat v) : Except UInt64 UInt64) else .error Err.arithmeticOverflow)
              = .ok sums ∧
        k sums s = .ok () post
  | [], _, k, ok => ⟨[], rfl, ok⟩
  | off :: rest, fits, k, ok => by
    rw [sumAll] at ok
    obtain ⟨v, s1, summed, tail1⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp ok
    have fit := fits off List.mem_cons_self
    have read : ∀ i : UInt64, i.toNat < w.table.count.toNat →
        loadU64 (head + w.table.first + off + i * w.table.size) 0 s =
          .ok (UInt64.ofNat (byteArrayReadU64 T (w.recAt i.toNat + off.toNat)).toNat) s ∧
          (byteArrayReadU64 T (w.recAt i.toNat + off.toNat)).toNat < 2 ^ 64 := by
      intro i lt
      refine ⟨?_, (byteArrayReadU64 T _).toNat_lt⟩
      obtain ⟨le, at_⟩ := held.field i off lt 8 fit
      rw [(TxForward.fwd_loadU64 _ _ s).run, UInt64.ofNat_toNat, UInt64.add_zero,
        show head + w.table.first + off + i * w.table.size = head + w.table.first + i * w.table.size + off by
          rw [UInt64.add_assoc, UInt64.add_comm off, ← UInt64.add_assoc],
        at_, held.window.word _ le]
    obtain ⟨same, total⟩ := sumWords_run (fun j => (byteArrayReadU64 T (w.recAt j + off.toNat)).toNat) read summed
    rw [same] at tail1
    obtain ⟨sums, mapped, done⟩ := sumAll_ok held rest (fun o m => fits o (List.mem_cons_of_mem _ m))
      (fun l => k (v :: l)) tail1
    refine ⟨v :: sums, ?_, done⟩
    have small : ((List.range w.table.count.toNat).map fun j =>
        (byteArrayReadU64 T (w.recAt j + off.toNat)).toNat).sum < 2 ^ 64 := total ▸ v.toNat_lt
    have value : UInt64.ofNat ((List.range w.table.count.toNat).map fun j =>
        (byteArrayReadU64 T (w.recAt j + off.toNat)).toNat).sum = v := by
      rw [← total, UInt64.ofNat_toNat]
    rw [List.mapM_cons]
    simp only [small, ↓reduceIte, value]
    rw [mapped]
    rfl

/-! ### The words as one write per account -/

theorem Mem.writeN {b : TxSlotBundle c ms sg ix pid ms.length} :
    ∀ (k : Nat) (idx : Fin k → Fin ms.length) (fs : Fin k → Contract.Words) (D : Fin ms.length → ByteArray)
      (s : SvmState), Mem b D s → (∀ i, b.nonDup (idx i) = true) → (∀ i j, idx i = idx j → i = j) →
      (∀ i, Contract.Fits (D (idx i)).size (fs i)) →
      ∃ D' : Fin ms.length → ByteArray,
        Mem b D' (writeWordsN k (fun i => b.dataPtr (idx i)) fs s) ∧
        (∀ i, D' (idx i) = applyWordsBytes (D (idx i)) (fs i)) ∧
        (∀ j, (∀ i, j ≠ idx i) → D' j = D j) ∧
        ∀ a : Ptr, a.toNat < STACK_MEM_HI.toNat → (writeWordsN k (fun i => b.dataPtr (idx i)) fs s).mem a = s.mem a
  | 0, _, _, D, _, m, _, _, _ => ⟨D, m, fun i => i.elim0, fun _ _ => rfl, fun _ _ => rfl⟩
  | k + 1, idx, fs, D, s, m, full, inj, fits => by
    have first := m.write (full 0) (fits 0)
    have apart : ∀ i : Fin k, idx i.succ ≠ idx 0 := fun i eq => Fin.succ_ne_zero i (inj _ _ eq)
    obtain ⟨D', m', each, rest, low⟩ := Mem.writeN k (fun i => idx i.succ) (fun i => fs i.succ) _ _ first
      (fun i => full _) (fun i j eq => Fin.succ_inj.mp (inj _ _ eq))
      (fun i => by simp only [apart i, ↓reduceIte]; exact fits _)
    refine ⟨D', m', fun i => ?_, fun j away => ?_, fun a ha => ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) i
      · rw [rest (idx 0) (fun i => (apart i).symm)]
        simp only [↓reduceIte]
      · rw [each i]
        simp only [apart i, ↓reduceIte]
    · rw [rest j (fun i => away i.succ)]
      simp only [away 0, ↓reduceIte]
    · exact (low a ha).trans (write_below (full 0) (by rw [← m.size]; exact fits 0) s a ha)

/-- Two states with the same account data, both as serialized elsewhere, agree above the stack. -/
theorem Mem.agree {b : TxSlotBundle c ms sg ix pid ms.length} {D : Fin ms.length → ByteArray} {s t : SvmState}
    (hs : Mem b D s) (ht : Mem b D t) (a : Ptr) (above : STACK_MEM_HI.toNat ≤ a.toNat) : s.mem a = t.mem a := by
  by_cases inside : DataRegion b a
  · obtain ⟨j, full, lo, hi⟩ := inside
    have bytes : readByteArray s (b.dataPtr j) (b.acct j).data.size =
        readByteArray t (b.dataPtr j) (b.acct j).data.size := (hs.data j full).trans (ht.data j full).symm
    have at_ : b.dataPtr j + UInt64.ofNat (a.toNat - (b.dataPtr j).toNat) = a := by
      apply UInt64.toNat_inj.mp
      have := a.toNat_lt
      rw [u64_add_ofNat_toNat_noWrap (by omega)]
      omega
    have off : a.toNat - (b.dataPtr j).toNat < (b.acct j).data.size := by omega
    have eq := congrArg (fun d => byteArrayRead d (a.toNat - (b.dataPtr j).toNat)) bytes
    simp only [byteArrayRead_readByteArray _ _ _ _ off, at_] at eq
    exact eq
  · have out : ¬ stackOrRegion (DataRegion b) a := fun h => h.elim (fun below => Nat.not_le.mpr below above) inside
    exact (hs.rest a out).trans (ht.rest a out).symm

end LeanSVM.Verify.PassedWalk
