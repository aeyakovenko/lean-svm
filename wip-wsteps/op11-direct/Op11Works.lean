import Op11Direct
import LeanSVM.Verify.OfferCallDirect

/-! Op 11's `work` does what `perAnswer.step` says. -/
set_option autoImplicit false
namespace Op11Direct
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.OfferCall
open LeanSVM.Verify.DslArith LeanSVM.Verify.Query Percolator Percolator.Core.Impl

/-! ### The calculation -/

/-- `body` after its loads: the values of the words of its input. -/
def bodyCalc (s : SvmState) (i : Ptr) : Scalar Filled :=
  fillCalc (s.readU64 (i + 416) >>> 32) (s.readU64 (i + 480)) (s.readU64 (i + 488)) (s.readU64 (i + 496))
    (s.readU64 (i + 504))
    ⟨s.readU64 (i + 0), s.readU64 (i + 8), s.readU64 (i + 16), s.readU64 (i + 24), s.readU64 (i + 32),
      s.readU64 (i + 40), s.readU64 (i + 80), s.readU64 (i + 88), s.readU64 (i + 96), s.readU64 (i + 104),
      s.readU64 (i + 128), s.readU64 (i + 136), s.readU64 (i + 144), s.readU64 (i + 320), s.readU64 (i + 328),
      s.readU64 (i + 336), s.readU64 (i + 344), s.readU64 (i + 352), s.readU64 (i + 368), s.readU64 (i + 376),
      s.readU64 (i + 384), s.readU64 (i + 400), s.readU64 (i + 408)⟩
    (positionOf (posOf (s.readU64 (i + 160)) (s.readU64 (i + 168)) (s.readU64 (i + 176)) (s.readU64 (i + 184))
      (s.readU64 (i + 192)) (s.readU64 (i + 200)) (s.readU64 (i + 208))))
    (positionOf (posOf (s.readU64 (i + 240)) (s.readU64 (i + 248)) (s.readU64 (i + 256)) (s.readU64 (i + 264))
      (s.readU64 (i + 272)) (s.readU64 (i + 280)) (s.readU64 (i + 288))))

def posWords (at_ : UInt64) (x : TradeFill.Position) : Contract.Words :=
  [(at_, 1 + TradeFill.pick x.long 256 (TradeFill.pick x.short 512 0)), (at_ + 8, x.long + x.short),
    (at_ + 16, x.entryK), (at_ + 24, x.unpaid), (at_ + 32, x.mm), (at_ + 40, x.im), (at_ + 48, x.lock)]

/-- What `body` stores. -/
def outWords (v : Filled) : Contract.Words :=
  [(0, v.book.long.contracts), (8, v.book.long.units), (16, v.book.short.contracts), (24, v.book.short.units),
    (32, v.book.pool.cash), (40, v.book.pool.insurance), (48, v.book.pool.owed), (56, v.book.pool.lent),
    (64, v.book.openLegs), (72, v.book.fees), (80, v.book.premium)] ++
  posWords 160 v.a ++ posWords 240 v.b ++
  [(320, v.n.debt), (328, v.n.freed), (336, v.n.gets), (344, v.n.pays), (352, if v.n.needsInitial then 1 else 0),
    (360, v.k.debt), (368, v.k.freed), (376, v.k.gets), (384, v.k.pays), (392, if v.k.needsInitial then 1 else 0),
    (400, v.credA), (408, v.credB)]

theorem body_run (i o : Ptr) (s : SvmState) :
    body i o s = ((bodyCalc s i).run >>= fun v => fun t => .ok () (Contract.writeWords o t (outWords v))) s := rfl

/-! ### The sums -/

/-- The state after the step, from the state before it and what the fill gives. -/
def summed (s : St) (v : Filled) : St :=
  ⟨s.dT + v.n.debt, s.fT + v.n.freed, s.gT + v.n.gets, s.pT + v.n.pays, s.aT + (if v.n.needsInitial then 1 else 0),
    s.dM + v.k.debt, s.fM + v.k.freed, s.gM + v.k.gets, s.pM + v.k.pays, s.aM + (if v.k.needsInitial then 1 else 0),
    s.credT + v.credA, s.credM + v.credB⟩

def Room (s : St) (v : Filled) : Prop :=
  s.dT.toNat + v.n.debt.toNat < 2 ^ 64 ∧ s.fT.toNat + v.n.freed.toNat < 2 ^ 64 ∧
  s.gT.toNat + v.n.gets.toNat < 2 ^ 64 ∧ s.pT.toNat + v.n.pays.toNat < 2 ^ 64 ∧
  s.aT.toNat + (if v.n.needsInitial then 1 else 0 : UInt64).toNat < 2 ^ 64 ∧
  s.dM.toNat + v.k.debt.toNat < 2 ^ 64 ∧ s.fM.toNat + v.k.freed.toNat < 2 ^ 64 ∧
  s.gM.toNat + v.k.gets.toNat < 2 ^ 64 ∧ s.pM.toNat + v.k.pays.toNat < 2 ^ 64 ∧
  s.aM.toNat + (if v.k.needsInitial then 1 else 0 : UInt64).toNat < 2 ^ 64 ∧
  s.credT.toNat + v.credA.toNat < 2 ^ 64 ∧ s.credM.toNat + v.credB.toNat < 2 ^ 64

private theorem add_eval (a b : UInt64) :
    (checkedAdd a b).eval = if a.toNat + b.toNat < 2 ^ 64 then .ok (a + b) else .error Err.arithmeticOverflow := rfl

private theorem add_then {β : Type} (a b : UInt64) (f : UInt64 → Scalar β) {P : Prop} [Decidable P] (r : β)
    (rest : (P → (f (a + b)).eval = .ok r) ∧ (¬P → ∃ e, (f (a + b)).eval = .error e)) :
    (a.toNat + b.toNat < 2 ^ 64 ∧ P → (checkedAdd a b >>= f).eval = .ok r) ∧
    (¬(a.toNat + b.toNat < 2 ^ 64 ∧ P) → ∃ e, (checkedAdd a b >>= f).eval = .error e) := by
  rw [Scalar.eval_bind, add_eval]
  by_cases h : a.toNat + b.toNat < 2 ^ 64
  · rw [ite_eq_left h]
    exact ⟨fun both => rest.1 both.2, fun no => rest.2 fun p => no ⟨h, p⟩⟩
  · rw [ite_eq_right h]
    exact ⟨fun both => absurd both.1 h, fun _ => ⟨_, rfl⟩⟩

private theorem add_last {β : Type} (a b : UInt64) (f : UInt64 → Scalar β) (r : β) (rest : (f (a + b)).eval = .ok r) :
    (a.toNat + b.toNat < 2 ^ 64 → (checkedAdd a b >>= f).eval = .ok r) ∧
    (¬a.toNat + b.toNat < 2 ^ 64 → ∃ e, (checkedAdd a b >>= f).eval = .error e) := by
  rw [Scalar.eval_bind, add_eval]
  by_cases h : a.toNat + b.toNat < 2 ^ 64
  · rw [ite_eq_left h]
    exact ⟨fun _ => rest, fun no => absurd h no⟩
  · rw [ite_eq_right h]
    exact ⟨fun yes => absurd yes h, fun _ => ⟨_, rfl⟩⟩

theorem stepCalc_eval (s : St) (o : Order) (w : Mkt) (x y : TradeFill.Position) (v : Filled)
    (fill : (fillCalc (s.aM >>> 32) o.buyerOnly.toUInt64 o.sellerOnly.toUInt64 o.qty o.price w x y).eval = .ok v) :
    (Room s v → (stepCalc s o w x y).eval = .ok ⟨v, summed s v⟩) ∧
    (¬Room s v → ∃ e, (stepCalc s o w x y).eval = .error e) := by
  unfold stepCalc Room
  rw [Scalar.eval_bind, fill]
  refine add_then _ _ _ _ (add_then _ _ _ _ (add_then _ _ _ _ (add_then _ _ _ _ (add_then _ _ _ _
    (add_then _ _ _ _ (add_then _ _ _ _ (add_then _ _ _ _ (add_then _ _ _ _ (add_then _ _ _ _
    (add_then _ _ _ _ (add_last _ _ _ _ ?_)))))))))))
  rfl

/-! ### `work` -/

/-- The words that `stepWork` brings into its room. -/
def inWords (s : SvmState) (run leg d rt rm : Ptr) : Contract.Words :=
  copied s d [(304, 0), (320, 8), (336, 16), (312, 24), (328, 32), (344, 40), (360, 80), (368, 88), (376, 96),
    (384, 104), (352, 128), (400, 136), (296, 144), (280, 320), (208, 328), (216, 336), (256, 344), (0, 352),
    (232, 368), (248, 376), (240, 384), (288, 400), (264, 408)] ++
  copied s run [(264, 416)] ++
  copied s rt [(0, 160), (48, 168), (56, 176), (64, 184), (72, 192), (80, 200), (88, 208)] ++
  copied s rm [(0, 240), (48, 248), (56, 256), (64, 264), (72, 272), (80, 280), (88, 288)] ++
  [(480, (s.readU8 (leg + 0)).toUInt64), (488, (s.readU8 (leg + 1)).toUInt64), (496, s.readU64 (leg + 2)),
    (504, s.readU64 (leg + 10))]

theorem calcF_is : calcF = body := by
  funext i o
  exact LeanSVM.Verify.DslEvent.verifiedBody_eq ..

/-- Writes into the first `m` bytes at `p` leave a word that lies outside them. -/
theorem kept64 (p q : Ptr) (m : Nat) (fit : p.toNat + m < 2 ^ 64) (small : q.toNat + 8 < 2 ^ 64)
    (apart : q.toNat + 8 ≤ p.toNat ∨ p.toNat + m ≤ q.toNat) (fs : Contract.Words)
    (inside : ∀ f ∈ fs, f.1.toNat + 8 ≤ m) (s : SvmState) :
    (Contract.writeWords p s fs).readU64 q = s.readU64 q := by
  refine LeanSVM.Verify.DslStageCheckKit.writeWords_readU64_outside p s fs q (by omega) (fun f at_ => ?_) (fun f
    at_ => ?_)
  · have := inside f at_
    have : (p + f.1).toNat = p.toNat + f.1.toNat := u64_add_toNat_noWrap (by omega)
    omega
  · have := inside f at_
    have : (p + f.1).toNat = p.toNat + f.1.toNat := u64_add_toNat_noWrap (by omega)
    unfold spansDisjoint
    have eight : (8 : UInt64).toNat = 8 := rfl
    omega

theorem kept8 (p q : Ptr) (m : Nat) (fit : p.toNat + m < 2 ^ 64)
    (apart : q.toNat < p.toNat ∨ p.toNat + m ≤ q.toNat) (fs : Contract.Words)
    (inside : ∀ f ∈ fs, f.1.toNat + 8 ≤ m) (s : SvmState) :
    (Contract.writeWords p s fs).readU8 q = s.readU8 q := by
  have same := LeanSVM.Verify.DslCreateRecord.writeWords_outside (p := p) (x := q) (n := m) fit
    (show ¬ inSpanNat p m q by unfold inSpanNat; omega) fs s inside
  unfold SvmState.readU8
  rw [same]

theorem copied_kept (p src : Ptr) (m n : Nat) (fit : p.toNat + m < 2 ^ 64) (small : src.toNat + n < 2 ^ 64)
    (apart : src.toNat + n ≤ p.toNat ∨ p.toNat + m ≤ src.toNat) (fs : Contract.Words)
    (inside : ∀ f ∈ fs, f.1.toNat + 8 ≤ m) (s : SvmState) (l : List (UInt64 × UInt64))
    (reads : ∀ w ∈ l, w.1.toNat + 8 ≤ n) : copied (Contract.writeWords p s fs) src l = copied s src l := by
  refine List.map_congr_left fun w at_ => ?_
  have := reads w at_
  have : (src + w.1).toNat = src.toNat + w.1.toNat := u64_add_toNat_noWrap (by omega)
  exact congrArg (Prod.mk w.2) (kept64 p _ m fit (by omega) (by omega) fs inside s)

private theorem write_word (s : SvmState) (p : Ptr) (a : UInt64) : InMemory.write s p a = s.writeU64 (p + 0) a := rfl

private theorem write_pair {α β : Type} [InMemory α] [InMemory β] (s : SvmState) (p : Ptr) (x : α × β) :
    InMemory.write s p x = InMemory.write (InMemory.write s p x.1) (p + InMemory.size α) x.2 := rfl

private theorem read_word (s : SvmState) (p : Ptr) : InMemory.read (α := UInt64) s p = s.readU64 (p + 0) := rfl

private theorem read_pair {α β : Type} [InMemory α] [InMemory β] (s : SvmState) (p : Ptr) :
    InMemory.read (α := α × β) s p = (InMemory.read s p, InMemory.read s (p + InMemory.size α)) := rfl

private theorem size_word : InMemory.size UInt64 = 8 := rfl

private abbrev Words12 := UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 ×
  UInt64 × UInt64

theorem store_state (run : Ptr) (x : St) (s : SvmState) :
    InMemory.store (run + 192) x s = .ok () (Contract.writeWords run s
      [(192, x.dT), (200, x.fT), (208, x.gT), (216, x.pT), (224, x.aT), (232, x.dM), (240, x.fM), (248, x.gM),
        (256, x.pM), (264, x.aM), (272, x.credT), (280, x.credM)]) := by
  have tuple : InMemory.write s (run + 192) x = InMemory.write (α := Words12) s (run + 192)
      (x.dT, x.fT, x.gT, x.pT, x.aT, x.dM, x.fM, x.gM, x.pM, x.aM, x.credT, x.credM) := rfl
  rw [InMemory.store_eq, tuple]
  simp only [write_pair, write_word, size_word, Contract.writeWords, UInt64.add_assoc, UInt64.reduceAdd,
    UInt64.add_zero]

theorem load_state (run : Ptr) (s : SvmState) :
    InMemory.load (α := St) (run + 192) s = .ok
      ⟨s.readU64 (run + 192), s.readU64 (run + 200), s.readU64 (run + 208), s.readU64 (run + 216),
        s.readU64 (run + 224), s.readU64 (run + 232), s.readU64 (run + 240), s.readU64 (run + 248),
        s.readU64 (run + 256), s.readU64 (run + 264), s.readU64 (run + 272), s.readU64 (run + 280)⟩ s := by
  have tuple : InMemory.read (α := St) s (run + 192) =
      (fun x : Words12 => (⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1,
        x.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.1,
        x.2.2.2.2.2.2.2.2.2.2.2⟩ : St)) (InMemory.read s (run + 192)) := rfl
  rw [InMemory.load_eq, tuple]
  simp only [read_pair, read_word, size_word, UInt64.add_assoc, UInt64.reduceAdd, UInt64.add_zero]

theorem copied_inside (s : SvmState) (src : Ptr) (m : Nat) (l : List (UInt64 × UInt64))
    (writes : ∀ w ∈ l, w.2.toNat + 8 ≤ m) : ∀ f ∈ copied s src l, f.1.toNat + 8 ≤ m := fun f at_ => by
  obtain ⟨w, mem, rfl⟩ := List.mem_map.mp at_
  exact writes w mem

/-- A copy into the room, after the words `acc` are in it. -/
theorem into_room (src buf : Ptr) (n : Nat) (top : buf.toNat + 944 < 2 ^ 64) (fit : src.toNat + n < 2 ^ 64)
    (apart : src.toNat + n ≤ buf.toNat ∨ buf.toNat + 944 ≤ src.toNat) (s : SvmState) (acc : Contract.Words)
    (inside : ∀ f ∈ acc, f.1.toNat + 8 ≤ 944) (l : List (UInt64 × UInt64))
    (fits : ∀ w ∈ l, w.1.toNat + 8 ≤ n ∧ w.2.toNat + 8 ≤ 944) :
    copyWords src buf l (Contract.writeWords buf s acc) =
      .ok () (Contract.writeWords buf s (acc ++ copied s src l)) := by
  rw [copyWords_run src buf n 944 fit top apart l fits,
    copied_kept buf src 944 n top fit apart acc inside s l (fun w at_ => (fits w at_).1),
    ← LeanSVM.Verify.DslStageCheckKit.writeWords_append]

theorem writeWords_frame (p : Ptr) : ∀ (fs : Contract.Words) (s : SvmState),
    Contract.writeWords p s fs = { s with mem := (Contract.writeWords p s fs).mem }
  | [], _ => rfl
  | f :: rest, s => (writeWords_frame p rest (s.writeU64 (p + f.1) f.2)).trans rfl

theorem in_even (s : SvmState) (run leg d rt rm : Ptr) : ∀ f ∈ inWords s run leg d rt rm, f.1.toNat % 8 = 0 := by
  simp [inWords, copied]

/-- What `body` reads in the room that `stepWork` filled. -/
theorem in_calc (s : SvmState) (buf run leg d rt rm : Ptr) (top64 : buf.toNat + 944 < 2 ^ 64)
    (inside : ∀ f ∈ inWords s run leg d rt rm, f.1.toNat + 8 ≤ 944) :
    bodyCalc (Contract.writeWords buf s (inWords s run leg d rt rm)) buf =
      fillCalc (s.readU64 (run + 264) >>> 32) (s.readU8 (leg + 0)).toUInt64 (s.readU8 (leg + 1)).toUInt64
        (s.readU64 (leg + 2)) (s.readU64 (leg + 10))
        ⟨s.readU64 (d + 304), s.readU64 (d + 320), s.readU64 (d + 336), s.readU64 (d + 312), s.readU64 (d + 328),
          s.readU64 (d + 344), s.readU64 (d + 360), s.readU64 (d + 368), s.readU64 (d + 376), s.readU64 (d + 384),
          s.readU64 (d + 352), s.readU64 (d + 400), s.readU64 (d + 296), s.readU64 (d + 280), s.readU64 (d + 208),
          s.readU64 (d + 216), s.readU64 (d + 256), s.readU64 (d + 0), s.readU64 (d + 232), s.readU64 (d + 248),
          s.readU64 (d + 240), s.readU64 (d + 288), s.readU64 (d + 264)⟩
        (positionOf (posOf (s.readU64 (rt + 0)) (s.readU64 (rt + 48)) (s.readU64 (rt + 56)) (s.readU64 (rt + 64))
          (s.readU64 (rt + 72)) (s.readU64 (rt + 80)) (s.readU64 (rt + 88))))
        (positionOf (posOf (s.readU64 (rm + 0)) (s.readU64 (rm + 48)) (s.readU64 (rm + 56)) (s.readU64 (rm + 64))
          (s.readU64 (rm + 72)) (s.readU64 (rm + 80)) (s.readU64 (rm + 88)))) := by
  have look : ∀ (o v : UInt64), o.toNat + 8 ≤ 944 → o.toNat % 8 = 0 →
      (inWords s run leg d rt rm).reverse.lookup o = some v →
      (Contract.writeWords buf s (inWords s run leg d rt rm)).readU64 (buf + o) = v := fun o v fits even found => by
    rw [readU64_writeWords buf 944 top64 o fits even _
      (fun f at_ => ⟨inside f at_, in_even s run leg d rt rm f at_⟩), found]
    rfl
  unfold bodyCalc
  rw [look 416 _ (by decide) (by decide) rfl, look 480 _ (by decide) (by decide) rfl,
    look 488 _ (by decide) (by decide) rfl, look 496 _ (by decide) (by decide) rfl,
    look 504 _ (by decide) (by decide) rfl, look 0 _ (by decide) (by decide) rfl,
    look 8 _ (by decide) (by decide) rfl, look 16 _ (by decide) (by decide) rfl,
    look 24 _ (by decide) (by decide) rfl, look 32 _ (by decide) (by decide) rfl,
    look 40 _ (by decide) (by decide) rfl, look 80 _ (by decide) (by decide) rfl,
    look 88 _ (by decide) (by decide) rfl, look 96 _ (by decide) (by decide) rfl,
    look 104 _ (by decide) (by decide) rfl, look 128 _ (by decide) (by decide) rfl,
    look 136 _ (by decide) (by decide) rfl, look 144 _ (by decide) (by decide) rfl,
    look 320 _ (by decide) (by decide) rfl, look 328 _ (by decide) (by decide) rfl,
    look 336 _ (by decide) (by decide) rfl, look 344 _ (by decide) (by decide) rfl,
    look 352 _ (by decide) (by decide) rfl, look 368 _ (by decide) (by decide) rfl,
    look 376 _ (by decide) (by decide) rfl, look 384 _ (by decide) (by decide) rfl,
    look 400 _ (by decide) (by decide) rfl, look 408 _ (by decide) (by decide) rfl,
    look 160 _ (by decide) (by decide) rfl, look 168 _ (by decide) (by decide) rfl,
    look 176 _ (by decide) (by decide) rfl, look 184 _ (by decide) (by decide) rfl,
    look 192 _ (by decide) (by decide) rfl, look 200 _ (by decide) (by decide) rfl,
    look 208 _ (by decide) (by decide) rfl, look 240 _ (by decide) (by decide) rfl,
    look 248 _ (by decide) (by decide) rfl, look 256 _ (by decide) (by decide) rfl,
    look 264 _ (by decide) (by decide) rfl, look 272 _ (by decide) (by decide) rfl,
    look 280 _ (by decide) (by decide) rfl, look 288 _ (by decide) (by decide) rfl]

theorem stepWork_works : Rep.Works core 944 stepWork := by
  intro run leg ans d rt rm s st g l a row p q top hl _ hd hrt hrm hleg _ hrow hp hq _ hst buf
  have size : stackSize core = 480 := rfl
  have hbuf : buf = run + 480 := rfl
  have hi : STACK_MEM_HI.toNat = 0x200040000 ∨ STACK_MEM_HI.toNat < 2 ^ 63 := .inr (by decide)
  have small : STACK_MEM_HI.toNat < 2 ^ 63 := by decide
  rw [size] at top
  have bufNat : buf.toNat = run.toNat + 480 := by
    rw [hbuf]
    exact u64_add_toNat_noWrap (show run.toNat + 480 < 2 ^ 64 by omega)
  obtain ⟨dHi, dFit⟩ := hd
  obtain ⟨rtHi, rtFit⟩ := hrt
  obtain ⟨rmHi, rmFit⟩ := hrm
  obtain ⟨lHi, lFit⟩ := hl
  change d.toNat + 424 < 2 ^ 64 at dFit
  change STACK_MEM_HI.toNat ≤ d.toNat at dHi
  -- what the views read
  have erow : row = ⟨s.readU64 (d + 304), s.readU64 (d + 320), s.readU64 (d + 336), s.readU64 (d + 312),
      s.readU64 (d + 328), s.readU64 (d + 344), s.readU64 (d + 360), s.readU64 (d + 368), s.readU64 (d + 376),
      s.readU64 (d + 384), s.readU64 (d + 352), s.readU64 (d + 400), s.readU64 (d + 296), s.readU64 (d + 280),
      s.readU64 (d + 208), s.readU64 (d + 216), s.readU64 (d + 256), s.readU64 (d + 0), s.readU64 (d + 232),
      s.readU64 (d + 248), s.readU64 (d + 240), s.readU64 (d + 288), s.readU64 (d + 264)⟩ :=
    (SvmStep.ok.inj (hrow.symm.trans (show core.perAnswer.row.run d s = .ok _ s from rfl))).1
  have ep : p = positionOf (posOf (s.readU64 (rt + 0)) (s.readU64 (rt + 48)) (s.readU64 (rt + 56))
      (s.readU64 (rt + 64)) (s.readU64 (rt + 72)) (s.readU64 (rt + 80)) (s.readU64 (rt + 88))) :=
    (SvmStep.ok.inj (hp.symm.trans (show core.perAnswer.position.run rt s = .ok _ s from rfl))).1
  have eq_ : q = positionOf (posOf (s.readU64 (rm + 0)) (s.readU64 (rm + 48)) (s.readU64 (rm + 56))
      (s.readU64 (rm + 64)) (s.readU64 (rm + 72)) (s.readU64 (rm + 80)) (s.readU64 (rm + 88))) :=
    (SvmStep.ok.inj (hq.symm.trans (show core.perAnswer.position.run rm s = .ok _ s from rfl))).1
  have el : l = ⟨s.readU8 (leg + 0), s.readU8 (leg + 1), s.readU64 (leg + 2), s.readU64 (leg + 10)⟩ :=
    (SvmStep.ok.inj (hleg.symm.trans (show core.reads.leg.run leg s = .ok _ s from rfl))).1
  have est := (SvmStep.ok.inj (hst.symm.trans (load_state run s))).1
  -- bringing the words into the room
  have top64 : buf.toNat + 944 < 2 ^ 64 := by omega
  have runKept : ∀ fs : Contract.Words, (∀ f ∈ fs, f.1.toNat + 8 ≤ 944) → ∀ (l : List (UInt64 × UInt64)),
      (∀ w ∈ l, w.1.toNat + 8 ≤ 288) → copied (Contract.writeWords buf s fs) run l = copied s run l :=
    fun fs inside l reads => copied_kept buf run 944 288 top64 (by omega) (.inl (by omega)) fs inside s l reads
  have highKept : ∀ (src : Ptr) (n : Nat), STACK_MEM_HI.toNat ≤ src.toNat → src.toNat + n < 2 ^ 64 →
      ∀ fs : Contract.Words, (∀ f ∈ fs, f.1.toNat + 8 ≤ 944) → ∀ (l : List (UInt64 × UInt64)),
      (∀ w ∈ l, w.1.toNat + 8 ≤ n) → copied (Contract.writeWords buf s fs) src l = copied s src l :=
    fun src n hi fit fs inside l reads => copied_kept buf src 944 n top64 fit (.inr (by omega)) fs inside s l reads
  have leg8 : ∀ (k : Nat), k < 18 → ∀ (acc : Contract.Words), (∀ f ∈ acc, f.1.toNat + 8 ≤ 944) →
      (Contract.writeWords buf s acc).readU8 (leg + UInt64.ofNat k) = s.readU8 (leg + UInt64.ofNat k) :=
    fun k small' acc inside => by
      have : (leg + UInt64.ofNat k).toNat = leg.toNat + k := u64_add_ofNat_toNat_noWrap (by omega)
      exact kept8 buf _ 944 top64 (by omega) acc inside s
  have leg64 : ∀ (o : UInt64), o.toNat + 8 ≤ 18 → ∀ (acc : Contract.Words), (∀ f ∈ acc, f.1.toNat + 8 ≤ 944) →
      (Contract.writeWords buf s acc).readU64 (leg + o) = s.readU64 (leg + o) := fun o small' acc inside => by
    have : (leg + o).toNat = leg.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
    exact kept64 buf _ 944 top64 (by omega) (by omega) acc inside s
  have store : ∀ (acc : Contract.Words) (o v : UInt64), o.toNat + 8 ≤ 944 →
      storeU64 buf o v (Contract.writeWords buf s acc) =
        .ok () (Contract.writeWords buf s (acc ++ [(o, v)])) := fun acc o v fits => by
    have : (buf + o).toNat = buf.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
    rw [(TxForward.fwd_storeU64 buf o v _ (by omega)).run, LeanSVM.Verify.DslStageCheckKit.writeWords_append]
    rfl
  -- the words of the room
  generalize h1 : copied s d [(304, 0), (320, 8), (336, 16), (312, 24), (328, 32), (344, 40), (360, 80), (368, 88),
    (376, 96), (384, 104), (352, 128), (400, 136), (296, 144), (280, 320), (208, 328), (216, 336), (256, 344),
    (0, 352), (232, 368), (248, 376), (240, 384), (288, 400), (264, 408)] = a1
  have i1 : ∀ f ∈ a1, f.1.toNat + 8 ≤ 944 := h1 ▸ copied_inside s d 944 _ (by decide)
  have c1 := into_room d buf 424 top64 dFit (.inr (by omega)) s [] (by simp) _
    (show ∀ w ∈ ([(304, 0), (320, 8), (336, 16), (312, 24), (328, 32), (344, 40), (360, 80), (368, 88),
      (376, 96), (384, 104), (352, 128), (400, 136), (296, 144), (280, 320), (208, 328), (216, 336), (256, 344),
      (0, 352), (232, 368), (248, 376), (240, 384), (288, 400), (264, 408)] : List (UInt64 × UInt64)),
      w.1.toNat + 8 ≤ 424 ∧ w.2.toNat + 8 ≤ 944 by decide)
  rw [h1, List.nil_append] at c1
  change copyWords d buf _ s = _ at c1
  unfold stepWork
  rw [CheckedDispatch.bind_ok c1]
  generalize h2 : copied s run [(264, 416)] = a2
  have i2 : ∀ f ∈ a1 ++ a2, f.1.toNat + 8 ≤ 944 :=
    List.forall_mem_append.mpr ⟨i1, h2 ▸ copied_inside s run 944 _ (by decide)⟩
  have c2 := into_room run buf 288 top64 (by omega) (.inl (by omega)) s a1 i1 [(264, 416)] (by decide)
  rw [h2] at c2
  rw [CheckedDispatch.bind_ok c2]
  generalize h3 : copied s rt [(0, 160), (48, 168), (56, 176), (64, 184), (72, 192), (80, 200), (88, 208)] = a3
  have i3 : ∀ f ∈ a1 ++ a2 ++ a3, f.1.toNat + 8 ≤ 944 :=
    List.forall_mem_append.mpr ⟨i2, h3 ▸ copied_inside s rt 944 _ (by decide)⟩
  have c3 := into_room rt buf 96 top64 rtFit (.inr (by omega)) s (a1 ++ a2) i2
    [(0, 160), (48, 168), (56, 176), (64, 184), (72, 192), (80, 200), (88, 208)] (by decide)
  rw [h3] at c3
  rw [CheckedDispatch.bind_ok c3]
  generalize h4 : copied s rm [(0, 240), (48, 248), (56, 256), (64, 264), (72, 272), (80, 280), (88, 288)] = a4
  have i4 : ∀ f ∈ a1 ++ a2 ++ a3 ++ a4, f.1.toNat + 8 ≤ 944 :=
    List.forall_mem_append.mpr ⟨i3, h4 ▸ copied_inside s rm 944 _ (by decide)⟩
  have c4 := into_room rm buf 96 top64 rmFit (.inr (by omega)) s (a1 ++ a2 ++ a3) i3
    [(0, 240), (48, 248), (56, 256), (64, 264), (72, 272), (80, 280), (88, 288)] (by decide)
  rw [h4] at c4
  rw [CheckedDispatch.bind_ok c4]
  clear_value buf
  have word : ∀ (acc : Contract.Words), (∀ f ∈ acc, f.1.toNat + 8 ≤ 944) → ∀ (o : UInt64), o.toNat + 8 ≤ 18 →
      loadU64 leg o (Contract.writeWords buf s acc) = .ok (s.readU64 (leg + o)) (Contract.writeWords buf s acc) :=
    fun acc inside o small' => by rw [(TxForward.fwd_loadU64 leg o _).run, leg64 o small' acc inside]
  have byte : ∀ (acc : Contract.Words), (∀ f ∈ acc, f.1.toNat + 8 ≤ 944) → ∀ (k : Nat), k < 18 →
      loadU8 leg (UInt64.ofNat k) (Contract.writeWords buf s acc) =
        .ok (s.readU8 (leg + UInt64.ofNat k)) (Contract.writeWords buf s acc) :=
    fun acc inside k small' => by rw [(TxForward.fwd_loadU8 leg _ _).run, leg8 k small' acc inside]
  have grow : ∀ (acc : Contract.Words) (o v : UInt64), (∀ f ∈ acc, f.1.toNat + 8 ≤ 944) → o.toNat + 8 ≤ 944 →
      ∀ f ∈ acc ++ [(o, v)], f.1.toNat + 8 ≤ 944 :=
    fun acc o v inside fits => List.forall_mem_append.mpr ⟨inside, List.forall_mem_singleton.mpr fits⟩
  have b0 : loadU8 leg 0 (Contract.writeWords buf s (a1 ++ a2 ++ a3 ++ a4)) = _ := byte _ i4 0 (by decide)
  rw [CheckedDispatch.bind_ok b0, CheckedDispatch.bind_ok (store _ 480 _ (by decide))]
  have i5 := grow _ 480 (s.readU8 (leg + UInt64.ofNat 0)).toUInt64 i4 (by decide)
  have b1 := byte _ i5 1 (by decide)
  change loadU8 leg 1 _ = _ at b1
  rw [CheckedDispatch.bind_ok b1, CheckedDispatch.bind_ok (store _ 488 _ (by decide))]
  have i6 := grow _ 488 (s.readU8 (leg + UInt64.ofNat 1)).toUInt64 i5 (by decide)
  rw [CheckedDispatch.bind_ok (word _ i6 2 (by decide)), CheckedDispatch.bind_ok (store _ 496 _ (by decide))]
  have i7 := grow _ 496 (s.readU64 (leg + 2)) i6 (by decide)
  rw [CheckedDispatch.bind_ok (word _ i7 10 (by decide)), CheckedDispatch.bind_ok (store _ 504 _ (by decide))]
  have i8 := grow _ 504 (s.readU64 (leg + 10)) i7 (by decide)
  generalize h5 : a1 ++ a2 ++ a3 ++ a4 ++ [(480, (s.readU8 (leg + UInt64.ofNat 0)).toUInt64)] ++
    [(488, (s.readU8 (leg + UInt64.ofNat 1)).toUInt64)] ++ [(496, s.readU64 (leg + 2))] ++
    [(504, s.readU64 (leg + 10))] = L at i8 ⊢
  generalize h6 : Contract.writeWords buf s L = s1
  have calc_is : bodyCalc s1 buf =
      fillCalc (st.aM >>> 32) l.buyerOnly.toUInt64 l.sellerOnly.toUInt64 l.qty l.price row p q := by
    have same : L = inWords s run leg d rt rm := by
      rw [← h5, ← h1, ← h2, ← h3, ← h4]
      simp only [inWords, List.append_assoc, List.cons_append, List.nil_append,
        show UInt64.ofNat 0 = (0 : UInt64) from rfl, show UInt64.ofNat 1 = (1 : UInt64) from rfl]
    rw [← h6, same, in_calc s buf run leg d rt rm top64 (same ▸ i8), erow, ep, eq_, el, est]
  have outNat : (buf + 528).toNat = buf.toNat + 528 := u64_add_toNat_noWrap (show buf.toNat + 528 < 2 ^ 64 by
    omega)
  rw [calcF_is]
  generalize hout : buf + 528 = out at outNat ⊢
  change Rep.Matches ((body buf out >>= _) s1) (stepCalc st l row p q).eval _
  cases fill : (fillCalc (st.aM >>> 32) l.buyerOnly.toUInt64 l.sellerOnly.toUInt64 l.qty l.price row p q).eval with
  | error code =>
    have fails : (stepCalc st l row p q).eval = .error code := by
      unfold stepCalc
      rw [Scalar.eval_bind, fill]
      rfl
    rw [fails]
    have run_ : (bodyCalc s1 buf).run s1 = .err code s1 := (Scalar.run_err_iff ..).mpr (calc_is ▸ fill)
    refine ⟨code, s1, ?_⟩
    have : body buf out s1 = .err code s1 := by
      rw [body_run]
      simp only [Bind.bind, SolanaM.bind, run_]
    simp only [Bind.bind, SolanaM.bind, this]
  | ok v =>
    have run_ : (bodyCalc s1 buf).run s1 = .ok v s1 := (Scalar.run_ok_iff ..).mpr (calc_is ▸ fill)
    have stored : body buf out s1 = .ok () (Contract.writeWords out s1 (outWords v)) := by
      rw [body_run, CheckedDispatch.bind_ok run_]
    rw [CheckedDispatch.bind_ok stored]
    generalize h7 : Contract.writeWords out s1 (outWords v) = s2
    have oInside : ∀ f ∈ outWords v, f.1.toNat + 8 ≤ 416 ∧ f.1.toNat % 8 = 0 := by
      simp [outWords, posWords]
    have out_at : ∀ (o w : UInt64), o.toNat + 8 ≤ 416 → o.toNat % 8 = 0 → (outWords v).reverse.lookup o = some w →
        s2.readU64 (out + o) = w := fun o w inside even found => by
      rw [← h7, readU64_writeWords out 416 (by omega) o inside even _ oInside, found]
      rfl
    have bw : copied s2 out [(0, 320), (8, 336), (16, 328), (24, 344), (32, 360), (40, 368), (48, 376), (56, 384),
      (64, 352), (72, 400),
      (80, 296)] =
        (bookWords v.book).words := by
      change [(320, (s2).readU64 (out + 0)), (336, (s2).readU64 (out + 8)), (328, (s2).readU64 (out + 16)), (344,
        (s2).readU64 (out + 24)), (360, (s2).readU64 (out + 32)), (368, (s2).readU64 (out + 40)), (376, (s2).readU64
        (out + 48)), (384, (s2).readU64 (out + 56)), (352, (s2).readU64 (out + 64)), (400, (s2).readU64 (out + 72)),
        (296, (s2).readU64 (out + 80))] = _
      rw [out_at 0 _ (by decide) (by decide) rfl, out_at 8 _ (by decide) (by decide) rfl,
        out_at 16 _ (by decide) (by decide) rfl, out_at 24 _ (by decide) (by decide) rfl,
        out_at 32 _ (by decide) (by decide) rfl, out_at 40 _ (by decide) (by decide) rfl,
        out_at 48 _ (by decide) (by decide) rfl, out_at 56 _ (by decide) (by decide) rfl,
        out_at 64 _ (by decide) (by decide) rfl, out_at 72 _ (by decide) (by decide) rfl,
        out_at 80 _ (by decide) (by decide) rfl]
      rfl
    have tw : copied s2 out [(160, 0), (168, 48), (176, 56), (184, 64), (192, 72), (200, 80), (208, 88)] =
        (legWords v.a).words := by
      change [(0, (s2).readU64 (out + 160)), (48, (s2).readU64 (out + 168)), (56, (s2).readU64 (out + 176)), (64,
        (s2).readU64 (out + 184)), (72, (s2).readU64 (out + 192)), (80, (s2).readU64 (out + 200)), (88, (s2).readU64
        (out + 208))] = _
      rw [out_at 160 _ (by decide) (by decide) rfl, out_at 168 _ (by decide) (by decide) rfl,
        out_at 176 _ (by decide) (by decide) rfl, out_at 184 _ (by decide) (by decide) rfl,
        out_at 192 _ (by decide) (by decide) rfl, out_at 200 _ (by decide) (by decide) rfl,
        out_at 208 _ (by decide) (by decide) rfl]
      rfl
    have mw : copied s2 out [(240, 0), (248, 48), (256, 56), (264, 64), (272, 72), (280, 80), (288, 88)] =
        (legWords v.b).words := by
      change [(0, (s2).readU64 (out + 240)), (48, (s2).readU64 (out + 248)), (56, (s2).readU64 (out + 256)), (64,
        (s2).readU64 (out + 264)), (72, (s2).readU64 (out + 272)), (80, (s2).readU64 (out + 280)), (88, (s2).readU64
        (out + 288))] = _
      rw [out_at 240 _ (by decide) (by decide) rfl, out_at 248 _ (by decide) (by decide) rfl,
        out_at 256 _ (by decide) (by decide) rfl, out_at 264 _ (by decide) (by decide) rfl,
        out_at 272 _ (by decide) (by decide) rfl, out_at 280 _ (by decide) (by decide) rfl,
        out_at 288 _ (by decide) (by decide) rfl]
      rfl
    have c5 := copyWords_run out d 416 424 (by omega) dFit (.inl (by omega))
      [(0, 320), (8, 336), (16, 328), (24, 344), (32, 360), (40, 368), (48, 376), (56, 384), (64, 352), (72, 400),
      (80, 296)] (by decide) s2
    rw [bw] at c5
    rw [CheckedDispatch.bind_ok c5]
    generalize h8 : Contract.writeWords d s2 (bookWords v.book).words = s3
    have dIn : ∀ f ∈ (bookWords v.book).words, f.1.toNat + 8 ≤ 424 := by
      rw [← bw]
      exact copied_inside s2 out 424 _ (by decide)
    have c6 := copyWords_run out rt 416 96 (by omega) rtFit (.inl (by omega))
      [(160, 0), (168, 48), (176, 56), (184, 64), (192, 72), (200, 80), (208, 88)] (by decide) s3
    rw [← h8, copied_kept d out 424 416 dFit (by omega) (.inl (by omega)) _ dIn s2 _ (by decide), tw, h8] at c6
    rw [CheckedDispatch.bind_ok c6]
    generalize h9 : Contract.writeWords rt s3 (legWords v.a).words = s4
    have tIn : ∀ f ∈ (legWords v.a).words, f.1.toNat + 8 ≤ 96 := by
      rw [← tw]
      exact copied_inside s2 out 96 _ (by decide)
    have c7 := copyWords_run out rm 416 96 (by omega) rmFit (.inl (by omega))
      [(240, 0), (248, 48), (256, 56), (264, 64), (272, 72), (280, 80), (288, 88)] (by decide) s4
    rw [← h9, copied_kept rt out 96 416 rtFit (by omega) (.inl (by omega)) _ tIn s3 _ (by decide), ← h8,
      copied_kept d out 424 416 dFit (by omega) (.inl (by omega)) _ dIn s2 _ (by decide), mw, h8, h9] at c7
    rw [CheckedDispatch.bind_ok c7]
    generalize h10 : Contract.writeWords rm s4 (legWords v.b).words = s5
    have mIn : ∀ f ∈ (legWords v.b).words, f.1.toNat + 8 ≤ 96 := by
      rw [← mw]
      exact copied_inside s2 out 96 _ (by decide)
    -- what lies below the stack's top stays through the writes to the accounts
    have under : ∀ q : Ptr, q.toNat + 8 ≤ STACK_MEM_HI.toNat → s5.readU64 q = s2.readU64 q := fun q low => by
      rw [← h10, kept64 rm q 96 rmFit (by omega) (.inl (by omega)) _ mIn, ← h9,
        kept64 rt q 96 rtFit (by omega) (.inl (by omega)) _ tIn, ← h8,
        kept64 d q 424 dFit (by omega) (.inl (by omega)) _ dIn]
    have state : ∀ (o : UInt64), o.toNat + 8 ≤ 288 → s5.readU64 (run + o) = s.readU64 (run + o) := fun o fits => by
      have : (run + o).toNat = run.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
      rw [under _ (by omega), ← h7,
        kept64 out _ 416 (by omega) (by omega) (.inl (by omega)) _ (fun f at_ => (oInside f at_).1), ← h6,
        kept64 buf _ 944 top64 (by omega) (.inl (by omega)) _ i8]
    have tally : ∀ (o w : UInt64), o.toNat + 8 ≤ 416 → o.toNat % 8 = 0 → (outWords v).reverse.lookup o = some w →
        s5.readU64 (out + o) = w := fun o w inside even found => by
      have : (out + o).toNat = out.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
      rw [under _ (by omega)]
      exact out_at o w inside even found
    have adding := addWords_run run out 288 416 (by omega) (by omega) (.inr (by omega))
      [(192, 320), (200, 328), (208, 336), (216, 344), (224, 352), (232, 360), (240, 368), (248, 376), (256, 384),
      (264, 392), (272, 400), (280, 408)] (by decide) (by decide) s5
    have fitsIff : SumsFit s5 run out [(192, 320), (200, 328), (208, 336), (216, 344), (224, 352), (232, 360),
      (240, 368), (248, 376), (256, 384),
      (264, 392), (272, 400), (280, 408)] ↔ Room st v := by
      unfold SumsFit Room
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      rw [state 192 (by decide), state 200 (by decide), state 208 (by decide), state 216 (by decide),
        state 224 (by decide), state 232 (by decide), state 240 (by decide), state 248 (by decide),
        state 256 (by decide), state 264 (by decide), state 272 (by decide), state 280 (by decide),
        tally 320 _ (by decide) (by decide) rfl, tally 328 _ (by decide) (by decide) rfl,
        tally 336 _ (by decide) (by decide) rfl, tally 344 _ (by decide) (by decide) rfl,
        tally 352 _ (by decide) (by decide) rfl, tally 360 _ (by decide) (by decide) rfl,
        tally 368 _ (by decide) (by decide) rfl, tally 376 _ (by decide) (by decide) rfl,
        tally 384 _ (by decide) (by decide) rfl, tally 392 _ (by decide) (by decide) rfl,
        tally 400 _ (by decide) (by decide) rfl, tally 408 _ (by decide) (by decide) rfl, est]
    by_cases fits : Room st v
    · rw [(stepCalc_eval st l row p q v fill).1 fits]
      have sums : added s5 run out [(192, 320), (200, 328), (208, 336), (216, 344), (224, 352), (232, 360), (240,
        368), (248, 376), (256, 384),
        (264, 392), (272, 400), (280, 408)] =
          [(192, st.dT + v.n.debt), (200, st.fT + v.n.freed), (208, st.gT + v.n.gets), (216, st.pT + v.n.pays),
            (224, st.aT + (if v.n.needsInitial then 1 else 0)), (232, st.dM + v.k.debt), (240, st.fM + v.k.freed),
            (248, st.gM + v.k.gets), (256, st.pM + v.k.pays), (264, st.aM + (if v.k.needsInitial then 1 else 0)),
            (272, st.credT + v.credA), (280, st.credM + v.credB)] := by
        change [(192, s5.readU64 (run + 192) + s5.readU64 (out + 320)), (200,
          s5.readU64 (run + 200) + s5.readU64 (out + 328)), (208, s5.readU64 (run + 208) + s5.readU64 (out + 336)),
            (216, s5.readU64 (run + 216) + s5.readU64 (out + 344)), (224,
              s5.readU64 (run + 224) + s5.readU64 (out + 352)), (232,
                s5.readU64 (run + 232) + s5.readU64 (out + 360)), (240,
                  s5.readU64 (run + 240) + s5.readU64 (out + 368)), (248,
                    s5.readU64 (run + 248) + s5.readU64 (out + 376)), (256,
                      s5.readU64 (run + 256) + s5.readU64 (out + 384)), (264,
                        s5.readU64 (run + 264) + s5.readU64 (out + 392)), (272,
                          s5.readU64 (run + 272) + s5.readU64 (out + 400)), (280,
                            s5.readU64 (run + 280) + s5.readU64 (out + 408))] = _
        rw [state 192 (by decide), state 200 (by decide), state 208 (by decide), state 216 (by decide),
          state 224 (by decide), state 232 (by decide), state 240 (by decide), state 248 (by decide),
          state 256 (by decide), state 264 (by decide), state 272 (by decide), state 280 (by decide),
          tally 320 _ (by decide) (by decide) rfl, tally 328 _ (by decide) (by decide) rfl,
          tally 336 _ (by decide) (by decide) rfl, tally 344 _ (by decide) (by decide) rfl,
          tally 352 _ (by decide) (by decide) rfl, tally 360 _ (by decide) (by decide) rfl,
          tally 368 _ (by decide) (by decide) rfl, tally 376 _ (by decide) (by decide) rfl,
          tally 384 _ (by decide) (by decide) rfl, tally 392 _ (by decide) (by decide) rfl,
          tally 400 _ (by decide) (by decide) rfl, tally 408 _ (by decide) (by decide) rfl, est]
      have done := adding.1 (fitsIff.mpr fits)
      rw [sums] at done
      refine ⟨(), _, done, s2, ?_, ?_, ?_⟩
      · rw [← h7, ← h6, writeWords_frame out (outWords v), writeWords_frame buf L]
      · intro x outside_
        change x.toNat < buf.toNat ∨ buf.toNat + 944 ≤ x.toNat at outside_
        rw [← h7, LeanSVM.Verify.DslCreateRecord.writeWords_outside (p := out) (x := x) (n := 416) (by omega)
            (by unfold inSpanNat; omega) _ _ (fun f at_ => (oInside f at_).1), ← h6,
          LeanSVM.Verify.DslCreateRecord.writeWords_outside (p := buf) (x := x) (n := 944) top64
            (by unfold inSpanNat; omega) _ _ i8]
      · change Rep.written core ⟨v, summed st v⟩ d rt rm run s2 = _
        unfold Rep.written
        rw [CheckedDispatch.bind_ok (Rep.emit_run _ _ _), CheckedDispatch.bind_ok (Rep.emit_run _ _ _),
          CheckedDispatch.bind_ok (Rep.emit_run _ _ _)]
        change InMemory.store (run + 192) (summed st v) _ = _
        rw [store_state]
        change SvmStep.ok () (Contract.writeWords run (Contract.writeWords rm (Contract.writeWords rt
          (Contract.writeWords d s2 (bookWords v.book).words) (legWords v.a).words) (legWords v.b).words) _) = _
        rw [h8, h9, h10]
        rfl
    · obtain ⟨e, fails⟩ := (stepCalc_eval st l row p q v fill).2 fits
      rw [fails]
      exact adding.2 fun all => fits (fitsIff.mp all)
#print axioms stepWork_works

end Op11Direct
