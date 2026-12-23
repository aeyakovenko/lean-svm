import CoreSpike
import LeanSVM.Verify.OfferCallAsk
import LeanSVM.Verify.OfferCallCopy
import LeanSVM.Verify.DslBranch
set_option autoImplicit false

/-! Core's ask pass on pointers does what `look` and `offer` say. -/

namespace CoreSpike
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.OfferCall LeanSVM.Verify.OfferCall.Rep
open LeanSVM.Verify.OfferCall.Ask LeanSVM.Verify.HandlerContract Percolator Percolator.Core.Impl
open LeanSVM.Verify.OfferCall.OfferCall (zeros put)

theorem askF_is : askF = askCalc := by
  funext i o
  exact DslEvent.verifiedBody_eq ..

/-- Word `k` of the input buffer. -/
@[reducible] def wd (s : SvmState) (i : Ptr) (k : UInt64) : UInt64 := s.readU64 (i + k * 8)

def marketIn (s : SvmState) (i : Ptr) : MarketAsk :=
  ⟨wd s i 0, ⟨wd s i 1, wd s i 2, wd s i 3⟩, ⟨wd s i 4, wd s i 5, wd s i 6⟩, wd s i 7, wd s i 8, wd s i 9, wd s i 10,
    wd s i 11, wd s i 12, wd s i 13, wd s i 14, wd s i 15, wd s i 16, wd s i 17⟩

def posIn (s : SvmState) (i : Ptr) (k : UInt64) : Pos :=
  posOf (wd s i k) (wd s i (k + 1)) (wd s i (k + 2)) (wd s i (k + 3)) (wd s i (k + 4)) (wd s i (k + 5))
    (wd s i (k + 6))

/-- What `askCalc` computes from its input buffer. -/
def calcOf (s : SvmState) (i : Ptr) : Except UInt64 ((UInt64 × UInt64 × UInt64) × Option Row) :=
  (lookCalc (wd s i 34) (wd s i 35) (wd s i 43) (wd s i 40 >>> 32) (wd s i 39) (wd s i 41) (wd s i 42) (marketIn s i)
      (posIn s i 20) (posIn s i 27)).eval >>= fun l =>
    if wd s i 43 != 0 then
      (offerCalc (wd s i 36).toUInt8 (wd s i 43) (wd s i 37) (wd s i 40 >>> 32) (marketIn s i) (posIn s i 27)).eval >>=
        fun r => .ok (l, some r)
    else .ok (l, none)

/-- The words that `askCalc` writes. -/
def outWords (r : (UInt64 × UInt64 × UInt64) × Option Row) : Contract.Words :=
  ([(0, r.1.1), (8, r.1.2.1), (16, r.1.2.2)] : Contract.Words) ++
    match r.2 with
    | some v =>
      ([(24, v.flags), (32, v.id), (40, v.qty), (48, v.mark), (56, v.band), (64, v.contracts)] : Contract.Words)
    | none => []

theorem scalarRun {β : Type} (v : Scalar β) (s : SvmState) :
    Matches (v.run s) v.eval fun l r t => r = l ∧ t = s := by
  unfold Matches
  cases h : v.eval with
  | ok l => exact ⟨l, s, (Scalar.run_ok_iff ..).mpr h, rfl, rfl⟩
  | error e => exact ⟨e, s, (Scalar.run_err_iff ..).mpr h⟩

theorem loadOk (p : Ptr) (off : UInt64) (t : SvmState) : loadU64 p off t = .ok (t.readU64 (p + off)) t :=
  (TxForward.fwd_loadU64 p off t).run

/-- A store into the output leaves the input buffer. -/
theorem keep (i o : Ptr) (s : SvmState) (v off k : UInt64) (iFit : i.toNat + 352 < 2 ^ 64)
    (oFit : o.toNat + 72 < 2 ^ 64) (apart : i.toNat + 352 ≤ o.toNat) (offIn : off.toNat ≤ 64) (kIn : k.toNat ≤ 344) :
    (s.writeU64 (o + off) v).readU64 (i + k) = s.readU64 (i + k) := by
  have a : (o + off).toNat = o.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  have b : (i + k).toNat = i.toNat + k.toNat := u64_add_toNat_noWrap (by omega)
  have top : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := rfl
  have a8 : (o + off + 8).toNat = (o + off).toNat + 8 := u64_add_toNat_noWrap (by
    have : (8 : UInt64).toNat = 8 := rfl
    omega)
  have b8 : (i + k + 8).toNat = (i + k).toNat + 8 := u64_add_toNat_noWrap (by
    have : (8 : UInt64).toNat = 8 := rfl
    omega)
  have e8 : (8 : UInt64).toNat = 8 := rfl
  refine SvmState.readU64_writeU64_disjoint s _ _ _ (.inr (UInt64.le_iff_toNat_le.mpr (by omega)))
    (UInt64.le_iff_toNat_le.mpr (by omega)) (UInt64.le_iff_toNat_le.mpr (by omega))

theorem askCalc_run (i o : Ptr) (s : SvmState) (iFit : i.toNat + 352 < 2 ^ 64) (oFit : o.toNat + 72 < 2 ^ 64)
    (apart : i.toNat + 352 ≤ o.toNat) :
    Matches (askCalc i o s) (calcOf s i) fun r _ s' => s' = Contract.writeWords o s (outWords r) := by
  have store : ∀ (off v : UInt64) (t : SvmState), off.toNat ≤ 64 →
      storeU64 o off v t = .ok () (t.writeU64 (o + off) v) := fun off v t le => by
    have : (o + off).toNat = o.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    exact (TxForward.fwd_storeU64 o off v t (by omega)).run
  unfold askCalc w p
  repeat refine Ask.step_ok (loadOk _ _ _) ?_
  unfold calcOf marketIn posIn wd
  refine Matches.bind (scalarRun _ s) ?_
  rintro ⟨aT, credT, credM⟩ _ _ - ⟨rfl, rfl⟩
  dsimp only
  refine Ask.step_ok (store (0 * 8) _ _ (by decide)) ?_
  refine Ask.step_ok (store (1 * 8) _ _ (by decide)) ?_
  refine Ask.step_ok (store (2 * 8) _ _ (by decide)) ?_
  split
  · have kept : ∀ (t : SvmState) (v off k : UInt64), off.toNat ≤ 64 → k.toNat ≤ 344 →
        (t.writeU64 (o + off) v).readU64 (i + k) = t.readU64 (i + k) :=
      fun t v off k a b => keep i o t v off k iFit oFit apart a b
    refine Ask.step_ok (loadOk _ _ _) ?_
    refine Ask.step_ok (loadOk _ _ _) ?_
    rw [kept _ _ _ (36 * 8) (by decide) (by decide), kept _ _ _ (36 * 8) (by decide) (by decide),
      kept _ _ _ (36 * 8) (by decide) (by decide), kept _ _ _ (37 * 8) (by decide) (by decide),
      kept _ _ _ (37 * 8) (by decide) (by decide), kept _ _ _ (37 * 8) (by decide) (by decide)]
    rw [show ∀ (m : Except UInt64 Row) (l : UInt64 × UInt64 × UInt64),
      (m >>= fun r => (.ok (l, some r) : Except UInt64 _)) = m >>= fun r => .ok (l, some r) from fun _ _ => rfl]
    refine Matches.bind (scalarRun _ _) ?_
    rintro r _ _ - ⟨rfl, rfl⟩
    refine Ask.step_ok (store (3 * 8) _ _ (by decide)) ?_
    refine Ask.step_ok (store (4 * 8) _ _ (by decide)) ?_
    refine Ask.step_ok (store (5 * 8) _ _ (by decide)) ?_
    refine Ask.step_ok (store (6 * 8) _ _ (by decide)) ?_
    refine Ask.step_ok (store (7 * 8) _ _ (by decide)) ?_
    exact ⟨(), _, store (8 * 8) _ _ (by decide), rfl⟩
  · exact ⟨(), _, rfl, rfl⟩

/-! ### The words that `askWork` puts into its room -/

def roomW (s : SvmState) (run legPtr data pt pm : Ptr) : Contract.Words :=
  copied s data [(8, 0), (304, 8), (320, 16), (336, 24), (312, 32), (328, 40), (344, 48), (360, 56), (368, 64),
      (376, 72), (384, 80), (280, 88), (208, 96), (216, 104), (256, 112), (0, 120), (288, 128), (264, 136)] ++
    copied s pt [(0, 160), (48, 168), (56, 176), (64, 184), (72, 192), (80, 200), (88, 208)] ++
    copied s pm [(0, 216), (48, 224), (56, 232), (64, 240), (72, 248), (80, 256), (88, 264)] ++
    copied s run [(96, 272), (104, 280), (224, 312), (264, 320), (272, 328), (280, 336)] ++
    [(288, (s.readU8 (legPtr + 1)).toUInt64)] ++ [(296, s.readU64 (legPtr + 10))] ++
    [(344, s.readU64 (legPtr + 2))]

theorem roomKeys (s : SvmState) (run legPtr data pt pm : Ptr) :
    ∀ f ∈ roomW s run legPtr data pt pm, f.1.toNat + 8 ≤ 352 ∧ f.1.toNat % 8 = 0 := by
  have only : (roomW s run legPtr data pt pm).map Prod.fst = [0, 8, 16, 24, 32, 40, 48, 56, 64, 72, 80, 88, 96, 104,
      112, 120, 128, 136, 160, 168, 176, 184, 192, 200, 208, 216, 224, 232, 240, 248, 256, 264, 272, 280, 312, 320,
      328, 336, 288, 296, 344] := rfl
  have all : ((roomW s run legPtr data pt pm).map Prod.fst).all
      (fun k => decide (k.toNat + 8 ≤ 352 ∧ k.toNat % 8 = 0)) = true := by
    rw [only]
    rfl
  exact fun f m => of_decide_eq_true (List.all_eq_true.mp all f.1 (List.mem_map_of_mem m))

theorem look (s : SvmState) (run legPtr data pt pm i : Ptr) (fit : i.toNat + 352 < 2 ^ 64) (k v : UInt64)
    (small : k.toNat < 44) (is : (roomW s run legPtr data pt pm).reverse.lookup (k * 8) = some v) :
    wd (Contract.writeWords i s (roomW s run legPtr data pt pm)) i k = v := by
  have at_ : (k * 8).toNat = k.toNat * 8 := by
    rw [UInt64.toNat_mul]
    exact Nat.mod_eq_of_lt (by
      change k.toNat * 8 < 2 ^ 64
      omega)
  unfold wd
  rw [readU64_writeWords _ 352 fit (k * 8) (by omega) (by omega) _ (roomKeys s run legPtr data pt pm) s, is]
  rfl

theorem marketRead (s : SvmState) (run legPtr data pt pm i : Ptr) (fit : i.toNat + 352 < 2 ^ 64) :
    marketIn (Contract.writeWords i s (roomW s run legPtr data pt pm)) i =
      ⟨s.readU64 (data + 8), ⟨s.readU64 (data + 304), s.readU64 (data + 320), s.readU64 (data + 336)⟩,
        ⟨s.readU64 (data + 312), s.readU64 (data + 328), s.readU64 (data + 344)⟩, s.readU64 (data + 360),
        s.readU64 (data + 368), s.readU64 (data + 376), s.readU64 (data + 384), s.readU64 (data + 280),
        s.readU64 (data + 208), s.readU64 (data + 216), s.readU64 (data + 256), s.readU64 (data + 0),
        s.readU64 (data + 288), s.readU64 (data + 264)⟩ := by
  have l := look s run legPtr data pt pm i fit
  unfold marketIn
  rw [l 0 (s.readU64 (data + 8)) (by decide) rfl]
  rw [l 1 (s.readU64 (data + 304)) (by decide) rfl]
  rw [l 2 (s.readU64 (data + 320)) (by decide) rfl]
  rw [l 3 (s.readU64 (data + 336)) (by decide) rfl]
  rw [l 4 (s.readU64 (data + 312)) (by decide) rfl]
  rw [l 5 (s.readU64 (data + 328)) (by decide) rfl]
  rw [l 6 (s.readU64 (data + 344)) (by decide) rfl]
  rw [l 7 (s.readU64 (data + 360)) (by decide) rfl]
  rw [l 8 (s.readU64 (data + 368)) (by decide) rfl]
  rw [l 9 (s.readU64 (data + 376)) (by decide) rfl]
  rw [l 10 (s.readU64 (data + 384)) (by decide) rfl]
  rw [l 11 (s.readU64 (data + 280)) (by decide) rfl]
  rw [l 12 (s.readU64 (data + 208)) (by decide) rfl]
  rw [l 13 (s.readU64 (data + 216)) (by decide) rfl]
  rw [l 14 (s.readU64 (data + 256)) (by decide) rfl]
  rw [l 15 (s.readU64 (data + 0)) (by decide) rfl]
  rw [l 16 (s.readU64 (data + 288)) (by decide) rfl]
  rw [l 17 (s.readU64 (data + 264)) (by decide) rfl]

theorem takerRead (s : SvmState) (run legPtr data pt pm i : Ptr) (fit : i.toNat + 352 < 2 ^ 64) :
    posIn (Contract.writeWords i s (roomW s run legPtr data pt pm)) i 20 =
      posOf (s.readU64 (pt + 0)) (s.readU64 (pt + 48)) (s.readU64 (pt + 56))
        (s.readU64 (pt + 64)) (s.readU64 (pt + 72)) (s.readU64 (pt + 80)) (s.readU64 (pt + 88)) := by
  have l := look s run legPtr data pt pm i fit
  unfold posIn
  simp only [UInt64.reduceAdd]
  rw [l 20 (s.readU64 (pt + 0)) (by decide) rfl]
  rw [l 21 (s.readU64 (pt + 48)) (by decide) rfl]
  rw [l 22 (s.readU64 (pt + 56)) (by decide) rfl]
  rw [l 23 (s.readU64 (pt + 64)) (by decide) rfl]
  rw [l 24 (s.readU64 (pt + 72)) (by decide) rfl]
  rw [l 25 (s.readU64 (pt + 80)) (by decide) rfl]
  rw [l 26 (s.readU64 (pt + 88)) (by decide) rfl]

theorem makerRead (s : SvmState) (run legPtr data pt pm i : Ptr) (fit : i.toNat + 352 < 2 ^ 64) :
    posIn (Contract.writeWords i s (roomW s run legPtr data pt pm)) i 27 =
      posOf (s.readU64 (pm + 0)) (s.readU64 (pm + 48)) (s.readU64 (pm + 56))
        (s.readU64 (pm + 64)) (s.readU64 (pm + 72)) (s.readU64 (pm + 80)) (s.readU64 (pm + 88)) := by
  have l := look s run legPtr data pt pm i fit
  unfold posIn
  simp only [UInt64.reduceAdd]
  rw [l 27 (s.readU64 (pm + 0)) (by decide) rfl]
  rw [l 28 (s.readU64 (pm + 48)) (by decide) rfl]
  rw [l 29 (s.readU64 (pm + 56)) (by decide) rfl]
  rw [l 30 (s.readU64 (pm + 64)) (by decide) rfl]
  rw [l 31 (s.readU64 (pm + 72)) (by decide) rfl]
  rw [l 32 (s.readU64 (pm + 80)) (by decide) rfl]
  rw [l 33 (s.readU64 (pm + 88)) (by decide) rfl]

/-! ### `askCalc` and `askResult` -/

/-- What the input buffer holds. -/
structure Inputs (s : SvmState) (i : Ptr) (st : St) (a : Read) (leg : Order) (row : MarketAsk) (p q : Pos) : Prop where
  row : marketIn s i = row
  p : posIn s i 20 = p
  q : posIn s i 27 = q
  capT : wd s i 34 = a.capT
  capM : wd s i 35 = a.capM
  buys : (wd s i 36).toUInt8 = leg.buys
  limit : wd s i 37 = leg.limit
  aT : wd s i 39 = st.aT
  aM : wd s i 40 = st.aM
  credT : wd s i 41 = st.credT
  credM : wd s i 42 = st.credM
  qty : wd s i 43 = leg.qty

theorem inputsRead (s : SvmState) (run legPtr data pt pm i : Ptr) (fit : i.toNat + 352 < 2 ^ 64) (st : St) (a : Read)
    (leg : Order) (row : MarketAsk) (p q : Pos)
    (legIs : leg = ⟨s.readU8 (legPtr + 0), s.readU8 (legPtr + 1), s.readU64 (legPtr + 2), s.readU64 (legPtr + 10)⟩)
    (rowIs : row = ⟨s.readU64 (data + 8), ⟨s.readU64 (data + 304), s.readU64 (data + 320), s.readU64 (data + 336)⟩,
      ⟨s.readU64 (data + 312), s.readU64 (data + 328), s.readU64 (data + 344)⟩, s.readU64 (data + 360),
      s.readU64 (data + 368), s.readU64 (data + 376), s.readU64 (data + 384), s.readU64 (data + 280),
      s.readU64 (data + 208), s.readU64 (data + 216), s.readU64 (data + 256), s.readU64 (data + 0),
      s.readU64 (data + 288), s.readU64 (data + 264)⟩)
    (pIs : p = posOf (s.readU64 (pt + 0)) (s.readU64 (pt + 48)) (s.readU64 (pt + 56)) (s.readU64 (pt + 64))
      (s.readU64 (pt + 72)) (s.readU64 (pt + 80)) (s.readU64 (pt + 88)))
    (qIs : q = posOf (s.readU64 (pm + 0)) (s.readU64 (pm + 48)) (s.readU64 (pm + 56)) (s.readU64 (pm + 64))
      (s.readU64 (pm + 72)) (s.readU64 (pm + 80)) (s.readU64 (pm + 88)))
    (aIs : InMemory.read s (run + 96) = a) (stIs : InMemory.read s (run + 192) = st) :
    Inputs (Contract.writeWords i s (roomW s run legPtr data pt pm)) i st a leg row p q := by
  have aRead := aIs.symm
  have stRead := stIs.symm
  simp only [InMemory.read, InMemory.size, UInt64.add_assoc, UInt64.reduceAdd] at aRead stRead
  have l := look s run legPtr data pt pm i fit
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [rowIs]
    exact marketRead s run legPtr data pt pm i fit
  · rw [pIs]
    exact takerRead s run legPtr data pt pm i fit
  · rw [qIs]
    exact makerRead s run legPtr data pt pm i fit
  · rw [aRead]
    exact l 34 _ (by decide) rfl
  · rw [aRead]
    exact l 35 _ (by decide) rfl
  · rw [l 36 (s.readU8 (legPtr + 1)).toUInt64 (by decide) rfl, legIs]
    exact UInt8.toUInt8_toUInt64 _
  · rw [legIs]
    exact l 37 _ (by decide) rfl
  · rw [stRead]
    exact l 39 _ (by decide) rfl
  · rw [stRead]
    exact l 40 _ (by decide) rfl
  · rw [stRead]
    exact l 41 _ (by decide) rfl
  · rw [stRead]
    exact l 42 _ (by decide) rfl
  · rw [legIs]
    exact l 43 _ (by decide) rfl

theorem calcIs (s : SvmState) (i : Ptr) (st : St) (a : Read) (leg : Order) (row : MarketAsk) (p q : Pos)
    (h : Inputs s i st a leg row p q) :
    askResult core st a leg row p q = calcOf s i >>= fun r =>
      .ok (({ st with aT := r.1.1, credT := r.1.2.1, credM := r.1.2.2 } : St), r.2.map core.asks.offerWords) := by
  unfold calcOf askResult
  rw [h.row, h.p, h.q, h.capT, h.capM, h.aT, h.aM, h.credT, h.credM, h.buys, h.limit, h.qty]
  change ((lookCalc a.capT a.capM leg.qty (st.aM >>> 32) st.aT st.credT st.credM row p q >>= fun l =>
      Pure.pure ({ st with aT := l.1, credT := l.2.1, credM := l.2.2 } : St)) : Scalar St).eval >>= _ = _
  rw [Scalar.eval_bind]
  cases (lookCalc a.capT a.capM leg.qty (st.aM >>> 32) st.aT st.credT st.credM row p q).eval with
  | error e => rfl
  | ok l =>
    change (if (leg.qty != 0) = true then
        (offerCalc leg.buys leg.qty leg.limit (st.aM >>> 32) row q).eval >>= fun v =>
          .ok (({ st with aT := l.1, credT := l.2.1, credM := l.2.2 } : St), some (core.asks.offerWords v))
        else .ok (({ st with aT := l.1, credT := l.2.1, credM := l.2.2 } : St), none)) =
      ((if (leg.qty != 0) = true then
        (offerCalc leg.buys leg.qty leg.limit (st.aM >>> 32) row q).eval >>= fun r => .ok (l, some r)
        else .ok (l, none)) >>= fun r =>
          .ok (({ st with aT := r.1.1, credT := r.1.2.1, credM := r.1.2.2 } : St), r.2.map core.asks.offerWords))
    split
    · cases (offerCalc leg.buys leg.qty leg.limit (st.aM >>> 32) row q).eval <;> rfl
    · rfl

theorem calcShape (s : SvmState) (i : Ptr) (n : UInt64) (qty : wd s i 43 = n)
    (r : (UInt64 × UInt64 × UInt64) × Option Row) (is : calcOf s i = .ok r) : r.2.isSome = (n != 0) := by
  unfold calcOf at is
  rw [qty] at is
  cases looked : (lookCalc (wd s i 34) (wd s i 35) n (wd s i 40 >>> 32) (wd s i 39) (wd s i 41) (wd s i 42)
      (marketIn s i) (posIn s i 20) (posIn s i 27)).eval with
  | error e =>
    rw [looked] at is
    cases is
  | ok l =>
    rw [looked] at is
    change (if (n != 0) = true then _ else _) = _ at is
    split at is
    next traded =>
      rw [traded]
      cases offered : (offerCalc (wd s i 36).toUInt8 n (wd s i 37) (wd s i 40 >>> 32) (marketIn s i)
          (posIn s i 27)).eval with
      | error e =>
        rw [offered] at is
        cases is
      | ok v =>
        rw [offered] at is
        cases is
        rfl
    next free =>
      cases is
      simp only [Option.isSome_none]
      exact (Bool.eq_false_iff.mpr free).symm

theorem outKeys_ (r : (UInt64 × UInt64 × UInt64) × Option Row) :
    ∀ f ∈ outWords r, f.1.toNat + 8 ≤ 72 ∧ f.1.toNat % 8 = 0 := by
  obtain ⟨l, _ | v⟩ := r <;> intro f m
  · simp only [outWords, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl <;> dsimp only <;> exact ⟨by decide, by decide⟩
  · simp only [outWords, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;>
      exact ⟨by decide, by decide⟩

theorem backCopied (s : SvmState) (out : Ptr) (l : UInt64 × UInt64 × UInt64)
    (h0 : s.readU64 (out + 0) = l.1) (h8 : s.readU64 (out + 8) = l.2.1) (h16 : s.readU64 (out + 16) = l.2.2) :
    copied s out [(0, 224), (8, 272), (16, 280)] = [(224, l.1), (272, l.2.1), (280, l.2.2)] := by
  simp only [copied, List.map_cons, List.map_nil, h0, h8, h16]

theorem giveCopied (s : SvmState) (out : Ptr) (v : Row)
    (h0 : s.readU64 (out + 24) = v.flags) (h1 : s.readU64 (out + 32) = v.id) (h2 : s.readU64 (out + 40) = v.qty)
    (h3 : s.readU64 (out + 48) = v.mark) (h4 : s.readU64 (out + 56) = v.band)
    (h5 : s.readU64 (out + 64) = v.contracts) :
    copied s out [(24, 0), (32, 8), (40, 16), (48, 24), (56, 32), (64, 40)] = (core.asks.offerWords v).words := by
  simp only [copied, List.map_cons, List.map_nil, h0, h1, h2, h3, h4, h5]
  rfl

/-! ### The whole of `askWork` -/

/-- A record of the ask pass that writing the room leaves. -/
theorem keeps (run p : Ptr) (l : Nat) (s t : SvmState) (on : run.toNat + 880 + 944 ≤ STACK_MEM_HI.toNat)
    (place : Above p l ∨ (run.toNat ≤ p.toNat ∧ p.toNat + l ≤ run.toNat + 880))
    (a : Touch run (fun k => 880 ≤ k ∧ k < 880 + 944) s t) (x : Ptr) (low : p.toNat ≤ x.toNat)
    (high : x.toNat < p.toNat + l) : t.mem x = s.mem x := by
  refine a.mem x fun o q h => ?_
  rcases place with ⟨above, _⟩ | ⟨_, below⟩
  all_goals omega

theorem word_same (p : Ptr) (l : Nat) (s t : SvmState) (fit : p.toNat + l < 2 ^ 64)
    (same : ∀ x : Ptr, p.toNat ≤ x.toNat → x.toNat < p.toNat + l → t.mem x = s.mem x)
    (off : UInt64) (inside : off.toNat + 8 ≤ l) : t.readU64 (p + off) = s.readU64 (p + off) := by
  have at_ : (p + off).toNat = p.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  have z : p + off + 0 = p + off := UInt64.add_zero _
  have := InMemory.word.read_local t s (p + off) (by
      change _ + 8 < _
      omega)
    (fun x lo hi => same x (by omega) (by
        change _ < _ + 8 at hi
        omega))
  change t.readU64 (p + off + 0) = s.readU64 (p + off + 0) at this
  rwa [z] at this

theorem copied_same (p : Ptr) (l : Nat) (s t : SvmState) (fit : p.toNat + l < 2 ^ 64)
    (same : ∀ x : Ptr, p.toNat ≤ x.toNat → x.toNat < p.toNat + l → t.mem x = s.mem x)
    (fs : List (UInt64 × UInt64)) (inside : ∀ w ∈ fs, w.1.toNat + 8 ≤ l) : copied t p fs = copied s p fs := by
  refine List.map_congr_left fun w at_ => ?_
  rw [word_same p l s t fit same w.1 (inside w at_)]

/-- Where a record of the ask pass may lie: above the stack, or in the frame below the room. -/
def Place (run p : Ptr) : Prop :=
  Above p 96 ∨ (run.toNat ≤ p.toNat ∧ p.toNat + 96 ≤ run.toNat + 880)

theorem askWork_works : ∀ (run legPtr data pt pm : Ptr) (o : Nat) (st : St) (a : Read) (leg : Order) (row : MarketAsk)
    (p q : Pos) (s : SvmState),
    run.toNat + 880 + 944 ≤ STACK_MEM_HI.toNat → 400 ≤ o → o ≤ 784 →
    Above legPtr 18 → Above data 424 → Place run pt → Place run pm →
    (∀ t, Touch run (fun k => 880 ≤ k ∧ k < 880 + 944) s t →
      core.reads.leg.run legPtr t = .ok leg t ∧ InMemory.read t (run + 96) = a ∧ InMemory.read t (run + 192) = st ∧
        core.reads.row.run data t = .ok row t ∧ core.reads.position.run pt t = .ok p t ∧
        core.reads.position.run pm t = .ok q t) →
    Matches (askWork (run + UInt64.ofNat 880) run legPtr data pt pm (run + UInt64.ofNat o) s)
      (askResult core st a leg row p q)
      fun r _ s' => Touch run (AskWrites core 944 o leg) s s' ∧ InMemory.read s' (run + 192) = r.1 ∧
        ∀ w, r.2 = some w → readByteArray s (run + UInt64.ofNat o) 48 = zeros 48 →
          readByteArray s' (run + UInt64.ofNat o) 48 = put (zeros 48) 0 w := by
  intro run legPtr data pt pm o st a leg row p q s on low high legAbove dataAbove ptAt pmAt reads
  have top : STACK_MEM_HI.toNat < 2 ^ 63 := by decide
  obtain ⟨legRun, aIs, stIs, rowRun, pRun, qRun⟩ := reads s (Touch.refl s)
  have legIs : leg =
      ⟨s.readU8 (legPtr + 0), s.readU8 (legPtr + 1), s.readU64 (legPtr + 2), s.readU64 (legPtr + 10)⟩ := by
    have h : order.run legPtr s = .ok ⟨s.readU8 (legPtr + 0), s.readU8 (legPtr + 1), s.readU64 (legPtr + 2),
        s.readU64 (legPtr + 10)⟩ s := rfl
    injection legRun.symm.trans h
  have rowIs : row = ⟨s.readU64 (data + 8), ⟨s.readU64 (data + 304), s.readU64 (data + 320), s.readU64 (data + 336)⟩,
      ⟨s.readU64 (data + 312), s.readU64 (data + 328), s.readU64 (data + 344)⟩, s.readU64 (data + 360),
      s.readU64 (data + 368), s.readU64 (data + 376), s.readU64 (data + 384), s.readU64 (data + 280),
      s.readU64 (data + 208), s.readU64 (data + 216), s.readU64 (data + 256), s.readU64 (data + 0),
      s.readU64 (data + 288), s.readU64 (data + 264)⟩ := by
    have h : marketAsk.run data s = .ok ⟨s.readU64 (data + 8),
        ⟨s.readU64 (data + 304), s.readU64 (data + 320), s.readU64 (data + 336)⟩,
        ⟨s.readU64 (data + 312), s.readU64 (data + 328), s.readU64 (data + 344)⟩, s.readU64 (data + 360),
        s.readU64 (data + 368), s.readU64 (data + 376), s.readU64 (data + 384), s.readU64 (data + 280),
        s.readU64 (data + 208), s.readU64 (data + 216), s.readU64 (data + 256), s.readU64 (data + 0),
        s.readU64 (data + 288), s.readU64 (data + 264)⟩ s := rfl
    injection rowRun.symm.trans h
  have posRun : ∀ x : Ptr, posAsk.run x s = .ok (posOf (s.readU64 (x + 0)) (s.readU64 (x + 48)) (s.readU64 (x + 56))
      (s.readU64 (x + 64)) (s.readU64 (x + 72)) (s.readU64 (x + 80)) (s.readU64 (x + 88))) s := fun _ => rfl
  have pIs : p = posOf (s.readU64 (pt + 0)) (s.readU64 (pt + 48)) (s.readU64 (pt + 56)) (s.readU64 (pt + 64))
      (s.readU64 (pt + 72)) (s.readU64 (pt + 80)) (s.readU64 (pt + 88)) := by
    injection pRun.symm.trans (posRun pt)
  have qIs : q = posOf (s.readU64 (pm + 0)) (s.readU64 (pm + 48)) (s.readU64 (pm + 56)) (s.readU64 (pm + 64))
      (s.readU64 (pm + 72)) (s.readU64 (pm + 80)) (s.readU64 (pm + 88)) := by
    injection qRun.symm.trans (posRun pm)
  have keepsT : ∀ (p : Ptr) (l : Nat), Above p l ∨ (run.toNat ≤ p.toNat ∧ p.toNat + l ≤ run.toNat + 880) →
      ∀ t, Touch run (fun k => 880 ≤ k ∧ k < 880 + 944) s t →
      ∀ x : Ptr, p.toNat ≤ x.toNat → x.toNat < p.toNat + l → t.mem x = s.mem x :=
    fun p l place t a x lo hi => keeps run p l s t on place a x lo hi
  have roomAt : (run + UInt64.ofNat 880).toNat = run.toNat + 880 := at_run (by omega)
  have oAt : (run + UInt64.ofNat o).toNat = run.toNat + o := at_run (by omega)
  have fitOf : ∀ (p : Ptr) (l : Nat), l ≤ 880 → Above p l ∨ (run.toNat ≤ p.toNat ∧ p.toNat + l ≤ run.toNat + 880) →
      p.toNat + l < 2 ^ 64 ∧
        (p.toNat + l ≤ (run + UInt64.ofNat 880).toNat ∨ (run + UInt64.ofNat 880).toNat + 944 ≤ p.toNat) := by
    intro p l small place
    rw [roomAt]
    rcases place with ⟨above, fit⟩ | ⟨_, below⟩
    · exact ⟨fit, .inr (by omega)⟩
    · exact ⟨by omega, .inl (by omega)⟩
  have toRoom : ∀ (p : Ptr) (l : Nat) (place : Above p l ∨ (run.toNat ≤ p.toNat ∧ p.toNat + l ≤ run.toNat + 880))
      (_ : l ≤ 880) (fs : List (UInt64 × UInt64)) (_ : ∀ w ∈ fs, w.1.toNat + 8 ≤ l ∧ w.2.toNat + 8 ≤ 944)
      (t : SvmState) (_ : Touch run (fun k => 880 ≤ k ∧ k < 880 + 944) s t),
      copyWords p (run + UInt64.ofNat 880) fs t =
          .ok () (Contract.writeWords (run + UInt64.ofNat 880) t (copied s p fs)) ∧
        Touch run (fun k => 880 ≤ k ∧ k < 880 + 944) s
          (Contract.writeWords (run + UInt64.ofNat 880) t (copied s p fs)) := by
    intro p l place small fs inside t a
    obtain ⟨fit, apart⟩ := fitOf p l small place
    have runs := copyWords_run p (run + UInt64.ofNat 880) l 944 fit (by omega) apart fs inside t
    rw [copied_same p l s t fit (keepsT p l place t a) fs fun w m => (inside w m).1] at runs
    refine ⟨runs, (a.trans (touch_words (o := 880) (size := 944) t _ (fun f m => ?_) (by omega))).mono
      fun k q => q.elim id id⟩
    obtain ⟨w, m', rfl⟩ := List.mem_map.mp m
    exact (inside w m').2
  unfold askWork
  obtain ⟨c1, t1⟩ := toRoom data 424 (.inl dataAbove) (by omega)
    [(8, 0), (304, 8), (320, 16), (336, 24), (312, 32), (328, 40), (344, 48), (360, 56), (368, 64), (376, 72),
     (384, 80), (280, 88), (208, 96), (216, 104), (256, 112), (0, 120), (288, 128), (264, 136)] (by decide) s
    (Touch.refl s)
  refine Ask.step_ok c1 ?_
  obtain ⟨c2, t2⟩ := toRoom pt 96 ptAt (by omega)
    [(0, 160), (48, 168), (56, 176), (64, 184), (72, 192), (80, 200), (88, 208)] (by decide) _ t1
  refine Ask.step_ok c2 ?_
  obtain ⟨c3, t3⟩ := toRoom pm 96 pmAt (by omega)
    [(0, 216), (48, 224), (56, 232), (64, 240), (72, 248), (80, 256), (88, 264)] (by decide) _ t2
  refine Ask.step_ok c3 ?_
  obtain ⟨c4, t4⟩ := toRoom run 880 (.inr ⟨Nat.le_refl _, Nat.le_refl _⟩) (Nat.le_refl _)
    [(96, 272), (104, 280), (224, 312), (264, 320), (272, 328), (280, 336)] (by decide) _ t3
  refine Ask.step_ok c4 ?_
  have legMem := keepsT legPtr 18 (.inl legAbove)
  have legFit : legPtr.toNat + 18 < 2 ^ 64 := legAbove.2
  have legWord : ∀ t, Touch run (fun k => 880 ≤ k ∧ k < 880 + 944) s t → ∀ off : UInt64, off.toNat + 8 ≤ 18 →
      loadU64 legPtr off t = .ok (s.readU64 (legPtr + off)) t := fun t a off le => by
    rw [loadOk, word_same legPtr 18 s t legFit (legMem t a) off le]
  have legByte : ∀ t, Touch run (fun k => 880 ≤ k ∧ k < 880 + 944) s t →
      loadU8 legPtr 1 t = .ok (s.readU8 (legPtr + 1)) t := fun t a => by
    have at_ : (legPtr + 1).toNat = legPtr.toNat + 1 := u64_add_toNat_noWrap (by
      have : (1 : UInt64).toNat = 1 := rfl
      omega)
    have same : t.readU8 (legPtr + 1) = s.readU8 (legPtr + 1) := by
      unfold SvmState.readU8
      rw [legMem t a (legPtr + 1) (by omega) (by omega)]
    rw [(TxForward.fwd_loadU8 legPtr 1 t).run, same]
  have put8 : ∀ (off v : UInt64) (t : SvmState), Touch run (fun k => 880 ≤ k ∧ k < 880 + 944) s t →
      off.toNat + 8 ≤ 944 →
      storeU64 (run + UInt64.ofNat 880) off v t =
          .ok () (Contract.writeWords (run + UInt64.ofNat 880) t [(off, v)]) ∧
        Touch run (fun k => 880 ≤ k ∧ k < 880 + 944) s
          (Contract.writeWords (run + UInt64.ofNat 880) t [(off, v)]) := by
    intro off v t a le
    have at_ : (run + UInt64.ofNat 880 + off).toNat = run.toNat + 880 + off.toNat := by
      rw [u64_add_toNat_noWrap (by omega), roomAt]
    refine ⟨(TxForward.fwd_storeU64 _ off v t (by omega)).run,
      (a.trans (touch_words (o := 880) (size := 944) t _ (fun f m => ?_) (by omega))).mono fun k q => q.elim id id⟩
    cases List.mem_singleton.mp m
    exact le
  refine Ask.step_ok (legByte _ t4) ?_
  obtain ⟨c5, t5⟩ := put8 288 (s.readU8 (legPtr + 1)).toUInt64 _ t4 (by decide)
  refine Ask.step_ok c5 ?_
  refine Ask.step_ok (legWord _ t5 10 (by decide)) ?_
  obtain ⟨c6, t6⟩ := put8 296 (s.readU64 (legPtr + 10)) _ t5 (by decide)
  refine Ask.step_ok c6 ?_
  refine Ask.step_ok (legWord _ t6 2 (by decide)) ?_
  obtain ⟨c7, t7⟩ := put8 344 (s.readU64 (legPtr + 2)) _ t6 (by decide)
  refine Ask.step_ok c7 ?_
  rw [askF_is]
  simp only [← LeanSVM.Verify.DslBranch.writeWords_append]
  have tW : Touch run (fun k => 880 ≤ k ∧ k < 880 + 944) s
      (Contract.writeWords (run + UInt64.ofNat 880) s (roomW s run legPtr data pt pm)) := by
    simp only [← LeanSVM.Verify.DslBranch.writeWords_append] at t7
    exact t7
  change Matches ((askCalc _ _ >>= _) (Contract.writeWords _ s (roomW s run legPtr data pt pm))) _ _
  have roomFit : (run + UInt64.ofNat 880).toNat + 352 < 2 ^ 64 := by omega
  have inputs := inputsRead s run legPtr data pt pm (run + UInt64.ofNat 880) roomFit st a leg row p q legIs rowIs
    pIs qIs aIs stIs
  generalize hs1 : Contract.writeWords (run + UInt64.ofNat 880) s (roomW s run legPtr data pt pm) = s1 at tW inputs ⊢
  have calc_ := calcIs s1 (run + UInt64.ofNat 880) st a leg row p q inputs
  have shape := calcShape s1 (run + UInt64.ofNat 880) leg.qty inputs.qty
  rw [calc_]
  have outAt : (run + UInt64.ofNat 880 + 352).toNat = run.toNat + 1232 := by
    rw [u64_add_toNat_noWrap (by
      have : (352 : UInt64).toNat = 352 := rfl
      omega), roomAt]
    rfl
  have runs := askCalc_run (run + UInt64.ofNat 880) (run + UInt64.ofNat 880 + 352) s1 roomFit (by omega) (by
    rw [outAt, roomAt]
    exact Nat.le_refl _)
  refine Matches.bind runs ?_
  rintro r ⟨⟩ s2 isOk rfl
  have traded := shape r isOk
  generalize hs2 : Contract.writeWords (run + UInt64.ofNat 880 + 352) s1 (outWords r) = s2
  have outKeys := outKeys_ r
  have outFits : Contract.Fits 72 (outWords r) := fun f m => (outKeys f m).1
  have t12 : Touch run (fun k => 880 ≤ k ∧ k < 880 + 944) s s2 := by
    have at_ : run + UInt64.ofNat 880 + 352 = run + UInt64.ofNat 1232 := by
      rw [UInt64.add_assoc]
      rfl
    have t := touch_words (run := run) (o := 1232) (size := 72) s1 (outWords r) outFits (by omega)
    rw [← at_, hs2] at t
    exact (tW.trans t).mono fun k w => by omega
  have outRead : ∀ off : UInt64, off.toNat + 8 ≤ 72 → off.toNat % 8 = 0 →
      s2.readU64 (run + UInt64.ofNat 880 + 352 + off) =
        ((outWords r).reverse.lookup off).getD (s1.readU64 (run + UInt64.ofNat 880 + 352 + off)) := by
    intro off le even
    rw [← hs2]
    exact readU64_writeWords _ 72 (by omega) off le even _ outKeys s1
  have back : copyWords (run + UInt64.ofNat 880 + 352) run [(0, 224), (8, 272), (16, 280)] s2 =
      .ok () (Contract.writeWords run s2 [(224, r.1.1), (272, r.1.2.1), (280, r.1.2.2)]) := by
    have value : ∀ (off v : UInt64), off.toNat + 8 ≤ 72 → off.toNat % 8 = 0 → (outWords r).reverse.lookup off = some v →
        s2.readU64 (run + UInt64.ofNat 880 + 352 + off) = v := fun off v le even is => by
      rw [outRead off le even, is]
      rfl
    have are := backCopied s2 (run + UInt64.ofNat 880 + 352) r.1
      (value 0 _ (by decide) (by decide) (by obtain ⟨l, _ | v⟩ := r <;> rfl))
      (value 8 _ (by decide) (by decide) (by obtain ⟨l, _ | v⟩ := r <;> rfl))
      (value 16 _ (by decide) (by decide) (by obtain ⟨l, _ | v⟩ := r <;> rfl))
    rw [← are]
    exact copyWords_run (run + UInt64.ofNat 880 + 352) run 72 880 (by omega) (by omega) (.inr (by omega)) _
      (by decide) s2
  refine Ask.step_ok back ?_
  generalize hs3 : Contract.writeWords run s2 [(224, r.1.1), (272, r.1.2.1), (280, r.1.2.2)] = s3
  have t23 : Touch run (fun k => 192 ≤ k ∧ k < 288) s2 s3 := by
    have w1 := touch_word (run := run) (o := 224) s2 r.1.1 (by omega)
    have w2 := touch_word (run := run) (o := 272) (s2.writeU64 (run + UInt64.ofNat 224) r.1.1) r.1.2.1 (by omega)
    have w3 := touch_word (run := run) (o := 280)
      ((s2.writeU64 (run + UInt64.ofNat 224) r.1.1).writeU64 (run + UInt64.ofNat 272) r.1.2.1) r.1.2.2 (by omega)
    rw [← hs3]
    exact ((w1.trans w2).trans w3).mono fun k w => by omega
  have stWord : ∀ off : UInt64, off.toNat + 8 ≤ 880 → off.toNat % 8 = 0 →
      s3.readU64 (run + off) =
        (([(224, r.1.1), (272, r.1.2.1), (280, r.1.2.2)] : Contract.Words).reverse.lookup off).getD
          (s.readU64 (run + off)) := by
    intro off le even
    have keys3 : ∀ f ∈ ([(224, r.1.1), (272, r.1.2.1), (280, r.1.2.2)] : Contract.Words),
        f.1.toNat + 8 ≤ 880 ∧ f.1.toNat % 8 = 0 := by
      intro f m
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl | rfl <;> dsimp only <;> exact ⟨by decide, by decide⟩
    rw [← hs3, readU64_writeWords run 880 (by omega) off le even _ keys3 s2,
      word_same run 880 s s2 (by omega) (keepsT run 880 (.inr ⟨Nat.le_refl _, Nat.le_refl _⟩) _ t12) off le]
  have t13 : Touch run (fun k => (192 ≤ k ∧ k < 288) ∨ (880 ≤ k ∧ k < 880 + 944)) s s3 :=
    (t12.trans t23).mono fun k w => w.symm
  have stBytes : InMemory.bytes St = 96 := rfl
  have finish : ∀ s4, Touch run (fun k => (leg.qty != 0) = true ∧ o ≤ k ∧ k < o + 48) s3 s4 →
      (∀ v, r.2 = some v → readByteArray s (run + UInt64.ofNat o) 48 = zeros 48 →
        readByteArray s4 (run + UInt64.ofNat o) 48 = put (zeros 48) 0 (core.asks.offerWords v)) →
      Touch run (AskWrites core 944 o leg) s s4 ∧
        InMemory.read s4 (run + 192) = ({ st with aT := r.1.1, credT := r.1.2.1, credM := r.1.2.2 } : St) ∧
        ∀ w, r.2.map core.asks.offerWords = some w → readByteArray s (run + UInt64.ofNat o) 48 = zeros 48 →
          readByteArray s4 (run + UInt64.ofNat o) 48 = put (zeros 48) 0 w := by
    intro s4 t34 offer
    refine ⟨(t13.trans t34).mono fun k w => ?_, ?_, fun w is empty => ?_⟩
    · rcases w with (w | w) | w
      · exact .inl ⟨w.1, by
          rw [stBytes]
          omega⟩
      · exact .inr (.inr w)
      · exact .inr (.inl w)
    · have word : ∀ off : UInt64, 192 ≤ off.toNat → off.toNat + 8 ≤ 288 → off.toNat % 8 = 0 →
          s4.readU64 (run + off) =
            (([(224, r.1.1), (272, r.1.2.1), (280, r.1.2.2)] : Contract.Words).reverse.lookup off).getD
              (s.readU64 (run + off)) := by
        intro off lo hi even
        have kept := word_kept t34 (o := off.toNat) (by omega) (fun k w => by omega)
        rw [UInt64.ofNat_toNat] at kept
        rw [kept]
        exact stWord off (by omega) even
      have stRead := stIs.symm
      simp only [InMemory.read, InMemory.size, UInt64.add_assoc, UInt64.reduceAdd] at stRead ⊢
      rw [stRead]
      simp only [St.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals exact word _ (by decide) (by decide) (by decide)
    · obtain ⟨v, vIs, rfl⟩ := Option.map_eq_some_iff.mp is
      exact offer v vIs empty
  split
  next yes =>
    have some_ : r.2.isSome = true := by
      rw [traded, legIs]
      exact yes
    obtain ⟨v, vIs⟩ := Option.isSome_iff_exists.mp some_
    have outKept : ∀ off : UInt64, off.toNat + 8 ≤ 72 →
        s3.readU64 (run + UInt64.ofNat 880 + 352 + off) = s2.readU64 (run + UInt64.ofNat 880 + 352 + off) := by
      intro off le
      have at_ : run + UInt64.ofNat 880 + 352 + off = run + UInt64.ofNat (1232 + off.toNat) := by
        have sum : UInt64.ofNat 1232 = UInt64.ofNat 880 + 352 := by decide
        rw [UInt64.ofNat_add, UInt64.ofNat_toNat, sum]
        simp only [UInt64.add_assoc]
      rw [at_]
      exact word_kept t23 (o := 1232 + off.toNat) (by omega) (fun k w => by omega)
    have give : copyWords (run + UInt64.ofNat 880 + 352) (run + UInt64.ofNat o)
          [(24, 0), (32, 8), (40, 16), (48, 24), (56, 32), (64, 40)] s3 =
        .ok () (Contract.writeWords (run + UInt64.ofNat o) s3 (core.asks.offerWords v).words) := by
      have value : ∀ (off x : UInt64), off.toNat + 8 ≤ 72 → off.toNat % 8 = 0 →
          (outWords r).reverse.lookup off = some x →
          s3.readU64 (run + UInt64.ofNat 880 + 352 + off) = x := fun off x le even is => by
        rw [outKept off le, outRead off le even, is]
        rfl
      have are := giveCopied s3 (run + UInt64.ofNat 880 + 352) v
        (value 24 _ (by decide) (by decide) (by obtain ⟨l, x⟩ := r; cases vIs; rfl))
        (value 32 _ (by decide) (by decide) (by obtain ⟨l, x⟩ := r; cases vIs; rfl))
        (value 40 _ (by decide) (by decide) (by obtain ⟨l, x⟩ := r; cases vIs; rfl))
        (value 48 _ (by decide) (by decide) (by obtain ⟨l, x⟩ := r; cases vIs; rfl))
        (value 56 _ (by decide) (by decide) (by obtain ⟨l, x⟩ := r; cases vIs; rfl))
        (value 64 _ (by decide) (by decide) (by obtain ⟨l, x⟩ := r; cases vIs; rfl))
      rw [← are]
      exact copyWords_run (run + UInt64.ofNat 880 + 352) (run + UInt64.ofNat o) 72 48 (by omega) (by omega)
        (.inr (by omega)) _ (by decide) s3
    have offerFits : Contract.Fits 48 (core.asks.offerWords v).words := by
      intro f m
      simp only [LeanSVM.Writes.put, LeanSVM.Writes.nil, core, asks, List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> decide
    have t34 := touch_words (run := run) (o := o) (size := 48) s3 _ offerFits (by omega)
    refine ⟨(), _, give, finish _ (t34.mono fun k w => ⟨by
      rw [legIs]
      exact yes, w⟩) fun v' is empty => ?_⟩
    cases vIs.symm.trans is
    have zs : (zeros 48).size = 48 := Array.size_replicate ..
    have written := LeanSVM.Verify.DslCreateRecord.writeWords_read (p := run + UInt64.ofNat o)
      (core.asks.offerWords v).words s3 (zeros 48) (by
        rw [zs]
        omega) (by
        rw [zs]
        exact offerFits) (by
        rw [zs, bytes_kept t13 (o := o) (len := 48) (by omega) (fun k w => by omega)]
        exact empty)
    rw [zs] at written
    exact written.trans (put_zero _ _)
  next no =>
    have none_ : r.2 = none := by
      have : r.2.isSome = false := by
        rw [traded, legIs]
        exact Bool.eq_false_iff.mpr no
      exact Option.isNone_iff_eq_none.mp (by rw [← Option.not_isSome, this]; rfl)
    refine ⟨(), s3, rfl, finish s3 (Touch.refl s3) fun v is => ?_⟩
    rw [none_] at is
    cases is

/-! ### In the shape of `AskWorks` -/

/-- `Ask.AskWorks` with where the data, the leg and the two records lie. -/
def AskWorksPlaced (room : Nat) (work : Ptr → Ptr → Ptr → Ptr → Ptr → Ptr → Ptr → SolanaM Unit) : Prop :=
  ∀ (run legPtr data pt pm : Ptr) (o : Nat) (st : St) (a : Read) (leg : Order) (row : MarketAsk) (p q : Pos)
    (s : SvmState),
    run.toNat + stackSize core + room ≤ STACK_MEM_HI.toNat →
    384 + core.asks.headSize ≤ o → o ≤ zeroAt core →
    Above legPtr 18 → Above data core.reads.market.minSize.toNat →
    (Above pt 96 ∨ (run.toNat ≤ pt.toNat ∧ pt.toNat + 96 ≤ run.toNat + stackSize core)) →
    (Above pm 96 ∨ (run.toNat ≤ pm.toNat ∧ pm.toNat + 96 ≤ run.toNat + stackSize core)) →
    (∀ t, Touch run (fun k => stackSize core ≤ k ∧ k < stackSize core + room) s t →
      core.reads.leg.run legPtr t = .ok leg t ∧ InMemory.read t (run + 96) = a ∧ InMemory.read t (run + 192) = st ∧
        core.reads.row.run data t = .ok row t ∧ core.reads.position.run pt t = .ok p t ∧
        core.reads.position.run pm t = .ok q t) →
    Matches (work (run + UInt64.ofNat (stackSize core)) run legPtr data pt pm (run + UInt64.ofNat o) s)
      (askResult core st a leg row p q)
      fun r _ s' => Touch run (AskWrites core room o leg) s s' ∧ InMemory.read s' (run + 192) = r.1 ∧
        ∀ w, r.2 = some w → readByteArray s (run + UInt64.ofNat o) core.asks.offerSize = zeros core.asks.offerSize →
          readByteArray s' (run + UInt64.ofNat o) core.asks.offerSize = put (zeros core.asks.offerSize) 0 w

theorem askWork_is : AskWorksPlaced 944 askWork :=
  fun run legPtr data pt pm o st a leg row p q s on low high legAbove dataAbove ptAt pmAt reads =>
    askWork_works run legPtr data pt pm o st a leg row p q s on low high legAbove dataAbove ptAt pmAt reads

end CoreSpike
