import CoreSpike
import LeanSVM.Verify.OfferCallAsk
import LeanSVM.Verify.OfferCallCopy
set_option autoImplicit false

/-! Core's ask pass on pointers does what `look` and `offer` say. -/

namespace CoreSpike
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.OfferCall LeanSVM.Verify.OfferCall.Rep
open LeanSVM.Verify.OfferCall.Ask LeanSVM.Verify.HandlerContract Percolator Percolator.Core.Impl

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
    | some v => ([(24, v.flags), (32, v.id), (40, v.qty), (48, v.mark), (56, v.band), (64, v.contracts)] : Contract.Words)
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
theorem keep (i o : Ptr) (s : SvmState) (v off k : UInt64) (iFit : i.toNat + 352 < 2 ^ 64) (oFit : o.toNat + 72 < 2 ^ 64)
    (apart : i.toNat + 352 ≤ o.toNat) (offIn : off.toNat ≤ 64) (kIn : k.toNat ≤ 344) :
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

end CoreSpike
