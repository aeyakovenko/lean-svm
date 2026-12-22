import LeanSVM.Verify.DslLoop
import LeanSVM.Svm.WitnessKit
import LeanSVM.Compiler.Driver

/-!
# LeanSVM.Verify.DslLoopTest

Realistic 8-leg portfolio test suite for `LeanSVM.Verify.DslLoop`:
1. Freshness walk across all 8 legs (`allSlotsPred`) with positive + stale-leg negative witnesses.
2. Market-key lookup & first-free-slot allocation search (`findSlot`, `findSlotOrFail`) with
   hit, miss, and full-table witnesses.
3. Active-leg count & total-margin accumulation (`foldSlots`) ignoring inactive slots.
4. Single-leg alloc/free writes (`writeSlot`, `writeSlotBytes`) with `fits` + `slot_frame` + header
   preservation theorems and concrete `Contract.writeWords` execution witnesses.
5. Conditional per-leg settle (`mapSlotsWhen`) with `fits`, header framing, and inactive-slot
   preservation theorems and concrete execution witness.
-/

set_option autoImplicit false

namespace LeanSVM.Verify.DslLoopTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslLoop LeanSVM.Verify.HandlerContract
open LeanSVM.Svm.WitnessKit

/-! ### 1. Realistic 8-Leg Portfolio Account Layout (`64B` header + `8 * 64B` legs = `576B`) -/

abbrev Role := Fin 2
abbrev ROLE_PORTFOLIO : Role := ⟨0, by decide⟩
abbrev ROLE_MARKET : Role := ⟨1, by decide⟩

def PORTFOLIO_HDR_SIZE : Nat := 64
def LEG_STRIDE : Nat := 64
def LEG_COUNT : Nat := 8
def PORTFOLIO_SIZE : Nat := 576

def LEG_ACTIVE_OFF : Nat := 0
def LEG_MARGIN_OFF : Nat := 8
def LEG_SYNC_SLOT_OFF : Nat := 16
def LEG_PNL_OFF : Nat := 24
def LEG_MARKET_KEY_OFF : Nat := 32

def ERR_STALE_LEG : UInt64 := 0x7001
def ERR_PORTFOLIO_FULL : UInt64 := 0x7002
def PORTFOLIO_MAGIC : UInt64 := 0x504f5254464f4c31

/-- Declarative 8-leg `SlotTable` inside account role `ROLE_PORTFOLIO`. -/
def legsTable : SlotTable Role :=
  SlotTable.mk' ROLE_PORTFOLIO PORTFOLIO_HDR_SIZE LEG_STRIDE LEG_COUNT

theorem legsTable_totalSize : legsTable.totalSize = PORTFOLIO_SIZE := rfl

/-! ### 2. Bounded Read Queries Over All 8 Legs -/

/-- Check every active leg was synced within `maxAge` slots of `nowSlot`. -/
def legFreshQuery (nowSlot maxAge : UInt64) (i : Fin legsTable.count) : Query Role 8 Bool :=
  Query.bind (legsTable.byte i LEG_ACTIVE_OFF) (fun act =>
    Query.branch (act == 0)
      (Query.pure true)
      (Query.bind (legsTable.word i LEG_SYNC_SLOT_OFF) (fun syncSlot =>
        Query.pure (decide (syncSlot ≤ nowSlot ∧ nowSlot - syncSlot ≤ maxAge)))))

def checkAllFresh (nowSlot maxAge : UInt64) : Query Role 8 Unit :=
  legsTable.allSlotsPred (legFreshQuery nowSlot maxAge) ERR_STALE_LEG

/-- Pure specification of single-leg freshness on account inputs `x`. -/
def legFreshSpec (nowSlot maxAge : UInt64) (x : Query.Inputs Role) (i : Fin legsTable.count) : Bool :=
  let data := (x.acct ROLE_PORTFOLIO).data
  if byteArrayRead data (legsTable.fieldOffNat i.val LEG_ACTIVE_OFF) == 0 then true
  else
    let syncSlot := byteArrayReadU64 data (legsTable.fieldOffNat i.val LEG_SYNC_SLOT_OFF)
    decide (syncSlot ≤ nowSlot ∧ nowSlot - syncSlot ≤ maxAge)

theorem legFreshQuery_bounded (nowSlot maxAge : UInt64) (x : Query.Inputs Role)
    (ht : legsTable.FitsTable x) (i : Fin legsTable.count) :
    (legFreshQuery nowSlot maxAge i).bounded x := by
  refine ⟨legsTable.byte_bounded ht i (by decide), fun act _ => ?_⟩
  simp only [Query.branch]
  cases act == 0 with
  | true => trivial
  | false => exact ⟨legsTable.word_bounded ht i (by decide), fun _ _ => trivial⟩

theorem legFreshQuery_eval (nowSlot maxAge : UInt64) (x : Query.Inputs Role)
    (i : Fin legsTable.count) :
    (legFreshQuery nowSlot maxAge i).eval x = .ok (legFreshSpec nowSlot maxAge x i) := by
  have hAcct : legsTable.acct = ROLE_PORTFOLIO := rfl
  have hAct : (legsTable.fieldOff i.val LEG_ACTIVE_OFF).toNat =
      legsTable.fieldOffNat i.val LEG_ACTIVE_OFF :=
    legsTable.fieldOff_toNat i.isLt (width := 1) (by decide)
  have hSync : (legsTable.fieldOff i.val LEG_SYNC_SLOT_OFF).toNat =
      legsTable.fieldOffNat i.val LEG_SYNC_SLOT_OFF :=
    legsTable.fieldOff_toNat i.isLt (width := 8) (by decide)
  unfold legFreshQuery legFreshSpec SlotTable.byte SlotTable.word
  simp only [Query.bind, Query.byte, Query.branch, Query.pure, Query.word,
    Bind.bind, Except.bind, hAcct, hAct, hSync]
  cases (byteArrayRead (x.acct ROLE_PORTFOLIO).data (legsTable.fieldOffNat i.val LEG_ACTIVE_OFF) == 0) with
  | true => rfl
  | false => rfl

theorem checkAllFresh_bounded (nowSlot maxAge : UInt64) (x : Query.Inputs Role)
    (ht : legsTable.FitsTable x) : (checkAllFresh nowSlot maxAge).bounded x :=
  legsTable.allSlotsPred_bounded _ ERR_STALE_LEG x (legFreshQuery_bounded nowSlot maxAge x ht)

theorem checkAllFresh_eval_ok_iff (nowSlot maxAge : UInt64) (x : Query.Inputs Role) :
    (checkAllFresh nowSlot maxAge).eval x = .ok () ↔
      ∀ i : Fin legsTable.count, legFreshSpec nowSlot maxAge x i = true :=
  legsTable.allSlotsPred_eval_ok_iff _ ERR_STALE_LEG (legFreshSpec nowSlot maxAge x) x
    (legFreshQuery_eval nowSlot maxAge x)

theorem checkAllFresh_eval_err_iff (nowSlot maxAge : UInt64) (x : Query.Inputs Role) :
    (checkAllFresh nowSlot maxAge).eval x = .error ERR_STALE_LEG ↔
      ∃ i : Fin legsTable.count, legFreshSpec nowSlot maxAge x i = false :=
  legsTable.allSlotsPred_eval_err_iff _ ERR_STALE_LEG (legFreshSpec nowSlot maxAge x) x
    (legFreshQuery_eval nowSlot maxAge x)

/-- Find the first active leg whose stored `marketKey` matches `ROLE_MARKET`'s account key. -/
def isMarketLegQuery (i : Fin legsTable.count) : Query Role 8 Bool :=
  Query.bind (legsTable.byte i LEG_ACTIVE_OFF) (fun act =>
    Query.branch (act == 1)
      (legsTable.sameKey i LEG_MARKET_KEY_OFF (.account ROLE_MARKET))
      (Query.pure false))

def findMarketLeg : Query Role 8 (Option (Fin legsTable.count)) :=
  legsTable.findSlot isMarketLegQuery

def isMarketLegSpec (x : Query.Inputs Role) (i : Fin legsTable.count) : Bool :=
  let data := (x.acct ROLE_PORTFOLIO).data
  if byteArrayRead data (legsTable.fieldOffNat i.val LEG_ACTIVE_OFF) == 1 then
    decide (byteArrayReadPubkey data (legsTable.fieldOffNat i.val LEG_MARKET_KEY_OFF) =
      x.key ROLE_MARKET)
  else false

theorem findMarketLeg_bounded (x : Query.Inputs Role) (ht : legsTable.FitsTable x) :
    findMarketLeg.bounded x := by
  apply legsTable.findSlot_bounded _ x
  intro i
  refine ⟨legsTable.byte_bounded ht i (by decide), fun act _ => ?_⟩
  simp only [Query.branch]
  cases act == 1 with
  | false => trivial
  | true => exact legsTable.sameKey_bounded ht i (off := LEG_MARKET_KEY_OFF) (by decide) trivial

theorem isMarketLegQuery_eval (x : Query.Inputs Role) (i : Fin legsTable.count) :
    (isMarketLegQuery i).eval x = .ok (isMarketLegSpec x i) := by
  have hAcct : legsTable.acct = ROLE_PORTFOLIO := rfl
  have hAct : (legsTable.fieldOff i.val LEG_ACTIVE_OFF).toNat =
      legsTable.fieldOffNat i.val LEG_ACTIVE_OFF :=
    legsTable.fieldOff_toNat i.isLt (width := 1) (by decide)
  have hKey : (legsTable.fieldOff i.val LEG_MARKET_KEY_OFF).toNat =
      legsTable.fieldOffNat i.val LEG_MARKET_KEY_OFF :=
    legsTable.fieldOff_toNat i.isLt (width := 32) (by decide)
  unfold isMarketLegQuery isMarketLegSpec SlotTable.byte SlotTable.sameKey SlotTable.key
  simp only [Query.bind, Query.byte, Query.branch, Query.same, Query.pure, Query.Key.get,
    Bind.bind, Except.bind, hAcct, hAct, hKey]
  cases (byteArrayRead (x.acct ROLE_PORTFOLIO).data (legsTable.fieldOffNat i.val LEG_ACTIVE_OFF) == 1) with
  | true => rfl
  | false => rfl

theorem findMarketLeg_eval_some_iff (x : Query.Inputs Role) (k : Fin legsTable.count) :
    findMarketLeg.eval x = .ok (some k) ↔
      isMarketLegSpec x k = true ∧ ∀ j : Fin legsTable.count, j.val < k.val → isMarketLegSpec x j = false :=
  legsTable.findSlot_eval_some_iff _ (isMarketLegSpec x) x k (isMarketLegQuery_eval x)

theorem findMarketLeg_eval_none_iff (x : Query.Inputs Role) :
    findMarketLeg.eval x = .ok none ↔ ∀ i : Fin legsTable.count, isMarketLegSpec x i = false :=
  legsTable.findSlot_eval_none_iff _ (isMarketLegSpec x) x (isMarketLegQuery_eval x)

/-- Find the first empty (`active == 0`) slot for allocating a new leg, or fail with `ERR_PORTFOLIO_FULL`. -/
def isFreeSlotQuery (i : Fin legsTable.count) : Query Role 8 Bool :=
  Query.bind (legsTable.byte i LEG_ACTIVE_OFF) (fun act => Query.pure (act == 0))

def findFreeLeg : Query Role 8 (Fin legsTable.count) :=
  legsTable.findSlotOrFail isFreeSlotQuery ERR_PORTFOLIO_FULL

def isFreeSlotSpec (x : Query.Inputs Role) (i : Fin legsTable.count) : Bool :=
  byteArrayRead (x.acct ROLE_PORTFOLIO).data (legsTable.fieldOffNat i.val LEG_ACTIVE_OFF) == 0

theorem findFreeLeg_bounded (x : Query.Inputs Role) (ht : legsTable.FitsTable x) :
    findFreeLeg.bounded x :=
  legsTable.findSlotOrFail_bounded _ ERR_PORTFOLIO_FULL x
    (fun i => ⟨legsTable.byte_bounded ht i (by decide), fun _ _ => trivial⟩)

theorem isFreeSlotQuery_eval (x : Query.Inputs Role) (i : Fin legsTable.count) :
    (isFreeSlotQuery i).eval x = .ok (isFreeSlotSpec x i) := by
  have hAcct : legsTable.acct = ROLE_PORTFOLIO := rfl
  have hAct : (legsTable.fieldOff i.val LEG_ACTIVE_OFF).toNat =
      legsTable.fieldOffNat i.val LEG_ACTIVE_OFF :=
    legsTable.fieldOff_toNat i.isLt (width := 1) (by decide)
  unfold isFreeSlotQuery isFreeSlotSpec SlotTable.byte
  simp [Query.bind, Query.byte, Query.pure, Bind.bind, Except.bind, hAcct, hAct]

theorem findFreeLeg_eval_ok_iff (x : Query.Inputs Role) (k : Fin legsTable.count) :
    findFreeLeg.eval x = .ok k ↔
      isFreeSlotSpec x k = true ∧ ∀ j : Fin legsTable.count, j.val < k.val → isFreeSlotSpec x j = false :=
  legsTable.findSlotOrFail_eval_ok_iff _ ERR_PORTFOLIO_FULL (isFreeSlotSpec x) x k
    (isFreeSlotQuery_eval x)

theorem findFreeLeg_eval_err_iff (x : Query.Inputs Role) :
    findFreeLeg.eval x = .error ERR_PORTFOLIO_FULL ↔
      ∀ i : Fin legsTable.count, isFreeSlotSpec x i = false :=
  legsTable.findSlotOrFail_eval_err_iff _ ERR_PORTFOLIO_FULL (isFreeSlotSpec x) x
    (isFreeSlotQuery_eval x)

/-- Fold across all 8 legs accumulating `(activeCount, totalMargin)`. Inactive legs are ignored. -/
def accumLegStep (i : Fin legsTable.count) (acc : UInt64 × UInt64) : Query Role 8 (UInt64 × UInt64) :=
  Query.bind (legsTable.byte i LEG_ACTIVE_OFF) (fun act =>
    Query.branch (act == 1)
      (Query.bind (legsTable.word i LEG_MARGIN_OFF) (fun m =>
        Query.pure (acc.1 + 1, acc.2 + m)))
      (Query.pure acc))

def portfolioTotals : Query Role 8 (UInt64 × UInt64) :=
  legsTable.foldSlots (0, 0) accumLegStep

def accumLegSpec (x : Query.Inputs Role) (i : Fin legsTable.count) (acc : UInt64 × UInt64) :
    UInt64 × UInt64 :=
  let data := (x.acct ROLE_PORTFOLIO).data
  if byteArrayRead data (legsTable.fieldOffNat i.val LEG_ACTIVE_OFF) == 1 then
    (acc.1 + 1, acc.2 + byteArrayReadU64 data (legsTable.fieldOffNat i.val LEG_MARGIN_OFF))
  else acc

theorem portfolioTotals_bounded (x : Query.Inputs Role) (ht : legsTable.FitsTable x) :
    portfolioTotals.bounded x := by
  apply legsTable.foldSlots_bounded (0, 0) _ x
  intro i _
  refine ⟨legsTable.byte_bounded ht i (by decide), fun act _ => ?_⟩
  simp only [Query.branch]
  cases act == 1 with
  | false => trivial
  | true => exact ⟨legsTable.word_bounded ht i (by decide), fun _ _ => trivial⟩

theorem accumLegStep_eval (x : Query.Inputs Role) (i : Fin legsTable.count) (acc : UInt64 × UInt64) :
    (accumLegStep i acc).eval x = .ok (accumLegSpec x i acc) := by
  have hAcct : legsTable.acct = ROLE_PORTFOLIO := rfl
  have hAct : (legsTable.fieldOff i.val LEG_ACTIVE_OFF).toNat =
      legsTable.fieldOffNat i.val LEG_ACTIVE_OFF :=
    legsTable.fieldOff_toNat i.isLt (width := 1) (by decide)
  have hMgn : (legsTable.fieldOff i.val LEG_MARGIN_OFF).toNat =
      legsTable.fieldOffNat i.val LEG_MARGIN_OFF :=
    legsTable.fieldOff_toNat i.isLt (width := 8) (by decide)
  unfold accumLegStep accumLegSpec SlotTable.byte SlotTable.word
  simp only [Query.bind, Query.byte, Query.branch, Query.word, Query.pure,
    Bind.bind, Except.bind, hAcct, hAct, hMgn]
  cases (byteArrayRead (x.acct ROLE_PORTFOLIO).data (legsTable.fieldOffNat i.val LEG_ACTIVE_OFF) == 1) with
  | true => rfl
  | false => rfl

theorem portfolioTotals_eval (x : Query.Inputs Role) :
    portfolioTotals.eval x =
      .ok ((List.finRange legsTable.count).foldl (fun a i => accumLegSpec x i a) (0, 0)) :=
  legsTable.foldSlots_eval_pure (0, 0) accumLegStep (accumLegSpec x) x (accumLegStep_eval x)

theorem portfolioTotals_valid {x : Query.Inputs Role} {c : Query.Cursor Role} {s : SvmState}
    (hDec : Query.Decodes 8 x c s) (ht : legsTable.FitsTable x) :
    portfolioTotals.run c s =
      .ok ((List.finRange legsTable.count).foldl (fun a i => accumLegSpec x i a) (0, 0)) s := by
  rw [portfolioTotals.valid hDec (portfolioTotals_bounded x ht), portfolioTotals_eval]
  rfl

/-! ### 3. Bounded Write Combinators (`writeSlot`, `writeSlotBytes`, `mapSlotsWhen`) & Framing -/

def allocLegFields (margin syncSlot pnl : UInt64) : List (Nat × UInt64) :=
  [(LEG_MARGIN_OFF, margin), (LEG_SYNC_SLOT_OFF, syncSlot), (LEG_PNL_OFF, pnl)]

theorem allocLegFields_fit (margin syncSlot pnl : UInt64) :
    SlotFieldsFit legsTable.stride (allocLegFields margin syncSlot pnl) := by
  intro f hf
  simp only [allocLegFields, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · dsimp only
    decide
  · dsimp only
    decide
  · dsimp only
    decide

def allocLegWords (idx : Fin legsTable.count) (margin syncSlot pnl : UInt64) : LeanSVM.Writes :=
  legsTable.writeSlot idx (allocLegFields margin syncSlot pnl)

def allocLegFlag (idx : Fin legsTable.count) (active : UInt8) : ByteWrites :=
  legsTable.writeSlotBytes idx [(LEG_ACTIVE_OFF, active)]

theorem allocLegWords_fits (idx : Fin legsTable.count) (margin syncSlot pnl : UInt64) :
    Contract.Fits PORTFOLIO_SIZE (allocLegWords idx margin syncSlot pnl).words :=
  legsTable.writeSlot_fits (by decide) idx (allocLegFields_fit margin syncSlot pnl)

theorem allocLegWords_preserves_other_leg {p : Ptr} {st : SvmState}
    (hNoWrap : p.toNat + PORTFOLIO_SIZE ≤ 2 ^ 64) {i j : Fin legsTable.count} (hne : j ≠ i)
    (margin syncSlot pnl : UInt64) {off : Nat} (hoff : off + 8 ≤ LEG_STRIDE) :
    (Contract.writeWords p st (allocLegWords i margin syncSlot pnl).words).readU64
        (p + legsTable.fieldOff j.val off) =
      st.readU64 (p + legsTable.fieldOff j.val off) :=
  legsTable.writeSlot_readU64_other_slot hNoWrap hne (allocLegFields_fit margin syncSlot pnl) hoff

theorem allocLegWords_preserves_header {p : Ptr} {st : SvmState}
    (hNoWrap : p.toNat + PORTFOLIO_SIZE ≤ 2 ^ 64) (i : Fin legsTable.count)
    (margin syncSlot pnl : UInt64) {off : Nat} (hoff : off < PORTFOLIO_HDR_SIZE) :
    (Contract.writeWords p st (allocLegWords i margin syncSlot pnl).words).mem
        (p + UInt64.ofNat off) =
      st.mem (p + UInt64.ofNat off) :=
  legsTable.writeSlot_frame_header hNoWrap i (allocLegFields_fit margin syncSlot pnl) hoff

theorem allocLegFlag_fits (idx : Fin legsTable.count) (active : UInt8) :
    ByteWrites.Fits PORTFOLIO_SIZE (allocLegFlag idx active).bytes :=
  legsTable.writeSlotBytes_fits (by decide) idx (by
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    subst hf
    dsimp only
    decide)

theorem allocLegFlag_preserves_other_leg {p : Ptr} {st : SvmState}
    (hNoWrap : p.toNat + PORTFOLIO_SIZE ≤ 2 ^ 64) {i j : Fin legsTable.count} (hne : j ≠ i)
    (active : UInt8) {off : Nat} (hoff : off < LEG_STRIDE) :
    (writeBytes p st (allocLegFlag i active).bytes).mem (p + legsTable.fieldOff j.val off) =
      st.mem (p + legsTable.fieldOff j.val off) :=
  legsTable.writeSlotBytes_frame_other_slot hNoWrap hne (by
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    subst hf
    dsimp only
    decide) hoff

/-- Per-leg conditional settle: update `lastSyncSlot` and `pnl` on every active leg. -/
def settleActiveLegs (isActive : Fin legsTable.count → Bool)
    (syncSlot : UInt64) (newPnl : Fin legsTable.count → UInt64) : LeanSVM.Writes :=
  legsTable.mapSlotsWhen isActive (fun i => [(LEG_SYNC_SLOT_OFF, syncSlot), (LEG_PNL_OFF, newPnl i)])

private theorem settleFields_fit (syncSlot pnl : UInt64) :
    SlotFieldsFit legsTable.stride [(LEG_SYNC_SLOT_OFF, syncSlot), (LEG_PNL_OFF, pnl)] := by
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · dsimp only
    decide
  · dsimp only
    decide

theorem settleActiveLegs_fits (isActive : Fin legsTable.count → Bool)
    (syncSlot : UInt64) (newPnl : Fin legsTable.count → UInt64) :
    Contract.Fits PORTFOLIO_SIZE (settleActiveLegs isActive syncSlot newPnl).words :=
  legsTable.mapSlotsWhen_fits (by decide) (fun i _ => settleFields_fit syncSlot (newPnl i))

theorem settleActiveLegs_preserves_inactive {p : Ptr} {st : SvmState}
    (hNoWrap : p.toNat + PORTFOLIO_SIZE ≤ 2 ^ 64) (isActive : Fin legsTable.count → Bool)
    (syncSlot : UInt64) (newPnl : Fin legsTable.count → UInt64)
    {j : Fin legsTable.count} (hOff : isActive j = false) {off : Nat} (hoff : off < LEG_STRIDE) :
    (Contract.writeWords p st (settleActiveLegs isActive syncSlot newPnl).words).mem
        (p + legsTable.fieldOff j.val off) =
      st.mem (p + legsTable.fieldOff j.val off) :=
  legsTable.mapSlotsWhen_frame_inactive hNoWrap (fun i _ => settleFields_fit syncSlot (newPnl i))
    hOff hoff

theorem settleActiveLegs_preserves_outside_table {p a : Ptr} {st : SvmState}
    (hNoWrap : p.toNat + PORTFOLIO_SIZE ≤ 2 ^ 64) (isActive : Fin legsTable.count → Bool)
    (syncSlot : UInt64) (newPnl : Fin legsTable.count → UInt64)
    (hOut : a.toNat < p.toNat + PORTFOLIO_HDR_SIZE ∨ p.toNat + PORTFOLIO_SIZE ≤ a.toNat) :
    (Contract.writeWords p st (settleActiveLegs isActive syncSlot newPnl).words).mem a = st.mem a :=
  legsTable.mapSlotsWhen_frame_outside_table hNoWrap
    (fun i _ => settleFields_fit syncSlot (newPnl i)) hOut

/-! ### 4. Concrete Non-Vacuous 8-Leg Portfolio Witnesses -/

def mkKey (v : UInt64) : Pubkey := ⟨v, v + 1, v + 2, v + 3⟩
def keyPortfolio : Pubkey := mkKey 0x10
def keyMarketA : Pubkey := mkKey 0xA1
def keyMarketB : Pubkey := mkKey 0xB2
def keyMarketC : Pubkey := mkKey 0xC3
def keyProg : Pubkey := mkKey 0x99

/-- Helper to construct patch entries for leg `i`. -/
def legPatches (i : Nat) (active : UInt8) (margin syncSlot pnl : UInt64) (mkt : Pubkey) :
    List (Nat × List UInt8) :=
  [ (legsTable.fieldOffNat i LEG_ACTIVE_OFF, [active])
  , (legsTable.fieldOffNat i LEG_MARGIN_OFF, u64ToLeBytes margin)
  , (legsTable.fieldOffNat i LEG_SYNC_SLOT_OFF, u64ToLeBytes syncSlot)
  , (legsTable.fieldOffNat i LEG_PNL_OFF, u64ToLeBytes pnl)
  , (legsTable.fieldOffNat i LEG_MARKET_KEY_OFF, pubkeyToBytes mkt) ]

/-- Concrete 8-leg portfolio patches: active legs at slots 0 (`mktA`), 1 (`mktA`), 3 (`mktB`)
    plus an inactive slot 4 holding stale garbage margin `999` that folds must ignore. -/
def sampleFields : List (Nat × List UInt8) :=
  [ (0, u64ToLeBytes PORTFOLIO_MAGIC) ]
  ++ legPatches 0 1 100 995 10 keyMarketA
  ++ legPatches 1 1 250 998 20 keyMarketA
  ++ legPatches 3 1 400 992 30 keyMarketB
  ++ legPatches 4 0 999 100 55 keyMarketC

def samplePortfolioData : ByteArray :=
  patchFieldList PORTFOLIO_SIZE sampleFields

def fullFields : List (Nat × List UInt8) :=
  (List.finRange 8).flatMap (fun i => [(legsTable.fieldOffNat i.val LEG_ACTIVE_OFF, [1])])

def fullPortfolioData : ByteArray :=
  patchFieldList PORTFOLIO_SIZE fullFields

def mkInputs (portfolioData : ByteArray) (targetMkt : Pubkey) : Query.Inputs Role where
  key i := match i.val with | 0 => keyPortfolio | _ => targetMkt
  acct i := match i.val with
    | 0 => { key := keyPortfolio, lamports := 1000000, data := portfolioData, owner := keyProg }
    | _ => { key := targetMkt, lamports := 1000000, data := mkZeroBytes 64, owner := keyProg }
  writable i := i.val == 0
  signer _ := false
  ix := mkZeroBytes 8
  pid := keyProg

theorem samplePortfolioData_fits (targetMkt : Pubkey) :
    legsTable.FitsTable (mkInputs samplePortfolioData targetMkt) := by
  have hAcct : legsTable.acct = ROLE_PORTFOLIO := rfl
  simp [SlotTable.FitsTable, hAcct, mkInputs, samplePortfolioData,
    legsTable_totalSize, PORTFOLIO_SIZE]

/-- Witness 1a (positive): all active legs fresh at `nowSlot = 1000`, `maxAge = 10`. -/
theorem witness_fresh_ok :
    (checkAllFresh 1000 10).eval (mkInputs samplePortfolioData keyMarketB) = .ok () := by
  rw [checkAllFresh_eval_ok_iff]
  simp only [legFreshSpec, mkInputs, samplePortfolioData, byteArrayReadU64,
    byteArrayRead_patchFieldList]
  decide +kernel

/-- Witness 1b (negative): tightening `maxAge = 5` rejects stale slot 3 (`age = 8 > 5`). -/
theorem witness_fresh_stale_rejects :
    (checkAllFresh 1000 5).eval (mkInputs samplePortfolioData keyMarketB) = .error ERR_STALE_LEG := by
  rw [checkAllFresh_eval_err_iff]
  refine ⟨⟨3, by decide⟩, ?_⟩
  simp only [legFreshSpec, mkInputs, samplePortfolioData, byteArrayReadU64,
    byteArrayRead_patchFieldList]
  decide +kernel

/-- Witness 2a: `findMarketLeg` locates active slot 3 matching `keyMarketB`. -/
theorem witness_findMarket_hit :
    findMarketLeg.eval (mkInputs samplePortfolioData keyMarketB) = .ok (some ⟨3, by decide⟩) := by
  rw [findMarketLeg_eval_some_iff]
  simp only [isMarketLegSpec, mkInputs, samplePortfolioData, byteArrayReadPubkey, byteArrayReadU64,
    byteArrayRead_patchFieldList]
  decide +kernel

/-- Witness 2b: `findMarketLeg` returns `none` for absent `keyMarketC` (slot 4 is inactive). -/
theorem witness_findMarket_miss :
    findMarketLeg.eval (mkInputs samplePortfolioData keyMarketC) = .ok none := by
  rw [findMarketLeg_eval_none_iff]
  simp only [isMarketLegSpec, mkInputs, samplePortfolioData, byteArrayReadPubkey, byteArrayReadU64,
    byteArrayRead_patchFieldList]
  decide +kernel

/-- Witness 2c: `findFreeLeg` returns slot 2 (first empty slot after occupied slots 0 and 1). -/
theorem witness_findFree_slot2 :
    findFreeLeg.eval (mkInputs samplePortfolioData keyMarketB) = .ok ⟨2, by decide⟩ := by
  rw [findFreeLeg_eval_ok_iff]
  simp only [isFreeSlotSpec, mkInputs, samplePortfolioData, byteArrayRead_patchFieldList]
  decide +kernel

/-- Witness 2d (negative): when all 8 slots are active, `findFreeLeg` rejects with `ERR_PORTFOLIO_FULL`. -/
theorem witness_findFree_full_rejects :
    findFreeLeg.eval (mkInputs fullPortfolioData keyMarketB) = .error ERR_PORTFOLIO_FULL := by
  rw [findFreeLeg_eval_err_iff]
  simp only [isFreeSlotSpec, mkInputs, fullPortfolioData, byteArrayRead_patchFieldList]
  decide +kernel

/-- Witness 3: `foldSlots` totals 3 active legs with margin `100 + 250 + 400 = 750`, ignoring
    inactive slot 4's leftover `999` margin. -/
theorem witness_portfolioTotals :
    portfolioTotals.eval (mkInputs samplePortfolioData keyMarketB) = .ok (3, 750) := by
  rw [portfolioTotals_eval]
  apply congrArg Except.ok
  simp only [accumLegSpec, mkInputs, samplePortfolioData, byteArrayReadU64,
    byteArrayRead_patchFieldList]
  decide +kernel

/-- Concrete memory execution witnesses with real stored active flags (`allocLegFlag` /
    `freeLegFlag`) and settlement driven directly from stored flags read out of memory. -/
def testBase : Ptr := 0x400000000

def freeLegWords (idx : Fin legsTable.count) : LeanSVM.Writes :=
  allocLegWords idx 0 0 0

def freeLegFlag (idx : Fin legsTable.count) : ByteWrites :=
  allocLegFlag idx 0

/-- Initial state with header magic, active legs `{0, 1, 3}` flagged `1` in memory, and
    inactive leg `5` flagged `0` holding leftover `pnl = 777`. -/
def initTestState : SvmState :=
  let s0 := SvmState.empty.writeU64 testBase PORTFOLIO_MAGIC
  let s1 := writeBytes testBase s0
    ((allocLegFlag ⟨0, by decide⟩ 1).bytes ++ (allocLegFlag ⟨1, by decide⟩ 1).bytes ++
      (allocLegFlag ⟨3, by decide⟩ 1).bytes)
  let s2 := s1.writeU64 (testBase + legsTable.fieldOff 0 LEG_MARGIN_OFF) 100
  let s3 := s2.writeU64 (testBase + legsTable.fieldOff 1 LEG_MARGIN_OFF) 250
  s3.writeU64 (testBase + legsTable.fieldOff 5 LEG_PNL_OFF) 777

/-- Read each slot's stored active flag directly from account memory `st`. -/
def readActiveFlag (st : SvmState) (base : Ptr) (i : Fin legsTable.count) : Bool :=
  st.mem (base + legsTable.fieldOff i.val LEG_ACTIVE_OFF) == 1

/-- Witness 4: allocating slot 2 sets stored active byte `0 -> 1` and writes margin/slot/pnl
    while preserving slot 0's flag & margin, slot 5's flag & pnl, and header magic, then
    freeing slot 2 clears stored active byte `1 -> 0` and zeroes fields while preserving slot 0. -/
theorem witness_alloc_and_free_slot2_exec :
    let idx2 : Fin legsTable.count := ⟨2, by decide⟩
    let stAllocW := Contract.writeWords testBase initTestState (allocLegWords idx2 500 1000 42).words
    let stAlloc := writeBytes testBase stAllocW (allocLegFlag idx2 1).bytes
    let stFreeW := Contract.writeWords testBase stAlloc (freeLegWords idx2).words
    let stFree := writeBytes testBase stFreeW (freeLegFlag idx2).bytes
    readActiveFlag initTestState testBase idx2 = false ∧
    readActiveFlag stAlloc testBase idx2 = true ∧
    stAlloc.readU64 (testBase + legsTable.fieldOff 2 LEG_MARGIN_OFF) = 500 ∧
    stAlloc.readU64 (testBase + legsTable.fieldOff 2 LEG_SYNC_SLOT_OFF) = 1000 ∧
    stAlloc.readU64 (testBase + legsTable.fieldOff 2 LEG_PNL_OFF) = 42 ∧
    readActiveFlag stAlloc testBase ⟨0, by decide⟩ = true ∧
    stAlloc.readU64 (testBase + legsTable.fieldOff 0 LEG_MARGIN_OFF) = 100 ∧
    readActiveFlag stAlloc testBase ⟨5, by decide⟩ = false ∧
    stAlloc.readU64 testBase = PORTFOLIO_MAGIC ∧
    readActiveFlag stFree testBase idx2 = false ∧
    stFree.readU64 (testBase + legsTable.fieldOff 2 LEG_MARGIN_OFF) = 0 ∧
    readActiveFlag stFree testBase ⟨0, by decide⟩ = true ∧
    stFree.readU64 (testBase + legsTable.fieldOff 0 LEG_MARGIN_OFF) = 100 ∧
    stFree.readU64 testBase = PORTFOLIO_MAGIC := by
  decide +kernel

def newPnl3 (i : Fin legsTable.count) : UInt64 :=
  UInt64.ofNat ((i.val + 1) * 111)

/-- Witness 5: per-leg settlement driven directly from `readActiveFlag initTestState testBase`
    (stored active bytes in account memory) settles active legs `{0, 1, 3}` while preserving
    inactive leg `5` (`pnl = 777`) and header magic. -/
theorem witness_settle_from_stored_flags_exec :
    let st := Contract.writeWords testBase initTestState
      (settleActiveLegs (readActiveFlag initTestState testBase) 1050 newPnl3).words
    st.readU64 (testBase + legsTable.fieldOff 0 LEG_SYNC_SLOT_OFF) = 1050 ∧
    st.readU64 (testBase + legsTable.fieldOff 0 LEG_PNL_OFF) = 111 ∧
    st.readU64 (testBase + legsTable.fieldOff 1 LEG_SYNC_SLOT_OFF) = 1050 ∧
    st.readU64 (testBase + legsTable.fieldOff 1 LEG_PNL_OFF) = 222 ∧
    st.readU64 (testBase + legsTable.fieldOff 3 LEG_SYNC_SLOT_OFF) = 1050 ∧
    st.readU64 (testBase + legsTable.fieldOff 3 LEG_PNL_OFF) = 444 ∧
    st.readU64 (testBase + legsTable.fieldOff 5 LEG_PNL_OFF) = 777 ∧
    st.readU64 testBase = PORTFOLIO_MAGIC := by
  decide +kernel

/-! ### Checked sums and threshold queries -/

/-- Omit inactive legs, including the nonzero margin in sample leg 4. -/
def activeMargin (i : Fin legsTable.count) : Query Role 8 UInt64 :=
  Query.bind (legsTable.byte i LEG_ACTIVE_OFF) fun active =>
    Query.branch (active == 1) (legsTable.word i LEG_MARGIN_OFF) (Query.pure 0)

theorem activeMargin_bounded {x : Query.Inputs Role} (ht : legsTable.FitsTable x)
    (i : Fin legsTable.count) : (activeMargin i).bounded x := by
  refine ⟨legsTable.byte_bounded ht i (by decide), fun act _ => ?_⟩
  simp only [Query.branch]
  cases act == 1 with
  | true => exact legsTable.word_bounded ht i (by decide)
  | false => trivial

theorem activeMargin_eval (x : Query.Inputs Role) (i : Fin legsTable.count) :
    (activeMargin i).eval x = .ok (accumLegSpec x i (0, 0)).2 := by
  have ha : legsTable.acct = ROLE_PORTFOLIO := rfl
  have hf := legsTable.fieldOff_toNat (off := LEG_ACTIVE_OFF) (width := 1) i.isLt (by decide)
  have hm := legsTable.fieldOff_toNat (off := LEG_MARGIN_OFF) (width := 8) i.isLt (by decide)
  simp only [activeMargin, accumLegSpec, SlotTable.byte, SlotTable.word, Query.bind,
    Query.branch, Query.pure, Query.byte, Query.word, Bind.bind, Except.bind, ha, hf, hm]
  cases (byteArrayRead (x.acct ROLE_PORTFOLIO).data (legsTable.fieldOffNat i.val LEG_ACTIVE_OFF) == 1)
  · rfl
  · simp

theorem witness_active_margin_sum :
    (legsTable.sum activeMargin).eval (mkInputs samplePortfolioData keyMarketB) = .ok 750 ∧
    (legsTable.sumAtLeast 750 activeMargin).eval (mkInputs samplePortfolioData keyMarketB) = .ok true ∧
    (legsTable.sumAtLeast 751 activeMargin).eval (mkInputs samplePortfolioData keyMarketB) = .ok false := by
  let x := mkInputs samplePortfolioData keyMarketB
  let v := fun i => (accumLegSpec x i (0, 0)).2
  have h : ((List.finRange legsTable.count).map fun i => (v i).toNat).sum = 750 := by
    simp only [v, x, accumLegSpec, mkInputs, samplePortfolioData, byteArrayReadU64,
      byteArrayRead_patchFieldList]
    decide +kernel
  rw [legsTable.sum_eval _ v (activeMargin_eval x), legsTable.sumAtLeast_eval _ 750 v
    (activeMargin_eval x), legsTable.sumAtLeast_eval _ 751 v (activeMargin_eval x)]
  simp only [h]
  exact ⟨rfl, rfl, rfl⟩

section

private def pair : SlotTable Role := SlotTable.mk' ROLE_PORTFOLIO 0 8 2
private def values (a b : UInt64) (i : Fin pair.count) : Query Role 8 UInt64 :=
  Query.pure (if i.val == 0 then a else b)

variable (x : Query.Inputs Role)

example : (pair.sum (values 10 20)).eval x = .ok 30 := rfl
example : (pair.sumAtLeast 30 (values 10 20)).eval x = .ok true := rfl
example : (pair.sumAtLeast 31 (values 10 20)).eval x = .ok false := rfl
example : (pair.sumAtLeast 0 (values 0 0)).eval x = .ok true := rfl

example : (pair.sum (values 0xfffffffffffffffe 1)).eval x = .ok 0xffffffffffffffff := rfl
example : (pair.sum (values 0xffffffffffffffff 1)).eval x = .error Err.arithmeticOverflow := rfl
example : (pair.sumAtLeast 0xffffffffffffffff (values 0xffffffffffffffff 1)).eval x =
    .ok true := rfl
example : (legsTable.sumAtLeast 0xffffffffffffffff (l := 8)
    (fun _ => Query.pure 0xffffffffffffffff)).eval x = .ok true := rfl

private def badLast (i : Fin pair.count) : Query Role 8 UInt64 :=
  if i.val == 0 then Query.pure 1 else queryFail 119

example : (pair.sum badLast).eval x = .error 119 := rfl
example : (pair.sumAtLeast 1 badLast).eval x = .error 119 := rfl

private def emptyTable : SlotTable Role := SlotTable.mk' ROLE_PORTFOLIO 0 8 0

example : (emptyTable.sum (l := 8) fun _ => queryFail 119).eval x = .ok 0 := rfl
example : (emptyTable.sumAtLeast 0 (l := 8) fun _ => queryFail 119).eval x = .ok true := rfl
example : (emptyTable.sumAtLeast 1 (l := 8) fun _ => queryFail 119).eval x = .ok false := rfl

end

/-! ### 5. Real Zero-Allocation `compileEntrypoint` Regression (All 5 Portfolio Ops) -/

@[inline] def roleSlot2 (a0 a1 : AccountView) (i : Role) : AccountView :=
  match i.val with
  | 0 => a0
  | _ => a1

def totalMarginStep (i : Fin legsTable.count) (acc : UInt64) : Query Role 8 UInt64 :=
  Query.bind (legsTable.byte i LEG_ACTIVE_OFF) (fun act =>
    Query.branch (act == 1)
      (Query.bind (legsTable.word i LEG_MARGIN_OFF) (fun m => Query.pure (acc + m)))
      (Query.pure acc))

def totalActiveMargin : Query Role 8 UInt64 :=
  legsTable.foldSlots 0 totalMarginStep

def findMarketLegIdx : Query Role 8 UInt64 :=
  legsTable.findSlotIdx isMarketLegQuery

def findFreeLegIdx : Query Role 8 UInt64 :=
  legsTable.findSlotIdxOrFail isFreeSlotQuery ERR_PORTFOLIO_FULL

/-- Declarative 8-leg portfolio body covering all 5 loop ops (`allSlotsPred`, `findSlotIdx`,
    `findSlotIdxOrFail` + `writeSlotAt`/`writeSlotBytesAt`, `foldSlots`, `mapSlotsWhen`). -/
def portfolioOpsSpec (portfolio market : AccountView) (ix : ByteSlice) (pid : Ptr) : SolanaM Unit := do
  let cur : Query.Cursor Role := ⟨roleSlot2 portfolio market, ix, pid⟩
  let dp := AccountView.dataPtr portfolio
  let op ← loadU8 ix.ptr 0
  let arg ← loadU64 ix.ptr 8
  if op == 0 then
    (checkAllFresh arg 10).run cur
  else if op == 1 then
    let idx ← findMarketLegIdx.run cur
    storeU64 dp 8 idx
  else if op == 2 then
    let idx ← findFreeLegIdx.run cur
    (legsTable.writeSlotBytesAt idx [(LEG_ACTIVE_OFF, 1)]).emit dp
      ((legsTable.writeSlotAt idx (allocLegFields arg 1000 0)).emit dp (Pure.pure ()))
  else if op == 3 then
    let tot ← totalActiveMargin.run cur
    storeU64 dp 16 tot
  else
    let f0 ← (legsTable.byte (l := 8) ⟨0, by decide⟩ LEG_ACTIVE_OFF).run cur
    let f1 ← (legsTable.byte (l := 8) ⟨1, by decide⟩ LEG_ACTIVE_OFF).run cur
    let f2 ← (legsTable.byte (l := 8) ⟨2, by decide⟩ LEG_ACTIVE_OFF).run cur
    let f3 ← (legsTable.byte (l := 8) ⟨3, by decide⟩ LEG_ACTIVE_OFF).run cur
    let f4 ← (legsTable.byte (l := 8) ⟨4, by decide⟩ LEG_ACTIVE_OFF).run cur
    let f5 ← (legsTable.byte (l := 8) ⟨5, by decide⟩ LEG_ACTIVE_OFF).run cur
    let f6 ← (legsTable.byte (l := 8) ⟨6, by decide⟩ LEG_ACTIVE_OFF).run cur
    let f7 ← (legsTable.byte (l := 8) ⟨7, by decide⟩ LEG_ACTIVE_OFF).run cur
    let mask : Fin legsTable.count → Bool := fun i =>
      match i.val with
      | 0 => f0 == 1
      | 1 => f1 == 1
      | 2 => f2 == 1
      | 3 => f3 == 1
      | 4 => f4 == 1
      | 5 => f5 == 1
      | 6 => f6 == 1
      | _ => f7 == 1
    (settleActiveLegs mask arg (fun i => UInt64.ofNat (i.val + 1))).emit dp (Pure.pure ())

/-- Real sBPF entrypoint behind `Input.parseStrict2`, unrolled at compile time via `unroll_loop`
    and anchored to `portfolioOpsSpec` by kernel `rfl`. -/
def portfolioDemoEntry (input : Ptr) : SolanaM Unit := do
  let (portfolio, market, ix, pid) ← Input.parseStrict2 input 0x7000
  unroll_loop [portfolioOpsSpec, roleSlot2, legsTable, checkAllFresh, legFreshQuery,
    findMarketLegIdx, isMarketLegQuery, findFreeLegIdx, isFreeSlotQuery,
    totalActiveMargin, totalMarginStep, allocLegFields, settleActiveLegs,
    ROLE_PORTFOLIO, ROLE_MARKET, PORTFOLIO_HDR_SIZE, LEG_STRIDE, LEG_COUNT,
    LEG_ACTIVE_OFF, LEG_MARGIN_OFF, LEG_SYNC_SLOT_OFF, LEG_PNL_OFF, LEG_MARKET_KEY_OFF,
    ERR_STALE_LEG, ERR_PORTFOLIO_FULL]
    (portfolioOpsSpec portfolio market ix pid)

theorem portfolioDemoEntry_eq_spec (input : Ptr) :
    portfolioDemoEntry input =
      (Input.parseStrict2 input 0x7000 >>= fun r =>
        portfolioOpsSpec r.1 r.2.1 r.2.2.1 r.2.2.2) := rfl

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  match LeanSVM.Compiler.compileEntrypoint env ``portfolioDemoEntry with
  | .error msg => throwError "compileEntrypoint failed on portfolioDemoEntry: {msg}"
  | .ok res =>
    if res.heapBytes != 0 then
      throwError "expected 0 heapBytes, got {res.heapBytes}"
    if res.elfSize == 0 then
      throwError "expected non-empty ELF"
    logInfo m!"[compileEntrypoint PASSED] portfolioDemoEntry: {res.insnCount} insns, \
      {res.elfSize}B ELF, heapBytes={res.heapBytes}, stackBytes={res.stackBytes}"

end LeanSVM.Verify.DslLoopTest

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslLoop."
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslLoopTest."
