import LeanSVM.Verify.DslCpiMintBurn
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Compiler.CertifyDriver
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslCpiMintBurnTest

Regression, theorem-witness, `#guard`, and strict compiler certification suite for
`LeanSVM.Verify.DslCpiMintBurn`:
1. **Conditional skip-CPI (`whenCalleeSpec`, `skipIfZero`, `toCpiEffectWhenNonZero`):**
   - `mintIncentiveHandler` (`SplMintToCall.toCpiEffectWhenNonZero`) and `burnRewardHandler`
     (`SplBurnCall.toCpiEffectWhenNonZero`) both skip the CPI when `amount == 0` with `post = mid`
     and `post.cpiTrace = []` (zero CPI trace!).
2. **SPL `MintTo` & `Burn` `Contract` soundness, readback, and framing:**
   - Supply & balance deltas (`splMintToContract_amounts`, `splBurnContract_amounts`),
     1-line `nonFootprint_unchanged`, and `protects_effect` for both handlers.
3. **Executable `#guard` checks & concrete `Contract.apply` / skip-CPI witnesses.**
4. **Live `compileEntrypointCertifiedStrict` 0-heap gate** on both `mintIncentiveEntry` and
   `burnRewardEntry`, plus `Hygiene.auditNamespace`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslCpiMintBurnTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslCpiEffect LeanSVM.Verify.DslCpiMintBurn LeanSVM.Verify.DslGenericEntry
open LeanSVM.Verify.DslEvent

/-! ### 1. Declarative `MintTo` (Skip-When-Zero) & `Burn` (Skip-When-Zero) Handlers -/

abbrev Slot6 := Fin 6
private abbrev sCfg   : Slot6 := ⟨0, by decide⟩
private abbrev sUser  : Slot6 := ⟨1, by decide⟩
private abbrev sMint  : Slot6 := ⟨2, by decide⟩
private abbrev sTok   : Slot6 := ⟨3, by decide⟩
private abbrev sAuth  : Slot6 := ⟨4, by decide⟩
private abbrev sProg  : Slot6 := ⟨5, by decide⟩

private def localSpecs : List (Slot6 × AccountSpec Slot6) :=
  [ (sCfg,  { writable := true, owner := .program, minSize := 16 })
  , (sUser, { writable := true, owner := .program, minSize := 16 }) ]

private def mintBurnRead : Query Slot6 8 (UInt64 × UInt64 × UInt64) := do
  let c0 ← Query.word sCfg 0
  let u0 ← Query.word sUser 0
  let amt ← Query.arg 0
  return (c0, u0, amt)

/-- PDA-signed SPL `MintTo` descriptor matching `Incentives` Op 3. -/
def incentiveMintCall : SplMintToCall Slot6 (UInt64 × UInt64 × UInt64) UInt64 where
  tokProg  := sProg
  mint     := sMint
  dest     := sTok
  auth     := sAuth
  tag      := 0x4D494E54
  seedAcct := sCfg
  bump     := fun _ => 255
  amount   := fun _ amt => amt

/-- Authority-signed SPL `Burn` descriptor matching `Reward` Op 3. -/
def rewardBurnCall : SplBurnCall Slot6 (UInt64 × UInt64 × UInt64) UInt64 where
  tokProg := sProg
  account := sTok
  mint    := sMint
  auth    := sAuth
  amount  := fun _ amt => amt

/-- Handler that updates local accounting and conditionally executes SPL `MintTo` when `amt ≠ 0`. -/
def mintIncentiveHandler :
    VerifiedCpiEffectHandler Slot6 8 (UInt64 × UInt64 × UInt64) UInt64 where
  first := sCfg
  second := sUser
  specs := localSpecs
  distinct := [(sCfg, sUser)]
  read := mintBurnRead
  compute := fun a _ => Scalar.pure a.2.2
  fields₁ := fun a _ amt => Writes.put 0 (a.1 + amt) Writes.nil
  fields₂ := fun a _ amt => Writes.put 0 (a.2.1 + amt) Writes.nil
  effect := incentiveMintCall.toCpiEffectWhenNonZero

/-- Handler that updates local accounting and conditionally executes SPL `Burn` when `amt ≠ 0`. -/
def burnRewardHandler :
    VerifiedCpiEffectHandler Slot6 8 (UInt64 × UInt64 × UInt64) UInt64 where
  first := sCfg
  second := sUser
  specs := localSpecs
  distinct := [(sCfg, sUser)]
  read := mintBurnRead
  compute := fun a _ => Scalar.pure a.2.2
  fields₁ := fun a _ amt => Writes.put 0 (a.1 - amt) Writes.nil
  fields₂ := fun a _ amt => Writes.put 0 (a.2.1 - amt) Writes.nil
  effect := rewardBurnCall.toCpiEffectWhenNonZero

def mintIncentiveEntry (input : Ptr) : SolanaM Unit :=
  unroll_entry
    [incentiveMintCall, SplMintToCall.toCpiEffectWhenNonZero, SplMintToCall.toCalleePostSpec,
     SplMintToCall.run, whenCalleeSpec, CpiEffect.toAfter, requirePubkeyEq,
     sCfg, sUser, sMint, sTok, sAuth, sProg]
    (mintIncentiveHandler.entry noClock Err.invalidAccountData input)

def burnRewardEntry (input : Ptr) : SolanaM Unit :=
  unroll_entry
    [rewardBurnCall, SplBurnCall.toCpiEffectWhenNonZero, SplBurnCall.toCalleePostSpec,
     SplBurnCall.run, whenCalleeSpec, CpiEffect.toAfter, requirePubkeyEq,
     sCfg, sUser, sMint, sTok, sAuth, sProg]
    (burnRewardHandler.entry noClock Err.invalidAccountData input)

theorem mintIncentiveEntry_eq :
    mintIncentiveEntry = mintIncentiveHandler.entry noClock Err.invalidAccountData :=
  funext fun _ => verifiedBody_eq _ _

theorem burnRewardEntry_eq :
    burnRewardEntry = burnRewardHandler.entry noClock Err.invalidAccountData :=
  funext fun _ => verifiedBody_eq _ _

private theorem local_bounded (h : VerifiedCpiEffectHandler Slot6 8 (UInt64 × UInt64 × UInt64) UInt64)
    (hSpecs : h.specs = localSpecs) (hRead : h.read = mintBurnRead) :
    h.toCpiUpdate2.Bounded := by
  apply h.bounded
  · rw [hSpecs]
    intro p hp
    simp only [localSpecs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    all_goals decide
  · intro x _ hSat _
    rw [hSpecs] at hSat
    have h0 := UInt64.le_iff_toNat_le.mp
      ((hSat (sCfg, { writable := true, owner := .program, minSize := 16 }) List.mem_cons_self).minSize
        (by decide))
    have h1 := UInt64.le_iff_toNat_le.mp
      ((hSat (sUser, { writable := true, owner := .program, minSize := 16 })
        (List.mem_cons_of_mem _ List.mem_cons_self)).minSize (by decide))
    rw [hRead]
    refine ⟨Nat.le_trans (by decide) h0, fun _ _ =>
      ⟨Nat.le_trans (by decide) h1, fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩⟩

theorem mintIncentiveHandler_bounded : mintIncentiveHandler.toCpiUpdate2.Bounded :=
  local_bounded mintIncentiveHandler rfl rfl

theorem burnRewardHandler_bounded : burnRewardHandler.toCpiUpdate2.Bounded :=
  local_bounded burnRewardHandler rfl rfl

/-! ### 2. Universal Skip-When-Zero (Zero CPI Trace), Frame & Protection Theorems -/

/-- When `amt = 0`, `mintIncentiveHandler.run` skips the SPL `MintTo` CPI completely:
    `post = midState` and `post.cpiTrace = []` from any empty-trace initial state! -/
theorem mintIncentive_zero_skips_cpi {x : Query.Inputs Slot6} {cur : Query.Cursor Slot6}
    {s post : SvmState} (packet : cur.ix.len.toNat = x.ix.size)
    (reads : 8 ≤ x.ix.size → Query.Decodes 8 x cur s)
    (hEmpty : s.cpiTrace = []) (hZero : byteArrayReadU64 x.ix 0 = 0)
    (hOk : mintIncentiveHandler.run noClock cur s = .ok () post) :
    post.cpiTrace = [] := by
  obtain ⟨_, _, _, hRest⟩ :=
    backward_whenCalleeSpec_skip mintIncentiveHandler rfl mintIncentiveHandler_bounded
      packet reads rfl hOk
  cases hR : mintIncentiveHandler.read.eval x with
  | error _ => simp [hR] at hRest
  | ok a =>
    rw [hR] at hRest
    dsimp only at hRest
    have hAmt : a.2.2 = 0 := by
      have hEval : mintIncentiveHandler.read.eval x =
          .ok (byteArrayReadU64 (x.acct sCfg).data 0,
               byteArrayReadU64 (x.acct sUser).data 0,
               byteArrayReadU64 x.ix 0) := rfl
      rw [hEval] at hR
      cases hR
      exact hZero
    have hComp : (mintIncentiveHandler.compute a 0).eval = .ok a.2.2 := rfl
    rw [hComp] at hRest
    dsimp only at hRest
    have hSkip : (incentiveMintCall.amount a a.2.2 != 0) = false := by
      simp [incentiveMintCall, hAmt]
    exact ((hRest.2.1 hSkip).2).trans hEmpty

/-- When `amt = 0`, `burnRewardHandler.run` skips the SPL `Burn` CPI completely:
    `post = midState` and `post.cpiTrace = []` from any empty-trace initial state! -/
theorem burnReward_zero_skips_cpi {x : Query.Inputs Slot6} {cur : Query.Cursor Slot6}
    {s post : SvmState} (packet : cur.ix.len.toNat = x.ix.size)
    (reads : 8 ≤ x.ix.size → Query.Decodes 8 x cur s)
    (hEmpty : s.cpiTrace = []) (hZero : byteArrayReadU64 x.ix 0 = 0)
    (hOk : burnRewardHandler.run noClock cur s = .ok () post) :
    post.cpiTrace = [] := by
  obtain ⟨_, _, _, hRest⟩ :=
    backward_whenCalleeSpec_skip burnRewardHandler rfl burnRewardHandler_bounded
      packet reads rfl hOk
  cases hR : burnRewardHandler.read.eval x with
  | error _ => simp [hR] at hRest
  | ok a =>
    rw [hR] at hRest
    dsimp only at hRest
    have hAmt : a.2.2 = 0 := by
      have hEval : burnRewardHandler.read.eval x =
          .ok (byteArrayReadU64 (x.acct sCfg).data 0,
               byteArrayReadU64 (x.acct sUser).data 0,
               byteArrayReadU64 x.ix 0) := rfl
      rw [hEval] at hR
      cases hR
      exact hZero
    have hComp : (burnRewardHandler.compute a 0).eval = .ok a.2.2 := rfl
    rw [hComp] at hRest
    dsimp only at hRest
    have hSkip : (rewardBurnCall.amount a a.2.2 != 0) = false := by
      simp [rewardBurnCall, hAmt]
    exact ((hRest.2.1 hSkip).2).trans hEmpty

/-- 1-line non-footprint framing for `mintIncentiveHandler` (all keys outside `{cfg, user, mint, tok}`
    are unchanged!). -/
theorem mintIncentive_nonFootprint_unchanged {c : Chain} {s : Scope} {pda : Pubkey → Pubkey → Prop}
    {ok : Bool} {result : Pubkey → Option ChainAcct} {k : Pubkey}
    (x : Query.Inputs Slot6) (slot : UInt64)
    (step : (mintIncentiveHandler.model x slot c.acctOrEmpty).Outcome pda s c ok result)
    (hOut : ∀ i ∈ mintIncentiveHandler.footprint, k ≠ x.key i)
    (live : ∀ r, c.accts k = some r → r.lamports ≠ 0) : result k = c.accts k :=
  mintIncentiveHandler.nonFootprint_unchanged x slot step hOut
    (fun a b _ _ _ => incentiveMintCall.footprintSafe_whenNonZero x a slot b _) live

/-- 1-line non-footprint framing for `burnRewardHandler` (all keys outside `{cfg, user, tok, mint}`
    are unchanged!). -/
theorem burnReward_nonFootprint_unchanged {c : Chain} {s : Scope} {pda : Pubkey → Pubkey → Prop}
    {ok : Bool} {result : Pubkey → Option ChainAcct} {k : Pubkey}
    (x : Query.Inputs Slot6) (slot : UInt64)
    (step : (burnRewardHandler.model x slot c.acctOrEmpty).Outcome pda s c ok result)
    (hOut : ∀ i ∈ burnRewardHandler.footprint, k ≠ x.key i)
    (live : ∀ r, c.accts k = some r → r.lamports ≠ 0) : result k = c.accts k :=
  burnRewardHandler.nonFootprint_unchanged x slot step hOut
    (fun a b _ _ _ => rewardBurnCall.footprintSafe_whenNonZero x a slot b _) live

/-- 1-line foreign-owner protection for `mintIncentiveHandler`. -/
theorem mintIncentive_protects {c : Chain} {s : Scope} {pda : Pubkey → Pubkey → Prop}
    {ok : Bool} {result : Pubkey → Option ChainAcct} {owner : Pubkey}
    (x : Query.Inputs Slot6) (slot : UInt64)
    (step : (mintIncentiveHandler.model x slot c.acctOrEmpty).Outcome pda s c ok result)
    (otherLocal : s.program ≠ owner) (otherTok : x.key sProg ≠ owner)
    (live : ∀ k, metaIsWritable s.metas k = true → ∀ r, c.accts k = some r → r.lamports ≠ 0) :
    Contract.Protects owner c result :=
  mintIncentiveHandler.protects_effect x slot step otherLocal
    ⟨otherTok, fun a b _ _ _ => incentiveMintCall.foreign_whenNonZero _ x a slot b otherTok⟩ live

/-- 1-line foreign-owner protection for `burnRewardHandler`. -/
theorem burnReward_protects {c : Chain} {s : Scope} {pda : Pubkey → Pubkey → Prop}
    {ok : Bool} {result : Pubkey → Option ChainAcct} {owner : Pubkey}
    (x : Query.Inputs Slot6) (slot : UInt64)
    (step : (burnRewardHandler.model x slot c.acctOrEmpty).Outcome pda s c ok result)
    (otherLocal : s.program ≠ owner) (otherTok : x.key sProg ≠ owner)
    (live : ∀ k, metaIsWritable s.metas k = true → ∀ r, c.accts k = some r → r.lamports ≠ 0) :
    Contract.Protects owner c result :=
  burnRewardHandler.protects_effect x slot step otherLocal
    ⟨otherTok, fun a b _ _ _ => rewardBurnCall.foreign_whenNonZero _ x a slot b otherTok⟩ live

/-! ### 3. Concrete `#guard` & `Contract.apply` Witnesses for `MintTo`, `Burn`, and Skip-Zero -/

private def kMint : Pubkey := ⟨100, 0, 0, 1⟩
private def kTok  : Pubkey := ⟨200, 0, 0, 2⟩
private def kOther : Pubkey := ⟨300, 0, 0, 3⟩

private def mkMintAcct (supply : UInt64) : ChainAcct :=
  let d := patch (ByteArray.mk (Array.replicate 82 0)) 36 (u64ToLeBytes supply)
  { key := kMint, owner := splTokenProgId, lamports := 1000, data := d, executable := false }

private def mkTokAcct (bal : UInt64) : ChainAcct :=
  let d := patch (ByteArray.mk (Array.replicate 165 0)) 64 (u64ToLeBytes bal)
  { key := kTok, owner := splTokenProgId, lamports := 1000, data := d, executable := false }

private def testDb : AccountDb := fun k =>
  if k = kMint then mkMintAcct 1000
  else if k = kTok then mkTokAcct 250
  else { key := k, owner := Pubkey.zero, lamports := 500, data := ByteArray.empty, executable := false }

private def afterMintDb : AccountDb := (splMintToContract testDb kMint kTok 75).apply testDb
private def afterBurnDb : AccountDb := (splBurnContract testDb kTok kMint 50).apply testDb

#guard splSupply (afterMintDb kMint) == 1075
#guard (afterMintDb kTok).splAmount == 325
#guard (afterMintDb kOther).lamports == 500
#guard (afterBurnDb kTok).splAmount == 200
#guard splSupply (afterBurnDb kMint) == 950
#guard (afterBurnDb kOther).lamports == 500

theorem splMintTo_and_splBurn_concrete_witness :
    splSupply (afterMintDb kMint) = 1075 ∧
    (afterMintDb kTok).splAmount = 325 ∧
    afterMintDb kOther = testDb kOther ∧
    (afterBurnDb kTok).splAmount = 200 ∧
    splSupply (afterBurnDb kMint) = 950 ∧
    afterBurnDb kOther = testDb kOther := by
  have hNeMT : kMint ≠ kTok := by decide
  have hNeTM : kTok ≠ kMint := by decide
  have hNeOM : kOther ≠ kMint := by decide
  have hNeOT : kOther ≠ kTok := by decide
  have hFitM : 44 ≤ (testDb kMint).data.size := by
    have hEq : testDb kMint = mkMintAcct 1000 := by simp [testDb]
    rw [hEq, mkMintAcct, patch_size]
    simp [ByteArray.size]
  have hFitT : 72 ≤ (testDb kTok).data.size := by
    have hEq : testDb kTok = mkTokAcct 250 := by simp [testDb, hNeTM]
    rw [hEq, mkTokAcct, patch_size]
    simp [ByteArray.size]
  have hSup0 : splSupply (testDb kMint) = 1000 := by
    have hEq : testDb kMint = mkMintAcct 1000 := by simp [testDb]
    rw [hEq, splSupply, mkMintAcct]
    exact Contract.byteArrayReadU64_patch_u64 (by simp [ByteArray.size])
  have hBal0 : (testDb kTok).splAmount = 250 := by
    have hEq : testDb kTok = mkTokAcct 250 := by simp [testDb, hNeTM]
    rw [hEq, ChainAcct.splAmount, mkTokAcct]
    exact Contract.byteArrayReadU64_patch_u64 (by simp [ByteArray.size])
  obtain ⟨hMS, hMT⟩ := splMintToContract_amounts (db := testDb) (amount := 75) hNeMT hFitM hFitT
  obtain ⟨hBT, hBM⟩ := splBurnContract_amounts (db := testDb) (amount := 50) hNeTM hFitT hFitM
  refine ⟨?_, ?_, splMintToContract_apply_other hNeOM hNeOT,
    ?_, ?_, splBurnContract_apply_other hNeOT hNeOM⟩
  · rw [afterMintDb, hMS, hSup0]
    rfl
  · rw [afterMintDb, hMT, hBal0]
    rfl
  · rw [afterBurnDb, hBT, hBal0]
    rfl
  · rw [afterBurnDb, hBM, hSup0]
    rfl

/-! ### 4. Live Strict Compiler Certification Gate + Hygiene & Axiom Audit -/

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← Lean.getEnv
  for nm in [``mintIncentiveEntry, ``burnRewardEntry] do
    match LeanSVM.Compiler.compileEntrypointCertifiedStrict env nm with
    | .ok res =>
      if !res.lowerValid then
        throwError "compileEntrypointCertifiedStrict lowerValid=false for {nm}"
      if res.heapBytes != 0 then
        throwError "compileEntrypointCertifiedStrict allocated {res.heapBytes}B heap for {nm}"
      Lean.logInfo m!"[CERTIFIED STRICT] {nm}: insns={res.insnCount} stack={res.stackBytes}B heap={res.heapBytes}B"
    | .error err =>
      throwError "compileEntrypointCertifiedStrict failed for {nm}: {err}"

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslCpiMintBurnTest."

end LeanSVM.Verify.DslCpiMintBurnTest
