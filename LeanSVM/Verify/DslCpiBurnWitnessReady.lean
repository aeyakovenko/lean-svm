import LeanSVM.Verify.DslCpiBurnWitnessState

/-!
# LeanSVM.Verify.DslCpiBurnWitnessReady

Runtime admission and SPL checks for the staged nonzero PDA-signed `Burn` witness. Every lemma is
stated over an abstract state `u` with `Staged u`, the facts the staging theorem provides about the
instruction, account infos, and PDA signer buffer. The conclusion is `BurnReady u wCall`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslCpiMintBurnTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.DslCpiMintBurn

/-- The account metas staged by the witness `Burn`. -/
def wMetas : List CpiAccountMeta :=
  [⟨vTok + 8, true, false⟩, ⟨vMint + 8, true, false⟩, ⟨vAuth + 8, false, true⟩]

/-- What staging `wBurnCall` on `wBurnState` establishes about the state `u` at the syscall. -/
structure Staged (u : SvmState) : Prop where
  above : AgreeAbove u wBurnState
  infos : (wCall.inv u).infos = [wSrcInfo, wMintInfo, wAuthInfo]
  metasPtr : (wCall.inv u).metasPtr = wBase - 272 + 40
  metasLen : (wCall.inv u).metasLen = 3
  metas : decodeCpiMetas u.mem (wBase - 272 + 40) 3 = wMetas
  flags : cpiMetaFlagsValid u.mem (wBase - 272 + 40) 3 = true
  program : (wCall.inv u).progKeyPtr = vProg + 8
  pda : SplTokenSpecs.Pda3BufAt u (wBase + 24) wPdaTag (vCfg + 8) wPdaBump
  handler : u.cpiHandler = defaultCpiHandler
  caller : u.callerProgramId = pubkeyToBytes wPid
  privileges : u.callerSlotPrivileges = wBurnState.callerSlotPrivileges
  txAlloc : u.txDataAllocated = 0
  baseline : u.cpiBaselineMem = none
  linked : u.linkedCalleeProgs = []

/-- Caller privileges of the three CPI accounts: writable token account and mint, and an authority
    with no transaction signature. -/
theorem wPrivileges (mem : Ptr → UInt8) :
    cpiCallerPrivileges wBurnState.callerSlotPrivileges mem wSrcInfo = (false, true) ∧
    cpiCallerPrivileges wBurnState.callerSlotPrivileges mem wMintInfo = (false, true) ∧
    cpiCallerPrivileges wBurnState.callerSlotPrivileges mem wAuthInfo = (false, false) :=
  ⟨rfl, rfl, rfl⟩

namespace Staged
variable {u : SvmState}

theorem slots (h : Staged u) : (wCall.inv u).callerSlots = [] := by
  have e : memReadU64 u.mem ACC_MEM_LO = 0 := by
    rw [h.above.u64 _ (by decide) (by decide)]
    decide +kernel
  change decodeCpiCallerSlots u.mem u.callerSlotOrigDataLens = []
  unfold decodeCpiCallerSlots
  rw [e]
  rfl

theorem priv (h : Staged u) :
    (wCall.inv u).callerSlotPrivileges = wBurnState.callerSlotPrivileges := h.privileges

theorem callerId (h : Staged u) : (wCall.inv u).callerProgramId = pubkeyToBytes wPid := h.caller

/-! ### 1. PDA Signer Seeds -/

/-- The staged signer group decodes to `[tag, key(vCfg), bump]`. -/
theorem group (h : Staged u) :
    memReadU64 u.mem (wBase + 80) = wBase + 32 ∧ memReadU64 u.mem (wBase + 88) = 3 ∧
    decodeSignerSeedGroup u.mem (wBase + 32) 3 =
      some (u32ToLeBytes wPdaTag ++ pubkeyToBytes wSeed ++ [wPdaBump]) := by
  obtain ⟨tag, bump, a0, a1, a2, a3, a4, a5, p0, p1⟩ := h.pda
  simp only [u64_add_assoc, UInt64.reduceAdd, ← memReadU64_eq_readU64] at bump a0 a1 a2 a3 a4 a5 p0 p1
  refine ⟨p0, p1, ?_⟩
  have tagBytes : memReadBytes u.mem (wBase + 24) 4 = u32ToLeBytes wPdaTag := by
    rw [memReadBytes_4_eq_u32ToLeBytes]
    exact congrArg u32ToLeBytes tag
  have bumpBytes : memReadBytes u.mem (wBase + 28) 1 = [wPdaBump] := by
    simp only [memReadBytes, bump]
  have g1 : (decide ((4 : UInt64) > MAX_PDA_SEED_LEN) || (4 : UInt64) != 0 && (wBase + 24) == 0) =
      false := by decide
  have g2 : (decide ((32 : UInt64) > MAX_PDA_SEED_LEN) || (32 : UInt64) != 0 && (vCfg + 8) == 0) =
      false := by decide
  have g3 : (decide ((1 : UInt64) > MAX_PDA_SEED_LEN) || (1 : UInt64) != 0 && (wBase + 28) == 0) =
      false := by decide
  simp only [decodeSignerSeedGroup, u64_add_assoc, UInt64.reduceAdd, a0, a1, a2, a3, a4, a5,
    g1, g2, g3, Bool.false_eq_true, ↓reduceIte, show (4 : UInt64).toNat = 4 from rfl,
    show (32 : UInt64).toNat = 32 from rfl, show (1 : UInt64).toNat = 1 from rfl,
    tagBytes, (wKeyBytes h.above).1, bumpBytes, List.append_nil, List.append_assoc]

theorem seedGuard : (decide ((3 : UInt64) > MAX_PDA_SEEDS) || (3 : UInt64) != 0 && (wBase + 32) == 0 ||
    (pubkeyToBytes wPid).length != 32) = false := by decide

theorem seedsValid (h : Staged u) : cpiSignerSeedsValid u.mem (wCall.inv u) = true := by
  obtain ⟨p0, p1, dec⟩ := h.group
  unfold cpiSignerSeedsValid
  rw [h.callerId]
  change cpiSignerSeedsValidLoop u.mem (pubkeyToBytes wPid) (wBase + 80) 1 = true
  simp only [cpiSignerSeedsValidLoop, u64_add_assoc, UInt64.reduceAdd, p0, p1, seedGuard,
    show (3 : UInt64).toNat = 3 from rfl, dec, Bool.false_eq_true, ↓reduceIte, Bool.and_true]
  exact wPda_valid.2

theorem signedBySeeds (h : Staged u) :
    cpiSignedBySeeds u.mem (wCall.inv u).callerProgramId (vAuth + 8) (wCall.inv u).seedsPtr
      (wCall.inv u).seedsLen = true := by
  obtain ⟨p0, p1, dec⟩ := h.group
  rw [h.callerId]
  change cpiSignedBySeedsLoop u.mem (pubkeyToBytes wPid) (vAuth + 8) (wBase + 80) 1 = true
  simp only [cpiSignedBySeedsLoop, u64_add_assoc, UInt64.reduceAdd, p0, p1, seedGuard,
    show (3 : UInt64).toNat = 3 from rfl, dec, (wKeyBytes h.above).2, Bool.false_eq_true, ↓reduceIte,
    Bool.or_false, Bool.and_eq_true, beq_iff_eq]
  exact wPda_valid

/-! ### 2. Account Resolution, Geometry, and Privileges -/

theorem guard : ((3 : UInt64) != 0 && (wBase - 272 + 40) == 0 || decide ((3 : UInt64) > 255)) = false := by
  decide

theorem resolve (h : Staged u) :
    resolveDefaultCpiInfos u.mem (wCall.inv u) = some [wSrcInfo, wMintInfo, wAuthInfo] := by
  obtain ⟨⟨tt, tm, ta⟩, ⟨_, mm, ma⟩, ⟨_, _, aa⟩, _, _⟩ := wKeys h.above
  unfold resolveDefaultCpiInfos
  rw [h.metasPtr, h.metasLen, h.infos, h.slots, guard, show (3 : UInt64).toNat = 3 from rfl, h.metas]
  simp only [wMetas, resolveCpiMetaInfos, List.find?, wSrcInfo, wMintInfo, wAuthInfo,
    tt, tm, ta, mm, ma, aa, Bool.false_eq_true, ↓reduceIte]

theorem geom : CpiCommitAuto.CpiSlotsGeom [wSrcInfo, wMintInfo, wAuthInfo] [vTok, vMint, vAuth] := by
  have st : CpiCommitAuto.InfoSlotShape wSrcInfo vTok :=
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  have sm : CpiCommitAuto.InfoSlotShape wMintInfo vMint :=
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  have sa : CpiCommitAuto.InfoSlotShape wAuthInfo vAuth :=
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  have tm : vTok.toNat + 88 + wSrcInfo.dataLen.toNat ≤ vMint.toNat ∧
      wSrcInfo.infoPtr.toNat + 24 ≤ wMintInfo.infoPtr.toNat := by decide
  have ta : vTok.toNat + 88 + wSrcInfo.dataLen.toNat ≤ vAuth.toNat ∧
      wSrcInfo.infoPtr.toNat + 24 ≤ wAuthInfo.infoPtr.toNat := by decide
  have ma : vMint.toNat + 88 + wMintInfo.dataLen.toNat ≤ vAuth.toNat ∧
      wMintInfo.infoPtr.toNat + 24 ≤ wAuthInfo.infoPtr.toNat := by decide
  refine ⟨rfl, ?_, ?_⟩
  · intro j hj
    match j with
    | 0 => exact st
    | 1 => exact sm
    | 2 => exact sa
    | _ + 3 =>
      simp only [List.length_cons, List.length_nil] at hj
      omega
  · intro j1 j2 h1 h2 hNe
    match j1, j2 with
    | 0, 1 => exact ⟨Or.inl tm.1, Or.inl tm.2⟩
    | 0, 2 => exact ⟨Or.inl ta.1, Or.inl ta.2⟩
    | 1, 0 => exact ⟨Or.inr tm.1, Or.inr tm.2⟩
    | 1, 2 => exact ⟨Or.inl ma.1, Or.inl ma.2⟩
    | 2, 0 => exact ⟨Or.inr ta.1, Or.inr ta.2⟩
    | 2, 1 => exact ⟨Or.inr ma.1, Or.inr ma.2⟩
    | 0, 0 | 1, 1 | 2, 2 => exact False.elim (hNe rfl)
    | _ + 3, _ =>
      simp only [List.length_cons, List.length_nil] at h1
      omega
    | _, _ + 3 =>
      simp only [List.length_cons, List.length_nil] at h2
      omega

theorem privilegesValid (h : Staged u) : cpiPrivilegesValid u.mem (wCall.inv u) = true := by
  obtain ⟨⟨tt, tm, ta⟩, ⟨mt, mm, ma⟩, ⟨at', am, aa⟩, _, _⟩ := wKeys h.above
  obtain ⟨pt, pm, pa⟩ := wPrivileges u.mem
  have signed := h.signedBySeeds
  have ptr : (decide ((3 : UInt64) > 255) || (3 : UInt64) != 0 && (wBase - 272 + 40) == 0) = false := by
    decide
  have nz : ((3 : UInt64) == 0) = false := by decide
  have ft : List.find? (fun i => memEq32 u.mem i.keyPtr (vTok + 8)) [wSrcInfo, wMintInfo, wAuthInfo] =
      some wSrcInfo := by
    simp only [List.find?, wSrcInfo, tt]
  have fm : List.find? (fun i => memEq32 u.mem i.keyPtr (vMint + 8)) [wSrcInfo, wMintInfo, wAuthInfo] =
      some wMintInfo := by
    simp only [List.find?, wSrcInfo, wMintInfo, tm, mm]
  have fa : List.find? (fun i => memEq32 u.mem i.keyPtr (vAuth + 8)) [wSrcInfo, wMintInfo, wAuthInfo] =
      some wAuthInfo := by
    simp only [List.find?, wSrcInfo, wMintInfo, wAuthInfo, ta, ma, aa]
  unfold cpiPrivilegesValid
  rw [h.seedsValid, h.metasPtr, h.metasLen, h.infos, h.slots, h.priv, ptr, nz,
    show (3 : UInt64).toNat = 3 from rfl, h.flags, h.metas]
  simp only [wMetas, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil,
    List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, Bool.or_true, Bool.true_or,
    ft, fm, fa, pt, pm, pa]
  exact signed

theorem active (h : Staged u) :
    cpiActiveInfos u.mem (wCall.inv u) = [wSrcInfo, wMintInfo, wAuthInfo] := by
  obtain ⟨⟨tt, tm, ta⟩, ⟨mt, mm, ma⟩, ⟨at', am, aa⟩, _, _⟩ := wKeys h.above
  have ptr : ((3 : UInt64) == 0 || (wBase - 272 + 40) == 0 || decide ((3 : UInt64) > 255)) = false := by
    decide
  have nonExec : cpiNonExecMetas u.mem (wCall.inv u) = wMetas := by
    unfold cpiNonExecMetas cpiIsExecutableKey cpiCallerSlotLookup
    rw [h.slots, h.metasPtr, h.metasLen, ptr, show (3 : UInt64).toNat = 3 from rfl, h.metas]
    rfl
  unfold cpiActiveInfos
  rw [nonExec, h.infos]
  simp only [wMetas, List.zipIdx, List.filterMap, List.any, List.findIdx?, List.findIdx?.go,
    wSrcInfo, wMintInfo, wAuthInfo, tt, tm, ta, mt, mm, ma, at', am, aa]
  rfl

theorem accountsValid (h : Staged u) : cpiAccountInfosValid u.mem (wCall.inv u) = true := by
  unfold cpiAccountInfosValid
  rw [h.active, h.priv]
  decide

/-- The staged metas grant a write to the token account and mint, and none to the authority. -/
theorem allowsWrite (h : Staged u) :
    cpiMetaAllowsWrite u.mem (wCall.inv u) wSrcInfo = true ∧
    cpiMetaAllowsWrite u.mem (wCall.inv u) wMintInfo = true ∧
    cpiMetaAllowsWrite u.mem (wCall.inv u) wAuthInfo = false := by
  obtain ⟨⟨tt, _, _⟩, ⟨_, mm, _⟩, _, _, _⟩ := wKeys h.above
  obtain ⟨pt, pm, pa⟩ := wPrivileges u.mem
  have ptr : (wBase - 272 + 40 == 0) = false := by decide
  have nz : ((3 : UInt64) == 0) = false := by decide
  unfold cpiMetaAllowsWrite
  rw [h.priv, h.metasPtr, h.metasLen, pt, pm, pa, ptr, nz, show (3 : UInt64).toNat = 3 from rfl, h.metas]
  refine ⟨?_, ?_, rfl⟩
  · simp only [wMetas, List.any, wSrcInfo, tt, Bool.true_and, Bool.true_or, Bool.not_true, Bool.or_false,
      Bool.false_eq_true, ↓reduceIte]
  · simp only [wMetas, List.any, wMintInfo, mm, Bool.true_and, Bool.true_or, Bool.or_true, Bool.not_true,
      Bool.or_false, Bool.false_eq_true, ↓reduceIte]

/-! ### 3. Data Lengths and Allocation Budget -/

/-- The two balance words written by `signedBurnUpdate` miss every data-length word. -/
theorem keepsWord (p : Ptr) (fit : p.toNat + 8 ≤ 2 ^ 64)
    (src : p.toNat + 8 ≤ (wSrcInfo.dataPtr + 64).toNat ∨ (wSrcInfo.dataPtr + 64).toNat + 8 ≤ p.toNat)
    (mint : p.toNat + 8 ≤ (wMintInfo.dataPtr + 36).toNat ∨
      (wMintInfo.dataPtr + 36).toNat + 8 ≤ p.toNat) :
    memReadU64 (signedBurnUpdate u wSrcInfo wMintInfo 50) p = memReadU64 u.mem p := by
  let v : SvmState := { u with mem := signedBurnUpdate u wSrcInfo wMintInfo 50 }
  change v.readU64 p = u.readU64 p
  refine readU64_eq_of_memEqRange fit fun x hx => ?_
  change signedBurnUpdate u wSrcInfo wMintInfo 50 x = u.mem x
  unfold signedBurnUpdate
  have h8 : (8 : UInt64).toNat = 8 := rfl
  unfold inSpan at hx
  rw [memWriteU64_outside _ _ x _ (by decide) (by
      unfold inSpan
      omega),
    memWriteU64_outside _ _ x _ (by decide) (by
      unfold inSpan
      omega)]

/-- Data-length words after the update, for the two writable accounts. -/
theorem lens (h : Staged u) :
    (memReadU64 u.mem (wSrcInfo.lamportsPtr + 8) = 165 ∧
      memReadU64 (signedBurnUpdate u wSrcInfo wMintInfo 50) (wSrcInfo.infoPtr + 16) = 165 ∧
      memReadU64 (signedBurnUpdate u wSrcInfo wMintInfo 50) (wSrcInfo.lamportsPtr + 8) = 165) ∧
    (memReadU64 u.mem (wMintInfo.lamportsPtr + 8) = 82 ∧
      memReadU64 (signedBurnUpdate u wSrcInfo wMintInfo 50) (wMintInfo.infoPtr + 16) = 82 ∧
      memReadU64 (signedBurnUpdate u wSrcInfo wMintInfo 50) (wMintInfo.lamportsPtr + 8) = 82) := by
  obtain ⟨st, sm, _⟩ := wSlotLens h.above
  have dec : decodeCpiInfos u.mem wInfosPtr 3 = [wSrcInfo, wMintInfo, wAuthInfo] := h.infos
  simp only [decodeCpiInfos, List.cons.injEq] at dec
  have it : memReadU64 u.mem (wSrcInfo.infoPtr + 16) = 165 := congrArg CpiAccountInfo.dataLen dec.1
  have im : memReadU64 u.mem (wMintInfo.infoPtr + 16) = 82 := congrArg CpiAccountInfo.dataLen dec.2.1
  refine ⟨⟨st, ?_, ?_⟩, sm, ?_, ?_⟩
  · exact (keepsWord _ (by decide) (by decide) (by decide)).trans it
  · exact (keepsWord _ (by decide) (by decide) (by decide)).trans st
  · exact (keepsWord _ (by decide) (by decide) (by decide)).trans im
  · exact (keepsWord _ (by decide) (by decide) (by decide)).trans sm

theorem dataLensValid (h : Staged u) :
    cpiDataLensValid u.mem (signedBurnUpdate u wSrcInfo wMintInfo 50) (wCall.inv u)
      (cpiActiveInfos u.mem (wCall.inv u)) = true := by
  obtain ⟨wt, wm, wa⟩ := h.allowsWrite
  obtain ⟨⟨st, it, nt⟩, sm, im, nm⟩ := h.lens
  rw [h.active]
  unfold cpiDataLensValid
  simp only [List.all_cons, List.all_nil, wt, wm, wa, st, it, nt, sm, im, nm, Bool.not_true, Bool.not_false,
    Bool.true_or, Bool.false_or, ↓reduceIte, Bool.and_true, Bool.and_eq_true]
  have src : wSrcInfo.dataLen = 165 := rfl
  have mint : wMintInfo.dataLen = 82 := rfl
  simp only [src, mint]
  constructor
  · generalize memEq32 u.mem wSrcInfo.ownerPtr (wCall.inv u).progKeyPtr = owned
    cases owned <;> decide
  · generalize memEq32 u.mem wMintInfo.ownerPtr (wCall.inv u).progKeyPtr = owned
    cases owned <;> decide

theorem noIncrease (h : Staged u) :
    cpiTotalDataIncrease u.mem (signedBurnUpdate u wSrcInfo wMintInfo 50) (wCall.inv u)
      (cpiActiveInfos u.mem (wCall.inv u)) = 0 := by
  obtain ⟨_, _, wa⟩ := h.allowsWrite
  obtain ⟨⟨_, it, _⟩, _, im, _⟩ := h.lens
  have gt : ¬ (165 : UInt64) > wSrcInfo.dataLen := by decide
  have gm : ¬ (82 : UInt64) > wMintInfo.dataLen := by decide
  rw [h.active]
  simp only [cpiTotalDataIncrease, it, im, wa, gt, gm, Bool.not_false, Bool.true_or, ↓reduceIte, ite_self]
  rfl

/-! ### 4. `BurnReady` -/

theorem admitted (h : Staged u) :
    SignedMint.Admitted u wCall (signedBurnUpdate u wSrcInfo wMintInfo 50) where
  ix := by decide
  infos := by decide
  count := by decide
  priv := h.privilegesValid
  accounts := h.accountsValid
  baseline := h.baseline
  direct := by
    unfold cpiModeOf
    rw [h.linked]
    rfl
  lens := h.dataLensValid
  budget := by
    dsimp only
    rw [h.noIncrease, h.txAlloc]
    exact ⟨by decide, by decide⟩

/-- Callee privileges: writable token account and mint, and an authority signed by the PDA seeds. -/
theorem calleePrivileges (h : Staged u) :
    cpiCalleeIsWritable u.mem (wCall.inv u) 0 wSrcInfo = true ∧
    cpiCalleeIsWritable u.mem (wCall.inv u) 1 wMintInfo = true ∧
    cpiCalleeIsSigner u.mem (wCall.inv u) 2 wAuthInfo = true := by
  obtain ⟨⟨tt, tm, ta⟩, ⟨mt, mm, ma⟩, ⟨at', am, aa⟩, _, _⟩ := wKeys h.above
  obtain ⟨pt, pm, pa⟩ := wPrivileges u.mem
  have signed : cpiSignedBySeeds u.mem (wCall.inv u).callerProgramId wAuthInfo.keyPtr
      (wCall.inv u).seedsPtr (wCall.inv u).seedsLen = true := h.signedBySeeds
  have ptr : (wBase - 272 + 40 == 0) = false := by decide
  have nz : ((3 : UInt64) == 0) = false := by decide
  have kt : wSrcInfo.keyPtr = vTok + 8 := rfl
  have km : wMintInfo.keyPtr = vMint + 8 := rfl
  have ka : wAuthInfo.keyPtr = vAuth + 8 := rfl
  unfold cpiCalleeIsWritable cpiCalleeIsSigner
  rw [signed, h.priv, h.metasPtr, h.metasLen, pt, pm, pa, ptr, nz, show (3 : UInt64).toNat = 3 from rfl,
    h.metas, kt, km, ka]
  simp [wMetas, tt, mm, aa]

/-- The initialized, non-native, delegate-free token account and initialized mint. -/
theorem tokenFields (h : Staged u) :
    (u.mem (vMint + 88 + 45) = 1 ∧ u.mem (vTok + 88 + 108) = 1) ∧
    memReadU32 u.mem (vTok + 88 + 109) = 0 ∧ memReadU32 u.mem (vTok + 88 + 72) = 0 := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [h.above _ (by decide)]
    decide +kernel
  · rw [h.above _ (by decide)]
    decide +kernel
  · rw [h.above.u32 _ (by decide) (by decide)]
    decide +kernel
  · rw [h.above.u32 _ (by decide) (by decide)]
    decide +kernel

theorem ready (h : Staged u) : BurnReady u wCall wSrcInfo wMintInfo wAuthInfo 50 := by
  obtain ⟨_, _, _, ot, om⟩ := wKeys h.above
  obtain ⟨sw, mw, sg⟩ := h.calleePrivileges
  obtain ⟨init, native, delegate⟩ := h.tokenFields
  obtain ⟨bal, sup, _⟩ := wAmounts h.above
  exact
    { defaultHandler := h.handler
      token := by
        unfold isSplTokenV1Inv
        rw [h.program]
        have k := h.above.key wAuthProgKeys.2 (by decide) (by decide)
        exact ⟨congrArg Pubkey.w0 k, congrArg Pubkey.w1 k, congrArg Pubkey.w2 k, congrArg Pubkey.w3 k⟩
      resolve := h.resolve
      geom := ⟨_, geom⟩
      passed := by
        rw [h.infos]
        exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
      srcWrite := sw
      mintWrite := mw
      signed := sg
      srcOwner := by
        rw [h.program]
        exact ot
      mintOwner := by
        rw [h.program]
        exact om
      sizes := ⟨rfl, rfl⟩
      init := init
      nonNative := native
      srcMint := memEq32_of_keys (h.above.key wTokDataKeys.1 (by decide) (by decide))
        (h.above.key wMintKeys.1 (by decide) (by decide))
      owner := memEq32_of_keys (h.above.key wTokDataKeys.2 (by decide) (by decide))
        (h.above.key wAuthProgKeys.1 (by decide) (by decide))
      noDelegate := by
        change (memReadU32 u.mem (vTok + 88 + 72) == 1 && _) = false
        rw [delegate]
        rfl
      debit := by
        change (50 : UInt64).toNat ≤ (memReadU64 u.mem (vTok + 88 + 64)).toNat
        rw [bal]
        decide
      supply := by
        change (50 : UInt64).toNat ≤ (memReadU64 u.mem (vMint + 88 + 36)).toNat
        rw [sup]
        decide
      runtime := h.admitted }

end Staged

end LeanSVM.Verify.DslCpiMintBurnTest

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslCpiMintBurnTest."
