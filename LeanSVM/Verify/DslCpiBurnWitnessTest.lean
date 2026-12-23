import LeanSVM.Verify.DslCpiBurnWitnessReady
import LeanSVM.Verify.DslFootprintFrame

/-!
# LeanSVM.Verify.DslCpiBurnWitnessTest

Concrete nonzero PDA-signed `Burn` execution witness for `SplBurnSignedCall.fwd_ok`: `wBurnCall.run`
burns 50 tokens from the PDA-owned token account of `wBurnState`, with every `BurnReady` obligation
discharged on the actual staged state (`DslCpiBurnWitnessReady`).

This is a witness for the call on a hand-made state, not for a serialized transaction. `DslCpiBurnSignedTest`
lists how it differs from the example entrypoint `burnRewardSignedEntry`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslCpiMintBurnTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.DslCpiMintBurn

/-- The staging conclusions over an abstract prepared state `p`, collected as `Staged u`. -/
theorem Staged.of_wire {p u : SvmState} {ix : ByteSlice}
    (hp : AgreeAbove p wBurnState) (hu : AgreeAbove u wBurnState)
    (wire : CpiInvokeAuto.CpiInvokeSpec p u wCall vProg ix
      [(vTok, 1, 0), (vMint, 1, 0), (vAuth, 0, 1)] [vTok, vMint, vAuth])
    (kept : CpiStaging.CfgKept p u) (alloc : u.txDataAllocated = p.txDataAllocated)
    (metasPtr : (wCall.inv u).metasPtr = wBase - 272 + 40) (metasLen : (wCall.inv u).metasLen = 3)
    (flags : cpiMetaFlagsValid u.mem (wCall.inv u).metasPtr (wCall.inv u).metasLen.toNat = true)
    (pda : SplTokenSpecs.Pda3BufAt u (wBase + 24) wPdaTag (vCfg + 8) wPdaBump)
    (handler : p.cpiHandler = defaultCpiHandler) (caller : p.callerProgramId = pubkeyToBytes wPid)
    (privileges : p.callerSlotPrivileges = wBurnState.callerSlotPrivileges)
    (txAlloc : p.txDataAllocated = 0) (baseline : p.cpiBaselineMem = none)
    (linked : p.linkedCalleeProgs = []) : Staged u where
  above := hu
  infos := wire.infos.trans (wInfos hp)
  metasPtr := metasPtr
  metasLen := metasLen
  metas := by
    have m := wire.metas
    rw [metasPtr, metasLen] at m
    exact m
  flags := by
    rw [metasPtr, metasLen] at flags
    exact flags
  program := wire.programPtr
  pda := pda
  handler := wire.handler.trans handler
  caller := wire.caller.trans caller
  privileges := wire.privileges.trans privileges
  txAlloc := alloc.trans txAlloc
  baseline := kept.1.trans baseline
  linked := kept.2.2.trans linked

theorem wRoom : MathSpecs.StackRoom wBurnState 369 := ⟨by decide, by decide⟩

theorem wViews : ∀ v ∈ SignedBurnRequest.views
    (wBurnCall.toSignedBurnRequest (100, 100, 50) wBurnCur),
    LeanSVM.Verify.WireAuto.CpiBufAuto.inAccMem v 88 := by
  intro v hv
  change v ∈ [vTok, vMint, vAuth] at hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl
  all_goals exact ⟨by decide, by decide⟩

/-- Writing the account table and signer group changes no runtime configuration. -/
theorem prepared_config (q : SignedBurnRequest) (s : SvmState) (b : Ptr) :
    (q.prepared s b).cpiHandler = s.cpiHandler ∧
    (q.prepared s b).callerProgramId = s.callerProgramId ∧
    (q.prepared s b).callerSlotPrivileges = s.callerSlotPrivileges ∧
    (q.prepared s b).txDataAllocated = s.txDataAllocated ∧
    (q.prepared s b).cpiBaselineMem = s.cpiBaselineMem ∧
    (q.prepared s b).linkedCalleeProgs = s.linkedCalleeProgs :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The state staged by the witness `Burn` satisfies `Staged`. -/
theorem wStaged :
    Staged (SignedBurnRequest.staged
      (wBurnCall.toSignedBurnRequest (100, 100, 50) wBurnCur)
      wBurnState (wBurnState.stackSp - 96)) := by
  obtain ⟨wire, frame, kept, _, _⟩ := wBurnCall.stage_of_send (100, 100, 50) wBurnCur wBurnState wRoom wViews
  obtain ⟨metasPtr, metasLen, flags, pda⟩ := SignedBurnRequest.staged_wire_meta
    (wBurnCall.toSignedBurnRequest (100, 100, 50) wBurnCur) wBurnState wRoom wViews
  obtain ⟨handler, caller, privileges, txAlloc, baseline, linked⟩ := prepared_config
    (wBurnCall.toSignedBurnRequest (100, 100, 50) wBurnCur) wBurnState
    (wBurnState.stackSp - 96)
  have above := SignedBurnRequest.prepared_mem_above
    (wBurnCall.toSignedBurnRequest (100, 100, 50) wBurnCur) wBurnState wRoom
  have stagedAbove := SignedBurnRequest.staged_mem_above
    (wBurnCall.toSignedBurnRequest (100, 100, 50) wBurnCur) wBurnState wRoom wire
  have above : AgreeAbove _ wBurnState := fun x hx => above x (Nat.le_trans wRoom.2 hx)
  have stagedAbove : AgreeAbove _ wBurnState := fun x hx => stagedAbove x (Nat.le_trans wRoom.2 hx)
  revert wire frame kept metasPtr metasLen flags pda stagedAbove
  generalize SignedBurnRequest.staged _ wBurnState (wBurnState.stackSp - 96) = u
  intro wire frame kept metasPtr metasLen flags pda stagedAbove
  exact Staged.of_wire above stagedAbove
    wire kept frame.txAlloc metasPtr metasLen flags pda handler caller privileges txAlloc
    baseline linked

/-- An address outside `[b, b + n)` fails the wrapping membership test of a write window. -/
theorem outside_window {x b n : Ptr} (h : b.toNat + n.toNat ≤ x.toNat ∨
    (x.toNat < b.toNat ∧ b.toNat + n.toNat ≤ 2 ^ 64)) : ¬ x - b < n := by
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub]
  have hx := x.toNat_lt
  have hb := b.toNat_lt
  omega

theorem writebackLen_le (old new : UInt64) : cpiWritebackDataLen old new ≤ MAX_ACCOUNT_DATA_LEN := by
  unfold cpiWritebackDataLen
  split
  · assumption
  · exact UInt64.le_refl _

/-- No CPI write window contains a byte of the seed account's key. -/
theorem Staged.seedReadOnly {u : SvmState} (h : Staged u) (next : Ptr → UInt8) (mode : CpiWritebackMode)
    (x : Ptr) (hx : inSpan (vCfg + 8) 8 x) :
    cpiAddrWritable u.mem next (wCall.inv u) x mode = false := by
  have lo : (vCfg + 8).toNat = 0x400000010 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have cap : MAX_ACCOUNT_DATA_LEN.toNat = 10485760 := rfl
  unfold inSpan at hx
  have window (i : CpiAccountInfo) (hl : x.toNat < i.lamportsPtr.toNat ∧ i.lamportsPtr.toNat < 2 ^ 63)
      (ho : x.toNat < i.ownerPtr.toNat ∧ i.ownerPtr.toNat < 2 ^ 63)
      (hs : x.toNat < (i.lamportsPtr + 8).toNat ∧ (i.lamportsPtr + 8).toNat < 2 ^ 63)
      (hd : x.toNat < i.dataPtr.toNat ∧ i.dataPtr.toNat < 2 ^ 63)
      (hi : (i.infoPtr + 16).toNat + 8 ≤ x.toNat) :
      cpiAccountWritable u.mem next (wCall.inv u) i x mode = false := by
    have len := UInt64.le_iff_toNat_le.mp (writebackLen_le i.dataLen (memReadU64 next (i.infoPtr + 16)))
    exact cpiAccountWritable_false_of_disjoint_info (Or.inr
      ⟨outside_window (by omega), Or.inr ⟨outside_window (by omega), outside_window (by omega),
        outside_window (by omega), outside_window (by omega)⟩⟩)
  have t := window wSrcInfo
    (by rw [show wSrcInfo.lamportsPtr.toNat = 0x400000248 from rfl]
        omega)
    (by rw [show wSrcInfo.ownerPtr.toNat = 0x400000228 from rfl]
        omega)
    (by rw [show (wSrcInfo.lamportsPtr + 8).toNat = 0x400000250 from rfl]
        omega)
    (by rw [show wSrcInfo.dataPtr.toNat = 0x400000258 from rfl]
        omega)
    (Nat.le_trans (by decide : (wSrcInfo.infoPtr + 16).toNat + 8 ≤ 0x400000010) (by omega))
  have m := window wMintInfo
    (by rw [show wMintInfo.lamportsPtr.toNat = 0x400000448 from rfl]
        omega)
    (by rw [show wMintInfo.ownerPtr.toNat = 0x400000428 from rfl]
        omega)
    (by rw [show (wMintInfo.lamportsPtr + 8).toNat = 0x400000450 from rfl]
        omega)
    (by rw [show wMintInfo.dataPtr.toNat = 0x400000458 from rfl]
        omega)
    (Nat.le_trans (by decide : (wMintInfo.infoPtr + 16).toNat + 8 ≤ 0x400000010) (by omega))
  have a : cpiAccountWritable u.mem next (wCall.inv u) wAuthInfo x mode = false :=
    cpiAccountWritable_false_of_disjoint_info (Or.inl h.allowsWrite.2.2)
  unfold cpiAddrWritable
  rw [h.active]
  simp only [List.any_cons, List.any_nil, t, m, a, Bool.or_self]

/-- Post-state words of a successful witness call. -/
theorem Staged.post {u t : SvmState} (h : Staged u) (signed : CpiInvokeAuto.SignedCpiCallSpec wCall u t)
    (bal : t.readU64 (wSrcInfo.dataPtr + 64) = u.readU64 (wSrcInfo.dataPtr + 64) - 50)
    (sup : t.readU64 (wMintInfo.dataPtr + 36) = u.readU64 (wMintInfo.dataPtr + 36) - 50) :
    t.readU64 (vTok + 88 + 64) = 200 ∧ t.readU64 (vMint + 88 + 36) = 950 ∧
      t.readU64 (vCfg + 8) = wSeed.w0 := by
  obtain ⟨bal0, sup0, seed0⟩ := wAmounts h.above
  refine ⟨bal.trans (congrArg (· - 50) bal0), sup.trans (congrArg (· - 50) sup0), ?_⟩
  refine Eq.trans (readU64_eq_of_memEqRange (by decide) fun x hx => ?_) seed0
  rw [signed.writeback x, h.seedReadOnly _ _ x hx]
  rfl

/-- Concrete nonzero execution of `SplBurnSignedCall.fwd_ok`. `wBurnCall.run` with amount 50 succeeds on
    a concrete state with no CPI baseline and an off-curve PDA authority that is not a transaction
    signer. Afterwards the balance word is `250 - 50 = 200`, the supply word is `1000 - 50 = 950`, and
    the first eight bytes of the seed account's key are unchanged. -/
theorem splBurnSigned_nonzero_fwd_ok_witness :
    let q := wBurnCall.toSignedBurnRequest (100, 100, 50) wBurnCur
    let base := wBurnState.stackSp - 96
    let u := SignedBurnRequest.staged q wBurnState base
    u.cpiBaselineMem = none ∧
    ∃ t, wBurnCall.run (100, 100, 50) wBurnCur wBurnState = .ok () t ∧
      t.readU64 (vTok + 88 + 64) = 200 ∧
      t.readU64 (vMint + 88 + 36) = 950 ∧
      t.readU64 (vCfg + 8) = wSeed.w0 := by
  intro q base u
  have staged : Staged u := wStaged
  obtain ⟨t, run, _, _, _, signed, bal, sup⟩ :=
    wBurnCall.fwd_ok (100, 100, 50) wBurnCur wBurnState
      (src := wSrcInfo) (mint := wMintInfo) (auth := wAuthInfo) wRoom wViews wAuthProgKeys.2 staged.ready
  exact ⟨staged.baseline, t, run, staged.post signed bal sup⟩

/-- The witness addresses satisfy `BurnGeom` in every state with the witness sizes and keys. -/
theorem wGeom_of {s : SvmState} (room : MathSpecs.StackRoom s 369)
    (lt : s.readU64 (vTok + ABI.accDataLenOffset) = 165) (lm : s.readU64 (vMint + ABI.accDataLenOffset) = 82)
    (kt : accKey s vTok = kTok) (km : accKey s vMint = kMint) (ka : accKey s vAuth = wPda) :
    (wBurnCall.toSignedBurnRequest (100, 100, 50) wBurnCur).BurnGeom s := by
  refine ⟨room, by decide, by decide, by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · change (AccountView.dataPtr vTok).toNat + (s.readU64 (vTok + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64
    rw [lt]
    decide
  · change (AccountView.dataPtr vMint).toNat + (s.readU64 (vMint + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64
    rw [lm]
    decide
  · refine Or.inl ?_
    change (AccountView.dataPtr vTok).toNat + (s.readU64 (vTok + ABI.accDataLenOffset)).toNat ≤
      (AccountView.dataPtr vMint).toNat
    rw [lt]
    decide
  · change [accKey s vTok, accKey s vMint, accKey s vAuth].Nodup
    rw [kt, km, ka]
    decide

/-- The witness state satisfies the layout hypotheses of `backward_effect`. -/
theorem wGeom : (wBurnCall.toSignedBurnRequest (100, 100, 50) wBurnCur).BurnGeom wBurnState := by
  have same : AgreeAbove wBurnState wBurnState := fun _ _ => rfl
  obtain ⟨lt, lm, _⟩ := wSlotLens same
  exact wGeom_of wRoom lt lm wTokKeys.1 wMintKeys.1 wAuthProgKeys.1

/-- The hypotheses of `backward_effect` hold together with a real successful nonzero burn. The effect
    includes the full frame: every byte at or above the stack pointer outside the balance word and the
    supply word is unchanged, so the seed account is unchanged as a whole. -/
theorem splBurnSigned_nonzero_effect_witness :
    ∃ t, wBurnCall.run (100, 100, 50) wBurnCur wBurnState = .ok () t ∧
      (wBurnCall.toSignedBurnRequest (100, 100, 50) wBurnCur).BurnEffect wBurnState t := by
  obtain ⟨_, t, run, _⟩ := splBurnSigned_nonzero_fwd_ok_witness
  have noDelegate : wBurnState.readU32 (AccountView.dataPtr vTok + 72) ≠ 1 := by decide +kernel
  exact ⟨t, run, wBurnCall.backward_effect (100, 100, 50) wBurnCur wGeom rfl
    (fun _ h => noDelegate h.1) run⟩

end LeanSVM.Verify.DslCpiMintBurnTest

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslCpiMintBurnTest."
