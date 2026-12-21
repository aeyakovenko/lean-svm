import LeanSVM.Verify.DslSplMintBurnCore

/-!
# LeanSVM.Verify.DslSplMintBurn

High-level backward (soundness) and constructive forward execution theorems for declarative
SPL Token `MintTo` (op 7) and `Burn` (op 8) CPI effects (`lean-svm#143`), covering both:
- **PDA-signed `MintTo`** (e.g. Incentives Op 3 `tokenMintToSigned`),
- **PDA-signed `Burn`** (e.g. Reward #254 `tokenBurnSigned` / `pdaBurn_ok`), and
- **User-signed `MintTo` / `Burn`** (`signer = none`).

Mirrors `SplTransferCall` (`VerifiedCpiHandler`) and plugs directly into `CpiUpdate2.after` /
`VerifiedCpiHandler2.after` via `SplMintBurnCall.toAfter`.
-/

set_option autoImplicit false

namespace LeanSVM.Verify.DslSplMintBurn

open LeanSVM LeanSVM.CPI LeanSVM.Verify MathSpecs CpiInvokeAuto
open LeanSVM.Verify.ConstructiveTokenOpsAuto CpiSlotEffect
open LeanSVM.Verify.Query LeanSVM.Verify.TokenTransferAuto
open LeanSVM.Verify.DslMultiPda
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem)

/-! ### 1. `BurnReady` & `BurnReady.burned` (Exact Twin of `SignedMint.MintReady`) -/

/-- The two SPL `Burn` word updates (`src.amount - amt`, `mint.supply - amt`) before runtime write windows. -/
def burnUpdate (s : SvmState) (d m : CpiAccountInfo) (amount : UInt64) : Ptr → UInt8 :=
  memWriteU64 (memWriteU64 s.mem (d.dataPtr + 64) (s.readU64 (d.dataPtr + 64) - amount))
    (m.dataPtr + 36) (s.readU64 (m.dataPtr + 36) - amount)

/-- Checked SPL Token v1 `Burn` (op 8) fields and runtime admission on the staged CPI invocation
    `[dest(W), mint(W), auth(S)]` (owner authority path, no matching delegate). -/
structure BurnReady (u : SvmState) (call : CpiCallArgs)
    (d m a : CpiAccountInfo) (amount : UInt64) : Prop where
  defaultHandler : u.cpiHandler = defaultCpiHandler
  token          : isSplTokenV1Inv u.mem (call.inv u)
  resolve        : resolveDefaultCpiInfos u.mem (call.inv u) = some [d, m, a]
  geom           : ∃ vs, CpiCommitAuto.CpiSlotsGeom [d, m, a] vs
  passed         : d ∈ (call.inv u).infos ∧ m ∈ (call.inv u).infos
  destWrite      : cpiCalleeIsWritable u.mem (call.inv u) 0 d = true
  mintWrite      : cpiCalleeIsWritable u.mem (call.inv u) 1 m = true
  signed         : cpiCalleeIsSigner u.mem (call.inv u) 2 a = true
  destOwner      : memEq32 u.mem d.ownerPtr (call.inv u).progKeyPtr = true
  mintOwner      : memEq32 u.mem m.ownerPtr (call.inv u).progKeyPtr = true
  sizes          : d.dataLen = 165 ∧ m.dataLen = 82
  init           : u.mem (m.dataPtr + 45) = 1 ∧ u.mem (d.dataPtr + 108) = 1
  nonNative      : memReadU32 u.mem (d.dataPtr + 109) = 0
  destMint       : memEq32 u.mem d.dataPtr m.keyPtr = true
  owner          : memEq32 u.mem (d.dataPtr + 32) a.keyPtr = true
  noDelegate     : (memReadU32 u.mem (d.dataPtr + 72) == 1 &&
                     memEq32 u.mem (d.dataPtr + 76) a.keyPtr) = false
  debit          : amount.toNat ≤ (u.readU64 (d.dataPtr + 64)).toNat
  supply         : amount.toNat ≤ (u.readU64 (m.dataPtr + 36)).toNat
  runtime        : SignedMint.Admitted u call (burnUpdate u d m amount)

/-- Exact burn supply and source-balance decrements for a staged SPL Token v1 `Burn` invocation
    (exact twin of `SignedMint.MintReady.paid`, replacing Reward #254 `pdaBurn_ok`). -/
theorem BurnReady.burned {u : SvmState} {call : CpiCallArgs} {d m a : CpiAccountInfo} {amount : UInt64}
    (h : BurnReady u call d m a amount)
    (size : (call.inv u).dataLen = 9)
    (bytes : memReadBytes u.mem (call.inv u).dataPtr 9 = [8] ++ u64ToLeBytes amount) :
    ∃ t, SignedMint.invoke call u = .ok () t ∧ SignedCpiCallSpec call u t ∧
      (t.readU64 (m.dataPtr + 36)).toNat = (u.readU64 (m.dataPtr + 36)).toNat - amount.toNat ∧
      (t.readU64 (d.dataPtr + 64)).toNat = (u.readU64 (d.dataPtr + 64)).toNat - amount.toNat := by
  change u.mem (call.inv u).dataPtr :: memReadBytes u.mem ((call.inv u).dataPtr + 1) 8 =
    8 :: u64ToLeBytes amount at bytes
  rw [memReadBytes_8_eq_u64ToLeBytes] at bytes
  obtain ⟨op, data⟩ := List.cons.inj bytes
  have amt := u64ToLeBytes_injective data
  have ok := burn_handler_succeeds h.token (size.symm ▸ UInt64.le_refl 9) op h.resolve
    h.destWrite h.mintWrite h.signed h.destOwner h.mintOwner h.sizes.1 h.sizes.2
    h.init.1 h.init.2 h.nonNative h.destMint h.owner h.noDelegate
    (amt.symm ▸ h.debit) (amt.symm ▸ h.supply)
  rw [amt, ← h.defaultHandler] at ok
  obtain ⟨t, run, signed⟩ := h.runtime.exec ok
  have res : resolveCpiInfos u.mem (call.inv u) = some [d, m, a] := by
    have valid := h.resolve
    unfold resolveDefaultCpiInfos at valid
    split at valid
    · contradiction
    · rename_i bounds
      rw [resolveCpiInfos_eq_resolveDefaultCpiInfos _ _ (Bool.not_eq_true .. |>.mp bounds), h.resolve]
  obtain ⟨vs, geo⟩ := h.geom
  have dx := ownedSlot signed res geo (i := 0) (by simp) h.passed.1
    (cpiMetaAllowsWrite_of_calleeWritable _ _ _ _ h.destWrite) h.destOwner
  have mx := ownedSlot signed res geo (i := 1) (by simp) h.passed.2
    (cpiMetaAllowsWrite_of_calleeWritable _ _ _ _ h.mintWrite) h.mintOwner
  have dst := dx.word 64 (show 64 + 8 ≤ d.dataLen.toNat by simp [h.sizes.1])
  have src := mx.word 36 (show 36 + 8 ≤ m.dataLen.toNat by simp [h.sizes.2])
  have proposed : proposal call u = burnUpdate u d m amount := congrArg Prod.snd ok
  rw [proposed] at dst src
  have bounds (j : Nat) (hj : j < 3) :
      ([d, m, a][j]'hj).dataPtr.toNat + ([d, m, a][j]'hj).dataLen.toNat ≤ 2 ^ 64 := by
    have sh := geo.shape j hj
    rw [sh.ptrs.2.2.2.1]
    exact Nat.le_of_lt sh.accNW
  have db : d.dataPtr.toNat + d.dataLen.toNat ≤ 2 ^ 64 := bounds 0 (by decide)
  have mb : m.dataPtr.toNat + m.dataLen.toNat ≤ 2 ^ 64 := bounds 1 (by decide)
  rw [h.sizes.1] at db
  rw [h.sizes.2] at mb
  change d.dataPtr.toNat + 165 ≤ _ at db
  change m.dataPtr.toNat + 82 ≤ _ at mb
  have h64 : (64 : UInt64).toNat = 64 := rfl
  have h36 : (36 : UInt64).toNat = 36 := rfl
  have d64 : (d.dataPtr + 64).toNat = d.dataPtr.toNat + 64 := by
    rw [u64_add_toNat_noWrap (by omega), h64]
  have m36 : (m.dataPtr + 36).toNat = m.dataPtr.toNat + 36 := by
    rw [u64_add_toNat_noWrap (by omega), h36]
  have sep := (geo.disjoint 0 1 (by simp) (by simp) (by simp)).1
  have ds := (geo.shape 0 (by simp)).ptrs.2.2.2.1
  have ms := (geo.shape 1 (by simp)).ptrs.2.2.2.1
  simp only [List.getElem_cons_zero, List.getElem_cons_succ, h.sizes.1, h.sizes.2] at sep ds ms
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have dis : spansDisjoint (d.dataPtr + 64) 8 (m.dataPtr + 36) 8 := by
    unfold spansDisjoint
    rw [d64, m36, h8]
    rcases sep with hL | hR
    · left
      omega
    · right
      omega
  have both := twoWords (mem := u.mem) (u.readU64 (d.dataPtr + 64) - amount)
    (u.readU64 (m.dataPtr + 36) - amount) (by omega) (by omega) dis
  have hSubM : (u.readU64 (m.dataPtr + 36) - amount).toNat =
      (u.readU64 (m.dataPtr + 36)).toNat - amount.toNat := u64_sub_toNat_noWrap h.supply
  have hSubD : (u.readU64 (d.dataPtr + 64) - amount).toNat =
      (u.readU64 (d.dataPtr + 64)).toNat - amount.toNat := u64_sub_toNat_noWrap h.debit
  exact ⟨_, run, signed, (congrArg UInt64.toNat (src.trans both.2.1)).trans hSubM,
    (congrArg UInt64.toNat (dst.trans both.1)).trans hSubD⟩

/-! ### 2. Backward Soundness (`SplMintBurnCall.backward_ok_pda` & `backward_ok_user`) -/

private theorem invoke_ok_signedCall {call : CpiCallArgs} {u t : SvmState}
    (hOk : SignedMint.invoke call u = .ok () t) : SignedCpiCallSpec call u t := by
  unfold SignedMint.invoke at hOk
  rcases (bind_ok_iff ..).mp hOk with ⟨rc, s1, hSys, hReq⟩
  obtain ⟨hRc0, rfl⟩ := (require_ok_iff ..).mp hReq
  have hZ : rc = 0 := beq_iff_eq.mp hRc0
  subst hZ
  exact signedCall_of_run hSys

/-- **Backward soundness (`backward_ok_pda`)** for a PDA-signed `SplMintBurnCall` (`.mintTo` or `.burn`):
    whenever `c.run a slot b cur s = .ok () t` (equivalently `c.toAfter a slot b cur s = .ok () t`),
    extracts the exact staged `CpiInvokeSpec`, 9-byte `[op.opcode] ++ u64ToLeBytes amt` payload,
    verified `decodeSignerSeedGroup u.mem sigBuf ... = some (pda.seedBytes x)`, and
    `SignedCpiCallSpec L.call u t` (exact Agave CPI writeback & untouched-account frame). -/
theorem SplMintBurnCall.backward_ok_pda {ι α β : Type} {l : Nat} (c : SplMintBurnCall ι α β)
    (pda : PdaSpecN ι) (hSome : c.signer = some pda)
    (a : α) (slot : UInt64) (b : β) {x : Query.Inputs ι} {cur : Query.Cursor ι} {s t : SvmState}
    (hDec : Query.Decodes l x cur s) (hVal : pda.Valid x cur s.stackSp)
    (hRoom : STACK_MEM_LO.toNat + 712 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (mem : ∀ v ∈ mintBurnViews c.op (cur.slot c.mint) (cur.slot c.dest) (cur.slot c.auth), inAccMem v 88)
    (hOk : c.run a slot b cur s = .ok () t) :
    let sigBuf := s.stackSp - MULTI_PDA_FRAME
    let buf := sigBuf - 272
    let L := mintBurnLayout buf c.op (cur.slot c.mint) (cur.slot c.dest) (cur.slot c.auth)
      (sigBuf + MULTI_PDA_SIGNERS_OFF) 1
    ∃ sSig u,
      CpiInvokeSpec sSig u L.call (cur.slot c.tokProg) ⟨buf + 256, 9⟩ L.entries L.views ∧
      CpiScratchFrame buf sigBuf sSig u ∧ CpiStaging.CfgKept sSig u ∧
      memReadBytes u.mem (L.call.inv u).dataPtr 9 = [c.op.opcode] ++ u64ToLeBytes (c.amount a slot b) ∧
      decodeSignerSeedGroup u.mem sigBuf pda.allSeeds.length = some (pda.seedBytes x) ∧
      MemStackOr s u (fun _ => False) ∧
      SignedCpiCallSpec L.call u t := by
  intro sigBuf buf L
  obtain ⟨sSig, u, _, wire, hScr, hCfg, hBytes, _, _, hDecG, hStk, hRun⟩ :=
    c.stage_pda pda hSome a slot b hDec hVal hRoom mem
  rw [hRun] at hOk
  exact ⟨sSig, u, wire, hScr, hCfg, hBytes, hDecG, hStk, invoke_ok_signedCall hOk⟩

/-- **Backward soundness (`backward_ok_user`)** for a user-signed `SplMintBurnCall` (`signer = none`). -/
theorem SplMintBurnCall.backward_ok_user {ι α β : Type} (c : SplMintBurnCall ι α β)
    (hNone : c.signer = none) (a : α) (slot : UInt64) (b : β) {cur : Query.Cursor ι} {s t : SvmState}
    (room : StackRoom s 272) (hNz : 272 < s.stackSp)
    (mem : ∀ v ∈ mintBurnViews c.op (cur.slot c.mint) (cur.slot c.dest) (cur.slot c.auth), inAccMem v 88)
    (hOk : c.run a slot b cur s = .ok () t) :
    let buf := s.stackSp - 272
    let L := mintBurnLayout buf c.op (cur.slot c.mint) (cur.slot c.dest) (cur.slot c.auth) 0 0
    ∃ u,
      CpiInvokeSpec s u L.call (cur.slot c.tokProg) ⟨buf + 256, 9⟩ L.entries L.views ∧
      CpiScratchFrame buf s.stackSp s u ∧ CpiStaging.CfgKept s u ∧
      memReadBytes u.mem (L.call.inv u).dataPtr 9 = [c.op.opcode] ++ u64ToLeBytes (c.amount a slot b) ∧
      SignedCpiCallSpec L.call u t := by
  intro buf L
  obtain ⟨u, wire, hScr, hCfg, hBytes, hRun⟩ := c.stage_user hNone a slot b cur s room hNz mem
  rw [hRun] at hOk
  exact ⟨u, wire, hScr, hCfg, hBytes, invoke_ok_signedCall hOk⟩

/-! ### 3. Constructive Forward Execution (`fwd_ok_mintTo_pda`, `fwd_ok_burn_pda`, `fwd_ok_pda`) -/

/-- **Constructive forward execution for PDA-signed `MintTo`** (Incentives Op 3):
    executes `c.run` (equivalently `c.toAfter`) end-to-end on the real stack + `defaultCpiHandler`,
    proving exact supply and recipient balance increments (`+ amt`), valid PDA signer seeds,
    and `SignedCpiCallSpec` frame! -/
theorem SplMintBurnCall.fwd_ok_mintTo_pda {ι α β : Type} {l : Nat} (c : SplMintBurnCall ι α β)
    (hOp : c.op = .mintTo) (pda : PdaSpecN ι) (hSome : c.signer = some pda)
    (a : α) (slot : UInt64) (b : β) {x : Query.Inputs ι} {cur : Query.Cursor ι} {s : SvmState}
    (hDec : Query.Decodes l x cur s) (hVal : pda.Valid x cur s.stackSp)
    (hRoom : STACK_MEM_LO.toNat + 712 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (mem : ∀ v ∈ mintBurnViews c.op (cur.slot c.mint) (cur.slot c.dest) (cur.slot c.auth), inAccMem v 88)
    (m d authInfo : CpiAccountInfo)
    (hReady : ∀ u,
      let sigBuf := s.stackSp - MULTI_PDA_FRAME
      let buf := sigBuf - 272
      let L := mintBurnLayout buf c.op (cur.slot c.mint) (cur.slot c.dest) (cur.slot c.auth)
        (sigBuf + MULTI_PDA_SIGNERS_OFF) 1
      (∃ sSig, CpiInvokeSpec sSig u L.call (cur.slot c.tokProg) ⟨buf + 256, 9⟩ L.entries L.views ∧
        CpiScratchFrame buf sigBuf sSig u ∧ CpiStaging.CfgKept sSig u ∧
        decodeSignerSeedGroup u.mem sigBuf pda.allSeeds.length = some (pda.seedBytes x) ∧
        MemStackOr s u (fun _ => False)) →
      SignedMint.MintReady u L.call m d authInfo (c.amount a slot b)) :
    let sigBuf := s.stackSp - MULTI_PDA_FRAME
    let buf := sigBuf - 272
    let L := mintBurnLayout buf c.op (cur.slot c.mint) (cur.slot c.dest) (cur.slot c.auth)
      (sigBuf + MULTI_PDA_SIGNERS_OFF) 1
    ∃ u t,
      c.run a slot b cur s = .ok () t ∧
      SignedCpiCallSpec L.call u t ∧
      decodeSignerSeedGroup u.mem sigBuf pda.allSeeds.length = some (pda.seedBytes x) ∧
      MemStackOr s u (fun _ => False) ∧
      (t.readU64 (m.dataPtr + 36)).toNat = (u.readU64 (m.dataPtr + 36)).toNat + (c.amount a slot b).toNat ∧
      (t.readU64 (d.dataPtr + 64)).toNat = (u.readU64 (d.dataPtr + 64)).toNat + (c.amount a slot b).toNat := by
  intro sigBuf buf L
  obtain ⟨sSig, u, _, wire, hScr, hCfg, hBytes, _, _, hDecG, hStk, hRun⟩ :=
    c.stage_pda pda hSome a slot b hDec hVal hRoom mem
  have hR := hReady u ⟨sSig, wire, hScr, hCfg, hDecG, hStk⟩
  have hSz : (L.call.inv u).dataLen = 9 := wire.dataLen
  have hOpCode : c.op.opcode = 7 := by
    rw [hOp]
    rfl
  rw [hOpCode] at hBytes
  obtain ⟨t, hInvOk, hSigned, hSup, hBal⟩ := hR.paid hSz hBytes
  exact ⟨u, t, hRun.trans hInvOk, hSigned, hDecG, hStk, hSup, hBal⟩

/-- **Constructive forward execution for PDA-signed `Burn`** (Reward #254 `pdaBurn_ok`):
    executes `c.run` (equivalently `c.toAfter`) end-to-end on the real stack + `defaultCpiHandler`,
    proving exact supply and source-escrow balance decrements (`- amt`), valid PDA signer seeds,
    and `SignedCpiCallSpec` frame! -/
theorem SplMintBurnCall.fwd_ok_burn_pda {ι α β : Type} {l : Nat} (c : SplMintBurnCall ι α β)
    (hOp : c.op = .burn) (pda : PdaSpecN ι) (hSome : c.signer = some pda)
    (a : α) (slot : UInt64) (b : β) {x : Query.Inputs ι} {cur : Query.Cursor ι} {s : SvmState}
    (hDec : Query.Decodes l x cur s) (hVal : pda.Valid x cur s.stackSp)
    (hRoom : STACK_MEM_LO.toNat + 712 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (mem : ∀ v ∈ mintBurnViews c.op (cur.slot c.mint) (cur.slot c.dest) (cur.slot c.auth), inAccMem v 88)
    (d m authInfo : CpiAccountInfo)
    (hReady : ∀ u,
      let sigBuf := s.stackSp - MULTI_PDA_FRAME
      let buf := sigBuf - 272
      let L := mintBurnLayout buf c.op (cur.slot c.mint) (cur.slot c.dest) (cur.slot c.auth)
        (sigBuf + MULTI_PDA_SIGNERS_OFF) 1
      (∃ sSig, CpiInvokeSpec sSig u L.call (cur.slot c.tokProg) ⟨buf + 256, 9⟩ L.entries L.views ∧
        CpiScratchFrame buf sigBuf sSig u ∧ CpiStaging.CfgKept sSig u ∧
        decodeSignerSeedGroup u.mem sigBuf pda.allSeeds.length = some (pda.seedBytes x) ∧
        MemStackOr s u (fun _ => False)) →
      BurnReady u L.call d m authInfo (c.amount a slot b)) :
    let sigBuf := s.stackSp - MULTI_PDA_FRAME
    let buf := sigBuf - 272
    let L := mintBurnLayout buf c.op (cur.slot c.mint) (cur.slot c.dest) (cur.slot c.auth)
      (sigBuf + MULTI_PDA_SIGNERS_OFF) 1
    ∃ u t,
      c.run a slot b cur s = .ok () t ∧
      SignedCpiCallSpec L.call u t ∧
      decodeSignerSeedGroup u.mem sigBuf pda.allSeeds.length = some (pda.seedBytes x) ∧
      MemStackOr s u (fun _ => False) ∧
      (t.readU64 (m.dataPtr + 36)).toNat = (u.readU64 (m.dataPtr + 36)).toNat - (c.amount a slot b).toNat ∧
      (t.readU64 (d.dataPtr + 64)).toNat = (u.readU64 (d.dataPtr + 64)).toNat - (c.amount a slot b).toNat := by
  intro sigBuf buf L
  obtain ⟨sSig, u, _, wire, hScr, hCfg, hBytes, _, _, hDecG, hStk, hRun⟩ :=
    c.stage_pda pda hSome a slot b hDec hVal hRoom mem
  have hR := hReady u ⟨sSig, wire, hScr, hCfg, hDecG, hStk⟩
  have hSz : (L.call.inv u).dataLen = 9 := wire.dataLen
  have hOpCode : c.op.opcode = 8 := by
    rw [hOp]
    rfl
  rw [hOpCode] at hBytes
  obtain ⟨t, hInvOk, hSigned, hSup, hBal⟩ := hR.burned hSz hBytes
  exact ⟨u, t, hRun.trans hInvOk, hSigned, hDecG, hStk, hSup, hBal⟩

/-- **Constructive forward execution for user-signed `MintTo`** (`signer = none`). -/
theorem SplMintBurnCall.fwd_ok_mintTo_user {ι α β : Type} (c : SplMintBurnCall ι α β)
    (hOp : c.op = .mintTo) (hNone : c.signer = none)
    (a : α) (slot : UInt64) (b : β) {cur : Query.Cursor ι} {s : SvmState}
    (room : StackRoom s 272) (hNz : 272 < s.stackSp)
    (mem : ∀ v ∈ mintBurnViews c.op (cur.slot c.mint) (cur.slot c.dest) (cur.slot c.auth), inAccMem v 88)
    (m d authInfo : CpiAccountInfo)
    (hReady : ∀ u,
      let buf := s.stackSp - 272
      let L := mintBurnLayout buf c.op (cur.slot c.mint) (cur.slot c.dest) (cur.slot c.auth) 0 0
      CpiInvokeSpec s u L.call (cur.slot c.tokProg) ⟨buf + 256, 9⟩ L.entries L.views →
      CpiScratchFrame buf s.stackSp s u → CpiStaging.CfgKept s u →
      SignedMint.MintReady u L.call m d authInfo (c.amount a slot b)) :
    let buf := s.stackSp - 272
    let L := mintBurnLayout buf c.op (cur.slot c.mint) (cur.slot c.dest) (cur.slot c.auth) 0 0
    ∃ u t,
      c.run a slot b cur s = .ok () t ∧
      SignedCpiCallSpec L.call u t ∧
      (t.readU64 (m.dataPtr + 36)).toNat = (u.readU64 (m.dataPtr + 36)).toNat + (c.amount a slot b).toNat ∧
      (t.readU64 (d.dataPtr + 64)).toNat = (u.readU64 (d.dataPtr + 64)).toNat + (c.amount a slot b).toNat := by
  intro buf L
  obtain ⟨u, wire, hScr, hCfg, hBytes, hRun⟩ := c.stage_user hNone a slot b cur s room hNz mem
  have hR := hReady u wire hScr hCfg
  have hSz : (L.call.inv u).dataLen = 9 := wire.dataLen
  have hOpCode : c.op.opcode = 7 := by
    rw [hOp]
    rfl
  rw [hOpCode] at hBytes
  obtain ⟨t, hInvOk, hSigned, hSup, hBal⟩ := hR.paid hSz hBytes
  exact ⟨u, t, hRun.trans hInvOk, hSigned, hSup, hBal⟩

/-- **Constructive forward execution for user-signed `Burn`** (`signer = none`). -/
theorem SplMintBurnCall.fwd_ok_burn_user {ι α β : Type} (c : SplMintBurnCall ι α β)
    (hOp : c.op = .burn) (hNone : c.signer = none)
    (a : α) (slot : UInt64) (b : β) {cur : Query.Cursor ι} {s : SvmState}
    (room : StackRoom s 272) (hNz : 272 < s.stackSp)
    (mem : ∀ v ∈ mintBurnViews c.op (cur.slot c.mint) (cur.slot c.dest) (cur.slot c.auth), inAccMem v 88)
    (d m authInfo : CpiAccountInfo)
    (hReady : ∀ u,
      let buf := s.stackSp - 272
      let L := mintBurnLayout buf c.op (cur.slot c.mint) (cur.slot c.dest) (cur.slot c.auth) 0 0
      CpiInvokeSpec s u L.call (cur.slot c.tokProg) ⟨buf + 256, 9⟩ L.entries L.views →
      CpiScratchFrame buf s.stackSp s u → CpiStaging.CfgKept s u →
      BurnReady u L.call d m authInfo (c.amount a slot b)) :
    let buf := s.stackSp - 272
    let L := mintBurnLayout buf c.op (cur.slot c.mint) (cur.slot c.dest) (cur.slot c.auth) 0 0
    ∃ u t,
      c.run a slot b cur s = .ok () t ∧
      SignedCpiCallSpec L.call u t ∧
      (t.readU64 (m.dataPtr + 36)).toNat = (u.readU64 (m.dataPtr + 36)).toNat - (c.amount a slot b).toNat ∧
      (t.readU64 (d.dataPtr + 64)).toNat = (u.readU64 (d.dataPtr + 64)).toNat - (c.amount a slot b).toNat := by
  intro buf L
  obtain ⟨u, wire, hScr, hCfg, hBytes, hRun⟩ := c.stage_user hNone a slot b cur s room hNz mem
  have hR := hReady u wire hScr hCfg
  have hSz : (L.call.inv u).dataLen = 9 := wire.dataLen
  have hOpCode : c.op.opcode = 8 := by
    rw [hOp]
    rfl
  rw [hOpCode] at hBytes
  obtain ⟨t, hInvOk, hSigned, hSup, hBal⟩ := hR.burned hSz hBytes
  exact ⟨u, t, hRun.trans hInvOk, hSigned, hSup, hBal⟩

end LeanSVM.Verify.DslSplMintBurn
