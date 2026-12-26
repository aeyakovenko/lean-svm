/-
  LeanSVM.Verify.TxCpiWallAuto: Direct-mode CPI write-wall slot bridge and `commitTx` wrappers.
-/
import LeanSVM.Verify.TxCpiFrameAuto
import LeanSVM.Verify.TxCommitAuto

set_option autoImplicit false

namespace LeanSVM.Verify.TxCpiWallAuto

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.MathSpecs LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.CpiCallerFrame LeanSVM.Verify.CpiCallerTransport LeanSVM.Verify.LinkedCpiAuto
open LeanSVM.Verify.AgaveAuto LeanSVM.Verify.TxCpiFrameAuto LeanSVM.Verify.TxCommitAuto

/-! ### 1. Direct-Mode CPI Write-Wall & Slot-Call Readiness -/

/-- Upper bound on the runtime's CPI writeback window for `info`. -/
def InWindow (s : SvmState) (inv : CpiInvocation) (info : CpiAccountInfo) (x : Ptr) : Prop :=
  x - info.lamportsPtr < 8 ∨
    ((memEq32 s.mem info.ownerPtr inv.progKeyPtr = true ∨ cpiModeOf s inv = .committed) ∧
      (x - info.ownerPtr < 32 ∨ x - (info.infoPtr + 16) < 8 ∨ x - (info.lamportsPtr + 8) < 8 ∨
        x - info.dataPtr < cpiWritebackDataLen info.dataLen
          (memReadU64 (s.cpiHandler s.mem inv).2 (info.infoPtr + 16))))

private theorem committed_of_beq {m : CpiWritebackMode} (h : (m == .committed) = true) : m = .committed := by
  cases m with | direct => cases h | committed => rfl

/-- Universal CPI write wall for any `cpiHandler`. -/
theorem cpi_wall {ip ap al sp sl rc : UInt64} {s t : SvmState}
    (run : sysInvokeSignedC ip ap al sp sl s = .ok rc t) {x : Ptr} (hx : t.mem x ≠ s.mem x) :
    ∃ info ∈ cpiActiveInfos s.mem (CpiCallArgs.inv ⟨ip, ap, al, sp, sl⟩ s), cpiAccountInfoPinned info = true ∧
      cpiMetaAllowsWrite s.mem (CpiCallArgs.inv ⟨ip, ap, al, sp, sl⟩ s) info = true ∧
      InWindow s (CpiCallArgs.inv ⟨ip, ap, al, sp, sl⟩ s) info x := by
  let inv := CpiCallArgs.inv ⟨ip, ap, al, sp, sl⟩ s
  have valid := sysInvokeSignedC_account_infos_valid ip ap al sp sl s t rc run
  have keep := (sysInvokeSignedC_preserves_non_writable ip ap al sp sl s t rc run).2 x
  cases hw : cpiAddrWritable s.mem (s.cpiHandler s.mem inv).2 inv x (cpiModeOf s inv) with
  | false => exact absurd (keep hw) hx
  | true =>
    obtain ⟨info, hmem, hacc⟩ := List.any_eq_true.mp hw
    refine ⟨info, hmem, List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).1 info hmem, ?_⟩
    unfold cpiAccountWritable cpiWriteWindowOf at hacc
    cases hm : cpiMetaAllowsWrite s.mem inv info with
    | false => simp [hm] at hacc
    | true =>
      refine ⟨rfl, ?_⟩
      simp only [hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, CpiWriteWindow.contains, Bool.or_eq_true,
        Bool.and_eq_true, decide_eq_true_eq] at hacc
      rcases hacc with lam | ⟨own, cells⟩
      · exact Or.inl lam
      · simp only [own.symm, ↓reduceIte] at cells
        refine Or.inr ⟨own.imp id committed_of_beq, ?_⟩
        rcases cells with (owner | ⟨-, lenInfo | lenSlot⟩) | data
        · exact Or.inl owner
        · exact Or.inr (Or.inl lenInfo)
        · exact Or.inr (Or.inr (Or.inl lenSlot))
        · exact Or.inr (Or.inr (Or.inr data))

theorem direct_of_unlinked {s : SvmState} (h : s.linkedCalleeProgs = []) (inv : CpiInvocation) :
    cpiModeOf s inv = .direct := by simp only [cpiModeOf, h, List.contains_nil, Bool.false_eq_true, ↓reduceIte]

/-- Direct-mode CPI write wall when `s.linkedCalleeProgs = []`. -/
theorem cpi_wall_direct {ip ap al sp sl rc : UInt64} {s t : SvmState}
    (run : sysInvokeSignedC ip ap al sp sl s = .ok rc t) (unlinked : s.linkedCalleeProgs = []) {x : Ptr}
    (hx : t.mem x ≠ s.mem x) :
    ∃ info ∈ cpiActiveInfos s.mem (CpiCallArgs.inv ⟨ip, ap, al, sp, sl⟩ s), cpiAccountInfoPinned info = true ∧
      cpiMetaAllowsWrite s.mem (CpiCallArgs.inv ⟨ip, ap, al, sp, sl⟩ s) info = true ∧
      (x - info.lamportsPtr < 8 ∨
        (memEq32 s.mem info.ownerPtr (CpiCallArgs.inv ⟨ip, ap, al, sp, sl⟩ s).progKeyPtr = true ∧
          InWindow s (CpiCallArgs.inv ⟨ip, ap, al, sp, sl⟩ s) info x)) := by
  obtain ⟨info, hmem, pin, wr, lam | ⟨own | com, cells⟩⟩ := cpi_wall run hx
  · exact ⟨info, hmem, pin, wr, Or.inl lam⟩
  · exact ⟨info, hmem, pin, wr, Or.inr ⟨own, Or.inr ⟨Or.inl own, cells⟩⟩⟩
  · cases (direct_of_unlinked unlinked (CpiCallArgs.inv ⟨ip, ap, al, sp, sl⟩ s)).symm.trans com

/-- A successful return may refresh an existing baseline. It preserves all caller configuration. -/
theorem cpi_keeps_cfg {ip ap al sp sl rc : UInt64} {s t : SvmState}
    (run : sysInvokeSignedC ip ap al sp sl s = .ok rc t) : t.stackSp = s.stackSp ∧ CfgEq s t := by
  unfold sysInvokeSignedC at run
  split at run
  · cases run
  · dsimp only at run
    iterate 6
      split at run
      · cases run
    cases run
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    dsimp only
    split
    · exact Eq.symm (by assumption)
    · rfl

theorem cpi_keeps_meta {ip ap al sp sl rc : UInt64} {s t : SvmState}
    (run : sysInvokeSignedC ip ap al sp sl s = .ok rc t) :
    t.stackSp = s.stackSp ∧ t.callerSlotPrivileges = s.callerSlotPrivileges ∧
      t.callerSlots = s.callerSlots ∧ t.linkedCalleeProgs = s.linkedCalleeProgs :=
  let ⟨sp, cfg⟩ := cpi_keeps_cfg run
  ⟨sp, cfg.privileges, cfg.lengths, cfg.linked⟩

/-- Proposed callee memory leaves every forwarded info's `owner` and `dataLen` cell unchanged. -/
def CoreHeadersPreserved (mem prop : Ptr → UInt8) (inv : CpiInvocation) : Prop :=
  ∀ info ∈ inv.infos, memEqRange mem prop info.ownerPtr 32 ∧ memEqRange mem prop (info.lamportsPtr + 8) 8

/-- Proposed callee memory leaves data of `sz`-byte infos disjoint from `dirty` unchanged. -/
def DisjointSlotDataKept (sz : UInt64) (mem prop : Ptr → UInt8) (inv : CpiInvocation)
    (dirty : List CpiAccountInfo) : Prop :=
  ∀ o ∈ inv.infos, o.dataLen = sz →
    (∀ d ∈ dirty, ∀ x, inSpanNat d.dataPtr d.dataLen.toNat x → ¬ inSpanNat o.dataPtr sz.toNat x) →
    memEqRange mem prop o.dataPtr sz

/-- Slot-indexed readiness witness for a `sysInvokeSignedC` call on a serialized transaction. -/
structure CpiSlotCallReady (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (progId : Pubkey) (hCpi : VerifyCpiHandler) (linked : List (List UInt8)) (s : SvmState)
    (callee : Pubkey) (call : CpiCallArgs) (slots : Nat → Nat) : Prop where
  txInv : TxInv c ms sg ix progId hCpi linked s
  prog : memReadPubkey s.mem (call.inv s).progKeyPtr = callee
  slotValid : ∀ k < call.infosLen.toNat,
    ∃ hk : slots k < ms.length, ((txAccSpecs c ms sg)[slots k]'(txAcc_len hk)).isDup = false ∧
      (∀ k' < k, slots k' ≠ slots k) ∧
      ∃ m0 info,
        (decodeCpiMetas s.mem (call.inv s).metasPtr (call.inv s).metasLen.toNat)[k]? = some m0 ∧
        (call.inv s).infos[k]? = some info ∧
        let p := accPtr ACC_MEM_LO (txAccSpecs c ms sg) (slots k)
        info.infoPtr.toNat + 56 ≤ STACK_MEM_HI.toNat ∧ info.keyPtr = AccountView.keyPtr p ∧
        info.lamportsPtr = p + 72 ∧ info.ownerPtr = AccountView.ownerPtr p ∧
        info.dataPtr = AccountView.dataPtr p ∧ info.dataLen = s.readU64 (p + 80) ∧
        m0.pubkeyPtr = AccountView.keyPtr p

theorem cpiCallArgs_info_bound {call : CpiCallArgs} {s : SvmState} {info : CpiAccountInfo}
    (h : info ∈ (call.inv s).infos) : ∃ k < call.infosLen.toNat, (call.inv s).infos[k]? = some info := by
  obtain ⟨k, hk, hGet⟩ := List.getElem_of_mem h
  have hLen : (call.inv s).infos.length = call.infosLen.toNat :=
    decodeCpiInfos_length s.mem call.infosPtr call.infosLen.toNat
  exact ⟨k, hLen ▸ hk, (List.getElem?_eq_getElem hk).trans (congrArg some hGet)⟩

private theorem inSpan_lamports8 {x lp p : Ptr} (hLP : lp = p + 72)
    (h72 : (p + 72).toNat = p.toNat + 72) (hNW : p.toNat + 88 < 2 ^ 64) (hL8 : x - (lp + 8) < 8) :
    inSpan (lp + 8) 8 x := by
  have hLP72 : lp.toNat = p.toNat + 72 := (congrArg UInt64.toNat hLP).trans h72
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hLP8 : (lp + 8).toNat = p.toNat + 80 := (u64_add_toNat_noWrap (by omega)).trans (by omega)
  exact (WSpan.iff_inSpan (by omega)).mp (Rec.iff_sub.mpr (UInt64.lt_iff_toNat_lt.mp hL8))

/-! ### 2. Slot-Indexed Direct-Mode CPI Bridge & Writable Readback -/

section SlotBridge
variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
  {progId callee : Pubkey} {hCpi : VerifyCpiHandler} {linked : List (List UInt8)}
  {s post : SvmState} {call : CpiCallArgs} {slots : Nat → Nat}

/-- Any byte changed by a direct-mode `sysInvokeSignedC` falls in a mapped caller slot window. -/
theorem cpi_changed_byte_of_slots {x}
    (hR : CpiSlotCallReady c ms sg ix progId hCpi linked s callee call slots) (hUnl : s.linkedCalleeProgs = [])
    (hRun : sysInvokeSignedC call.ixPtr call.infosPtr call.infosLen call.seedsPtr call.seedsLen s = .ok 0 post)
    (hx : post.mem x ≠ s.mem x) :
    ∃ k < call.infosLen.toNat, ∃ hk : slots k < ms.length,
      let j := slots k
      let p := accPtr ACC_MEM_LO (txAccSpecs c ms sg) j
      ∃ m0 info,
        (decodeCpiMetas s.mem (call.inv s).metasPtr (call.inv s).metasLen.toNat)[k]? = some m0 ∧
        (call.inv s).infos[k]? = some info ∧
        info ∈ cpiActiveInfos s.mem (call.inv s) ∧ cpiMetaAllowsWrite s.mem (call.inv s) info = true ∧
        ((x.toNat < STACK_MEM_HI.toNat ∧ x - (info.infoPtr + 16) < 8) ∨
         (p.toNat + 72 ≤ x.toNat ∧ x.toNat < p.toNat + 80) ∨
         (memEq32 s.mem info.ownerPtr (call.inv s).progKeyPtr = true ∧ post.mem x = proposal call s x ∧
           ((p.toNat + 40 ≤ x.toNat ∧ x.toNat < p.toNat + 72) ∨
            (p.toNat + 80 ≤ x.toNat ∧ x.toNat < p.toNat + 88 ∧ x - (info.lamportsPtr + 8) < 8) ∨
            (p.toNat + 88 ≤ x.toNat ∧
              x.toNat < p.toNat + 88 + (c.acctOrEmpty (ms[j]'hk).key).data.size + 10240)))) := by
  obtain ⟨info, hMem, -, hMAW, hWall⟩ := cpi_wall_direct hRun hUnl hx
  obtain ⟨k, hK, hGet⟩ := cpiCallArgs_info_bound (cpiActiveInfos_mem hMem)
  obtain ⟨hk, hnd, -, m0, info', hM0, hGet', hI56, hKP, hLP, hOP, hDP, hDL, _⟩ := hR.slotValid k hK
  rw [hGet] at hGet'
  cases hGet'
  have hF := hR.txInv.slotHdrFacts hk hnd
  have hProp : post.mem x = proposal call s x := by
    have hc := (signedCall_of_run hRun).writeback x
    by_cases hw : cpiAddrWritable s.mem (proposal call s) (call.inv s) x (cpiModeOf s (call.inv s)) = true
    · rwa [hw, ite_eq_left rfl] at hc
    · rw [ite_eq_right hw] at hc
      exact absurd hc hx
  refine ⟨k, hK, hk, m0, info, hM0, hGet, hMem, hMAW, ?_⟩
  have hSlotLt := hF.slot_lt
  have hSH := STACK_MEM_HI.toNat_lt
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have ofSub {b : Ptr} {n : Nat} (hnw : b.toNat + n ≤ 2 ^ 64) (h : (x - b).toNat < n) :
      b.toNat ≤ x.toNat ∧ x.toNat < b.toNat + n :=
    (WSpan.iff_inSpanNat hnw).mp (Rec.iff_sub.mpr h)
  have hLP72 : info.lamportsPtr.toNat = (accPtr ACC_MEM_LO (txAccSpecs c ms sg) (slots k)).toNat + 72 :=
    (congrArg UInt64.toNat hLP).trans hF.off72
  have ofLam : x - info.lamportsPtr < 8 →
      (accPtr ACC_MEM_LO (txAccSpecs c ms sg) (slots k)).toNat + 72 ≤ x.toNat ∧
      x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c ms sg) (slots k)).toNat + 80 := fun hLam => by
    have hB := ofSub (by omega) (UInt64.lt_iff_toNat_lt.mp hLam)
    exact ⟨by omega, by omega⟩
  rcases hWall with hLam | ⟨hOwn, hIn⟩
  · exact .inr (.inl (ofLam hLam))
  · rcases hIn with hLam | ⟨-, hCells⟩
    · exact .inr (.inl (ofLam hLam))
    · rcases hCells with hO | hS | hD | hData
      · have : (32 : UInt64).toNat = 32 := rfl
        have hOP40 : info.ownerPtr.toNat = (accPtr ACC_MEM_LO (txAccSpecs c ms sg) (slots k)).toNat + 40 :=
          (congrArg UInt64.toNat hOP).trans hF.off40
        have hB := ofSub (by omega) (UInt64.lt_iff_toNat_lt.mp hO)
        exact .inr (.inr ⟨hOwn, hProp, .inl ⟨by omega, by omega⟩⟩)
      · have : (16 : UInt64).toNat = 16 := rfl
        have hIP16 := u64_add_toNat_noWrap (a := info.infoPtr) (b := 16) (by omega)
        have hB := ofSub (by omega) (UInt64.lt_iff_toNat_lt.mp hS)
        exact .inl ⟨by omega, hS⟩
      · have hLP8 : (info.lamportsPtr + 8).toNat = (accPtr ACC_MEM_LO (txAccSpecs c ms sg) (slots k)).toNat + 80 :=
          (u64_add_toNat_noWrap (a := info.lamportsPtr) (b := 8) (by omega)).trans (by omega)
        have hB := ofSub (by omega) (UInt64.lt_iff_toNat_lt.mp hD)
        exact .inr (.inr ⟨hOwn, hProp, .inr (.inl ⟨by omega, by omega, hD⟩)⟩)
      · have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
        have hDLt := (congrArg UInt64.toNat hDL).trans hF.dataLen_toNat
        have hAdd : (info.dataLen + ABI.maxPermittedDataIncrease).toNat = info.dataLen.toNat + 10240 :=
          u64_add_toNat_noWrap (a := info.dataLen) (b := ABI.maxPermittedDataIncrease) (by omega)
        have hNW : info.dataLen ≤ info.dataLen + ABI.maxPermittedDataIncrease :=
          UInt64.le_iff_toNat_le.mpr (by omega)
        have hDataLt := Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp hData)
          (UInt64.le_iff_toNat_le.mp (cpiWritebackDataLen_le hNW))
        rw [hAdd, hDLt] at hDataLt
        have hDP88 : info.dataPtr.toNat = (accPtr ACC_MEM_LO (txAccSpecs c ms sg) (slots k)).toNat + 88 :=
          (congrArg UInt64.toNat hDP).trans hF.off88
        have hB := ofSub (by omega) hDataLt
        exact .inr (.inr ⟨hOwn, hProp, .inr (.inr ⟨by omega, by omega⟩)⟩)

/-- A direct-mode CPI preserving core headers preserves `TxInv`. -/
theorem cpi_preserves_txInv
    (hR : CpiSlotCallReady c ms sg ix progId hCpi linked s callee call slots) (hUnl : s.linkedCalleeProgs = [])
    (hRun : sysInvokeSignedC call.ixPtr call.infosPtr call.infosLen call.seedsPtr call.seedsLen s = .ok 0 post)
    (hHdrs : CoreHeadersPreserved s.mem (proposal call s) (call.inv s)) : TxInv c ms sg ix progId hCpi linked post := by
  have ⟨hSp, hCfg⟩ := cpi_keeps_cfg hRun
  refine ⟨hR.txInv.bounds, hSp ▸ hR.txInv.hi, hR.txInv.cfg.trans hCfg, fun x hx => ?_⟩
  by_cases hNe : post.mem x = s.mem x
  · exact hNe.trans (hR.txInv.hdr x hx)
  · exfalso
    obtain ⟨k, hKL, hk, _, info, -, hGet, hMem, -, hBnd⟩ := cpi_changed_byte_of_slots hR hUnl hRun hNe
    have hnd := (hR.slotValid k hKL).2.1
    have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have := CallerHeaderByte.input_le hR.txInv.valid0 hx
    rcases hBnd with ⟨hLt, -⟩ | ⟨hL, hH⟩ | ⟨-, hPE, hO | ⟨-, -, hL8⟩ | ⟨hL, hH⟩⟩
    · omega
    · exact absurd hx (CallerHeaderByte.not_body hR.txInv.valid0 (txAcc_len hk) hnd (.inl ⟨by omega, hH⟩))
    · exact absurd hx (CallerHeaderByte.not_body hR.txInv.valid0 (txAcc_len hk) hnd (.inl ⟨hO.1, by omega⟩))
    · have hF := hR.txInv.slotHdrFacts hk hnd
      have hSlotLt := hF.slot_lt
      obtain ⟨-, -, -, _, info', -, hG', -, -, hLP, -⟩ := hR.slotValid k hKL
      rw [hGet] at hG'
      cases hG'
      exact hNe (hPE.trans ((hHdrs info (cpiActiveInfos_mem hMem)).2 x
        (inSpan_lamports8 hLP hF.off72 (by omega) hL8)).symm)
    · have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      have hNW := (serializeTx_slot_info c ms sg ix progId hR.txInv.bounds hk hnd).2.1
      have hDL := (txAccSpecs_nonDup_fields c ms sg hk hnd).2.2.2.2.2.2
      have hDLn : ((txAccSpecs c ms sg)[slots k]'(txAcc_len hk)).dataLen.toNat =
          (c.acctOrEmpty (ms[slots k]'hk).key).data.size := by
        rw [hDL, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      exact absurd hx (CallerHeaderByte.not_body hR.txInv.valid0 (txAcc_len hk) hnd (.inr ⟨hL, by omega⟩))

theorem slot_span_disjoint (hB : AgaveTxBounds c ms sg ix)
    {j kp : Nat} (hj : j < ms.length) (hk : kp < ms.length)
    (hjnd : ((txAccSpecs c ms sg)[j]'(txAcc_len hj)).isDup = false)
    (hknd : ((txAccSpecs c ms sg)[kp]'(txAcc_len hk)).isDup = false) (hne : j ≠ kp) {x : Ptr}
    (hX1 : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat + 40 ≤ x.toNat ∧
      x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat + 88 +
        (c.acctOrEmpty (ms[j]'hj).key).data.size + 10240)
    (hX2 : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) kp).toNat + 40 ≤ x.toNat ∧
      x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c ms sg) kp).toNat + 88 +
        (c.acctOrEmpty (ms[kp]'hk).key).data.size) : False := by
  have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  exact (serializeTx_nonDup_disj_slots c ms sg ix Pubkey.zero hB hj hk hne hjnd hknd).elim
    (fun _ => by omega) (fun _ => by omega)

private theorem span_in_body {p : Ptr} {sz : Nat} {x : Ptr} (h40 : (p + 40).toNat = p.toNat + 40)
    (h80 : (p + 80).toNat = p.toNat + 80) (h88 : (AccountView.dataPtr p).toNat = p.toNat + 88)
    (hx : inSpanNat (p + 40) 32 x ∨ inSpanNat (p + 80) 8 x ∨ inSpanNat (AccountView.dataPtr p) sz x) :
    (p.toNat + 40 ≤ x.toNat ∧ x.toNat < p.toNat + 88 + sz) ∧ ¬ (p.toNat + 72 ≤ x.toNat ∧ x.toNat < p.toNat + 80) := by
  unfold inSpanNat at hx
  rw [h40, h80, h88] at hx
  rcases hx with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
  · exact ⟨⟨by omega, by omega⟩, by omega⟩
  · exact ⟨⟨by omega, by omega⟩, by omega⟩
  · exact ⟨⟨by omega, by omega⟩, by omega⟩

theorem slot_in_body_of_span {u} (hI : TxInv c ms sg ix progId hCpi linked u)
    {kp : Nat} (hk : kp < ms.length) (hknd : ((txAccSpecs c ms sg)[kp]'(txAcc_len hk)).isDup = false) {x : Ptr}
    (hx : inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c ms sg) kp + 40) 32 x ∨
      inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c ms sg) kp + 80) 8 x ∨
      inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) kp))
        (c.acctOrEmpty (ms[kp]'hk).key).data.size x) :
    (accPtr ACC_MEM_LO (txAccSpecs c ms sg) kp).toNat + 40 ≤ x.toNat ∧
    x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c ms sg) kp).toNat + 88 +
      (c.acctOrEmpty (ms[kp]'hk).key).data.size ∧
    ¬ ((accPtr ACC_MEM_LO (txAccSpecs c ms sg) kp).toNat + 72 ≤ x.toNat ∧
       x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c ms sg) kp).toNat + 80) :=
  let hF := hI.slotHdrFacts hk hknd
  let h := span_in_body hF.off40 hF.off80 hF.off88 hx
  ⟨h.1.1, h.1.2, h.2⟩

private theorem cpi_changed_same_slot {kp : Nat} {x : Ptr}
    (hR : CpiSlotCallReady c ms sg ix progId hCpi linked s callee call slots) (hUnl : s.linkedCalleeProgs = [])
    (hRun : sysInvokeSignedC call.ixPtr call.infosPtr call.infosLen call.seedsPtr call.seedsLen s = .ok 0 post)
    (hk : kp < ms.length) (hnd : ((txAccSpecs c ms sg)[kp]'(txAcc_len hk)).isDup = false)
    (hxB : let p := accPtr ACC_MEM_LO (txAccSpecs c ms sg) kp
      p.toNat + 40 ≤ x.toNat ∧ x.toNat < p.toNat + 88 + (c.acctOrEmpty (ms[kp]'hk).key).data.size ∧
      ¬ (p.toNat + 72 ≤ x.toNat ∧ x.toNat < p.toNat + 80)) (hNe : post.mem x ≠ s.mem x) :
    let p := accPtr ACC_MEM_LO (txAccSpecs c ms sg) kp
    ∃ k < call.infosLen.toNat, slots k = kp ∧ ∃ info ∈ (call.inv s).infos,
      memEq32 s.mem info.ownerPtr (call.inv s).progKeyPtr = true ∧ post.mem x = proposal call s x ∧
      info.ownerPtr = AccountView.ownerPtr p ∧ info.lamportsPtr = p + 72 ∧
      info.dataPtr = AccountView.dataPtr p ∧ info.dataLen = s.readU64 (p + 80) ∧
      ((p.toNat + 40 ≤ x.toNat ∧ x.toNat < p.toNat + 72) ∨
       (p.toNat + 80 ≤ x.toNat ∧ x.toNat < p.toNat + 88 ∧ x - (info.lamportsPtr + 8) < 8) ∨
       (p.toNat + 88 ≤ x.toNat ∧ x.toNat < p.toNat + 88 + (c.acctOrEmpty (ms[kp]'hk).key).data.size + 10240)) := by
  obtain ⟨k, hKL, hk', _, info, -, hGet, hMem, -, hBnd⟩ := cpi_changed_byte_of_slots hR hUnl hRun hNe
  have := hR.txInv.valid0.accPtr_toNat (Nat.le_of_lt (txAcc_len hk))
  have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hSV := hR.slotValid k hKL
  have hjIn : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) (slots k)).toNat + 40 ≤ x.toNat ∧
      x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c ms sg) (slots k)).toNat + 88 +
        (c.acctOrEmpty (ms[slots k]'hk').key).data.size + 10240 := by
    rcases hBnd with ⟨hLt, -⟩ | ⟨hL, hH⟩ | ⟨-, -, hO | ⟨hL, hH, -⟩ | ⟨hL, hH⟩⟩
    · omega
    · exact ⟨by omega, by omega⟩
    · exact ⟨hO.1, by omega⟩
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, hH⟩
  by_cases hEq : slots k = kp
  · obtain ⟨-, -, -, m0', info', hM0', hG', -, -, hLP, hOP, hDP, hDL, -⟩ := hSV
    rw [hGet] at hG'
    cases hG'
    rcases hBnd with ⟨hLt, -⟩ | ⟨hL, hH⟩ | ⟨hOwn, hPE, hCells⟩
    · omega
    · rw [hEq] at hL hH
      exact absurd ⟨hL, hH⟩ hxB.2.2
    · refine ⟨k, hKL, hEq, info, cpiActiveInfos_mem hMem, hOwn, hPE, hEq ▸ hOP, hEq ▸ hLP, hEq ▸ hDP, hEq ▸ hDL, ?_⟩
      rcases hCells with hO | hD | hData
      · rw [hEq] at hO
        exact .inl hO
      · rw [hEq] at hD
        exact .inr (.inl hD)
      · exact .inr (.inr (by simpa only [hEq] using hData))
  · exact absurd (slot_span_disjoint hR.txInv.bounds hk' hk hSV.2.1 hnd hEq hjIn ⟨hxB.1, hxB.2.1⟩) False.elim

/-- A direct-mode CPI leaves owner, dataLen, and data of any non-callee-owned slot untouched. -/
theorem cpi_preserves_foreign_slot {kp}
    (hR : CpiSlotCallReady c ms sg ix progId hCpi linked s callee call slots) (hUnl : s.linkedCalleeProgs = [])
    (hRun : sysInvokeSignedC call.ixPtr call.infosPtr call.infosLen call.seedsPtr call.seedsLen s = .ok 0 post)
    (hk : kp < ms.length) (hnd : ((txAccSpecs c ms sg)[kp]'(txAcc_len hk)).isDup = false)
    (hNotOwn : readPubkey s (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) kp)) ≠ callee) :
    let pk := accPtr ACC_MEM_LO (txAccSpecs c ms sg) kp
    ∀ x, inSpanNat (pk + 40) 32 x ∨ inSpanNat (pk + 80) 8 x ∨
      inSpanNat (AccountView.dataPtr pk) (c.acctOrEmpty (ms[kp]'hk).key).data.size x →
      post.mem x = s.mem x := fun x hx => Classical.byContradiction fun hNe => by
  obtain ⟨_, _, _, _, -, hOwn, -, hOP, -, -, -, -⟩ :=
    cpi_changed_same_slot hR hUnl hRun hk hnd (slot_in_body_of_span hR.txInv hk hnd hx) hNe
  rw [memEq32_iff_memReadPubkey, hOP, memReadPubkey_eq_readPubkey s _] at hOwn
  exact hNotOwn (hOwn.trans hR.prog)

/-- A direct-mode CPI leaves owner, dataLen, and data of a `sz`-byte slot disjoint from `dirty` untouched. -/
theorem cpi_preserves_disjoint_slot {kp} (sz : UInt64) (dirty : List CpiAccountInfo)
    (hR : CpiSlotCallReady c ms sg ix progId hCpi linked s callee call slots) (hUnl : s.linkedCalleeProgs = [])
    (hRun : sysInvokeSignedC call.ixPtr call.infosPtr call.infosLen call.seedsPtr call.seedsLen s = .ok 0 post)
    (hHdrs : CoreHeadersPreserved s.mem (proposal call s) (call.inv s))
    (hDisj : DisjointSlotDataKept sz s.mem (proposal call s) (call.inv s) dirty)
    (hk : kp < ms.length) (hnd : ((txAccSpecs c ms sg)[kp]'(txAcc_len hk)).isDup = false)
    (hSz : (c.acctOrEmpty (ms[kp]'hk).key).data.size = sz.toNat)
    (hNotDirty : ∀ d ∈ dirty, ∃ kd, ∃ hkd : kd < ms.length, kd ≠ kp ∧
      ((txAccSpecs c ms sg)[kd]'(txAcc_len hkd)).isDup = false ∧
      d.dataPtr = AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) kd) ∧
      d.dataLen = s.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) kd + 80)) :
    let pk := accPtr ACC_MEM_LO (txAccSpecs c ms sg) kp
    ∀ x, inSpanNat (pk + 40) 32 x ∨ inSpanNat (pk + 80) 8 x ∨
      inSpanNat (AccountView.dataPtr pk) sz.toNat x → post.mem x = s.mem x :=
  fun x hx => Classical.byContradiction fun hNe => by
  have hx' : inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c ms sg) kp + 40) 32 x ∨
      inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c ms sg) kp + 80) 8 x ∨
      inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) kp))
        (c.acctOrEmpty (ms[kp]'hk).key).data.size x := by rwa [hSz]
  obtain ⟨_, _, _, info, hInfoM, -, hPE, hOP, hLP, hDP, hDL, hCells⟩ :=
    cpi_changed_same_slot hR hUnl hRun hk hnd (slot_in_body_of_span hR.txInv hk hnd hx') hNe
  have hFk := hR.txInv.slotHdrFacts hk hnd
  have := hFk.slot_lt
  have : (8 : UInt64).toNat = 8 := rfl
  have : (32 : UInt64).toNat = 32 := rfl
  rcases hCells with hO | ⟨-, -, hL8⟩ | ⟨hL, hH⟩
  · have hInO : inSpan info.ownerPtr 32 x := by
      unfold inSpan
      rw [hOP, show (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) kp)).toNat = _ from hFk.off40]
      exact ⟨hO.1, by omega⟩
    exact hNe (hPE.trans ((hHdrs info hInfoM).1 x hInO).symm)
  · exact hNe (hPE.trans ((hHdrs info hInfoM).2 x (inSpan_lamports8 hLP hFk.off72 (by omega) hL8)).symm)
  · have hDL' : info.dataLen = sz := UInt64.toNat_inj.mp (by rw [hDL, hFk.dataLen_toNat, hSz])
    have hInfoDisj : ∀ d ∈ dirty, ∀ y, inSpanNat d.dataPtr d.dataLen.toNat y →
        ¬ inSpanNat info.dataPtr sz.toNat y := fun d hd y hy ho => by
      obtain ⟨kd, hkd, hne, hkdnd, hDPd, hDLd⟩ := hNotDirty d hd
      have hFd := hR.txInv.slotHdrFacts hkd hkdnd
      unfold inSpanNat at hy ho
      rw [hDP, show (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) kp)).toNat = _ from hFk.off88] at ho
      rw [hDPd, hDLd, hFd.dataLen_toNat,
        show (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) kd)).toNat = _ from hFd.off88] at hy
      exact slot_span_disjoint (x := y) hR.txInv.bounds hkd hk hkdnd hnd hne ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    have hxB := (span_in_body hFk.off40 hFk.off80 hFk.off88 hx).1
    have hxD : inSpan info.dataPtr sz x := by
      unfold inSpan
      rw [hDP, show (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) kp)).toNat = _ from hFk.off88]
      exact ⟨by omega, by omega⟩
    exact hNe (hPE.trans ((hDisj info hInfoM hDL' hInfoDisj x hxD).symm))

private theorem cpi_writable_slot_prep
    (hR : CpiSlotCallReady c ms sg ix progId hCpi linked s callee call slots)
    (hRun : sysInvokeSignedC call.ixPtr call.infosPtr call.infosLen call.seedsPtr call.seedsLen s = .ok 0 post)
    {idx : Nat} (hIdx : idx < call.infosLen.toNat)
    (hWrt : ∃ m0, (decodeCpiMetas s.mem (call.inv s).metasPtr (call.inv s).metasLen.toNat)[idx]? = some m0 ∧
      m0.isWritable = true)
    (hOwn : readPubkey s (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) (slots idx))) = callee) :
    let j := slots idx
    let p := accPtr ACC_MEM_LO (txAccSpecs c ms sg) j
    ∃ info, cpiMetaInfo s.mem (call.inv s) idx = some info ∧ info ∈ cpiActiveInfos s.mem (call.inv s) ∧
      cpiMetaAllowsWrite s.mem (call.inv s) info = true ∧ memEq32 s.mem info.ownerPtr (call.inv s).progKeyPtr = true ∧
      info.dataPtr = AccountView.dataPtr p ∧
      info.dataLen.toNat = (c.acctOrEmpty (ms[j]'(hR.slotValid idx hIdx).1).key).data.size ∧
      info.dataLen.toNat + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 ∧
      info.dataPtr.toNat + info.dataLen.toNat ≤ 2 ^ 64 ∧ SignedCpiCallSpec call s post := by
  have hOk := signedCall_of_run hRun
  obtain ⟨hk, hnd, hUniq, m0, info, hM0, hInfo, _, hKP, hLP, hOP, hDP, hDL, hMPK⟩ := hR.slotValid idx hIdx
  obtain ⟨m0', hM0', hmWrt⟩ := hWrt
  rw [hM0] at hM0'
  cases hM0'
  have hFind : (call.inv s).infos.find? (fun x => memEq32 s.mem x.keyPtr m0.pubkeyPtr) = some info := by
    obtain ⟨hILen, hIEq⟩ := List.getElem?_eq_some_iff.mp hInfo
    refine List.find?_eq_some_iff_getElem.mpr
      ⟨(memEq32_iff_memReadPubkey ..).mpr (by rw [hKP, hMPK]), idx, hILen, hIEq, fun t ht => ?_⟩
    obtain ⟨htk, htnd, -, _, _, _, hbt, -, hbtKP, -⟩ := hR.slotValid t (Nat.lt_trans ht hIdx)
    rw [List.getElem?_eq_getElem (Nat.lt_trans ht hILen)] at hbt
    cases hbt
    rw [Bool.not_eq_true']
    cases hEq : memEq32 s.mem (call.inv s).infos[t].keyPtr m0.pubkeyPtr
    · rfl
    · have hE := (memEq32_iff_memReadPubkey ..).mp hEq
      rw [memReadPubkey_eq_readPubkey, memReadPubkey_eq_readPubkey, hbtKP, hMPK] at hE
      exact absurd ((hR.txInv.slotHdrFacts htk htnd).key.symm.trans (hE.trans (hR.txInv.slotHdrFacts hk hnd).key))
        (txAccSpecs_nonDup_key_ne c ms sg htk hk (hUniq t ht) htnd hnd)
  have hMeta : cpiMetaInfo s.mem (call.inv s) idx = some info := by
    unfold cpiMetaInfo
    rw [hM0, Option.bind_some, resolveCpiInfo_of_find hFind]
  obtain ⟨info', hM', hMSpec⟩ := resolveMeta hOk.privileges hM0 (.inr ⟨info, hMeta⟩) fun info' hi' => by
    rw [hMeta] at hi'
    cases hi'
    rw [hMPK]
    exact (hR.txInv.slotCert hk hnd).to_match (fun _ _ => rfl) rfl hKP hLP
  rw [hMeta] at hM'
  cases hM'
  have hFind' : (call.inv s).infos.find? (fun x => memEq32 s.mem x.keyPtr info.keyPtr) = some info := by
    rwa [hKP, ← hMPK]
  have hMAW := hMSpec.writeAllowed hmWrt
  have hActive := mem_cpiActiveInfos_of_writable_find? s.mem (call.inv s) info hOk.privileges hMAW hFind'
  have hOwn32 : memEq32 s.mem info.ownerPtr (call.inv s).progKeyPtr = true :=
    (memEq32_iff_memReadPubkey ..).mpr ((memReadPubkey_eq_readPubkey s _).trans (hOP ▸ hOwn.trans hR.prog.symm))
  have hFi := hR.txInv.slotHdrFacts hk hnd
  have := hFi.slot_lt
  have hDLN : info.dataLen.toNat = (c.acctOrEmpty (ms[slots idx]'hk).key).data.size := hDL ▸ hFi.dataLen_toNat
  have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hDpN := (congrArg UInt64.toNat hDP).trans hFi.off88
  exact ⟨info, hMeta, hActive, hMAW, hOwn32, hDP, hDLN, by omega, by omega, hOk⟩

/-- Bundle of `UInt8`/`UInt32`/`UInt64` writeback readbacks for a callee-owned writable slot. -/
structure CpiWritableSlotReadback (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (s post : SvmState) (call : CpiCallArgs) (slots : Nat → Nat) (idx : Nat)
    (hk : slots idx < ms.length) (info : CpiAccountInfo) : Prop where
  dataPtr : info.dataPtr = AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) (slots idx))
  readU8 : ∀ off : UInt64, off.toNat < (c.acctOrEmpty (ms[slots idx]'hk).key).data.size →
    post.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) (slots idx)) + off) =
      proposal call s (info.dataPtr + off)
  readU32 : ∀ off : UInt64, off.toNat + 4 ≤ (c.acctOrEmpty (ms[slots idx]'hk).key).data.size →
    post.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) (slots idx)) + off) =
      memReadU32 (proposal call s) (info.dataPtr + off)
  readU64 : ∀ off : UInt64, off.toNat + 8 ≤ (c.acctOrEmpty (ms[slots idx]'hk).key).data.size →
    post.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) (slots idx)) + off) =
      memReadU64 (proposal call s) (info.dataPtr + off)

section WritableReadback
variable (hR : CpiSlotCallReady c ms sg ix progId hCpi linked s callee call slots)
  (hRun : sysInvokeSignedC call.ixPtr call.infosPtr call.infosLen call.seedsPtr call.seedsLen s = .ok 0 post)
  {idx : Nat} (hIdx : idx < call.infosLen.toNat)
  (hWrt : ∃ m0, (decodeCpiMetas s.mem (call.inv s).metasPtr (call.inv s).metasLen.toNat)[idx]? = some m0 ∧
    m0.isWritable = true)
  (hOwn : readPubkey s (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) (slots idx))) = callee)
include hRun hWrt hOwn

theorem cpi_writeback_writable_slot :
    ∃ info, cpiMetaInfo s.mem (call.inv s) idx = some info ∧
      CpiWritableSlotReadback c ms sg s post call slots idx (hR.slotValid idx hIdx).1 info := by
  obtain ⟨info, hMeta, hActive, hMAW, hOwn32, hDP, hDL, hNW, hDNW, hOk⟩ :=
    cpi_writable_slot_prep hR hRun hIdx hWrt hOwn
  exact ⟨info, hMeta, hDP,
    fun _ h => by simpa only [hDP] using hOk.writeback_owned_u8 hActive hMAW hOwn32 hNW hDNW (hDL ▸ h),
    fun _ h => by simpa only [hDP] using hOk.writeback_owned_u32 hActive hMAW hOwn32 hNW hDNW (hDL ▸ h),
    fun _ h => by simpa only [hDP] using hOk.writeback_owned_u64 hActive hMAW hOwn32 hNW hDNW (hDL ▸ h)⟩

end WritableReadback
end SlotBridge

/-! ### 3. `commitTx` Wrappers Directly Against `serializeTxWithLinkedCpi` -/

section CommitLinked
variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
  {progId : Pubkey} {hCpi : VerifyCpiHandler} {linked : List (List UInt8)} {t : SvmState}

/-- Data-only `commitTx` preservation over `serializeTxWithLinkedCpi` (lamports may vary). -/
theorem commit_acct_kept {k oldAcct} (hB : AgaveTxBounds c ms sg ix) (hOld : c.accts k = some oldAcct)
    (hLamNz : ∀ j (hj : j < ms.length), (ms[j]'hj).key = k →
      ((txAccSpecs c ms sg)[j]'(txAcc_len hj)).isDup = false → metaIsWritable ms k = true →
      t.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accLamportsOffset) ≠ 0)
    (hKeep : ∀ j (hj : j < ms.length), (ms[j]'hj).key = k →
      ((txAccSpecs c ms sg)[j]'(txAcc_len hj)).isDup = false →
      let p := accPtr ACC_MEM_LO (txAccSpecs c ms sg) j
      ∀ x, inSpanNat (p + 40) 32 x ∨ inSpanNat (p + 80) 8 x ∨
        inSpanNat (AccountView.dataPtr p) oldAcct.data.size x →
        t.mem x = (serializeTxWithLinkedCpi c ms sg ix progId hCpi linked).mem x) :
    ∃ a', (commitTx c ms sg t).accts k = some a' ∧ (commitTx c ms sg t).acctOrEmpty k = a' ∧
      a'.owner = oldAcct.owner ∧ a'.data = oldAcct.data ∧ a'.executable = oldAcct.executable := by
  have hMem := serializeTxWithLinkedCpi_mem c ms sg ix progId hCpi linked
  obtain ⟨a', ha, hO, hD, hE⟩ := commitTx_data_unchanged_of_mem_agree c ms sg ix progId t k oldAcct hB hOld
    hLamNz fun j hj hk hnd => ⟨fun x hx => (hKeep j hj hk hnd x (.inl hx)).trans (congrFun hMem x),
      fun x hx => (hKeep j hj hk hnd x (.inr (.inl hx))).trans (congrFun hMem x),
      fun x hx => (hKeep j hj hk hnd x (.inr (.inr hx))).trans (congrFun hMem x)⟩
  exact ⟨a', ha, acctOrEmpty_eq ha, hO, hD, hE⟩

/-- Full-account `commitTx` preservation for one key over `serializeTxWithLinkedCpi`. -/
theorem commit_slot_kept {k oldAcct} (hB : AgaveTxBounds c ms sg ix) (hOld : c.accts k = some oldAcct)
    (hLamNz : metaIsWritable ms k = true → oldAcct.lamports ≠ 0)
    (hKeep : ∀ j (hj : j < ms.length), (ms[j]'hj).key = k →
      ((txAccSpecs c ms sg)[j]'(txAcc_len hj)).isDup = false →
      let p := accPtr ACC_MEM_LO (txAccSpecs c ms sg) j
      ∀ x, inSpanNat (p + 40) (48 + oldAcct.data.size) x →
        t.mem x = (serializeTxWithLinkedCpi c ms sg ix progId hCpi linked).mem x) :
    (commitTx c ms sg t).accts k = some oldAcct ∧ (commitTx c ms sg t).acctOrEmpty k = oldAcct := by
  have hMem := serializeTxWithLinkedCpi_mem c ms sg ix progId hCpi linked
  have hAc := commitTx_acct_unchanged_of_mem_agree c ms sg ix progId t k oldAcct hB hOld hLamNz
    fun j hj hk hnd x hx => (hKeep j hj hk hnd x hx).trans (congrFun hMem x)
  exact ⟨hAc, acctOrEmpty_eq hAc⟩

/-- Full-account `commitTx` preservation for every existing account when memory above stack agrees. -/
theorem commit_all_unchanged_above_stack
    (hI0 : TxInv c ms sg ix progId hCpi linked (serializeTxWithLinkedCpi c ms sg ix progId hCpi linked))
    (hUnch : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat →
      t.mem x = (serializeTxWithLinkedCpi c ms sg ix progId hCpi linked).mem x)
    (hLive : ∀ k a, metaIsWritable ms k = true → c.accts k = some a → a.lamports ≠ 0) :
    ∀ k oldAcct, c.accts k = some oldAcct →
      (commitTx c ms sg t).accts k = some oldAcct ∧ (commitTx c ms sg t).acctOrEmpty k = oldAcct :=
  fun _ _ hOld => commit_slot_kept (progId := progId) (hCpi := hCpi) (linked := linked)
    hI0.bounds hOld (fun hW => hLive _ _ hW hOld) fun j hj hk hnd x hx => by
      have := hI0.valid0.accPtr_toNat (Nat.le_of_lt (txAcc_len hj))
      have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      have h40 := (hI0.slotHdrFacts hj hnd).off40
      unfold inSpanNat at hx
      exact hUnch x (by omega)

/-- Committed slot readback over `commitTx` at a non-duplicate writable slot. -/
structure WritableSlotCommit (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (t : SvmState) (j : Nat) (hj : j < ms.length) : Prop where
  lookup : (commitTx c ms sg t).accts (ms[j]'hj).key =
    some (readChainAcctFromSlot t (ms[j]'hj).key
      (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j) (c.acctOrEmpty (ms[j]'hj).key).executable)

namespace WritableSlotCommit
variable {j : Nat} {hj : j < ms.length} (h : WritableSlotCommit c ms sg t j hj)
include h

theorem acct : (commitTx c ms sg t).acctOrEmpty (ms[j]'hj).key =
    readChainAcctFromSlot t (ms[j]'hj).key
      (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j) (c.acctOrEmpty (ms[j]'hj).key).executable :=
  acctOrEmpty_eq h.lookup
theorem owner : ((commitTx c ms sg t).acctOrEmpty (ms[j]'hj).key).owner =
    readPubkey t (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j)) :=
  congrArg ChainAcct.owner h.acct
theorem lamports : ((commitTx c ms sg t).acctOrEmpty (ms[j]'hj).key).lamports =
    t.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accLamportsOffset) :=
  congrArg ChainAcct.lamports h.acct
theorem size : ((commitTx c ms sg t).acctOrEmpty (ms[j]'hj).key).data.size =
    (t.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accDataLenOffset)).toNat :=
  (congrArg (fun a => a.data.size) h.acct).trans (readChainAcctFromSlot_size ..)
theorem readU8 (off : Nat)
    (hFit : off < (t.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accDataLenOffset)).toNat) :
    byteArrayRead ((commitTx c ms sg t).acctOrEmpty (ms[j]'hj).key).data off =
      t.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j) + UInt64.ofNat off) :=
  h.acct ▸ readChainAcctFromSlot_byte _ _ _ _ _ hFit
theorem readU32 (off : Nat)
    (hFit : off + 4 ≤ (t.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accDataLenOffset)).toNat)
    (hNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j)).toNat +
      (t.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accDataLenOffset)).toNat < 2 ^ 64) :
    byteArrayReadU32 ((commitTx c ms sg t).acctOrEmpty (ms[j]'hj).key).data off =
      t.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j) + UInt64.ofNat off) :=
  h.acct ▸ readChainAcctFromSlot_readU32 _ _ _ _ _ hFit hNW
theorem readU64 (off : Nat)
    (hFit : off + 8 ≤ (t.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accDataLenOffset)).toNat)
    (hNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j)).toNat + off + 8 ≤ 2 ^ 64) :
    byteArrayReadU64 ((commitTx c ms sg t).acctOrEmpty (ms[j]'hj).key).data off =
      t.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j) + UInt64.ofNat off) :=
  h.acct ▸ readChainAcctFromSlot_readU64 _ _ _ _ _ hFit hNW
theorem readPubkey (off : Nat)
    (hFit : off + 32 ≤ (t.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accDataLenOffset)).toNat)
    (hNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j)).toNat +
      (t.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accDataLenOffset)).toNat < 2 ^ 64) :
    byteArrayReadPubkey ((commitTx c ms sg t).acctOrEmpty (ms[j]'hj).key).data off =
      LeanSVM.Verify.readPubkey t (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j) + UInt64.ofNat off) :=
  h.acct ▸ readChainAcctFromSlot_readPubkey _ _ _ _ _ hFit hNW

end WritableSlotCommit

theorem commit_writable_slot {j : Nat} (hj : j < ms.length)
    (hnd : ((txAccSpecs c ms sg)[j]'(txAcc_len hj)).isDup = false)
    (hw : metaIsWritable ms (ms[j]'hj).key = true)
    (hLamNz : t.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accLamportsOffset) ≠ 0) :
    WritableSlotCommit c ms sg t j hj :=
  ⟨commitTx_slot_live c ms sg t hw hj rfl hnd hLamNz⟩

end CommitLinked

end LeanSVM.Verify.TxCpiWallAuto

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM
  (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.TxCpiWallAuto.")
