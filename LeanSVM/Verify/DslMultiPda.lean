import LeanSVM.Verify.DslMultiPdaCore

/-!
# LeanSVM.Verify.DslMultiPda

Multi-seed `PdaSpecN` verification, derivation, and CPI signer-group combinators (`lean-svm#137`):
- `PdaSpecN.requirePda`: 0-heap (`440B` stack) `sol_create_program_address` check with exact
  `requirePda_exec`, `requirePda_ok_iff`, and `requirePda_ok_frame`.
- `PdaSpecN.findPda`: 0-heap (`440B` stack) `sol_try_find_program_address` search with exact
  `findPda_exec` and `findPda_ok_iff`.
- `signerGroup_exec`: exact stack-lowering soundness for `PdaSpecN.signerGroup`.
-/

set_option autoImplicit false

namespace LeanSVM.Verify.DslMultiPda

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query
open LeanSVM.Verify.TxForward TxCommitFrame

namespace PdaSpecN
variable {ι : Type}

/-- Stack-only (`0B` heap, `440B` stack) multi-seed PDA verification via `sol_create_program_address`. -/
@[inline] def requirePda (s : PdaSpecN ι) (acct : ι) (err : UInt64 := Err.invalidSeeds)
    (cur : Query.Cursor ι) : SolanaM Unit := do
  let buf ← stackAlloc MULTI_PDA_FRAME
  let entries := s.allSeeds
  let _ ← writeSeedEntries buf cur 0 0 entries
  let rc ← LeanSVM.createProgramAddress buf (UInt64.ofNat entries.length) (s.prog.ptr cur)
    (buf + MULTI_PDA_OUT_ADDR_OFF)
  SolanaM.require (rc == 0) err
  let eq ← pubkeyEq (buf + MULTI_PDA_OUT_ADDR_OFF) (AccountView.keyPtr (cur.slot acct))
  SolanaM.require eq err

/-- Stack-only (`0B` heap, `440B` stack) multi-seed canonical PDA search via `sol_try_find_program_address`. -/
@[inline] def findPda (s : PdaSpecN ι) (err : UInt64 := Err.invalidSeeds)
    (cur : Query.Cursor ι) : SolanaM (Pubkey × UInt8) := do
  let buf ← stackAlloc MULTI_PDA_FRAME
  let entries := s.prefixSeeds
  let _ ← writeSeedEntries buf cur 0 0 entries
  let rc ← LeanSVM.tryFindProgramAddress buf (UInt64.ofNat entries.length) (s.prog.ptr cur)
    (buf + MULTI_PDA_OUT_ADDR_OFF) (buf + MULTI_PDA_OUT_BUMP_OFF)
  SolanaM.require (rc == 0) err
  let pk ← loadPubkey (buf + MULTI_PDA_OUT_ADDR_OFF)
  let bump ← loadU8 buf MULTI_PDA_OUT_BUMP_OFF
  Pure.pure (pk, bump)

end PdaSpecN

private theorem step_bind {α β : Type} {m : SolanaM α} {k : α → SolanaM β} {s s' : SvmState} {a : α}
    (h : m s = .ok a s') : (m >>= k) s = k a s' := by
  simp [Bind.bind, SolanaM.bind, h]

private theorem writeBytes_meta (s : SvmState) (p : Ptr) (bs : List UInt8) :
    SameMeta s (s.writeBytes p bs) ∧ (s.writeBytes p bs).stackSp = s.stackSp := by
  induction bs generalizing s p with
  | nil => exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  | cons b rest ih =>
    unfold SvmState.writeBytes
    exact ih (s.writeU8 p b) (p + 1)

private theorem memStackOr_of_stackWindow {s s' : SvmState} {buf : Ptr}
    (_hBufLo : STACK_MEM_LO.toNat ≤ buf.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hOut : ∀ a : UInt64, a.toNat < buf.toNat ∨ s.stackSp.toNat ≤ a.toNat → s'.mem a = s.mem a) :
    MemStackOr s s' (fun _ => False) := by
  intro a ha
  apply hOut a
  by_cases hLt : a.toNat < buf.toNat
  · exact Or.inl hLt
  · by_cases hGe : s.stackSp.toNat ≤ a.toNat
    · exact Or.inr hGe
    · exfalso
      apply ha
      left
      exact by omega

private theorem decG_zero_eq {mem : UInt64 → UInt8} {buf : Ptr} {n : Nat} {res : Option (List UInt8)}
    (h : decodeSignerSeedGroup mem (buf + UInt64.ofNat (0 * 16)) n = res) :
    decodeSignerSeedGroup mem buf n = res := by
  have h0 : UInt64.ofNat (0 * 16) = 0 := rfl
  rw [h0, u64_add_0] at h
  exact h

/-- Exact execution theorem for `PdaSpecN.requirePda`. -/
theorem requirePda_exec {ι : Type} {l : Nat} (spec : PdaSpecN ι) (acct : ι) (err : UInt64)
    {x : Query.Inputs ι} {cur : Query.Cursor ι} {s : SvmState}
    (hDec : Query.Decodes l x cur s) (hVal : spec.Valid x cur s.stackSp)
    (hAcctAbove : s.stackSp.toNat ≤ (AccountView.keyPtr (cur.slot acct)).toNat ∧
      (AccountView.keyPtr (cur.slot acct)).toNat + 32 ≤ 2 ^ 64)
    (hRoom : STACK_MEM_LO.toNat + 440 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAlign : s.stackSp.toNat % 8 = 0) :
    ∃ s' : SvmState,
      spec.requirePda acct err cur s =
        (if spec.matchesPda x (x.key acct) then .ok () s' else .err err s') ∧
      MemStackOr s s' (fun _ => False) ∧ SameMeta s s' ∧
      s'.stackSp = s.stackSp - MULTI_PDA_FRAME := by
  let buf := s.stackSp - MULTI_PDA_FRAME
  have hLoPos : 0 < STACK_MEM_LO.toNat := by
    have hValLo : STACK_MEM_LO.toNat = 0x200000000 := rfl
    omega
  have hHiLt : STACK_MEM_HI.toNat < 2 ^ 64 := UInt64.toNat_lt _
  have hZeroNat : (0 : UInt64).toNat = 0 := rfl
  have hCapVal : MULTI_PDA_CONST_CAP = 128 := rfl
  have hBufVal : buf.toNat = s.stackSp.toNat - 440 := by
    have h440 : MULTI_PDA_FRAME.toNat = 440 := rfl
    rw [u64_sub_toNat_noWrap (by omega), h440]
  have hAlloc : stackAlloc MULTI_PDA_FRAME s = .ok buf { s with stackSp := buf } := rfl
  have hLen16 : 0 + spec.allSeeds.length ≤ 16 := by
    simp only [PdaSpecN.allSeeds, List.length_cons, List.length_append, List.length_nil]
    have := hVal.1
    omega
  have hConst0 : 0 + constBytesTotal spec.allSeeds ≤ MULTI_PDA_CONST_CAP := by
    have := hVal.2.1
    omega
  have hBuf440 : buf.toNat + MULTI_PDA_FRAME.toNat ≤ s.stackSp.toNat := by
    change buf.toNat + 440 ≤ _
    omega
  obtain ⟨sW, hW, hSpW, hMetaW, hDecG, hFrW⟩ :=
    writeSeedEntries_spec hDec buf s.stackSp (by omega) hBuf440 hRoom.2
      spec.allSeeds 0 0 { s with stackSp := buf } hLen16 hConst0
      hVal.2.2.2.2.2 (fun _ _ => rfl)
  have hOutW : ∀ a : UInt64, a.toNat < buf.toNat ∨ s.stackSp.toNat ≤ a.toNat → sW.mem a = s.mem a :=
    fun a ha => by
      have hC := hVal.2.1
      exact hFrW a (by omega) (by omega)
  have hProgNz : spec.prog.ptr cur ≠ 0 := fun h => by
    have := congrArg UInt64.toNat h
    have := hVal.2.2.2.1
    omega
  have hBufNz : buf ≠ 0 := fun h => by
    have := congrArg UInt64.toNat h
    omega
  have hOutPtr : (buf + MULTI_PDA_OUT_ADDR_OFF).toNat = buf.toNat + 272 := by
    have hNW : buf.toNat + MULTI_PDA_OUT_ADDR_OFF.toNat < 2 ^ 64 := by
      change buf.toNat + 272 < 2 ^ 64
      omega
    rw [u64_add_toNat_noWrap hNW]
    rfl
  have hOutNz : buf + MULTI_PDA_OUT_ADDR_OFF ≠ 0 := fun h => by
    have := congrArg UInt64.toNat h
    omega
  have hLenNat : (UInt64.ofNat spec.allSeeds.length).toNat = spec.allSeeds.length := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hLenLeMax : ¬ (MAX_PDA_SEEDS < UInt64.ofNat spec.allSeeds.length) := by
    rw [UInt64.lt_iff_toNat_lt, hLenNat]
    have : MAX_PDA_SEEDS.toNat = 16 := rfl
    omega
  have hProgRead : sW.readBytes (spec.prog.ptr cur) 32 = pubkeyToBytes (spec.progKey x) := by
    have hK := hDec.key spec.prog hVal.2.2.1
    change memReadBytes sW.mem (spec.prog.ptr cur) 32 = pubkeyToBytes (spec.prog.get x)
    rw [← hK, ← memReadBytes_32_eq_pubkeyToBytes s (spec.prog.ptr cur)]
    exact memReadBytes_congr 32 fun j hj => by
      have hP2 := hVal.2.2.2.2.1
      have hP1 := hVal.2.2.2.1
      have hJ : (spec.prog.ptr cur + UInt64.ofNat j).toNat = (spec.prog.ptr cur).toNat + j :=
        add_nat_toNat (by omega)
      exact hOutW _ (Or.inr (by omega))
  have hDecG0 : decodeSignerSeedGroup sW.mem buf (UInt64.ofNat spec.allSeeds.length).toNat =
      some (spec.seedBytes x) := by
    rw [hLenNat]
    exact decG_zero_eq hDecG
  let digest := Sha256.hash (spec.seedBytes x ++ pubkeyToBytes (spec.progKey x) ++ pdaMarkerBytes)
  have hCpaRun : LeanSVM.createProgramAddress buf (UInt64.ofNat spec.allSeeds.length)
      (spec.prog.ptr cur) (buf + MULTI_PDA_OUT_ADDR_OFF) sW =
      if Ed25519.isOffCurveBytes digest then .ok 0 (sW.writeBytes (buf + MULTI_PDA_OUT_ADDR_OFF) digest)
      else .ok 1 sW := by
    change sysCreateProgramAddress buf (UInt64.ofNat spec.allSeeds.length) (spec.prog.ptr cur)
      (buf + MULTI_PDA_OUT_ADDR_OFF) sW = _
    unfold sysCreateProgramAddress
    have hAlignBuf : buf.toNat % 8 = 0 := by omega
    have hGtF : decide (UInt64.ofNat spec.allSeeds.length > MAX_PDA_SEEDS) = false :=
      decide_eq_false hLenLeMax
    simp only [beq_false_of_ne hProgNz, hGtF, beq_false_of_ne hBufNz, Bool.and_false, Bool.or_false,
      hAlignBuf, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hDecG0, hProgRead,
      beq_false_of_ne hOutNz]
    rfl
  cases hOff : Ed25519.isOffCurveBytes digest with
  | false =>
    have hMFalse : spec.matchesPda x (x.key acct) = false := by
      unfold PdaSpecN.matchesPda
      change ((digest == pubkeyToBytes (x.key acct)) && Ed25519.isOffCurveBytes digest) = false
      rw [hOff]
      simp
    have hCpa1 : LeanSVM.createProgramAddress buf (UInt64.ofNat spec.allSeeds.length)
        (spec.prog.ptr cur) (buf + MULTI_PDA_OUT_ADDR_OFF) sW = .ok 1 sW := by
      rw [hCpaRun, hOff]
      rfl
    refine ⟨sW, ?_, memStackOr_of_stackWindow (by omega) hRoom.2 hOutW, hMetaW, hSpW⟩
    unfold PdaSpecN.requirePda
    dsimp only
    rw [step_bind hAlloc, step_bind hW, step_bind hCpa1, hMFalse]
    rfl
  | true =>
    let sCpa := sW.writeBytes (buf + MULTI_PDA_OUT_ADDR_OFF) digest
    have hCpaMeta := writeBytes_meta sW (buf + MULTI_PDA_OUT_ADDR_OFF) digest
    have hCpa0 : LeanSVM.createProgramAddress buf (UInt64.ofNat spec.allSeeds.length)
        (spec.prog.ptr cur) (buf + MULTI_PDA_OUT_ADDR_OFF) sW = .ok 0 sCpa := by
      rw [hCpaRun, hOff]
      rfl
    have hDigLen : digest.length = 32 := Sha256.hash_length _
    have hOutRead : readPubkey sCpa (buf + MULTI_PDA_OUT_ADDR_OFF) = bytesToPubkey digest := by
      have hBytes : memReadBytes sCpa.mem (buf + MULTI_PDA_OUT_ADDR_OFF) 32 = digest := by
        have hR := SvmState.readBytes_writeBytes_same sW (buf + MULTI_PDA_OUT_ADDR_OFF) digest (by omega)
        rw [hDigLen] at hR
        exact hR
      have hPk := (memReadBytes_32_eq_pubkeyToBytes sCpa (buf + MULTI_PDA_OUT_ADDR_OFF)).symm
      rw [hBytes] at hPk
      rw [← bytesToPubkey_pubkeyToBytes (readPubkey sCpa (buf + MULTI_PDA_OUT_ADDR_OFF)), ← hPk]
    have hOutCpa : ∀ a : UInt64, a.toNat < buf.toNat ∨ s.stackSp.toNat ≤ a.toNat → sCpa.mem a = s.mem a :=
      fun a ha => by
        rw [SvmState.writeBytes_mem_outside sW (buf + MULTI_PDA_OUT_ADDR_OFF) digest a (by omega) (by omega)]
        exact hOutW a ha
    have hAcctRead : readPubkey sCpa (AccountView.keyPtr (cur.slot acct)) = x.key acct := by
      have hK := hDec.key (.account acct) trivial
      change readPubkey s (AccountView.keyPtr (cur.slot acct)) = x.key acct at hK
      rw [← hK]
      have hEqBytes : memReadBytes sCpa.mem (AccountView.keyPtr (cur.slot acct)) 32 =
          memReadBytes s.mem (AccountView.keyPtr (cur.slot acct)) 32 :=
        memReadBytes_congr 32 fun j hj => by
          have hJ : (AccountView.keyPtr (cur.slot acct) + UInt64.ofNat j).toNat =
              (AccountView.keyPtr (cur.slot acct)).toNat + j := add_nat_toNat (by omega)
          exact hOutCpa _ (Or.inr (by omega))
      rw [← bytesToPubkey_pubkeyToBytes (readPubkey sCpa _),
        ← bytesToPubkey_pubkeyToBytes (readPubkey s _),
        ← memReadBytes_32_eq_pubkeyToBytes, ← memReadBytes_32_eq_pubkeyToBytes, hEqBytes]
    have hEqRun : pubkeyEq (buf + MULTI_PDA_OUT_ADDR_OFF) (AccountView.keyPtr (cur.slot acct)) sCpa =
        .ok (decide (bytesToPubkey digest = x.key acct)) sCpa :=
      (pubkeyEq_ok_iff ..).mpr ⟨by rw [hOutRead, hAcctRead], rfl⟩
    have hDecMatch : decide (bytesToPubkey digest = x.key acct) = spec.matchesPda x (x.key acct) := by
      unfold PdaSpecN.matchesPda
      change decide (bytesToPubkey digest = x.key acct) =
        ((digest == pubkeyToBytes (x.key acct)) && Ed25519.isOffCurveBytes digest)
      simp only [hOff, Bool.and_true]
      by_cases hE : bytesToPubkey digest = x.key acct
      · have hB : digest = pubkeyToBytes (x.key acct) := by
          rw [← hE, pubkeyToBytes_bytesToPubkey digest hDigLen]
        simp [hB, bytesToPubkey_pubkeyToBytes]
      · have hB : digest ≠ pubkeyToBytes (x.key acct) := fun h =>
          hE (by rw [h, bytesToPubkey_pubkeyToBytes])
        simp [hE, beq_false_of_ne hB]
    have hReq0 : SolanaM.require ((0 : UInt64) == 0) err sCpa = .ok () sCpa := rfl
    refine ⟨sCpa, ?_, memStackOr_of_stackWindow (by omega) hRoom.2 hOutCpa,
      hMetaW.trans hCpaMeta.1, hCpaMeta.2.trans hSpW⟩
    unfold PdaSpecN.requirePda
    dsimp only
    rw [step_bind hAlloc, step_bind hW, step_bind hCpa0, step_bind hReq0, step_bind hEqRun, hDecMatch]
    cases spec.matchesPda x (x.key acct)
    · rfl
    · rfl

/-- Exact `iff` soundness and completeness of `PdaSpecN.requirePda` execution. -/
theorem requirePda_ok_iff {ι : Type} {l : Nat} (spec : PdaSpecN ι) (acct : ι) (err : UInt64)
    {x : Query.Inputs ι} {cur : Query.Cursor ι} {s : SvmState}
    (hDec : Query.Decodes l x cur s) (hVal : spec.Valid x cur s.stackSp)
    (hAcctAbove : s.stackSp.toNat ≤ (AccountView.keyPtr (cur.slot acct)).toNat ∧
      (AccountView.keyPtr (cur.slot acct)).toNat + 32 ≤ 2 ^ 64)
    (hRoom : STACK_MEM_LO.toNat + 440 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAlign : s.stackSp.toNat % 8 = 0) :
    (∃ s', spec.requirePda acct err cur s = .ok () s') ↔
      x.key acct = createProgramAddress (spec.seedBytes x) (spec.progKey x) ∧
      ConcreteIsOffCurvePda (x.key acct) := by
  obtain ⟨s', hRun, _, _, _⟩ := requirePda_exec spec acct err hDec hVal hAcctAbove hRoom hAlign
  rw [← spec.requirePda_eval_ok_iff acct err x]
  unfold PdaSpecN.requirePdaEval
  rw [hRun]
  cases spec.matchesPda x (x.key acct)
  · simp
  · simp

/-- Exact frame + soundness extractor on successful `PdaSpecN.requirePda`. -/
theorem requirePda_ok_frame {ι : Type} {l : Nat} (spec : PdaSpecN ι) (acct : ι) (err : UInt64)
    {x : Query.Inputs ι} {cur : Query.Cursor ι} {s s' : SvmState}
    (hDec : Query.Decodes l x cur s) (hVal : spec.Valid x cur s.stackSp)
    (hAcctAbove : s.stackSp.toNat ≤ (AccountView.keyPtr (cur.slot acct)).toNat ∧
      (AccountView.keyPtr (cur.slot acct)).toNat + 32 ≤ 2 ^ 64)
    (hRoom : STACK_MEM_LO.toNat + 440 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAlign : s.stackSp.toNat % 8 = 0) (hOk : spec.requirePda acct err cur s = .ok () s') :
    x.key acct = createProgramAddress (spec.seedBytes x) (spec.progKey x) ∧
    ConcreteIsOffCurvePda (x.key acct) ∧
    MemStackOr s s' (fun _ => False) ∧ SameMeta s s' ∧
    s'.stackSp = s.stackSp - MULTI_PDA_FRAME := by
  obtain ⟨t, hRun, hFrame, hMeta, hSp⟩ :=
    requirePda_exec spec acct err hDec hVal hAcctAbove hRoom hAlign
  rw [hRun] at hOk
  cases hM : spec.matchesPda x (x.key acct) with
  | false =>
    rw [hM] at hOk
    cases hOk
  | true =>
    rw [hM] at hOk
    obtain ⟨_, rfl⟩ := SvmStep.ok.inj hOk
    have hProps := (spec.requirePda_eval_ok_iff acct err x).mp (by simp [PdaSpecN.requirePdaEval, hM])
    exact ⟨hProps.1, hProps.2, hFrame, hMeta, hSp⟩

private def expectedFindStep (outAddr outBump : Ptr) (sW : SvmState) :
    Option (List UInt8 × UInt8) → SvmStep UInt64
  | none => .ok 1 sW
  | some (digest, bump) => .ok 0 ((sW.writeU8 outBump bump).writeBytes outAddr digest)

/-- Exact execution theorem for `PdaSpecN.findPda` (`sol_try_find_program_address`, bump 255..1). -/
theorem findPda_exec {ι : Type} {l : Nat} (spec : PdaSpecN ι) (err : UInt64)
    {x : Query.Inputs ι} {cur : Query.Cursor ι} {s : SvmState}
    (hDec : Query.Decodes l x cur s)
    (hSeedsLe : spec.seeds.length ≤ 14)
    (hConst : constBytesTotal spec.prefixSeeds ≤ MULTI_PDA_CONST_CAP)
    (hProgFit : spec.prog.fits x)
    (hProgAbove : s.stackSp.toNat ≤ (spec.prog.ptr cur).toNat ∧ (spec.prog.ptr cur).toNat + 32 ≤ 2 ^ 64)
    (hAll : ∀ e ∈ spec.prefixSeeds, e.Fits x ∧ e.PtrAbove cur s.stackSp)
    (hRoom : STACK_MEM_LO.toNat + 440 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAlign : s.stackSp.toNat % 8 = 0) :
    ∃ s' : SvmState,
      spec.findPda err cur s = Query.result s' (spec.findPdaEval err x) ∧
      MemStackOr s s' (fun _ => False) ∧ SameMeta s s' ∧
      s'.stackSp = s.stackSp - MULTI_PDA_FRAME := by
  let buf := s.stackSp - MULTI_PDA_FRAME
  have hLoPos : 0 < STACK_MEM_LO.toNat := by
    have hValLo : STACK_MEM_LO.toNat = 0x200000000 := rfl
    omega
  have hHiLt : STACK_MEM_HI.toNat < 2 ^ 64 := UInt64.toNat_lt _
  have hZeroNat : (0 : UInt64).toNat = 0 := rfl
  have hCapVal : MULTI_PDA_CONST_CAP = 128 := rfl
  have hBufVal : buf.toNat = s.stackSp.toNat - 440 := by
    have h440 : MULTI_PDA_FRAME.toNat = 440 := rfl
    rw [u64_sub_toNat_noWrap (by omega), h440]
  have hAlloc : stackAlloc MULTI_PDA_FRAME s = .ok buf { s with stackSp := buf } := rfl
  have hLen15 : spec.prefixSeeds.length ≤ 15 := by
    simp only [PdaSpecN.prefixSeeds, List.length_cons]
    omega
  have hBuf440 : buf.toNat + MULTI_PDA_FRAME.toNat ≤ s.stackSp.toNat := by
    change buf.toNat + 440 ≤ _
    omega
  obtain ⟨sW, hW, hSpW, hMetaW, hDecG, hFrW⟩ :=
    writeSeedEntries_spec hDec buf s.stackSp (by omega) hBuf440 hRoom.2
      spec.prefixSeeds 0 0 { s with stackSp := buf } (by omega) (by simpa using hConst)
      hAll (fun _ _ => rfl)
  have hOutW : ∀ a : UInt64, a.toNat < buf.toNat ∨ s.stackSp.toNat ≤ a.toNat → sW.mem a = s.mem a :=
    fun a ha => hFrW a (by omega) (by omega)
  have hProgNz : spec.prog.ptr cur ≠ 0 := fun h => by
    have := congrArg UInt64.toNat h
    omega
  have hBufNz : buf ≠ 0 := fun h => by
    have := congrArg UInt64.toNat h
    omega
  have hOutAddr : (buf + MULTI_PDA_OUT_ADDR_OFF).toNat = buf.toNat + 272 := by
    have hNW : buf.toNat + MULTI_PDA_OUT_ADDR_OFF.toNat < 2 ^ 64 := by
      change buf.toNat + 272 < 2 ^ 64
      omega
    rw [u64_add_toNat_noWrap hNW]
    rfl
  have hOutBump : (buf + MULTI_PDA_OUT_BUMP_OFF).toNat = buf.toNat + 304 := by
    have hNW : buf.toNat + MULTI_PDA_OUT_BUMP_OFF.toNat < 2 ^ 64 := by
      change buf.toNat + 304 < 2 ^ 64
      omega
    rw [u64_add_toNat_noWrap hNW]
    rfl
  have hOutAddrNz : buf + MULTI_PDA_OUT_ADDR_OFF ≠ 0 := fun h => by
    have := congrArg UInt64.toNat h
    omega
  have hOutBumpNz : buf + MULTI_PDA_OUT_BUMP_OFF ≠ 0 := fun h => by
    have := congrArg UInt64.toNat h
    omega
  have hLenNat : (UInt64.ofNat spec.prefixSeeds.length).toNat = spec.prefixSeeds.length := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hLenLeMax : ¬ (MAX_PDA_SEEDS < UInt64.ofNat spec.prefixSeeds.length) := by
    rw [UInt64.lt_iff_toNat_lt, hLenNat]
    have : MAX_PDA_SEEDS.toNat = 16 := rfl
    omega
  have hLenNeMax : UInt64.ofNat spec.prefixSeeds.length ≠ MAX_PDA_SEEDS := fun h => by
    have := congrArg UInt64.toNat h
    rw [hLenNat] at this
    have : MAX_PDA_SEEDS.toNat = 16 := rfl
    omega
  have hProgRead : sW.readBytes (spec.prog.ptr cur) 32 = pubkeyToBytes (spec.progKey x) := by
    have hK := hDec.key spec.prog hProgFit
    change memReadBytes sW.mem (spec.prog.ptr cur) 32 = pubkeyToBytes (spec.prog.get x)
    rw [← hK, ← memReadBytes_32_eq_pubkeyToBytes s (spec.prog.ptr cur)]
    exact memReadBytes_congr 32 fun j hj => by
      have hJ : (spec.prog.ptr cur + UInt64.ofNat j).toNat = (spec.prog.ptr cur).toNat + j :=
        add_nat_toNat (by omega)
      exact hOutW _ (Or.inr (by omega))
  have hDecG0 : decodeSignerSeedGroup sW.mem buf (UInt64.ofNat spec.prefixSeeds.length).toNat =
      some (spec.prefixSeedBytes x) := by
    rw [hLenNat]
    exact decG_zero_eq hDecG
  have hAlignBuf : buf.toNat % 8 = 0 := by omega
  have hTfRun : LeanSVM.tryFindProgramAddress buf (UInt64.ofNat spec.prefixSeeds.length)
      (spec.prog.ptr cur) (buf + MULTI_PDA_OUT_ADDR_OFF) (buf + MULTI_PDA_OUT_BUMP_OFF) sW =
      expectedFindStep (buf + MULTI_PDA_OUT_ADDR_OFF) (buf + MULTI_PDA_OUT_BUMP_OFF) sW
        (tryFindPda (spec.prefixSeedBytes x) (pubkeyToBytes (spec.progKey x))) := by
    change sysTryFindProgramAddress buf (UInt64.ofNat spec.prefixSeeds.length) (spec.prog.ptr cur)
      (buf + MULTI_PDA_OUT_ADDR_OFF) (buf + MULTI_PDA_OUT_BUMP_OFF) sW = _
    unfold sysTryFindProgramAddress tryFindPdaDecoded
    have hGtF : decide (UInt64.ofNat spec.prefixSeeds.length > MAX_PDA_SEEDS) = false :=
      decide_eq_false hLenLeMax
    simp only [beq_false_of_ne hProgNz, hGtF, beq_false_of_ne hBufNz, hAlignBuf,
      bne_self_eq_false, Bool.or_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
      hDecG0, beq_false_of_ne hLenNeMax, hProgRead]
    have hDisjB : (decide ((buf + MULTI_PDA_OUT_ADDR_OFF).toNat ≤ (buf + MULTI_PDA_OUT_BUMP_OFF).toNat) &&
        decide ((buf + MULTI_PDA_OUT_BUMP_OFF).toNat < (buf + MULTI_PDA_OUT_ADDR_OFF).toNat + 32)) = false := by
      rw [Bool.and_eq_false_iff]
      right
      exact decide_eq_false (by omega)
    have hApply : ∀ r : Option (List UInt8 × UInt8),
        applyPdaResult (buf + MULTI_PDA_OUT_ADDR_OFF) (buf + MULTI_PDA_OUT_BUMP_OFF) sW r =
          expectedFindStep (buf + MULTI_PDA_OUT_ADDR_OFF) (buf + MULTI_PDA_OUT_BUMP_OFF) sW r := fun r => by
      cases r with
      | none => rfl
      | some db =>
        rcases db with ⟨digest, bump⟩
        unfold applyPdaResult expectedFindStep
        simp only [beq_false_of_ne hOutAddrNz, beq_false_of_ne hOutBumpNz, hDisjB,
          Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    exact hApply _
  have hFinish : ∀ (r : Option (List UInt8 × UInt8)),
      (∀ d b, r = some (d, b) → d.length = 32) →
      LeanSVM.tryFindProgramAddress buf (UInt64.ofNat spec.prefixSeeds.length)
        (spec.prog.ptr cur) (buf + MULTI_PDA_OUT_ADDR_OFF) (buf + MULTI_PDA_OUT_BUMP_OFF) sW =
        expectedFindStep (buf + MULTI_PDA_OUT_ADDR_OFF) (buf + MULTI_PDA_OUT_BUMP_OFF) sW r →
      ∃ s' : SvmState,
        spec.findPda err cur s = Query.result s' (PdaSpecN.decodeFindPdaResult err r) ∧
        MemStackOr s s' (fun _ => False) ∧ SameMeta s s' ∧
        s'.stackSp = s.stackSp - MULTI_PDA_FRAME := by
    intro r hLen hTfR
    unfold PdaSpecN.findPda PdaSpecN.decodeFindPdaResult Query.result
    cases r with
    | none =>
      refine ⟨sW, ?_, memStackOr_of_stackWindow (by omega) hRoom.2 hOutW, hMetaW, hSpW⟩
      dsimp only
      rw [step_bind hAlloc, step_bind hW, step_bind hTfR]
      rfl
    | some db =>
      rcases db with ⟨digest, bump⟩
      have hDigLen : digest.length = 32 := hLen digest bump rfl
      let sTf := (sW.writeU8 (buf + MULTI_PDA_OUT_BUMP_OFF) bump).writeBytes
        (buf + MULTI_PDA_OUT_ADDR_OFF) digest
      have hTfMeta := writeBytes_meta (sW.writeU8 (buf + MULTI_PDA_OUT_BUMP_OFF) bump)
        (buf + MULTI_PDA_OUT_ADDR_OFF) digest
      have hPkRead : loadPubkey (buf + MULTI_PDA_OUT_ADDR_OFF) sTf = .ok (bytesToPubkey digest) sTf := by
        have hBytes : memReadBytes sTf.mem (buf + MULTI_PDA_OUT_ADDR_OFF) 32 = digest := by
          have hR := SvmState.readBytes_writeBytes_same
            (sW.writeU8 (buf + MULTI_PDA_OUT_BUMP_OFF) bump) (buf + MULTI_PDA_OUT_ADDR_OFF) digest (by omega)
          rw [hDigLen] at hR
          exact hR
        have hEq : readPubkey sTf (buf + MULTI_PDA_OUT_ADDR_OFF) = bytesToPubkey digest := by
          have hPk := (memReadBytes_32_eq_pubkeyToBytes sTf (buf + MULTI_PDA_OUT_ADDR_OFF)).symm
          rw [hBytes] at hPk
          rw [← bytesToPubkey_pubkeyToBytes (readPubkey sTf (buf + MULTI_PDA_OUT_ADDR_OFF)), ← hPk]
        unfold loadPubkey loadU64 rawLoadU64
        simp only [Bind.bind, SolanaM.bind, u64_add_0, Pure.pure, SolanaM.pure]
        rw [← hEq]
        rfl
      have hBumpRead : loadU8 buf MULTI_PDA_OUT_BUMP_OFF sTf = .ok bump sTf := by
        unfold loadU8 rawLoadU8 SvmState.readU8
        have hOut : sTf.mem (buf + MULTI_PDA_OUT_BUMP_OFF) = bump := by
          rw [SvmState.writeBytes_mem_outside _ _ _ _ (by omega) (Or.inr (by omega))]
          change (if buf + MULTI_PDA_OUT_BUMP_OFF == buf + MULTI_PDA_OUT_BUMP_OFF then bump else _) = bump
          rw [beq_self_eq_true]
          rfl
        rw [hOut]
      have hOutTf : ∀ a : UInt64, a.toNat < buf.toNat ∨ s.stackSp.toNat ≤ a.toNat → sTf.mem a = s.mem a :=
        fun a ha => by
          rw [SvmState.writeBytes_mem_outside _ _ _ _ (by omega) (by omega)]
          have hNe : a ≠ buf + MULTI_PDA_OUT_BUMP_OFF := fun h => by
            have := congrArg UInt64.toNat h
            omega
          change (if a == buf + MULTI_PDA_OUT_BUMP_OFF then bump else sW.mem a) = s.mem a
          rw [beq_false_of_ne hNe]
          exact hOutW a ha
      have hReq0 : SolanaM.require ((0 : UInt64) == 0) err sTf = .ok () sTf := rfl
      refine ⟨sTf, ?_, memStackOr_of_stackWindow (by omega) hRoom.2 hOutTf,
        hMetaW.trans hTfMeta.1, hTfMeta.2.trans hSpW⟩
      dsimp only
      rw [step_bind hAlloc, step_bind hW, step_bind hTfR, step_bind hReq0, step_bind hPkRead, step_bind hBumpRead]
      rfl
  exact hFinish (tryFindPda (spec.prefixSeedBytes x) (pubkeyToBytes (spec.progKey x)))
    (fun _ _ h => (tryFindPda_some_spec _ _ h).2.2.2.1) hTfRun

/-- Exact `iff` soundness and completeness of `PdaSpecN.findPda` execution. -/
theorem findPda_ok_iff {ι : Type} {l : Nat} (spec : PdaSpecN ι) (err : UInt64)
    {x : Query.Inputs ι} {cur : Query.Cursor ι} {s : SvmState} (pk : Pubkey) (bump : UInt8)
    (hDec : Query.Decodes l x cur s)
    (hSeedsLe : spec.seeds.length ≤ 14)
    (hConst : constBytesTotal spec.prefixSeeds ≤ MULTI_PDA_CONST_CAP)
    (hProgFit : spec.prog.fits x)
    (hProgAbove : s.stackSp.toNat ≤ (spec.prog.ptr cur).toNat ∧ (spec.prog.ptr cur).toNat + 32 ≤ 2 ^ 64)
    (hAll : ∀ e ∈ spec.prefixSeeds, e.Fits x ∧ e.PtrAbove cur s.stackSp)
    (hRoom : STACK_MEM_LO.toNat + 440 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAlign : s.stackSp.toNat % 8 = 0) :
    (∃ s', spec.findPda err cur s = .ok (pk, bump) s') ↔
      tryFindPda (spec.prefixSeedBytes x) (pubkeyToBytes (spec.progKey x)) =
        some (pubkeyToBytes pk, bump) := by
  obtain ⟨s', hRun, _, _, _⟩ :=
    findPda_exec spec err hDec hSeedsLe hConst hProgFit hProgAbove hAll hRoom hAlign
  rw [← spec.findPda_eval_ok_iff err x pk bump, hRun]
  have hRes : ∀ e : Except UInt64 (Pubkey × UInt8),
      (∃ t, Query.result s' e = .ok (pk, bump) t) ↔ e = .ok (pk, bump) := fun e => by
    cases e with
    | error _ => simp [Query.result]
    | ok res => simp [Query.result]
  exact hRes (spec.findPdaEval err x)

/-- Exact execution theorem for `PdaSpecN.signerGroup`:
    writes `SolSignerSeedsC` on stack (`440B`, 0B heap), preserves `MemStackOr` and `SameMeta`,
    and `decodeSignerSeedGroup` decodes to the exact `spec.seedBytes x`. -/
theorem signerGroup_exec {ι : Type} {l : Nat} (spec : PdaSpecN ι)
    {x : Query.Inputs ι} {cur : Query.Cursor ι} {s : SvmState}
    (hDec : Query.Decodes l x cur s) (hVal : spec.Valid x cur s.stackSp)
    (hRoom : STACK_MEM_LO.toNat + 440 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    ∃ s' : SvmState,
      let buf := s.stackSp - MULTI_PDA_FRAME
      spec.signerGroup cur s = .ok (buf + MULTI_PDA_SIGNERS_OFF, 1) s' ∧
      MemStackOr s s' (fun _ => False) ∧ SameMeta s s' ∧
      s'.stackSp = buf ∧
      s'.readU64 (buf + MULTI_PDA_SIGNERS_OFF) = buf ∧
      s'.readU64 (buf + MULTI_PDA_SIGNERS_OFF + 8) = UInt64.ofNat spec.allSeeds.length ∧
      decodeSignerSeedGroup s'.mem buf spec.allSeeds.length = some (spec.seedBytes x) := by
  let buf := s.stackSp - MULTI_PDA_FRAME
  have hHiLt : STACK_MEM_HI.toNat < 2 ^ 64 := UInt64.toNat_lt _
  have hCapVal : MULTI_PDA_CONST_CAP = 128 := rfl
  have hBufVal : buf.toNat = s.stackSp.toNat - 440 := by
    have h440 : MULTI_PDA_FRAME.toNat = 440 := rfl
    rw [u64_sub_toNat_noWrap (by omega), h440]
  have hAlloc : stackAlloc MULTI_PDA_FRAME s = .ok buf { s with stackSp := buf } := rfl
  have hSigPtr : (buf + MULTI_PDA_SIGNERS_OFF).toNat = buf.toNat + 256 := by
    have hNW : buf.toNat + MULTI_PDA_SIGNERS_OFF.toNat < 2 ^ 64 := by
      change buf.toNat + 256 < 2 ^ 64
      omega
    rw [u64_add_toNat_noWrap hNW]
    rfl
  have hSig8 : (buf + MULTI_PDA_SIGNERS_OFF + 8).toNat = buf.toNat + 264 := by
    have hNW : (buf + MULTI_PDA_SIGNERS_OFF).toNat + (8 : UInt64).toNat < 2 ^ 64 := by
      rw [hSigPtr]
      change buf.toNat + 256 + 8 < 2 ^ 64
      omega
    rw [u64_add_toNat_noWrap hNW, hSigPtr]
    rfl
  let sSig0 := ({ s with stackSp := buf }).writeU64 (buf + MULTI_PDA_SIGNERS_OFF) buf
  let sSig := sSig0.writeU64 (buf + MULTI_PDA_SIGNERS_OFF + 8) (UInt64.ofNat spec.allSeeds.length)
  have hStore0 : storeU64 (buf + MULTI_PDA_SIGNERS_OFF) 0 buf { s with stackSp := buf } = .ok () sSig0 := by
    unfold storeU64 rawStoreU64
    rw [u64_add_0]
  have hStore1 : storeU64 (buf + MULTI_PDA_SIGNERS_OFF) 8 (UInt64.ofNat spec.allSeeds.length) sSig0 = .ok () sSig := rfl
  have hFrSig : ∀ a : UInt64, a.toNat < buf.toNat + 256 ∨ buf.toNat + 272 ≤ a.toNat →
      sSig.mem a = s.mem a := fun a ha => by
    rw [writeU64_mem_out _ _ a _ (by omega) (by omega),
      writeU64_mem_out _ _ a _ (by omega) (by omega)]
  have hSigR0 : sSig.readU64 (buf + MULTI_PDA_SIGNERS_OFF) = buf := by
    rw [readU64_eq_of_memEqRange (by omega) fun a ha => writeU64_mem_out _ _ a _ (by omega) (Or.inl (by
      unfold inSpan at ha
      rw [hSigPtr, show (8 : UInt64).toNat = 8 from rfl] at ha
      omega))]
    exact readU64_writeU64_same' { s with stackSp := buf } _ buf
  have hSigR1 : sSig.readU64 (buf + MULTI_PDA_SIGNERS_OFF + 8) = UInt64.ofNat spec.allSeeds.length :=
    readU64_writeU64_same' _ _ _
  have hLen16 : 0 + spec.allSeeds.length ≤ 16 := by
    simp only [PdaSpecN.allSeeds, List.length_cons, List.length_append, List.length_nil]
    have := hVal.1
    omega
  have hConst0 : 0 + constBytesTotal spec.allSeeds ≤ MULTI_PDA_CONST_CAP := by
    have := hVal.2.1
    omega
  have hBuf440 : buf.toNat + MULTI_PDA_FRAME.toNat ≤ s.stackSp.toNat := by
    change buf.toNat + 440 ≤ _
    omega
  obtain ⟨s', hW, hSp', hMeta', hDecG, hFrW⟩ :=
    writeSeedEntries_spec hDec buf s.stackSp (by omega) hBuf440 hRoom.2
      spec.allSeeds 0 0 sSig hLen16 hConst0
      hVal.2.2.2.2.2 (fun a ha => hFrSig a (Or.inr (by omega)))
  have hR0 : s'.readU64 (buf + MULTI_PDA_SIGNERS_OFF) = buf := by
    refine (readU64_eq_of_memEqRange (by omega) fun a ha => ?_).trans hSigR0
    unfold inSpan at ha
    rw [hSigPtr, show (8 : UInt64).toNat = 8 from rfl] at ha
    exact hFrW a (Or.inr (by omega)) (Or.inl (by omega))
  have hR1 : s'.readU64 (buf + MULTI_PDA_SIGNERS_OFF + 8) = UInt64.ofNat spec.allSeeds.length := by
    refine (readU64_eq_of_memEqRange (by omega) fun a ha => ?_).trans hSigR1
    unfold inSpan at ha
    rw [hSig8, show (8 : UInt64).toNat = 8 from rfl] at ha
    exact hFrW a (Or.inr (by omega)) (Or.inl (by omega))
  have hOutAll : ∀ a : UInt64, a.toNat < buf.toNat ∨ s.stackSp.toNat ≤ a.toNat → s'.mem a = s.mem a :=
    fun a ha => by
      have hC := hVal.2.1
      rw [hFrW a (by omega) (by omega)]
      exact hFrSig a (by omega)
  refine ⟨s', ?_, memStackOr_of_stackWindow (by omega) hRoom.2 hOutAll, hMeta', hSp', hR0, hR1,
    decG_zero_eq hDecG⟩
  unfold PdaSpecN.signerGroup
  dsimp only
  rw [step_bind hAlloc, step_bind hStore0, step_bind hStore1, step_bind hW]
  rfl

end LeanSVM.Verify.DslMultiPda
