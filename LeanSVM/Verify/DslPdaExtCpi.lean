import LeanSVM.Verify.DslPdaExt
import LeanSVM.Verify.DslCpiEffect
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslPdaExtCpi

The wrappers of `DslPdaExt` for CPI handlers (`aeyakovenko/lean-svm#137`):
- `runCpiWithPda` / `verify_cpi_local_withPda` / `verify_cpi_withPda` (`VerifiedCpiHandler2`)
- `runCpiEffectWithPda` / `backward_ok_cpiEffect_withPda` / `verify_cpiEffect_none_withPda`
  (`VerifiedCpiEffectHandler`)
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslPdaExt

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward TxCommitFrame
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslPdaQuery LeanSVM.Verify.DslCpiEffect

/-! ### CPI Handlers (`VerifiedCpiHandler2` & `VerifiedCpiEffectHandler`) with PDA Prefix -/

/-- Execute a `VerifiedCpiHandler2` behind an extended PDA check. -/
@[inline] def runCpiWithPda {ι α β : Type} {len : UInt64}
    (chk : PdaGate ι) (h : UInt8 → VerifiedCpiHandler2 ι len α β) (clock : SolanaM UInt64)
    (p : Query.Cursor ι) : SolanaM Unit :=
  runWithPda chk (fun bump => (h bump).run clock) p

/-- Execute a `VerifiedCpiEffectHandler` behind an extended PDA check. -/
@[inline] def runCpiEffectWithPda {ι α β : Type} {len : UInt64}
    (chk : PdaGate ι) (h : UInt8 → VerifiedCpiEffectHandler ι len α β) (clock : SolanaM UInt64)
    (p : Query.Cursor ι) : SolanaM Unit :=
  runWithPda chk (fun bump => (h bump).run clock) p

private theorem cpiUpdate2_run_to_mid_of_frame {ι α β : Type} {len : UInt64}
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (u : Query.CpiUpdate2 ι len α β) (safe : u.Safe) (bound : u.Bounded)
    (bs : TxSlotBundle c ms sg ix pid ms.length) (index : ι → Fin ms.length)
    (full : ∀ q, bs.nonDup (index q) = true) {s1 w : SvmState} {clock : SolanaM UInt64}
    (hFrame1 : MemStackOr bs.sPre s1 (fun _ => False)) (slot : UInt64)
    {v : α} {res : β} {fs₁ fs₂ : Contract.Words}
    (time : TxExecState (fun _ => False) clock s1 slot w)
    (ok : u.eval (Query.inputs c ms sg ix pid index) slot = .ok (v, res, fs₁, fs₂)) :
    let mid := u.midState bs index w fs₁ fs₂
    u.run clock (Query.slotCursor bs index) s1 = u.after v slot res (Query.slotCursor bs index) mid ∧
    Contract.Encodes c ⟨pid, ms, sg⟩
      ((u.localModel (Query.inputs c ms sg ix pid index) slot).apply c.acctOrEmpty) mid := by
  obtain ⟨neKey, _, _, fit₁, _, _, fit₂⟩ := safe (Query.inputs c ms sg ix pid index) slot v res fs₁ fs₂ ok
  have hPerf := u.performs bound (x := Query.inputs c ms sg ix pid index) (p := Query.slotCursor bs index)
    bs.ixSlice_len_toNat (Query.decodeSlots bs index full hFrame1) time.run
  rw [ok] at hPerf
  have hWMem : MemStackOr bs.sPre w (fun _ => False) := fun a ha => (time.mem a ha).trans (hFrame1 a ha)
  refine ⟨hPerf.trans ((wordStores_eq_local ..).trans (wordStores_eq_local ..)), ?_⟩
  dsimp only [Query.CpiUpdate2.localModel]
  rw [ok]
  exact Query.Update2.encode_words2 (s := ⟨pid, ms, sg⟩) (b := bs) (full u.first) (full u.second)
    neKey fit₁ fit₂ hWMem rfl

/-- Local no-CPI branch validation for `VerifiedCpiHandler2` behind `chk`. -/
theorem verify_cpi_local_withPda {ι α β : Type} {len : UInt64}
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (chk : PdaGate ι) (h : UInt8 → VerifiedCpiHandler2 ι len α β)
    (safe : ∀ bump, (h bump).toCpiUpdate2.Safe) (bound : ∀ bump, (h bump).toCpiUpdate2.Bounded)
    (bs : TxSlotBundle c ms sg ix pid ms.length) (index : ι → Fin ms.length)
    (full : ∀ q, bs.nonDup (index q) = true)
    (hPdaBnd : chk.bounded (Query.inputs c ms sg ix pid index))
    (sp slot : UInt64)
    (hRoom : STACK_MEM_LO.toNat + 144 ≤ sp.toNat ∧ sp.toNat ≤ STACK_MEM_HI.toNat)
    (hAlign : sp.toNat % 8 = 0) {clock : SolanaM UInt64}
    (time : ∀ s1, MemStackOr bs.sPre s1 (fun _ => False) → s1.stackSp = sp - 144 →
      SameMeta bs.sPre s1 → ∃ w, TxExecState (fun _ => False) clock s1 slot w)
    (after_mem : let g := h (chk.bump (Query.inputs c ms sg ix pid index))
      ∀ s1 w, MemStackOr bs.sPre s1 (fun _ => False) → s1.stackSp = sp - 144 →
      SameMeta bs.sPre s1 → TxExecState (fun _ => False) clock s1 slot w →
      ∀ v res fs₁ fs₂, g.eval (Query.inputs c ms sg ix pid index) slot = .ok (v, res, fs₁, fs₂) →
        let mid := g.toCpiUpdate2.midState bs index w fs₁ fs₂
        ∃ t, g.after v slot res (Query.slotCursor bs index) mid = .ok () t ∧ t.mem = mid.mem) :
    let x := Query.inputs c ms sg ix pid index
    (guardContract (chk.matchesPda x) ((h (chk.bump x)).localModel x slot)).Validates (fun _ _ => False) ⟨pid, ms, sg⟩ c
      (runCpiWithPda chk h clock (Query.slotCursor bs index) { bs.sPre with stackSp := sp }) := by
  let x := Query.inputs c ms sg ix pid index
  let st := { bs.sPre with stackSp := sp }
  have hDec0 : Query.Decodes 0 x (Query.slotCursor bs index) st :=
    Query.decodeSlots bs index full (MemStackOr.refl bs.sPre (fun _ => False)) (Nat.zero_le _)
  have hPtrs := chk.ptrsAbove_slotCursor bs index full hRoom.2 hPdaBnd
  refine runWithPda_validates chk (fun bump => (h bump).run clock) hDec0 hPdaBnd hRoom hAlign hPtrs
    fun s1 _ hFrame1 hMeta1 hSp1 => ?_
  change ((h (chk.bump x)).localModel x slot).Validates _ _ _
    ((h (chk.bump x)).run clock (Query.slotCursor bs index) s1)
  have safe := safe (chk.bump x)
  have bound := bound (chk.bump x)
  generalize h (chk.bump x) = h at safe bound after_mem ⊢
  obtain ⟨w, hTime⟩ := time s1 hFrame1 hSp1 hMeta1
  change (h.toCpiUpdate2.localModel x slot).Validates _ _ _ (h.toCpiUpdate2.run clock (Query.slotCursor bs index) s1)
  cases eq : h.toCpiUpdate2.eval x slot with
  | error e =>
    obtain ⟨t, hErr⟩ := h.toCpiUpdate2.run_error bound (x := x) (p := Query.slotCursor bs index)
      bs.ixSlice_len_toNat (Query.decodeSlots bs index full hFrame1) hTime.run eq
    rw [hErr]
    exact .err fun hEn => by
      simp [Query.CpiUpdate2.localModel, Query.CpiUpdate2.localContract, eq, Contract.Enabled] at hEn
  | ok r =>
    obtain ⟨v, res, fs₁, fs₂⟩ := r
    obtain ⟨hRun, midEnc⟩ :=
      cpiUpdate2_run_to_mid_of_frame h.toCpiUpdate2 safe bound bs index full hFrame1 slot hTime eq
    obtain ⟨t, hAfter, hMemT⟩ := after_mem s1 w hFrame1 hSp1 hMeta1 hTime v res fs₁ fs₂ eq
    rw [hRun]
    change (h.toCpiUpdate2.localModel x slot).Validates _ _ _
      (h.after v slot res (Query.slotCursor bs index) (h.toCpiUpdate2.midState bs index w fs₁ fs₂))
    rw [hAfter]
    exact .ok ((h.toCpiUpdate2.localModel_enabled safe index slot).mpr ⟨_, eq⟩) (midEnc.of_mem_eq hMemT)

/-- Full CPI composition validation for `VerifiedCpiHandler2` behind `chk`:
    rejects before any local write or CPI on PDA mismatch, and validates
    `guardContract (chk.matchesPda x) ((h (chk.bump x)).cpiModel x slot child body)` on match. -/
theorem verify_cpi_withPda {ι α β : Type} {len : UInt64}
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (chk : PdaGate ι) (h : UInt8 → VerifiedCpiHandler2 ι len α β)
    (safe : ∀ bump, (h bump).toCpiUpdate2.Safe) (bound : ∀ bump, (h bump).toCpiUpdate2.Bounded)
    (bs : TxSlotBundle c ms sg ix pid ms.length) (index : ι → Fin ms.length)
    (full : ∀ q, bs.nonDup (index q) = true)
    (hPdaBnd : chk.bounded (Query.inputs c ms sg ix pid index))
    (sp slot : UInt64)
    (hRoom : STACK_MEM_LO.toNat + 144 ≤ sp.toNat ∧ sp.toNat ≤ STACK_MEM_HI.toNat)
    (hAlign : sp.toNat % 8 = 0) {clock : SolanaM UInt64}
    {child : Scope} {body : Contract} {pda : Pubkey → Pubkey → Prop}
    (time : ∀ s1, MemStackOr bs.sPre s1 (fun _ => False) → s1.stackSp = sp - 144 →
      SameMeta bs.sPre s1 → ∃ w, TxExecState (fun _ => False) clock s1 slot w)
    (after_req : let g := h (chk.bump (Query.inputs c ms sg ix pid index))
      ∀ s1 w, MemStackOr bs.sPre s1 (fun _ => False) → s1.stackSp = sp - 144 →
      SameMeta bs.sPre s1 → TxExecState (fun _ => False) clock s1 slot w →
      ∀ v res fs₁ fs₂ t, g.eval (Query.inputs c ms sg ix pid index) slot = .ok (v, res, fs₁, fs₂) →
        g.after v slot res (Query.slotCursor bs index) (g.toCpiUpdate2.midState bs index w fs₁ fs₂) = .ok () t →
        (⟨pid, ms, sg⟩ : Scope).grants child pda ∧
          body.Enabled pda child ((g.localModel (Query.inputs c ms sg ix pid index) slot).apply c.acctOrEmpty))
    (after_ok : let g := h (chk.bump (Query.inputs c ms sg ix pid index))
      ∀ s1 w, MemStackOr bs.sPre s1 (fun _ => False) → s1.stackSp = sp - 144 →
      SameMeta bs.sPre s1 → TxExecState (fun _ => False) clock s1 slot w →
      ∀ v res fs₁ fs₂, g.eval (Query.inputs c ms sg ix pid index) slot = .ok (v, res, fs₁, fs₂) →
        (⟨pid, ms, sg⟩ : Scope).grants child pda →
        body.Enabled pda child ((g.localModel (Query.inputs c ms sg ix pid index) slot).apply c.acctOrEmpty) →
        let mid := g.toCpiUpdate2.midState bs index w fs₁ fs₂
        ∃ t, g.after v slot res (Query.slotCursor bs index) mid = .ok () t ∧
          Query.CpiUpdate2.CpiWriteback c ⟨pid, ms, sg⟩ child
            (g.localModel (Query.inputs c ms sg ix pid index) slot) body mid t) :
    let x := Query.inputs c ms sg ix pid index
    (guardContract (chk.matchesPda x) ((h (chk.bump x)).cpiModel x slot child body)).Validates pda ⟨pid, ms, sg⟩ c
      (runCpiWithPda chk h clock (Query.slotCursor bs index) { bs.sPre with stackSp := sp }) := by
  let x := Query.inputs c ms sg ix pid index
  let st := { bs.sPre with stackSp := sp }
  have hDec0 : Query.Decodes 0 x (Query.slotCursor bs index) st :=
    Query.decodeSlots bs index full (MemStackOr.refl bs.sPre (fun _ => False)) (Nat.zero_le _)
  have hPtrs := chk.ptrsAbove_slotCursor bs index full hRoom.2 hPdaBnd
  refine runWithPda_validates chk (fun bump => (h bump).run clock) hDec0 hPdaBnd hRoom hAlign hPtrs
    fun s1 _ hFrame1 hMeta1 hSp1 => ?_
  change ((h (chk.bump x)).cpiModel x slot child body).Validates _ _ _
    ((h (chk.bump x)).run clock (Query.slotCursor bs index) s1)
  have safe := safe (chk.bump x)
  have bound := bound (chk.bump x)
  generalize h (chk.bump x) = h at safe bound after_req after_ok ⊢
  obtain ⟨w, hTime⟩ := time s1 hFrame1 hSp1 hMeta1
  change (Contract.seq (h.toCpiUpdate2.localModel x slot) (.invoke child body)).Validates pda ⟨pid, ms, sg⟩ c
    (h.toCpiUpdate2.run clock (Query.slotCursor bs index) s1)
  cases eq : h.toCpiUpdate2.eval x slot with
  | error e =>
    obtain ⟨t, hErr⟩ := h.toCpiUpdate2.run_error bound (x := x) (p := Query.slotCursor bs index)
      bs.ixSlice_len_toNat (Query.decodeSlots bs index full hFrame1) hTime.run eq
    rw [hErr]
    exact .err fun en => by
      have h1 := en.1
      simp [Query.CpiUpdate2.localModel, Query.CpiUpdate2.localContract, eq, Contract.Enabled] at h1
  | ok r =>
    obtain ⟨v, res, fs₁, fs₂⟩ := r
    obtain ⟨hRun, midEnc⟩ :=
      cpiUpdate2_run_to_mid_of_frame h.toCpiUpdate2 safe bound bs index full hFrame1 slot hTime eq
    rw [hRun]
    exact Contract.Validates.seq_invoke_of_runs
      (a := h.toCpiUpdate2.localModel x slot) (child := child) (body := body)
      (fun t hOk => ⟨(h.toCpiUpdate2.localModel_enabled safe index slot).mpr ⟨_, eq⟩,
        after_req s1 w hFrame1 hSp1 hMeta1 hTime v res fs₁ fs₂ t eq hOk⟩)
      fun _ grants bodyEn =>
        let ⟨t, hAfter, hSlots⟩ := after_ok s1 w hFrame1 hSp1 hMeta1 hTime v res fs₁ fs₂ eq grants bodyEn
        ⟨t, hAfter, Contract.Encodes.of_cpi_writeback midEnc bodyEn hSlots⟩

/-- Backward extraction for `runCpiEffectWithPda`: success certifies `chk.matchesPda x = true` and
    `h.toCpiHandler.PostSpec` from the post-check state. -/
theorem backward_ok_cpiEffect_withPda {ι α β : Type} {len : UInt64}
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (chk : PdaGate ι) (h : UInt8 → VerifiedCpiEffectHandler ι len α β) (bound : ∀ bump, (h bump).toCpiUpdate2.Bounded)
    (bs : TxSlotBundle c ms sg ix pid ms.length) (index : ι → Fin ms.length)
    (full : ∀ q, bs.nonDup (index q) = true)
    (hPdaBnd : chk.bounded (Query.inputs c ms sg ix pid index))
    (sp slot : UInt64)
    (hRoom : STACK_MEM_LO.toNat + 144 ≤ sp.toNat ∧ sp.toNat ≤ STACK_MEM_HI.toNat)
    (hAlign : sp.toNat % 8 = 0) {clock : SolanaM UInt64} {post : SvmState}
    (time : ∀ s1, MemStackOr bs.sPre s1 (fun _ => False) → s1.stackSp = sp - 144 →
      SameMeta bs.sPre s1 → ∃ w, clock s1 = .ok slot w)
    (hOk : runCpiEffectWithPda chk h clock (Query.slotCursor bs index) { bs.sPre with stackSp := sp } = .ok () post) :
    let x := Query.inputs c ms sg ix pid index
    chk.matchesPda x = true ∧
    ∃ s1 w, MemStackOr bs.sPre s1 (fun _ => False) ∧ clock s1 = .ok slot w ∧
      (h (chk.bump x)).toCpiHandler.PostSpec x slot (Query.slotCursor bs index) w post := by
  let x := Query.inputs c ms sg ix pid index
  let st := { bs.sPre with stackSp := sp }
  have hDec0 : Query.Decodes 0 x (Query.slotCursor bs index) st :=
    Query.decodeSlots bs index full (MemStackOr.refl bs.sPre (fun _ => False)) (Nat.zero_le _)
  have hPtrs := chk.ptrsAbove_slotCursor bs index full hRoom.2 hPdaBnd
  obtain ⟨hMatch, s1, hBodyOk, hFrame1, hMeta1, hSp1⟩ :=
    runWithPda_ok_elim chk (fun bump => (h bump).run clock) hDec0 hPdaBnd hRoom hAlign hPtrs hOk
  obtain ⟨w, hClock⟩ := time s1 hFrame1 hSp1 hMeta1
  have hPost := (h (chk.bump x)).toCpiHandler.backward_ok (bound _) bs.ixSlice_len_toNat
    (fun hIx => Query.decodeSlots bs index full hFrame1 hIx) hClock hBodyOk
  exact ⟨hMatch, s1, w, hFrame1, hClock, hPost⟩

/-- End-to-end `Contract.Validates` for `VerifiedCpiEffectHandler` (`.none` local branch) behind `chk`. -/
theorem verify_cpiEffect_none_withPda {ι α β : Type} {len : UInt64}
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (chk : PdaGate ι) (h : UInt8 → VerifiedCpiEffectHandler ι len α β) (hEff : ∀ bump, (h bump).effect = .none)
    (safe : ∀ bump, (h bump).toCpiUpdate2.Safe) (bound : ∀ bump, (h bump).toCpiUpdate2.Bounded)
    (bs : TxSlotBundle c ms sg ix pid ms.length) (index : ι → Fin ms.length)
    (full : ∀ q, bs.nonDup (index q) = true)
    (hPdaBnd : chk.bounded (Query.inputs c ms sg ix pid index))
    (sp slot : UInt64)
    (hRoom : STACK_MEM_LO.toNat + 144 ≤ sp.toNat ∧ sp.toNat ≤ STACK_MEM_HI.toNat)
    (hAlign : sp.toNat % 8 = 0) {clock : SolanaM UInt64}
    (time : ∀ s1, MemStackOr bs.sPre s1 (fun _ => False) → s1.stackSp = sp - 144 →
      SameMeta bs.sPre s1 → ∃ w, TxExecState (fun _ => False) clock s1 slot w) :
    let x := Query.inputs c ms sg ix pid index
    (guardContract (chk.matchesPda x) ((h (chk.bump x)).model x slot c.acctOrEmpty)).Validates
      (fun _ _ => False) ⟨pid, ms, sg⟩ c
      (runCpiEffectWithPda chk h clock (Query.slotCursor bs index) { bs.sPre with stackSp := sp }) := by
  dsimp only
  have hMod : ∀ bump, (h bump).model (Query.inputs c ms sg ix pid index) slot c.acctOrEmpty =
      (h bump).toCpiHandler.localModel (Query.inputs c ms sg ix pid index) slot := by
    simp [VerifiedCpiEffectHandler.model, hEff, VerifiedCpiEffectHandler.localModel]
  rw [hMod]
  exact verify_cpi_local_withPda chk (fun bump => (h bump).toCpiHandler) safe bound bs index full hPdaBnd sp slot
    hRoom hAlign time
    fun _ w _ _ _ _ _ _ fs₁ fs₂ _ => ⟨(h _).toCpiHandler.toCpiUpdate2.midState bs index w fs₁ fs₂,
      by simp [VerifiedCpiEffectHandler.toCpiHandler, hEff, CpiEffect.toAfter], rfl⟩

end LeanSVM.Verify.DslPdaExt

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslPdaExt."
