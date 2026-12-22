import LeanSVM.Verify.DslCloseStep
import LeanSVM.Verify.DslTrailAndMatcher

/-!
# LeanSVM.Verify.DslCloseExt

Additive account-close extensions for `lean-svm#141` (100% backwards-compatible with
`CloseWithTombstone` and `VerifiedCloseHandlerSilent`):
1. Re-exports `DslCloseStep` (`closeAccountStep`, `closeAccountTombstoneStep`, `closeAccountIf`,
   `encode_lamports_close`).
2. Dup-resolved close (`ResolvedIndexOk`, `withPrefixWithDup_valid_slotBundle`,
   `VerifiedCloseHandlerSilent.entryWithDup`, `verify_close_silent_withDup`,
   `verifiedCloseHandlerSilent_entryWithDup_backward_ok`, `VerifiedCloseTombstone`) allowing
   `dest` to alias an earlier slot (e.g., signing `owner` via `DupRole.dupOf`) while keeping
   `target ≠ dest`.
3. Composable `VerifiedCloseStage` (`prefixStage` + conditional close-on-zero or update) with
   `run`, `entry`, `entryWithDup`, `run_ok_iff`, `stage_frame`, `verify_close_stage_contract`,
   `postModel_reaped_when_closed`, `postModel_other_unchanged`, and `unroll_close_stage`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslCloseExt

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslEvent LeanSVM.Verify.DslCloseSilent LeanSVM.Verify.DslPostStage
open LeanSVM.Verify.DslTrailAndMatcher LeanSVM.Verify.DslLifecycle
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward TxCommitFrame

/-! ### 1. Dup-Resolved Account Close (`ResolvedIndexOk`, `entryWithDup`, `VerifiedCloseTombstone`) -/

/-- Witness that `resIdx : Fin n → Fin ms.length` resolves every prefix slot under `roles`
    to a non-dup slot in `b`, allowing `.dupOf prev` to alias an earlier slot (`dest == owner`). -/
structure ResolvedIndexOk {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (b : TxSlotBundle c ms sg ix pid ms.length)
    {n : Nat} (hn : n ≤ ms.length) (roles : Fin n → DupRole)
    (resIdx : Fin n → Fin ms.length) : Prop where
  nonDupRes : ∀ i : Fin n, b.nonDup (resIdx i) = true
  slotMatch : ∀ i : Fin n, match roles i with
    | .distinct => (resIdx i).val = i.val
    | .dupOf prev =>
      (resIdx i).val = i.val ∨
      ((resIdx i).val = prev ∧
        (b.specs[i.val]'(by rw [TxSlotBundle.specs, txAccSpecs_length]
                            exact Nat.lt_of_lt_of_le i.isLt hn)).isDup = true ∧
        (b.specs[i.val]'(by rw [TxSlotBundle.specs, txAccSpecs_length]
                            exact Nat.lt_of_lt_of_le i.isLt hn)).dupIdx = UInt8.ofNat prev)

private theorem resolveRole_valid_slotBundle {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {b : TxSlotBundle c ms sg ix pid ms.length}
    {n : Nat} {hn : n ≤ ms.length} {roles : Fin n → DupRole} {resIdx : Fin n → Fin ms.length}
    (hwf : DupRole.WellFormed roles) (hRes : ResolvedIndexOk b hn roles resIdx)
    {i : Fin n} {raw : Fin n → AccountView} {st : SvmState} {err : UInt64}
    (hMem : st.mem = b.sPre.mem) (hRawI : raw i = b.slotPtr i.val)
    (hPrev : ∀ j : Fin n, j.val < i.val → raw j = b.slotPtr (resIdx j).val) :
    resolveRole roles raw err i st = .ok (b.slotPtr (resIdx i).val) st := by
  have hv := validSerializedInput_of_mem_eq hMem b.validInput
  have hMatch := hRes.slotMatch i
  have hwfi := hwf i
  have hiS : i.val < b.specs.length := by
    rw [TxSlotBundle.specs, txAccSpecs_length]
    exact Nat.lt_of_lt_of_le i.isLt hn
  have hSlot := hv.slotsValid i.val hiS
  cases hri : roles i with
  | distinct =>
    simp only [hri] at hMatch
    have hNdI : (b.specs[i.val]'hiS).isDup = false := by
      simpa [TxSlotBundle.specs, hMatch] using b.hNonDup (resIdx i) (hRes.nonDupRes i)
    simp only [ValidAccSlot, hNdI] at hSlot
    have hMark : st.readU8 (b.slotPtr i.val) = ABI.nonDupMarker := hSlot.1
    unfold resolveRole
    simp only [hri, hRawI, AccountView.requireNonDup, rawLoadU8, Bind.bind, SolanaM.bind,
      SolanaM.require, hMark, beq_self_eq_true, ↓reduceIte, Pure.pure, SolanaM.pure, hMatch]
  | dupOf prev =>
    simp only [hri] at hMatch hwfi
    obtain ⟨hplt, hPrevRole⟩ := hwfi
    have hpk : prev < n := Nat.lt_trans hplt i.isLt
    have hPrevMatch := hRes.slotMatch ⟨prev, hpk⟩
    simp only [hPrevRole] at hPrevMatch
    have hRawPrev : raw ⟨prev, hpk⟩ = b.slotPtr prev := by
      rw [hPrev ⟨prev, hpk⟩ hplt, hPrevMatch]
    unfold resolveRole
    simp only [hri, hpk, ↓reduceDIte, hRawI, hRawPrev, AccountView.resolveDup,
      rawLoadU8, Bind.bind, SolanaM.bind]
    rcases hMatch with hEqI | ⟨hEqP, hDup, hIdx⟩
    · have hNdI : (b.specs[i.val]'hiS).isDup = false := by
        simpa [TxSlotBundle.specs, hEqI] using b.hNonDup (resIdx i) (hRes.nonDupRes i)
      simp only [ValidAccSlot, hNdI] at hSlot
      have hMark : st.readU8 (b.slotPtr i.val) = ABI.nonDupMarker := hSlot.1
      simp only [hMark, beq_self_eq_true, ↓reduceIte, Pure.pure, SolanaM.pure, hEqI]
    · simp only [ValidAccSlot, hDup, ↓reduceIte] at hSlot
      have hMark : st.readU8 (b.slotPtr i.val) = UInt8.ofNat prev := hSlot.1.trans hIdx
      have hNe : (UInt8.ofNat prev == ABI.nonDupMarker) = false := beq_false_of_ne (hIdx ▸ hSlot.2)
      simp only [hMark, hNe, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, hEqP]
      rfl

private theorem walkDupPrefix_valid_slotBundle {α : Type}
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {b : TxSlotBundle c ms sg ix pid ms.length}
    {n : Nat} {hn : n ≤ ms.length} {roles : Fin n → DupRole} {resIdx : Fin n → Fin ms.length}
    (hwf : DupRole.WellFormed roles) (hRes : ResolvedIndexOk b hn roles resIdx)
    {st : SvmState} {err : UInt64} (hMem : st.mem = b.sPre.mem) :
    ∀ (rem start : Nat) (hEq : start + rem = n) (acc : Fin n → AccountView)
      (cont : (Fin n → AccountView) → Ptr → SolanaM α),
      (∀ j : Fin n, j.val < start → acc j = b.slotPtr (resIdx j).val) →
      walkDupPrefix roles err rem start hEq (b.slotPtr start) acc cont st =
        cont (fun j => b.slotPtr (resIdx j).val) (b.slotPtr n) st := by
  intro rem
  induction rem with
  | zero =>
    intro start hEq acc cont hPre
    obtain rfl : start = n := by omega
    rw [show acc = fun j => b.slotPtr (resIdx j).val from funext fun j => hPre j j.isLt]
    rfl
  | succ r ih =>
    intro start hEq acc cont hPre
    have hv := validSerializedInput_of_mem_eq hMem b.validInput
    have hStep := resolveRole_valid_slotBundle (b := b) (hn := hn) (err := err) hwf hRes hMem
      (i := ⟨start, by omega⟩) (raw := fun j => if j.val = start then b.slotPtr start else acc j)
      (by simp) (fun j hj => by simpa [Nat.ne_of_lt hj] using hPre j hj)
    have hNext : AccountView.nextCursor (b.slotPtr start) st = .ok (b.slotPtr (start + 1)) st :=
      hv.nextCursor_at (by rw [TxSlotBundle.specs, txAccSpecs_length]
                           omega)
    unfold walkDupPrefix
    simp only [Bind.bind, SolanaM.bind, hStep, hNext]
    exact ih (start + 1) (by omega)
      (fun j => if j.val = start then b.slotPtr (resIdx ⟨start, by omega⟩).val else acc j)
      cont (fun j hj => by
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with hjs | hlt
        · rw [show j = ⟨start, by omega⟩ from Fin.ext hjs]
          simp
        · simpa [Nat.ne_of_lt hlt] using hPre j hlt)

/-- Forward routing theorem for `withPrefixWithDup` on any `TxSlotBundle`. -/
theorem withPrefixWithDup_valid_slotBundle {α : Type}
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c ms sg ix pid ms.length)
    {n : Nat} (hn : n ≤ ms.length) (hn64 : n < 2 ^ 64)
    {roles : Fin n → DupRole} (hwf : DupRole.WellFormed roles)
    {resIdx : Fin n → Fin ms.length} (hRes : ResolvedIndexOk b hn roles resIdx)
    {st : SvmState} (hMem : st.mem = b.sPre.mem) (dupErr : UInt64)
    (cont : (Fin n → AccountView) → Ptr → UInt64 → IxData → Ptr → SolanaM α) :
    withPrefixWithDup n roles ACC_MEM_LO dupErr cont st =
      cont (fun j => b.slotPtr (resIdx j).val) (b.slotPtr n)
        (UInt64.ofNat (ms.length - n)) b.ixSlice b.progIdPtr st := by
  have hv := validSerializedInput_of_mem_eq hMem b.validInput
  have hLenLt := hv.lenLt64
  have hLenSpec : b.specs.length = ms.length := txAccSpecs_length c ms sg
  have hLe64 : UInt64.ofNat n ≤ UInt64.ofNat b.specs.length := by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hn64,
      UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLenLt, hLenSpec]
    exact hn
  have hGe : decide (UInt64.ofNat b.specs.length ≥ UInt64.ofNat n) = true :=
    decide_eq_true hLe64
  have hSub : UInt64.ofNat b.specs.length - UInt64.ofNat n = UInt64.ofNat (ms.length - n) := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_sub_of_le _ _ hLe64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLenLt,
      UInt64.toNat_ofNat', Nat.mod_eq_of_lt hn64, UInt64.toNat_ofNat', hLenSpec,
      Nat.mod_eq_of_lt (by omega : ms.length - n < 2 ^ 64)]
  have hSkip : Input.skipAccounts (b.slotPtr n) (UInt64.ofNat (ms.length - n)) st =
      .ok (afterAccsPtr ACC_MEM_LO b.specs) st := by
    have h0 := hv.skipAccounts_valid n (hLenSpec.symm ▸ hn)
    simpa only [TxSlotBundle.slotPtr, hLenSpec] using h0
  unfold withPrefixWithDup
  simp only [Bind.bind, SolanaM.bind,
    show Input.numAccounts ACC_MEM_LO st = .ok (UInt64.ofNat b.specs.length) st from
      congrArg (fun v => SvmStep.ok v st) hv.numAccsEq,
    SolanaM.require, hGe, ↓reduceIte, SolanaM.pure, b.firstAcc_eq]
  rw [walkDupPrefix_valid_slotBundle (err := dupErr) hwf hRes hMem n 0 (Nat.zero_add n)
    (fun _ => 0) _ (fun _ hj => by omega)]
  simp only [hSub, SolanaM.bind, hSkip,
    show rawLoadU64 (afterAccsPtr ACC_MEM_LO b.specs) st = .ok (UInt64.ofNat ix.size) st from
      congrArg (fun v => SvmStep.ok v st) hv.ixLenEq]
  rfl

@[inline] def _root_.LeanSVM.Verify.DslCloseSilent.VerifiedCloseHandlerSilent.entryWithDup
    {n : Nat} {len : UInt64} {α β : Type}
    (h : VerifiedCloseHandlerSilent (Fin n) len α β) (roles : Fin n → DupRole)
    (clock : SolanaM UInt64) (dupErr : UInt64 := Err.invalidAccountData) (input : Ptr) :
    SolanaM Unit :=
  withPrefixWithDup n roles input dupErr fun slots _ _ ix pid =>
    h.run clock (Query.Cursor.fixed slots ix pid)

@[inline] def _root_.LeanSVM.Verify.DslCloseSilent.VerifiedCloseHandlerSilent.entryWithDupNoClock
    {n : Nat} {len : UInt64} {α β : Type}
    (h : VerifiedCloseHandlerSilent (Fin n) len α β) (roles : Fin n → DupRole)
    (dupErr : UInt64 := Err.invalidAccountData) (input : Ptr) : SolanaM Unit :=
  h.entryWithDup roles noClock dupErr input

/-- Chain-level `Contract.Validates` for dup-resolved silent close (`dest == owner`). -/
theorem verify_close_silent_withDup {n : Nat} {len : UInt64} {α β : Type}
    (h : VerifiedCloseHandlerSilent (Fin n) len α β)
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (safe : h.Safe) (bound : h.Bounded) (b : TxSlotBundle c ms sg ix pid ms.length)
    (hn : n ≤ ms.length) (hn64 : n < 2 ^ 64)
    {roles : Fin n → DupRole} (hwf : DupRole.WellFormed roles)
    {resIdx : Fin n → Fin ms.length} (hRes : ResolvedIndexOk b hn roles resIdx)
    (sp slot dupErr : UInt64) {clock : SolanaM UInt64} {w : SvmState}
    (time : TxExecState (fun _ => False) clock { b.sPre with stackSp := sp } slot w) :
    let x := Query.inputs c ms sg ix pid resIdx
    (h.model x slot).Validates (fun _ _ => False) ⟨pid, ms, sg⟩ c
      (h.entryWithDup roles clock dupErr ACC_MEM_LO { b.sPre with stackSp := sp }) := by
  refine h.verify_close_silent safe bound b resIdx hRes.nonDupRes sp slot time ?_
  exact withPrefixWithDup_valid_slotBundle (st := { b.sPre with stackSp := sp })
    b hn hn64 hwf hRes rfl dupErr _

theorem verifiedCloseHandlerSilent_entryWithDup_backward_ok
    {n : Nat} {len : UInt64} {α β : Type}
    (h : VerifiedCloseHandlerSilent (Fin n) len α β) (bound : h.Bounded)
    {roles : Fin n → DupRole} (hn64 : n < 2 ^ 64) (hwf : DupRole.WellFormed roles)
    {s w post : SvmState} {input : Ptr} {specs : List SerializedAccSpec} {ixLen dupErr : UInt64}
    {clock : SolanaM UInt64} {slot : UInt64}
    (hv : ValidSerializedInput s input specs ixLen)
    (time : clock s = .ok slot w)
    (hOk : h.entryWithDup roles clock dupErr input s = .ok () post) :
    ∃ (hn : n ≤ specs.length) (accs : Fin n → AccountView),
      let cur : Query.Cursor (Fin n) :=
        Query.Cursor.fixed accs { ptr := afterAccsPtr input specs + 8, len := ixLen }
         (afterAccsPtr input specs + 8 + ixLen)
      h.run clock cur s = .ok () post ∧
      (∀ i : Fin n, ResolvedSlotOk input specs hn roles i (accs i)) ∧
      ∀ (x : Query.Inputs (Fin n)),
        cur.ix.len.toNat = x.ix.size →
        (len.toNat ≤ x.ix.size → Query.Decodes len.toNat x cur s) →
        AccountView.lamports (cur.slot h.target) w = .ok (x.acct h.target).lamports w →
        AccountView.lamports (cur.slot h.dest) w = .ok (x.acct h.dest).lamports w →
        h.PostSpec x slot w post (cur.slot h.target) (cur.slot h.dest) := by
  unfold VerifiedCloseHandlerSilent.entryWithDup at hOk
  obtain ⟨hn, accs, hRes, _, hRun⟩ := withPrefixWithDup_ok hn64 hwf hv hOk
  exact ⟨hn, accs, hRun, hRes, fun x hPkt hDec hLamT hLamD =>
    h.backward_ok bound hPkt hDec time hLamT hLamD hRun⟩

/-- Additive silent close-with-tombstone handler (`lean-svm#141`): 0 log CU + mandatory non-zero
    `tombstone` written last at `tombstoneOff`, plus `entryWithDup` for `dest == owner`. -/
structure VerifiedCloseTombstone (ι : Type) (len : UInt64) (α β : Type) where
  target       : ι
  dest         : ι
  specs        : List (ι × AccountSpec ι)
  distinct     : List (ι × ι) := []
  errAlias     : UInt64 := Err.invalidAccountData
  tombstoneOff : UInt64 := 0
  tombstone    : UInt64
  tombstone_ne : tombstone ≠ 0
  read         : Query ι len.toNat α
  compute      : α → UInt64 → Query.Scalar β
  clearFields  : α → UInt64 → β → LeanSVM.Writes

namespace VerifiedCloseTombstone

variable {ι α β : Type} {len : UInt64} (h : VerifiedCloseTombstone ι len α β)

@[inline] def toSilent : VerifiedCloseHandlerSilent ι len α β :=
  ⟨h.target, h.dest, h.specs, h.distinct, h.errAlias, h.read, h.compute,
    fun a slot b => writesSnoc (h.clearFields a slot b) h.tombstoneOff h.tombstone⟩

@[inline] def run (clock : SolanaM UInt64) (p : Query.Cursor ι) : SolanaM Unit :=
  h.toSilent.run clock p

@[inline] def runNoClock (p : Query.Cursor ι) : SolanaM Unit :=
  h.toSilent.runNoClock p

@[inline] def entryWithDup {n : Nat} (h : VerifiedCloseTombstone (Fin n) len α β)
    (roles : Fin n → DupRole) (clock : SolanaM UInt64)
    (dupErr : UInt64 := Err.invalidAccountData) (input : Ptr) : SolanaM Unit :=
  h.toSilent.entryWithDup roles clock dupErr input

@[inline] def entryWithDupNoClock {n : Nat} (h : VerifiedCloseTombstone (Fin n) len α β)
    (roles : Fin n → DupRole) (dupErr : UInt64 := Err.invalidAccountData) (input : Ptr) :
    SolanaM Unit :=
  h.toSilent.entryWithDupNoClock roles dupErr input

def eval (x : Query.Inputs ι) (slot : UInt64) : Except UInt64 Contract.Words :=
  h.toSilent.eval x slot

def model (x : Query.Inputs ι) (slot : UInt64) : Contract :=
  h.toSilent.model x slot

theorem tombstone_last {x : Query.Inputs ι} {slot : UInt64} {fs : Contract.Words}
    (hEv : h.eval x slot = .ok fs) :
    ∃ init, fs = init ++ [(h.tombstoneOff, h.tombstone)] ∧ h.tombstone ≠ 0 :=
  let ⟨_, _, a, _, b, _, hFs⟩ := (Query.Close.eval_ok ..).mp hEv
  ⟨(h.clearFields a slot b).words, hFs.symm, h.tombstone_ne⟩

theorem tombstone_final_data {c : Chain} {x : Query.Inputs ι} {slot : UInt64}
    {fs : Contract.Words} {j : Nat} (hEv : h.eval x slot = .ok fs) (hj : j < 8)
    (hFit : h.tombstoneOff.toNat + 8 ≤ (c.acctOrEmpty (x.key h.target)).data.size) :
    byteArrayRead (((h.model x slot).apply c.acctOrEmpty (x.key h.target)).data)
      (h.tombstoneOff.toNat + j) = (u64ToLeBytes h.tombstone)[j]'hj ∧ h.tombstone ≠ 0 := by
  obtain ⟨init, rfl, hNz⟩ := h.tombstone_last hEv
  refine ⟨?_, hNz⟩
  unfold model VerifiedCloseHandlerSilent.model Query.Close.model
  rw [show h.toSilent.toCloseModel.eval x slot = .ok (init ++ [(h.tombstoneOff, h.tombstone)]) from hEv]
  simp only [Query.Close.contract, Contract.apply, toSilent, VerifiedCloseHandlerSilent.toCloseModel,
    ↓reduceIte, contract_words_apply_data]
  exact applyWordsBytes_snoc_byte hj hFit

end VerifiedCloseTombstone

/-! ### 2. Composable Close-as-a-Step (`VerifiedCloseStage`) -/

/-- Composable close-as-a-step handler (`lean-svm#141`): runs `prefixStage` followed by
    declarative guards/reads/compute and conditional close (`shouldClose = true`) or in-place
    update (`shouldClose = false`), plus optional `DeclEvent` (default `silent`, 0 CU).

    `specs` are checked after `prefixStage`. The prefix must check for itself every account it uses, including
    that it holds lamports (`Query.requireLamports`). -/
structure VerifiedCloseStage (ι : Type) (len : UInt64) (γ α β : Type) where
  prefixStage  : Query.Cursor ι → SolanaM γ
  target       : ι
  dest         : ι
  specs        : γ → List (ι × AccountSpec ι) := fun _ => []
  distinct     : γ → List (ι × ι) := fun _ => []
  errAlias     : UInt64 := Err.invalidAccountData
  read         : γ → Query ι len.toNat α
  compute      : γ → α → UInt64 → Query.Scalar β
  shouldClose  : γ → α → UInt64 → β → Bool := fun _ _ _ _ => true
  closeFields  : γ → α → UInt64 → β → LeanSVM.Writes
  updateFields : γ → α → UInt64 → β → LeanSVM.Writes := fun _ _ _ _ => LeanSVM.Writes.nil
  event        : γ → α → UInt64 → β → DeclEvent := fun _ _ _ _ => DeclEvent.silent

namespace VerifiedCloseStage

variable {ι γ α β : Type} {len : UInt64} (h : VerifiedCloseStage ι len γ α β)

@[inline] def run (clock : SolanaM UInt64) (p : Query.Cursor ι) : SolanaM Unit := do
  let g ← h.prefixStage p
  SolanaM.require (p.ix.len >= len) Err.invalidInstructionData
  let a ← (guardedRead (h.specs g) h.errAlias (h.distinct g) (h.read g)).run p
  let slot ← clock
  let b ← (h.compute g a slot).run
  if h.shouldClose g a slot b then
    let sameTD ← pubkeyEq (AccountView.keyPtr (p.slot h.target)) (AccountView.keyPtr (p.slot h.dest))
    SolanaM.require (!sameTD) h.errAlias
    closeAccountStep (p.slot h.target) (p.slot h.dest) (h.closeFields g a slot b)
  else
    (h.updateFields g a slot b).emit (AccountView.dataPtr (p.slot h.target)) (pure ())
  (h.event g a slot b).emit

@[inline] def runNoClock (p : Query.Cursor ι) : SolanaM Unit :=
  h.run noClock p

@[inline] def entry {n : Nat} (h : VerifiedCloseStage (Fin n) len γ α β)
    (clock : SolanaM UInt64) (dupErr : UInt64 := Err.invalidAccountData) (input : Ptr) :
    SolanaM Unit :=
  parsePrefixStrict n input dupErr >>= h.run clock

@[inline] def entryWithDup {n : Nat} (h : VerifiedCloseStage (Fin n) len γ α β)
    (roles : Fin n → DupRole) (clock : SolanaM UInt64)
    (dupErr : UInt64 := Err.invalidAccountData) (input : Ptr) : SolanaM Unit :=
  withPrefixWithDup n roles input dupErr fun slots _ _ ix pid =>
    h.run clock (Query.Cursor.fixed slots ix pid)

def Bounded (g : γ) : Prop :=
  ∀ x : Query.Inputs ι, len.toNat ≤ x.ix.size →
    (guardedRead (h.specs g) h.errAlias (h.distinct g) (h.read g)).bounded x

theorem bounded_of (g : γ)
    (hWf : ∀ p ∈ h.specs g, p.2.WellFormed)
    (hRead : ∀ x, len.toNat ≤ x.ix.size → (∀ p ∈ h.specs g, p.2.Sat x p.1) →
      (∀ p ∈ h.distinct g, x.key p.1 ≠ x.key p.2) → (h.read g).bounded x) :
    h.Bounded g :=
  guardedRead_bounded (h.specs g) h.errAlias (h.distinct g) (h.read g) hWf hRead

structure PostOk (g : γ) (xMid : Query.Inputs ι) (slot : UInt64) (a : α) (b : β) : Prop where
  ixFits        : len.toNat ≤ xMid.ix.size
  specsOk       : ∀ p ∈ h.specs g, p.2.Sat xMid p.1
  distOk        : ∀ p ∈ h.distinct g, xMid.key p.1 ≠ xMid.key p.2
  readOk        : (h.read g).eval xMid = .ok a
  compOk        : (h.compute g a slot).eval = .ok b
  closeDistinct : h.shouldClose g a slot b = true → xMid.key h.target ≠ xMid.key h.dest
  noOv          : h.shouldClose g a slot b = true →
    (xMid.acct h.dest).lamports.toNat + (xMid.acct h.target).lamports.toNat < 2 ^ 64

def evalPost (g : γ) (xMid : Query.Inputs ι) (slot : UInt64) :
    Except UInt64 (Bool × Contract.Words × DeclEvent) := do
  if xMid.ix.size < len.toNat then throw Err.invalidInstructionData
  let a ← (guardedRead (h.specs g) h.errAlias (h.distinct g) (h.read g)).eval xMid
  let b ← (h.compute g a slot).eval
  if h.shouldClose g a slot b then
    if xMid.key h.target == xMid.key h.dest then throw h.errAlias
    if (xMid.acct h.dest).lamports.toNat + (xMid.acct h.target).lamports.toNat < 2 ^ 64 then
      return (true, (h.closeFields g a slot b).words, h.event g a slot b)
    else throw Err.arithmeticOverflow
  else
    return (false, (h.updateFields g a slot b).words, h.event g a slot b)

def postContract (target dest : Pubkey) (lam : UInt64) :
    Except UInt64 (Bool × Contract.Words × DeclEvent) → Contract
  | .error _ => .require false
  | .ok (true, fs, _) => .seq (.words target fs) (.transfer target dest lam)
  | .ok (false, fs, _) => .words target fs

def postModel (g : γ) (xMid : Query.Inputs ι) (slot : UInt64) : Contract :=
  postContract (xMid.key h.target) (xMid.key h.dest) (xMid.acct h.target).lamports
    (h.evalPost g xMid slot)

def postState (p : Query.Cursor ι) (w : SvmState) (g : γ) (xMid : Query.Inputs ι)
    (a : α) (slot : UInt64) (b : β) : SvmState :=
  (h.event g a slot b).nextState
    (closeIfPostState (h.shouldClose g a slot b) (p.slot h.target) (p.slot h.dest)
      (h.closeFields g a slot b).words (h.updateFields g a slot b).words
      (xMid.acct h.target).lamports (xMid.acct h.dest).lamports w)

theorem evalPost_ok_iff (g : γ) (xMid : Query.Inputs ι) (slot : UInt64)
    (closed : Bool) (fs : Contract.Words) (ev : DeclEvent) :
    h.evalPost g xMid slot = .ok (closed, fs, ev) ↔
      ∃ a b, h.PostOk g xMid slot a b ∧
        h.shouldClose g a slot b = closed ∧
        (if closed then (h.closeFields g a slot b).words
         else (h.updateFields g a slot b).words) = fs ∧
        h.event g a slot b = ev := by
  unfold evalPost
  by_cases hIx : len.toNat ≤ xMid.ix.size
  · simp only [Nat.not_lt.mpr hIx, ↓reduceIte, succeeds_bind]
    constructor
    · rintro ⟨a, hFull, b, hComp, hTail⟩
      obtain ⟨hS, hD, hR⟩ :=
        (guardedRead_eval_ok_iff (h.specs g) h.errAlias (h.distinct g) (h.read g) xMid a).mp hFull
      cases hSc : h.shouldClose g a slot b with
      | true =>
        simp only [hSc, ↓reduceIte] at hTail
        by_cases hEqK : xMid.key h.target = xMid.key h.dest
        · simp only [hEqK, beq_self_eq_true, ↓reduceIte] at hTail
          cases hTail
        · have hBeqF : (xMid.key h.target == xMid.key h.dest) = false := beq_false_of_ne hEqK
          simp only [hBeqF, Bool.false_eq_true, ↓reduceIte] at hTail
          by_cases hNw : (xMid.acct h.dest).lamports.toNat + (xMid.acct h.target).lamports.toNat < 2 ^ 64
          · simp only [hNw, ↓reduceIte, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hTail
            obtain ⟨rfl, rfl, rfl⟩ := hTail
            exact ⟨a, b, ⟨hIx, hS, hD, hR, hComp, fun _ => hEqK, fun _ => hNw⟩, hSc, rfl, rfl⟩
          · simp only [hNw, ↓reduceIte] at hTail
            cases hTail
      | false =>
        simp only [hSc, Bool.false_eq_true, ↓reduceIte, Pure.pure, Except.pure,
          Except.ok.injEq, Prod.mk.injEq] at hTail
        obtain ⟨rfl, rfl, rfl⟩ := hTail
        exact ⟨a, b, ⟨hIx, hS, hD, hR, hComp, fun h => Bool.noConfusion (hSc.symm.trans h),
          fun h => Bool.noConfusion (hSc.symm.trans h)⟩, hSc, rfl, rfl⟩
    · rintro ⟨a, b, hOk, hSc, hFs, hEv⟩
      refine ⟨a, (guardedRead_eval_ok_iff ..).mpr ⟨hOk.specsOk, hOk.distOk, hOk.readOk⟩, b, hOk.compOk, ?_⟩
      cases hSc' : h.shouldClose g a slot b with
      | true =>
        obtain rfl : closed = true := hSc.symm.trans hSc'
        have hBeqF : (xMid.key h.target == xMid.key h.dest) = false :=
          beq_false_of_ne (hOk.closeDistinct hSc')
        simp only [↓reduceIte] at hFs ⊢
        simp only [hBeqF, Bool.false_eq_true, ↓reduceIte, hOk.noOv hSc', Pure.pure, Except.pure, hFs, hEv]
      | false =>
        obtain rfl : closed = false := hSc.symm.trans hSc'
        simp only [Bool.false_eq_true, ↓reduceIte] at hFs ⊢
        simp only [Pure.pure, Except.pure, hFs, hEv]
  · simp only [Nat.lt_of_not_ge hIx, ↓reduceIte]
    exact ⟨fun hErr => (by cases hErr), fun ⟨_, _, hOk, _⟩ => absurd hOk.ixFits hIx⟩

theorem run_prefix_error {p : Query.Cursor ι} {s t : SvmState} {clock : SolanaM UInt64} {e : UInt64}
    (hPre : h.prefixStage p s = .err e t) : h.run clock p s = .err e t := by
  unfold run
  simp only [Bind.bind, SolanaM.bind, hPre]

theorem run_ok_of_postOk {g : γ} {xMid : Query.Inputs ι} {p : Query.Cursor ι}
    {s sMid w : SvmState} {clock : SolanaM UInt64} {slot : UInt64} {a : α} {b : β}
    (bound : h.Bounded g)
    (hPre : h.prefixStage p s = .ok g sMid)
    (packet : p.ix.len.toNat = xMid.ix.size)
    (readsMid : len.toNat ≤ xMid.ix.size → Query.Decodes len.toNat xMid p sMid)
    (time : clock sMid = .ok slot w)
    (keyT : readPubkey w (AccountView.keyPtr (p.slot h.target)) = xMid.key h.target)
    (keyD : readPubkey w (AccountView.keyPtr (p.slot h.dest)) = xMid.key h.dest)
    (lamT : AccountView.lamports (p.slot h.target) w = .ok (xMid.acct h.target).lamports w)
    (lamD : AccountView.lamports (p.slot h.dest) w = .ok (xMid.acct h.dest).lamports w)
    (hOk : h.PostOk g xMid slot a b) :
    h.run clock p s = .ok () (h.postState p w g xMid a slot b) := by
  have enough : decide (p.ix.len ≥ len) = true := by
    rw [decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le, packet]
    exact hOk.ixFits
  have hGr := (guardedRead (h.specs g) h.errAlias (h.distinct g) (h.read g)).valid
    (readsMid hOk.ixFits) (bound xMid hOk.ixFits)
  have hFull : (guardedRead (h.specs g) h.errAlias (h.distinct g) (h.read g)).eval xMid = .ok a :=
    (guardedRead_eval_ok_iff ..).mpr ⟨hOk.specsOk, hOk.distOk, hOk.readOk⟩
  have hPk : pubkeyEq (AccountView.keyPtr (p.slot h.target)) (AccountView.keyPtr (p.slot h.dest)) w =
      .ok (decide (xMid.key h.target = xMid.key h.dest)) w := by
    rw [(pubkeyEq_ok_iff ..).mpr ⟨rfl, rfl⟩, keyT, keyD]
  unfold run postState
  simp only [Bind.bind, SolanaM.bind, hPre, SolanaM.require, enough, ↓reduceIte,
    SolanaM.pure, hGr, hFull, Query.result, time, Query.Scalar.valid, hOk.compOk]
  cases hSc : h.shouldClose g a slot b with
  | true =>
    have hNe : decide (xMid.key h.target = xMid.key h.dest) = false :=
      decide_eq_false (hOk.closeDistinct hSc)
    have hStep := closeAccountStep_ok (clearFields := h.closeFields g a slot b) lamT lamD (hOk.noOv hSc)
    simp only [↓reduceIte, SolanaM.bind, hPk, hNe, Bool.not_false, SolanaM.pure, hStep,
      DeclEvent.emit_eq, closeIfPostState]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, SolanaM.bind,
      congrFun ((h.updateFields g a slot b).valid _ _) w, wordStores_eq, Pure.pure, SolanaM.pure,
      DeclEvent.emit_eq, closeIfPostState]

theorem run_post_error {g : γ} {xMid : Query.Inputs ι} {p : Query.Cursor ι} {s sMid w : SvmState}
    {clock : SolanaM UInt64} {slot e : UInt64}
    (bound : h.Bounded g)
    (hPre : h.prefixStage p s = .ok g sMid)
    (packet : p.ix.len.toNat = xMid.ix.size)
    (readsMid : len.toNat ≤ xMid.ix.size → Query.Decodes len.toNat xMid p sMid)
    (time : clock sMid = .ok slot w)
    (keyT : readPubkey w (AccountView.keyPtr (p.slot h.target)) = xMid.key h.target)
    (keyD : readPubkey w (AccountView.keyPtr (p.slot h.dest)) = xMid.key h.dest)
    (lamT : AccountView.lamports (p.slot h.target) w = .ok (xMid.acct h.target).lamports w)
    (lamD : AccountView.lamports (p.slot h.dest) w = .ok (xMid.acct h.dest).lamports w)
    (hErr : h.evalPost g xMid slot = .error e) :
    ∃ t, h.run clock p s = .err e t := by
  have enough : decide (p.ix.len ≥ len) = true ↔ len.toNat ≤ xMid.ix.size := by
    rw [decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le, packet]
  unfold run
  unfold evalPost at hErr
  by_cases hIx : len.toNat ≤ xMid.ix.size
  · have hGr := (guardedRead (h.specs g) h.errAlias (h.distinct g) (h.read g)).valid
      (readsMid hIx) (bound xMid hIx)
    simp only [Nat.not_lt.mpr hIx, ↓reduceIte, Bind.bind, Except.bind] at hErr
    simp only [Bind.bind, SolanaM.bind, hPre, SolanaM.require, enough.mpr hIx, ↓reduceIte,
      SolanaM.pure, hGr]
    cases hq : (guardedRead (h.specs g) h.errAlias (h.distinct g) (h.read g)).eval xMid with
    | error e' =>
      rw [hq] at hErr
      cases hErr
      exact ⟨sMid, rfl⟩
    | ok a =>
      rw [hq] at hErr
      dsimp only at hErr
      simp only [Query.result, time, Query.Scalar.valid]
      cases hc : (h.compute g a slot).eval with
      | error e' =>
        rw [hc] at hErr
        cases hErr
        exact ⟨w, rfl⟩
      | ok b =>
        rw [hc] at hErr
        dsimp only at hErr
        cases hSc : h.shouldClose g a slot b with
        | false =>
          simp only [hSc, Bool.false_eq_true, ↓reduceIte, Pure.pure, Except.pure] at hErr
          cases hErr
        | true =>
          have hPk : pubkeyEq (AccountView.keyPtr (p.slot h.target)) (AccountView.keyPtr (p.slot h.dest)) w =
              .ok (decide (xMid.key h.target = xMid.key h.dest)) w := by
            rw [(pubkeyEq_ok_iff ..).mpr ⟨rfl, rfl⟩, keyT, keyD]
          simp only [hSc, ↓reduceIte] at hErr ⊢
          by_cases hEqK : xMid.key h.target = xMid.key h.dest
          · simp only [hEqK, beq_self_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hErr
            cases hErr
            simp only [SolanaM.bind, hPk, hEqK, decide_true, Bool.not_true]
            exact ⟨w, rfl⟩
          · have hBeqF : (xMid.key h.target == xMid.key h.dest) = false := beq_false_of_ne hEqK
            have hDecF : decide (xMid.key h.target = xMid.key h.dest) = false := decide_eq_false hEqK
            simp only [hBeqF, Bool.false_eq_true, ↓reduceIte] at hErr
            by_cases hNw : (xMid.acct h.dest).lamports.toNat + (xMid.acct h.target).lamports.toNat < 2 ^ 64
            · simp only [hNw, ↓reduceIte, Pure.pure, Except.pure] at hErr
              cases hErr
            · simp only [hNw, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hErr
              cases hErr
              simp only [SolanaM.bind, hPk, hDecF, Bool.not_false, ↓reduceIte,
                SolanaM.pure, closeAccountStep_overflow lamT lamD hNw]
              exact ⟨w, rfl⟩
  · simp only [Nat.lt_of_not_ge hIx, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hErr
    cases hErr
    simp only [Bind.bind, SolanaM.bind, hPre, SolanaM.require, mt enough.mp hIx]
    exact ⟨sMid, rfl⟩

/-- Exact biconditional semantics (`run_ok_iff`) for `VerifiedCloseStage`. -/
theorem run_ok_iff {g : γ} {xMid : Query.Inputs ι} {p : Query.Cursor ι}
    {s sMid w sPost : SvmState} {clock : SolanaM UInt64} {slot : UInt64}
    (bound : h.Bounded g)
    (hPre : h.prefixStage p s = .ok g sMid)
    (packet : p.ix.len.toNat = xMid.ix.size)
    (readsMid : len.toNat ≤ xMid.ix.size → Query.Decodes len.toNat xMid p sMid)
    (time : clock sMid = .ok slot w)
    (keyT : readPubkey w (AccountView.keyPtr (p.slot h.target)) = xMid.key h.target)
    (keyD : readPubkey w (AccountView.keyPtr (p.slot h.dest)) = xMid.key h.dest)
    (lamT : AccountView.lamports (p.slot h.target) w = .ok (xMid.acct h.target).lamports w)
    (lamD : AccountView.lamports (p.slot h.dest) w = .ok (xMid.acct h.dest).lamports w) :
    h.run clock p s = .ok () sPost ↔
      ∃ a b, h.PostOk g xMid slot a b ∧ sPost = h.postState p w g xMid a slot b := by
  constructor
  · intro hRun
    cases hEv : h.evalPost g xMid slot with
    | error e =>
      obtain ⟨_, hErr⟩ := h.run_post_error bound hPre packet readsMid time keyT keyD lamT lamD hEv
      rw [hRun] at hErr
      cases hErr
    | ok res =>
      rcases res with ⟨closed, fs, ev⟩
      obtain ⟨a, b, hOk, _, _, _⟩ := (h.evalPost_ok_iff g xMid slot closed fs ev).mp hEv
      have hDet := h.run_ok_of_postOk bound hPre packet readsMid time keyT keyD lamT lamD hOk
      rw [hRun] at hDet
      cases hDet
      exact ⟨a, b, hOk, rfl⟩
  · rintro ⟨a, b, hOk, rfl⟩
    exact h.run_ok_of_postOk bound hPre packet readsMid time keyT keyD lamT lamD hOk

/-- Unified `MemStackOr` frame composition across `prefixStage` + conditional close stage. -/
theorem stage_frame {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {b : TxSlotBundle c ms sg ix pid ms.length} {index : ι → Fin ms.length}
    {g : γ} {xMid : Query.Inputs ι} {s₀ s sMid w sPost : SvmState}
    {clock : SolanaM UInt64} {slot : UInt64} {Wpre : Ptr → Prop}
    (bound : h.Bounded g)
    (hPre : h.prefixStage (slotCursor b index) s = .ok g sMid)
    (hPreFrame : MemStackOr s₀ sMid Wpre)
    (hClockMem : MemStackOr sMid w (fun _ => False))
    (packet : (slotCursor b index).ix.len.toNat = xMid.ix.size)
    (readsMid : len.toNat ≤ xMid.ix.size → Query.Decodes len.toNat xMid (slotCursor b index) sMid)
    (time : clock sMid = .ok slot w)
    (keyT : readPubkey w (AccountView.keyPtr (b.slotPtr (index h.target))) = xMid.key h.target)
    (keyD : readPubkey w (AccountView.keyPtr (b.slotPtr (index h.dest))) = xMid.key h.dest)
    (lamT : AccountView.lamports (b.slotPtr (index h.target)) w = .ok (xMid.acct h.target).lamports w)
    (lamD : AccountView.lamports (b.slotPtr (index h.dest)) w = .ok (xMid.acct h.dest).lamports w)
    (hNdT : b.nonDup (index h.target) = true) (hNdD : b.nonDup (index h.dest) = true)
    (hFitC : ∀ a bVal, h.PostOk g xMid slot a bVal → h.shouldClose g a slot bVal = true →
      Contract.Fits (b.acct (index h.target)).data.size (h.closeFields g a slot bVal).words)
    (hFitE : ∀ a bVal, h.PostOk g xMid slot a bVal → h.shouldClose g a slot bVal = false →
      Contract.Fits (b.acct (index h.target)).data.size (h.updateFields g a slot bVal).words)
    (hRun : h.run clock (slotCursor b index) s = .ok () sPost) :
    MemStackOr s₀ sPost (fun x => Wpre x ∨ Query.Close.dirty b (index h.target) (index h.dest) x) := by
  obtain ⟨a, bVal, hOk, rfl⟩ := (h.run_ok_iff bound hPre packet readsMid time keyT keyD lamT lamD).mp hRun
  have hCloseMem := closeIfPostState_memStackOr (b := b)
    (i := index h.target) (j := index h.dest)
    (lam := (xMid.acct h.target).lamports) (dstLam := (xMid.acct h.dest).lamports)
    w hNdT hNdD (hFitC a bVal hOk) (hFitE a bVal hOk)
  exact hPreFrame.trans (MemStackOr.stack_then hClockMem fun x hx => hCloseMem x hx)

/-- Unified `Contract.Validates` composition across `prefixStage` + `VerifiedCloseStage`. -/
theorem verify_close_stage_contract
    {pda : Pubkey → Pubkey → Prop} {scope : Scope} {c : Chain}
    {p : Query.Cursor ι} {s : SvmState} {clock : SolanaM UInt64}
    (contract : Contract)
    (hSpec :
      (∃ e t, h.prefixStage p s = .err e t ∧ ¬ contract.Enabled pda scope c.acctOrEmpty) ∨
      ∃ g sMid w xMid slot,
        h.Bounded g ∧
        h.prefixStage p s = .ok g sMid ∧
        p.ix.len.toNat = xMid.ix.size ∧
        (len.toNat ≤ xMid.ix.size → Query.Decodes len.toNat xMid p sMid) ∧
        clock sMid = .ok slot w ∧
        readPubkey w (AccountView.keyPtr (p.slot h.target)) = xMid.key h.target ∧
        readPubkey w (AccountView.keyPtr (p.slot h.dest)) = xMid.key h.dest ∧
        AccountView.lamports (p.slot h.target) w = .ok (xMid.acct h.target).lamports w ∧
        AccountView.lamports (p.slot h.dest) w = .ok (xMid.acct h.dest).lamports w ∧
        ((∃ e, h.evalPost g xMid slot = .error e ∧ ¬ contract.Enabled pda scope c.acctOrEmpty) ∨
         (∃ a b, h.PostOk g xMid slot a b ∧
           contract.Enabled pda scope c.acctOrEmpty ∧
           Contract.Encodes c scope (contract.apply c.acctOrEmpty)
             (h.postState p w g xMid a slot b)))) :
    contract.Validates pda scope c (h.run clock p s) := by
  rcases hSpec with ⟨e, t, hPre, hDis⟩ |
      ⟨g, sMid, w, xMid, slot, bound, hPre, pkt, readsMid, time, keyT, keyD, lamT, lamD, hPost⟩
  · rw [h.run_prefix_error hPre]
    exact .err hDis
  · rcases hPost with ⟨e, hErr, hDis⟩ | ⟨a, b, hOk, hEn, hEnc⟩
    · obtain ⟨_, hRunErr⟩ := h.run_post_error bound hPre pkt readsMid time keyT keyD lamT lamD hErr
      rw [hRunErr]
      exact .err hDis
    · rw [h.run_ok_of_postOk bound hPre pkt readsMid time keyT keyD lamT lamD hOk]
      exact .ok hEn hEnc

theorem postModel_other_unchanged (g : γ) (xMid : Query.Inputs ι) (slot : UInt64)
    (db : AccountDb) {k : Pubkey} (neT : k ≠ xMid.key h.target) (neD : k ≠ xMid.key h.dest) :
    (h.postModel g xMid slot).apply db k = db k := by
  unfold postModel postContract
  cases h.evalPost g xMid slot with
  | error _ => rfl
  | ok res =>
    rcases res with ⟨closed, fs, _⟩
    cases closed with
    | true =>
      simp only [Contract.apply, neT, neD, ↓reduceIte]
      exact Query.Update2.words_other (xMid.key h.target) k fs db neT
    | false => exact Query.Update2.words_other (xMid.key h.target) k fs db neT

theorem postModel_reaped_when_closed {c : Chain} {s : Scope}
    (g : γ) (xMid : Query.Inputs ι) (slot : UInt64) {fs : Contract.Words} {ev : DeclEvent}
    (hEv : h.evalPost g xMid slot = .ok (true, fs, ev))
    (hAcctT : xMid.acct h.target = c.acctOrEmpty (xMid.key h.target))
    (hWrT : metaIsWritable s.metas (xMid.key h.target) = true) :
    (h.postModel g xMid slot).commit s c (xMid.key h.target) = none := by
  unfold postModel postContract
  rw [hEv, hAcctT]
  simp only [Contract.commit, Contract.apply, hWrT, ↓reduceIte,
    Contract.words_lamports, UInt64.sub_self, BEq.rfl]

end VerifiedCloseStage

/-! ### 3. Zero-Alloc `unroll_close_stage` Macro (Kernel-`Eq.refl` sBPF Lowering) -/

macro "unroll_close_stage " "[" ds:ident,* "]" t:term : term =>
  `(unroll_multi [LeanSVM.Verify.DslCloseExt.VerifiedCloseStage.run,
    LeanSVM.Verify.DslCloseExt.VerifiedCloseStage.runNoClock,
    LeanSVM.Verify.DslCloseExt.VerifiedCloseStage.entryWithDup,
    LeanSVM.Verify.DslCloseExt.VerifiedCloseTombstone.run,
    LeanSVM.Verify.DslCloseExt.VerifiedCloseTombstone.runNoClock,
    LeanSVM.Verify.DslCloseExt.VerifiedCloseTombstone.entryWithDup,
    LeanSVM.Verify.DslCloseExt.VerifiedCloseTombstone.entryWithDupNoClock,
    LeanSVM.Verify.DslCloseExt.VerifiedCloseTombstone.toSilent,
    LeanSVM.Verify.DslCloseSilent.VerifiedCloseHandlerSilent.run,
    LeanSVM.Verify.DslCloseSilent.VerifiedCloseHandlerSilent.runNoClock,
    LeanSVM.Verify.DslCloseSilent.VerifiedCloseHandlerSilent.entryWithDup,
    LeanSVM.Verify.DslCloseSilent.VerifiedCloseHandlerSilent.entryWithDupNoClock,
    LeanSVM.Verify.DslCloseSilent.VerifiedCloseHandlerSilent.tailSilent,
    LeanSVM.Verify.DslTrailAndMatcher.withPrefixWithDup,
    LeanSVM.Verify.DslTrailAndMatcher.walkDupPrefix,
    LeanSVM.Verify.DslTrailAndMatcher.resolveRole,
    LeanSVM.Verify.DslCloseExt.closeAccountIf,
    LeanSVM.Verify.DslCloseExt.closeAccountStep,
    LeanSVM.Verify.DslCloseExt.closeAccountTombstoneStep,
    LeanSVM.Verify.DslCloseSilent.zeroFillWrites,
    LeanSVM.Verify.DslLifecycle.writesSnoc,
    $ds,*] $t)

end LeanSVM.Verify.DslCloseExt

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslCloseExt."
