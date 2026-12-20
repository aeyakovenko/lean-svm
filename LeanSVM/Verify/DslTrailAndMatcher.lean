import LeanSVM.Verify.TypedTrail
import LeanSVM.Verify.DslMultiWrite
import LeanSVM.Verify.CpiInvokeAuto
import LeanSVM.Verify.Hygiene

/-!
Declarative DSL primitives for Core Ops 10, 11, 12, and 23 (`lean-svm#128` items #10, #11, #12):
1. `dup_of` account roles (`DupRole`, `resolveRole`, `parsePrefixWithDup`, `dupRole_write_frame_sound`):
   allow specific prefix slots to be either `.distinct` (`0xFF`) or `.dupOf prev`, with exact
   `ValidSerializedInput` & `AgaveTxBounds` soundness (supporting same-owner bilateral trades),
   negative rejection of aliased `.distinct` / wrong-target dup stubs, and alias-resilient frames.
2. Variable trailing account lists (`TrailCursor`, `forEachTrail`, `findInTrail`, `TrailCheck`,
   `trailAll`, `TrailPred`, `trailFind`): zero-alloc `UInt64`-recursive loops bridged directly to
   `TypedTrail.walkAccountsLoop` / `findAccountInTrail`, with exact `valid`, `ok_iff`, oracle
   freshness checks, and key lookups.
-/
namespace LeanSVM.Verify.DslTrailAndMatcher
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.DslMultiWrite

private theorem bind_ok_of_eq {α β : Type} {m : SolanaM α} {k : α → SolanaM β}
    {s s' : SvmState} {a : α} {r : β} (hm : m s = .ok a s) (h : (m >>= k) s = .ok r s') :
    k a s = .ok r s' := by
  simp only [Bind.bind, SolanaM.bind, hm] at h
  exact h

private theorem dupSlot_hdr {s : SvmState} {input : Ptr} {specs : List SerializedAccSpec}
    {ixLen : UInt64} {j : Nat} (hj : j < specs.length) (hDup : (specs[j]'hj).isDup = true)
    (hv : ValidSerializedInput s input specs ixLen) :
    s.readU8 (accPtr input specs j) = (specs[j]'hj).dupIdx ∧
    ((specs[j]'hj).dupIdx == ABI.nonDupMarker) = false := by
  have hSlot := hv.slotsValid j hj
  unfold ValidAccSlot at hSlot
  simp only [hDup, ↓reduceIte] at hSlot
  exact ⟨hSlot.1, beq_false_of_ne hSlot.2⟩

/-! ### 1. `dup_of` Account Roles & Alias-Resilient Frames (#10) -/

inductive DupRole where
  | distinct
  | dupOf (prev : Nat)
  deriving DecidableEq, Repr

/-- Every `dupOf prev` points strictly backward to a `.distinct` canonical slot (Agave ABI). -/
def DupRole.WellFormed {k : Nat} (roles : Fin k → DupRole) : Prop :=
  ∀ i : Fin k, match roles i with
    | .distinct => True
    | .dupOf prev => ∃ hp : prev < i.val, roles ⟨prev, Nat.lt_trans hp i.isLt⟩ = .distinct

@[inline] def resolveRole {k : Nat} (roles : Fin k → DupRole) (raw : Fin k → AccountView)
    (err : UInt64) (i : Fin k) : SolanaM AccountView :=
  match roles i with
  | .distinct => AccountView.requireNonDup (raw i) err >>= fun _ => pure (raw i)
  | .dupOf prev =>
    if h : prev < k then AccountView.resolveDup (raw i) (UInt8.ofNat prev) (raw ⟨prev, h⟩) err
    else SolanaM.fail err

theorem resolveRole_pureM {k : Nat} (roles : Fin k → DupRole) (raw : Fin k → AccountView)
    (err : UInt64) (i : Fin k) : PureM (resolveRole roles raw err i) := by
  unfold resolveRole
  cases roles i with
  | distinct => exact PureM.bind (PureM.requireNonDup _ err) fun _ => PureM.pure _
  | dupOf prev =>
    by_cases h : prev < k
    · simp only [h, ↓reduceDIte]
      exact fun _ _ _ hOk => ((AccountView.resolveDup_ok_iff ..).mp hOk).1
    · simp only [h, ↓reduceDIte]
      exact fun _ _ _ hOk => nomatch hOk

def ResolvedSlotOk (input : Ptr) (specs : List SerializedAccSpec) {k : Nat} (hk : k ≤ specs.length)
    (roles : Fin k → DupRole) (i : Fin k) (v : AccountView) : Prop :=
  match roles i with
  | .distinct =>
    v = accPtr input specs i.val ∧ (specs[i.val]'(Nat.lt_of_lt_of_le i.isLt hk)).isDup = false
  | .dupOf prev =>
    (v = accPtr input specs i.val ∧ (specs[i.val]'(Nat.lt_of_lt_of_le i.isLt hk)).isDup = false) ∨
    (∃ (hp : prev < specs.length), v = accPtr input specs prev ∧ (specs[prev]'hp).isDup = false ∧
      (specs[i.val]'(Nat.lt_of_lt_of_le i.isLt hk)).isDup = true ∧
      (specs[i.val]'(Nat.lt_of_lt_of_le i.isLt hk)).dupIdx = UInt8.ofNat prev)

theorem resolveRole_ok {s s' : SvmState} {input : Ptr} {specs : List SerializedAccSpec}
    {ixLen err : UInt64} {k : Nat} (hk : k ≤ specs.length) {roles : Fin k → DupRole}
    (hwf : DupRole.WellFormed roles) {i : Fin k}
    (hPrevNd : ∀ j : Fin k, j.val < i.val → roles j = .distinct →
      (specs[j.val]'(Nat.lt_of_lt_of_le j.isLt hk)).isDup = false)
    {res : AccountView} (hv : ValidSerializedInput s input specs ixLen)
    (h : resolveRole roles (fun j => accPtr input specs j.val) err i s = .ok res s') :
    s' = s ∧ ResolvedSlotOk input specs hk roles i res := by
  have hi : i.val < specs.length := Nat.lt_of_lt_of_le i.isLt hk
  unfold resolveRole at h
  unfold ResolvedSlotOk
  have hwfi := hwf i
  cases hri : roles i with
  | distinct =>
    simp only [hri] at h ⊢
    rcases (bind_ok_iff ..).mp h with ⟨_, s1, hReq, hRet⟩
    obtain ⟨hMark, rfl⟩ := (AccountView.requireNonDup_ok_iff ..).mp hReq
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp hRet
    exact ⟨rfl, rfl, nonDup_of_marker_on_validInput hv hi hMark⟩
  | dupOf prev =>
    simp only [hri] at h hwfi ⊢
    rcases hwfi with ⟨hplt, hPrevRole⟩
    have hpk : prev < k := Nat.lt_trans hplt i.isLt
    simp only [hpk, ↓reduceDIte] at h
    obtain ⟨rfl, hCases⟩ := hv.resolveDup_ok hi h
    refine ⟨rfl, ?_⟩
    rcases hCases with ⟨rfl, hndI⟩ | ⟨rfl, hDupI, hIdxI⟩
    · exact Or.inl ⟨rfl, hndI⟩
    · exact Or.inr ⟨Nat.lt_of_lt_of_le hpk hk, rfl, hPrevNd ⟨prev, hpk⟩ hplt hPrevRole, hDupI, hIdxI⟩

theorem resolveRole_reject_dup_distinct {s : SvmState} {input : Ptr} {specs : List SerializedAccSpec}
    {ixLen err : UInt64} {k : Nat} (hk : k ≤ specs.length) {roles : Fin k → DupRole} {i : Fin k}
    (hRole : roles i = .distinct) (hDup : (specs[i.val]'(Nat.lt_of_lt_of_le i.isLt hk)).isDup = true)
    (hv : ValidSerializedInput s input specs ixLen) :
    resolveRole roles (fun j => accPtr input specs j.val) err i s = .err err s := by
  obtain ⟨hR, hBeq⟩ := dupSlot_hdr (Nat.lt_of_lt_of_le i.isLt hk) hDup hv
  unfold resolveRole
  simp only [hRole, AccountView.requireNonDup, rawLoadU8, Bind.bind, SolanaM.bind,
    SolanaM.require, SolanaM.fail, hR, hBeq, Bool.false_eq_true, ↓reduceIte]

theorem resolveRole_reject_wrong_dup {s : SvmState} {input : Ptr} {specs : List SerializedAccSpec}
    {ixLen err : UInt64} {k prev : Nat} (hk : k ≤ specs.length) {roles : Fin k → DupRole} {i : Fin k}
    (hRole : roles i = .dupOf prev) (hpk : prev < k)
    (hDup : (specs[i.val]'(Nat.lt_of_lt_of_le i.isLt hk)).isDup = true)
    (hWrong : (specs[i.val]'(Nat.lt_of_lt_of_le i.isLt hk)).dupIdx ≠ UInt8.ofNat prev)
    (hv : ValidSerializedInput s input specs ixLen) :
    resolveRole roles (fun j => accPtr input specs j.val) err i s = .err err s := by
  obtain ⟨hR, hBeq1⟩ := dupSlot_hdr (Nat.lt_of_lt_of_le i.isLt hk) hDup hv
  have hBeq2 : ((specs[i.val]'(Nat.lt_of_lt_of_le i.isLt hk)).dupIdx == UInt8.ofNat prev) = false :=
    beq_false_of_ne hWrong
  unfold resolveRole
  simp only [hRole, hpk, ↓reduceDIte, AccountView.resolveDup, rawLoadU8, Bind.bind, SolanaM.bind,
    SolanaM.require, SolanaM.fail, hR, hBeq1, hBeq2, Bool.false_eq_true, ↓reduceIte]

@[inline] def walkRawPrefix {k : Nat} : (rem start : Nat) → (start + rem = k) →
    AccountView → (Fin k → AccountView) → SolanaM ((Fin k → AccountView) × Ptr)
  | 0, _, _, cur, acc => pure (acc, cur)
  | rem + 1, start, _, cur, acc => AccountView.nextCursor cur >>= fun nxt =>
    walkRawPrefix rem (start + 1) (by omega) nxt (fun j => if j.val = start then cur else acc j)

@[inline] def resolvePrefixSlots {k : Nat} (roles : Fin k → DupRole) (raw : Fin k → AccountView)
    (err : UInt64) : (rem start : Nat) → (start + rem = k) →
    (Fin k → AccountView) → SolanaM (Fin k → AccountView)
  | 0, _, _, acc => pure acc
  | rem + 1, start, _, acc => resolveRole roles raw err ⟨start, by omega⟩ >>= fun v =>
    resolvePrefixSlots roles raw err rem (start + 1) (by omega)
      (fun j => if j.val = start then v else acc j)

/-- Single-pass prefix + trailing-cursor unpacker with `DupRole` resolution. -/
@[inline] def parsePrefixWithDup (k : Nat) (roles : Fin k → DupRole) (input : Ptr)
    (dupErr : UInt64 := Err.invalidAccountData) :
    SolanaM ((Fin k → AccountView) × Ptr × UInt64 × IxData × Ptr) := do
  let n ← Input.numAccounts input
  SolanaM.require (n >= UInt64.ofNat k) Err.notEnoughAccountKeys
  let (raw, trailStart) ← walkRawPrefix k 0 (Nat.zero_add k) (Input.firstAccount input) (fun _ => 0)
  let trailCnt := n - UInt64.ofNat k
  let after ← Input.skipAccounts trailStart trailCnt
  let ixLen ← rawLoadU64 after
  let ixPtr := after + 8
  let resolved ← resolvePrefixSlots roles raw dupErr k 0 (Nat.zero_add k) raw
  return (resolved, trailStart, trailCnt, { ptr := ixPtr, len := ixLen }, ixPtr + ixLen)

private theorem walkRawPrefix_pureM {k : Nat} (rem start : Nat) (hEq : start + rem = k)
    (cur : AccountView) (acc : Fin k → AccountView) : PureM (walkRawPrefix rem start hEq cur acc) := by
  induction rem generalizing start cur acc with
  | zero => exact PureM.pure _
  | succ r ih => exact PureM.bind (PureM.nextCursor cur) fun nxt => ih (start + 1) (by omega) nxt _

private theorem resolvePrefixSlots_pureM {k : Nat} (roles : Fin k → DupRole)
    (raw : Fin k → AccountView) (err : UInt64) (rem start : Nat) (hEq : start + rem = k)
    (acc : Fin k → AccountView) : PureM (resolvePrefixSlots roles raw err rem start hEq acc) := by
  induction rem generalizing start acc with
  | zero => exact PureM.pure _
  | succ r ih => exact PureM.bind (resolveRole_pureM roles raw err _) fun _ => ih (start + 1) (by omega) _

theorem parsePrefixWithDup_pureM (k : Nat) (roles : Fin k → DupRole) (input : Ptr)
    (dupErr : UInt64 := Err.invalidAccountData) : PureM (parsePrefixWithDup k roles input dupErr) :=
  PureM.bind (PureM.numAccounts input) fun _ => PureM.bind (PureM.require _ _) fun _ =>
    PureM.bind (walkRawPrefix_pureM k 0 _ _ _) fun ⟨raw, ts⟩ =>
      PureM.bind (PureM.skipAccounts ts _) fun after =>
        PureM.bind (PureM.rawLoadU64 after) fun _ =>
          PureM.bind (resolvePrefixSlots_pureM roles raw dupErr k 0 _ raw) fun _ => PureM.pure _

private theorem walkRawPrefix_valid {s : SvmState} {input : Ptr}
    {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s input specs ixLen) {k : Nat} (hk : k ≤ specs.length) :
    ∀ (rem start : Nat) (hEq : start + rem = k) (acc : Fin k → AccountView),
      (∀ j : Fin k, j.val < start → acc j = accPtr input specs j.val) →
      ∃ out : Fin k → AccountView,
        walkRawPrefix rem start hEq (accPtr input specs start) acc s =
          .ok (out, accPtr input specs k) s ∧ ∀ j : Fin k, out j = accPtr input specs j.val := by
  intro rem
  induction rem with
  | zero =>
    intro start hEq acc hPre
    have hsk : start = k := by omega
    subst hsk
    exact ⟨acc, rfl, fun j => hPre j j.isLt⟩
  | succ r ih =>
    intro start hEq acc hPre
    unfold walkRawPrefix
    have hNext : (AccountView.nextCursor (accPtr input specs start) >>= fun nxt =>
        walkRawPrefix r (start + 1) (by omega) nxt
          (fun j => if j.val = start then accPtr input specs start else acc j)) s =
        walkRawPrefix r (start + 1) (by omega) (accPtr input specs (start + 1))
          (fun j => if j.val = start then accPtr input specs start else acc j) s := by
      simp only [Bind.bind, SolanaM.bind, hv.nextCursor_at (k := start) (by omega)]
    obtain ⟨out, hWalk, hOut⟩ := ih (start + 1) (by omega)
      (fun j => if j.val = start then accPtr input specs start else acc j)
      (fun j hj => by
        by_cases hjs : j.val = start
        · simp [hjs]
        · simp [hjs, hPre j (by omega)])
    exact ⟨out, hNext.trans hWalk, hOut⟩

private theorem resolvePrefixSlots_valid_ok {s s' : SvmState} {input : Ptr}
    {specs : List SerializedAccSpec} {ixLen err : UInt64}
    (hv : ValidSerializedInput s input specs ixLen) {k : Nat} (hk : k ≤ specs.length)
    {roles : Fin k → DupRole} (hwf : DupRole.WellFormed roles) :
    ∀ (rem start : Nat) (hEq : start + rem = k) (acc res : Fin k → AccountView),
      (∀ j : Fin k, j.val < start → ResolvedSlotOk input specs hk roles j (acc j)) →
      resolvePrefixSlots roles (fun j => accPtr input specs j.val) err rem start hEq acc s = .ok res s' →
      s' = s ∧ ∀ j : Fin k, ResolvedSlotOk input specs hk roles j (res j) := by
  intro rem
  induction rem with
  | zero =>
    intro start hEq acc res hPre hOk
    have hsk : start = k := by omega
    subst hsk
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp hOk
    exact ⟨rfl, fun j => hPre j j.isLt⟩
  | succ r ih =>
    intro start hEq acc res hPre hOk
    unfold resolvePrefixSlots at hOk
    rcases (bind_ok_iff ..).mp hOk with ⟨v, s1, hRole, hTail⟩
    obtain ⟨rfl, hV⟩ := resolveRole_ok hk hwf (i := ⟨start, by omega⟩)
      (fun j hjlt hdj => by
        have hR := hPre j hjlt
        unfold ResolvedSlotOk at hR
        simp only [hdj] at hR
        exact hR.2) hv hRole
    exact ih (start + 1) (by omega) (fun j => if j.val = start then v else acc j) res
      (fun j hj => by
        by_cases hjs : j.val = start
        · rw [show j = ⟨start, by omega⟩ from Fin.ext hjs]
          simpa using hV
        · simp only [hjs, ↓reduceIte]
          exact hPre j (by omega)) hTail

theorem parsePrefixWithDup_ok {s s' : SvmState} {input : Ptr} {specs : List SerializedAccSpec}
    {ixLen dupErr : UInt64} {k : Nat} (hk64 : k < 2 ^ 64) {roles : Fin k → DupRole}
    (hwf : DupRole.WellFormed roles) {accs : Fin k → AccountView} {trailStart trailCnt : UInt64}
    {ix : IxData} {pid : Ptr} (hv : ValidSerializedInput s input specs ixLen)
    (h : parsePrefixWithDup k roles input dupErr s = .ok (accs, trailStart, trailCnt, ix, pid) s') :
    s' = s ∧ ∃ (hk : k ≤ specs.length),
      (∀ i : Fin k, ResolvedSlotOk input specs hk roles i (accs i)) ∧
      trailStart = nthCursorAt input specs k ∧
      trailCnt = UInt64.ofNat (specs.length - k) ∧ trailCnt.toNat = specs.length - k ∧
      ix = { ptr := afterAccsPtr input specs + 8, len := ixLen } ∧
      pid = afterAccsPtr input specs + 8 + ixLen := by
  unfold parsePrefixWithDup at h
  have hNum : Input.numAccounts input s = .ok (UInt64.ofNat specs.length) s :=
    congrArg (fun v => SvmStep.ok v s) hv.numAccsEq
  have h1 := bind_ok_of_eq hNum h
  rcases (bind_ok_iff ..).mp h1 with ⟨_, s2, hReq, h2⟩
  obtain ⟨hGe, hs2⟩ := (require_ok_iff ..).mp hReq
  rw [hs2] at h2
  have hLenLt := hv.lenLt64
  have hGeU64 : UInt64.ofNat k ≤ UInt64.ofNat specs.length := of_decide_eq_true hGe
  have hGeNat : k ≤ specs.length := by
    have hGeN := UInt64.le_iff_toNat_le.mp hGeU64
    rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLenLt, Nat.mod_eq_of_lt hk64] at hGeN
    exact hGeN
  have hSub : UInt64.ofNat specs.length - UInt64.ofNat k = UInt64.ofNat (specs.length - k) := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_sub_of_le _ _ hGeU64, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
      UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLenLt, Nat.mod_eq_of_lt hk64, Nat.mod_eq_of_lt (by omega)]
  have hSubNat : (UInt64.ofNat (specs.length - k)).toNat = specs.length - k := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  obtain ⟨raw, hWalk, hRawEq⟩ := walkRawPrefix_valid hv hGeNat k 0 (Nat.zero_add k) (fun _ => 0)
    (fun _ hj => by omega)
  have hFirst : Input.firstAccount input = accPtr input specs 0 := by
    cases specs with
    | nil => simp [Input.firstAccount, accPtr, accOffsetNat]
    | cons _ _ => simp [Input.firstAccount, accPtr, accOffsetNat]
  rw [hFirst] at h2
  have h3 := bind_ok_of_eq hWalk h2
  rw [hSub] at h3
  have hIxL : rawLoadU64 (afterAccsPtr input specs) s = .ok ixLen s :=
    congrArg (fun v => SvmStep.ok v s) hv.ixLenEq
  have h4 := bind_ok_of_eq (hv.skipAccounts_valid k hGeNat) h3
  have h5 := bind_ok_of_eq hIxL h4
  rcases (bind_ok_iff ..).mp h5 with ⟨resolved, s6, hRes, h6⟩
  rw [show raw = fun j => accPtr input specs j.val from funext hRawEq] at hRes
  obtain ⟨rfl, hSlots⟩ := resolvePrefixSlots_valid_ok hv hGeNat hwf k 0 (Nat.zero_add k) _ resolved
    (fun _ hj => by omega) hRes
  obtain ⟨hResEq, rfl⟩ := (pure_ok_iff ..).mp h6
  rcases Prod.mk.inj hResEq with ⟨rfl, hR2⟩
  rcases Prod.mk.inj hR2 with ⟨rfl, hR3⟩
  rcases Prod.mk.inj hR3 with ⟨rfl, hR4⟩
  rcases Prod.mk.inj hR4 with ⟨rfl, rfl⟩
  exact ⟨rfl, hGeNat, hSlots, rfl, rfl, hSubNat, rfl, rfl⟩

/-- Full `AgaveTxBounds` soundness of `parsePrefixWithDup` (NOT restricted to globally distinct
    `metas` keys!): supports same-owner bilateral trades (`takerOwner = lpOwner`). -/
theorem parsePrefixWithDup_agave_ok
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {s s' : SvmState}
    (hMem : s.mem = (serializeTx c metas signers ix progId).mem)
    {k : Nat} (hk64 : k < 2 ^ 64) {roles : Fin k → DupRole} (hwf : DupRole.WellFormed roles)
    {dupErr : UInt64} {accs : Fin k → AccountView} {trailStart trailCnt : UInt64}
    {ixSl : IxData} {pid : Ptr}
    (h : parsePrefixWithDup k roles ACC_MEM_LO dupErr s =
      .ok (accs, trailStart, trailCnt, ixSl, pid) s') :
    s' = s ∧ ∃ (hk : k ≤ metas.length),
      (∀ i : Fin k, ∃ (idx : Nat) (hidx : idx < metas.length),
        accs i = accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx ∧
        ((txAccSpecs c metas signers)[idx]'(txAccSpecs_length c metas signers ▸ hidx)).isDup = false ∧
        (metas[idx]'hidx).key = (metas[i.val]'(Nat.lt_of_lt_of_le i.isLt hk)).key) ∧
      (∀ i j : Fin k, i ≠ j → roles i = .distinct → roles j = .distinct →
        (metas[i.val]'(Nat.lt_of_lt_of_le i.isLt hk)).key ≠
        (metas[j.val]'(Nat.lt_of_lt_of_le j.isLt hk)).key) ∧
      trailStart = nthCursorAt ACC_MEM_LO (txAccSpecs c metas signers) k ∧
      trailCnt = UInt64.ofNat (metas.length - k) ∧ trailCnt.toNat = metas.length - k := by
  have hv := validSerializedInput_of_mem_eq hMem
    (serializeTx_valid_input_of_bounds c metas signers ix progId hB)
  obtain ⟨rfl, hkSpecs, hSlots, hTs, hTc, hTcNat, _, _⟩ := parsePrefixWithDup_ok hk64 hwf hv h
  have hk : k ≤ metas.length := by rwa [txAccSpecs_length] at hkSpecs
  refine ⟨rfl, hk, ?_, ?_, hTs, by rwa [txAccSpecs_length] at hTc, by rwa [txAccSpecs_length] at hTcNat⟩
  · intro i
    have hSi := hSlots i
    unfold ResolvedSlotOk at hSi
    cases hri : roles i with
    | distinct =>
      simp only [hri] at hSi
      exact ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk, hSi.1, hSi.2, rfl⟩
    | dupOf prev =>
      simp only [hri] at hSi
      have hhi : i.val < metas.length := Nat.lt_of_lt_of_le i.isLt hk
      rcases hSi with ⟨hEqAcc, hNdI⟩ | ⟨hpSpecs, hEqAcc, hNdPrev, hDupI, hIdxI⟩
      · exact ⟨i.val, hhi, hEqAcc, hNdI, rfl⟩
      · have hpMetas : prev < metas.length := by rwa [txAccSpecs_length] at hpSpecs
        obtain ⟨_, hKeyEq, _⟩ := txAccSpecs_dup_key_eq c metas signers hB.1 hhi hpMetas hDupI hIdxI
        exact ⟨prev, hpMetas, hEqAcc, hNdPrev, hKeyEq.symm⟩
  · intro i j hij hri hrj
    have hSi := hSlots i
    have hSj := hSlots j
    unfold ResolvedSlotOk at hSi hSj
    simp only [hri] at hSi
    simp only [hrj] at hSj
    exact (commitTx_committed_slot_disjoint c metas signers ix progId hB
      (Nat.lt_of_lt_of_le j.isLt hk) (Nat.lt_of_lt_of_le i.isLt hk)
      (fun hEq => hij (Fin.ext hEq)) hSj.2 hSi.2).1

theorem parsePrefixWithDup_not_ok_of_dup_distinct {s s' : SvmState} {input : Ptr}
    {specs : List SerializedAccSpec} {ixLen dupErr : UInt64} {k : Nat} (hk64 : k < 2 ^ 64)
    {roles : Fin k → DupRole} (hwf : DupRole.WellFormed roles)
    {i : Fin k} (hRole : roles i = .distinct) (hv : ValidSerializedInput s input specs ixLen)
    (hDup : ∀ (hi : i.val < specs.length), (specs[i.val]'hi).isDup = true)
    {res : (Fin k → AccountView) × Ptr × UInt64 × IxData × Ptr} :
    parsePrefixWithDup k roles input dupErr s ≠ .ok res s' := by
  intro hOk
  rcases res with ⟨_, _, _, _, _⟩
  obtain ⟨_, hk, hSlots, _, _, _, _, _⟩ := parsePrefixWithDup_ok hk64 hwf hv hOk
  have hSi := hSlots i
  unfold ResolvedSlotOk at hSi
  simp only [hRole] at hSi
  rw [hDup (Nat.lt_of_lt_of_le i.isLt hk)] at hSi
  exact absurd hSi.2 (by decide)

/-- Alias-resilient write-frame theorem (#10): writes to `.distinct` targets leave every account
    outside the target union unchanged whether `.dupOf` roles alias or not. -/
theorem dupRole_write_frame_sound {k m : Nat} {roles : Fin k → DupRole} {key : Fin k → Pubkey}
    (hDistKeys : ∀ i j : Fin k, i ≠ j → roles i = .distinct → roles j = .distinct → key i ≠ key j)
    (targets : Fin m → Fin k) (hTargDist : ∀ t : Fin m, roles (targets t) = .distinct)
    (fs : Fin m → Contract.Words) (db : AccountDb) :
    (∀ x : Pubkey, (∀ t : Fin m, x ≠ key (targets t)) →
      (contractN m (fun t => key (targets t)) fs).apply db x = db x) ∧
    (∀ (t₁ t₂ : Fin m), targets t₁ ≠ targets t₂ → key (targets t₁) ≠ key (targets t₂)) ∧
    (∀ (r : Fin k) (p : Nat) (hp : p < k),
      roles r = .dupOf p → roles ⟨p, hp⟩ = .distinct →
      (∀ t : Fin m, key r = key ⟨p, hp⟩ ∨ key r ≠ key (targets t)) →
      (∀ t : Fin m, (targets t).val ≠ p) →
      (contractN m (fun t => key (targets t)) fs).apply db (key r) = db (key r)) :=
  ⟨fun _ hNe => contractN_other hNe,
   fun t₁ t₂ hne => hDistKeys (targets t₁) (targets t₂) hne (hTargDist t₁) (hTargDist t₂),
   fun _ p hp _ hpDist hOr hNePrev => contractN_other fun t => by
     rcases hOr t with hEq | hNe
     · rw [hEq]
       exact hDistKeys ⟨p, hp⟩ (targets t) (fun h => hNePrev t (congrArg Fin.val h).symm)
         hpDist (hTargDist t)
     · exact hNe⟩

/-! ### 2. Variable Trailing Account Lists (#11) -/

structure TrailCursor where
  start : Ptr
  count : UInt64

private theorem u64_rem_sub_one_toNat {r : UInt64} {k : Nat} (hr : r.toNat = k + 1) :
    r ≠ 0 ∧ (r == 0) = false ∧ (r - 1).toNat = k := by
  have hNe : r ≠ 0 := fun h0 => by
    subst h0
    simp at hr
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hLe : (1 : UInt64) ≤ r := UInt64.le_iff_toNat_le.mpr (by
    rw [h1]
    omega)
  have hSub : (r - 1).toNat = k := by
    rw [UInt64.toNat_sub_of_le r 1 hLe, h1]
    omega
  exact ⟨hNe, beq_false_of_ne hNe, hSub⟩

private theorem u64_sub_one_lt {r : UInt64} (h : r ≠ 0) : (r - 1).toNat < r.toNat := by
  have hpos : 0 < r.toNat := by
    have hne : r.toNat ≠ 0 := fun hz => h (UInt64.toNat_inj.mp hz)
    omega
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hLe : (1 : UInt64) ≤ r := UInt64.le_iff_toNat_le.mpr (by
    rw [h1]
    omega)
  rw [UInt64.toNat_sub_of_le r 1 hLe, h1]
  omega

def forEachTrail (cur : AccountView) (rem : UInt64)
    (body : AccountView → SolanaM Unit) : SolanaM Unit :=
  if h : rem = 0 then pure ()
  else body cur >>= fun _ => AccountView.nextCursor cur >>= fun nxt => forEachTrail nxt (rem - 1) body
termination_by rem.toNat
decreasing_by exact u64_sub_one_lt h

def findInTrail (cur : AccountView) (rem : UInt64)
    (pred : AccountView → SolanaM Bool) : SolanaM (Option AccountView) :=
  if h : rem = 0 then pure none
  else pred cur >>= fun hit =>
    if hit then pure (some cur)
    else AccountView.nextCursor cur >>= fun nxt => findInTrail nxt (rem - 1) pred
termination_by rem.toNat
decreasing_by exact u64_sub_one_lt h

theorem forEachTrail_eq_walkAccountsLoop (cur : AccountView) (rem : UInt64)
    (body : AccountView → SolanaM Unit) :
    forEachTrail cur rem body = walkAccountsLoop cur rem (fun a _ => body a) () rem.toNat := by
  suffices ∀ (fuel : Nat) (c : AccountView) (r : UInt64), r.toNat = fuel →
      forEachTrail c r body = walkAccountsLoop c r (fun a _ => body a) () fuel from
    this rem.toNat cur rem rfl
  intro fuel
  induction fuel with
  | zero =>
    intro c r hr
    have hr0 : r = 0 := UInt64.toNat_inj.mp hr
    subst hr0
    rw [forEachTrail.eq_def]
    rfl
  | succ k ih =>
    intro c r hr
    obtain ⟨hNe, hBeq, hSub⟩ := u64_rem_sub_one_toNat hr
    rw [forEachTrail.eq_def]
    simp only [hNe, ↓reduceDIte]
    unfold walkAccountsLoop
    simp only [hBeq, Bool.false_eq_true, ↓reduceIte]
    funext s
    simp only [Bind.bind, SolanaM.bind]
    cases hB : body c s with
    | err e s1 => rfl
    | ok u s1 =>
      cases u
      dsimp only
      cases hN : AccountView.nextCursor c s1 with
      | err e s2 => rfl
      | ok nxt s2 => exact congrFun (ih nxt (r - 1) hSub) s2

theorem findInTrail_eq_findAccountInTrail (cur : AccountView) (rem : UInt64)
    (pred : AccountView → SolanaM Bool) :
    findInTrail cur rem pred = findAccountInTrail cur rem pred rem.toNat := by
  suffices ∀ (fuel : Nat) (c : AccountView) (r : UInt64), r.toNat = fuel →
      findInTrail c r pred = findAccountInTrail c r pred fuel from
    this rem.toNat cur rem rfl
  intro fuel
  induction fuel with
  | zero =>
    intro c r hr
    have hr0 : r = 0 := UInt64.toNat_inj.mp hr
    subst hr0
    rw [findInTrail.eq_def]
    rfl
  | succ k ih =>
    intro c r hr
    obtain ⟨hNe, hBeq, hSub⟩ := u64_rem_sub_one_toNat hr
    rw [findInTrail.eq_def]
    simp only [hNe, ↓reduceDIte]
    unfold findAccountInTrail
    simp only [hBeq, Bool.false_eq_true, ↓reduceIte]
    funext s
    simp only [Bind.bind, SolanaM.bind]
    cases hP : pred c s with
    | err e s1 => rfl
    | ok b s1 =>
      cases b with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, SolanaM.bind]
        cases hN : AccountView.nextCursor c s1 with
        | err e s2 => rfl
        | ok nxt s2 => exact congrFun (ih nxt (r - 1) hSub) s2

structure TrailCheck where
  run : AccountView → SolanaM Unit
  eval : SerializedAccSpec → (Ptr → UInt8) → AccountView → Except UInt64 Unit
  pureRun : ∀ a, PureM (run a)
  valid : ∀ {s : SvmState} {input : Ptr} {specs : List SerializedAccSpec} {ixLen : UInt64}
      {j : Nat} (hj : j < specs.length), ValidSerializedInput s input specs ixLen →
      run (nthCursorAt input specs j) s =
        Query.result s (eval (specs[j]'hj) s.mem (nthCursorAt input specs j))

def evalTrailAll (chk : TrailCheck) (input : Ptr) (specs : List SerializedAccSpec)
    (mem : Ptr → UInt8) (startIdx : Nat) : Nat → Except UInt64 Unit
  | 0 => .ok ()
  | n + 1 =>
    if h : startIdx < specs.length then
      match chk.eval (specs[startIdx]'h) mem (nthCursorAt input specs startIdx) with
      | .error e => .error e
      | .ok () => evalTrailAll chk input specs mem (startIdx + 1) n
    else .error Err.notEnoughAccountKeys

@[inline] def trailAll (chk : TrailCheck) (tc : TrailCursor) : SolanaM Unit :=
  forEachTrail tc.start tc.count chk.run

theorem trailAll_pureM (chk : TrailCheck) (tc : TrailCursor) : PureM (trailAll chk tc) := by
  unfold trailAll
  rw [forEachTrail_eq_walkAccountsLoop]
  exact walkAccountsLoop_pureM (fun a _ => chk.pureRun a) tc.start tc.count () tc.count.toNat

theorem trailAll_valid {s : SvmState} {input : Ptr} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s input specs ixLen)
    {startIdx : Nat} {rem : UInt64} (hBound : startIdx + rem.toNat ≤ specs.length)
    (chk : TrailCheck) :
    trailAll chk ⟨nthCursorAt input specs startIdx, rem⟩ s =
      Query.result s (evalTrailAll chk input specs s.mem startIdx rem.toNat) := by
  unfold trailAll
  rw [forEachTrail_eq_walkAccountsLoop]
  suffices ∀ (fuel step : Nat) (r : UInt64), r.toNat = fuel → step + fuel = rem.toNat →
      walkAccountsLoop (nthCursorAt input specs (startIdx + step)) r (fun a _ => chk.run a) () fuel s =
        Query.result s (evalTrailAll chk input specs s.mem (startIdx + step) fuel) from
    this rem.toNat 0 rem rfl (Nat.zero_add _)
  intro fuel
  induction fuel with
  | zero =>
    intro step r hr _
    have hr0 : r = 0 := UInt64.toNat_inj.mp hr
    subst hr0
    rfl
  | succ k ih =>
    intro step r hr hSum
    obtain ⟨_, hBeq, hSub⟩ := u64_rem_sub_one_toNat hr
    have hi : startIdx + step < specs.length := by omega
    unfold walkAccountsLoop evalTrailAll
    simp only [hBeq, Bool.false_eq_true, ↓reduceIte, hi, ↓reduceDIte, Bind.bind, SolanaM.bind]
    rw [chk.valid hi hv]
    cases hEv : chk.eval (specs[startIdx + step]'hi) s.mem (nthCursorAt input specs (startIdx + step)) with
    | error e => rfl
    | ok u =>
      cases u
      simp only [Query.result]
      have hNext : AccountView.nextCursor (nthCursorAt input specs (startIdx + step)) s =
          .ok (nthCursorAt input specs (startIdx + step + 1)) s := hv.nextCursor_at hi
      rw [hNext]
      simpa [Nat.add_assoc, Query.result] using ih (step + 1) (r - 1) hSub (by omega)

theorem evalTrailAll_ok_iff (chk : TrailCheck) (input : Ptr) (specs : List SerializedAccSpec)
    (mem : Ptr → UInt8) (startIdx : Nat) :
    ∀ (n : Nat) (hB : startIdx + n ≤ specs.length),
      (evalTrailAll chk input specs mem startIdx n = .ok () ↔
        ∀ (j : Nat) (hj : j < n),
          chk.eval (specs[startIdx + j]'(by omega)) mem (nthCursorAt input specs (startIdx + j)) =
            .ok ()) := by
  intro n
  induction n generalizing startIdx with
  | zero =>
    intro _
    simp [evalTrailAll]
  | succ k ih =>
    intro hB
    have hs : startIdx < specs.length := by omega
    unfold evalTrailAll
    simp only [hs, ↓reduceDIte]
    constructor
    · intro hOk j hj
      cases h0 : chk.eval (specs[startIdx]'hs) mem (nthCursorAt input specs startIdx) with
      | error e =>
        rw [h0] at hOk
        cases hOk
      | ok u =>
        rw [h0] at hOk
        cases j with
        | zero => exact h0
        | succ j' =>
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
            (ih (startIdx + 1) (by omega)).mp hOk j' (by omega)
    · intro hAll
      have h0 := hAll 0 (Nat.zero_lt_succ k)
      simp only [Nat.add_zero] at h0
      rw [h0]
      exact (ih (startIdx + 1) (by omega)).mpr fun j hj => by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hAll (j + 1) (by omega)

theorem trailAll_ok_iff {s s' : SvmState} {input : Ptr} {specs : List SerializedAccSpec}
    {ixLen : UInt64} (hv : ValidSerializedInput s input specs ixLen)
    {startIdx : Nat} {rem : UInt64} (hBound : startIdx + rem.toNat ≤ specs.length)
    (chk : TrailCheck) :
    trailAll chk ⟨nthCursorAt input specs startIdx, rem⟩ s = .ok () s' ↔
      s' = s ∧ ∀ (j : Nat) (hj : j < rem.toNat),
        chk.eval (specs[startIdx + j]'(by omega)) s.mem (nthCursorAt input specs (startIdx + j)) =
          .ok () := by
  rw [trailAll_valid hv hBound chk]
  cases hEv : evalTrailAll chk input specs s.mem startIdx rem.toNat with
  | error e =>
    simp only [Query.result, reduceCtorEq, false_iff]
    intro ⟨_, hAll⟩
    rw [(evalTrailAll_ok_iff chk input specs s.mem startIdx rem.toNat hBound).mpr hAll] at hEv
    cases hEv
  | ok u =>
    simp only [Query.result, SvmStep.ok.injEq, true_and]
    have hAll := (evalTrailAll_ok_iff chk input specs s.mem startIdx rem.toNat hBound).mp hEv
    exact ⟨fun hs => ⟨hs.symm, hAll⟩, fun ⟨hs, _⟩ => hs.symm⟩

structure TrailPred where
  run : AccountView → SolanaM Bool
  eval : SerializedAccSpec → (Ptr → UInt8) → AccountView → Bool
  pureRun : ∀ a, PureM (run a)
  valid : ∀ {s : SvmState} {input : Ptr} {specs : List SerializedAccSpec} {ixLen : UInt64}
      {j : Nat} (hj : j < specs.length), ValidSerializedInput s input specs ixLen →
      run (nthCursorAt input specs j) s = .ok (eval (specs[j]'hj) s.mem (nthCursorAt input specs j)) s

@[inline] def trailFind (pred : TrailPred) (tc : TrailCursor) : SolanaM (Option AccountView) :=
  findInTrail tc.start tc.count pred.run

def evalTrailFind (pred : TrailPred) (input : Ptr) (specs : List SerializedAccSpec)
    (mem : Ptr → UInt8) (startIdx : Nat) : Nat → Option AccountView
  | 0 => none
  | n + 1 =>
    if h : startIdx < specs.length then
      if pred.eval (specs[startIdx]'h) mem (nthCursorAt input specs startIdx) then
        some (nthCursorAt input specs startIdx)
      else evalTrailFind pred input specs mem (startIdx + 1) n
    else none

theorem trailFind_valid {s : SvmState} {input : Ptr} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s input specs ixLen)
    {startIdx : Nat} {rem : UInt64} (hBound : startIdx + rem.toNat ≤ specs.length)
    (pred : TrailPred) :
    trailFind pred ⟨nthCursorAt input specs startIdx, rem⟩ s =
      .ok (evalTrailFind pred input specs s.mem startIdx rem.toNat) s := by
  unfold trailFind
  rw [findInTrail_eq_findAccountInTrail]
  suffices ∀ (fuel step : Nat) (r : UInt64), r.toNat = fuel → step + fuel = rem.toNat →
      findAccountInTrail (nthCursorAt input specs (startIdx + step)) r pred.run fuel s =
        .ok (evalTrailFind pred input specs s.mem (startIdx + step) fuel) s from
    this rem.toNat 0 rem rfl (Nat.zero_add _)
  intro fuel
  induction fuel with
  | zero =>
    intro step r hr _
    have hr0 : r = 0 := UInt64.toNat_inj.mp hr
    subst hr0
    rfl
  | succ k ih =>
    intro step r hr hSum
    obtain ⟨_, hBeq, hSub⟩ := u64_rem_sub_one_toNat hr
    have hi : startIdx + step < specs.length := by omega
    unfold findAccountInTrail evalTrailFind
    simp only [hBeq, Bool.false_eq_true, ↓reduceIte, hi, ↓reduceDIte, Bind.bind, SolanaM.bind]
    rw [pred.valid hi hv]
    cases hEv : pred.eval (specs[startIdx + step]'hi) s.mem (nthCursorAt input specs (startIdx + step)) with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, SolanaM.bind]
      have hNext : AccountView.nextCursor (nthCursorAt input specs (startIdx + step)) s =
          .ok (nthCursorAt input specs (startIdx + step + 1)) s := hv.nextCursor_at hi
      rw [hNext]
      simpa [Nat.add_assoc] using ih (step + 1) (r - 1) hSub (by omega)

theorem trailFind_spec {s s' : SvmState} {input : Ptr} {specs : List SerializedAccSpec}
    {ixLen : UInt64} (hv : ValidSerializedInput s input specs ixLen)
    {startIdx : Nat} {rem : UInt64} (hBound : startIdx + rem.toNat ≤ specs.length)
    (pred : TrailPred) {res : Option AccountView}
    (h : trailFind pred ⟨nthCursorAt input specs startIdx, rem⟩ s = .ok res s') :
    s' = s ∧
    (∀ found, res = some found →
      ∃ (step : Nat) (hStep : step < rem.toNat), found = nthCursorAt input specs (startIdx + step) ∧
        pred.eval (specs[startIdx + step]'(by omega)) s.mem found = true ∧
        ∀ (j : Nat) (hj : j < step),
          pred.eval (specs[startIdx + j]'(by omega)) s.mem (nthCursorAt input specs (startIdx + j)) =
            false) ∧
    (res = none →
      ∀ (j : Nat) (hj : j < rem.toNat),
        pred.eval (specs[startIdx + j]'(by omega)) s.mem (nthCursorAt input specs (startIdx + j)) =
          false) := by
  unfold trailFind at h
  rw [findInTrail_eq_findAccountInTrail] at h
  have hSpec := findAccountInTrail_spec hv hBound
    (P := fun idx cur st =>
      ∃ hidx : idx < specs.length, pred.eval (specs[idx]'hidx) st.mem cur = true)
    (fun step hi b st' _ _ hPred => by
      rw [pred.valid hi hv] at hPred
      injection hPred with hb hs'
      subst hb
      subst hs'
      exact ⟨rfl, ⟨fun h => ⟨hi, h⟩, fun ⟨_, h⟩ => h⟩⟩) h
  rcases hSpec with ⟨hsEq, hSome, hNone⟩
  refine ⟨hsEq, fun found hF => ?_, fun hN j hj => ?_⟩
  · rcases hSome found hF with ⟨step, hStep, hEq, ⟨_, hTrue⟩, hMin⟩
    refine ⟨step, hStep, hEq, hTrue, fun j hj => ?_⟩
    cases hBool : pred.eval (specs[startIdx + j]'(by omega)) s.mem
        (nthCursorAt input specs (startIdx + j)) with
    | false => rfl
    | true => exact absurd ⟨by omega, hBool⟩ (hMin j hj)
  · cases hBool : pred.eval (specs[startIdx + j]'(by omega)) s.mem
        (nthCursorAt input specs (startIdx + j)) with
    | false => rfl
    | true => exact absurd ⟨by omega, hBool⟩ (hNone hN j hj)

/-- Declarative `TrailCheck` for oracle/market freshness checks (Ops 7, 12, 23). -/
@[inline] def TrailCheck.requireFreshWord (off curSlot maxAge err : UInt64) : TrailCheck where
  run := fun acc => do
    AccountView.requireNonDup acc err
    let len ← AccountView.dataLen acc
    SolanaM.require (len >= off + 8) err
    let ts ← loadU64 (AccountView.dataPtr acc) off
    SolanaM.require (curSlot >= ts) err
    SolanaM.require (curSlot - ts <= maxAge) err
  eval := fun spec mem acc =>
    if spec.isDup then .error err
    else if !(spec.dataLen >= off + 8) then .error err
    else
      let ts := memReadU64 mem (AccountView.dataPtr acc + off)
      if !(curSlot >= ts) then .error err
      else if !(curSlot - ts <= maxAge) then .error err
      else .ok ()
  pureRun := fun acc =>
    PureM.bind (PureM.requireNonDup acc err) fun _ => PureM.bind (PureM.dataLen acc) fun _ =>
      PureM.bind (PureM.require _ err) fun _ => PureM.bind (PureM.rawLoadU64 _) fun _ =>
        PureM.bind (PureM.require _ err) fun _ => PureM.require _ err
  valid := fun {s input specs ixLen j} hj hv => by
    cases hDup : (specs[j]'hj).isDup with
    | true =>
      obtain ⟨hR, hBeq⟩ := dupSlot_hdr hj hDup hv
      simp only [AccountView.requireNonDup, rawLoadU8, hR, SolanaM.require,
        SolanaM.fail, Bind.bind, SolanaM.bind, hBeq, Bool.false_eq_true, ↓reduceIte, Query.result]
    | false =>
      have hSlot := hv.slotsValid j hj
      unfold ValidAccSlot at hSlot
      simp only [hDup, Bool.false_eq_true, ↓reduceIte] at hSlot ⊢
      have hMark : s.readU8 (nthCursorAt input specs j) = ABI.nonDupMarker := hSlot.1
      have hLen : s.readU64 (nthCursorAt input specs j + ABI.accDataLenOffset) = (specs[j]'hj).dataLen :=
        hSlot.2.2.2.2.2.2.2.1
      simp only [AccountView.requireNonDup, AccountView.dataLen, loadU64, rawLoadU8, rawLoadU64,
        SolanaM.require, Bind.bind, SolanaM.bind, memReadU64_eq_readU64]
      rw [hMark]
      simp only [beq_self_eq_true, ↓reduceIte, SolanaM.pure]
      rw [hLen]
      by_cases h1 : (specs[j]'hj).dataLen ≥ off + 8
      · simp only [h1, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, SolanaM.pure]
        by_cases h2 : curSlot ≥ s.readU64 (AccountView.dataPtr (nthCursorAt input specs j) + off)
        · simp only [h2, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, SolanaM.pure]
          by_cases h3 : curSlot - s.readU64 (AccountView.dataPtr (nthCursorAt input specs j) + off) ≤ maxAge
          · simp only [h3, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Query.result,
              SolanaM.pure]
          · simp only [h3, decide_false, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
              Query.result, SolanaM.fail]
        · simp only [h2, decide_false, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
            Query.result, SolanaM.fail]
      · simp only [h1, decide_false, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
          Query.result, SolanaM.fail]

/-- Declarative `TrailPred` for non-dup trailing-account key lookup. -/
@[inline] def TrailPred.keyEq (targetKeyPtr : Ptr) : TrailPred where
  run := fun acc => isNonDupAcc acc >>= fun nd =>
    if nd then pubkeyEq (AccountView.keyPtr acc) targetKeyPtr else pure false
  eval := fun spec mem _ => (!spec.isDup) && decide (spec.key = memReadPubkey mem targetKeyPtr)
  pureRun := fun acc => PureM.bind (isNonDupAcc_pureM acc) fun b => by
    cases b with
    | true => exact PureM.pubkeyEq _ _
    | false => exact PureM.pure false
  valid := fun {s input specs ixLen j} hj hv => by
    cases hDup : (specs[j]'hj).isDup with
    | true =>
      obtain ⟨hR, hBeq⟩ := dupSlot_hdr hj hDup hv
      simp only [isNonDupAcc, rawLoadU8, Bind.bind, SolanaM.bind, Pure.pure,
        SolanaM.pure, hR, hBeq, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.false_and]
    | false =>
      have hSlot := hv.slotsValid j hj
      unfold ValidAccSlot at hSlot
      simp only [hDup, Bool.false_eq_true, ↓reduceIte] at hSlot ⊢
      have hMark : s.readU8 (nthCursorAt input specs j) = ABI.nonDupMarker := hSlot.1
      have hKey : readPubkey s (AccountView.keyPtr (nthCursorAt input specs j)) = (specs[j]'hj).key :=
        hSlot.2.2.2.2.1
      simp only [isNonDupAcc, rawLoadU8, hMark, beq_self_eq_true, Bind.bind, SolanaM.bind,
        Pure.pure, SolanaM.pure, ↓reduceIte, Bool.not_false, Bool.true_and]
      have hPk := (pubkeyEq_ok_iff (AccountView.keyPtr (nthCursorAt input specs j)) targetKeyPtr
        (decide (readPubkey s (AccountView.keyPtr (nthCursorAt input specs j)) =
          readPubkey s targetKeyPtr)) s s).mpr ⟨rfl, rfl⟩
      rw [hPk, hKey]
      rfl

end LeanSVM.Verify.DslTrailAndMatcher
