import LeanSVM.Verify.DslUnrollAttr
import LeanSVM.Verify.TypedTrail
import LeanSVM.Verify.DslMultiWrite
import LeanSVM.Verify.CpiInvokeAuto
/-! Declarative DSL primitives (`lean-svm#128` #10/#11/#12): `dup_of` roles w/ alias-resilient frames,
variable trailing account lists, and untrusted-matcher CPI-then-read w/ named `CounterpartySpec`. -/
namespace LeanSVM.Verify.DslTrailAndMatcher
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.DslEvent LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.CpiInvokeAuto
private theorem bind_ok_of_eq {α β : Type} {m : SolanaM α} {k : α → SolanaM β} {s s' : SvmState} {a : α} {r : β}
    (hm : m s = .ok a s) (h : (m >>= k) s = .ok r s') : k a s = .ok r s' := by
  simpa only [Bind.bind, SolanaM.bind, hm] using h
private theorem bind_eq_step {α β : Type} {m : SolanaM α} {k : α → SolanaM β} {s : SvmState} {a : α} {r : SvmStep β}
    (hm : m s = .ok a s) (hk : k a s = r) : (m >>= k) s = r := by simp only [Bind.bind, SolanaM.bind, hm, hk]
private theorem require_bind_ok {β : Type} {c : Bool} {err : UInt64} {k : Unit → SolanaM β} {s s' : SvmState} {r : β}
    (h : (SolanaM.require c err >>= k) s = .ok r s') : c = true ∧ k () s = .ok r s' := by
  rcases (bind_ok_iff ..).mp h with ⟨_, _, hR, hK⟩
  obtain ⟨hc, rfl⟩ := (require_ok_iff ..).mp hR
  exact ⟨hc, hK⟩
private theorem req_q {α : Type} (c : Bool) (err : UInt64) (k : Unit → SolanaM α) (e : Except UInt64 α)
    (s : SvmState) (h : c = true → k () s = Query.result s e) :
    (SolanaM.require c err >>= k) s = Query.result s (if !c then .error err else e) := by
  cases c with | false => rfl | true => exact h rfl
private theorem req_end (c : Bool) (err : UInt64) (s : SvmState) :
    SolanaM.require c err s = Query.result s (if !c then .error err else .ok ()) := by
  cases c with | false => rfl | true => rfl
private theorem pubkeyEq_eval (a b : Ptr) (s : SvmState) :
    pubkeyEq a b s = .ok (decide (readPubkey s a = readPubkey s b)) s := (pubkeyEq_ok_iff a b _ s s).mpr ⟨rfl, rfl⟩
private theorem dupSlot_hdr {s : SvmState} {input : Ptr} {specs : List SerializedAccSpec} {ixLen : UInt64} {j : Nat}
    (hj : j < specs.length) (hDup : (specs[j]'hj).isDup = true) (hv : ValidSerializedInput s input specs ixLen) :
    s.readU8 (accPtr input specs j) = (specs[j]'hj).dupIdx ∧ ((specs[j]'hj).dupIdx == ABI.nonDupMarker) = false := by
  have hS := hv.slotsValid j hj
  simp only [ValidAccSlot, hDup, ↓reduceIte] at hS
  exact ⟨hS.1, beq_false_of_ne hS.2⟩
/-! ### 1. `dup_of` Account Roles & Alias-Resilient Frames (#10) -/
inductive DupRole where | distinct | dupOf (prev : Nat) deriving DecidableEq, Repr
def DupRole.WellFormed {k : Nat} (roles : Fin k → DupRole) : Prop :=
  ∀ i : Fin k, match roles i with
    | .distinct => True | .dupOf prev => ∃ hp : prev < i.val, roles ⟨prev, Nat.lt_trans hp i.isLt⟩ = .distinct
@[inline, dsl_unroll] def resolveRole {k : Nat} (roles : Fin k → DupRole) (raw : Fin k → AccountView) (err : UInt64)
    (i : Fin k) : SolanaM AccountView := match roles i with
  | .distinct => AccountView.requireNonDup (raw i) err >>= fun _ => pure (raw i)
  | .dupOf prev => if h : prev < k then
      AccountView.resolveDup (raw i) (UInt8.ofNat prev) (raw ⟨prev, h⟩) err else SolanaM.fail err
def ResolvedSlotOk (input : Ptr) (specs : List SerializedAccSpec) {k : Nat} (hk : k ≤ specs.length)
    (roles : Fin k → DupRole) (i : Fin k) (v : AccountView) : Prop := match roles i with
  | .distinct => v = accPtr input specs i.val ∧ (specs[i.val]'(Nat.lt_of_lt_of_le i.isLt hk)).isDup = false
  | .dupOf prev =>
    (v = accPtr input specs i.val ∧ (specs[i.val]'(Nat.lt_of_lt_of_le i.isLt hk)).isDup = false) ∨
    (∃ (hp : prev < specs.length), v = accPtr input specs prev ∧ (specs[prev]'hp).isDup = false ∧
      (specs[i.val]'(Nat.lt_of_lt_of_le i.isLt hk)).isDup = true ∧
      (specs[i.val]'(Nat.lt_of_lt_of_le i.isLt hk)).dupIdx = UInt8.ofNat prev)
@[inline, dsl_unroll] def walkDupPrefix {k : Nat} {α : Type} (roles : Fin k → DupRole) (err : UInt64) :
    (rem start : Nat) → (start + rem = k) → AccountView → (Fin k → AccountView) →
    ((Fin k → AccountView) → Ptr → SolanaM α) → SolanaM α
  | 0, _, _, cur, acc, cont => cont acc cur
  | rem + 1, start, _, cur, acc, cont =>
    resolveRole roles (fun j => if j.val = start then cur else acc j) err ⟨start, by omega⟩ >>= fun v =>
      AccountView.nextCursor cur >>= fun nxt =>
        walkDupPrefix roles err rem (start + 1) (by omega) nxt (fun j => if j.val = start then v else acc j) cont
@[inline, dsl_unroll] def withPrefixWithDup {α : Type} (k : Nat) (roles : Fin k → DupRole) (input : Ptr)
    (dupErr : UInt64 := Err.invalidAccountData)
    (cont : (Fin k → AccountView) → Ptr → UInt64 → IxData → Ptr → SolanaM α) : SolanaM α :=
  Input.numAccounts input >>= fun n => SolanaM.require (n >= UInt64.ofNat k) Err.notEnoughAccountKeys >>= fun _ =>
    walkDupPrefix roles dupErr k 0 (Nat.zero_add k) (Input.firstAccount input) (fun _ => 0)
      fun resolved trailStart => Input.skipAccounts trailStart (n - UInt64.ofNat k) >>= fun after =>
        rawLoadU64 after >>= fun ixLen =>
          cont resolved trailStart (n - UInt64.ofNat k) { ptr := after + 8, len := ixLen } (after + 8 + ixLen)
@[inline] def parsePrefixWithDup (k : Nat) (roles : Fin k → DupRole) (input : Ptr)
    (dupErr : UInt64 := Err.invalidAccountData) : SolanaM ((Fin k → AccountView) × Ptr × UInt64 × IxData × Ptr) :=
  withPrefixWithDup k roles input dupErr fun r ts tc ix pid => pure (r, ts, tc, ix, pid)
section DupProofs
variable {s s' : SvmState} {input : Ptr} {specs : List SerializedAccSpec} {ixLen err : UInt64}
theorem resolveRole_ok {k : Nat} (hk : k ≤ specs.length) {roles : Fin k → DupRole} (hwf : DupRole.WellFormed roles)
    {i : Fin k} {raw : Fin k → AccountView} (hRawI : raw i = accPtr input specs i.val)
    (hPrev : ∀ j : Fin k, j.val < i.val → roles j = .distinct →
      raw j = accPtr input specs j.val ∧ (specs[j.val]'(Nat.lt_of_lt_of_le j.isLt hk)).isDup = false)
    {res : AccountView} (hv : ValidSerializedInput s input specs ixLen)
    (h : resolveRole roles raw err i s = .ok res s') : s' = s ∧ ResolvedSlotOk input specs hk roles i res := by
  have hwfi := hwf i
  cases hri : roles i with
  | distinct =>
    simp only [resolveRole, ResolvedSlotOk, hri, hRawI] at h ⊢
    rcases (bind_ok_iff ..).mp h with ⟨_, _, hReq, hRet⟩
    obtain ⟨hMark, rfl⟩ := (AccountView.requireNonDup_ok_iff ..).mp hReq
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp hRet
    exact ⟨rfl, rfl, nonDup_of_marker_on_validInput hv (Nat.lt_of_lt_of_le i.isLt hk) hMark⟩
  | dupOf prev =>
    simp only [resolveRole, ResolvedSlotOk, hri, hRawI] at h hwfi ⊢
    rcases hwfi with ⟨hplt, hPrevRole⟩
    have hpk := Nat.lt_trans hplt i.isLt
    obtain ⟨hRawP, hNdP⟩ := hPrev ⟨prev, hpk⟩ hplt hPrevRole
    simp only [hpk, ↓reduceDIte, hRawP] at h
    obtain ⟨rfl, hC⟩ := hv.resolveDup_ok (Nat.lt_of_lt_of_le i.isLt hk) h
    exact ⟨rfl, hC.elim Or.inl fun ⟨h1, h2, h3⟩ => Or.inr ⟨Nat.lt_of_lt_of_le hpk hk, h1, hNdP, h2, h3⟩⟩
private theorem walkDupPrefix_valid_ok {α : Type} (hv : ValidSerializedInput s input specs ixLen)
    {k : Nat} (hk : k ≤ specs.length) {roles : Fin k → DupRole} (hwf : DupRole.WellFormed roles) (rem : Nat) :
    ∀ (start : Nat) (hEq : start + rem = k) (acc : Fin k → AccountView)
      (cont : (Fin k → AccountView) → Ptr → SolanaM α) (res : α),
      (∀ j : Fin k, j.val < start → ResolvedSlotOk input specs hk roles j (acc j)) →
      walkDupPrefix roles err rem start hEq (accPtr input specs start) acc cont s = .ok res s' →
      ∃ out : Fin k → AccountView, (∀ j : Fin k, ResolvedSlotOk input specs hk roles j (out j)) ∧
        cont out (accPtr input specs k) s = .ok res s' := by
  induction rem with
  | zero =>
    intro start hEq acc _ _ hPre hOk
    obtain rfl : start = k := by omega
    exact ⟨acc, fun j => hPre j j.isLt, hOk⟩
  | succ r ih =>
    intro start hEq acc cont res hPre hOk
    unfold walkDupPrefix at hOk
    rcases (bind_ok_iff ..).mp hOk with ⟨v, _, hRole, hTail⟩
    obtain ⟨rfl, hV⟩ := resolveRole_ok hk hwf (i := ⟨start, by omega⟩) (by simp)
      (fun j hjlt hdj => by simpa [ResolvedSlotOk, hdj, Nat.ne_of_lt hjlt] using hPre j hjlt) hv hRole
    have hNext := bind_ok_of_eq (hv.nextCursor_at (k := start) (by omega)) hTail
    exact ih (start + 1) (by omega) (fun j => if j.val = start then v else acc j) cont res
      (fun j hj => by
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with hjs | hlt
        · rw [show j = ⟨start, by omega⟩ from Fin.ext hjs]
          simpa using hV
        · simpa [Nat.ne_of_lt hlt] using hPre j hlt) hNext
theorem withPrefixWithDup_ok {α : Type} {k : Nat} (hk64 : k < 2 ^ 64) {roles : Fin k → DupRole}
    (hwf : DupRole.WellFormed roles) {cont : (Fin k → AccountView) → Ptr → UInt64 → IxData → Ptr → SolanaM α}
    {res : α} (hv : ValidSerializedInput s input specs ixLen)
    (h : withPrefixWithDup k roles input err cont s = .ok res s') :
    ∃ (hk : k ≤ specs.length) (accs : Fin k → AccountView),
      (∀ i : Fin k, ResolvedSlotOk input specs hk roles i (accs i)) ∧
      (UInt64.ofNat (specs.length - k)).toNat = specs.length - k ∧
      cont accs (nthCursorAt input specs k) (UInt64.ofNat (specs.length - k))
        { ptr := afterAccsPtr input specs + 8, len := ixLen }
        (afterAccsPtr input specs + 8 + ixLen) s = .ok res s' := by
  unfold withPrefixWithDup at h
  have h1 := bind_ok_of_eq (m := Input.numAccounts input) (congrArg (fun v => SvmStep.ok v s) hv.numAccsEq) h
  obtain ⟨hGe, h2⟩ := require_bind_ok h1
  have hLenLt := hv.lenLt64
  have hGe6 : UInt64.ofNat k ≤ UInt64.ofNat specs.length := of_decide_eq_true hGe
  have hGeNat : k ≤ specs.length := by
    simpa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLenLt, Nat.mod_eq_of_lt hk64] using UInt64.le_iff_toNat_le.mp hGe6
  have hSub : UInt64.ofNat specs.length - UInt64.ofNat k = UInt64.ofNat (specs.length - k) :=
    UInt64.toNat_inj.mp (by
      rw [UInt64.toNat_sub_of_le _ _ hGe6]
      simp [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLenLt, Nat.mod_eq_of_lt hk64,
        Nat.mod_eq_of_lt (by omega : specs.length - k < 2 ^ 64)])
  have hFirst : Input.firstAccount input = accPtr input specs 0 := by
    cases specs with | nil => exact (UInt64.add_zero _).symm | cons _ _ => exact (UInt64.add_zero _).symm
  rw [hFirst] at h2
  obtain ⟨out, hSlots, hCont⟩ := walkDupPrefix_valid_ok hv hGeNat hwf k 0 (Nat.zero_add k)
    (fun _ => 0) _ res (fun _ hj => by omega) h2
  rw [hSub] at hCont
  have h3 := bind_ok_of_eq (hv.skipAccounts_valid k hGeNat) hCont
  have h4 := bind_ok_of_eq (m := rawLoadU64 (afterAccsPtr input specs))
    (congrArg (fun v => SvmStep.ok v s) hv.ixLenEq) h3
  exact ⟨hGeNat, out, hSlots, by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)], h4⟩
theorem parsePrefixWithDup_ok {k : Nat} (hk64 : k < 2 ^ 64) {roles : Fin k → DupRole} (hwf : DupRole.WellFormed roles)
    {accs : Fin k → AccountView} {trailStart trailCnt : UInt64} {ix : IxData} {pid : Ptr}
    (hv : ValidSerializedInput s input specs ixLen)
    (h : parsePrefixWithDup k roles input err s = .ok (accs, trailStart, trailCnt, ix, pid) s') :
    s' = s ∧ ∃ (hk : k ≤ specs.length), (∀ i : Fin k, ResolvedSlotOk input specs hk roles i (accs i)) ∧
      trailStart = nthCursorAt input specs k ∧ trailCnt = UInt64.ofNat (specs.length - k) ∧
      trailCnt.toNat = specs.length - k ∧ ix = { ptr := afterAccsPtr input specs + 8, len := ixLen } ∧
      pid = afterAccsPtr input specs + 8 + ixLen := by
  obtain ⟨hk, _, hSlots, hSubNat, hCont⟩ := withPrefixWithDup_ok hk64 hwf hv h
  rcases (pure_ok_iff ..).mp hCont with ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  exact ⟨rfl, hk, hSlots, rfl, rfl, hSubNat, rfl, rfl⟩
theorem parsePrefixWithDup_not_ok_of_dup_distinct {k : Nat} (hk64 : k < 2 ^ 64) {roles : Fin k → DupRole}
    (hwf : DupRole.WellFormed roles) {i : Fin k} (hRole : roles i = .distinct)
    (hv : ValidSerializedInput s input specs ixLen)
    (hDup : ∀ (hi : i.val < specs.length), (specs[i.val]'hi).isDup = true)
    {res : (Fin k → AccountView) × Ptr × UInt64 × IxData × Ptr} :
    parsePrefixWithDup k roles input err s ≠ .ok res s' := fun hOk => by
  obtain ⟨_, hk, hSlots, _, _, _, _, _⟩ := parsePrefixWithDup_ok hk64 hwf hv hOk
  have hSi := hSlots i
  simp only [ResolvedSlotOk, hRole, hDup (Nat.lt_of_lt_of_le i.isLt hk)] at hSi
  exact absurd hSi.2 (by decide)
end DupProofs
theorem parsePrefixWithDup_agave_ok {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} (hB : AgaveTxBounds c metas signers ix) {s s' : SvmState}
    (hMem : s.mem = (serializeTx c metas signers ix progId).mem) {k : Nat} (hk64 : k < 2 ^ 64)
    {roles : Fin k → DupRole} (hwf : DupRole.WellFormed roles) {dupErr : UInt64} {accs : Fin k → AccountView}
    {trailStart trailCnt : UInt64} {ixSl : IxData} {pid : Ptr}
    (h : parsePrefixWithDup k roles ACC_MEM_LO dupErr s = .ok (accs, trailStart, trailCnt, ixSl, pid) s') :
    let specs := txAccSpecs c metas signers
    s' = s ∧ ∃ (hk : k ≤ metas.length),
      (∀ i : Fin k, ∃ (idx : Nat) (hidx : idx < metas.length), accs i = accPtr ACC_MEM_LO specs idx ∧
        (specs[idx]'(txAccSpecs_length c metas signers ▸ hidx)).isDup = false ∧
        (metas[idx]'hidx).key = (metas[i.val]'(Nat.lt_of_lt_of_le i.isLt hk)).key) ∧
      (∀ i j : Fin k, i ≠ j → roles i = .distinct → roles j = .distinct →
        (metas[i.val]'(Nat.lt_of_lt_of_le i.isLt hk)).key ≠ (metas[j.val]'(Nat.lt_of_lt_of_le j.isLt hk)).key) ∧
      trailStart = nthCursorAt ACC_MEM_LO specs k ∧
      trailCnt = UInt64.ofNat (metas.length - k) ∧ trailCnt.toNat = metas.length - k := by
  have hv := validSerializedInput_of_mem_eq hMem (serializeTx_valid_input_of_bounds c metas signers ix progId hB)
  obtain ⟨rfl, hkSpecs, hSlots, hTs, hTc, hTcNat, _, _⟩ := parsePrefixWithDup_ok hk64 hwf hv h
  have hk : k ≤ metas.length := by rwa [txAccSpecs_length] at hkSpecs
  have hDist : ∀ i : Fin k, roles i = .distinct → accs i = accPtr ACC_MEM_LO (txAccSpecs c metas signers) i.val ∧
      ((txAccSpecs c metas signers)[i.val]'(Nat.lt_of_lt_of_le i.isLt hkSpecs)).isDup = false :=
    fun i hri => by simpa [ResolvedSlotOk, hri] using hSlots i
  refine ⟨rfl, hk, fun i => ?_, fun i j hij hri hrj =>
    (commitTx_committed_slot_disjoint c metas signers ix progId hB (Nat.lt_of_lt_of_le j.isLt hk)
      (Nat.lt_of_lt_of_le i.isLt hk) (fun hEq => hij (Fin.ext hEq)) (hDist j hrj).2 (hDist i hri).2).1,
    hTs, by rwa [txAccSpecs_length] at hTc, by rwa [txAccSpecs_length] at hTcNat⟩
  cases hri : roles i with
  | distinct => exact ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk, (hDist i hri).1, (hDist i hri).2, rfl⟩
  | dupOf prev =>
    have hSi := hSlots i
    simp only [ResolvedSlotOk, hri] at hSi
    rcases hSi with ⟨hA, hNd⟩ | ⟨hpS, hA, hNd, hD, hI⟩
    · exact ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk, hA, hNd, rfl⟩
    · have hpM : prev < metas.length := by rwa [txAccSpecs_length] at hpS
      exact ⟨prev, hpM, hA, hNd,
        (txAccSpecs_dup_key_eq c metas signers hB.1 (Nat.lt_of_lt_of_le i.isLt hk) hpM hD hI).2.1.symm⟩
theorem dupRole_write_frame_sound {k m : Nat} {roles : Fin k → DupRole} {key : Fin k → Pubkey}
    (hDistKeys : ∀ i j : Fin k, i ≠ j → roles i = .distinct → roles j = .distinct → key i ≠ key j)
    (targets : Fin m → Fin k) (hTargDist : ∀ t : Fin m, roles (targets t) = .distinct)
    (fs : Fin m → Contract.Words) (db : AccountDb) :
    (∀ x : Pubkey, (∀ t : Fin m, x ≠ key (targets t)) → (contractN m (fun t => key (targets t)) fs).apply db x = db x) ∧
    (∀ (t₁ t₂ : Fin m), targets t₁ ≠ targets t₂ → key (targets t₁) ≠ key (targets t₂)) ∧
    (∀ (r : Fin k) (p : Nat) (hp : p < k), roles r = .dupOf p → roles ⟨p, hp⟩ = .distinct →
      (∀ t : Fin m, key r = key ⟨p, hp⟩ ∨ key r ≠ key (targets t)) → (∀ t : Fin m, (targets t).val ≠ p) →
      (contractN m (fun t => key (targets t)) fs).apply db (key r) = db (key r)) :=
  ⟨fun _ hNe => contractN_other hNe, fun t₁ t₂ hne => hDistKeys _ _ hne (hTargDist t₁) (hTargDist t₂),
   fun _ p hp _ hpD hOr hNeP => contractN_other fun t => (hOr t).elim
     (fun hE => hE ▸ hDistKeys ⟨p, hp⟩ (targets t) (fun h => hNeP t (congrArg Fin.val h).symm) hpD (hTargDist t)) id⟩
/-! ### 2. Variable Trailing Account Lists (#11) -/
structure TrailCursor where
  start : Ptr
  count : UInt64
private theorem u64_rem_sub_one {r : UInt64} {k : Nat} (hr : r.toNat = k + 1) :
    r ≠ 0 ∧ (r == 0) = false ∧ (r - 1).toNat = k := by
  have hNe : r ≠ 0 := fun h0 => by simp [h0] at hr
  have h1 : (1 : UInt64).toNat = 1 := rfl
  exact ⟨hNe, beq_false_of_ne hNe, by
    rw [UInt64.toNat_sub_of_le r 1 (UInt64.le_iff_toNat_le.mpr (by omega)), h1]
    omega⟩
private theorem u64_sub_one_lt {r : UInt64} (h : r ≠ 0) : (r - 1).toNat < r.toNat := by
  have hpos : 0 < r.toNat := Nat.pos_of_ne_zero fun hz => h (UInt64.toNat_inj.mp hz)
  have ⟨_, _, hSub⟩ := u64_rem_sub_one (r := r) (k := r.toNat - 1) (by omega)
  omega
@[specialize body] def forEachTrail (cur : AccountView) (rem : UInt64) (body : AccountView → SolanaM Unit) :
    SolanaM Unit :=
  if h : rem = 0 then pure ()
  else body cur >>= fun _ => AccountView.nextCursor cur >>= fun nxt => forEachTrail nxt (rem - 1) body
termination_by rem.toNat
decreasing_by exact u64_sub_one_lt h
@[specialize pred] def findInTrail (cur : AccountView) (rem : UInt64) (pred : AccountView → SolanaM Bool) :
    SolanaM (Option AccountView) :=
  if h : rem = 0 then pure none
  else pred cur >>= fun hit => if hit then pure (some cur)
    else AccountView.nextCursor cur >>= fun nxt => findInTrail nxt (rem - 1) pred
termination_by rem.toNat
decreasing_by exact u64_sub_one_lt h
private theorem forEachTrail_eq_aux (body : AccountView → SolanaM Unit) :
    ∀ (fuel : Nat) (c : AccountView) (r : UInt64), r.toNat = fuel →
      forEachTrail c r body = walkAccountsLoop c r (fun a _ => body a) () fuel
  | 0, _, r, hr => by
    obtain rfl : r = 0 := UInt64.toNat_inj.mp hr
    rw [forEachTrail.eq_def]
    rfl
  | k + 1, c, r, hr => by
    obtain ⟨hNe, hBeq, hSub⟩ := u64_rem_sub_one hr
    rw [forEachTrail.eq_def]
    simp only [hNe, ↓reduceDIte, walkAccountsLoop, hBeq, Bool.false_eq_true, ↓reduceIte]
    exact congrArg (fun f => body c >>= fun _ => AccountView.nextCursor c >>= f)
      (funext fun nxt => forEachTrail_eq_aux body k nxt (r - 1) hSub)
theorem forEachTrail_eq_walkAccountsLoop (cur : AccountView) (rem : UInt64) (body : AccountView → SolanaM Unit) :
    forEachTrail cur rem body = walkAccountsLoop cur rem (fun a _ => body a) () rem.toNat :=
  forEachTrail_eq_aux body rem.toNat cur rem rfl
private theorem findInTrail_eq_aux (pred : AccountView → SolanaM Bool) :
    ∀ (fuel : Nat) (c : AccountView) (r : UInt64), r.toNat = fuel →
      findInTrail c r pred = findAccountInTrail c r pred fuel
  | 0, _, r, hr => by
    obtain rfl : r = 0 := UInt64.toNat_inj.mp hr
    rw [findInTrail.eq_def]
    rfl
  | k + 1, c, r, hr => by
    obtain ⟨hNe, hBeq, hSub⟩ := u64_rem_sub_one hr
    rw [findInTrail.eq_def]
    simp only [hNe, ↓reduceDIte, findAccountInTrail, hBeq, Bool.false_eq_true, ↓reduceIte]
    exact congrArg (fun f => pred c >>= fun hit => if hit then pure (some c) else AccountView.nextCursor c >>= f)
      (funext fun nxt => findInTrail_eq_aux pred k nxt (r - 1) hSub)
theorem findInTrail_eq_findAccountInTrail (cur : AccountView) (rem : UInt64) (pred : AccountView → SolanaM Bool) :
    findInTrail cur rem pred = findAccountInTrail cur rem pred rem.toNat :=
  findInTrail_eq_aux pred rem.toNat cur rem rfl
structure TrailCheck where
  run : AccountView → SolanaM Unit
  eval : SerializedAccSpec → (Ptr → UInt8) → AccountView → Except UInt64 Unit
  valid : ∀ {s : SvmState} {input : Ptr} {specs : List SerializedAccSpec} {ixLen : UInt64} {j : Nat}
      (hj : j < specs.length), ValidSerializedInput s input specs ixLen →
      run (nthCursorAt input specs j) s = Query.result s (eval (specs[j]'hj) s.mem (nthCursorAt input specs j))
def evalTrailAll (chk : TrailCheck) (input : Ptr) (specs : List SerializedAccSpec) (mem : Ptr → UInt8)
    (startIdx : Nat) : Nat → Except UInt64 Unit
  | 0 => .ok ()
  | n + 1 => if h : startIdx < specs.length then
      match chk.eval (specs[startIdx]'h) mem (nthCursorAt input specs startIdx) with
      | .error e => .error e | .ok () => evalTrailAll chk input specs mem (startIdx + 1) n
    else .error Err.notEnoughAccountKeys
@[inline] def trailAll (chk : TrailCheck) (tc : TrailCursor) : SolanaM Unit := forEachTrail tc.start tc.count chk.run
structure TrailPred where
  run : AccountView → SolanaM Bool
  eval : SerializedAccSpec → (Ptr → UInt8) → AccountView → Bool
  valid : ∀ {s : SvmState} {input : Ptr} {specs : List SerializedAccSpec} {ixLen : UInt64} {j : Nat}
      (hj : j < specs.length), ValidSerializedInput s input specs ixLen →
      run (nthCursorAt input specs j) s = .ok (eval (specs[j]'hj) s.mem (nthCursorAt input specs j)) s
@[inline] def trailFind (p : TrailPred) (tc : TrailCursor) : SolanaM (Option AccountView) :=
  findInTrail tc.start tc.count p.run
section TrailProofs
variable {s s' : SvmState} {input : Ptr} {specs : List SerializedAccSpec} {ixLen : UInt64}
private theorem trailAll_valid_aux (hv : ValidSerializedInput s input specs ixLen) (chk : TrailCheck) :
    ∀ (fuel step : Nat) (r : UInt64), r.toNat = fuel → step + fuel ≤ specs.length →
      walkAccountsLoop (nthCursorAt input specs step) r (fun a _ => chk.run a) () fuel s =
        Query.result s (evalTrailAll chk input specs s.mem step fuel)
  | 0, _, r, hr, _ => (UInt64.toNat_inj.mp hr : r = 0) ▸ rfl
  | k + 1, step, r, hr, hB => by
    obtain ⟨_, hBeq, hSub⟩ := u64_rem_sub_one hr
    have hi : step < specs.length := by omega
    simp only [walkAccountsLoop, evalTrailAll, hBeq, Bool.false_eq_true, ↓reduceIte, hi, ↓reduceDIte,
      Bind.bind, SolanaM.bind, chk.valid hi hv]
    cases chk.eval (specs[step]'hi) s.mem (nthCursorAt input specs step) with
    | error _ => rfl
    | ok _ =>
      simp only [Query.result, hv.nextCursor_at hi]
      exact trailAll_valid_aux hv chk k (step + 1) (r - 1) hSub (by omega)
theorem trailAll_valid (hv : ValidSerializedInput s input specs ixLen) {startIdx : Nat} {rem : UInt64}
    (hBound : startIdx + rem.toNat ≤ specs.length) (chk : TrailCheck) :
    trailAll chk ⟨nthCursorAt input specs startIdx, rem⟩ s =
      Query.result s (evalTrailAll chk input specs s.mem startIdx rem.toNat) := by
  rw [trailAll, forEachTrail_eq_walkAccountsLoop]
  exact trailAll_valid_aux hv chk rem.toNat startIdx rem rfl hBound
private theorem evalTrailAll_ok_iff (chk : TrailCheck) (mem : Ptr → UInt8) :
    ∀ (n st : Nat) (hB : st + n ≤ specs.length), evalTrailAll chk input specs mem st n = .ok () ↔
      ∀ (j : Nat) (hj : j < n), chk.eval (specs[st + j]'(by omega)) mem (nthCursorAt input specs (st + j)) = .ok ()
  | 0, _, _ => by simp [evalTrailAll]
  | k + 1, st, hB => by
    have hs : st < specs.length := by omega
    simp only [evalTrailAll, hs, ↓reduceDIte]
    cases h0 : chk.eval (specs[st]'hs) mem (nthCursorAt input specs st) with
    | error _ => exact ⟨(fun h => nomatch h), fun hAll => absurd (hAll 0 (Nat.zero_lt_succ k)) (by simp [h0])⟩
    | ok _ =>
      rw [evalTrailAll_ok_iff chk mem k (st + 1) (by omega)]
      exact ⟨fun h j hj => match j with
        | 0 => h0 | j' + 1 => by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h j' (by omega),
        fun h j hj => by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h (j + 1) (by omega)⟩
theorem trailAll_ok_iff (hv : ValidSerializedInput s input specs ixLen) {startIdx : Nat} {rem : UInt64}
    (hBound : startIdx + rem.toNat ≤ specs.length) (chk : TrailCheck) :
    trailAll chk ⟨nthCursorAt input specs startIdx, rem⟩ s = .ok () s' ↔
      s' = s ∧ ∀ (j : Nat) (hj : j < rem.toNat),
        chk.eval (specs[startIdx + j]'(by omega)) s.mem (nthCursorAt input specs (startIdx + j)) = .ok () := by
  rw [trailAll_valid hv hBound chk, ← evalTrailAll_ok_iff chk s.mem rem.toNat startIdx hBound]
  cases evalTrailAll chk input specs s.mem startIdx rem.toNat with
  | error _ => simp [Query.result]
  | ok _ => simp [Query.result, eq_comm]
theorem trailFind_spec (hv : ValidSerializedInput s input specs ixLen) {startIdx : Nat} {rem : UInt64}
    (hBound : startIdx + rem.toNat ≤ specs.length) (pred : TrailPred) {res : Option AccountView}
    (h : trailFind pred ⟨nthCursorAt input specs startIdx, rem⟩ s = .ok res s') :
    s' = s ∧
    (∀ found, res = some found → ∃ (step : Nat) (hStep : step < rem.toNat),
      found = nthCursorAt input specs (startIdx + step) ∧
      pred.eval (specs[startIdx + step]'(by omega)) s.mem found = true ∧
      ∀ (j : Nat) (hj : j < step),
        pred.eval (specs[startIdx + j]'(by omega)) s.mem (nthCursorAt input specs (startIdx + j)) = false) ∧
    (res = none → ∀ (j : Nat) (hj : j < rem.toNat),
      pred.eval (specs[startIdx + j]'(by omega)) s.mem (nthCursorAt input specs (startIdx + j)) = false) := by
  rw [trailFind, findInTrail_eq_findAccountInTrail] at h
  obtain ⟨hsEq, hSome, hNone⟩ := findAccountInTrail_spec hv hBound
    (P := fun idx cur st => ∃ hidx : idx < specs.length, pred.eval (specs[idx]'hidx) st.mem cur = true)
    (fun _ hi _ _ _ _ hPred => by
      rcases SvmStep.ok.inj (pred.valid hi hv ▸ hPred) with ⟨rfl, rfl⟩
      exact ⟨rfl, ⟨fun h => ⟨hi, h⟩, fun ⟨_, h⟩ => h⟩⟩) h
  refine ⟨hsEq, fun found hF => ?_, fun hN j hj => Bool.eq_false_iff.mpr fun hT => hNone hN j hj ⟨by omega, hT⟩⟩
  rcases hSome found hF with ⟨step, hStep, hEq, ⟨_, hTrue⟩, hMin⟩
  exact ⟨step, hStep, hEq, hTrue, fun j hj => Bool.eq_false_iff.mpr fun hT => hMin j hj ⟨by omega, hT⟩⟩
end TrailProofs
@[inline] def TrailCheck.requireFreshWord (off curSlot maxAge err : UInt64) : TrailCheck where
  run := fun acc => AccountView.requireNonDup acc err >>= fun _ => AccountView.dataLen acc >>= fun len =>
    SolanaM.require (len >= off + 8) err >>= fun _ => loadU64 (AccountView.dataPtr acc) off >>= fun ts =>
      SolanaM.require (curSlot >= ts) err >>= fun _ => SolanaM.require (curSlot - ts <= maxAge) err
  eval := fun spec mem acc =>
    if spec.isDup then .error err else if !(spec.dataLen >= off + 8) then .error err
    else let ts := memReadU64 mem (AccountView.dataPtr acc + off)
      if !(curSlot >= ts) then .error err else if !(curSlot - ts <= maxAge) then .error err else .ok ()
  valid := fun {s input specs ixLen j} hj hv => by
    cases hDup : (specs[j]'hj).isDup with
    | true =>
      obtain ⟨hR, hBeq⟩ := dupSlot_hdr hj hDup hv
      simp only [AccountView.requireNonDup, rawLoadU8, hR, SolanaM.require, SolanaM.fail,
        Bind.bind, SolanaM.bind, hBeq, Bool.false_eq_true, ↓reduceIte, Query.result]
    | false =>
      have hS := hv.slotsValid j hj
      simp only [ValidAccSlot, hDup, Bool.false_eq_true, ↓reduceIte] at hS ⊢
      have hNd : AccountView.requireNonDup (nthCursorAt input specs j) err s = .ok () s := by
        simp [AccountView.requireNonDup, rawLoadU8, hS.1, SolanaM.require, Bind.bind, SolanaM.bind, SolanaM.pure]
      exact bind_eq_step hNd (bind_eq_step (congrArg (fun v => SvmStep.ok v s) hS.2.2.2.2.2.2.2.1)
        (req_q _ err _ _ s fun _ => bind_eq_step (congrArg (fun v => SvmStep.ok v s) (memReadU64_eq_readU64 s _).symm)
          (req_q _ err _ _ s fun _ => req_end _ err s)))
@[inline] def TrailPred.keyEq (targetKeyPtr : Ptr) : TrailPred where
  run := fun acc =>
    isNonDupAcc acc >>= fun nd => if nd then pubkeyEq (AccountView.keyPtr acc) targetKeyPtr else pure false
  eval := fun spec mem _ => (!spec.isDup) && decide (spec.key = memReadPubkey mem targetKeyPtr)
  valid := fun {s input specs ixLen j} hj hv => by
    cases hDup : (specs[j]'hj).isDup with
    | true =>
      obtain ⟨hR, hBeq⟩ := dupSlot_hdr hj hDup hv
      simp only [isNonDupAcc, rawLoadU8, Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure,
        hR, hBeq, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.false_and]
    | false =>
      have hS := hv.slotsValid j hj
      simp only [ValidAccSlot, hDup, Bool.false_eq_true, ↓reduceIte] at hS ⊢
      simp only [isNonDupAcc, rawLoadU8, hS.1, beq_self_eq_true, Bind.bind, SolanaM.bind,
        Pure.pure, SolanaM.pure, ↓reduceIte, Bool.not_false, Bool.true_and, pubkeyEq_eval, hS.2.2.2.2.1]
      rfl
/-- Scalar-parameterized zero-heap freshness walk for dynamic `curSlot` (e.g. `getClockSlot`). -/
def trailAllFreshWord (cur rem off curSlot maxAge err : UInt64) : SolanaM Unit :=
  if h : rem = 0 then pure ()
  else (AccountView.requireNonDup cur err >>= fun _ => AccountView.dataLen cur >>= fun len =>
    SolanaM.require (len >= off + 8) err >>= fun _ => loadU64 (AccountView.dataPtr cur) off >>= fun ts =>
      SolanaM.require (curSlot >= ts) err >>= fun _ => SolanaM.require (curSlot - ts <= maxAge) err) >>= fun _ =>
    AccountView.nextCursor cur >>= fun nxt => trailAllFreshWord nxt (rem - 1) off curSlot maxAge err
termination_by rem.toNat
decreasing_by exact u64_sub_one_lt h
private theorem trailAllFreshWord_eq_aux (off curSlot maxAge err : UInt64) :
    ∀ (fuel : Nat) (c : AccountView) (r : UInt64), r.toNat = fuel →
      trailAllFreshWord c r off curSlot maxAge err =
        forEachTrail c r (TrailCheck.requireFreshWord off curSlot maxAge err).run
  | 0, _, r, hr => by
    obtain rfl : r = 0 := UInt64.toNat_inj.mp hr
    rw [trailAllFreshWord.eq_def, forEachTrail.eq_def]
    rfl
  | k + 1, c, r, hr => by
    obtain ⟨hNe, _, hSub⟩ := u64_rem_sub_one hr
    rw [trailAllFreshWord.eq_def, forEachTrail.eq_def]
    simp only [hNe, ↓reduceDIte]
    exact congrArg (fun f => (TrailCheck.requireFreshWord off curSlot maxAge err).run c >>= fun _ =>
      AccountView.nextCursor c >>= f) (funext fun nxt => trailAllFreshWord_eq_aux _ _ _ _ k nxt (r - 1) hSub)
theorem trailAllFreshWord_eq (cur rem off curSlot maxAge err : UInt64) :
    trailAllFreshWord cur rem off curSlot maxAge err =
      trailAll (TrailCheck.requireFreshWord off curSlot maxAge err) ⟨cur, rem⟩ :=
  trailAllFreshWord_eq_aux off curSlot maxAge err rem.toNat cur rem rfl
/-- Scalar-parameterized zero-heap key lookup (`0` if not found) for dynamic parsed `targetKeyPtr`. -/
def trailFindByKeyPtr (cur : AccountView) (rem : UInt64) (targetKeyPtr : Ptr) : SolanaM Ptr :=
  if h : rem = 0 then pure 0
  else (isNonDupAcc cur >>= fun nd =>
    if nd then pubkeyEq (AccountView.keyPtr cur) targetKeyPtr else pure false) >>= fun hit =>
    if hit then pure cur else AccountView.nextCursor cur >>= fun nxt => trailFindByKeyPtr nxt (rem - 1) targetKeyPtr
termination_by rem.toNat
decreasing_by exact u64_sub_one_lt h
private theorem trailFindByKeyPtr_eq_aux (targetKeyPtr : Ptr) : ∀ (fuel : Nat) (c : AccountView) (r : UInt64),
    r.toNat = fuel → trailFindByKeyPtr c r targetKeyPtr =
      (findInTrail c r (TrailPred.keyEq targetKeyPtr).run >>= fun o => pure (o.getD 0))
  | 0, _, r, hr => by
    obtain rfl : r = 0 := UInt64.toNat_inj.mp hr
    rw [trailFindByKeyPtr.eq_def, findInTrail.eq_def]
    rfl
  | k + 1, c, r, hr => by
    obtain ⟨hNe, _, hSub⟩ := u64_rem_sub_one hr
    rw [trailFindByKeyPtr.eq_def, findInTrail.eq_def]
    simp only [hNe, ↓reduceDIte, TrailPred.keyEq]
    funext s
    generalize (isNonDupAcc c >>= fun nd => if nd then pubkeyEq (AccountView.keyPtr c) targetKeyPtr else pure false) = p
    simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure]
    cases p s with
    | err _ _ => rfl
    | ok hit s1 => cases hit with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, SolanaM.bind]
        cases AccountView.nextCursor c s1 with
        | err _ _ => rfl | ok nxt s2 => exact congrFun (trailFindByKeyPtr_eq_aux targetKeyPtr k nxt (r - 1) hSub) s2
theorem trailFindByKeyPtr_eq (cur : AccountView) (rem : UInt64) (targetKeyPtr : Ptr) :
    trailFindByKeyPtr cur rem targetKeyPtr =
      (trailFind (TrailPred.keyEq targetKeyPtr) ⟨cur, rem⟩ >>= fun o => pure (o.getD 0)) :=
  trailFindByKeyPtr_eq_aux targetKeyPtr rem.toNat cur rem rfl
/-! ### 3. Untrusted-Matcher CPI-Then-Read w/ Named Counterparty Assumption (#12) -/
structure CounterpartySpec (Quote : Type) where
  label : String
  quoteRel : (Ptr → UInt8) → (Ptr → UInt8) → Quote → Prop
def MatcherAssumption {Quote : Type} (spec : CounterpartySpec Quote) (readQuote : (Ptr → UInt8) → Quote)
    (preMem postMem : Ptr → UInt8) : Prop := spec.quoteRel preMem postMem (readQuote postMem)
/-- The checks before a matcher call: `matcherProg` is executable, it is not this program, and it owns
    `matcherCtx`. This does not say WHICH program it is. Compare it with a stored key if that matters. -/
@[inline] def checkMatcher (matcherProg matcherCtx : AccountView) (pid : Ptr) (err : UInt64 := Err.invalidAccountData) :
    SolanaM Unit :=
  AccountView.isExecutable matcherProg >>= fun exec => SolanaM.require exec err >>= fun _ =>
    pubkeyEq (AccountView.keyPtr matcherProg) pid >>= fun selfCall => SolanaM.require (!selfCall) err >>= fun _ =>
      pubkeyEq (AccountView.ownerPtr matcherCtx) (AccountView.keyPtr matcherProg) >>= fun owned =>
        SolanaM.require owned err
theorem checkMatcher_ok_iff (matcherProg matcherCtx : AccountView) (pid err : Ptr) (s s' : SvmState) :
    checkMatcher matcherProg matcherCtx pid err s = .ok () s' ↔
      s' = s ∧ s.readU8 (matcherProg + ABI.accIsExecutableOffset) ≠ 0 ∧
      readPubkey s (AccountView.keyPtr matcherProg) ≠ readPubkey s pid ∧
      readPubkey s (AccountView.ownerPtr matcherCtx) = readPubkey s (AccountView.keyPtr matcherProg) := by
  constructor
  · intro h
    unfold checkMatcher at h
    have h1 := bind_ok_of_eq (m := AccountView.isExecutable matcherProg) rfl h
    obtain ⟨h1b, h2⟩ := require_bind_ok h1
    have h2' := bind_ok_of_eq (pubkeyEq_eval _ pid s) h2
    obtain ⟨h2b, h3⟩ := require_bind_ok h2'
    have h3' := bind_ok_of_eq (pubkeyEq_eval _ _ s) h3
    obtain ⟨h3b, rfl⟩ := (require_ok_iff ..).mp h3'
    exact ⟨rfl, bne_iff_ne.mp h1b, of_decide_eq_false ((Bool.not_eq_true' _).mp h2b), of_decide_eq_true h3b⟩
  · rintro ⟨rfl, h1, h2, h3⟩
    simp only [checkMatcher, AccountView.isExecutable, rawLoadU8, Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure,
      SolanaM.require, bne_iff_ne.mpr h1, ↓reduceIte, pubkeyEq_eval, h2, decide_false, Bool.not_false, h3, decide_true]
theorem checkMatcher_reject_nonExec (matcherProg matcherCtx : AccountView) (pid err : Ptr) (s : SvmState)
    (hNonExec : s.readU8 (matcherProg + ABI.accIsExecutableOffset) = 0) :
    checkMatcher matcherProg matcherCtx pid err s = .err err s := by
  simp [checkMatcher, AccountView.isExecutable, Bind.bind, SolanaM.bind, rawLoadU8, Pure.pure, SolanaM.pure,
    SolanaM.require, SolanaM.fail, hNonExec]
/-- What `checkMatcher` requires: the program is executable, it is not this program, and it owns the context. -/
def MatcherAllowed (s : SvmState) (matcherProg matcherCtx : AccountView) (pid : Ptr) : Prop :=
  s.readU8 (matcherProg + ABI.accIsExecutableOffset) ≠ 0 ∧
    readPubkey s (AccountView.keyPtr matcherProg) ≠ readPubkey s pid ∧
    readPubkey s (AccountView.ownerPtr matcherCtx) = readPubkey s (AccountView.keyPtr matcherProg)
/-- Otherwise it fails with `err` in the unchanged state. -/
theorem checkMatcher_refused {matcherProg matcherCtx : AccountView} {pid : Ptr} {err : UInt64} {s : SvmState}
    (other : ¬ MatcherAllowed s matcherProg matcherCtx pid) :
    checkMatcher matcherProg matcherCtx pid err s = .err err s := by
  unfold MatcherAllowed at other
  by_cases exec : s.readU8 (matcherProg + ABI.accIsExecutableOffset) = 0
  · exact checkMatcher_reject_nonExec _ _ _ _ _ exec
  · simp only [checkMatcher, AccountView.isExecutable, rawLoadU8, Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure,
      SolanaM.require, bne_iff_ne.mpr exec, ↓reduceIte, pubkeyEq_eval]
    by_cases self : readPubkey s (AccountView.keyPtr matcherProg) = readPubkey s pid
    · simp [self, SolanaM.fail]
    · have owner : readPubkey s (AccountView.ownerPtr matcherCtx) ≠ readPubkey s (AccountView.keyPtr matcherProg) :=
        fun h => other ⟨exec, self, h⟩
      simp [self, owner, SolanaM.fail, SolanaM.pure]
@[inline] def matcherMetas (ctx : AccountView) (ro : List AccountView) : List MetaEntry :=
  (ctx, 1, 0) :: ro.map (fun a => (a, 0, 0))
@[inline] def matcherInfos (ctx : AccountView) (ro : List AccountView) : List AccountView := ctx :: ro
/-- The matcher CPI alone, without `checkMatcher` and without signer seeds. The declared matcher handlers use
    it after their check. A program uses `invokeMatcher`. -/
@[inline] def sendMatcher (reserve : UInt64) (matcherProg matcherCtx : AccountView) (roAccs : List AccountView)
    (ix : ByteSlice) : SolanaM Unit :=
  CpiInvokeAuto.invokeSigned reserve matcherProg ix
    (matcherMetas matcherCtx roAccs) (matcherInfos matcherCtx roAccs) 0 0
/-- Check with `checkMatcher`, then call the matcher program without signer seeds. A program that fails the
    check is not called. This does not say WHICH program it is. Compare it with a stored key if that
    matters. -/
@[inline] def invokeMatcher (reserve : UInt64) (matcherProg matcherCtx : AccountView) (roAccs : List AccountView)
    (ix : ByteSlice) (pid : Ptr) (err : UInt64 := Err.invalidAccountData) : SolanaM Unit :=
  checkMatcher matcherProg matcherCtx pid err >>= fun _ => sendMatcher reserve matcherProg matcherCtx roAccs ix
/-- `sendMatcher` for a call with no read-only accounts. -/
@[inline] def sendMatcher1 (matcherProg matcherCtx : AccountView) (ix : ByteSlice) : SolanaM Unit :=
  svm_invoke_signed matcherProg ix metas [(matcherCtx, 1, 0)] infos [matcherCtx] seeds 0 0
/-- `invokeMatcher` for a call with no read-only accounts. Use this one in a program: the general form takes
    a list of accounts, which the compiler rejects. -/
@[inline] def invokeMatcher1 (matcherProg matcherCtx : AccountView) (ix : ByteSlice) (pid : Ptr)
    (err : UInt64 := Err.invalidAccountData) : SolanaM Unit :=
  checkMatcher matcherProg matcherCtx pid err >>= fun _ => sendMatcher1 matcherProg matcherCtx ix
theorem sendMatcher1_eq (matcherProg matcherCtx : AccountView) (ix : ByteSlice) :
    sendMatcher1 matcherProg matcherCtx ix = sendMatcher 112 matcherProg matcherCtx [] ix := rfl
structure MatcherQuote where
  price : UInt64
  size : UInt64
  deriving DecidableEq, Repr
@[inline] def readMatcherQuote (matcherCtx : AccountView) (priceOff sizeOff err : UInt64) : SolanaM MatcherQuote :=
  AccountView.dataLen matcherCtx >>= fun len => SolanaM.require (len >= priceOff + 8) err >>= fun _ =>
    SolanaM.require (len >= sizeOff + 8) err >>= fun _ => loadU64 (AccountView.dataPtr matcherCtx) priceOff >>=
      fun p => loadU64 (AccountView.dataPtr matcherCtx) sizeOff >>= fun q => pure ⟨p, q⟩
def readQuoteMem (mem : Ptr → UInt8) (matcherCtx : AccountView) (priceOff sizeOff : UInt64) : MatcherQuote :=
  ⟨memReadU64 mem (AccountView.dataPtr matcherCtx + priceOff),
   memReadU64 mem (AccountView.dataPtr matcherCtx + sizeOff)⟩
theorem readMatcherQuote_ok_iff (matcherCtx : AccountView) (priceOff sizeOff err : UInt64) (q : MatcherQuote)
    (s s' : SvmState) : readMatcherQuote matcherCtx priceOff sizeOff err s = .ok q s' ↔
      s' = s ∧ s.readU64 (matcherCtx + ABI.accDataLenOffset) ≥ priceOff + 8 ∧
      s.readU64 (matcherCtx + ABI.accDataLenOffset) ≥ sizeOff + 8 ∧
      q = readQuoteMem s.mem matcherCtx priceOff sizeOff := by
  constructor
  · intro h
    unfold readMatcherQuote at h
    have h1 := bind_ok_of_eq (m := AccountView.dataLen matcherCtx) rfl h
    obtain ⟨h1b, h2⟩ := require_bind_ok h1
    obtain ⟨h2b, h3⟩ := require_bind_ok h2
    have h4 := bind_ok_of_eq (m := loadU64 (AccountView.dataPtr matcherCtx) priceOff) rfl h3
    have h5 := bind_ok_of_eq (m := loadU64 (AccountView.dataPtr matcherCtx) sizeOff) rfl h4
    obtain ⟨hEq, rfl⟩ := (pure_ok_iff ..).mp h5
    exact ⟨rfl, of_decide_eq_true h1b, of_decide_eq_true h2b, hEq⟩
  · rintro ⟨rfl, h1, h2, rfl⟩
    simp only [readMatcherQuote, readQuoteMem, AccountView.dataLen, loadU64, rawLoadU64, Bind.bind,
      SolanaM.bind, SolanaM.require, h1, h2, decide_true, ↓reduceIte, Pure.pure, SolanaM.pure, memReadU64_eq_readU64]
def OutsideMatcherCtx (s : SvmState) (matcherCtx : AccountView) (x : Ptr) : Prop :=
  let dLen := s.readU64 (matcherCtx + ABI.accDataLenOffset)
  s.stackSp.toNat ≤ x.toNat ∧ dLen ≤ dLen + MAX_PERMITTED_DATA_INCREASE ∧
  ¬ (x - (matcherCtx + ABI.accLamportsOffset) < 8) ∧ ¬ (x - AccountView.ownerPtr matcherCtx < 32) ∧
  ¬ (x - (matcherCtx + ABI.accLamportsOffset + 8) < 8) ∧
  ¬ (x - AccountView.dataPtr matcherCtx < dLen + MAX_PERMITTED_DATA_INCREASE)
def MatcherCpiSetup (s : SvmState) (reserve : UInt64) (matcherCtx : AccountView) (roAccs : List AccountView) : Prop :=
  ((reserve + 7) &&& 0xfffffffffffffff8) = reserve ∧
  40 + 16 * (matcherMetas matcherCtx roAccs).length + 56 * (matcherInfos matcherCtx roAccs).length ≤ reserve.toNat ∧
  StackRoom s reserve.toNat ∧
  (∀ a ∈ matcherInfos matcherCtx roAccs, ACC_MEM_LO.toNat ≤ a.toNat ∧ a.toNat + 88 ≤ 2 ^ 64) ∧
  (∀ a ∈ roAccs, readPubkey s (AccountView.keyPtr a) ≠ readPubkey s (AccountView.keyPtr matcherCtx))
private theorem roMetas_none_writable (mem : Ptr → UInt8) (kp : Ptr) : ∀ (l : List AccountView),
    (expectedCpiMetasList (l.map fun a => (a, (0 : UInt8), (0 : UInt8)))).any
      (fun m => m.isWritable && memEq32 mem kp m.pubkeyPtr) = false
  | [] => rfl
  | _ :: tl => by simpa [expectedCpiMetasList, expectedCpiMeta] using roMetas_none_writable mem kp tl
private theorem infos_mem_keyPtr (s : SvmState) (info : CpiAccountInfo) : ∀ (p : Ptr) (l : List AccountView),
    info ∈ expectedCpiInfosList s p l → ∃ a ∈ l, info.keyPtr = AccountView.keyPtr a
  | _, [], h => nomatch h
  | p, hd :: tl, h => (List.mem_cons.mp h).elim (fun hEq => ⟨hd, List.mem_cons_self, hEq ▸ rfl⟩)
      fun hTl => let ⟨a, ha, hK⟩ := infos_mem_keyPtr s info (p + 56) tl hTl
        ⟨a, List.mem_cons_of_mem _ ha, hK⟩
private theorem cpiMetaAllowsWrite_matcher_only (u : SvmState) (inv : CpiInvocation) (matcherCtx : AccountView)
    (roAccs : List AccountView) (info : CpiAccountInfo)
    (hMetas : decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat =
      expectedCpiMetasList (matcherMetas matcherCtx roAccs))
    (hAllow : cpiMetaAllowsWrite u.mem inv info = true) :
    memReadPubkey u.mem info.keyPtr = memReadPubkey u.mem (AccountView.keyPtr matcherCtx) := by
  unfold cpiMetaAllowsWrite at hAllow
  split at hAllow
  · cases hAllow
  · simp only [hMetas, matcherMetas, expectedCpiMetasList, List.any_cons, roMetas_none_writable, Bool.or_false,
      expectedCpiMeta, Bool.and_eq_true] at hAllow
    exact (memEq32_iff_memReadPubkey u.mem _ _).mp hAllow.2
/-- Unconditional untrusted-matcher isolation over ALL `s.cpiHandler`. -/
theorem matcherCpi_frame {s t : SvmState} {reserve : UInt64} {matcherProg matcherCtx : AccountView}
    {roAccs : List AccountView} {ix : ByteSlice} (hSetup : MatcherCpiSetup s reserve matcherCtx roAccs)
    (hRun : sendMatcher reserve matcherProg matcherCtx roAccs ix s = .ok () t) :
    t.slot = s.slot ∧ t.callerProgramId = s.callerProgramId ∧ t.cpiHandler = s.cpiHandler ∧
    ∀ x : Ptr, OutsideMatcherCtx s matcherCtx x → t.mem x = s.mem x := by
  obtain ⟨hAligned, hFit, hRoom, hHdrs, hRoDistinct⟩ := hSetup
  obtain ⟨u, _, wire, result, frame⟩ := CpiInvokeAuto.invokeSigned_spec hAligned hFit hRoom hHdrs hRun
  have hMeta := sysInvokeSignedC_preserves_caller_meta _ _ _ _ _ u t 0 result.run
  refine ⟨frame.slotEq, hMeta.2.2.2.2.2.2.2.1.trans wire.caller,
    hMeta.2.2.2.2.2.2.2.2.trans wire.handler, fun x ⟨hSp, hDlen, hLamp, hOwn, hLen8, hData⟩ => ?_⟩
  refine Eq.trans ?_ (wire.above x hSp)
  apply sysInvokeSignedC_preserves_foreign_account_data _ _ _ _ _ u t 0 result.run x
  dsimp only
  intro info hMemInfo hAllow
  have hKeyEq := cpiMetaAllowsWrite_matcher_only u _ matcherCtx roAccs info wire.metas hAllow
  have hStackLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  obtain ⟨hR1, hStackHi⟩ := hRoom
  have hAboveAcc : ∀ a ∈ matcherInfos matcherCtx roAccs,
      readPubkey u (AccountView.keyPtr a) = readPubkey s (AccountView.keyPtr a) := fun a ha => by
    have hA := hHdrs a ha
    have hKp : (AccountView.keyPtr a).toNat = a.toNat + 8 := u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
    exact readPubkey_eq_of_memEqRange (by omega) fun y hy => wire.above y (Nat.le_trans (by omega) hy.1)
  let off := 40 + 16 * (matcherMetas matcherCtx roAccs).length
  have hInfoEq : info = expectedCpiInfo s ((s.stackSp - reserve) + UInt64.ofNat off) matcherCtx := by
    change info ∈ ((callArgs (s.stackSp - reserve) (matcherMetas matcherCtx roAccs)
      (matcherInfos matcherCtx roAccs) 0 0).inv u).infos at hMemInfo
    rw [wire.infos] at hMemInfo
    simp only [matcherInfos, expectedCpiInfosList, List.mem_cons] at hMemInfo
    rcases hMemInfo with rfl | hInRo
    · rfl
    · obtain ⟨a, ha, hK⟩ := infos_mem_keyPtr s info _ roAccs hInRo
      rw [hK] at hKeyEq
      exact absurd ((hAboveAcc a (List.mem_cons_of_mem _ ha)).symm.trans
        (hKeyEq.trans (hAboveAcc matcherCtx List.mem_cons_self))) (hRoDistinct a ha)
  simp only [hInfoEq, expectedCpiInfo]
  refine ⟨hLamp, Or.inr ⟨hDlen, hOwn, fun hLt => ?_, hLen8, hData⟩⟩
  have hInfPos : 1 ≤ (matcherInfos matcherCtx roAccs).length := Nat.succ_le_succ (Nat.zero_le _)
  have hSpLt := s.stackSp.toNat_lt
  have hSub := UInt64.toNat_sub_of_le s.stackSp reserve (UInt64.le_iff_toNat_le.mpr (by omega))
  have hA1 := u64_add_ofNat_toNat_noWrap (a := s.stackSp - reserve) (k := off) (by omega)
  have hA2 : ((s.stackSp - reserve + UInt64.ofNat off) + 16).toNat =
      (s.stackSp - reserve + UInt64.ofNat off).toNat + 16 := u64_add_ofNat_toNat_noWrap (k := 16) (by omega)
  have hLt' : (x - (s.stackSp - reserve + UInt64.ofNat off + 16)).toNat < 8 := UInt64.lt_iff_toNat_lt.mp hLt
  have hSub2 := UInt64.toNat_sub_of_le x (s.stackSp - reserve + UInt64.ofNat off + 16)
    (UInt64.le_iff_toNat_le.mpr (by omega))
  omega
structure MatcherCpiRead (ι : Type) (k : Nat) (α β : Type) where
  matcherProg : ι
  matcherCtx : ι
  roSlots : List ι
  reserve : UInt64
  priceOff : UInt64
  sizeOff : UInt64
  targets : Fin k → ι
  validate : α → MatcherQuote → Query.Scalar β
  writes : α → MatcherQuote → β → Fin k → LeanSVM.Writes
  event : α → MatcherQuote → β → DeclEvent := fun _ _ _ => none
  err : UInt64 := Err.invalidAccountData
@[inline] def MatcherCpiRead.finish {ι α β : Type} {k : Nat} (m : MatcherCpiRead ι k α β) (p : Query.Cursor ι)
    (pre : α) : SolanaM Unit :=
  readMatcherQuote (p.slot m.matcherCtx) m.priceOff m.sizeOff m.err >>= fun q =>
    (m.validate pre q).run >>= fun out => emitTargets k m.targets (m.writes pre q out) p (m.event pre q out).emit
@[inline] def MatcherCpiRead.run {ι α β : Type} {k : Nat} (m : MatcherCpiRead ι k α β) (p : Query.Cursor ι)
    (pre : α) : SolanaM Unit :=
  checkMatcher (p.slot m.matcherProg) (p.slot m.matcherCtx) p.pid m.err >>= fun _ =>
    sendMatcher m.reserve (p.slot m.matcherProg) (p.slot m.matcherCtx) (m.roSlots.map p.slot) p.ix >>= fun _ =>
      m.finish p pre
@[inline] def MatcherCpiRead.run1 {ι α β : Type} {k : Nat} (m : MatcherCpiRead ι k α β) (p : Query.Cursor ι)
    (pre : α) : SolanaM Unit :=
  checkMatcher (p.slot m.matcherProg) (p.slot m.matcherCtx) p.pid m.err >>= fun _ =>
    sendMatcher1 (p.slot m.matcherProg) (p.slot m.matcherCtx) p.ix >>= fun _ => m.finish p pre
theorem MatcherCpiRead.run1_eq {ι α β : Type} {k : Nat} (m : MatcherCpiRead ι k α β) (hRo : m.roSlots = [])
    (hRes : m.reserve = 112) (p : Query.Cursor ι) (pre : α) : m.run1 p pre = m.run p pre := by
  simp only [MatcherCpiRead.run1, MatcherCpiRead.run, hRo, hRes]
  rfl
theorem matcherCpi_backward_ok {ι α β : Type} {k : Nat} (m : MatcherCpiRead ι k α β) (p : Query.Cursor ι) (pre : α)
    {s post : SvmState} (hSetup : MatcherCpiSetup s m.reserve (p.slot m.matcherCtx) (m.roSlots.map p.slot))
    (hRun : m.run p pre s = .ok () post) :
    s.readU8 (p.slot m.matcherProg + ABI.accIsExecutableOffset) ≠ 0 ∧
    readPubkey s (AccountView.keyPtr (p.slot m.matcherProg)) ≠ readPubkey s p.pid ∧
    readPubkey s (AccountView.ownerPtr (p.slot m.matcherCtx)) =
      readPubkey s (AccountView.keyPtr (p.slot m.matcherProg)) ∧
    ∃ (mid : SvmState) (out : β),
      sendMatcher m.reserve (p.slot m.matcherProg) (p.slot m.matcherCtx) (m.roSlots.map p.slot) p.ix s = .ok () mid ∧
      (∀ x : Ptr, OutsideMatcherCtx s (p.slot m.matcherCtx) x → mid.mem x = s.mem x) ∧
      let q := readQuoteMem mid.mem (p.slot m.matcherCtx) m.priceOff m.sizeOff
      (m.validate pre q).eval = .ok out ∧
      post = (m.event pre q out).nextState (writeWordsN k (fun i => AccountView.dataPtr (p.slot (m.targets i)))
        (fun i => (m.writes pre q out i).words) mid) := by
  unfold MatcherCpiRead.run MatcherCpiRead.finish at hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hChk, h2⟩
  obtain ⟨rfl, hExec, hNePid, hOwn⟩ := (checkMatcher_ok_iff ..).mp hChk
  rcases (bind_ok_iff ..).mp h2 with ⟨_, mid, hInv, h3⟩
  have ⟨_, _, _, hFrame⟩ := matcherCpi_frame hSetup hInv
  rcases (bind_ok_iff ..).mp h3 with ⟨q, s3, hRead, h4⟩
  obtain ⟨hs3, _, _, rfl⟩ := (readMatcherQuote_ok_iff ..).mp hRead
  rw [hs3] at h4
  rcases (bind_ok_iff ..).mp h4 with ⟨out, s4, hVal, hEmit⟩
  rw [(m.validate pre _).valid] at hVal
  cases hEv : (m.validate pre _).eval with
  | error _ =>
    rw [hEv] at hVal
    cases hVal
  | ok out' =>
    rw [hEv] at hVal
    rcases SvmStep.ok.inj hVal with ⟨hOutEq, hs4⟩
    rw [← hOutEq, ← hs4, emitTargets_valid] at hEmit
    exact ⟨hExec, hNePid, hOwn, mid, out', hInv, hFrame, hEv,
      (DeclEvent.emit_ok_iff _ _ post).mp (wordStoresN_ok_tail hEmit)⟩
macro "unroll_trail_matcher " "[" ds:ident,* "]" t:term : term =>
  `(unroll_handler [LeanSVM.Verify.DslTrailAndMatcher.withPrefixWithDup,
    LeanSVM.Verify.DslTrailAndMatcher.walkDupPrefix, LeanSVM.Verify.DslTrailAndMatcher.resolveRole,
    LeanSVM.Verify.DslTrailAndMatcher.MatcherCpiRead.run, LeanSVM.Verify.DslTrailAndMatcher.MatcherCpiRead.run1,
    LeanSVM.Verify.DslTrailAndMatcher.MatcherCpiRead.finish, LeanSVM.Verify.DslTrailAndMatcher.sendMatcher1,
    LeanSVM.Verify.DslTrailAndMatcher.checkMatcher, LeanSVM.Verify.DslTrailAndMatcher.readMatcherQuote,
    LeanSVM.Verify.DslMultiWrite.emitTargets, LeanSVM.Verify.DslMultiWrite.vec3,
    LeanSVM.Verify.DslMultiWrite.vec4, List.map, List.length, Fin.succ, $ds,*] $t)
end LeanSVM.Verify.DslTrailAndMatcher
