import LeanSVM.Verify.CpiPolicyNested
import LeanSVM.Verify.TxCpiWallAuto
import LeanSVM.Verify.InputCpiSpecs
import LeanSVM.Verify.CpiCommitAuto
import LeanSVM.Verify.CpiDefaultFrame

/-!
# A call to another program keeps our accounts (`lean-svm#185`)

For a call under `CpiPolicyNested` to a program other than `progId`, in either writeback mode: a byte of an
account that `progId` owns, other than its lamports, is unchanged, and its lamports do not fall. In `.committed`
mode the runtime copies back every writable account, so there the policy is what protects them. SPL Token and
System are never in that mode (`PinnedUnlinked`), so there the runtime protects them.
-/

set_option autoImplicit false

namespace LeanSVM.Verify

private theorem memAllZero_at {mem : UInt64 → UInt8} {p : UInt64} {n k : Nat} (zero : memAllZero mem p n = true)
    (small : k < n) : mem (p + UInt64.ofNat k) = 0 := by
  induction n generalizing p k with
  | zero => omega
  | succ n ih =>
    simp only [memAllZero, Bool.and_eq_true, beq_iff_eq] at zero
    cases k with
    | zero => simpa using zero.1
    | succ k =>
      have := ih zero.2 (show k < n by omega)
      rwa [UInt64.add_assoc, UInt64.add_comm 1, ← show UInt64.ofNat (k + 1) = UInt64.ofNat k + 1 from
        UInt64.ofNat_add k 1] at this

/-- No window of `info` wraps around the address space. -/
structure CpiNoWrap (info : CpiAccountInfo) : Prop where
  lamports : info.lamportsPtr.toNat + 16 ≤ 2 ^ 64
  owner : info.ownerPtr.toNat + 32 ≤ 2 ^ 64
  length : (info.infoPtr + 16).toNat + 8 ≤ 2 ^ 64
  room : info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64
  data : info.dataPtr.toNat + info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat ≤ 2 ^ 64

private theorem span_of_sub {p x n : UInt64} (fits : p.toNat + n.toNat ≤ 2 ^ 64) (h : x - p < n) :
    inSpan p n x := by
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub] at h
  have px := p.toNat_lt
  have xx := x.toNat_lt
  have nx := n.toNat_lt
  unfold inSpan
  omega

theorem ownerBytes_of_window {info : CpiAccountInfo} (flat : CpiNoWrap info) {x new : UInt64}
    (h : x - info.ownerPtr < 32 ∨ x - (info.infoPtr + 16) < 8 ∨ x - (info.lamportsPtr + 8) < 8 ∨
      x - info.dataPtr < cpiWritebackDataLen info.dataLen new) : CpiOwnerBytes info x := by
  have lam := flat.lamports
  have shifted : (info.lamportsPtr + 8).toNat = info.lamportsPtr.toNat + 8 := by
    rw [UInt64.toNat_add]
    have : (8 : UInt64).toNat = 8 := rfl
    omega
  have inc : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := by decide
  have room := flat.room
  have data := flat.data
  rcases h with h | h | h | h
  · exact Or.inr (Or.inr (Or.inr (span_of_sub flat.owner h)))
  · exact Or.inr (Or.inl (span_of_sub flat.length h))
  · exact Or.inr (Or.inr (Or.inl (span_of_sub (show _ + 8 ≤ _ by omega) h)))
  · have sum : (info.dataLen + MAX_PERMITTED_DATA_INCREASE).toNat = info.dataLen.toNat + 10240 := by
      rw [UInt64.toNat_add]
      omega
    have le := cpiWritebackDataLen_le (origLen := info.dataLen) (newLen := new)
      (by
        rw [UInt64.le_iff_toNat_le, sum]
        omega)
    refine Or.inl ?_
    rw [UInt64.le_iff_toNat_le, sum] at le
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub] at h
    have px := info.dataPtr.toNat_lt
    have xx := x.toNat_lt
    unfold inSpanNat
    omega

private theorem not_builtin {s : SvmState} {inv : CpiInvocation} (unlinked : PinnedUnlinked s.linkedCalleeProgs)
    (committed : cpiModeOf s inv = .committed) : ¬ isSplTokenV1Inv s.mem inv ∧ ¬ isSystemProgInv s.mem inv := by
  have listed : memReadBytes s.mem inv.progKeyPtr 32 ∈ s.linkedCalleeProgs := by
    unfold cpiModeOf at committed
    split at committed
    · next h => exact List.contains_iff_mem.mp h
    · cases committed
  rw [memReadBytes_32_eq_pubkeyToBytes] at listed
  refine ⟨fun spl => unlinked.1 ?_, fun sys => unlinked.2 ?_⟩
  · rwa [(isSplTokenV1Inv_iff_readPubkey s inv).mp spl] at listed
  · rwa [(isSystemProgInv_iff_readPubkey s inv).mp sys] at listed

private theorem owned_not_callee {progId : Pubkey} {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {info : CpiAccountInfo} (notSelf : ¬ isProgInv progId mem inv) (owned : OwnedByProg progId mem info) :
    memEq32 mem info.ownerPtr inv.progKeyPtr = false :=
  progOwned_not_calleeOwned notSelf owned

private theorem effect {call : CpiCallArgs} {s t : SvmState} (run : CpiStep call 0 s t) :
    ∃ proposed, s.cpiHandler s.mem (call.inv s) = (0, proposed) ∧ ∀ a, t.mem a =
      if cpiAddrWritable s.mem proposed (call.inv s) a (cpiModeOf s (call.inv s)) then proposed a else s.mem a := by
  obtain ⟨_, _, _, proposed, handled, _, _, _, _, mem, _, _⟩ := sysInvokeSignedC_ok0_elim _ _ _ _ _ _ _ run
  exact ⟨proposed, handled, mem⟩

section
variable {progId : Pubkey} {call : CpiCallArgs} {s t : SvmState}

/-- A byte that is no lamport of a writable passed account, and no owner-only byte of a writable account that
    `progId` does not own, is unchanged. -/
theorem call_keeps_bytes (run : CpiStep call 0 s t)
    (policy : CpiPolicyNested progId s.cpiHandler) (unlinked : PinnedUnlinked s.linkedCalleeProgs)
    (notSelf : ¬ isProgInv progId s.mem (call.inv s)) (flat : ∀ info ∈ (call.inv s).infos, CpiNoWrap info) {x : Ptr}
    (apart : ∀ info ∈ (call.inv s).infos, cpiMetaAllowsWrite s.mem (call.inv s) info = true →
      ¬ inSpan info.lamportsPtr 8 x ∧ (¬ OwnedByProg progId s.mem info → ¬ CpiOwnerBytes info x)) :
    t.mem x = s.mem x := by
  refine Classical.byContradiction fun changed => ?_
  obtain ⟨proposed, handled, mem⟩ := effect run
  obtain ⟨info, active, _, writable, window⟩ := TxCpiWallAuto.cpi_wall run changed
  have member := cpiActiveInfos_mem active
  have wrap := flat info member
  have lam := wrap.lamports
  rcases window with lamports | ⟨mode, cells⟩
  · exact (apart info member writable).1 (span_of_sub (show _ + 8 ≤ _ by omega) lamports)
  have bytes := ownerBytes_of_window wrap cells
  rcases mode with callee | committed
  · refine (apart info member writable).2 (fun owned => ?_) bytes
    rw [owned_not_callee notSelf owned] at callee
    cases callee
  · obtain ⟨spl, sys⟩ := not_builtin unlinked committed
    have other : ¬ IsModelledCall s.mem (call.inv s) := fun known =>
      known.elim (fun k => sys k.1) (fun k => spl k.1)
    have kept := (policy.2 s.mem proposed (call.inv s) other notSelf handled).1 x apart
    rw [mem x] at changed
    split at changed
    · exact changed kept
    · exact changed rfl

/-- The lamports of a writable account that `progId` owns do not fall. The three hypotheses say that its lamport
    word overlaps no other field of the passed accounts. For serialized accounts these, like `CpiNoWrap` and
    `apart`, hold while no passed account has grown: the windows use the current length, and the distance to the
    next account comes from the original one. -/
theorem call_keeps_lamports (run : CpiStep call 0 s t)
    (policy : CpiPolicyNested progId s.cpiHandler) (unlinked : PinnedUnlinked s.linkedCalleeProgs)
    (notSelf : ¬ isProgInv progId s.mem (call.inv s)) (flat : ∀ info ∈ (call.inv s).infos, CpiNoWrap info)
    {info : CpiAccountInfo} (member : info ∈ (call.inv s).infos)
    (writable : cpiMetaAllowsWrite s.mem (call.inv s) info = true) (owned : OwnedByProg progId s.mem info)
    (fields : ∀ other ∈ (call.inv s).infos, cpiMetaAllowsWrite s.mem (call.inv s) other = true →
      ∀ k : Nat, k < 8 → ¬ CpiOwnerBytes other (info.lamportsPtr + UInt64.ofNat k))
    (separate : ∀ other ∈ (call.inv s).infos, cpiMetaAllowsWrite s.mem (call.inv s) other = true →
      other.lamportsPtr ≠ info.lamportsPtr →
      ∀ k : Nat, k < 8 → ¬ inSpan other.lamportsPtr 8 (info.lamportsPtr + UInt64.ofNat k))
    (same : ∀ other ∈ (call.inv s).infos, cpiMetaAllowsWrite s.mem (call.inv s) other = true →
      other.lamportsPtr = info.lamportsPtr → OwnedByProg progId s.mem other) :
    (memReadU64 s.mem info.lamportsPtr).toNat ≤ (memReadU64 t.mem info.lamportsPtr).toNat := by
  obtain ⟨proposed, handled, mem⟩ := effect run
  have offset : ∀ k : Nat, k < 8 → (info.lamportsPtr + UInt64.ofNat k) - info.lamportsPtr < 8 := by
    intro k bound
    rw [UInt64.add_comm, UInt64.add_sub_cancel, UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat_of_lt'
      (Nat.lt_of_lt_of_le bound (by decide))]
    exact bound
  by_cases moved : ∀ k : Nat, k < 8 → t.mem (info.lamportsPtr + UInt64.ofNat k) =
      s.mem (info.lamportsPtr + UInt64.ofNat k)
  · exact Nat.le_of_eq (congrArg UInt64.toNat (CpiCommitAuto.memReadU64_eq_of_8bytes moved).symm)
  refine Classical.byContradiction fun fell => moved fun k bound => Classical.byContradiction fun changed => ?_
  apply fell
  have written := changed
  rw [mem] at written
  split at written
  case isFalse => exact absurd rfl written
  case isTrue writableByte =>
  obtain ⟨other, active, access⟩ := List.any_eq_true.mp writableByte
  have otherMember := cpiActiveInfos_mem active
  have wrap := flat other otherMember
  have lam := wrap.lamports
  unfold cpiAccountWritable cpiWriteWindowOf at access
  have allowed : cpiMetaAllowsWrite s.mem (call.inv s) other = true := by
    refine Classical.byContradiction fun no => ?_
    rw [ite_eq_left (by
      rw [Bool.not_eq_true] at no
      rw [no]
      rfl)] at access
    cases access
  simp only [allowed, Bool.not_true, Bool.false_eq_true, ↓reduceIte, CpiWriteWindow.contains, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq] at access
  have foreignLam : other.lamportsPtr ≠ info.lamportsPtr → False := by
    intro ne
    rcases access with ⟨_, lamports⟩ | ⟨own, cells⟩
    · exact separate other otherMember allowed ne k bound (span_of_sub (show _ + 8 ≤ _ by omega) lamports)
    · refine fields other otherMember allowed k bound (ownerBytes_of_window wrap
        (new := memReadU64 proposed (other.infoPtr + 16)) ?_)
      have either : (cpiModeOf s (call.inv s) == .committed) = true ∨
          memEq32 s.mem other.ownerPtr (call.inv s).progKeyPtr = true := own.symm
      simp only [either, ↓reduceIte] at cells
      rcases cells with ((c | c) | c) | c
      · exact Or.inl c
      · exact Or.inr (Or.inl c)
      · exact Or.inr (Or.inr (Or.inl c))
      · exact Or.inr (Or.inr (Or.inr c))
  have samePtr : other.lamportsPtr = info.lamportsPtr :=
    Classical.byContradiction fun ne => foreignLam ne
  have otherOwned := same other otherMember allowed samePtr
  have notCallee := owned_not_callee notSelf otherOwned
  have permitted : cpiModeOf s (call.inv s) = .committed ∨
      (memReadU64 s.mem info.lamportsPtr).toNat ≤ (memReadU64 proposed info.lamportsPtr).toNat := by
    rcases access with ⟨lamAllowed, _⟩ | ⟨own, cells⟩
    · simp only [notCallee, samePtr] at lamAllowed
      rcases lamAllowed with (mode | no) | le
      · refine Or.inl ?_
        cases h : cpiModeOf s (call.inv s) with
        | committed => rfl
        | direct =>
          rw [h] at mode
          exact absurd mode (by decide)
      · cases no
      · exact Or.inr (UInt64.le_iff_toNat_le.mp le)
    · refine absurd (ownerBytes_of_window wrap (new := memReadU64 proposed (other.infoPtr + 16)) ?_)
        (fields other otherMember allowed k bound)
      have either : (cpiModeOf s (call.inv s) == .committed) = true ∨
          memEq32 s.mem other.ownerPtr (call.inv s).progKeyPtr = true := own.symm
      simp only [either, ↓reduceIte] at cells
      rcases cells with ((c | c) | c) | c
      · exact Or.inl c
      · exact Or.inr (Or.inl c)
      · exact Or.inr (Or.inr (Or.inl c))
      · exact Or.inr (Or.inr (Or.inr c))
  have allAllowed : ∀ j : Nat, j < 8 →
      t.mem (info.lamportsPtr + UInt64.ofNat j) = proposed (info.lamportsPtr + UInt64.ofNat j) := by
    intro j jb
    have lamAllowed : (cpiModeOf s (call.inv s) == .committed || memEq32 s.mem other.ownerPtr
      (call.inv s).progKeyPtr ||
        decide (memReadU64 proposed other.lamportsPtr ≥ memReadU64 s.mem other.lamportsPtr)) = true := by
      rcases permitted with mode | le
      · rw [mode]
        simp [show (CpiWritebackMode.committed == CpiWritebackMode.committed) = true by decide]
      · rw [samePtr, Bool.or_eq_true]
        exact Or.inr (decide_eq_true (UInt64.le_iff_toNat_le.mpr le))
    have there : cpiAddrWritable s.mem proposed (call.inv s) (info.lamportsPtr + UInt64.ofNat j) (cpiModeOf s
      (call.inv s)) =
        true := by
      refine List.any_eq_true.mpr ⟨other, active, ?_⟩
      unfold cpiAccountWritable cpiWriteWindowOf
      simp only [allowed, Bool.not_true, Bool.false_eq_true, ↓reduceIte, CpiWriteWindow.contains, samePtr,
        decide_eq_true (offset j jb)]
      rw [show (cpiModeOf s (call.inv s) == .committed || memEq32 s.mem other.ownerPtr (call.inv s).progKeyPtr ||
        decide (memReadU64 proposed info.lamportsPtr ≥ memReadU64 s.mem info.lamportsPtr)) = true from
        samePtr ▸ lamAllowed]
      rfl
    rw [mem, there]
    rfl
  have read : memReadU64 t.mem info.lamportsPtr = memReadU64 proposed info.lamportsPtr :=
    CpiCommitAuto.memReadU64_eq_of_8bytes allAllowed
  rw [read]
  rcases permitted with mode | le
  · obtain ⟨spl, sys⟩ := not_builtin unlinked mode
    have other : ¬ IsModelledCall s.mem (call.inv s) := fun known =>
      known.elim (fun k => sys k.1) (fun k => spl k.1)
    exact (policy.2 s.mem proposed (call.inv s) other notSelf handled).2.1 info member writable owned
      (fun w hw hW _ k hk => fields w hw hW k hk) separate same
  · exact le

private theorem writeback_covers {orig new : UInt64} {k : Nat} (small : k < new.toNat) (room : k < 10240)
    (fits : orig.toNat + 10240 < 2 ^ 64) :
    k < (cpiWritebackDataLen orig new).toNat := by
  have inc : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := by decide
  have max : MAX_ACCOUNT_DATA_LEN.toNat = 10485760 := by decide
  have capped : k < (cpiCappedDataLen orig new).toNat := by
    unfold cpiCappedDataLen
    split
    case isFalse no =>
      rw [gt_iff_lt, UInt64.lt_iff_toNat_lt] at no
      omega
    case isTrue grows =>
      split
      · exact small
      case isFalse over =>
        rw [gt_iff_lt, UInt64.lt_iff_toNat_lt] at grows
        rw [UInt64.le_iff_toNat_le, UInt64.toNat_add, inc] at over
        rw [UInt64.toNat_add, inc]
        have := new.toNat_lt
        omega
  unfold cpiWritebackDataLen
  split
  · exact capped
  · omega

/-- Two account infos for one account. -/
def CpiSameAccount (a b : CpiAccountInfo) : Prop :=
  a.ownerPtr = b.ownerPtr ∧ a.lamportsPtr = b.lamportsPtr ∧ a.dataPtr = b.dataPtr ∧ a.dataLen = b.dataLen

/-- A writable passed account that was not `progId`'s before a call and is after it has zero data: up to its new
    length, as far as one call may grow an account. `length`: the two copies of the data length agree, for every
    info of this account, and `decoded`: `info` states that length. `own`: the owner word is not among the account's
    lamports or data. `apart`: no writable info of another account covers it. `layout`, for every account that the
    System or token program can be given: its owner word does not wrap, its lamports, length and data are not in this
    owner word, and if its owner word is, then it is this account. All hold for serialized accounts. -/
theorem call_hands_zeroed (run : CpiStep call 0 s t)
    (policy : CpiPolicyNested progId s.cpiHandler)
    (notSelf : ¬ isProgInv progId s.mem (call.inv s)) (flat : ∀ info ∈ (call.inv s).infos, CpiNoWrap info)
    {info : CpiAccountInfo} (member : info ∈ (call.inv s).infos) (notOurs : ¬ OwnedByProg progId s.mem info)
    (ours : OwnedByProg progId t.mem info)
    (length : ∀ o ∈ (call.inv s).infos, CpiSameAccount o info →
      memReadU64 s.mem (o.infoPtr + 16) = memReadU64 s.mem (o.lamportsPtr + 8))
    (own : ∀ k : Nat, k < 32 → ¬ inSpan info.lamportsPtr 8 (info.ownerPtr + UInt64.ofNat k) ∧
      ¬ inSpanNat info.dataPtr (info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat)
        (info.ownerPtr + UInt64.ofNat k))
    (apart : ∀ o ∈ (call.inv s).infos, cpiMetaAllowsWrite s.mem (call.inv s) o = true → ¬ CpiSameAccount o info →
      ∀ x : Ptr, inSpan info.ownerPtr 32 x → ¬ inSpan o.lamportsPtr 8 x ∧ ¬ CpiOwnerBytes o x)
    (decoded : info.dataLen = memReadU64 s.mem (info.infoPtr + 16))
    (layout : ∀ o, (o ∈ (call.inv s).infos ∨ ∃ cs ∈ (call.inv s).callerSlots, cs.isExecutable = true ∧ o = cs.info) →
      o.ownerPtr.toNat + 32 ≤ 2 ^ 64 ∧ (∀ k : Nat, k < 32 → CpiAway o (info.ownerPtr + UInt64.ofNat k)) ∧
      ∀ k : Nat, k < 32 → inSpan o.ownerPtr 32 (info.ownerPtr + UInt64.ofNat k) → CpiSameAccount o info) :
    ∀ k : Nat, k < (memReadU64 t.mem (info.lamportsPtr + 8)).toNat → k < 10240 →
      t.mem (info.dataPtr + UInt64.ofNat k) = 0 := by
  obtain ⟨proposed, handled, mem⟩ := effect run
  have inc : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := by decide
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have step (p : Ptr) (k : Nat) (fits : p.toNat + k < 2 ^ 64) : (p + UInt64.ofNat k).toNat = p.toNat + k := by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt fits]
  have inOwner (k : Nat) (small : k < 32) : inSpan info.ownerPtr 32 (info.ownerPtr + UInt64.ofNat k) := by
    have := (flat info member).owner
    unfold inSpan
    rw [step _ k (by omega), h32]
    omega
  -- some byte of the owner changed, and only a window of this account can have changed it
  have changed : ∃ k : Nat, k < 32 ∧
      t.mem (info.ownerPtr + UInt64.ofNat k) ≠ s.mem (info.ownerPtr + UInt64.ofNat k) := by
    refine Classical.byContradiction fun none_ => notOurs (ownedByProg_of_owner_kept (fun k small => ?_) ours)
    exact Classical.byContradiction fun differs => none_ ⟨k, small, differs⟩
  obtain ⟨k₀, small₀, differs⟩ := changed
  obtain ⟨writer, active, _, allowed, window⟩ := TxCpiWallAuto.cpi_wall run differs
  have listed := cpiActiveInfos_mem active
  have wrap := flat writer listed
  have lam := wrap.lamports
  have twin : CpiSameAccount writer info := Classical.byContradiction fun ne => by
    have away := apart writer listed allowed ne _ (inOwner k₀ small₀)
    rcases window with lamports | ⟨_, cells⟩
    · exact away.1 (span_of_sub (show _ + 8 ≤ _ by omega) lamports)
    · exact away.2 (ownerBytes_of_window wrap cells)
  have agreed := length writer listed twin
  obtain ⟨sameOwner, sameLamports, sameData, sameLength⟩ := twin
  have notOurs' : ¬ OwnedByProg progId s.mem writer := by
    unfold OwnedByProg at notOurs ⊢
    rwa [sameOwner]
  have ours' : OwnedByProg progId t.mem writer := by
    unfold OwnedByProg at ours ⊢
    rwa [sameOwner]
  have own' : ∀ k : Nat, k < 32 → ¬ inSpan writer.lamportsPtr 8 (writer.ownerPtr + UInt64.ofNat k) ∧
      ¬ inSpanNat writer.dataPtr (writer.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat)
        (writer.ownerPtr + UInt64.ofNat k) := by
    rwa [sameOwner, sameLamports, sameData, sameLength]
  have ownerFits := wrap.owner
  have room := wrap.room
  have data := wrap.data
  have mode : (cpiModeOf s (call.inv s) == .committed) = true ∨
      memEq32 s.mem writer.ownerPtr (call.inv s).progKeyPtr = true := by
    rcases window with lamports | ⟨either, _⟩
    · exact absurd (span_of_sub (show _ + 8 ≤ _ by omega) lamports) (sameLamports ▸ (own k₀ small₀).1)
    · rcases either with callee | committed
      · exact .inr callee
      · rw [committed]
        exact .inl (by decide)
  have copied (x : Ptr) (inside : x - writer.ownerPtr < 32 ∨ x - (writer.lamportsPtr + 8) < 8 ∨
      x - writer.dataPtr < cpiWritebackDataLen writer.dataLen (memReadU64 proposed (writer.infoPtr + 16))) :
      t.mem x = proposed x := by
    have there : cpiAddrWritable s.mem proposed (call.inv s) x (cpiModeOf s (call.inv s)) = true := by
      refine List.any_eq_true.mpr ⟨writer, active, ?_⟩
      unfold cpiAccountWritable cpiWriteWindowOf
      simp only [allowed, mode, Bool.not_true, Bool.false_eq_true, ↓reduceIte, CpiWriteWindow.contains,
        Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      refine .inr ⟨mode.symm, ?_⟩
      rcases inside with c | c | c
      · exact .inl (.inl (.inl c))
      · exact .inl (.inr c)
      · exact .inr c
    rw [mem, there]
    rfl
  have near (p : Ptr) (k n : Nat) (small : k < n) (fits : p.toNat + k < 2 ^ 64) (bound : n < 2 ^ 64) :
      (p + UInt64.ofNat k) - p < UInt64.ofNat n := by
    rw [UInt64.add_comm, UInt64.add_sub_cancel, UInt64.lt_iff_toNat_lt,
      UInt64.toNat_ofNat_of_lt' (by omega : k < 2 ^ 64), UInt64.toNat_ofNat_of_lt' bound]
    exact small
  have owner : ∀ k : Nat, k < 32 →
      t.mem (writer.ownerPtr + UInt64.ofNat k) = proposed (writer.ownerPtr + UInt64.ofNat k) :=
    fun k small => copied _ (.inl (near _ k 32 small (by omega) (by decide)))
  by_cases modelled : IsModelledCall s.mem (call.inv s)
  · have run' : defaultCpiHandler s.mem (call.inv s) = (0, proposed) := policy.1 _ _ modelled ▸ handled
    have moved : proposed (info.ownerPtr + UInt64.ofNat k₀) ≠ s.mem (info.ownerPtr + UInt64.ofNat k₀) := by
      rw [← sameOwner, ← owner k₀ small₀, sameOwner]
      exact differs
    have assign : isSystemProgInv s.mem (call.inv s) ∧ memReadU32 s.mem (call.inv s).dataPtr = 1 :=
      Classical.byContradiction fun no => moved (defaultCpiHandler_writes run' no fun o given =>
        (layout o given).2.1 k₀ small₀)
    obtain ⟨o, given, within, zero, outside⟩ :=
      defaultCpiHandler_assign run' assign.1 assign.2 moved fun o given => (layout o given).1
    have twin := (layout o given).2.2 k₀ small₀ within
    -- what is not in this owner word is as it was
    have kept (y : Ptr) (no : ∀ k : Nat, k < 32 → y ≠ info.ownerPtr + UInt64.ofNat k) : t.mem y = s.mem y := by
      have same : proposed y = s.mem y := by
        refine outside y fun inside => ?_
        rw [twin.1] at inside
        have fits := (layout info (Or.inl member)).1
        unfold inSpan at inside
        rw [h32] at inside
        refine no (y.toNat - info.ownerPtr.toNat) (by omega) (UInt64.toNat_inj.mp ?_)
        have := y.toNat_lt
        rw [step _ _ (by omega)]
        omega
      rw [mem]
      split
      · exact same
      · rfl
    have length' : memReadU64 t.mem (info.lamportsPtr + 8) = memReadU64 s.mem (info.lamportsPtr + 8) := by
      refine CpiCommitted.word_eq fun k small => kept _ fun j bound equal => ?_
      have away := (layout info (Or.inl member)).2.1 j bound
      have fits := away.lamportsFits
      refine away.lamports ?_
      have h16 : (16 : UInt64).toNat = 16 := rfl
      have at8 : (info.lamportsPtr + 8).toNat = info.lamportsPtr.toNat + 8 := by
        rw [UInt64.toNat_add, h8, Nat.mod_eq_of_lt (by omega)]
      rw [← equal]
      unfold inSpan
      rw [step _ k (by omega), at8, h16]
      omega
    intro k short far
    have inside : k < info.dataLen.toNat := by
      rw [decoded, length info member ⟨rfl, rfl, rfl, rfl⟩, ← length']
      exact short
    have data := (flat info member).data
    rw [inc] at data
    rw [kept]
    · rw [← twin.2.2.1]
      exact memAllZero_at zero (twin.2.2.2 ▸ inside)
    · intro j bound equal
      refine (own j bound).2 ?_
      rw [← equal, inc]
      unfold inSpanNat
      rw [step _ k (by omega)]
      omega
  have theirs : OwnedByProg progId proposed writer :=
    ownedByProg_of_owner_kept owner ours'
  have shifted : (writer.lamportsPtr + 8).toNat = writer.lamportsPtr.toNat + 8 := by
    rw [UInt64.toNat_add, h8]
    omega
  have newLength : memReadU64 t.mem (writer.lamportsPtr + 8) = memReadU64 proposed (writer.lamportsPtr + 8) :=
    CpiCommitted.word_eq fun k small =>
      copied _ (.inr (.inl (near _ k 8 small (by omega) (by decide))))
  have notData : ∀ o ∈ (call.inv s).infos, cpiMetaAllowsWrite s.mem (call.inv s) o = true → ∀ k : Nat, k < 32 →
      ¬ inSpanNat o.dataPtr (o.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat)
        (writer.ownerPtr + UInt64.ofNat k) := by
    intro o member' allows k small inside
    by_cases one : CpiSameAccount o info
    · rw [one.2.2.1.trans sameData.symm, one.2.2.2.trans sameLength.symm] at inside
      exact (own' k small).2 inside
    · exact (apart o member' allows one _ (sameOwner ▸ inOwner k small)).2 (.inl inside)
  obtain ⟨agree, zero⟩ := (policy.2 s.mem proposed (call.inv s) modelled notSelf handled).2.2.2 writer listed allowed
    notOurs' theirs notData agreed
  intro k short far
  rw [← sameLamports] at short
  rw [← sameData]
  rw [newLength] at short
  have covered : k < (cpiWritebackDataLen writer.dataLen (memReadU64 proposed (writer.infoPtr + 16))).toNat :=
    writeback_covers (agree ▸ short) far (by omega)
  rw [copied _ (.inr (.inr ?_))]
  · exact memAllZero_at zero short
  · rw [UInt64.add_comm, UInt64.add_sub_cancel, UInt64.lt_iff_toNat_lt,
      UInt64.toNat_ofNat_of_lt' (by omega : k < 2 ^ 64)]
    exact covered

end
end LeanSVM.Verify
