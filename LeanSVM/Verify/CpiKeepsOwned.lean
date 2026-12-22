import LeanSVM.Verify.CpiPolicyNested
import LeanSVM.Verify.TxCpiWallAuto
import LeanSVM.Verify.InputCpiSpecs
import LeanSVM.Verify.CpiCommitAuto

/-!
# A call to another program keeps our accounts (`lean-svm#185`)

For a call under `CpiPolicyNested` to a program other than `progId`, in either writeback mode: a byte of an
account that `progId` owns, other than its lamports, is unchanged, and its lamports do not fall. In `.committed`
mode the runtime copies back every writable account, so there the policy is what protects them. SPL Token and
System are never in that mode (`PinnedUnlinked`), so there the runtime protects them.
-/

set_option autoImplicit false

namespace LeanSVM.Verify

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

private theorem ownerBytes_of_window {info : CpiAccountInfo} (flat : CpiNoWrap info) {x new : UInt64}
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

end
end LeanSVM.Verify
