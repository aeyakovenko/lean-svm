import LeanSVM.Verify.ChainExt

/-!
# What a called program may change, when it calls further programs (`lean-svm#185`)

`CpiPolicyAgave` lets a called program change only the data of accounts it owns itself, so it describes a
callee that makes no calls. `CpiPolicyNested` also allows what the callee's own calls change.

The reason `progId`'s accounts stay protected: only the owner of an account changes its data or owner or takes
its lamports, and the runtime refuses `progId -> callee -> ... -> progId`, so nothing below the callee runs
`progId`.

The handler alone is not enough. `sysInvokeSignedC` copies back the data of accounts the callee does not own
only for a callee listed in `linkedCalleeProgs`. `EntryStep` therefore allows every such list.
-/

set_option autoImplicit false

namespace LeanSVM.Verify

instance (mem : UInt64 → UInt8) (inv : CpiInvocation) : Decidable (isSplTokenV1Inv mem inv) := by
  unfold isSplTokenV1Inv
  infer_instance

instance (mem : UInt64 → UInt8) (inv : CpiInvocation) : Decidable (isSystemProgInv mem inv) := by
  unfold isSystemProgInv
  infer_instance

/-- The account of `info` belongs to `progId`. -/
def OwnedByProg (progId : Pubkey) (mem : UInt64 → UInt8) (info : CpiAccountInfo) : Prop :=
  memReadU64 mem info.ownerPtr = progId.w0 ∧ memReadU64 mem (info.ownerPtr + 8) = progId.w1 ∧
  memReadU64 mem (info.ownerPtr + 16) = progId.w2 ∧ memReadU64 mem (info.ownerPtr + 24) = progId.w3

/-- The bytes of a passed account that only its owner changes: data (with room to grow), both copies of the
    data length, and the owner. -/
def CpiOwnerBytes (info : CpiAccountInfo) (x : UInt64) : Prop :=
  inSpanNat info.dataPtr (info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat) x ∨
  inSpan (info.infoPtr + 16) 8 x ∨ inSpan (info.lamportsPtr + 8) 8 x ∨ inSpan info.ownerPtr 32 x

/-- The System instructions `defaultCpiHandler` implements: `Assign`, `Transfer`, `Allocate`. -/
def modelledSystemOps : List UInt32 := [1, 2, 8]

/-- The SPL Token instructions it implements: `Transfer`, `SetAuthority`, `MintTo`, `Burn`, `TransferChecked`,
    `InitializeAccount3`. -/
def modelledTokenOps : List UInt8 := [3, 6, 7, 8, 12, 18]

/-- A call whose behaviour `defaultCpiHandler` states. -/
def IsModelledCall (mem : UInt64 → UInt8) (inv : CpiInvocation) : Prop :=
  (isSystemProgInv mem inv ∧ memReadU32 mem inv.dataPtr ∈ modelledSystemOps) ∨
  (isSplTokenV1Inv mem inv ∧ mem inv.dataPtr ∈ modelledTokenOps)

/-- The lists miss nothing: every other System or SPL Token instruction fails in `defaultCpiHandler`.
    `CpiModelledTest` shows that each listed one can succeed. -/
theorem defaultCpiHandler_unmodelled_fails {mem : UInt64 → UInt8} {inv : CpiInvocation}
    (builtin : isSplTokenV1Inv mem inv ∨ isSystemProgInv mem inv) (other : ¬ IsModelledCall mem inv) :
    (defaultCpiHandler mem inv).1 = 1 := by
  unfold defaultCpiHandler
  split
  · rfl
  · rcases builtin with spl | sys
    · have op : mem inv.dataPtr ∉ modelledTokenOps := fun h => other (Or.inr ⟨spl, h⟩)
      simp only [modelledTokenOps, List.mem_cons, List.not_mem_nil, or_false, not_or] at op
      obtain ⟨n3, n6, n7, n8, n12, n18⟩ := op
      obtain ⟨w0, w1, w2, w3⟩ := spl
      simp [w0, w1, w2, w3, n3, n6, n7, n8, n12, n18, ite_self,
        show (CPI.TOKEN_PROG_W0 ||| CPI.TOKEN_PROG_W1 ||| CPI.TOKEN_PROG_W2 ||| CPI.TOKEN_PROG_W3) ≠ 0 by decide]
    · have op : memReadU32 mem inv.dataPtr ∉ modelledSystemOps := fun h => other (Or.inl ⟨sys, h⟩)
      simp only [modelledSystemOps, List.mem_cons, List.not_mem_nil, or_false, not_or] at op
      obtain ⟨n1, n2, n8⟩ := op
      have zero : ((memReadU64 mem inv.progKeyPtr ||| memReadU64 mem (inv.progKeyPtr + 8) |||
          memReadU64 mem (inv.progKeyPtr + 16) ||| memReadU64 mem (inv.progKeyPtr + 24)) == 0) = true := sys
      simp [zero, n1, n2, n8, ite_self]

/-- The rule for a called program nobody has described. The calls of `IsModelledCall` behave exactly as
    `defaultCpiHandler`, so one of them that fails there fails here. Every other call except to `progId`, System and
    SPL Token instructions outside those lists included, on success:
    * changes only accounts passed as writable: their lamports, and if `progId` does not own them also their
      data, data length and owner,
    * does not take lamports from an account `progId` owns.
    Calls of `progId` to itself are not constrained. -/
def CpiPolicyNested (progId : Pubkey) (h : VerifyCpiHandler) : Prop :=
  (∀ mem inv, IsModelledCall mem inv → h mem inv = defaultCpiHandler mem inv) ∧
  (∀ mem mem' inv, ¬ IsModelledCall mem inv → ¬ isProgInv progId mem inv →
    h mem inv = (0, mem') →
    (∀ x : UInt64,
      (∀ info ∈ inv.infos, cpiMetaAllowsWrite mem inv info = true →
        ¬ inSpan info.lamportsPtr 8 x ∧ (¬ OwnedByProg progId mem info → ¬ CpiOwnerBytes info x)) →
      mem' x = mem x) ∧
    (∀ info ∈ inv.infos, cpiMetaAllowsWrite mem inv info = true → OwnedByProg progId mem info →
      (∀ other ∈ inv.infos, cpiMetaAllowsWrite mem inv other = true → ¬ OwnedByProg progId mem other →
        ∀ k : Nat, k < 8 → ¬ CpiOwnerBytes other (info.lamportsPtr + UInt64.ofNat k)) →
      (∀ other ∈ inv.infos, cpiMetaAllowsWrite mem inv other = true → other.lamportsPtr ≠ info.lamportsPtr →
        ∀ k : Nat, k < 8 → ¬ inSpan other.lamportsPtr 8 (info.lamportsPtr + UInt64.ofNat k)) →
      (∀ other ∈ inv.infos, cpiMetaAllowsWrite mem inv other = true → other.lamportsPtr = info.lamportsPtr →
        OwnedByProg progId mem other) →
      (memReadU64 mem info.lamportsPtr).toNat ≤ (memReadU64 mem' info.lamportsPtr).toNat) ∧
    ((∀ info ∈ inv.infos,
        ACC_MEM_LO.toNat ≤ info.lamportsPtr.toNat ∧ ACC_MEM_LO.toNat ≤ info.dataPtr.toNat ∧
        ACC_MEM_LO.toNat ≤ info.ownerPtr.toNat) →
      ∀ x : UInt64, x.toNat < ACC_MEM_LO.toNat →
        (∀ info ∈ inv.infos, cpiMetaAllowsWrite mem inv info = true → ¬ OwnedByProg progId mem info →
          ¬ inSpan (info.infoPtr + 16) 8 x) →
        mem' x = mem x))

/-- A call of the token program with a modelled instruction is answered as Solana's token program answers it. -/
theorem CpiPolicyNested.token_call {progId : Pubkey} {h : VerifyCpiHandler} (policy : CpiPolicyNested progId h)
    {mem : UInt64 → UInt8} {inv : CpiInvocation}
    (program : memReadBytes mem inv.progKeyPtr 32 = pubkeyToBytes splTokenProgId)
    (op : mem inv.dataPtr ∈ modelledTokenOps) : h mem inv = defaultCpiHandler mem inv := by
  rw [memReadBytes_32_eq_pubkeyToBytes_mem] at program
  have key := pubkeyToBytes_injective program
  exact policy.1 mem inv (Or.inr ⟨⟨congrArg Pubkey.w0 key, congrArg Pubkey.w1 key, congrArg Pubkey.w2 key,
    congrArg Pubkey.w3 key⟩, op⟩)

/-- The list of callees whose writes to other owners' accounts are copied back does not name SPL Token or System:
    neither makes calls, so all either changes is what a program that is not listed can change (data and owner of
    accounts it owns, and lamport credits): leaving them out loses no behaviour. -/
def PinnedUnlinked (linked : List (List UInt8)) : Prop :=
  pubkeyToBytes splTokenProgId ∉ linked ∧ pubkeyToBytes systemProgId ∉ linked

theorem unlinked_nil : PinnedUnlinked [] := ⟨List.not_mem_nil, List.not_mem_nil⟩

/-- Every handler that the rule for a callee without calls allows is allowed here. -/
theorem cpiPolicyNested_of_agave {progId : Pubkey} {h : VerifyCpiHandler} (old : CpiPolicyAgave progId h) :
    CpiPolicyNested progId h := by
  refine ⟨fun mem inv known => old.1 mem inv ?_, fun mem mem' inv other self run => ?_⟩
  · exact known.elim (fun k => Or.inr k.1) (fun k => Or.inl k.1)
  have builtin : ¬ (isSplTokenV1Inv mem inv ∨ isSystemProgInv mem inv) := fun known => by
    have fails := defaultCpiHandler_unmodelled_fails known other
    rw [← old.1 mem inv known, run] at fails
    exact absurd (show (0 : UInt64) = 1 from fails) (by decide)
  have spl : ¬ isSplTokenV1Inv mem inv := fun h => builtin (Or.inl h)
  have sys : ¬ isSystemProgInv mem inv := fun h => builtin (Or.inr h)
  obtain ⟨frame, lamports, stack⟩ := old.2 mem mem' inv spl sys self run
  have foreign : ∀ info : CpiAccountInfo, memEq32 mem info.ownerPtr inv.progKeyPtr = true →
      ¬ OwnedByProg progId mem info := by
    intro info callee owned
    rw [progOwned_not_calleeOwned self owned] at callee
    cases callee
  refine ⟨?_, ?_, ?_⟩
  · intro x outside
    refine frame x ?_ ?_ ?_ ?_
    · intro info member writable callee span
      exact (outside info member writable).2 (foreign info callee) (Or.inl span)
    · intro info member writable
      exact (outside info member writable).1
    · intro info member writable callee
      have no := (outside info member writable).2 (foreign info callee)
      exact ⟨fun span => no (Or.inr (Or.inl span)), fun span => no (Or.inr (Or.inr (Or.inl span)))⟩
    · intro info member writable callee _ span
      exact (outside info member writable).2 (foreign info callee) (Or.inr (Or.inr (Or.inr span)))
  · intro info member writable owned apart separate same
    refine lamports info member writable (progOwned_not_calleeOwned self owned) ?_ separate ?_
    · intro other otherMember otherWritable callee k bound
      have no := apart other otherMember otherWritable (foreign other callee) k bound
      exact ⟨fun span => no (Or.inl span), fun span => no (Or.inr (Or.inl span)),
        fun span => no (Or.inr (Or.inr (Or.inl span))), fun _ span => no (Or.inr (Or.inr (Or.inr span)))⟩
    · intro other otherMember otherWritable equal
      exact progOwned_not_calleeOwned self (same other otherMember otherWritable equal)
  · intro above x low outside
    refine stack above x low ?_
    intro info member writable callee
    exact outside info member writable (foreign info callee)

theorem defaultCpiHandler_satisfies_cpiPolicyNested (progId : Pubkey) :
    CpiPolicyNested progId defaultCpiHandler :=
  cpiPolicyNested_of_agave (defaultCpiHandler_satisfies_cpiPolicyAgave progId)

end LeanSVM.Verify
