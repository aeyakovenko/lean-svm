import LeanSVM.Verify.CpiCommitAuto
import LeanSVM.Verify.CpiInvokeAuto
import LeanSVM.Verify.Transaction
import LeanSVM.Verify.Hygiene

/-!
# A callee that writes an account it does not own (`lean-svm#185`)

`writesForeign` stands for a program that changes another owner's account through a call of its own.
`CpiPolicyNested` allows it and `CpiPolicyAgave` does not. In `.direct` writeback the write is discarded, and in
`.committed` writeback it lands, so a model that wants such callees must allow both.

`entry_changes_token` runs it end to end: one `EntryStep` of a program that calls such a callee changes the data
of a token account on the resulting chain.
-/

set_option autoImplicit false

namespace LeanSVM.Verify.CpiPolicyNestedTest
open LeanSVM.Verify LeanSVM.Verify.CpiInvokeAuto

instance (progId : Pubkey) (mem : UInt64 → UInt8) (info : CpiAccountInfo) :
    Decidable (OwnedByProg progId mem info) := by
  unfold OwnedByProg
  infer_instance

instance (mem : UInt64 → UInt8) (inv : CpiInvocation) : Decidable (isSplTokenV1Inv mem inv) := by
  unfold isSplTokenV1Inv
  infer_instance

instance (mem : UInt64 → UInt8) (inv : CpiInvocation) : Decidable (isSystemProgInv mem inv) := by
  unfold isSystemProgInv
  infer_instance

/-- Sets the first data byte of every writable passed account that `progId` does not own. -/
def writesForeign (progId : Pubkey) : VerifyCpiHandler := fun mem inv =>
  if isSplTokenV1Inv mem inv ∨ isSystemProgInv mem inv then defaultCpiHandler mem inv
  else (0, fun x =>
    if ∃ info ∈ inv.infos, cpiMetaAllowsWrite mem inv info = true ∧ ¬ OwnedByProg progId mem info ∧
      x = info.dataPtr ∧ ACC_MEM_LO.toNat ≤ info.dataPtr.toNat then 7 else mem x)

private theorem dataPtr_in_span (info : CpiAccountInfo) : CpiOwnerBytes info info.dataPtr := by
  have : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := by decide
  exact Or.inl ⟨Nat.le_refl _, by omega⟩

theorem writesForeign_allowed (progId : Pubkey) : CpiPolicyNested progId (writesForeign progId) := by
  refine ⟨fun mem inv known => ?_, fun mem mem' inv other _ run => ?_⟩
  · have builtin : isSplTokenV1Inv mem inv ∨ isSystemProgInv mem inv :=
      known.elim (fun k => Or.inr k.1) (fun k => Or.inl k.1)
    simp [writesForeign, builtin]
  have builtin : ¬ (isSplTokenV1Inv mem inv ∨ isSystemProgInv mem inv) := fun known => by
    have fails := defaultCpiHandler_unmodelled_fails known other
    have same : writesForeign progId mem inv = defaultCpiHandler mem inv := by simp [writesForeign, known]
    rw [← same, run] at fails
    exact absurd (show (0 : UInt64) = 1 from fails) (by decide)
  have spl : ¬ isSplTokenV1Inv mem inv := fun h => builtin (Or.inl h)
  have sys : ¬ isSystemProgInv mem inv := fun h => builtin (Or.inr h)
  simp only [writesForeign, spl, sys, or_self, ↓reduceIte, Prod.mk.injEq, true_and] at run
  subst run
  refine ⟨?_, ?_, ?_⟩
  · intro x outside
    refine ite_eq_right fun ⟨info, member, writable, foreign, at_, _⟩ => ?_
    exact (outside info member writable).2 foreign (at_ ▸ dataPtr_in_span info)
  · intro info _ _ _ apart _ _
    refine Nat.le_of_eq (congrArg UInt64.toNat (Eq.symm ?_))
    refine CpiCommitAuto.memReadU64_eq_of_8bytes fun k bound => ?_
    refine ite_eq_right fun ⟨other, member, writable, foreign, at_, _⟩ => ?_
    exact apart other member writable foreign k bound (at_ ▸ dataPtr_in_span other)
  · intro _ x low _
    refine ite_eq_right fun ⟨info, _, _, _, at_, above⟩ => ?_
    subst at_
    omega

/-! ### One concrete call -/

def progId : Pubkey := ⟨9, 0, 0, 0⟩

/-- Callee id `1, 0, ...` at address 1000, and one writable meta at 2000. Everything else is zero. -/
def mem : UInt64 → UInt8 := fun a => if a = 1000 ∨ a = 2008 then 1 else 0

def account : CpiAccountInfo :=
  { infoPtr := 0x400004000, keyPtr := 0, lamportsPtr := 0x400001000, dataLen := 1, dataPtr := 0x400002000,
    ownerPtr := 0x400003000, isSigner := false, isWritable := true }

def call : CpiInvocation :=
  { progKeyPtr := 1000, metasPtr := 2000, metasLen := 1, dataPtr := 0, dataLen := 0, infos := [account],
    seedsPtr := 0, seedsLen := 0, callerSlotPrivileges := fun _ => some (false, true) }

theorem unknown_callee : ¬ isSplTokenV1Inv mem call ∧ ¬ isSystemProgInv mem call ∧ ¬ isProgInv progId mem call := by
  refine ⟨?_, ?_, ?_⟩
  · unfold isSplTokenV1Inv
    decide
  · unfold isSystemProgInv
    decide
  · unfold isProgInv
    decide

theorem writable : cpiMetaAllowsWrite mem call account = true := by decide

theorem writesForeign_refused_by_old_rule : ¬ CpiPolicyAgave progId (writesForeign progId) := by
  intro old
  obtain ⟨spl, sys, self⟩ := unknown_callee
  have run : writesForeign progId mem call = (0, (writesForeign progId mem call).2) := by
    simp [writesForeign, spl, sys]
  have frame := (old.2 mem _ call spl sys self run).1 account.dataPtr
  have kept : (writesForeign progId mem call).2 account.dataPtr = mem account.dataPtr := by
    have foreign : memEq32 mem account.ownerPtr call.progKeyPtr = false := by decide
    have alone : ∀ info ∈ call.infos, info = account := fun info member => List.mem_singleton.mp member
    refine frame ?_ ?_ ?_ ?_
    · intro info member _ callee
      rw [alone info member, foreign] at callee
      cases callee
    · intro info member _ span
      rw [alone info member] at span
      have : account.dataPtr.toNat = 0x400002000 := by decide
      have : account.lamportsPtr.toNat = 0x400001000 := by decide
      have : (8 : UInt64).toNat = 8 := rfl
      unfold inSpan at span
      omega
    · intro info member _ callee
      rw [alone info member, foreign] at callee
      cases callee
    · intro info member _ callee
      rw [alone info member, foreign] at callee
      cases callee
  have written : (writesForeign progId mem call).2 account.dataPtr = 7 := by
    simp only [writesForeign, spl, sys, or_self, ↓reduceIte]
    refine ite_eq_left ⟨account, List.mem_singleton.mpr rfl, writable, ?_, rfl, by decide⟩
    intro owned
    have : memReadU64 mem account.ownerPtr ≠ progId.w0 := by decide
    exact this owned.1
  have zero : mem account.dataPtr = 0 := by decide
  rw [written, zero] at kept
  exact absurd kept (by decide)

/-- The model discards that write in `.direct` writeback and keeps it in `.committed` writeback. -/
theorem write_needs_committed (proposed : UInt64 → UInt8) (length : memReadU64 proposed (account.infoPtr + 16) = 1) :
    cpiAccountWritable mem proposed call account account.dataPtr .direct = false ∧
    cpiAccountWritable mem proposed call account account.dataPtr .committed = true := by
  have foreign : memEq32 mem account.ownerPtr call.progKeyPtr = false := by decide
  have away : ¬ account.dataPtr - account.lamportsPtr < 8 := by decide
  have inside : account.dataPtr - account.dataPtr < cpiWritebackDataLen account.dataLen 1 := by decide
  unfold cpiAccountWritable cpiWriteWindowOf
  simp only [writable, foreign, length, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine ⟨?_, ?_⟩
  · have direct : (CpiWritebackMode.direct == CpiWritebackMode.committed) = false := by decide
    simp [CpiWriteWindow.contains, away, direct]
  · have committed : (CpiWritebackMode.committed == CpiWritebackMode.committed) = true := by decide
    simp only [CpiWriteWindow.contains, committed, Bool.or_true, Bool.true_and, Bool.or_eq_true,
      decide_eq_true_eq]
    exact Or.inr (Or.inr inside)

/-! ### The same callee under a program entry, down to the resulting chain -/

def calleeId : Pubkey := ⟨1, 0, 0, 0⟩
def tokenKey : Pubkey := ⟨5, 0, 0, 0⟩

def tokenAccount : ChainAcct :=
  { key := tokenKey, owner := splTokenProgId, lamports := 1, data := ByteArray.mk (Array.replicate 165 0),
    executable := false }

def chain : Chain :=
  { accts := fun k => if k = tokenKey then some tokenAccount else none
    keysConsistent := fun _ _ h => by
      split at h
      · cases h
        simp [tokenAccount, *]
      · cases h }

def metas : List TxAccMeta := [{ key := tokenKey, isWritable := true }, { key := calleeId, isWritable := false }]

/-- Passes both accounts to the callee, the token account writable. -/
def calls (input : Ptr) : SolanaM Unit := fun s =>
  let program := accPtr ACC_MEM_LO (txAccSpecs chain metas []) 1
  invokeUnsigned 168 program ⟨input, 0⟩ [(input + 8, 1, 0)] [input + 8, program] .metasFirst s

def deployment : Deployment := Deployment.anyone progId calls (fun _ => False) (fun _ => False)

/-- The state the entry of `deployment` runs on, with the callee linked. -/
def before : SvmState :=
  { serializeTxWithCpi chain metas [] ByteArray.empty progId (writesForeign progId) with
    linkedCalleeProgs := [pubkeyToBytes calleeId], cpiReturnDataHandler := fun _ _ => none }

/-- First data byte of the token account after the entry. -/
def tokenByte : Option UInt8 :=
  match calls ACC_MEM_LO before with
  | .ok _ post => ((commitIx chain metas [] post).accts tokenKey).map (fun a => a.data.get! 0)
  | .err _ _ => none

/-- The programs of the recorded calls. -/
def calledPrograms : Option (List (List UInt8)) :=
  match calls ACC_MEM_LO before with
  | .ok _ post => some (post.cpiCalls.map CpiCall.program)
  | .err _ _ => none

theorem entry_changes_token :
    ∃ c' record, EntryStep deployment chain (.ours metas [] ByteArray.empty record) c' ∧
      (∃ call, record = [call] ∧ call.programIs calleeId) ∧
      (chain.accts tokenKey).map (fun a => a.data.get! 0) = some 0 ∧
      (c'.accts tokenKey).map (fun a => a.data.get! 0) = some 7 := by
  have changed : tokenByte = some 7 := by decide +kernel
  have called : calledPrograms = some [pubkeyToBytes calleeId] := by decide +kernel
  unfold tokenByte at changed
  unfold calledPrograms at called
  split at changed
  case h_2 => cases changed
  case h_1 post run =>
    have bounds : AgaveTxBounds chain metas [] ByteArray.empty := by
      refine ⟨by decide, fun m member => ?_, by decide +kernel⟩
      simp only [metas, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      all_goals decide +kernel
    have signed : ExtendedSignerOk deployment.isOffCurve deployment.userSigns deployment.pdaSigns [] :=
      fun _ member => absurd member List.not_mem_nil
    have unlinked : PinnedUnlinked [pubkeyToBytes calleeId] := by
      unfold PinnedUnlinked
      decide +kernel
    rw [run] at called
    simp only [Option.some.injEq] at called
    have one : ∃ call, post.cpiCalls = [call] ∧ call.programIs calleeId := by
      obtain ⟨call, rest, shape, program, none⟩ := List.map_eq_cons_iff.mp called
      rw [List.map_eq_nil_iff] at none
      exact ⟨call, none ▸ shape, program⟩
    exact ⟨_, _, .ours (linked := [pubkeyToBytes calleeId]) (returns := fun _ _ => none)
      (writesForeign_allowed progId) signed bounds unlinked run rfl, one, by decide +kernel, changed⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CpiPolicyNestedTest."

end LeanSVM.Verify.CpiPolicyNestedTest
