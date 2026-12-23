import LeanSVM.Verify.TransactionHandlerCall

/-!
# A called program for an example or a test (`lean-svm#191`)

`calleeModel program answer` is a model of the programs that can be called: `program` does what `answer` says, and
System and SPL Token do what they always do. If `answer` writes only into the data of writable accounts that `program`
owns (`OnlyOwnData`), the model obeys Solana's rules (`calleeModel_policy`), so an `Attempt` can use it, and a call
that `answer` answers is one that it `Accepts` (`calleeModel_accepts`).
-/
set_option autoImplicit false

namespace LeanSVM.Verify
open LeanSVM

/-- What a called program does: the memory it leaves, or `none` if it refuses the call. -/
abbrev CalleeAnswer := (UInt64 → UInt8) → CpiInvocation → Option (UInt64 → UInt8)

def calleeModel (program : Pubkey) (answer : CalleeAnswer) : VerifyCpiHandler := fun mem inv =>
  if memReadBytes mem inv.progKeyPtr 32 = pubkeyToBytes program then
    match answer mem inv with
    | some mem' => (0, mem')
    | none => (1, mem)
  else defaultCpiHandler mem inv

/-- `answer` changes only data of accounts that `program` owns and that the call passed writable. -/
def OnlyOwnData (program : Pubkey) (answer : CalleeAnswer) : Prop :=
  ∀ mem inv mem', answer mem inv = some mem' → ∀ x : UInt64,
    (∀ info ∈ inv.infos, cpiMetaAllowsWrite mem inv info = true →
      memReadBytes mem info.ownerPtr 32 = pubkeyToBytes program → ¬ inSpanNat info.dataPtr info.dataLen.toNat x) →
    mem' x = mem x

private theorem words_of_key {mem : UInt64 → UInt8} {p : UInt64} {key : Pubkey}
    (same : memReadBytes mem p 32 = pubkeyToBytes key) : memReadU64 mem p = key.w0 ∧ memReadU64 mem (p + 8) = key.w1 ∧
      memReadU64 mem (p + 16) = key.w2 ∧ memReadU64 mem (p + 24) = key.w3 := by
  rw [memReadBytes_32_eq_pubkeyToBytes_mem] at same
  have key := pubkeyToBytes_injective same
  exact ⟨congrArg Pubkey.w0 key, congrArg Pubkey.w1 key, congrArg Pubkey.w2 key, congrArg Pubkey.w3 key⟩

private theorem bytes_length (mem : UInt64 → UInt8) : ∀ (n : Nat) (p : UInt64), (memReadBytes mem p n).length = n
  | 0, _ => rfl
  | n + 1, p => congrArg (· + 1) (bytes_length mem n (p + 1))

/-- Every call that `defaultCpiHandler` does not know fails. -/
theorem defaultCpiHandler_other_fails {mem : UInt64 → UInt8} {inv : CpiInvocation} (other : ¬ IsModelledCall mem inv) :
    (defaultCpiHandler mem inv).1 = 1 := by
  by_cases builtin : isSplTokenV1Inv mem inv ∨ isSystemProgInv mem inv
  · exact defaultCpiHandler_unmodelled_fails builtin other
  have system : ((memReadU64 mem inv.progKeyPtr ||| memReadU64 mem (inv.progKeyPtr + 8) |||
      memReadU64 mem (inv.progKeyPtr + 16) ||| memReadU64 mem (inv.progKeyPtr + 24)) == 0) = false :=
    Bool.eq_false_iff.mpr fun yes => builtin (Or.inr yes)
  have spl : (memReadU64 mem inv.progKeyPtr == 0x93a165d7e1f6dd06 &&
      memReadU64 mem (inv.progKeyPtr + 8) == 0xac79ebce46e1cbd9 &&
      memReadU64 mem (inv.progKeyPtr + 16) == 0x91375b5fed85b41c &&
      memReadU64 mem (inv.progKeyPtr + 24) == 0xa900ff7e85f58c3a) = false := by
    refine Bool.eq_false_iff.mpr fun yes => builtin (Or.inl ?_)
    simp only [Bool.and_eq_true, beq_iff_eq] at yes
    exact ⟨yes.1.1.1, yes.1.1.2, yes.1.2, yes.2⟩
  unfold defaultCpiHandler
  split
  · rfl
  simp only [system, spl, Bool.false_eq_true, ↓reduceIte]

theorem calleeModel_policy {program : Pubkey} {answer : CalleeAnswer} (only : OnlyOwnData program answer)
    (notSystem : program ≠ systemProgId) (notToken : program ≠ splTokenProgId) (pid : Pubkey) :
    CpiPolicyNested pid (calleeModel program answer) := by
  refine ⟨fun mem inv known => ite_eq_right fun called => ?_, fun mem mem' inv other self run => ?_⟩
  · obtain ⟨w0, w1, w2, w3⟩ := words_of_key called
    rcases known with ⟨system, -⟩ | ⟨⟨t0, t1, t2, t3⟩, -⟩
    · refine notSystem ?_
      have zero : memIsZero32 mem inv.progKeyPtr = true := system
      simp only [memIsZero32, beq_iff_eq, UInt64.or_eq_zero_iff] at zero
      obtain ⟨⟨⟨z0, z1⟩, z2⟩, z3⟩ := zero
      cases program
      simp only at w0 w1 w2 w3
      subst w0 w1 w2 w3
      rw [z0, z1, z2, z3]
      rfl
    · refine notToken ?_
      cases program
      simp only at w0 w1 w2 w3
      subst w0 w1 w2 w3
      rw [t0, t1, t2, t3]
      rfl
  unfold calleeModel at run
  by_cases called : memReadBytes mem inv.progKeyPtr 32 = pubkeyToBytes program
  · rw [ite_eq_left called] at run
    cases answered : answer mem inv with
    | none =>
      rw [answered] at run
      cases run
    | some left =>
      rw [answered] at run
      cases run
      have same := only mem inv mem' answered
      -- an account of the called program is not one of the caller
      have foreign : ∀ info, memReadBytes mem info.ownerPtr 32 = pubkeyToBytes program →
          ¬ OwnedByProg pid mem info := by
        intro info mine ⟨o0, o1, o2, o3⟩
        obtain ⟨w0, w1, w2, w3⟩ := words_of_key called
        obtain ⟨m0, m1, m2, m3⟩ := words_of_key mine
        exact self ⟨w0.trans (m0.symm.trans o0), w1.trans (m1.symm.trans o1), w2.trans (m2.symm.trans o2),
          w3.trans (m3.symm.trans o3)⟩
      have data : ∀ (info : CpiAccountInfo) (x : UInt64), inSpanNat info.dataPtr info.dataLen.toNat x →
          CpiOwnerBytes info x := fun info x inside =>
        Or.inl ⟨inside.1, Nat.lt_of_lt_of_le inside.2 (by omega)⟩
      refine ⟨fun x free => same x fun info listed writes mine inside => ?_,
        fun info _ _ _ clear _ _ => ?_, fun high x low _ => same x fun info listed _ _ inside => ?_⟩
      · exact (free info listed writes).2 (foreign info mine) (data info x inside)
      · refine Nat.le_of_eq (congrArg UInt64.toNat (CpiCommitAuto.memReadU64_eq_of_8bytes fun k small => ?_))
        exact (same _ fun other listed writes mine inside =>
          clear other listed writes (foreign other mine) k small (data other _ inside)).symm
      · exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le low (Nat.le_trans (high info listed).2.1 inside.1))
  · rw [ite_eq_right called] at run
    have fails := defaultCpiHandler_other_fails other
    rw [run] at fails
    exact absurd (show (0 : UInt64) = 1 from fails) (by decide)

/-- A call that `answer` answers is accepted, if no account passed is over Solana's size limit. -/
theorem calleeModel_accepts {program : Pubkey} {answer : CalleeAnswer} (only : OnlyOwnData program answer)
    {data : List UInt8} {accounts : List (Pubkey × Bool × Bool)} {c : Chain}
    (small : ∀ a ∈ accounts, (c.acctOrEmpty a.1).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat)
    (answers : ∀ mem inv, Presents mem inv program data accounts c → ∃ mem', answer mem inv = some mem') :
    Accepts (calleeModel program answer) program data accounts c := by
  intro mem inv shown
  obtain ⟨mem', answered⟩ := answers mem inv shown
  refine ⟨mem', ?_, shown.within_limits (fun info listed _ => ?_) fun x free => ?_⟩
  · unfold calleeModel
    rw [ite_eq_left shown.program, answered]
  · have listed' := List.mem_map_of_mem (f := cpiSnapshot mem) listed
    rw [shown.infos] at listed'
    obtain ⟨a, member, is⟩ := List.mem_map.mp listed'
    have length := congrArg (fun s : CpiAccountSnapshot => s.data.length) is
    change (c.acctOrEmpty a.1).data.data.toList.length =
      (memReadBytes mem info.dataPtr info.dataLen.toNat).length at length
    rw [bytes_length, Array.length_toList] at length
    exact UInt64.le_iff_toNat_le.mpr (length ▸ small a member)
  · exact only mem inv mem' answered x fun info listed _ _ => free info listed

end LeanSVM.Verify

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.calleeModel"
