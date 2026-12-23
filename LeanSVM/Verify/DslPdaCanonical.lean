import LeanSVM.Verify.DslPdaFind
import LeanSVM.Verify.DslPdaGate
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslPdaCanonical

`PdaCheck`: the account is at THE address of its seeds (`lean-svm#137`). Use this check for every record that must
be unique, such as one vote record for each proposal and voter:

```
def voteRecord : PdaCheck Role where
  tag     := TAG_GOV_VOTE
  seed1   := .account .proposal
  seed2   := .account .voter
  account := .voteRecord
```

There is no bump in the description. The program searches for the canonical address
(`sol_try_find_program_address`: the first valid bump from 255 down) and requires the account key to equal it.
`PdaCheck.run` returns the canonical bump, for signing or storing: search once and reuse the bump.

This is the default. The syscall charges 1500 compute units for the first bump and 1500 more after each bump that
fails: `1500 * (256 - bump)` if it finds `bump`, and 384000 if it finds nothing. About half of all bumps are valid, so
the charge is about 3000 on average. The syscall of a stored bump (`PdaCheck.storedBump`) charges 1500, so it saves
only the failed tries, and it proves less: a valid address, not the one address. Use it only in a hot path.

The check says where the account is, not who owns it: require the owner in the `AccountSpec` of the handler. Seeds
that come from account data (`PdaSeedItem.u64Field`) are read when the check runs. They describe the record only as
long as the handler does not change them.
- `PdaCheck.run_exec`, `ok_iff`, `err_iff`, `ok_frame`, `oob_rejects`: success iff the key is the canonical address.
- `PdaCheck.unique`, `run_unique`: two accounts that pass for the same seeds and program have the same key.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslPdaExt

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward TxCommitFrame
open LeanSVM.Verify.DslPdaQuery

/-- `account` must be at the canonical address of the seeds. There is no bump to choose, so at most one account
    passes for the same seeds (`PdaCheck.unique`). This is the check for a record that must be unique. -/
structure PdaCheck (ι : Type) extends PdaSeeds ι where
  account : ι
  err     : UInt64 := Err.invalidSeeds

namespace PdaCheck
variable {ι : Type}

/-- Require `account` at the canonical address and return the canonical bump. -/
@[inline] def run (chk : PdaCheck ι) (p : Query.Cursor ι) : SolanaM UInt8 := do
  chk.toPdaSeeds.requireFits p chk.err
  let buf ← chk.toPdaSeeds.findUnchecked p chk.err
  let eq ← pubkeyEq (buf + 80) (AccountView.keyPtr (p.slot chk.account))
  SolanaM.require eq chk.err
  loadU8 buf 116

/-- The account key is the canonical address. -/
def matchesPda (chk : PdaCheck ι) (x : Query.Inputs ι) : Bool :=
  (chk.canonical x).any fun found => found.1 == pubkeyToBytes (x.key chk.account)

/-- The canonical bump of the seeds (`0` if the search found none, but then the check rejects). -/
def bump (chk : PdaCheck ι) (x : Query.Inputs ι) : UInt8 :=
  ((chk.canonical x).map Prod.snd).getD 0

def bounded (chk : PdaCheck ι) (x : Query.Inputs ι) : Prop := chk.toPdaSeeds.fits x

def ptrsAbove (chk : PdaCheck ι) (p : Query.Cursor ι) (sp : UInt64) : Prop :=
  chk.toPdaSeeds.ptrsAbove p sp ∧ sp.toNat ≤ (AccountView.keyPtr (p.slot chk.account)).toNat ∧
    (AccountView.keyPtr (p.slot chk.account)).toNat + 32 ≤ 2 ^ 64

private theorem any_iff (found : Option (List UInt8 × UInt8)) (address : List UInt8) :
    (found.any fun r => r.1 == address) = true ↔ found = some (address, (found.map Prod.snd).getD 0) := by
  cases found with
  | none => simp
  | some r => simp [Prod.ext_iff]

theorem matchesPda_iff (chk : PdaCheck ι) (x : Query.Inputs ι) :
    chk.matchesPda x = true ↔ chk.canonical x = some (pubkeyToBytes (x.key chk.account), chk.bump x) :=
  any_iff (chk.canonical x) (pubkeyToBytes (x.key chk.account))

/-- **Uniqueness.** Two accounts that pass for the same seed bytes and the same program have the same key. The two
    inputs are independent: they can belong to different transactions, and to different checks. -/
theorem unique {κ : Type} (chk₁ : PdaCheck ι) (chk₂ : PdaCheck κ) {x₁ : Query.Inputs ι} {x₂ : Query.Inputs κ}
    (hSeeds : chk₁.flatBytes x₁ = chk₂.flatBytes x₂) (hProg : chk₁.prog.get x₁ = chk₂.prog.get x₂)
    (h₁ : chk₁.matchesPda x₁ = true) (h₂ : chk₂.matchesPda x₂ = true) :
    x₁.key chk₁.account = x₂.key chk₂.account := by
  rw [matchesPda_iff] at h₁ h₂
  unfold PdaSeeds.canonical at h₁ h₂
  rw [hSeeds, hProg, h₂] at h₁
  exact (pubkeyToBytes_injective (congrArg Prod.fst (Option.some.inj h₁))).symm

/-- Exact execution: the check accepts and returns the canonical bump, or rejects with `err`. Either way it changes
    no memory outside its own stack buffer, the 144 bytes below the old stack pointer. -/
theorem run_exec {l : Nat} (chk : PdaCheck ι) {x : Query.Inputs ι} {p : Query.Cursor ι} {s : SvmState}
    (hDec : Query.Decodes l x p s) (hBnd : chk.bounded x)
    (hRoom : STACK_MEM_LO.toNat + 144 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAlign : s.stackSp.toNat % 8 = 0) (hPtrs : chk.ptrsAbove p s.stackSp) :
    ∃ s' : SvmState, chk.run p s = (if chk.matchesPda x then .ok (chk.bump x) s' else .err chk.err s') ∧
      MemStackOr s s' (fun _ => False) ∧ SameMeta s s' ∧ s'.stackSp = s.stackSp - 144 ∧
      ∀ a : Ptr, a.toNat < s.stackSp.toNat - 144 ∨ s.stackSp.toNat ≤ a.toNat → s'.mem a = s.mem a := by
  obtain ⟨t, hMeta, hSp, hOut, hNone, hSome⟩ :=
    chk.toPdaSeeds.findUnchecked_exec chk.err hDec hBnd hRoom hAlign hPtrs.1
  refine ⟨t, ?_, fun a hNot => hOut a (Or.inr (Nat.le_trans hRoom.2 (Nat.le_of_not_lt fun hLt =>
    hNot (Or.inl hLt)))), hMeta, hSp, hOut⟩
  unfold run matchesPda bump
  simp only [Bind.bind, SolanaM.bind, (chk.toPdaSeeds.requireFits_eq hDec chk.err).1 hBnd]
  generalize hF : chk.canonical x = found
  cases found with
  | none =>
    simp only [hNone hF]
    rfl
  | some r =>
    obtain ⟨address, b⟩ := r
    obtain ⟨hRun, hAddr, hBump⟩ := hSome address b hF
    have hKey : readPubkey t (AccountView.keyPtr (p.slot chk.account)) = x.key chk.account := by
      rw [readPubkey_congr hPtrs.2.2 fun a ha _ => hOut a (Or.inr (Nat.le_trans hPtrs.2.1 ha))]
      exact hDec.key (.account chk.account) trivial
    have hAddr' : pubkeyToBytes (readPubkey t (s.stackSp - 144 + 80)) = address := by
      rw [← memReadBytes_32_eq_pubkeyToBytes, ← SvmState.readBytes_eq_memReadBytes, hAddr]
    have hEq : pubkeyEq (s.stackSp - 144 + 80) (AccountView.keyPtr (p.slot chk.account)) t =
        .ok (address == pubkeyToBytes (x.key chk.account)) t := by
      refine (pubkeyEq_ok_iff ..).mpr ⟨?_, rfl⟩
      rw [hKey, Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq, ← hAddr']
      exact ⟨fun h => pubkeyToBytes_injective h, fun h => congrArg pubkeyToBytes h⟩
    have hLoad : loadU8 (s.stackSp - 144) 116 t = .ok b t := by
      simp only [loadU8, rawLoadU8, hBump]
    simp only [hRun, hEq, Option.any_some, Option.map_some, Option.getD_some]
    cases (address == pubkeyToBytes (x.key chk.account)) with
    | false => rfl
    | true => exact hLoad

/-- The check accepts iff the account key is the canonical address. It then returns the canonical bump. -/
theorem ok_iff {l : Nat} (chk : PdaCheck ι) {x : Query.Inputs ι} {p : Query.Cursor ι} {s : SvmState} {b : UInt8}
    (hDec : Query.Decodes l x p s) (hBnd : chk.bounded x)
    (hRoom : STACK_MEM_LO.toNat + 144 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAlign : s.stackSp.toNat % 8 = 0) (hPtrs : chk.ptrsAbove p s.stackSp) :
    (∃ s', chk.run p s = .ok b s') ↔ chk.canonical x = some (pubkeyToBytes (x.key chk.account), b) := by
  obtain ⟨s', hRun, _⟩ := chk.run_exec hDec hBnd hRoom hAlign hPtrs
  have hIff := chk.matchesPda_iff x
  have hBump : ∀ a, chk.canonical x = some (a, b) → chk.bump x = b := fun a h => by
    unfold bump
    rw [h]
    rfl
  rw [hRun]
  cases hM : chk.matchesPda x with
  | false =>
    rw [hM] at hIff
    refine ⟨fun h => ?_, fun h => absurd (hIff.mpr ?_) Bool.false_ne_true⟩
    · obtain ⟨_, h⟩ := h
      cases h
    · rw [h, hBump _ h]
  | true =>
    rw [hM] at hIff
    have hFound := hIff.mp rfl
    refine ⟨fun h => ?_, fun h => ⟨s', ?_⟩⟩
    · obtain ⟨_, h⟩ := h
      rw [hFound, (SvmStep.ok.inj h).1]
    · rw [hBump _ h]
      rfl

/-- The check rejects with `err` iff the account key is not the canonical address. -/
theorem err_iff {l : Nat} (chk : PdaCheck ι) {x : Query.Inputs ι} {p : Query.Cursor ι} {s : SvmState}
    (hDec : Query.Decodes l x p s) (hBnd : chk.bounded x)
    (hRoom : STACK_MEM_LO.toNat + 144 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAlign : s.stackSp.toNat % 8 = 0) (hPtrs : chk.ptrsAbove p s.stackSp) :
    (∃ s', chk.run p s = .err chk.err s') ↔ chk.matchesPda x = false := by
  obtain ⟨s', hRun, _⟩ := chk.run_exec hDec hBnd hRoom hAlign hPtrs
  rw [hRun]
  cases chk.matchesPda x with
  | false => simp
  | true => simp

theorem ok_frame {l : Nat} (chk : PdaCheck ι) {x : Query.Inputs ι} {p : Query.Cursor ι} {s s' : SvmState} {b : UInt8}
    (hDec : Query.Decodes l x p s) (hBnd : chk.bounded x)
    (hRoom : STACK_MEM_LO.toNat + 144 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAlign : s.stackSp.toNat % 8 = 0) (hPtrs : chk.ptrsAbove p s.stackSp) (hOk : chk.run p s = .ok b s') :
    chk.matchesPda x = true ∧ b = chk.bump x ∧ MemStackOr s s' (fun _ => False) ∧ SameMeta s s' ∧
      s'.stackSp = s.stackSp - 144 := by
  obtain ⟨t, hRun, hFrame, hMeta, hSp, _⟩ := chk.run_exec hDec hBnd hRoom hAlign hPtrs
  rw [hRun] at hOk
  cases hM : chk.matchesPda x with
  | false =>
    rw [hM] at hOk
    cases hOk
  | true =>
    rw [hM] at hOk
    obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj hOk
    exact ⟨rfl, rfl, hFrame, hMeta, hSp⟩

/-- `unique` for two executions: if both checks succeed, both accounts have the same key. -/
theorem run_unique {κ : Type} {l₁ l₂ : Nat} (chk₁ : PdaCheck ι) (chk₂ : PdaCheck κ)
    {x₁ : Query.Inputs ι} {x₂ : Query.Inputs κ} {p₁ : Query.Cursor ι} {p₂ : Query.Cursor κ}
    {s₁ s₁' s₂ s₂' : SvmState} {b₁ b₂ : UInt8}
    (hSeeds : chk₁.flatBytes x₁ = chk₂.flatBytes x₂) (hProg : chk₁.prog.get x₁ = chk₂.prog.get x₂)
    (hDec₁ : Query.Decodes l₁ x₁ p₁ s₁) (hBnd₁ : chk₁.bounded x₁)
    (hRoom₁ : STACK_MEM_LO.toNat + 144 ≤ s₁.stackSp.toNat ∧ s₁.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAlign₁ : s₁.stackSp.toNat % 8 = 0) (hPtrs₁ : chk₁.ptrsAbove p₁ s₁.stackSp)
    (hDec₂ : Query.Decodes l₂ x₂ p₂ s₂) (hBnd₂ : chk₂.bounded x₂)
    (hRoom₂ : STACK_MEM_LO.toNat + 144 ≤ s₂.stackSp.toNat ∧ s₂.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAlign₂ : s₂.stackSp.toNat % 8 = 0) (hPtrs₂ : chk₂.ptrsAbove p₂ s₂.stackSp)
    (hOk₁ : chk₁.run p₁ s₁ = .ok b₁ s₁') (hOk₂ : chk₂.run p₂ s₂ = .ok b₂ s₂') :
    x₁.key chk₁.account = x₂.key chk₂.account ∧ b₁ = b₂ := by
  have h₁ := (chk₁.ok_iff hDec₁ hBnd₁ hRoom₁ hAlign₁ hPtrs₁).mp ⟨_, hOk₁⟩
  have h₂ := (chk₂.ok_iff hDec₂ hBnd₂ hRoom₂ hAlign₂ hPtrs₂).mp ⟨_, hOk₂⟩
  unfold PdaSeeds.canonical at h₁ h₂
  rw [hSeeds, hProg, h₂] at h₁
  have h := Option.some.inj h₁
  exact ⟨(pubkeyToBytes_injective (congrArg Prod.fst h)).symm, (congrArg Prod.snd h).symm⟩

/-- A seed outside its account or the instruction rejects at the unchanged state. -/
theorem oob_rejects {l : Nat} (chk : PdaCheck ι) {x : Query.Inputs ι} {p : Query.Cursor ι} {s : SvmState}
    (hDec : Query.Decodes l x p s) (hOob : ¬ chk.bounded x) : chk.run p s = .err chk.err s := by
  unfold run
  simp only [Bind.bind, SolanaM.bind, (chk.toPdaSeeds.requireFits_eq hDec chk.err).2 hOob]

private theorem sound (chk : PdaCheck ι) (x : Query.Inputs ι) (h : chk.matchesPda x = true) :
    IsProgramAddress (chk.flatBytes x) (chk.bump x) (chk.prog.get x) (x.key chk.account) := by
  have hSpec := tryFindPda_some_spec _ _ (by
    have hFound := (chk.matchesPda_iff x).mp h
    unfold PdaSeeds.canonical at hFound
    exact hFound)
  exact ⟨hSpec.2.2.1.symm, hSpec.2.2.2.2.1⟩

private theorem run_quiet (chk : PdaCheck ι) (p : Query.Cursor ι) : Quiet (chk.run p) :=
  .step (.seedsFit _ _ _) fun _ =>
  .step (.step (.writeTable _ _ _ _) fun _ => .step (.tryFind _ _ _ _ _) fun _ => .step (.require _ _) fun _ => .pure _)
    fun _ => .step (.pubkeyEq _ _) fun _ => .step (.require _ _) fun _ => .of_pure (PureM.loadU8 _ _)

/-- The canonical check as a gate, for the wrappers of `DslPdaExt`. -/
@[reducible, inline, dsl_unroll] def gate (chk : PdaCheck ι) : PdaGate ι where
  run := chk.run
  matchesPda := chk.matchesPda
  bump := chk.bump
  key := .account chk.account
  seeds := chk.toPdaSeeds
  sound := chk.sound
  err := chk.err
  bounded := chk.bounded
  ptrsAbove := chk.ptrsAbove
  exec := fun hDec hBnd hRoom hAlign hPtrs => by
    obtain ⟨s', hRun, hFrame, hMeta, hSp, hOut⟩ := chk.run_exec hDec hBnd hRoom hAlign hPtrs
    exact ⟨s', hRun, hFrame, hMeta, hSp, fun a ha => hOut a (Or.inr ha)⟩
  oob_rejects := chk.oob_rejects
  fits := fun hBnd => ⟨hBnd, trivial⟩
  quiet := chk.run_quiet
  ptrsAbove_slots := fun b index full _ hSpHi _ _ hBnd =>
    ⟨chk.toPdaSeeds.ptrsAbove_slotCursor b index full hSpHi hBnd, by
      obtain ⟨h1, h2⟩ := slotCursor_keyPtr_above b index full (.account chk.account) trivial
      exact ⟨Nat.le_trans hSpHi h1, h2⟩⟩

instance : Coe (PdaCheck ι) (PdaGate ι) := ⟨gate⟩

end PdaCheck

end LeanSVM.Verify.DslPdaExt

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslPdaExt."
