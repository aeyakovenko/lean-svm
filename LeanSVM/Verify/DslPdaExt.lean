import LeanSVM.Verify.DslPdaGate
import LeanSVM.Verify.DslLifecycle
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslPdaExt

A PDA check in front of any `SolanaM` handler (`aeyakovenko/lean-svm#137`). It takes a `PdaGate`, so it accepts
every kind of check: use `PdaCheck`, the one canonical address of the seeds. The handler is a function of the checked
bump, for signing or storing.
`runWithPda` is the check and then the handler, `entryWithPda` also parses the accounts. An author declares
`Handler.entryPda` (`SignedHandlerForm`), which is made of these.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslPdaExt

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward TxCommitFrame
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslPdaQuery
open LeanSVM.Verify.DslLifecycle

theorem wordStores_eq_local (p : Ptr) (fs : Contract.Words) (tail : SolanaM Unit) (w : SvmState) :
    wordStores p fs tail w = tail (Contract.writeWords p w fs) := by
  induction fs generalizing w with
  | nil => rfl
  | cons f rest ih => exact ih (w.writeU64 (p + f.1) f.2)

/-! ### 1. Generic `runWithPda` Prefix Combinator -/

/-- Generic PDA-prefix combinator: verifies `chk` BEFORE executing ANY continuation `body`,
    which gets the bump of the checked address. -/
@[inline] def runWithPda {ι α : Type} (chk : PdaGate ι)
    (body : UInt8 → Query.Cursor ι → SolanaM α) (p : Query.Cursor ι) : SolanaM α := do
  let bump ← chk.run p
  body bump p

/-- Backward extraction: if `runWithPda chk body p s = .ok a post`, then the PDA matched AND
    `body (chk.bump x) p` succeeded from the state `s1` after the check, which left the accounts unchanged. -/
theorem runWithPda_ok_elim {ι α : Type} {l : Nat} (chk : PdaGate ι)
    (body : UInt8 → Query.Cursor ι → SolanaM α) {x : Query.Inputs ι} {p : Query.Cursor ι} {s post : SvmState} {a : α}
    (hDec : Query.Decodes l x p s) (hBnd : chk.bounded x)
    (hRoom : STACK_MEM_LO.toNat + 144 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAlign : s.stackSp.toNat % 8 = 0) (hPtrs : chk.ptrsAbove p s.stackSp)
    (hOk : runWithPda chk body p s = .ok a post) :
    chk.matchesPda x = true ∧
    ∃ s1 : SvmState, chk.run p s = .ok (chk.bump x) s1 ∧ body (chk.bump x) p s1 = .ok a post ∧
      MemStackOr s s1 (fun _ => False) ∧ SameMeta s s1 ∧ s1.stackSp = s.stackSp - 144 := by
  obtain ⟨s1, hRun, hFrame, hMeta, hSp, _⟩ := chk.exec hDec hBnd hRoom hAlign hPtrs
  unfold runWithPda at hOk
  simp only [Bind.bind, SolanaM.bind, hRun] at hOk
  cases hM : chk.matchesPda x with
  | false =>
    rw [hM] at hOk
    cases hOk
  | true =>
    rw [hM] at hOk hRun
    exact ⟨rfl, s1, hRun, hOk, hFrame, hMeta, hSp⟩

/-- Out-of-bounds rejection for `runWithPda`: if any ix/field seed, bump, or key is out of bounds,
    `runWithPda` rejects immediately with `chk.err` at the unchanged state `s` (before `body`). -/
theorem runWithPda_oob_rejects {ι α : Type} {l : Nat} (chk : PdaGate ι)
    (body : UInt8 → Query.Cursor ι → SolanaM α) {x : Query.Inputs ι} {p : Query.Cursor ι} {s : SvmState}
    (hDec : Query.Decodes l x p s) (hOob : ¬ chk.bounded x) :
    runWithPda chk body p s = .err chk.err s := by
  unfold runWithPda
  simp only [Bind.bind, SolanaM.bind, chk.oob_rejects hDec hOob]

/-- Parse the first `n` accounts, run the check, then the handler with the bump of the checked address. -/
@[inline] def entryWithPda (n : Nat) (chk : PdaGate (Fin n)) (body : UInt8 → Query.Cursor (Fin n) → SolanaM Unit)
    (input : Ptr) (dupErr : UInt64 := Err.invalidAccountData) : SolanaM Unit := do
  let cur ← parsePrefixStrict n input dupErr
  runWithPda chk body cur

/-- The first `n` accounts are different slots of the transaction. -/
theorem prefixIndex_injective {ms : List TxAccMeta} {n : Nat} {hLen : n ≤ ms.length} {i j : Fin n}
    (h : prefixIndex n hLen i = prefixIndex n hLen j) : i = j :=
  Fin.ext (congrArg (fun k : Fin ms.length => k.val) h)

/-- On a serialized transaction, `entryWithPda` is the check and the handler on its account slots. `s` may have any
    CPI handler and any stack pointer. -/
theorem entryWithPda_route_mem {n : Nat} {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} (chk : PdaGate (Fin n)) (body : UInt8 → Query.Cursor (Fin n) → SolanaM Unit) (dupErr : UInt64)
    (b : TxSlotBundle c ms sg ix pid ms.length) (hLen : n ≤ ms.length)
    (hNd : ∀ j : Fin n, b.nonDup (prefixIndex n hLen j) = true) {s : SvmState} (hMem : s.mem = b.sPre.mem) :
    entryWithPda n chk body ACC_MEM_LO dupErr s =
      runWithPda chk body (Query.slotCursor b (prefixIndex n hLen)) s := by
  unfold entryWithPda
  rw [CheckedDispatch.bind_ok (parsePrefixStrict_valid_mem n dupErr b hLen hNd hMem)]

end LeanSVM.Verify.DslPdaExt

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslPdaExt."
