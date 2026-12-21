import LeanSVM.Verify.FrameAutoCore
import LeanSVM.Verify.TxCommitFrame
import LeanSVM.Verify.Hygiene

namespace LeanSVM.Verify.FrameAuto

open LeanSVM TxCommitFrame

section Commit

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {progId : Pubkey} {n : Nat}
  {b : TxSlotBundle c metas signers ix progId n} {dirty : List (Fin n)} {sPre sPost : SvmState}

/-- Lift a successful handler with one classic SPL Token `TransferChecked`, using the
    successful CPI and the data-only frames immediately before and after it. The transfer
    frame includes clean-account equality and the source, destination, and dirty readbacks. -/
theorem lift_spl_commit (slots : TransferSlots b) {α : Type} {handler : SolanaM α} {r : α}
    {hCpi : VerifyCpiHandler} {amount : UInt64} {decimals : UInt8}
    (hPol : CpiPolicyAgave progId hCpi) (hPre : sPre.mem = b.sPre.mem)
    (spec : ∀ final, handler sPre = .ok r final →
      ∃ mid after, CPI.tokenTransferChecked (b.slotPtr slots.token.val) (b.slotPtr slots.source.val)
        (b.slotPtr slots.mint.val) (b.slotPtr slots.destination.val)
        (b.slotPtr slots.authority.val) amount decimals mid = .ok () after ∧
      mid.cpiHandler = hCpi ∧ mid.callerSlotPrivileges = b.sPre.callerSlotPrivileges ∧
      376 ≤ mid.stackSp.toNat ∧ mid.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
      after.readU64 (b.slotPtr slots.source.val + ABI.accLamportsOffset) ≠ 0 ∧
      after.readU64 (b.slotPtr slots.destination.val + ABI.accLamportsOffset) ≠ 0 ∧
      MemStackOr sPre mid (dirtyData b dirty) ∧ MemStackOr after final (dirtyData b dirty))
    (hRun : handler sPre = .ok r sPost)
    (hw : ∀ i ∈ dirty, WritableSlot b i)
    (hCover : CommitCoverage b (slots.source :: slots.destination :: dirty))
    (hDirtyLive : ∀ i ∈ dirty, (b.acct i).lamports ≠ 0)
    (hLive : ∀ key, metaIsWritable metas key = true → ∀ a, c.accts key = some a → a.lamports ≠ 0)
    (hCleanSrc : slots.source ∉ dirty) (hCleanDst : slots.destination ∉ dirty) :
    TransferFrame b dirty sPost slots amount ∧ b.key slots.authority ∈ signers := by
  obtain ⟨mid, after, hTransfer, hHandler, hPriv, hRoom, hStack, hSrcLam, hDstLam, hPrefix, hTail⟩ :=
    spec sPost hRun
  exact splTransfer_of_memStackOr slots hPol hHandler hPriv hPre hPrefix hTail hw hCover.covers
    hDirtyLive hLive hSrcLam hDstLam hCleanSrc hCleanDst hRoom hStack hTransfer

end Commit

namespace Examples

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {progId : Pubkey} {n : Nat}
  {b : TxSlotBundle c metas signers ix progId n} {i j : Fin n}

private theorem slot_geometry_example (hi : b.nonDup i = true) (hj : b.nonDup j = true)
    (hne : i ≠ j) :
    spansDisjoint (AccountView.keyPtr (b.slotPtr i.val)) 32
      (b.dataPtr j.val + 64) 8 ∧
    spansDisjoint (b.slotPtr i.val + ABI.accLamportsOffset) 8
      (AccountView.ownerPtr (b.slotPtr j.val)) 32 := by
  constructor <;> svm_disj

private theorem outside_slot_example (hi : b.nonDup i = true) (hj : b.nonDup j = true)
    (hne : i ≠ j) {x : Ptr} (hx : inSpan (b.dataPtr i.val + 64) 8 x) :
    ¬ inSpan (b.slotPtr j.val + ABI.accDataLenOffset) 8 x := by
  svm_disj

private theorem stack_example {acc stack : Ptr} (ha : ACC_MEM_LO ≤ acc)
    (hs : stack.toNat + 376 ≤ STACK_MEM_HI.toNat) :
    spansDisjoint stack 376 acc 165 := by
  svm_disj

private theorem field_geometry_example {base off : Ptr} (hv : SpanValid base 128)
    (hlo : 40 ≤ off.toNat) (hhi : off.toNat + 32 ≤ 128) :
    spansDisjoint (base + 32) 8 (base + off) 32 := by
  svm_disj

private theorem multi_field_example {base : Ptr} {s s₁ s₂ : SvmState} {v : UInt64} {k : Pubkey}
    (hv : SpanValid base 128)
    (hBalance : storeU64 base 64 v s = .ok () s₁)
    (hOwner : storePubkeyAt base 80 k s₁ = .ok () s₂) :
    s₂.readU64 (base + 40) = s.readU64 (base + 40) ∧
    s₁.readU8 (base + 32) = s.readU8 (base + 32) := by
  have h₁ : s₁.readU64 (base + 40) = s.readU64 (base + 40) := by svm_frame
  have h₂ : s₂.readU64 (base + 40) = s₁.readU64 (base + 40) := by svm_frame
  exact ⟨h₂.trans h₁, by svm_frame⟩

private theorem union_frame_example {s s₁ s₂ : SvmState}
    (hi : b.nonDup i = true) (hj : b.nonDup j = true) (hne : i ≠ j)
    (h₁ : MemStackOr s s₁ (inSpan (b.dataPtr i.val + 64) 8))
    (h₂ : MemStackOr s₁ s₂ (inSpan (b.slotPtr i.val + ABI.accLamportsOffset) 8)) :
    readPubkey s₂ (AccountView.ownerPtr (b.slotPtr j.val)) =
      readPubkey s (AccountView.ownerPtr (b.slotPtr j.val)) := by
  have h : MemStackOr s s₂ (fun x => inSpan (b.dataPtr i.val + 64) 8 x ∨
    inSpan (b.slotPtr i.val + ABI.accLamportsOffset) 8 x) := by svm_frame
  svm_frame

private theorem dirty_commit_frame_example {s s' : SvmState} {dirty : List (Fin n)}
    (hi : b.nonDup i = true) (hClean : i ∉ dirty)
    (h : MemStackOr s s' (dirtyData b dirty)) :
    readPubkey s' (AccountView.ownerPtr (b.slotPtr i.val)) =
      readPubkey s (AccountView.ownerPtr (b.slotPtr i.val)) := by
  svm_frame

private theorem struct_frame_example {base : Ptr} {s s' : SvmState} (hv : SpanValid base 128)
    (h : MemStackOr s s' (inSpan (base + 72) 8)) :
    VaultHeader.read s' base = VaultHeader.read s base := by
  svm_frame

end Examples

#eval Hygiene.auditNamespace "LeanSVM.Verify.FrameAuto."

end LeanSVM.Verify.FrameAuto
