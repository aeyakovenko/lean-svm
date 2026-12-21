import LeanSVM.Verify.WireAutoCore
import LeanSVM.Verify.FrameAuto
import LeanSVM.Verify.TypedCpi
import LeanSVM.Verify.SplTokenSpecs
import LeanSVM.Verify.Hygiene

namespace LeanSVM.Verify.WireAuto

open LeanSVM TxCommitFrame FrameAuto

section SelfTests

open CpiBufAuto

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {progId : Pubkey} {n : Nat}
  {b : TxSlotBundle c metas signers ix progId n} {i j : Fin n}

private abbrev Hdr := FrameAuto.Examples.VaultHeader

private def hdrCodec : TypedStructCodec Hdr := svm_codec FrameAuto.Examples.VaultHeader

/-! `svm_dirty_sub` -/

private theorem selftest_dirty_spans (_hi : b.nonDup i = true) (_hj : b.nonDup j = true) :
    ∀ x, (inSpan (b.dataPtr i.val + 64) 8 x ∨ False) ∨ inSpan (b.dataPtr j.val) 32 x →
      dirtyData b [i, j] x := by
  svm_dirty_sub

private theorem selftest_dirty_lists {x : Ptr} : dirtyData b [j] x → dirtyData b [i, j] x := by
  svm_dirty_sub

private theorem selftest_dirty_incl : ∀ l ∈ [j, i], l ∈ [i, j] := by
  svm_dirty_sub

/-! `svm_wire_commit` -/

/-- A stack-only phase, a field write in slot `i`, then a phase dirtying `[j]`, widened to
    `[i, j]` with `MemStackOr.chain_dirty` and committed in one call. -/
private theorem selftest_multi_phase {s₀ s₁ s₂ s₃ : SvmState} (hPre : s₀.mem = b.sPre.mem)
    (hw : ∀ l ∈ [i, j], WritableSlot b l) (hCover : CommitCoverage b [i, j])
    (hDirtyLive : ∀ l ∈ [i, j], (b.acct l).lamports ≠ 0)
    (hLive : ∀ key, metaIsWritable metas key = true → ∀ a, c.accts key = some a → a.lamports ≠ 0)
    (h₁ : MemStackOr s₀ s₁ (fun _ => False))
    (h₂ : MemStackOr s₁ s₂ (inSpan (b.dataPtr i.val + 64) 8))
    (h₃ : MemStackOr s₂ s₃ (dirtyData b [j])) :
    MultiSlotPost b [i, j] s₃ [] := by
  have h₁₂ : MemStackOr s₀ s₂ (dirtyData b [i, j]) :=
    h₁.chain_dirty h₂ (by svm_dirty_sub) (by svm_dirty_sub)
  svm_wire_commit

private theorem selftest_typed {s₀ s₁ : SvmState} (hPre : s₀.mem = b.sPre.mem)
    (hw : WritableSlot b i) (hCover : CommitCoverage b [i])
    (hDirtyLive : ∀ l ∈ [i], (b.acct l).lamports ≠ 0)
    (hLive : ∀ key, metaIsWritable metas key = true → ∀ a, c.accts key = some a → a.lamports ≠ 0)
    (hFit : hdrCodec.size.toNat ≤ (b.acct i).data.size) {v : Hdr}
    (hv : hdrCodec.read s₁ (b.dataPtr i.val) = v)
    (h₁ : MemStackOr s₀ s₁ (inSpan (b.dataPtr i.val + 40) 8)) :
    hdrCodec.readBytes (postAcct b s₁ i).data = v ∧
      (postAcct b s₁ i).owner = (b.acct i).owner := by
  have h : MultiSlotPost b [i] s₁ [⟨i, _, hdrCodec, v, hFit, hv⟩] := by svm_wire_commit
  exact ⟨h.typed _ (List.mem_singleton_self _), h.owner i (List.mem_singleton_self _)⟩

private theorem selftest_lift {s₀ s₁ s₂ : SvmState} (hPre : s₀.mem = b.sPre.mem)
    (hw : ∀ l ∈ [i, j], WritableSlot b l) (hCover : CommitCoverage b [i, j])
    (hDirtyLive : ∀ l ∈ [i, j], (b.acct l).lamports ≠ 0)
    (hLive : ∀ key, metaIsWritable metas key = true → ∀ a, c.accts key = some a → a.lamports ≠ 0)
    (h₁ : MemStackOr s₀ s₁ (dirtyData b [j]))
    (h₂ : MemStackOr s₁ s₂ (fun x => inSpan (b.dataPtr i.val) 16 x ∨ x.toNat < 64)) :
    CleanAccounts b [i, j] s₂ ∧ ∀ l ∈ [i, j], SlotReadback b s₂ l := by
  svm_wire_commit

private theorem selftest_open {s₀ s₁ : SvmState} (hPre : s₀.mem = b.sPre.mem)
    (hw : ∀ l ∈ [i], WritableSlot b l)
    (hDirtyLive : ∀ l ∈ [i], (b.acct l).lamports ≠ 0)
    (hLive : ∀ key, metaIsWritable metas key = true → ∀ a, c.accts key = some a → a.lamports ≠ 0)
    (h₁ : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → s₁.mem x = s₀.mem x) : CleanView b [i] s₁ := by
  svm_wire_commit

private theorem selftest_present {s₁ : SvmState} (hw : WritableSlot b i)
    (hP : ∀ m ∈ metas, c.accts m.key ≠ none)
    (hDirtyLive : ∀ l ∈ [i], (b.acct l).lamports ≠ 0)
    (hLive : ∀ key, metaIsWritable metas key = true → ∀ a, c.accts key = some a → a.lamports ≠ 0)
    (h₁ : MemStackOr b.sPre s₁ (inSpan (b.dataPtr i.val + 8) 8)) : DataFrame b [i] s₁ := by
  svm_wire_commit

/-! `svm_acc_read` -/

private theorem selftest_cpi_buf {s₀ s₁ s₂ : SvmState} {acc buf : Ptr}
    (hAcc : inAccMem acc 88) (hBuf : buf.toNat + 56 ≤ STACK_MEM_HI.toNat)
    (h₁ : MemStackOr s₀ s₁ (inSpan buf 56))
    (h₂ : MemStackOr s₁ s₂ (inSpan (acc + ABI.accLamportsOffset) 8)) :
    accKey s₂ acc = accKey s₀ acc ∧
    s₂.readU64 (acc + ABI.accDataLenOffset) = s₀.readU64 (acc + ABI.accDataLenOffset) ∧
    s₀.readU8 (acc + ABI.accIsSignerOffset) = s₂.readU8 (acc + ABI.accIsSignerOffset) := by
  refine ⟨?_, ?_, ?_⟩ <;> svm_acc_read

private theorem selftest_slots {s s' : SvmState} (_hi : b.nonDup i = true)
    (_hj : b.nonDup j = true) (_hne : j ≠ i)
    (h : MemStackOr s s' (fun x =>
      dirtyData b [i] x ∨ inSpan (b.slotPtr i.val + ABI.accLamportsOffset) 8 x)) :
    accOwner s' (b.slotPtr j.val) = accOwner s (b.slotPtr j.val) ∧
    splBalance s' (b.slotPtr j.val) = splBalance s (b.slotPtr j.val) := by
  constructor <;> svm_acc_read

/-- Separation from an enclosing account-level `spansDisjoint` fact, as in handler layouts. -/
private theorem selftest_enclosing {s s' : SvmState} {a₀ a₁ : Ptr} (_h₀ : inAccMem a₀ 253)
    (_h₁ : inAccMem a₁ 253) (_hd : spansDisjoint a₀ 253 a₁ 253)
    (_h : MemStackOr s s' (inSpan (a₁ + ABI.accLamportsOffset) 8)) :
    s'.readU64 (AccountView.dataPtr a₀ + 64) = s.readU64 (AccountView.dataPtr a₀ + 64) ∧
    readPubkey s' (AccountView.ownerPtr a₀) = readPubkey s (AccountView.ownerPtr a₀) := by
  constructor <;> svm_acc_read

private theorem selftest_hdr {s s₁ s₂ : SvmState} {acc : Ptr} (_hAcc : inAccMem acc 88)
    (_h₁ : MemStackOr s s₁ (fun _ => False))
    (_h₂ : memEqOutside s₂.mem s₁.mem (fun x => x.toNat < STACK_MEM_HI.toNat)) :
    HdrEq s s₂ acc := by
  svm_acc_read

private theorem selftest_struct {s s' : SvmState} {base : Ptr} (_hv : inAccMem base 128)
    (_h : MemStackOr s s' (fun x => inSpan (base + 72) 8 x ∨ inSpan (base + 100) 4 x)) :
    Examples.VaultHeader.read s' base = Examples.VaultHeader.read s base ∧
      hdrCodec.read s base = hdrCodec.read s' base := by
  constructor <;> svm_acc_read

/-! Term-mode `CpiBufAuto` -/

private theorem selftest_account_info {s s₁ s₂ : SvmState} {info a₀ a₁ : Ptr} {u : Unit}
    (hStk : info.toNat + 56 ≤ STACK_MEM_HI.toNat) (h₀ : inAccMem a₀ 88) (h₁ : inAccMem a₁ 88)
    (hok : CPI.writeAccountInfo info a₀ s = .ok u s₁)
    (d : spansDisjoint (a₀ + ABI.accDataLenOffset) 8 (a₁ + ABI.accLamportsOffset) 8)
    (hw : MemStackOr s₁ s₂ (inSpan (a₁ + ABI.accLamportsOffset) 8)) :
    (∀ a ∈ [a₀, a₁], HdrEq s s₁ a) ∧
      s₂.readU64 (a₀ + ABI.accDataLenOffset) = s.readU64 (a₀ + ABI.accDataLenOffset) := by
  have hS := writeAccountInfo_stackOnly hStk hok
  refine ⟨stackOnly_preserves_hdrs hS (by simp [h₀, h₁]), ?_⟩
  rw [readU64_outside_writes hw (inAccMem_hdr_dataLen h₀) (Avoids.span d),
    stackOnly_preserves_readU64 hS (inAccMem_hdr_dataLen h₀)]

end SelfTests

end LeanSVM.Verify.WireAuto

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.WireAuto."
