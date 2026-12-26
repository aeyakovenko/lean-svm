import LeanSVM
import LeanSVM.Compiler.CpiPriv
import LeanSVM.Compiler.CpiSafe
import LeanSVM.Verify.CpiSafeAttr

/-!
# A program that calls another one, for `lean-svm certify --kernel-proof` (`lean-svm#173`)

`callEntry` calls the program that the first account names. `leakEntry` also passes four bytes of its own stack
frame as the data of the call, which the certificate must refuse.
-/
set_option autoImplicit false

namespace LeanSVM.Svm.CertCpiProg

open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.CpiClear LeanSVM.Compiler.CpiSafe
open LeanSVM.Compiler.CpiContract LeanSVM.Compiler.ExecutionContract LeanSVM.Compiler.LowerStackCell
open LeanSVM.Compiler.LowerObservation

/-- One unsigned call of the program that the first account names, with no accounts and no data. -/
def callEntry (input : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 56
  CPI.writeInstruction buf (AccountView.keyPtr (input + 8)) (buf + 40) 0 input 0
  let rc ← sysInvokeSignedC buf (buf + 40) 0 0 0
  SolanaM.require (rc == 0) rc

/-- `callEntry`, but the data of the call is four bytes of the program's own frame. -/
def leakEntry (input : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 56
  CPI.writeInstruction buf (AccountView.keyPtr (input + 8)) (buf + 40) 0 (buf + 48) 4
  let rc ← sysInvokeSignedC buf (buf + 40) 0 0 0
  SolanaM.require (rc == 0) rc

/-- The state at the call: `callEntry` has made its frame and written the instruction. -/
private def stored (t : SvmState) : SvmState :=
  ((((t.writeU64 (stackCell - 56) (AccountView.keyPtr (ACC_MEM_LO + 8))).writeU64
    (stackCell - 56 + 8) (stackCell - 56 + 40)).writeU64 (stackCell - 56 + 16) 0).writeU64
    (stackCell - 56 + 24) ACC_MEM_LO).writeU64 (stackCell - 56 + 32) 0

private def written (u : SvmState) : SvmState := stored { u with stackSp := stackCell - 56 }

-- One level at a time: the kernel and `isDefEq` take exponential time on the whole word.
private theorem under8 (u : SvmState) (g : VerifyCpiHandler) (a : UInt64) (v : UInt8) :
    ({ u with cpiHandler := g } : SvmState).writeU8 a v = { u.writeU8 a v with cpiHandler := g } := rfl

private theorem under16 (u : SvmState) (g : VerifyCpiHandler) (a : UInt64) (v : UInt16) :
    ({ u with cpiHandler := g } : SvmState).writeU16 a v = { u.writeU16 a v with cpiHandler := g } := by
  simp only [SvmState.writeU16, under8]

private theorem under32 (u : SvmState) (g : VerifyCpiHandler) (a : UInt64) (v : UInt32) :
    ({ u with cpiHandler := g } : SvmState).writeU32 a v = { u.writeU32 a v with cpiHandler := g } := by
  simp only [SvmState.writeU32, under16]

private theorem under (u : SvmState) (g : VerifyCpiHandler) (a v : UInt64) :
    ({ u with cpiHandler := g } : SvmState).writeU64 a v = { u.writeU64 a v with cpiHandler := g } := by
  simp only [SvmState.writeU64, under32]

private theorem body {u : SvmState} (sp : u.stackSp = stackCell) :
    callEntry ACC_MEM_LO u =
      match sysInvokeSignedC (stackCell - 56) (stackCell - 56 + 40) 0 0 0 (written u) with
      | .ok rc w => SolanaM.require (rc == 0) rc w
      | .err c w => .err c w := by
  unfold callEntry CPI.writeInstruction stackAlloc storeU64 written stored
  simp only [bind, SolanaM.bind, rawStackAlloc, rawStoreU64, sp,
    show (56 + 7 : UInt64) &&& 18446744073709551608 = 56 from by decide, UInt64.add_zero]
  generalize sysInvokeSignedC (stackCell - 56) (stackCell - 56 + 40) 0 0 0 _ = r
  cases r <;> rfl

/-- The call that is left of `callEntry` once its stores are done, under a handler that sees it. -/
private theorem call_same [GuardCode] (h : VerifyCpiHandler) (t : SvmState) (orig : t.cpiHandler = h)
    (clear : Seen cpiPriv t.mem (LowerSyscallFraming.invocation t.mem t.toMeta
      (stackCell - 56, stackCell - 56 + 40, 0, 0, 0))) :
    (match sysInvokeSignedC (stackCell - 56) (stackCell - 56 + 40) 0 0 0
        { t with cpiHandler := guardHandler (Seen cpiPriv) h } with
      | .ok rc u => SolanaM.require (rc == 0) rc u
      | .err c u => .err c u) =
    setHandler (guardHandler (Seen cpiPriv) h)
      (match sysInvokeSignedC (stackCell - 56) (stackCell - 56 + 40) 0 0 0 t with
      | .ok rc u => SolanaM.require (rc == 0) rc u
      | .err c u => .err c u) := by
  rw [invoke_same (g := guardHandler (Seen cpiPriv) h) (s := t) _ _ _ _ _ (by
    unfold guardHandler
    rw [ite_eq_left clear, orig])]
  cases sysInvokeSignedC (stackCell - 56) (stackCell - 56 + 40) 0 0 0 t with
  | err c u => rfl
  | ok rc u =>
    simp only [setHandler, SolanaM.require]
    split <;> rfl

/-- The call of `callEntry` shows its handler nothing of the program's own memory. -/
private theorem seen {x : Input} {s t : SvmState} (contract : RuntimeInputContract x s)
    (is : written s = t) :
    Seen cpiPriv t.mem (LowerSyscallFraming.invocation t.mem t.toMeta
      (stackCell - 56, stackCell - 56 + 40, 0, 0, 0)) := by
  have read : ∀ (u : SvmState) (w r v : UInt64), w.toNat + 8 ≤ 2 ^ 64 → r.toNat + 8 ≤ 2 ^ 64 →
      (r.toNat + 8 ≤ w.toNat ∨ w.toNat + 8 ≤ r.toNat) → (u.writeU64 w v).readU64 r = u.readU64 r :=
    fun u w r v a b c => MemBytes.readU64_writeU64_disj u w r v a b c
  have key : memReadU64 t.mem (stackCell - 56) = AccountView.keyPtr (ACC_MEM_LO + 8) := by
    change t.readU64 (stackCell - 56) = _
    subst is; unfold written stored
    iterate 4 rw [read _ _ _ _ (by decide) (by decide) (by decide)]
    exact MemBytes.readU64_writeU64_self _ _ _
  have metasLen : memReadU64 t.mem (stackCell - 56 + 16) = 0 := by
    change t.readU64 (stackCell - 56 + 16) = _
    subst is; unfold written stored
    iterate 2 rw [read _ _ _ _ (by decide) (by decide) (by decide)]
    exact MemBytes.readU64_writeU64_self _ _ _
  have dataLen : memReadU64 t.mem (stackCell - 56 + 32) = 0 := by
    change t.readU64 (stackCell - 56 + 32) = _
    subst is; unfold written stored
    exact MemBytes.readU64_writeU64_self _ _ _
  have slots : t.callerSlots = s.callerSlots := by subst is; unfold written stored; rfl
  have outside : ∀ (p : UInt64), ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 32 ≤ 2 ^ 64 →
      RuntimeCpiPrivacy.SpanVis cpiPriv p 32 := by
    intro p high fits off lt private_
    have below := cpiPriv_below_acc _ private_
    have : (p + UInt64.ofNat off).toNat = p.toNat + off := by
      rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (a := off) (by omega),
        Nat.mod_eq_of_lt (by omega)]
    omega
  have empty : ∀ (p : UInt64) (n : Nat), n = 0 → RuntimeCpiPrivacy.SpanVis cpiPriv p n :=
    fun p n none off lt => by omega
  obtain ⟨specs, ixLen, valid, records⟩ := contract.callerSlotsValid
  have recorded : s.callerSlots = callerSlotsOfSpecs x.ptr specs :=
    (congrArg (fun h => h.callerSlots) contract.inputRep.2.symm).trans records
  unfold LowerSyscallFraming.invocation decodeCpiInvocation
  dsimp only
  refine
    { program := ?_, data := empty _ _ ?_, metas := empty _ _ ?_, metaKeys := ?_, infos := ?_,
      recorded := ?_, slots := ?_, apart := ?_ }
  · dsimp only
    rw [key]
    exact outside _ (by decide) (by decide)
  · dsimp only
    rw [dataLen]
    rfl
  · dsimp only
    rw [metasLen]
    rfl
  · dsimp only
    rw [metasLen]
    intro k member
    cases member
  · intro i member
    cases member
  · intro i member
    cases member
  · change ∀ cs ∈ t.callerSlots, _
    rw [slots, recorded]
    rw [contract.ptrEq]
    exact slot_of_valid (contract.ptrEq ▸ valid)
  · change Apart t.callerSlots
    rw [slots, recorded]
    rw [contract.ptrEq]
    exact apart_of_valid (contract.ptrEq ▸ valid)

@[calls_clear_lemma]
theorem callEntry_runsSame : RunsSameGuarded (fun _ => Seen cpiPriv) callEntry := by
  intro x s contract stack _
  have sp : s.stackSp = stackCell :=
    (congrArg (fun h => h.stackSp) contract.inputRep.2.symm).trans
      (stackStart_of contract.inputRep.2 contract.modelStackStart)
  have storedGuard : ∀ (t : SvmState) (g : VerifyCpiHandler),
      stored { t with cpiHandler := g } = { stored t with cpiHandler := g } := fun t g => by
    simp only [stored, under]
  have guarded : written { s with cpiHandler := guardHandler (Seen cpiPriv) s.cpiHandler } =
      { written s with cpiHandler := guardHandler (Seen cpiPriv) s.cpiHandler } :=
    storedGuard { s with stackSp := stackCell - 56 } _
  rw [body (u := s) sp, body (u := { s with cpiHandler := guardHandler (Seen cpiPriv) s.cpiHandler }) sp, guarded]
  exact call_same s.cpiHandler (written s) rfl (seen contract rfl)

end LeanSVM.Svm.CertCpiProg
