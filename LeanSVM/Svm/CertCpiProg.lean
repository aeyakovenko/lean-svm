import LeanSVM
import LeanSVM.Compiler.CpiPriv
import LeanSVM.Compiler.CpiSafe
import LeanSVM.Verify.CpiSafeAttr

/-!
# A program that calls another one, for `lean-svm certify --kernel-proof` (`lean-svm#173`)

`callEntry` calls the program that the first account names. `signedEntry` calls it with that account, which signs by a
signer seed. `leakEntry` is `callEntry` with four bytes of its own stack frame as the data of the call, which the
certificate must refuse.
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

/-- A call of the program that the first account names, with that account, which signs by the one seed `[255]`. The
program writes the call itself: instruction at 0, meta at 40, account info at 56, seed byte at 112, its slice at 120,
the signer's group at 136. -/
def signedEntry (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input 0
  SolanaM.require (n == 1) 1
  let acc := input + 8
  let mark ← loadU8 acc 0
  SolanaM.require (mark == 255) 1
  let len ← loadU64 acc 80
  let buf ← stackAlloc 152
  CPI.writeInstruction buf (AccountView.keyPtr acc) (buf + 40) 1 input 0
  CPI.writeMeta (buf + 40) acc 0 1
  storeU64 buf 56 (AccountView.keyPtr acc)
  storeU64 buf 64 (acc + 72)
  storeU64 buf 72 len
  storeU64 buf 80 (acc + 88)
  storeU64 buf 88 (acc + 40)
  storeU8 buf 112 255
  storeU64 buf 120 (buf + 112)
  storeU64 buf 128 1
  storeU64 buf 136 (buf + 120)
  storeU64 buf 144 1
  let rc ← sysInvokeSignedC buf (buf + 56) 1 (buf + 136) 1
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

/-- The call that is left of an entry once its stores are done, under a handler that sees it. -/
private theorem call_same [GuardCode] (h : VerifyCpiHandler) (t : SvmState) (orig : t.cpiHandler = h)
    (ix infos n seeds k : UInt64)
    (clear : Seen cpiPriv t.mem (LowerSyscallFraming.invocation t.mem t.toMeta (ix, infos, n, seeds, k))) :
    (match sysInvokeSignedC ix infos n seeds k { t with cpiHandler := guardHandler (Seen cpiPriv) h } with
      | .ok rc u => SolanaM.require (rc == 0) rc u
      | .err c u => .err c u) =
    setHandler (guardHandler (Seen cpiPriv) h)
      (match sysInvokeSignedC ix infos n seeds k t with
      | .ok rc u => SolanaM.require (rc == 0) rc u
      | .err c u => .err c u) := by
  rw [invoke_same (g := guardHandler (Seen cpiPriv) h) (s := t) _ _ _ _ _ (by
    unfold guardHandler
    rw [ite_eq_left clear, orig])]
  cases sysInvokeSignedC ix infos n seeds k t with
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
      recorded := ?_, slots := ?_, seeds := ⟨Nat.zero_le _, trivial⟩ }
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
  exact call_same s.cpiHandler (written s) rfl _ _ _ _ _ (seen contract rfl)

/-! ## The signed call -/

private abbrev frame : UInt64 := stackCell - 152

private def signedStored (t : SvmState) (len : UInt64) : SvmState :=
  (((((((((((((((((t.writeU64 (frame + 0) (ACC_MEM_LO + 8 + 8)).writeU64 (frame + 8) (frame + 40)).writeU64
    (frame + 16) 1).writeU64 (frame + 24) ACC_MEM_LO).writeU64 (frame + 32) 0).writeU64
    (frame + 40 + 0) (ACC_MEM_LO + 8 + 8)).writeU8 (frame + 40 + 8) 0).writeU8 (frame + 40 + 9) 1).writeU64
    (frame + 56) (ACC_MEM_LO + 8 + 8)).writeU64 (frame + 64) (ACC_MEM_LO + 8 + 72)).writeU64
    (frame + 72) len).writeU64 (frame + 80) (ACC_MEM_LO + 8 + 88)).writeU64
    (frame + 88) (ACC_MEM_LO + 8 + 40)).writeU8 (frame + 112) 255).writeU64
    (frame + 120) (frame + 112)).writeU64 (frame + 128) 1).writeU64 (frame + 136) (frame + 120)).writeU64
    (frame + 144) 1

private def signedWritten (u : SvmState) : SvmState :=
  signedStored { u with stackSp := frame } (u.readU64 (ACC_MEM_LO + 8 + 80))

private theorem signedBody {u : SvmState} (sp : u.stackSp = stackCell) :
    signedEntry ACC_MEM_LO u =
      if u.readU64 (ACC_MEM_LO + 0) == 1 then
        if u.readU8 (ACC_MEM_LO + 8 + 0) == 255 then
          match sysInvokeSignedC frame (frame + 56) 1 (frame + 136) 1 (signedWritten u) with
          | .ok rc w => SolanaM.require (rc == 0) rc w
          | .err c w => .err c w
        else .err 1 u
      else .err 1 u := by
  unfold signedEntry CPI.writeInstruction CPI.writeMeta stackAlloc storeU64 storeU8 loadU64 loadU8
    signedWritten signedStored
  simp only [bind, SolanaM.bind, rawLoadU64, rawLoadU8, rawStackAlloc, rawStoreU64, rawStoreU8,
    SolanaM.require, AccountView.keyPtr]
  by_cases one : (u.readU64 (ACC_MEM_LO + 0) == 1) = true
  rotate_left
  · simp only [ite_eq_right one, SolanaM.fail]
  simp only [ite_eq_left one, SolanaM.pure]
  by_cases mark : (u.readU8 (ACC_MEM_LO + 8 + 0) == 255) = true
  rotate_left
  · simp only [ite_eq_right mark, SolanaM.fail]
  simp only [ite_eq_left mark, SolanaM.pure, sp, show (152 + 7 : UInt64) &&& 18446744073709551608 = 152 from by decide]
  generalize sysInvokeSignedC frame (frame + 56) 1 (frame + 136) 1 _ = r
  cases r <;> rfl

private theorem under8' (u : SvmState) (g : VerifyCpiHandler) (len : UInt64) :
    signedStored { u with cpiHandler := g } len = { signedStored u len with cpiHandler := g } := by
  simp only [signedStored, under, under8]

/-- The words of the call, read back through the later stores. -/
macro "read_back" : tactic =>
  `(tactic| (
    unfold signedStored
    repeat (first
      | rw [MemBytes.readU64_writeU64_disj _ _ _ _ (by decide) (by decide) (by decide)]
      | rw [MemBytes.readU64_writeU8_disj _ _ _ _ (by decide) (by decide)])
    exact MemBytes.readU64_writeU64_self _ _ _))

/-- The program's stack buffer is not private. -/
private theorem buffer (k n : Nat) (fits : k + n ≤ 152) :
    RuntimeCpiPrivacy.SpanVis cpiPriv (frame + UInt64.ofNat k) n := by
  intro off lt private_
  have base : frame.toNat = 0x20003FF60 := by decide
  have at_ : (frame + UInt64.ofNat k + UInt64.ofNat off).toNat = 0x20003FF60 + k + off := by
    rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.toNat_ofNat', base,
      Nat.mod_eq_of_lt (a := k) (by omega), Nat.mod_eq_of_lt (a := off) (by omega),
      Nat.mod_eq_of_lt (a := 0x20003FF60 + k) (by omega), Nat.mod_eq_of_lt (by omega)]
  have top : AllocBound.frameTop callDepthCpi = 0x200021000 := rfl
  have cell : stackCell.toNat = 0x20003FFF8 := by decide
  rcases private_ with h | h
  · omega
  · have := h.2.1
    omega

/-- The call of `signedEntry` shows its handler nothing of the program's own memory. -/
private theorem signedSeen {x : Input} {s t : SvmState} (contract : RuntimeInputContract x s)
    (one : s.readU64 (ACC_MEM_LO + 0) = 1) (mark : s.readU8 (ACC_MEM_LO + 8 + 0) = 255)
    (is : signedWritten s = t) :
    Seen cpiPriv t.mem (LowerSyscallFraming.invocation t.mem t.toMeta
      (frame, frame + 56, 1, frame + 136, 1)) := by
  obtain ⟨specs, ixLen, valid, records⟩ := contract.callerSlotsValid
  have valid : ValidSerializedInput s ACC_MEM_LO specs ixLen := contract.ptrEq ▸ valid
  have recorded : s.callerSlots = callerSlotsOfSpecs ACC_MEM_LO specs :=
    (congrArg (fun h => h.callerSlots) contract.inputRep.2.symm).trans (contract.ptrEq ▸ records)
  have length : specs.length = 1 := by
    have h : UInt64.ofNat specs.length = 1 := valid.numAccsEq.symm.trans one
    have := congrArg UInt64.toNat h
    rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt valid.lenLt64] at this
  obtain ⟨spec, rfl⟩ := List.length_eq_one_iff.mp length
  have at0 : accPtr ACC_MEM_LO [spec] 0 = ACC_MEM_LO + 8 := by
    change ACC_MEM_LO + 8 + 0 = _
    exact UInt64.add_zero _
  have slot : ValidAccSlot s (ACC_MEM_LO + 8) spec := at0 ▸ valid.slotsValid 0 (Nat.zero_lt_one)
  unfold ValidAccSlot at slot
  have first : spec.isDup = false := by
    cases h : spec.isDup with
    | false => rfl
    | true =>
      rw [h] at slot
      exact absurd (slot.1.symm.trans mark) (fun eq => slot.2 (eq.trans (by rfl)))
  rw [first] at slot
  have len : s.readU64 (ACC_MEM_LO + 8 + 80) = spec.dataLen := slot.2.2.2.2.2.2.2.1
  have slots : t.callerSlots = [callerSlotOfSpec (ACC_MEM_LO + 8) spec] := by
    subst is; change s.callerSlots = _
    rw [recorded]
    simp [callerSlotsOfSpecs, first, at0]
  have good : ∀ cs ∈ t.callerSlots, Slot cs := by
    have all := slot_of_valid valid
    rw [← recorded] at all
    subst is; exact all
  have own : Slot (callerSlotOfSpec (ACC_MEM_LO + 8) spec) := good _ (by rw [slots]; exact List.mem_singleton_self _)
  have read : ∀ (r v : UInt64), (signedStored { s with stackSp := frame } spec.dataLen).readU64 r = v →
      memReadU64 t.mem r = v := by
    intro r v h
    subst is; unfold signedWritten; rw [len]; exact h
  have progKey : memReadU64 t.mem (frame + 0) = ACC_MEM_LO + 8 + 8 := read _ _ (by read_back)
  rw [UInt64.add_zero] at progKey
  have metas : memReadU64 t.mem (frame + 8) = frame + 40 := read _ _ (by read_back)
  have metasLen : memReadU64 t.mem (frame + 16) = 1 := read _ _ (by read_back)
  have data : memReadU64 t.mem (frame + 24) = ACC_MEM_LO := read _ _ (by read_back)
  have dataLen : memReadU64 t.mem (frame + 32) = 0 := read _ _ (by read_back)
  have metaKey : memReadU64 t.mem (frame + 40 + 0) = ACC_MEM_LO + 8 + 8 := read _ _ (by read_back)
  rw [UInt64.add_zero] at metaKey
  have key : memReadU64 t.mem (frame + 56) = ACC_MEM_LO + 8 + 8 := read _ _ (by read_back)
  have lamports : memReadU64 t.mem (frame + 56 + 8) = ACC_MEM_LO + 8 + 72 := read _ _ (by
    rw [show frame + 56 + 8 = frame + 64 by decide]; read_back)
  have size : memReadU64 t.mem (frame + 56 + 16) = spec.dataLen := read _ _ (by
    rw [show frame + 56 + 16 = frame + 72 by decide]; read_back)
  have bytes : memReadU64 t.mem (frame + 56 + 24) = ACC_MEM_LO + 8 + 88 := read _ _ (by
    rw [show frame + 56 + 24 = frame + 80 by decide]; read_back)
  have owner : memReadU64 t.mem (frame + 56 + 32) = ACC_MEM_LO + 8 + 40 := read _ _ (by
    rw [show frame + 56 + 32 = frame + 88 by decide]; read_back)
  have group : memReadU64 t.mem (frame + 136) = frame + 120 := read _ _ (by read_back)
  have count : memReadU64 t.mem (frame + 136 + 8) = 1 := read _ _ (by
    rw [show frame + 136 + 8 = frame + 144 by decide]; read_back)
  have seed : memReadU64 t.mem (frame + 120) = frame + 112 := read _ _ (by read_back)
  have seedLen : memReadU64 t.mem (frame + 120 + 8) = 1 := read _ _ (by
    rw [show frame + 120 + 8 = frame + 128 by decide]; read_back)
  have account : Account
      { infoPtr := frame + 56, keyPtr := ACC_MEM_LO + 8 + 8, lamportsPtr := ACC_MEM_LO + 8 + 72,
        dataLen := spec.dataLen, dataPtr := ACC_MEM_LO + 8 + 88, ownerPtr := ACC_MEM_LO + 8 + 40,
        isSigner := t.mem (frame + 56 + 48) != 0, isWritable := t.mem (frame + 56 + 49) != 0 } :=
    ⟨by change ACC_MEM_LO.toNat + 72 ≤ (ACC_MEM_LO + 8 + 72).toNat; decide, own.account.high,
      (by decide : (ACC_MEM_LO + 8 + 8 : UInt64) = ACC_MEM_LO + 8 + 72 - 64),
      (by decide : (ACC_MEM_LO + 8 + 40 : UInt64) = ACC_MEM_LO + 8 + 72 - 32),
      (by decide : (ACC_MEM_LO + 8 + 88 : UInt64) = ACC_MEM_LO + 8 + 72 + 16)⟩
  have key32 : RuntimeCpiPrivacy.SpanVis cpiPriv (ACC_MEM_LO + 8 + 8) 32 := by
    intro off lt private_
    have below := cpiPriv_below_acc _ private_
    have : (ACC_MEM_LO + 8 + 8 + UInt64.ofNat off).toNat = (ACC_MEM_LO + 8 + 8).toNat + off := by
      have small : (ACC_MEM_LO + 8 + 8).toNat = 0x400000010 := by decide
      rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (a := off) (by omega),
        Nat.mod_eq_of_lt (by omega)]
    have : ACC_MEM_LO.toNat ≤ (ACC_MEM_LO + 8 + 8).toNat := by decide
    omega
  have metaList : decodeCpiMetas t.mem (frame + 40) 1 =
      [{ pubkeyPtr := ACC_MEM_LO + 8 + 8, isWritable := t.mem (frame + 40 + 8) != 0,
         isSigner := t.mem (frame + 40 + 9) != 0 }] := by
    simp only [decodeCpiMetas, metaKey]
  have infoList : decodeCpiInfos t.mem (frame + 56) 1 =
      [{ infoPtr := frame + 56, keyPtr := ACC_MEM_LO + 8 + 8, lamportsPtr := ACC_MEM_LO + 8 + 72,
         dataLen := spec.dataLen, dataPtr := ACC_MEM_LO + 8 + 88, ownerPtr := ACC_MEM_LO + 8 + 40,
         isSigner := t.mem (frame + 56 + 48) != 0, isWritable := t.mem (frame + 56 + 49) != 0 }] := by
    simp only [decodeCpiInfos, key, lamports, size, bytes, owner]
  have one' : (1 : UInt64).toNat = 1 := rfl
  have signers : SeedsSeen cpiPriv t.mem (frame + 136) 1 := by
    refine ⟨by decide, buffer 136 16 (by omega), ?_, ?_, trivial⟩
    · rw [count]; decide
    · rw [group, count]
      refine ⟨buffer 120 16 (by omega), by rw [seedLen]; decide, ?_, trivial⟩
      rw [seed, seedLen]
      exact buffer 112 1 (by omega)
  unfold LowerSyscallFraming.invocation decodeCpiInvocation
  dsimp only
  rw [progKey, metas, metasLen, data, dataLen, one', infoList]
  refine
    { program := key32, data := fun off lt => absurd lt (Nat.not_lt_zero _), metas := buffer 40 16 (by omega),
      metaKeys := ?_, infos := ?_, recorded := ?_, slots := good, seeds := signers }
  · dsimp only
    rw [one', metaList]
    intro k member
    rw [List.mem_singleton.mp member]
    exact key32
  · intro i member
    rw [List.mem_singleton.mp member]
    exact account
  · intro i member
    rw [List.mem_singleton.mp member]
    refine ⟨callerSlotOfSpec (ACC_MEM_LO + 8) spec, ?_⟩
    change cpiSlotAt t.callerSlots (ACC_MEM_LO + 8 + 72) = _
    rw [slots]
    simp [cpiSlotAt, callerSlotOfSpec, ABI.accLamportsOffset]

@[calls_clear_lemma]
theorem signedEntry_runsSame : RunsSameGuarded (fun _ => Seen cpiPriv) signedEntry := by
  intro x s contract stack _
  have sp : s.stackSp = stackCell :=
    (congrArg (fun h => h.stackSp) contract.inputRep.2.symm).trans
      (stackStart_of contract.inputRep.2 contract.modelStackStart)
  have guarded : signedWritten { s with cpiHandler := guardHandler (Seen cpiPriv) s.cpiHandler } =
      { signedWritten s with cpiHandler := guardHandler (Seen cpiPriv) s.cpiHandler } :=
    under8' { s with stackSp := frame } _ _
  rw [signedBody (u := s) sp, signedBody (u := { s with cpiHandler := guardHandler (Seen cpiPriv) s.cpiHandler }) sp,
    guarded]
  change (if s.readU64 (ACC_MEM_LO + 0) == 1 then (if s.readU8 (ACC_MEM_LO + 8 + 0) == 255 then _ else _)
    else _) = _
  by_cases one : s.readU64 (ACC_MEM_LO + 0) == 1
  · by_cases mark : s.readU8 (ACC_MEM_LO + 8 + 0) == 255
    · rw [ite_eq_left one, ite_eq_left mark, ite_eq_left one, ite_eq_left mark]
      exact call_same s.cpiHandler (signedWritten s) rfl _ _ _ _ _
        (signedSeen contract (beq_iff_eq.mp one) (beq_iff_eq.mp mark) rfl)
    · rw [ite_eq_left one, ite_eq_right mark, ite_eq_left one, ite_eq_right mark]
      rfl
  · rw [ite_eq_right one, ite_eq_right one]
    rfl

end LeanSVM.Svm.CertCpiProg
