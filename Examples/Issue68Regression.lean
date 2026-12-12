import LeanSVM.CPI
import LeanSVM.Verify.Hygiene

open LeanSVM

namespace Examples.Issue68Regression

abbrev source : UInt64 := 0x400000100
abbrev destination : UInt64 := 0x400000300
abbrev ix : UInt64 := 0x200000040
abbrev infos : UInt64 := 0x200000100
abbrev stackCopy : UInt64 := 0x200004000

private def byte (v off : UInt64) : UInt8 := (v >>> (off * 8)).toUInt8

/-- Two serialized System accounts, a transfer of 1000, and its caller-built instruction. -/
private def initial : SvmState :=
  { SvmState.empty with mem := fun a =>
      let page := a >>> 8
      let off := a &&& 255
      if page == 0x2000000 then
        if 64 ≤ off && off < 72 then byte 0x200000000 (off - 64)
        else if 72 ≤ off && off < 80 then byte 0x2000000C0 (off - 72)
        else if 80 ≤ off && off < 88 then byte 2 (off - 80)
        else if 88 ≤ off && off < 96 then byte 0x200000080 (off - 88)
        else if 96 ≤ off && off < 104 then byte 12 (off - 96)
        else if off == 128 then 2
        else if 132 ≤ off && off < 140 then byte 1000 (off - 132)
        else if 192 ≤ off && off < 200 then byte (source + 8) (off - 192)
        else if off == 200 || off == 201 || off == 216 then 1
        else if 208 ≤ off && off < 216 then byte (destination + 8) (off - 208)
        else 0
      else if page == 0x4000001 || page == 0x4000003 then
        if off == 0 then 0xFF
        else if off == 1 then if page == 0x4000001 then 1 else 0
        else if off == 2 then 1
        else if 8 ≤ off && off < 16 then byte (if page == 0x4000001 then 1 else 2) (off - 8)
        else if 72 ≤ off && off < 80 then byte (if page == 0x4000001 then 5000 else 100) (off - 72)
        else if 80 ≤ off && off < 88 then byte (if page == 0x4000001 then 0 else 256) (off - 80)
        else 0
      else 0 }

/-- Build the actual C ABI infos using the SDK writer. -/
private def prepare : SolanaM Unit := do
  CPI.writeAccountInfo infos source
  CPI.writeAccountInfo (infos + 56) destination

/-- Compact byte map for the two C ABI infos emitted by the SDK writer. -/
private def infoByte (acc len : UInt64) (signer : UInt8) (off : UInt64) : UInt8 :=
  if off < 8 then byte (acc + 8) off
  else if off < 16 then byte (acc + 72) (off - 8)
  else if off < 24 then byte len (off - 16)
  else if off < 32 then byte (acc + 88) (off - 24)
  else if off < 40 then byte (acc + 40) (off - 32)
  else if off == 48 then signer
  else if off == 49 then 1
  else 0

private def ready : SvmState :=
  { initial with mem := fun a =>
      if infos ≤ a && a < infos + 56 then infoByte source 0 1 (a - infos)
      else if infos + 56 ≤ a && a < infos + 112 then infoByte destination 256 0 (a - (infos + 56))
      else initial.mem a }

private theorem write_byte_same (s : SvmState) (p : UInt64) (v : UInt8) (h : s.mem p = v) :
    s.writeU8 p v = s := by
  have same : (fun a => if a == p then v else s.mem a) = s.mem := by
    funext a
    by_cases eq : a = p
    · subst a
      simp [h]
    · simp [eq]
  unfold SvmState.writeU8
  rw [same]

private theorem word_0 : ready.writeU64 (infos + 0) (source + 8) = ready := by
  simp only [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16]
  repeat rw [write_byte_same ready _ _ (by rfl)]

private theorem word_8 : ready.writeU64 (infos + 8) (source + 72) = ready := by
  simp only [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16]
  repeat rw [write_byte_same ready _ _ (by rfl)]

private theorem word_16 : ready.writeU64 (infos + 16) (0) = ready := by
  simp only [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16]
  repeat rw [write_byte_same ready _ _ (by rfl)]

private theorem word_24 : ready.writeU64 (infos + 24) (source + 88) = ready := by
  simp only [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16]
  repeat rw [write_byte_same ready _ _ (by rfl)]

private theorem word_32 : ready.writeU64 (infos + 32) (source + 40) = ready := by
  simp only [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16]
  repeat rw [write_byte_same ready _ _ (by rfl)]

private theorem word_40 : ready.writeU64 (infos + 40) (0) = ready := by
  simp only [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16]
  repeat rw [write_byte_same ready _ _ (by rfl)]

private theorem word_56 : ready.writeU64 (infos + 56) (destination + 8) = ready := by
  simp only [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16]
  repeat rw [write_byte_same ready _ _ (by rfl)]

private theorem word_64 : ready.writeU64 (infos + 64) (destination + 72) = ready := by
  simp only [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16]
  repeat rw [write_byte_same ready _ _ (by rfl)]

private theorem word_72 : ready.writeU64 (infos + 72) (256) = ready := by
  simp only [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16]
  repeat rw [write_byte_same ready _ _ (by rfl)]

private theorem word_80 : ready.writeU64 (infos + 80) (destination + 88) = ready := by
  simp only [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16]
  repeat rw [write_byte_same ready _ _ (by rfl)]

private theorem word_88 : ready.writeU64 (infos + 88) (destination + 40) = ready := by
  simp only [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16]
  repeat rw [write_byte_same ready _ _ (by rfl)]

private theorem word_96 : ready.writeU64 (infos + 96) (0) = ready := by
  simp only [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16]
  repeat rw [write_byte_same ready _ _ (by rfl)]

private theorem byte_48 : ready.writeU8 (infos + 48) 1 = ready :=
  write_byte_same ready _ _ (by rfl)

private theorem byte_49 : ready.writeU8 (infos + 49) 1 = ready :=
  write_byte_same ready _ _ (by rfl)

private theorem byte_50 : ready.writeU8 (infos + 50) 0 = ready :=
  write_byte_same ready _ _ (by rfl)

private theorem byte_104 : ready.writeU8 (infos + 104) 0 = ready :=
  write_byte_same ready _ _ (by rfl)

private theorem byte_105 : ready.writeU8 (infos + 105) 1 = ready :=
  write_byte_same ready _ _ (by rfl)

private theorem byte_106 : ready.writeU8 (infos + 106) 0 = ready :=
  write_byte_same ready _ _ (by rfl)

private theorem write_source_ready :
    CPI.writeAccountInfo (infos + 0) source ready = .ok () ready := by
  simp only [CPI.writeAccountInfo, AccountView.dataLen, rawLoadU64, rawLoadU8,
    storeU64, rawStoreU64, storeU8, rawStoreU8, Bind.bind, SolanaM.bind,
    AccountView.keyPtr, AccountView.ownerPtr, AccountView.dataPtr, UInt64.add_assoc,
    show ready.readU64 (source + ABI.accDataLenOffset) = 0 from rfl,
    show ready.readU8 (source + ABI.accIsSignerOffset) = 1 from rfl,
    show ready.readU8 (source + ABI.accIsWritableOffset) = 1 from rfl,
    show ready.readU8 (source + ABI.accIsExecutableOffset) = 0 from rfl]
  erw [word_0, word_8, word_16, word_24, word_32, word_40, byte_48, byte_49, byte_50]

private theorem write_destination_ready :
    CPI.writeAccountInfo (infos + 56) destination ready = .ok () ready := by
  simp only [CPI.writeAccountInfo, AccountView.dataLen, rawLoadU64, rawLoadU8,
    storeU64, rawStoreU64, storeU8, rawStoreU8, Bind.bind, SolanaM.bind,
    AccountView.keyPtr, AccountView.ownerPtr, AccountView.dataPtr, UInt64.add_assoc,
    show ready.readU64 (destination + ABI.accDataLenOffset) = 256 from rfl,
    show ready.readU8 (destination + ABI.accIsSignerOffset) = 0 from rfl,
    show ready.readU8 (destination + ABI.accIsWritableOffset) = 1 from rfl,
    show ready.readU8 (destination + ABI.accIsExecutableOffset) = 0 from rfl]
  erw [word_56, word_64, word_72, word_80, word_88, word_96, byte_104, byte_105, byte_106]

private theorem prepare_ready : prepare ready = .ok () ready := by
  unfold prepare
  simp only [Bind.bind, SolanaM.bind]
  erw [write_source_ready]
  exact write_destination_ready

private def run (s : SvmState) : SvmStep UInt64 := sysInvokeSignedC ix infos 2 0 0 s

/-- The positive control uses the real System handler and commits both balance changes. -/
theorem control_succeeds :
    (match (prepare >>= fun _ => run) ready with
    | .ok 0 s => s.readU64 (source + 72) == 4000 && s.readU64 (destination + 72) == 1100
    | _ => false) = true := by
  rw [show (prepare >>= fun _ => run) ready = run ready by
    simp only [Bind.bind, SolanaM.bind, prepare_ready]]
  rfl

/-- Rejection returns the complete original state, including both real lamport balances. -/
private def rejected (s : SvmState) : Prop := run s = .err 1 s

private def replacePointer (offset ptr : UInt64) : SvmState :=
  let field := if offset == 0 then 8 else if offset == 8 then 72 else if offset == 32 then 40 else 88
  let copied := { ready with mem := memCopyBytes ready.mem ptr (source + field) 32 }
  copied.writeU64 (infos + offset) ptr

theorem lamports_stack_copy_rejected :
    rejected (replacePointer 8 stackCopy) := rfl

theorem key_stack_copy_rejected :
    rejected (replacePointer 0 stackCopy) := rfl

theorem owner_stack_copy_rejected :
    rejected (replacePointer 32 stackCopy) := rfl

theorem data_stack_copy_rejected :
    rejected (replacePointer 24 stackCopy) := rfl

private def copiedHeader (base : UInt64) (callerSigner : UInt8 := 1) : SvmState :=
  let caller := ready.writeU8 (source + 1) callerSigner
  let copied := { caller with mem := memCopyBytes caller.mem base source 88 }
  let signed := copied.writeU8 (base + 1) 1
  let keyed := signed.writeU64 infos (base + 8)
  let funded := keyed.writeU64 (infos + 8) (base + 72)
  let owned := funded.writeU64 (infos + 32) (base + 40)
  owned.writeU64 (infos + 24) (base + 88)

theorem forged_signer_stack_header_rejected : rejected (copiedHeader stackCopy 0) := rfl

private def knownSlots : UInt64 → Option (Bool × Bool) := fun p =>
  if p == source + 72 then some (true, true)
  else if p == destination + 72 then some (false, true)
  else none

/-- A geometrically valid header embedded in another account's data is not a caller slot. -/
theorem forged_slot_not_in_callerSlotPrivileges_rejected :
    rejected { copiedHeader (destination + 88) with callerSlotPrivileges := pinCpiCallerSlots knownSlots } := rfl

/-- The embedded header passes geometry, so its rejection specifically requires caller-slot pinning. -/
theorem forged_slot_pointer_geometry_valid :
    (decodeCpiInvocation (copiedHeader (destination + 88)).mem ix infos 2 0 0).infos.all
      cpiAccountInfoPinned = true := rfl

/-- A present but empty authoritative table cannot fall back to the serialized flags. -/
theorem empty_callerSlotPrivileges_rejected :
    rejected { ready with callerSlotPrivileges := pinCpiCallerSlots (fun _ => none) } := rfl

/-- Installing the authoritative privilege map preserves the valid control. -/
theorem control_with_callerSlotPrivileges_succeeds :
    (match run { ready with callerSlotPrivileges := pinCpiCallerSlots knownSlots } with
    | .ok 0 s => s.readU64 (source + 72) == 4000 && s.readU64 (destination + 72) == 1100
    | _ => false) = true := rfl

/-- A writable slot followed by a read-only alias must still contribute once. -/
theorem cpiLamportsSumDedup_writable_before_readonly
    (origMem proposedMem mem : UInt64 → UInt8) (inv : CpiInvocation) (w ro : CpiAccountInfo)
    (hw : cpiMetaAllowsWrite origMem inv w = true)
    (hr : cpiMetaAllowsWrite origMem inv ro = false)
    (same : ro.lamportsPtr = w.lamportsPtr) :
    cpiLamportsSumDedup origMem proposedMem inv mem [w, ro] = (memReadU64 mem w.lamportsPtr).toNat := by
  simp [cpiLamportsSumDedup, hw, hr, same]

run_cmd Lean.Elab.Command.liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Examples.Issue68Regression."

end Examples.Issue68Regression
