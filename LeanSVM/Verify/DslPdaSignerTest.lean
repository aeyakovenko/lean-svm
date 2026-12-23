import LeanSVM.Verify.DslPdaSigner
import LeanSVM.Verify.DslCreateRecordCore
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.TxBuilderAuto
import LeanSVM.Verify.Hygiene
import LeanSVM.Compiler.CertifyDriver

/-!
# LeanSVM.Verify.DslPdaSignerTest

The signer that a PDA check gives (`lean-svm#137`):
1. `createEntry` checks the address, writes the signer group and creates the account with it. It passes the strict
   certificate gate with 0 heap. Only its compilation is tested here, not what a run does.
2. A signer cannot be written down, and a program cannot take the one for statements.
3. `group_signs_authority_only`: on a real transaction the group is valid for the authority account and not for the
   other accounts.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslPdaSignerTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward TxCommitFrame
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslPdaQuery LeanSVM.Verify.DslPdaExt
open LeanSVM.Verify.DslGenericEntry

/-! ### 1. The program -/

/-- The authority (account 2) of a vault (account 0). -/
def vaultAuthority : PdaCheck (Fin 4) where
  tag     := 0x54554156
  seed1   := .account 0
  account := 2

/-- Create the authority account with 64 bytes. Account 1 pays, account 3 is the System program. -/
def createEntry (input : Ptr) : SolanaM Unit :=
  unroll_entry (entryWithSigner 4 vaultAuthority (fun signer p => do
    let group ← signer.write p
    DslCreateRecord.allocateRentExempt (p.slot 3) (p.slot 1) (p.slot 2) p.pid 64 (by decide) group) input)

#eval show Lean.Elab.Command.CommandElabM Unit from do
  match LeanSVM.Compiler.compileEntrypointCertifiedStrict (← Lean.getEnv) ``createEntry with
  | .ok res =>
    if !res.lowerValid then throwError "lowerValid=false"
    if res.heapBytes != 0 then throwError "{res.heapBytes}B heap"
    IO.println s!"[STRICT-CERT OK] createEntry: heap={res.heapBytes}B lowerValid={res.lowerValid}"
  | .error err => throwError "compileEntrypointCertifiedStrict failed: {err}"

/-! ### 2. No signer without a check -/

/--
error: Invalid `⟨...⟩` notation: Constructor for `LeanSVM.Verify.DslPdaExt.PdaSigner` is marked as private
-/
#guard_msgs in
example : PdaSigner (Fin 4) := ⟨vaultAuthority.toPdaSeeds, 254⟩

-- `PdaCheck.signer` is for statements. A program that signs with it, without a check, does not compile.
/--
error: failed to compile definition, consider marking it as 'noncomputable' because it depends on
'PdaGate.signer', which is 'noncomputable'
-/
#guard_msgs (whitespace := lax) in
def signerWithoutCheck (x : Query.Inputs (Fin 4)) (p : Query.Cursor (Fin 4)) : SolanaM Ptr :=
  (vaultAuthority.gate.signer x).write p

/-! ### 3. A real transaction -/

private def progId : Pubkey :=
  ⟨0x4142434445464748, 0x5152535455565758, 0x6162636465666768, 0x7172737475767778⟩
private def vault : Pubkey :=
  ⟨0x0102030405060708, 0x1112131415161718, 0x2122232425262728, 0x3132333435363738⟩
private def receipt : Pubkey := ⟨7, 7, 7, 7⟩
private def payProgram : Pubkey := ⟨9, 9, 9, 9⟩

private def seedBytes : List UInt8 := u32ToLeBytes 0x54554156 ++ pubkeyToBytes vault

@[irreducible] private def authority : Pubkey := createProgramAddress (seedBytes ++ [250]) progId

/-- Kernel-decided: the search finds `authority` with bump `250`. Bumps `251` to `255` give no valid address. -/
theorem authority_canonical : tryFindPda seedBytes (pubkeyToBytes progId) = some (pubkeyToBytes authority, 250) := by
  decide +kernel

private def keys : Fin 4 → Pubkey
  | 0 => vault
  | 1 => receipt
  | 2 => authority
  | 3 => payProgram

private theorem keys_distinct : ∀ i j, keys i = keys j → i = j := by decide +kernel

private def chain : Chain := { accts := fun _ => none, keysConsistent := fun _ _ h => (by cases h) }

private def metas : List TxAccMeta :=
  [⟨keys 0, true⟩, ⟨keys 1, true⟩, ⟨keys 2, false⟩, ⟨keys 3, false⟩]

private theorem metas_nodup : (metas.map TxAccMeta.key).Nodup := by decide +kernel

private def slots : TxSlotBundle chain metas [] (ByteArray.mk #[]) progId metas.length :=
  TxBuilderAuto.mkBundle (c := chain) (metas := metas) (signers := []) (ix := ByteArray.mk #[]) (pid := progId)
    metas_nodup (by simp [metas, MAX_TX_ACCOUNTS]) (by decide)
    (fun m _ => by simp [Chain.acctOrEmpty, chain, ByteArray.size, MAX_PERMITTED_DATA_LENGTH])

private abbrev index : Fin 4 → Fin metas.length := prefixIndex 4 (Nat.le_refl 4)

private theorem nonDup (i : Fin 4) : slots.nonDup (index i) = true := by
  simp [slots, TxBuilderAuto.mkBundle, AgaveConstructiveStep.ofBounds]

private abbrev inputs : Query.Inputs (Fin 4) := Query.inputs chain metas [] (ByteArray.mk #[]) progId index

private theorem inputs_key : ∀ i, inputs.key i = keys i
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl

private theorem canonical_eq : vaultAuthority.canonical inputs = some (pubkeyToBytes authority, 250) := by
  have hSeeds : vaultAuthority.flatBytes inputs = seedBytes :=
    (List.append_nil _).trans (List.append_nil seedBytes)
  unfold PdaSeeds.canonical
  rw [hSeeds]
  exact authority_canonical

/-- The signer group, written at the start of the transaction, is valid for the authority account only. -/
theorem group_signs_authority_only :
    ∃ group t, (vaultAuthority.gate.signer inputs).write (Query.slotCursor slots index) slots.sPre = .ok group t ∧
      ∀ i, cpiSignedBySeeds t.mem t.callerProgramId (AccountView.keyPtr ((Query.slotCursor slots index).slot i))
        group 1 = decide (i = 2) := by
  have hBump : vaultAuthority.bump inputs = 250 := by
    unfold PdaCheck.bump
    rw [canonical_eq]
    rfl
  have hChk : vaultAuthority.matchesPda inputs = true := by
    rw [PdaCheck.matchesPda_iff, canonical_eq, hBump]
    rfl
  have hBnd : vaultAuthority.bounded inputs := ⟨trivial, trivial, trivial, trivial⟩
  have hRoom : STACK_MEM_LO.toNat + 160 ≤ slots.sPre.stackSp.toNat ∧
      slots.sPre.stackSp.toNat ≤ STACK_MEM_HI.toNat := ⟨by decide, by decide⟩
  obtain ⟨t, hRun, hT, hAbove⟩ :=
    (vaultAuthority.gate.signer inputs).write_frame (Query.slotCursor slots index) slots.sPre hRoom
  refine ⟨_, t, hRun, fun i => ?_⟩
  have hCaller : t.callerProgramId = pubkeyToBytes progId := by
    generalize t.mem = m at hT
    rw [hT]
    rfl
  have hDec := Query.decodeSlots (l := 0) slots index nonDup (MemStackOr.refl slots.sPre (fun _ => False))
    (Nat.zero_le _)
  have hDecT := Query.decodeSlots (l := 0) slots index nonDup (t := t)
    (fun a hNot => hAbove a (Nat.le_of_not_lt fun hLt => hNot (Or.inl hLt))) (Nat.zero_le _)
  have hSign := (vaultAuthority.gate.signer inputs).write_signs hDec hBnd hRoom
    (vaultAuthority.gate.ptrsAbove_slotCursor slots index nonDup (Nat.le_refl _) hBnd).1 hRun (fun _ _ => rfl)
    (AccountView.keyPtr ((Query.slotCursor slots index).slot i))
  have hKey : memReadPubkey t.mem (AccountView.keyPtr ((Query.slotCursor slots index).slot i)) = keys i :=
    (hDecT.key (.account i) trivial).trans (inputs_key i)
  have hOnly := vaultAuthority.gate.signer_only hChk (keys i)
  rw [hCaller, Bool.eq_iff_iff, decide_eq_true_iff]
  have hSign' := hSign.trans (congrArg _ hKey)
  refine (iff_of_eq (congrArg (· = true) hSign')).trans (hOnly.trans ?_)
  exact ⟨fun h => keys_distinct i 2 h, fun h => h ▸ rfl⟩

end LeanSVM.Verify.DslPdaSignerTest

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslPdaSignerTest."
