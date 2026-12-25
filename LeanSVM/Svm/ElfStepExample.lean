import LeanSVM.Svm.ElfStepBridge
import LeanSVM.Svm.FrontendDischargeTest
import LeanSVM.Verify.ChainLiveness

/-!
# One promise for the bytes of an ELF, with every premise about the program proved (`lean-svm#173`)

The program is `helperCertFixtureEntry`. The promise is stated and proved about the Lean program, over `EntryStep`.
That it holds of the ELF is `elfStep_sound`, with no further text about the program.
-/

set_option autoImplicit false

namespace LeanSVM.Svm.ElfStepExample

open LeanSVM LeanSVM.Compiler LeanSVM.Verify LeanSVM.Svm.RealBytesChainProg

/-! ## The promise, about the Lean program -/

/-- A successful instruction passes an account, and account 0 held at least 16 bytes. If it is the only account and
writable, its bytes 8..16 then hold the number that its bytes 0..8 held, plus 10. -/
def AddsTen (step : Chain → TxEntry → Chain → Prop) : Prop :=
  ∀ c metas signers data calls c', step c (.ours metas signers data calls) c' →
    ∃ m rest, metas = m :: rest ∧ 16 ≤ (c.acctOrEmpty m.key).data.size ∧
      (rest = [] → m.isWritable = true →
        byteArrayReadU64 (c'.acctOrEmpty m.key).data 8 = byteArrayReadU64 (c.acctOrEmpty m.key).data 0 + 10)

/-- What a successful run is. -/
private theorem run_eq {s post : SvmState} (run : helperCertFixtureEntry ACC_MEM_LO s = .ok () post) :
    s.readU64 ACC_MEM_LO ≠ 0 ∧ ¬ s.readU64 (ACC_MEM_LO + 88) < 16 ∧
      post = s.writeU64 (ACC_MEM_LO + 104) (helperAddTen (s.readU64 (ACC_MEM_LO + 96))) := by
  by_cases empty : s.readU64 ACC_MEM_LO = 0
  · simp [helperCertFixtureEntry, Bind.bind, SolanaM.bind, rawLoadU64, SolanaM.fail, empty] at run
  by_cases short : s.readU64 (ACC_MEM_LO + 88) < 16
  · simp [helperCertFixtureEntry, Bind.bind, SolanaM.bind, rawLoadU64, SolanaM.fail, empty, short] at run
  · simp [helperCertFixtureEntry, Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, rawLoadU64, rawStoreU64,
      empty, short] at run
    exact ⟨empty, short, run.symm⟩

theorem addsTen (d : Deployment) (program : d.entrypoint = helperCertFixtureEntry) : AddsTen (EntryStep d) := by
  intro c metas signers data calls c' step
  cases step with
  | @ours _ _ _ _ cpi linked returns post policy signed bounds unlinked run recorded =>
    change d.entrypoint ACC_MEM_LO (instrStart c metas signers data d.progId cpi linked returns) = .ok () post at run
    rw [program] at run
    obtain ⟨full, long, done⟩ := run_eq run
    have valid : ValidSerializedInput (instrStart c metas signers data d.progId cpi linked returns) ACC_MEM_LO
        (txAccSpecs c metas signers) (UInt64.ofNat data.size) :=
      Svm.validSerializedInput_of_accMemEq (s1 := serializeTx c metas signers data d.progId) (fun _ _ => rfl)
        (serializeTx_valid_input c metas signers data d.progId bounds.1 bounds.2.1 bounds.2.2)
    have count : metas ≠ [] := by
      intro none
      subst none
      exact full valid.numAccsEq
    obtain ⟨m, rest, rfl⟩ := List.exists_cons_of_ne_nil count
    have first : ((txAccSpecs c (m :: rest) signers)[0]'(by simp [txAccSpecs_length])).isDup = false := rfl
    have slot : accPtr ACC_MEM_LO (txAccSpecs c (m :: rest) signers) 0 = ACC_MEM_LO + 8 := by
      have zero : ∀ l, accOffsetNat l 0 = 0 := fun l => by
        cases l
        all_goals rfl
      unfold accPtr
      rw [zero]
      decide
    have length : (instrStart c (m :: rest) signers data d.progId cpi linked returns).readU64 (ACC_MEM_LO + 88) =
        UInt64.ofNat (c.acctOrEmpty m.key).data.size := by
      have h := ChainLiveness.serializeTx_slot_accDataLen (c := c) (metas := m :: rest) (signers := signers)
        (ix := data) (progId := d.progId) bounds (j := 0) (by simp) first
      rw [slot] at h
      exact h
    have small : (c.acctOrEmpty m.key).data.size < 2 ^ 64 := by
      have := bounds.2.1 m (by simp)
      omega
    have sixteen : 16 ≤ (c.acctOrEmpty m.key).data.size := by
      have h := UInt64.not_lt.mp long
      rw [length, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', Nat.mod_eq_of_lt small] at h
      exact h
    refine ⟨m, rest, rfl, sixteen, fun only writable => ?_⟩
    subst only
    have old : (instrStart c [m] signers data d.progId cpi linked returns).readU64 (ACC_MEM_LO + 96) =
        byteArrayReadU64 (c.acctOrEmpty m.key).data 0 := by
      have h := serializeTx_slot_readU64 c [m] signers data d.progId bounds (j := 0) (by simp) first 0 (by
        change 0 + 8 ≤ (c.acctOrEmpty m.key).data.size
        omega)
      rw [slot] at h
      exact h
    have entry := commitIx_single_writable c m signers post writable
    have found : (commitIx c [m] signers post).acctOrEmpty m.key =
        readChainAcctFromSlot post m.key (ACC_MEM_LO + 8) (c.acctOrEmpty m.key).executable := by
      rw [slot] at entry
      simp only [Chain.acctOrEmpty] at entry ⊢
      rw [entry]
    rw [found]
    have kept : post.readU64 (ACC_MEM_LO + 8 + ABI.accDataLenOffset) =
        (instrStart c [m] signers data d.progId cpi linked returns).readU64 (ACC_MEM_LO + 88) := by
      rw [done]
      exact SvmState.readU64_writeU64_disjoint _ _ _ _ (by decide) (by decide) (by decide)
    have word := readChainAcctFromSlot_readU64 post m.key (ACC_MEM_LO + 8) (c.acctOrEmpty m.key).executable 8 (by
      rw [kept, length, UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]
      omega) (by decide)
    have at8 : AccountView.dataPtr (ACC_MEM_LO + 8) + UInt64.ofNat 8 = ACC_MEM_LO + 104 := by decide
    rw [word, at8, done, SvmState.readU64_writeU64_same, old]
    rfl

/-! ## The ELF -/

abbrev cert := CertDumpHelperTest.fullCert

private theorem tcb : StrictElfDischargeCursor.NamedFrontendTcb cert helperCertFixtureEntry :=
  FrontendDischarge.namedFrontendTcb_of_safeEntry (c := cert) SourceSimExecChainTest.helperFixture_safe rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    FrontendDischargeTest.helperFixture_neverErr0

private theorem blind : StackBlind (helperCertFixtureEntry ACC_MEM_LO) := by
  refine StackBlind.bind (StackBlind.load _) fun n => StackBlind.ite (StackBlind.fail _) ?_
  refine StackBlind.bind (StackBlind.load _) fun len => StackBlind.ite (StackBlind.fail _) ?_
  exact StackBlind.bind (StackBlind.load _) fun v =>
    StackBlind.bind (StackBlind.store _ _) fun _ => StackBlind.pure _

private theorem no_rodata : cert.optReplay.optProg.rodata = ByteArray.empty := by
  have size : cert.optReplay.optProg.rodata.data.size = 0 := by decide +kernel
  exact ByteArray.ext (Array.eq_empty_of_size_eq_zero size)

abbrev text : ByteArray := cert.elfReplay.textChunk.bytes
abbrev rodata : ByteArray := cert.optReplay.optProg.rodata

/-- `text` and `rodata` are what is in the bytes `cert.elfBytes`, and they do what the Lean program does. -/
theorem elf_matches :
    verifyCertifiedElfBytes cert.elfBytes text rodata = .ok () ∧
      ElfMatches text rodata (certRodataBase cert) helperCertFixtureEntry := by
  refine elfMatches_of_certificate cert helperCertFixtureEntry (by decide +kernel) tcb ?_
  have base : certRodataBase cert = 0 := by
    unfold certRodataBase
    rw [no_rodata]
    rfl
  rw [base, no_rodata]
  exact startIndependent_of_stackBlind blind

/-- **The promise for the bytes of the ELF.** -/
theorem elf_addsTen (d : Deployment) (program : d.entrypoint = helperCertFixtureEntry) :
    AddsTen (ElfStep text rodata (certRodataBase cert) d) :=
  fun c metas signers data calls c' step =>
    addsTen d program c metas signers data calls c' (elfStep_sound _ _ _ d (program ▸ elf_matches.2) _ _ _ step)

/-! ## The promise is not empty: the ELF does succeed -/

private def account : ChainAcct :=
  { key := Pubkey.zero, owner := Pubkey.zero, lamports := 1, data := ByteArray.mk (Array.replicate 16 0),
    executable := false }

private def chain : Chain :=
  { accts := fun k => if k = Pubkey.zero then some account else none
    keysConsistent := fun k a found => by
      split at found
      · next same =>
          cases found
          exact same.symm
      · cases found }

private def metas : List TxAccMeta := [{ key := Pubkey.zero, isWritable := true }]

theorem elf_runs : ∃ z, ElfRan text rodata (certRodataBase cert) chain metas [] ByteArray.empty Pubkey.zero
    defaultCpiHandler [] (fun _ _ => none) z := by
  have solana : SolanaFacts Pubkey.zero defaultCpiHandler [] (fun _ _ => none) chain metas [] ByteArray.empty :=
    ⟨defaultCpiHandler_satisfies_cpiPolicyNested _, unlinked_nil, defaultCpiHandler_sees_only_the_call,
      by
        unfold AgaveTxBounds
        decide +kernel⟩
  have succeeds : (match helperCertFixtureEntry ACC_MEM_LO (instrStart chain metas [] ByteArray.empty Pubkey.zero
      defaultCpiHandler [] (fun _ _ => none)) with | .ok _ _ => true | .err _ _ => false) = true := by
    decide +kernel
  cases run : helperCertFixtureEntry ACC_MEM_LO (instrStart chain metas [] ByteArray.empty Pubkey.zero
      defaultCpiHandler [] (fun _ _ => none)) with
  | err code post =>
    rw [run] at succeeds
    cases succeeds
  | ok u post =>
    obtain ⟨z, halts, rc, _, _, keep⟩ := elf_matches.2.elf solana run
    refine ⟨z, solana, halts, rc, keep fun i m spec hm hs _ _ => ?_⟩
    obtain ⟨_, _, done⟩ := run_eq run
    cases i with
    | succ i => cases hm
    | zero =>
      cases hs
      rw [done]
      decide +kernel

/-! ## All of it, about the bytes -/

/-- For the ELF `cert.elfBytes`, whose SHA-256 is the one in the certificate: its `.text` and `.rodata` are `text`
and `rodata`, the promise holds of every step they make, and they do make a successful one. -/
theorem bytes_addsTen :
    CertificateSHA256Chunks.sha256Hex cert.elfBytes = cert.expectedSha256Hex ∧
      verifyCertifiedElfBytes cert.elfBytes text rodata = .ok () ∧
      (∀ d : Deployment, d.entrypoint = helperCertFixtureEntry →
        AddsTen (ElfStep text rodata (certRodataBase cert) d)) ∧
      ∃ z, ElfRan text rodata (certRodataBase cert) chain metas [] ByteArray.empty Pubkey.zero
        defaultCpiHandler [] (fun _ _ => none) z :=
  ⟨CertificateSHA256Chunks.sha256Hex_eq_of_trace cert.shaTrace cert.hHex, elf_matches.1, elf_addsTen, elf_runs⟩

end LeanSVM.Svm.ElfStepExample

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Svm.ElfStepExample."
