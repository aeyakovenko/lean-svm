import LeanSVM.Svm.ElfStep
import LeanSVM.Verify.Hygiene

/-!
# Every program: `CertifiedElf` carries steps, attempts and calls over to the ELF (`lean-svm#173`)
-/

set_option autoImplicit false

namespace LeanSVM.Svm

open LeanSVM LeanSVM.SBPF.AssembleSound LeanSVM.Compiler LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.ExecutionContract LeanSVM.Verify

/-! ## 1. The committed chain depends on account memory only -/

/-- Where a slot of an account is, and how much room it has. -/
theorem slot_room {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {data : ByteArray}
    (bounds : AgaveTxBounds c metas signers data) {i : Nat} {spec : SerializedAccSpec}
    (get : (txAccSpecs c metas signers)[i]? = some spec) (first : spec.isDup = false) :
    ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i).toNat ∧
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i).toNat + 88 + spec.dataLen.toNat +
        MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 := by
  have hv := serializeTx_valid_input c metas signers data default bounds.1 bounds.2.1 bounds.2.2
  obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp get
  have hp := hv.accPtr_toNat (Nat.le_of_lt hi)
  have htot := accOffsetNat_add_stride_le_total hi
  have hslot := hv.slotsValid i hi
  unfold ValidAccSlot at hslot
  rw [hget] at hslot htot
  simp only [first, Bool.false_eq_true, ↓reduceIte] at hslot
  have hstride := (accStride_bounds spec.dataLen hslot.2.2.2.2.2.2.2.2).1
  have hsize : spec.stride = (spec.dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
    simp only [SerializedAccSpec.stride, first, Bool.false_eq_true, ↓reduceIte]
  have hinc : MAX_PERMITTED_DATA_INCREASE.toNat = ABI.maxPermittedDataIncrease.toNat := rfl
  have htx := bounds.2.2
  rw [← hsize] at hstride
  omega

private theorem add_toNat (p : Ptr) (k : UInt64) (fits : p.toNat + k.toNat < 2 ^ 64) :
    (p + k).toNat = p.toNat + k.toNat := by
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt fits]

/-- The length word of a slot is the same in two states that agree on account memory. -/
private theorem length_word {s1 s2 : SvmState} (same : AccMemEq s1 s2) {p : Ptr}
    (above : ACC_MEM_LO.toNat ≤ p.toNat) (fits : p.toNat + 88 < 2 ^ 64) :
    s1.readU64 (p + ABI.accDataLenOffset) = s2.readU64 (p + ABI.accDataLenOffset) := by
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have hp := add_toNat p ABI.accDataLenOffset (by omega)
  exact same.readU64 (by omega) (by omega)

private theorem readChainAcct_congr {s1 s2 : SvmState} (same : AccMemEq s1 s2) (key : Pubkey) (exec : Bool)
    {p : Ptr} {room : Nat} (above : ACC_MEM_LO.toNat ≤ p.toNat) (fits : p.toNat + 88 + room < 2 ^ 64)
    (small : (s1.readU64 (p + ABI.accDataLenOffset)).toNat ≤ room) :
    readChainAcctFromSlot s1 key p exec = readChainAcctFromSlot s2 key p exec := by
  have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have owner : readPubkey s1 (AccountView.ownerPtr p) = readPubkey s2 (AccountView.ownerPtr p) := by
    have hp : (AccountView.ownerPtr p).toNat = p.toNat + 40 := add_toNat p ABI.accOwnerOffset (by omega)
    exact same.readPubkey (by omega) (by omega)
  have lamports : s1.readU64 (p + ABI.accLamportsOffset) = s2.readU64 (p + ABI.accLamportsOffset) := by
    have hp := add_toNat p ABI.accLamportsOffset (by omega)
    exact same.readU64 (by omega) (by omega)
  have len := length_word same above (by omega : p.toNat + 88 < 2 ^ 64)
  have bytes : ∀ n, n ≤ room →
      readByteArray s1 (AccountView.dataPtr p) n = readByteArray s2 (AccountView.dataPtr p) n := by
    intro n le
    have hd : (AccountView.dataPtr p).toNat = p.toNat + 88 := add_toNat p ABI.accDataOffset (by omega)
    unfold readByteArray
    congr 1
    apply congrArg
    funext i
    have hi := i.isLt
    have hk : (UInt64.ofNat i.val).toNat = i.val := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have ha := add_toNat (AccountView.dataPtr p) (UInt64.ofNat i.val) (by omega)
    exact same _ (by omega)
  unfold readChainAcctFromSlot
  simp only [owner, lamports, ← len, bytes _ small]

private theorem commitIxAcctsGo_congr {s1 s2 : SvmState} (all : List TxAccMeta) (specs : List SerializedAccSpec) :
    ∀ (ms : List TxAccMeta) (idx : Nat) (ss : List SerializedAccSpec) (acc : Pubkey → Option ChainAcct),
      (∀ k m spec, ms[k]? = some m → ss[k]? = some spec → metaIsWritable all m.key = true → spec.isDup = false →
        readChainAcctFromSlot s1 m.key (accPtr ACC_MEM_LO specs (idx + k)) (spec.isExecutable != 0) =
          readChainAcctFromSlot s2 m.key (accPtr ACC_MEM_LO specs (idx + k)) (spec.isExecutable != 0)) →
      commitIxAcctsGo all specs s1 idx ms ss acc = commitIxAcctsGo all specs s2 idx ms ss acc := by
  intro ms
  induction ms with
  | nil =>
    intros
    rfl
  | cons m ms ih =>
    intro idx ss acc same
    cases ss with
    | nil => rfl
    | cons spec ss =>
      have tail : ∀ acc, commitIxAcctsGo all specs s1 (idx + 1) ms ss acc =
          commitIxAcctsGo all specs s2 (idx + 1) ms ss acc := fun acc =>
        ih (idx + 1) ss acc fun k m' spec' hm hs hw hd => by
          have h := same (k + 1) m' spec' hm hs hw hd
          rwa [show idx + (k + 1) = idx + 1 + k by omega] at h
      unfold commitIxAcctsGo
      by_cases writes : (metaIsWritable all m.key && !spec.isDup) = true
      · have h := writes
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
        have here := same 0 m spec rfl rfl h.1 h.2
        rw [Nat.add_zero] at here
        simp only [writes, ↓reduceIte, here]
        exact tail _
      · simp only [writes, Bool.false_eq_true, ↓reduceIte]
        exact tail _

/-- Two final states that agree on account memory have the same `LengthsOk`. -/
theorem LengthsOk.congr {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {data : ByteArray}
    (bounds : AgaveTxBounds c metas signers data) {s1 s2 : SvmState} (same : AccMemEq s1 s2)
    (ok : LengthsOk c metas signers s1) : LengthsOk c metas signers s2 := by
  intro i m spec hm hs hd
  have room := slot_room bounds hs hd
  rw [← length_word same room.1 (by omega)]
  exact ok i m spec hm hs hd

/-- Nor whether Solana accepts it, if they made the same calls. -/
theorem _root_.LeanSVM.Verify.EndAccepted.congr {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {data : ByteArray}
    (bounds : AgaveTxBounds c metas signers data) {s1 s2 : SvmState} (same : AccMemEq s1 s2)
    (calls : s1.cpiCalls = s2.cpiCalls) (ok : LengthsOk c metas signers s1) {program : Pubkey}
    (accepted : EndAccepted c metas signers program s1) : EndAccepted c metas signers program s2 := by
  intro slot listed first
  have at_ := List.mem_zipIdx' listed
  have pair : (metas.zip (txAccSpecs c metas signers))[slot.2]? = some slot.1 :=
    List.getElem?_eq_some_iff.mpr ⟨at_.1, at_.2.symm⟩
  obtain ⟨hm, hs⟩ := List.getElem?_zip_eq_some.mp pair
  have room := slot_room bounds hs first
  have read := readChainAcct_congr same slot.1.1.key false (room := slot.1.2.dataLen.toNat +
    MAX_PERMITTED_DATA_INCREASE.toNat) room.1 (by omega) (ok slot.2 _ _ hm hs first)
  rw [← calls, ← read]
  exact accepted slot listed first

theorem commitIx_congr {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {data : ByteArray}
    (bounds : AgaveTxBounds c metas signers data) {s1 s2 : SvmState} (same : AccMemEq s1 s2)
    (ok : LengthsOk c metas signers s1) : commitIx c metas signers s1 = commitIx c metas signers s2 := by
  have accts : commitIxAcctsGo metas (txAccSpecs c metas signers) s1 0 metas (txAccSpecs c metas signers) c.accts =
      commitIxAcctsGo metas (txAccSpecs c metas signers) s2 0 metas (txAccSpecs c metas signers) c.accts := by
    refine commitIxAcctsGo_congr _ _ _ 0 _ _ fun k m spec hm hs _ hd => ?_
    rw [Nat.zero_add]
    have room := slot_room bounds hs hd
    exact readChainAcct_congr same _ _ (room := spec.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat)
      room.1 (by omega) (ok k m spec hm hs hd)
  unfold commitIx
  simp only [accts]

/-! ## 2. One instruction, both ways -/

variable {so : ByteArray} {entry : Ptr → SolanaM Unit}

/-- A successful run of the ELF is a successful run of the program, with the same calls and the same chain. -/
theorem CertifiedElf.source (same : CertifiedElf so entry) {c metas signers data progId cpi linked returns z}
    (ran : ElfRan so c metas signers data progId cpi linked returns z) :
    ∃ post, entry ACC_MEM_LO (instrStart c metas signers data progId cpi linked returns) = .ok () post ∧
      post.cpiCalls = z.finalHost.cpiCalls ∧ EndAccepted c metas signers progId post ∧
      commitIx c metas signers post = commitIx c metas signers (machineSvmState z) := by
  cases run : entry ACC_MEM_LO (instrStart c metas signers data progId cpi linked returns) with
  | err code post =>
    exact absurd ran.succeeded (same.err _ _ _ _ _ _ _ _ _ _ _ ran.solana run ran.runs)
  | ok u post =>
    obtain ⟨z', halts, _, mem, calls⟩ := same.ok _ _ _ _ _ _ _ _ _ ran.solana run
    obtain rfl := rawMachineHalts_deterministic _ _ _ _ _ halts ran.runs
    exact ⟨post, rfl, calls.symm, ran.accepted.congr ran.solana.bounds mem calls ran.lengths,
      (commitIx_congr ran.solana.bounds mem ran.lengths).symm⟩

/-- A successful run of the program is a successful run of the ELF. -/
theorem CertifiedElf.elf (same : CertifiedElf so entry) {c metas signers data progId cpi linked returns post}
    (solana : SolanaFacts progId cpi linked returns c metas signers data)
    (run : entry ACC_MEM_LO (instrStart c metas signers data progId cpi linked returns) = .ok () post) :
    ∃ z, RawMachineHalts (elfText so) (elfRodata so)
        (elfInput so (instrStart c metas signers data progId cpi linked returns)) z ∧
      z.retCode = 0 ∧ z.finalHost.cpiCalls = post.cpiCalls ∧
      (LengthsOk c metas signers (machineSvmState z) →
        commitIx c metas signers post = commitIx c metas signers (machineSvmState z)) ∧
      (LengthsOk c metas signers post → LengthsOk c metas signers (machineSvmState z)) ∧
      (LengthsOk c metas signers post → EndAccepted c metas signers progId post →
        EndAccepted c metas signers progId (machineSvmState z)) := by
  obtain ⟨z, halts, rc, mem, calls⟩ := same.ok _ _ _ _ _ _ _ _ _ solana run
  exact ⟨z, halts, rc, calls, fun ok => (commitIx_congr solana.bounds mem ok).symm,
    fun ok => ok.congr solana.bounds mem.symm,
    fun ok accepted => accepted.congr solana.bounds mem.symm calls.symm ok⟩

/-! ## 3. The four theorems -/

theorem elfStep_sound : ElfStepSoundStatement := by
  intro so d same c e c' step
  cases step with
  | @ours metas signers data cpi linked returns z signed ran =>
    obtain ⟨post, run, calls, accepted, commit⟩ := same.source ran
    rw [← commit]
    exact EntryStep.ours ran.solana.policy signed ran.solana.bounds ran.solana.unlinked run calls accepted
  | other notOurs rules sameClock => exact EntryStep.other notOurs rules sameClock

theorem elfStep_complete : ElfStepCompleteStatement := by
  intro so d same c metas signers data cpi linked returns post solana signed run lengths accepted
  obtain ⟨z, halts, rc, calls, commit, keep, holds⟩ := same.elf solana run
  have ok := keep lengths
  rw [commit ok, ← calls]
  exact ElfStep.ours signed ⟨solana, halts, rc, ok, holds lengths accepted⟩

theorem elf_attempt : ElfAttemptStatement := by
  intro so entry op n same d
  have start : d.start = instrStart d.c d.metas d.sg d.ix d.pid d.cpi d.linked d.returns := rfl
  refine ⟨fun z ran => ?_, fun ok sees => ?_⟩
  · obtain ⟨post, run, calls, accepted, commit⟩ := same.source ran
    rw [← start] at run
    refine ⟨⟨post, run, accepted⟩, ?_, ?_⟩
    · unfold Attempt.calls
      rw [d.result_of_run run accepted]
      exact calls
    · unfold Attempt.committed
      rw [d.result_of_run run accepted]
      exact commit
  · obtain ⟨post, run, accepted⟩ := ok
    obtain ⟨z, halts, rc, calls, commit, _⟩ := same.elf ⟨d.policy, d.unlinked, sees, d.fits⟩ (start ▸ run)
    refine ⟨z, start ▸ halts, rc, ?_, fun lengths => ?_⟩
    · unfold Attempt.calls
      rw [d.result_of_run run accepted]
      exact calls
    · unfold Attempt.committed
      rw [d.result_of_run run accepted]
      exact commit lengths

/-- A history of the ELF is a history of the program, so what holds after every history of the program holds after
every history of the ELF. -/
theorem elf_history {d : Deployment} (same : CertifiedElf so d.entrypoint) {c c' : Chain}
    {entries : List TxEntry} (run : HistoryPath (ElfStep so d) c entries c') :
    HistoryPath (EntryStep d) c entries c' := by
  induction run with
  | nil c => exact .nil c
  | entry step _ ih => exact .entry (elfStep_sound _ d same _ _ _ step) ih
  | reap _ ih => exact .reap ih
  | time slot accts _ ih => exact .time slot accts ih

/-- A chain that the ELF can be in is `Reached` by the program. -/
theorem elf_reached {d : Deployment} (same : CertifiedElf so d.entrypoint)
    (notSystem : d.progId ≠ systemProgId) {c₀ c : Chain} (new : StartsNew d.progId c₀)
    {history : List TxEntry} (run : HistoryPath (ElfStep so d) c₀ history c) :
    Reached d.entrypoint d c :=
  ⟨rfl, notSystem, c₀, history, new, elf_history same run⟩

theorem elf_callee : ElfCalleeStatement := by
  intro so entry same program data accounts c c' ran
  obtain ⟨inner, linked, returns, signers, ix, z, bytes, signs, ran, rfl⟩ := ran
  obtain ⟨post, run, _, accepted, commit⟩ := same.source ran
  exact ⟨inner, linked, returns, signers, ix, post, ran.solana.policy, ran.solana.unlinked, bytes, signs,
    ran.solana.bounds, run, accepted, commit.symm⟩

end LeanSVM.Svm

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Svm.slot_room"
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Svm.commitIx_congr"
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Svm.elfStep_sound"
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Svm.elfStep_complete"
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Svm.elf_attempt"
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Svm.elf_callee"
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Svm.elf_history"
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Svm.elf_reached"
