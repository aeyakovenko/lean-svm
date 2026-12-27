import LeanSVM.Verify.CpiSafeFrame
import LeanSVM.Verify.VerifiedCpiHandler

/-!
# A declared token transfer runs the same under the guard (`lean-svm#173`)

`SplTransferCall.run`, signed by a transaction signer or by an address of the program, as a step after the writes:
`spl_guarded`. A handler with `after := splAfter payment`, with the transfer under an `if`, or with a close behind it
(`guardedAfter_then`, `closeTo_blind`) takes it as the `after` of any entry. Besides the accounts that stand, the
premises are numbers.
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace LeanSVM.Verify.CpiSafeSpl

open LeanSVM.Verify.CpiSafeSeeds LeanSVM.Verify.DslPdaExt

open LeanSVM LeanSVM.Verify LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Compiler LeanSVM.Compiler.CpiClear LeanSVM.Compiler.CpiContract LeanSVM.Compiler.CpiSafe
open LeanSVM.Compiler.LowerStackCell LeanSVM.Compiler.CompileProofs
open LeanSVM.Verify.CpiInvokeClear LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.CpiSafeBound LeanSVM.Verify.CpiSafeRaw
open LeanSVM.Verify.CpiSafeEntry LeanSVM.Verify.CpiSafePda LeanSVM.Verify.CpiSafeFrame LeanSVM.Verify.Query

variable [GuardCode] {C : Clear}

/-- The bytes of stack a token transfer takes at most: the seeds, and the frame of the shared function. -/
def splNeed : Nat := 104 + 344

/-! ## The shared function, written out -/

open LeanSVM.CPI in
/-- The text of the shared function of `CPI`, which is private there: the same, so equal to it by unfolding. -/
private def execText (tokProg : AccountView) (accs4Ptr : Ptr)
    (amount : UInt64) (decimals : UInt8) (signersPtr : Ptr) : SolanaM Unit := do
  let source    ← inputAddr (← loadU64 accs4Ptr 0) (ABI.accDataLenOffset + 8)
  let mint      ← inputAddr (← loadU64 accs4Ptr 8) (ABI.accDataLenOffset + 8)
  let dest      ← inputAddr (← loadU64 accs4Ptr 16) (ABI.accDataLenOffset + 8)
  let authority ← inputAddr (← loadU64 accs4Ptr 24) (ABI.accDataLenOffset + 8)
  let buf ← stackAlloc 344
  let metas := buf + 40
  let infos := buf + 104
  let data  := buf + 328
  storeU8  data 0 12
  storeU64 data 1 amount
  storeU8  data 9 decimals
  writeMeta metas        source    1 0
  writeMeta (metas + 16) mint      0 0
  writeMeta (metas + 32) dest      1 0
  writeMeta (metas + 48) authority 0 1
  writeAccountInfo infos         source
  writeAccountInfo (infos + 56)  mint
  writeAccountInfo (infos + 112) dest
  writeAccountInfo (infos + 168) authority
  writeInstruction buf (AccountView.keyPtr tokProg) metas 4 data 10
  let signersLen : UInt64 := if signersPtr == 0 then 0 else 1
  let rc ← sysInvokeSignedC buf infos 4 signersPtr signersLen
  SolanaM.require (rc == 0) rc

/-- The same with the tables as `marshalLayout`. -/
private def execBody (tokProg : AccountView) (accs4 : Ptr) (amount : UInt64) (decimals : UInt8) (signers : Ptr) :
    SolanaM Unit :=
  loadU64 accs4 0 >>= fun w => inputAddr w (ABI.accDataLenOffset + 8) >>= fun source =>
  loadU64 accs4 8 >>= fun w => inputAddr w (ABI.accDataLenOffset + 8) >>= fun mint =>
  loadU64 accs4 16 >>= fun w => inputAddr w (ABI.accDataLenOffset + 8) >>= fun dest =>
  loadU64 accs4 24 >>= fun w => inputAddr w (ABI.accDataLenOffset + 8) >>= fun authority =>
  stackAlloc 344 >>= fun buf =>
    (storeU8 (buf + 328) 0 12 >>= fun _ => storeU64 (buf + 328) 1 amount >>= fun _ =>
      storeU8 (buf + 328) 9 decimals) >>= fun _ =>
    marshalLayout .metasFirst
      (CpiBufLayout.mk buf (buf + 40) (buf + 104)
        [(source, 1, 0), (mint, 0, 0), (dest, 1, 0), (authority, 0, 1)] [source, mint, dest, authority] signers
        (if signers == 0 then 0 else 1)) tokProg ⟨buf + 328, 10⟩ >>= fun _ =>
    sysInvokeSignedC buf (buf + 104) 4 signers (if signers == 0 then 0 else 1) >>= fun rc =>
    SolanaM.require (rc == 0) rc >>= fun _ => pure ()

/-- The seeds and the signer table behind the four pointers. -/
private def seedStores (a4 : Ptr) (tag : UInt32) (seed : Ptr) (bump : UInt8) : SolanaM Unit :=
  storeU32 (a4 + 32) 0 tag >>= fun _ => storeU8 (a4 + 32) 4 bump >>= fun _ =>
  storeU64 (a4 + 40) 0 (a4 + 32) >>= fun _ => storeU64 (a4 + 40) 8 4 >>= fun _ =>
  storeU64 (a4 + 40) 16 seed >>= fun _ => storeU64 (a4 + 40) 24 32 >>= fun _ =>
  storeU64 (a4 + 40) 32 (a4 + 32 + 4) >>= fun _ => storeU64 (a4 + 40) 40 1 >>= fun _ =>
  storeU64 (a4 + 88) 0 (a4 + 40) >>= fun _ => storeU64 (a4 + 88) 8 3

/-- The group that signs with the seeds behind the four pointers shows nothing private. -/
private theorem seeds_kept {a4 seed : Ptr} {tag : UInt32} {bump : UInt8} {s t : SvmState}
    (floor : AllocBound.frameTop callDepthCpi ≤ a4.toNat) (top : a4.toNat + 104 ≤ stackCell.toNat)
    (low : ACC_MEM_LO.toNat ≤ seed.toNat) (fits : seed.toNat + 32 ≤ 2 ^ 64)
    (run : seedStores a4 tag seed bump s = .ok () t) : SeedsKept a4 t.mem (a4 + 88) 1 := by
  have cell : stackCell.toNat + 8 < 2 ^ 64 := by decide
  have written : seedStores a4 tag seed bump s = .ok () (writeU64Table a4 40
      [a4 + 32, 4, seed, 32, a4 + 36, 1, a4 + 40, 3] ((s.writeU32 (a4 + 32) tag).writeU8 (a4 + 36) bump)) := by
    unfold seedStores
    simp only [Bind.bind, SolanaM.bind, storeU64, storeU32, storeU8, rawStoreU64, rawStoreU32, rawStoreU8,
      UInt64.add_zero, UInt64.add_assoc]
    rfl
  rw [written] at run
  obtain ⟨-, rfl⟩ := SvmStep.ok.inj run
  have at32 : (a4 + 32).toNat = a4.toNat + 32 := u64_add_ofNat_toNat_noWrap (k := 32) (by omega)
  have at36 : (a4 + 36).toNat = a4.toNat + 36 := u64_add_ofNat_toNat_noWrap (k := 36) (by omega)
  refine words_kept a4 40 (by decide) _ [(a4 + 32, 4), (seed, 32), (a4 + 36, 1)] _ 3 rfl rfl (by decide) floor
    (by simp only [List.length_cons, List.length_nil]; omega) (fun i h => ?_) rfl rfl (fun e h => ?_)
  · match i, h with
    | 0, _ => exact ⟨rfl, rfl⟩
    | 1, _ => exact ⟨rfl, rfl⟩
    | 2, _ => exact ⟨rfl, rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact shown_stack (by decide) (by omega) (by change (a4 + 32).toNat + 4 ≤ _; omega)
    · exact shown_input (by decide) low fits
    · exact shown_stack (by decide) (by omega) (by change (a4 + 36).toNat + 1 ≤ _; omega)

private theorem transfer_eq (tokProg source mint dest authority : AccountView) (amount : UInt64) (decimals : UInt8) :
    CPI.tokenTransferChecked tokProg source mint dest authority amount decimals =
      (stackAlloc 32 >>= fun a4 =>
        (storeU64 a4 0 source >>= fun _ => storeU64 a4 8 mint >>= fun _ => storeU64 a4 16 dest >>= fun _ =>
          storeU64 a4 24 authority) >>= fun _ => execText tokProg a4 amount decimals 0) := by
  unfold CPI.tokenTransferChecked
  simp only [bind_assoc]
  rfl

private theorem signed_eq (tokProg source mint dest authority : AccountView) (amount : UInt64) (decimals : UInt8)
    (tag : UInt32) (seed : Ptr) (bump : UInt8) :
    CPI.tokenTransferCheckedSigned tokProg source mint dest authority amount decimals tag seed bump =
      (stackAlloc 104 >>= fun a4 =>
        (storeU64 a4 0 source >>= fun _ => storeU64 a4 8 mint >>= fun _ => storeU64 a4 16 dest >>= fun _ =>
          storeU64 a4 24 authority) >>= fun _ =>
        seedStores a4 tag seed bump >>= fun _ =>
        execText tokProg a4 amount decimals (a4 + 88)) := by
  unfold CPI.tokenTransferCheckedSigned seedStores
  simp only [bind_assoc]
  rfl

private theorem text_eq (tokProg : AccountView) (accs4 : Ptr) (amount : UInt64) (decimals : UInt8) (signers : Ptr) :
    execText tokProg accs4 amount decimals signers = execBody tokProg accs4 amount decimals signers := by
  unfold execText execBody marshalLayout
  simp only [writeMetasList, writeInfosList, bind_assoc, bind_pure_unit, UInt64.add_assoc, UInt64.reduceAdd]
  rfl

/-- The addresses inside a frame of the stack. -/
private theorem field {buf : Ptr} {k : UInt64} (top : buf.toNat + k.toNat ≤ stackCell.toNat) :
    (buf + k).toNat = buf.toNat + k.toNat := by
  have := stackCell.toNat_lt
  have small : stackCell.toNat + 1 < 2 ^ 64 := by decide
  exact add_toNat (by omega)

private theorem inputAddr_quiet (p room : UInt64) : CpiSafeBound.Quiet (inputAddr p room) := by
  unfold inputAddr
  exact CpiSafeBound.Quiet.bind (require_quiet _ _) fun _ =>
    CpiSafeBound.Quiet.bind (require_quiet _ _) fun _ => CpiSafeBound.Quiet.pure _

/-- The call, when the four account pointers are stored at `a4`. -/
private theorem exec_same (covers : ∀ m inv, Seen cpiPriv m inv → C m inv) {accs : List AccountView} {s : SvmState}
    (holds : Holds accs s) {tokProg source mint dest authority : AccountView} {a4 : Ptr} {amount : UInt64}
    {decimals : UInt8} {signers : Ptr} (tokIn : tokProg ∈ accs) (sourceIn : source ∈ accs) (mintIn : mint ∈ accs)
    (destIn : dest ∈ accs) (authorityIn : authority ∈ accs)
    (r0 : s.readU64 (a4 + 0) = source) (r8 : s.readU64 (a4 + 8) = mint) (r16 : s.readU64 (a4 + 16) = dest)
    (r24 : s.readU64 (a4 + 24) = authority)
    (room : AllocBound.frameTop callDepthCpi + 344 ≤ s.stackSp.toNat)
    (seeds : SeedsKept s.stackSp s.mem signers (if signers == 0 then 0 else 1)) :
    Same C (execText tokProg a4 amount decimals signers) s := by
  have load : ∀ (off v : Ptr) (next : Ptr → SolanaM Unit), s.readU64 (a4 + off) = v → v ∈ accs →
      Same C (next v) s →
      Same C (loadU64 a4 off >>= fun w => inputAddr w (ABI.accDataLenOffset + 8) >>= next) s := by
    intro off v next read member rest
    refine quiet_bind (loadU64_quiet _) fun got t run _ => ?_
    have same : SvmStep.ok (s.readU64 (a4 + off)) s = SvmStep.ok got t := run
    obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj same
    rw [read]
    refine quiet_bind (inputAddr_quiet _ _) fun got t run _ => ?_
    have input := holds.input v member
    obtain ⟨cs, -, room, -⟩ := input.recorded
    have fits : v.toNat + (ABI.accDataLenOffset + 8).toNat < 2 ^ 64 := by
      change v.toNat + 88 < 2 ^ 64
      have grow : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
      omega
    rw [inputAddr_ok input.low fits] at run
    obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj run
    exact rest
  rw [text_eq]
  unfold execBody
  refine load 0 source _ r0 sourceIn (load 8 mint _ r8 mintIn (load 16 dest _ r16 destIn
    (load 24 authority _ r24 authorityIn ?_)))
  have cell := holds.stack
  have top : stackCell.toNat + 8 ≤ ACC_MEM_LO.toNat := by decide
  refine frame_same covers holds 344 (by decide) room
    (stores := fun buf => storeU8 (buf + 328) 0 12 >>= fun _ => storeU64 (buf + 328) 1 amount >>= fun _ =>
      storeU8 (buf + 328) 9 decimals)
    (L := fun buf => CpiBufLayout.mk buf (buf + 40) (buf + 104)
      [(source, 1, 0), (mint, 0, 0), (dest, 1, 0), (authority, 0, 1)] [source, mint, dest, authority] signers
      (if signers == 0 then 0 else 1))
    (ix := fun buf => ⟨buf + 328, 10⟩) tokIn (fun buf nat => ?_) (fun buf nat => ?keeps) (fun _ _ => seeds)
    (fun _ _ _ => same_blind (Blind.pure _) _)
  case keeps =>
    have h344 : (344 : UInt64).toNat = 344 := rfl
    have cellSmall : stackCell.toNat + 1 < 2 ^ 64 := by decide
    have a328 : (buf + 328).toNat = buf.toNat + 328 := field (by change buf.toNat + 328 ≤ _; omega)
    have data : ∀ k : UInt64, k.toNat ≤ 16 → (buf + 328 + k).toNat = buf.toNat + 328 + k.toNat := fun k le => by
      rw [field (buf := buf + 328) (by omega), a328]
    have d0 := data 0 (by decide)
    have d1 := data 1 (by decide)
    have d9 := data 9 (by decide)
    have n0 : (0 : UInt64).toNat = 0 := rfl
    have n1 : (1 : UInt64).toNat = 1 := rfl
    have n9 : (9 : UInt64).toNat = 9 := rfl
    exact (keeps_store8 (by omega)).bind fun _ => (keeps_store64 (by omega) (by omega)).bind fun _ =>
      keeps_store8 (by omega)
  have h344 : (344 : UInt64).toNat = 344 := rfl
  have at_ : ∀ k : UInt64, k.toNat ≤ 344 → (buf + k).toNat = buf.toNat + k.toNat := fun k le =>
    field (by omega)
  have n40 : (40 : UInt64).toNat = 40 := rfl
  have n104 : (104 : UInt64).toNat = 104 := rfl
  have n328 : (328 : UInt64).toNat = 328 := rfl
  have a40 : (buf + 40).toNat = buf.toNat + 40 := at_ 40 (by decide)
  have a104 : (buf + 104).toNat = buf.toNat + 104 := at_ 104 (by decide)
  have a328 : (buf + 328).toNat = buf.toNat + 328 := at_ 328 (by decide)
  have data : ∀ k : UInt64, k.toNat ≤ 16 → (buf + 328 + k).toNat = buf.toNat + 328 + k.toNat := fun k le => by
    rw [field (buf := buf + 328) (by omega), a328]
  have d0 := data 0 (by decide)
  have d1 := data 1 (by decide)
  have d9 := data 9 (by decide)
  have n0 : (0 : UInt64).toNat = 0 := rfl
  have n1 : (1 : UInt64).toNat = 1 := rfl
  have n9 : (9 : UInt64).toNat = 9 := rfl
  have h10 : (10 : UInt64).toNat = 10 := rfl
  have hi : stackCell.toNat ≤ STACK_MEM_HI.toNat := by decide
  refine ⟨(storeU8_quiet _ _ _).bind fun _ => (storeU64_quiet _ _ _).bind fun _ => storeU8_quiet _ _ _,
    (scratch_store8 (by omega)).bind fun _ => (scratch_store64 (by omega)).bind fun _ => scratch_store8 (by omega),
    ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨Nat.le_refl _, ?_⟩, ?_, ?_, by omega, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [List.length_cons, List.length_nil, a40, a104] <;> omega
  · intro e h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> assumption
  · intro a h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> assumption
  · change buf.toNat ≤ (buf + 328).toNat
    omega
  · change (buf + 328).toNat + (10 : UInt64).toNat ≤ _
    omega

/-! ## The two forms of authority -/

/-- Stores above the four pointers leave them. -/
private def Spares (a4 : Ptr) {α : Type} (act : SolanaM α) : Prop :=
  ∀ s v t, act s = .ok v t → ∀ x : Ptr, x.toNat < a4.toNat + 32 → t.mem x = s.mem x

private theorem Spares.bind {a4 : Ptr} {α β : Type} {act : SolanaM α} {next : α → SolanaM β} (first : Spares a4 act)
    (rest : ∀ v, Spares a4 (next v)) : Spares a4 (act >>= next) := fun s w t run x low => by
  obtain ⟨v, u, one, two⟩ := (bind_ok_iff ..).mp run
  exact (rest v _ _ _ two x low).trans (first _ _ _ one x low)

private theorem spares_store64 {a4 p off v : Ptr} (high : a4.toNat + 32 ≤ (p + off).toNat)
    (fits : (p + off).toNat + 8 ≤ ACC_MEM_LO.toNat) : Spares a4 (storeU64 p off v) := fun s _ _ run x low => by
  cases run
  have top : ACC_MEM_LO.toNat < 2 ^ 63 := by decide
  exact LeanSVM.Verify.MemBytes.writeU64_mem_outside _ _ _ _ (by omega) (Or.inl (by omega))

private theorem spares_store32 {a4 p off : Ptr} {v : UInt32} (high : a4.toNat + 32 ≤ (p + off).toNat)
    (fits : (p + off).toNat + 4 ≤ ACC_MEM_LO.toNat) : Spares a4 (storeU32 p off v) := fun s _ _ run x low => by
  cases run
  have top : ACC_MEM_LO.toNat < 2 ^ 63 := by decide
  have four : (4 : UInt64).toNat = 4 := rfl
  exact mem_writeU32_outside s (p + off) x v (by omega) fun h => by
    have := h.1
    omega

private theorem spares_store8 {a4 p off : Ptr} {v : UInt8} (high : a4.toNat + 32 ≤ (p + off).toNat) :
    Spares a4 (storeU8 p off v) := fun s _ _ run x low => by
  cases run
  unfold SvmState.writeU8
  dsimp only
  split
  · next same =>
    have same' : x = p + off := by simpa using same
    subst same'
    omega
  · rfl

private theorem scratch_run {α : Type} {act : SolanaM α} {s t : SvmState} {v : α} (run : act s = .ok v t)
    (scratch : Scratch act) : Stays s t := scratch _ _ _ run

private theorem spares_run {a4 : Ptr} {α : Type} {act : SolanaM α} {s t : SvmState} {v : α} (run : act s = .ok v t)
    (spares : Spares a4 act) : ∀ x : Ptr, x.toNat < a4.toNat + 32 → t.mem x = s.mem x := spares _ _ _ run

private theorem seeds_quiet (a4 : Ptr) (tag : UInt32) (seed : Ptr) (bump : UInt8) :
    CpiSafeBound.Quiet (seedStores a4 tag seed bump) := by
  unfold seedStores
  exact (storeU32_quiet _ _ _).bind fun _ => (storeU8_quiet _ _ _).bind fun _ => (storeU64_quiet _ _ _).bind fun _ =>
    (storeU64_quiet _ _ _).bind fun _ => (storeU64_quiet _ _ _).bind fun _ => (storeU64_quiet _ _ _).bind fun _ =>
    (storeU64_quiet _ _ _).bind fun _ => (storeU64_quiet _ _ _).bind fun _ => (storeU64_quiet _ _ _).bind fun _ =>
    storeU64_quiet _ _ _

/-- The addresses the seed stores write. -/
private theorem seeds_at {a4 : Ptr} (top : a4.toNat + 104 ≤ stackCell.toNat) {base k : UInt64}
    (le : base.toNat + k.toNat + 8 ≤ 104) : (a4 + base + k).toNat = a4.toNat + base.toNat + k.toNat := by
  have one : (a4 + base).toNat = a4.toNat + base.toNat := field (by omega)
  rw [field (buf := a4 + base) (by omega), one]

private theorem seeds_scratch {a4 : Ptr} (top : a4.toNat + 104 ≤ stackCell.toNat) (tag : UInt32) (seed : Ptr)
    (bump : UInt8) : Scratch (seedStores a4 tag seed bump) ∧ Spares a4 (seedStores a4 tag seed bump) := by
  have cellTop : stackCell.toNat + 8 ≤ ACC_MEM_LO.toNat := by decide
  have at_ : ∀ base k : UInt64, base.toNat + k.toNat + 8 ≤ 104 →
      (a4 + base + k).toNat + 8 ≤ ACC_MEM_LO.toNat ∧
        (32 ≤ base.toNat + k.toNat → a4.toNat + 32 ≤ (a4 + base + k).toNat) := fun base k le => by
    rw [seeds_at top le]
    omega
  have h32 : ∀ base k : UInt64, base.toNat + k.toNat + 8 ≤ 104 → 32 ≤ base.toNat + k.toNat →
      ∀ v, Scratch (storeU64 (a4 + base) k v) ∧ Spares a4 (storeU64 (a4 + base) k v) := fun base k le high v =>
    ⟨scratch_store64 (at_ base k le).1, spares_store64 ((at_ base k le).2 high) (at_ base k le).1⟩
  have word := at_ 32 0 (by decide)
  have one := at_ 32 4 (by decide)
  have both : ∀ {α β : Type} {act : SolanaM α} {next : α → SolanaM β}, Scratch act ∧ Spares a4 act →
      (∀ v, Scratch (next v) ∧ Spares a4 (next v)) → Scratch (act >>= next) ∧ Spares a4 (act >>= next) :=
    fun first rest => ⟨first.1.bind fun v => (rest v).1, first.2.bind fun v => (rest v).2⟩
  unfold seedStores
  refine both ⟨scratch_store32 (by omega), spares_store32 (word.2 (by decide)) (by omega)⟩ fun _ => ?_
  refine both ⟨scratch_store8 (by omega), spares_store8 (one.2 (by decide))⟩ fun _ => ?_
  refine both (h32 40 0 (by decide) (by decide) _) fun _ => ?_
  refine both (h32 40 8 (by decide) (by decide) _) fun _ => ?_
  refine both (h32 40 16 (by decide) (by decide) _) fun _ => ?_
  refine both (h32 40 24 (by decide) (by decide) _) fun _ => ?_
  refine both (h32 40 32 (by decide) (by decide) _) fun _ => ?_
  refine both (h32 40 40 (by decide) (by decide) _) fun _ => ?_
  refine both (h32 88 0 (by decide) (by decide) _) fun _ => ?_
  exact h32 88 8 (by decide) (by decide) _

/-- The four stores of the account pointers: they stay in the stack, and the pointers can be read back. -/
private theorem pointers {a4 source mint dest authority : Ptr} {s t : SvmState}
    (top : a4.toNat + 32 ≤ stackCell.toNat)
    (run : (storeU64 a4 0 source >>= fun _ => storeU64 a4 8 mint >>= fun _ => storeU64 a4 16 dest >>= fun _ =>
      storeU64 a4 24 authority) s = .ok () t) :
    Stays s t ∧ t.readU64 (a4 + 0) = source ∧ t.readU64 (a4 + 8) = mint ∧ t.readU64 (a4 + 16) = dest ∧
      t.readU64 (a4 + 24) = authority := by
  have cellTop : stackCell.toNat + 8 ≤ ACC_MEM_LO.toNat := by decide
  have small : ACC_MEM_LO.toNat < 2 ^ 63 := by decide
  have n0 : (0 : UInt64).toNat = 0 := rfl
  have n8 : (8 : UInt64).toNat = 8 := rfl
  have n16 : (16 : UInt64).toNat = 16 := rfl
  have n24 : (24 : UInt64).toNat = 24 := rfl
  have p0 : (a4 + 0).toNat = a4.toNat := by
    rw [UInt64.add_zero]
  have p8 : (a4 + 8).toNat = a4.toNat + 8 := field (by omega)
  have p16 : (a4 + 16).toNat = a4.toNat + 16 := field (by omega)
  have p24 : (a4 + 24).toNat = a4.toNat + 24 := field (by omega)
  have stays : Stays s t := ((scratch_store64 (by omega)).bind fun _ => (scratch_store64 (by omega)).bind fun _ =>
    (scratch_store64 (by omega)).bind fun _ => scratch_store64 (by omega)) _ _ _ run
  have shape : t = (((s.writeU64 (a4 + 0) source).writeU64 (a4 + 8) mint).writeU64 (a4 + 16) dest).writeU64
      (a4 + 24) authority := by
    cases run
    rfl
  subst shape
  have skip : ∀ (u : SvmState) (w r v : Ptr), w.toNat + 8 ≤ 2 ^ 64 → r.toNat + 8 ≤ 2 ^ 64 →
      (r.toNat + 8 ≤ w.toNat ∨ w.toNat + 8 ≤ r.toNat) → (u.writeU64 w v).readU64 r = u.readU64 r :=
    fun u w r v a b c => LeanSVM.Verify.MemBytes.readU64_writeU64_disj u w r v a b c
  refine ⟨stays, ?_, ?_, ?_, ?_⟩
  · rw [skip _ _ _ _ (by omega) (by omega) (by omega), skip _ _ _ _ (by omega) (by omega) (by omega),
      skip _ _ _ _ (by omega) (by omega) (by omega), LeanSVM.Verify.MemBytes.readU64_writeU64_self]
  · rw [skip _ _ _ _ (by omega) (by omega) (by omega), skip _ _ _ _ (by omega) (by omega) (by omega),
      LeanSVM.Verify.MemBytes.readU64_writeU64_self]
  · rw [skip _ _ _ _ (by omega) (by omega) (by omega), LeanSVM.Verify.MemBytes.readU64_writeU64_self]
  · rw [LeanSVM.Verify.MemBytes.readU64_writeU64_self]

/-- **The declared token transfer**, signed or not, as a step after the writes. -/
theorem spl_guarded (covers : ∀ m inv, Seen cpiPriv m inv → C m inv) {n : Nat} {α β : Type}
    (spl : SplTransferCall (Fin n) α β) {top : Ptr} (cell : top.toNat ≤ stackCell.toNat)
    (stack : AllocBound.frameTop callDepthCpi + splNeed ≤ top.toNat) (a : α) (b : β) (p : Query.Cursor (Fin n)) :
    GuardedAfter C top p (spl.run a b p) := by
  intro s standing
  change Same C (spl.programs.check (p.slot spl.tokProg) >>= fun _ => spl.send a b p) s
  have checked : CpiSafeBound.Quiet (spl.programs.check (p.slot spl.tokProg)) := by
    cases spl.programs with
    | classic =>
      change CpiSafeBound.Quiet (CPI.checkTokenProg (p.slot spl.tokProg))
      unfold CPI.checkTokenProg loadU64
      exact (loadU64_quiet _).bind fun _ => (loadU64_quiet _).bind fun _ => (loadU64_quiet _).bind fun _ =>
        (loadU64_quiet _).bind fun _ => require_quiet _ _
    | tokenOr2022 =>
      change CpiSafeBound.Quiet (CPI.checkTokenOr2022Prog (p.slot spl.tokProg))
      unfold CPI.checkTokenOr2022Prog loadU64
      exact (loadU64_quiet _).bind fun _ => (loadU64_quiet _).bind fun _ => (loadU64_quiet _).bind fun _ =>
        (loadU64_quiet _).bind fun _ => require_quiet _ _
  refine quiet_bind checked fun _ t ran _ => ?_
  have tSame : t = s := by
    rw [VerifiedCpiHandler.TokenPrograms.check_eq] at ran
    split at ran
    · exact (SvmStep.ok.inj ran).2.symm
    · cases ran
  subst t
  have holds := standing.holds cell
  have room : AllocBound.frameTop callDepthCpi + 448 ≤ s.stackSp.toNat := by
    rw [standing.stack]
    exact stack
  have topCell := holds.stack
  have cellTop : stackCell.toNat + 8 ≤ ACC_MEM_LO.toNat := by decide
  have floorLow : STACK_MEM_LO.toNat ≤ AllocBound.frameTop callDepthCpi := by decide
  obtain ⟨F, hF⟩ : ∃ F, F = AllocBound.frameTop callDepthCpi := ⟨_, rfl⟩
  rw [← hF] at room
  have alloc_at : ∀ (k : UInt64) (buf : Ptr) (u : SvmState), ((k + 7) &&& 0xfffffffffffffff8) = k →
      k.toNat ≤ 104 → stackAlloc k s = .ok buf u → u = { s with stackSp := buf } ∧
        buf.toNat + k.toNat = s.stackSp.toNat := by
    intro k buf u aligned le run
    obtain ⟨at_, same⟩ := (stackAlloc_ok_iff ..).mp run
    rw [aligned] at at_
    have eq : buf.toNat = s.stackSp.toNat - k.toNat := by
      rw [at_]
      exact UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega))
    refine ⟨same, by omega⟩
  unfold SplTransferCall.send
  cases auth : spl.auth with
  | signer who =>
    dsimp only
    rw [transfer_eq]
    refine quiet_bind (stackAlloc_quiet _) fun a4 u alloc _ => ?_
    have h32 : (32 : UInt64).toNat = 32 := rfl
    obtain ⟨rfl, at_⟩ := alloc_at 32 a4 u (by decide) (by decide) alloc
    refine quiet_bind ((storeU64_quiet _ _ _).bind fun _ => (storeU64_quiet _ _ _).bind fun _ =>
      (storeU64_quiet _ _ _).bind fun _ => storeU64_quiet _ _ _) fun _ v stored _ => ?_
    obtain ⟨stays, r0, r8, r16, r24⟩ := pointers (by omega) stored
    have held : Holds ((List.finRange _).map p.slot) v :=
      holds.of_same stays.input stays.slots (by
        rw [stays.stack]
        change a4.toNat ≤ _
        omega)
    have vSp : v.stackSp = a4 := stays.stack
    refine exec_same covers held (by simp) (by simp) (by simp) (by simp) (by simp)
      r0 r8 r16 r24 (by rw [vSp, ← hF]; omega) (by simpa using SeedsKept.none v.stackSp v.mem 0)
  | pda who tag seedAcct bump =>
    dsimp only
    rw [signed_eq]
    refine quiet_bind (stackAlloc_quiet _) fun a4 u alloc _ => ?_
    have h104 : (104 : UInt64).toNat = 104 := rfl
    obtain ⟨rfl, at_⟩ := alloc_at 104 a4 u (by decide) (by decide) alloc
    refine quiet_bind ((storeU64_quiet _ _ _).bind fun _ => (storeU64_quiet _ _ _).bind fun _ =>
      (storeU64_quiet _ _ _).bind fun _ => storeU64_quiet _ _ _) fun _ v stored _ => ?_
    obtain ⟨stays, r0, r8, r16, r24⟩ := pointers (by omega) stored
    refine quiet_bind (seeds_quiet _ _ _ _) fun _ w seeded _ => ?_
    have both := seeds_scratch (a4 := a4) (by omega) tag (AccountView.keyPtr (p.slot seedAcct)) (bump a)
    have low : Stays v w := both.1 _ _ _ seeded
    have spare : ∀ x : Ptr, x.toNat < a4.toNat + 32 → w.mem x = v.mem x := both.2 _ _ _ seeded
    have kept : ∀ off : UInt64, off.toNat ≤ 24 → w.readU64 (a4 + off) = v.readU64 (a4 + off) := fun off le => by
      have here : (a4 + off).toNat = a4.toNat + off.toNat := field (by omega)
      refine LeanSVM.Verify.MemBytes.readU64_congr fun k small => spare _ ?_
      have : (a4 + off + UInt64.ofNat k).toNat = a4.toNat + off.toNat + k := by
        rw [u64_add_ofNat_toNat_noWrap (by have := stackCell.toNat_lt; omega), here]
      omega
    have held : Holds ((List.finRange _).map p.slot) w :=
      holds.of_same (fun x h => (low.input x h).trans (stays.input x h)) (low.slots.trans stays.slots) (by
        rw [low.stack, stays.stack]
        change a4.toNat ≤ _
        omega)
    have wSp : w.stackSp = a4 := low.stack.trans stays.stack
    have keyAt := standing.account seedAcct
    have keyNat : (AccountView.keyPtr (p.slot seedAcct)).toNat = (p.slot seedAcct).toNat + 8 := by
      obtain ⟨_, _, high, _⟩ := keyAt.recorded
      exact u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
    have group : SeedsKept w.stackSp w.mem (a4 + 88) (if a4 + 88 == 0 then 0 else 1) := by
      have room104 : a4.toNat + 104 ≤ stackCell.toNat := by
        have := standing.stack
        have := congrArg UInt64.toNat this
        omega
      have at88 : (a4 + 88).toNat = a4.toNat + 88 := field (by change a4.toNat + 88 ≤ _; omega)
      have nonzero : (a4 + 88 == 0) = false := beq_false_of_ne fun h => by
        rw [h] at at88
        change 0 = _ at at88
        omega
      rw [nonzero, wSp]
      obtain ⟨_, _, high, _⟩ := keyAt.recorded
      have := keyAt.low
      exact seeds_kept (by omega) (by omega) (by omega) (by omega) seeded
    refine exec_same covers held (by simp) (by simp) (by simp) (by simp) (by simp)
      ((kept 0 (by decide)).trans r0) ((kept 8 (by decide)).trans r8) ((kept 16 (by decide)).trans r16)
      ((kept 24 (by decide)).trans r24) (by rw [wSp, ← hF]; omega) group

end LeanSVM.Verify.CpiSafeSpl

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CpiSafeSpl."
