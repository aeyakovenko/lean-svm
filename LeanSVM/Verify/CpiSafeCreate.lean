import LeanSVM.Verify.CpiSafePda
import LeanSVM.Verify.CpiSafeRaw
import LeanSVM.Verify.CreateHandlerForm
import LeanSVM.Verify.DslCreateRecordRent
import LeanSVM.Verify.DslCreateRecordRun
import LeanSVM.Verify.OfferCallFrame

/-!
# A creation runs the same under the guard (`lean-svm#173`)

`Handler.createEntry` checks the address, reads the clock, runs the handler's reads, checks and writes, and then makes
the three calls of the System program. All that the program owes the certificate here follows from the handler's `safe`
and `bounded`, as `createEntry_runsSame` shows.
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace LeanSVM.Verify.CpiSafeCreate

open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslCreateRecord
open LeanSVM.Compiler LeanSVM.Compiler.CpiClear LeanSVM.Compiler.CpiContract LeanSVM.Compiler.CpiSafe
open LeanSVM.Compiler.LowerStackCell LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.CompileProofs
open LeanSVM.Verify.CpiInvokeClear LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.CpiSafeBound LeanSVM.Verify.CpiSafeRaw
open LeanSVM.Verify.CpiSafeParse LeanSVM.Verify.CpiSafeEntry LeanSVM.Verify.Query LeanSVM.Verify.Handler
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.CpiSafePda

variable [GuardCode] {C : Clear}

/-! ## What the stores of a helper leave -/

/-- Only stack memory changed: the account input, the record and the stack pointer are as before. -/
private structure Stays (s t : SvmState) : Prop where
  stack : t.stackSp = s.stackSp
  slots : t.callerSlots = s.callerSlots
  input : ∀ a : Ptr, ACC_MEM_LO.toNat ≤ a.toNat → t.mem a = s.mem a

private theorem Stays.refl (s : SvmState) : Stays s s := ⟨rfl, rfl, fun _ _ => rfl⟩

private theorem Stays.trans {s t u : SvmState} (a : Stays s t) (b : Stays t u) : Stays s u :=
  ⟨b.stack.trans a.stack, b.slots.trans a.slots, fun x h => (b.input x h).trans (a.input x h)⟩

/-- A step that only writes below the account input. -/
private def Scratch {α : Type} (act : SolanaM α) : Prop := ∀ s a t, act s = .ok a t → Stays s t

private theorem Scratch.bind {α β : Type} {act : SolanaM α} {next : α → SolanaM β} (first : Scratch act)
    (rest : ∀ a, Scratch (next a)) : Scratch (act >>= next) := fun s b t run => by
  obtain ⟨a, u, one, two⟩ := (bind_ok_iff ..).mp run
  exact (first _ _ _ one).trans (rest a _ _ _ two)

private theorem scratch_store64 {p off v : UInt64} (low : (p + off).toNat + 8 ≤ ACC_MEM_LO.toNat) :
    Scratch (storeU64 p off v) := fun s _ _ run => by
  cases run
  have top : ACC_MEM_LO.toNat < 2 ^ 63 := by decide
  exact ⟨rfl, rfl, fun x high => LeanSVM.Verify.MemBytes.writeU64_mem_outside _ _ _ _ (by omega)
    (Or.inr (by omega))⟩

private theorem scratch_store32 {p off : UInt64} {v : UInt32} (low : (p + off).toNat + 4 ≤ ACC_MEM_LO.toNat) :
    Scratch (storeU32 p off v) := fun s _ _ run => by
  cases run
  have top : ACC_MEM_LO.toNat < 2 ^ 63 := by decide
  have four : (4 : UInt64).toNat = 4 := rfl
  exact ⟨rfl, rfl, fun x high => mem_writeU32_outside s (p + off) x v (by omega) fun h => by
    have := h.2
    omega⟩

private theorem scratch_rawStore64 {p v : UInt64} (low : p.toNat + 8 ≤ ACC_MEM_LO.toNat) :
    Scratch (rawStoreU64 p v) := fun s _ _ run => by
  cases run
  have top : ACC_MEM_LO.toNat < 2 ^ 63 := by decide
  exact ⟨rfl, rfl, fun x high => LeanSVM.Verify.MemBytes.writeU64_mem_outside _ _ _ _ (by omega)
    (Or.inr (by omega))⟩

private theorem scratch_load (p : UInt64) : Scratch (rawLoadU64 p) := fun s _ _ run => by
  cases run
  exact .refl s

private theorem scratch_copy {dst src : Ptr} (low : dst.toNat + 32 ≤ ACC_MEM_LO.toNat) :
    Scratch (pubkeyCopy dst src) := by
  have top : ACC_MEM_LO.toNat < 2 ^ 63 := by decide
  have at_ : ∀ k : UInt64, k.toNat ≤ 24 → (dst + k).toNat = dst.toNat + k.toNat := fun k h =>
    add_toNat (by omega)
  have a8 := at_ 8 (by decide)
  have a16 := at_ 16 (by decide)
  have a24 := at_ 24 (by decide)
  have n8 : (8 : UInt64).toNat = 8 := rfl
  have n16 : (16 : UInt64).toNat = 16 := rfl
  have n24 : (24 : UInt64).toNat = 24 := rfl
  unfold pubkeyCopy
  exact (scratch_load _).bind fun _ => (scratch_rawStore64 (by omega)).bind fun _ =>
    (scratch_load _).bind fun _ => (scratch_rawStore64 (by omega)).bind fun _ =>
    (scratch_load _).bind fun _ => (scratch_rawStore64 (by omega)).bind fun _ =>
    (scratch_load _).bind fun _ => scratch_rawStore64 (by omega)

private theorem copy_quiet (dst src : Ptr) : CpiSafeBound.Quiet (pubkeyCopy dst src) := by
  have store : ∀ p v, CpiSafeBound.Quiet (rawStoreU64 p v) := fun p v => by
    have same : rawStoreU64 p v = storeU64 p 0 v := by
      unfold storeU64
      rw [UInt64.add_zero]
    rw [same]
    exact storeU64_quiet _ _ _
  unfold pubkeyCopy
  exact (loadU64_quiet _).bind fun _ => (store _ _).bind fun _ => (loadU64_quiet _).bind fun _ =>
    (store _ _).bind fun _ => (loadU64_quiet _).bind fun _ => (store _ _).bind fun _ =>
    (loadU64_quiet _).bind fun _ => store _ _

/-! ## One call of the System program -/

/-- How much lower the stack may be after a step, and no higher. -/
def Lowered (n : Nat) (s t : SvmState) : Prop :=
  s.stackSp.toNat ≤ t.stackSp.toNat + n ∧ t.stackSp.toNat ≤ s.stackSp.toNat

theorem Lowered.trans {n m : Nat} {s t u : SvmState} (a : Lowered n s t) (b : Lowered m t u) :
    Lowered (n + m) s u := by
  unfold Lowered at *
  omega

/-- A frame of `n` bytes, the stores of the instruction data, the tables and one call. -/
private theorem frame_same (covers : ∀ m inv, Seen (CellByte true) m inv → C m inv) {accs : List AccountView}
    {s : SvmState} (holds : Holds accs s) (n : UInt64) (aligned : ((n + 7) &&& 0xfffffffffffffff8) = n)
    (room : n.toNat ≤ s.stackSp.toNat) {stores : Ptr → SolanaM Unit} {order : CpiMarshalOrder}
    {L : Ptr → CpiBufLayout} {program : AccountView} {ix : Ptr → ByteSlice} {next : SolanaM Unit}
    (programIn : program ∈ accs)
    (laid : ∀ buf : Ptr, buf.toNat + n.toNat = s.stackSp.toNat → CpiSafeBound.Quiet (stores buf) ∧
      Scratch (stores buf) ∧ (L buf).Fits buf s.stackSp ∧ (∀ e ∈ (L buf).entries, e.1 ∈ accs) ∧
      (∀ a ∈ (L buf).views, a ∈ accs) ∧ (ix buf).ptr.toNat + (ix buf).len.toNat ≤ s.stackSp.toNat)
    (rest : ∀ w, Holds accs w → Lowered n.toNat s w → Same C next w) :
    Same C (stackAlloc n >>= fun buf => stores buf >>= fun _ => marshalLayout order (L buf) program (ix buf) >>= fun _ =>
      sysInvokeSignedC (L buf).ixPtr (L buf).infosPtr (UInt64.ofNat (L buf).views.length) (L buf).groups
        (L buf).count >>= fun rc => SolanaM.require (rc == 0) rc >>= fun _ => next) s := by
  refine quiet_bind (stackAlloc_quiet n) fun buf t alloc slots => ?_
  obtain ⟨at_, rfl⟩ := (stackAlloc_ok_iff ..).mp alloc
  rw [aligned] at at_
  have nat : buf.toNat + n.toNat = s.stackSp.toNat := by
    rw [at_, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 room)]
    omega
  obtain ⟨quiet, scratch, fit, entries, views, data⟩ := laid buf nat
  have cell := holds.stack
  refine quiet_bind quiet fun _ u stored _ => ?_
  have stays := scratch _ _ _ stored
  have held : Holds accs u := holds.of_same stays.input stays.slots (by
    rw [stays.stack]
    change buf.toNat ≤ _
    omega)
  refine call_then covers (accs := accs) (t := u) (lo := buf) (hi := s.stackSp) held fit stays.stack cell programIn
    entries views (by omega) fun rc w holdsW sp _ => ?_
  refine quiet_bind (require_quiet _ _) fun _ v required _ => ?_
  have same : v = w := by
    unfold SolanaM.require at required
    split at required
    · injection required with _ h
      exact h.symm
    · cases required
  subst same
  refine rest v holdsW ?_
  unfold Lowered
  rw [sp]
  omega

/-! ## The three calls -/

private theorem transfer_eq (system from_ to_ : AccountView) (amount : UInt64) (next : SolanaM Unit) :
    (CPI.systemTransfer system from_ to_ amount >>= fun _ => next) =
      (stackAlloc 200 >>= fun buf => (storeU32 (buf + 184) 0 2 >>= fun _ => storeU64 (buf + 184) 4 amount) >>= fun _ =>
        marshalLayout .metasFirst
          { ixPtr := buf, metasPtr := buf + 40, infosPtr := buf + 72, entries := [(from_, 1, 1), (to_, 1, 0)],
            views := [from_, to_] } system ⟨buf + 184, 12⟩ >>= fun _ =>
        sysInvokeSignedC buf (buf + 72) 2 0 0 >>= fun rc => SolanaM.require (rc == 0) rc >>= fun _ => next) := by
  unfold CPI.systemTransfer marshalLayout
  simp only [writeMetasList, writeInfosList, bind_assoc, pure_bind]
  rfl

private theorem allocate_eq (system account : AccountView) (space : UInt64) (signers : Ptr) (next : SolanaM Unit) :
    (cpiExecAllocate system account space signers >>= fun _ => next) =
      (stackAlloc 128 >>= fun buf => (storeU32 (buf + 112) 0 8 >>= fun _ => storeU64 (buf + 112) 4 space) >>= fun _ =>
        marshalLayout .metasFirst
          { ixPtr := buf, metasPtr := buf + 40, infosPtr := buf + 56, entries := [(account, 1, 1)],
            views := [account], groups := signers, count := 1 } system ⟨buf + 112, 12⟩ >>= fun _ =>
        sysInvokeSignedC buf (buf + 56) 1 signers 1 >>= fun rc => SolanaM.require (rc == 0) rc >>= fun _ => next) := by
  unfold cpiExecAllocate marshalLayout
  simp only [writeMetasList, writeInfosList, bind_assoc, pure_bind]
  rfl

private theorem assign_eq (system account : AccountView) (owner signers : Ptr) (next : SolanaM Unit) :
    (cpiExecAssign system account owner signers >>= fun _ => next) =
      (stackAlloc 152 >>= fun buf => (storeU32 (buf + 112) 0 1 >>= fun _ => pubkeyCopy (buf + 112 + 4) owner) >>= fun _ =>
        marshalLayout .metasFirst
          { ixPtr := buf, metasPtr := buf + 40, infosPtr := buf + 56, entries := [(account, 1, 1)],
            views := [account], groups := signers, count := 1 } system ⟨buf + 112, 36⟩ >>= fun _ =>
        sysInvokeSignedC buf (buf + 56) 1 signers 1 >>= fun rc => SolanaM.require (rc == 0) rc >>= fun _ => next) := by
  unfold cpiExecAssign marshalLayout
  simp only [writeMetasList, writeInfosList, bind_assoc, pure_bind]
  rfl

/-- The addresses inside a frame of the stack. -/
private theorem inside {buf : Ptr} {n k : Nat} (top : buf.toNat + n ≤ stackCell.toNat) (le : k ≤ n)
    (_small : k < 2 ^ 64) : (buf + UInt64.ofNat k).toNat = buf.toNat + k := by
  have := stackCell.toNat_lt
  exact u64_add_ofNat_toNat_noWrap (by omega)

private theorem transfer_same (covers : ∀ m inv, Seen (CellByte true) m inv → C m inv) {accs : List AccountView}
    {s : SvmState} (holds : Holds accs s) {system from_ to_ : AccountView} {amount : UInt64} {next : SolanaM Unit}
    (systemIn : system ∈ accs) (fromIn : from_ ∈ accs) (toIn : to_ ∈ accs) (room : 200 ≤ s.stackSp.toNat)
    (rest : ∀ w, Holds accs w → Lowered 200 s w → Same C next w) :
    Same C (CPI.systemTransfer system from_ to_ amount >>= fun _ => next) s := by
  rw [transfer_eq]
  have cell := holds.stack
  have top : stackCell.toNat + 8 ≤ ACC_MEM_LO.toNat := by decide
  refine frame_same covers holds 200 (by decide) room
    (stores := fun buf => storeU32 (buf + 184) 0 2 >>= fun _ => storeU64 (buf + 184) 4 amount)
    (L := fun buf => CpiBufLayout.mk buf (buf + 40) (buf + 72) [(from_, 1, 1), (to_, 1, 0)] [from_, to_] 0 0)
    (ix := fun buf => ⟨buf + 184, 12⟩) systemIn (fun buf nat => ?_) rest
  have h200 : (200 : UInt64).toNat = 200 := rfl
  have at_ : ∀ k : Nat, k ≤ 200 → (buf + UInt64.ofNat k).toNat = buf.toNat + k := fun k le =>
    inside (n := 200) (by omega) le (by omega)
  have a40 : (buf + 40).toNat = buf.toNat + 40 := at_ 40 (by decide)
  have a72 : (buf + 72).toNat = buf.toNat + 72 := at_ 72 (by decide)
  have a184 : (buf + 184).toNat = buf.toNat + 184 := at_ 184 (by decide)
  have a188 : (buf + 184 + 4).toNat = buf.toNat + 188 := by
    rw [UInt64.add_assoc]
    exact at_ 188 (by decide)
  have a0 : (buf + 184 + 0).toNat = buf.toNat + 184 := by
    rw [UInt64.add_zero]
    exact a184
  have h12 : (12 : UInt64).toNat = 12 := rfl
  have hi : stackCell.toNat ≤ STACK_MEM_HI.toNat := by decide
  refine ⟨(storeU32_quiet _ _ _).bind fun _ => storeU64_quiet _ _ _, (scratch_store32 (by omega)).bind fun _ => scratch_store64 (by omega), ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨Nat.le_refl _, ?_⟩, ?_, ?_, by omega, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [List.length_cons, List.length_nil, a40, a72] <;> omega
  · intro e h
    rcases List.mem_cons.1 h with rfl | h
    · exact fromIn
    · rcases List.mem_singleton.1 h with rfl
      exact toIn
  · intro a h
    rcases List.mem_cons.1 h with rfl | h
    · exact fromIn
    · rcases List.mem_singleton.1 h with rfl
      exact toIn
  · change (buf + 184).toNat + (12 : UInt64).toNat ≤ _
    omega

private theorem allocate_same (covers : ∀ m inv, Seen (CellByte true) m inv → C m inv) {accs : List AccountView}
    {s : SvmState} (holds : Holds accs s) {system account : AccountView} {space : UInt64} {signers : Ptr}
    {next : SolanaM Unit} (systemIn : system ∈ accs) (accountIn : account ∈ accs) (room : 128 ≤ s.stackSp.toNat)
    (rest : ∀ w, Holds accs w → Lowered 128 s w → Same C next w) :
    Same C (cpiExecAllocate system account space signers >>= fun _ => next) s := by
  rw [allocate_eq]
  have cell := holds.stack
  have top : stackCell.toNat + 8 ≤ ACC_MEM_LO.toNat := by decide
  refine frame_same covers holds 128 (by decide) room
    (stores := fun buf => storeU32 (buf + 112) 0 8 >>= fun _ => storeU64 (buf + 112) 4 space)
    (L := fun buf => CpiBufLayout.mk buf (buf + 40) (buf + 56) [(account, 1, 1)] [account] signers 1)
    (ix := fun buf => ⟨buf + 112, 12⟩) systemIn (fun buf nat => ?_) rest
  have h128 : (128 : UInt64).toNat = 128 := rfl
  have at_ : ∀ k : Nat, k ≤ 128 → (buf + UInt64.ofNat k).toNat = buf.toNat + k := fun k le =>
    inside (n := 128) (by omega) le (by omega)
  have a40 : (buf + 40).toNat = buf.toNat + 40 := at_ 40 (by decide)
  have a56 : (buf + 56).toNat = buf.toNat + 56 := at_ 56 (by decide)
  have a112 : (buf + 112).toNat = buf.toNat + 112 := at_ 112 (by decide)
  have a116 : (buf + 112 + 4).toNat = buf.toNat + 116 := by
    rw [UInt64.add_assoc]
    exact at_ 116 (by decide)
  have a0 : (buf + 112 + 0).toNat = buf.toNat + 112 := by
    rw [UInt64.add_zero]
    exact a112
  have h12 : (12 : UInt64).toNat = 12 := rfl
  have hi : stackCell.toNat ≤ STACK_MEM_HI.toNat := by decide
  refine ⟨(storeU32_quiet _ _ _).bind fun _ => storeU64_quiet _ _ _, (scratch_store32 (by omega)).bind fun _ => scratch_store64 (by omega), ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨Nat.le_refl _, ?_⟩, ?_, ?_, by omega, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [List.length_cons, List.length_nil, a40, a56] <;> omega
  · intro e h
    rcases List.mem_singleton.1 h with rfl
    exact accountIn
  · intro a h
    rcases List.mem_singleton.1 h with rfl
    exact accountIn
  · change (buf + 112).toNat + (12 : UInt64).toNat ≤ _
    omega

private theorem assign_same (covers : ∀ m inv, Seen (CellByte true) m inv → C m inv) {accs : List AccountView}
    {s : SvmState} (holds : Holds accs s) {system account : AccountView} {owner signers : Ptr}
    {next : SolanaM Unit} (systemIn : system ∈ accs) (accountIn : account ∈ accs) (room : 152 ≤ s.stackSp.toNat)
    (rest : ∀ w, Holds accs w → Lowered 152 s w → Same C next w) :
    Same C (cpiExecAssign system account owner signers >>= fun _ => next) s := by
  rw [assign_eq]
  have cell := holds.stack
  have top : stackCell.toNat + 8 ≤ ACC_MEM_LO.toNat := by decide
  refine frame_same covers holds 152 (by decide) room
    (stores := fun buf => storeU32 (buf + 112) 0 1 >>= fun _ => pubkeyCopy (buf + 112 + 4) owner)
    (L := fun buf => CpiBufLayout.mk buf (buf + 40) (buf + 56) [(account, 1, 1)] [account] signers 1)
    (ix := fun buf => ⟨buf + 112, 36⟩) systemIn (fun buf nat => ?_) rest
  have h152 : (152 : UInt64).toNat = 152 := rfl
  have at_ : ∀ k : Nat, k ≤ 152 → (buf + UInt64.ofNat k).toNat = buf.toNat + k := fun k le =>
    inside (n := 152) (by omega) le (by omega)
  have a40 : (buf + 40).toNat = buf.toNat + 40 := at_ 40 (by decide)
  have a56 : (buf + 56).toNat = buf.toNat + 56 := at_ 56 (by decide)
  have a112 : (buf + 112).toNat = buf.toNat + 112 := at_ 112 (by decide)
  have a116 : (buf + 112 + 4).toNat = buf.toNat + 116 := by
    rw [UInt64.add_assoc]
    exact at_ 116 (by decide)
  have a0 : (buf + 112 + 0).toNat = buf.toNat + 112 := by
    rw [UInt64.add_zero]
    exact a112
  have h36 : (36 : UInt64).toNat = 36 := rfl
  have hi : stackCell.toNat ≤ STACK_MEM_HI.toNat := by decide
  refine ⟨(storeU32_quiet _ _ _).bind fun _ => copy_quiet _ _, (scratch_store32 (by omega)).bind fun _ =>
    scratch_copy (by omega), ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨Nat.le_refl _, ?_⟩, ?_, ?_, by omega, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [List.length_cons, List.length_nil, a40, a56] <;> omega
  · intro e h
    rcases List.mem_singleton.1 h with rfl
    exact accountIn
  · intro a h
    rcases List.mem_singleton.1 h with rfl
    exact accountIn
  · change (buf + 112).toNat + (36 : UInt64).toNat ≤ _
    omega

/-! ## The other steps of a creation -/

private theorem rentMinimum_quiet (space : UInt64) (bound : space ≤ 10240) :
    CpiSafeBound.Quiet (rentMinimum space bound) := by
  have rent : ∀ buf, CpiSafeBound.Quiet (getRent buf) := fun buf g c s => by
    change sysGetRent buf _ = patch g c (sysGetRent buf s)
    unfold sysGetRent
    split
    · rfl
    · split
      · rfl
      · change SvmStep.ok 0 (({ s with cpiHandler := g, callerSlots := c } : SvmState).writeBytes buf s.rent.toBytes) = _
        rw [writeBytes_patch]
        rfl
  unfold rentMinimum
  refine (stackAlloc_quiet _).bind fun buf => (rent _).bind fun rc => (require_quiet _ _).bind fun _ => ?_
  unfold loadU64
  refine (loadU64_quiet _).bind fun rate => (loadU64_quiet _).bind fun threshold =>
    (require_quiet _ _).bind fun _ => ?_
  split
  · exact Quiet.pure _
  · exact (require_quiet _ _).bind fun _ => Quiet.pure _

private theorem creatable_quiet (system payer target : AccountView) :
    CpiSafeBound.Quiet (requireCreatable system payer target) := by
  have flag : ∀ a, CpiSafeBound.Quiet (AccountView.isWritable a) := fun a => by
    intro g c s
    rfl
  have length : CpiSafeBound.Quiet (AccountView.dataLen target) := fun _ _ _ => rfl
  have system_ : CpiSafeBound.Quiet (CPI.checkSystemProg system) := by
    unfold CPI.checkSystemProg loadU64
    exact (loadU64_quiet _).bind fun _ => (loadU64_quiet _).bind fun _ => (loadU64_quiet _).bind fun _ =>
      (loadU64_quiet _).bind fun _ => require_quiet _ _
  have unowned : CpiSafeBound.Quiet (systemOwned target) := by
    unfold systemOwned
    exact (loadU64_quiet _).bind fun _ => (loadU64_quiet _).bind fun _ => (loadU64_quiet _).bind fun _ =>
      (loadU64_quiet _).bind fun _ => Quiet.pure _
  unfold requireCreatable
  exact system_.bind fun _ => (flag _).bind fun _ => (flag _).bind fun _ => (require_quiet _ _).bind fun _ =>
    (pubkeyEq_quiet _ _).bind fun _ => (require_quiet _ _).bind fun _ => length.bind fun _ =>
    unowned.bind fun _ => require_quiet _ _

private theorem emit_blind_words (words : LeanSVM.Writes) (p : Ptr) : Blind (words.emit p (pure ())) := by
  have all : ∀ l : List (UInt64 × UInt64), Blind (wordStores p l (pure ())) := fun l => by
    induction l with
    | nil => exact Blind.pure _
    | cons f rest ih =>
      obtain ⟨o, v⟩ := f
      exact (quiet_blind (storeU64_quiet _ _ _)).bind fun _ => ih
  rw [words.valid]
  exact all _

/-- **The creation step**: the payer's signature, the seeds, the Rent sysvar, the three calls and the first contents. -/
private theorem create_same (covers : ∀ m inv, Seen (CellByte true) m inv → C m inv) {ι α β : Type}
    (create : CreateCall ι α β) (signer : PdaSigner ι) (v : α) (slot : UInt64) (new : β) (p : Query.Cursor ι)
    {accs : List AccountView} {s : SvmState} (holds : Holds accs s) (systemIn : p.slot create.system ∈ accs)
    (payerIn : p.slot create.payer ∈ accs) (accountIn : p.slot create.address.account ∈ accs)
    (top : s.stackSp = STACK_MEM_HI - 184) :
    Same C (create.run signer v slot new p >>= fun _ => pure ()) s := by
  have shape : (create.run signer v slot new p >>= fun _ => (pure () : SolanaM Unit)) =
      (AccountView.isSigner (p.slot create.payer) >>= fun signs =>
        SolanaM.require signs Err.missingRequiredSignature >>= fun _ => signer.write p >>= fun group =>
        rentMinimum create.size create.small >>= fun lamports =>
        requireCreatable (p.slot create.system) (p.slot create.payer) (p.slot create.address.account) >>= fun _ =>
        AccountView.lamports (p.slot create.address.account) >>= fun held =>
        if held < lamports then
          CPI.systemTransfer (p.slot create.system) (p.slot create.payer) (p.slot create.address.account)
            (lamports - held) >>= fun _ =>
          cpiExecAllocate (p.slot create.system) (p.slot create.address.account) create.size group >>= fun _ =>
          cpiExecAssign (p.slot create.system) (p.slot create.address.account) p.pid group >>= fun _ =>
          (create.contents v slot new signer.bump).emit (AccountView.dataPtr (p.slot create.address.account))
            (pure ()) >>= fun _ => pure ()
        else
          cpiExecAllocate (p.slot create.system) (p.slot create.address.account) create.size group >>= fun _ =>
          cpiExecAssign (p.slot create.system) (p.slot create.address.account) p.pid group >>= fun _ =>
          (create.contents v slot new signer.bump).emit (AccountView.dataPtr (p.slot create.address.account))
            (pure ()) >>= fun _ => pure ()) := by
    change ((AccountView.isSigner (p.slot create.payer) >>= fun signs =>
      SolanaM.require signs Err.missingRequiredSignature >>= fun _ => signer.write p >>= fun group =>
      allocateRentExempt (p.slot create.system) (p.slot create.payer) (p.slot create.address.account) p.pid
        create.size create.small group >>= fun _ =>
      (create.contents v slot new signer.bump).emit (AccountView.dataPtr (p.slot create.address.account))
        (pure ())) >>= fun _ => pure ()) = _
    unfold allocateRentExempt allocateRecord fundRecord
    simp only [bind_assoc]
    congr 1
    funext signs
    congr 1
    funext _
    congr 1
    funext group
    congr 1
    funext lamports
    congr 1
    funext _
    congr 1
    funext held
    split <;> simp only [pure_bind]
  rw [shape]
  have n184 : (STACK_MEM_HI - 184).toNat = 0x20003FFF8 - 184 := by decide
  obtain ⟨H, hH⟩ : ∃ H, H = STACK_MEM_HI.toNat := ⟨_, rfl⟩
  have hi : H = 0x20003FFF8 := hH.trans (by decide)
  have lo : STACK_MEM_LO.toNat = 0x200000000 := by decide
  have sp : s.stackSp.toNat = H - 184 := by rw [top, n184, hi]
  refine quiet_bind (fun _ _ _ => rfl) fun signs t0 signed _ => ?_
  obtain rfl : t0 = s := by cases signed; rfl
  refine quiet_bind (require_quiet _ _) fun _ t1 required _ => ?_
  obtain rfl : t1 = t0 := by
    unfold SolanaM.require at required
    split at required
    · injection required with _ h
      exact h.symm
    · cases required
  refine quiet_bind (signer_write_quiet (.checked signer) p) fun group t2 wrote slots2 => ?_
  obtain ⟨frame, run, shape2, above⟩ := signer.write_frame p t1 ⟨by omega, by rw [← hH]; omega⟩
  have wrote' : signer.write p t1 = .ok group t2 := wrote
  rw [run] at wrote'
  obtain ⟨_, rfl⟩ := SvmStep.ok.inj wrote' |> fun h => h
  have s160 : (t1.stackSp - 160).toNat = t1.stackSp.toNat - 160 :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by change 160 ≤ _; omega))
  have sp2 : frame.stackSp.toNat = H - 344 := by
    rw [shape2]
    change (t1.stackSp - 160).toNat = _
    omega
  have gap : H ≤ ACC_MEM_LO.toNat := by rw [hH]; decide
  have cell : stackCell.toNat = H := by rw [hH]; rfl
  have held2 : Holds accs frame := holds.of_same (fun a high => above a (by omega)) slots2 (by omega)
  refine quiet_bind (rentMinimum_quiet _ _) fun lamports t3 rent slots3 => ?_
  have aligned : frame.stackSp.toNat % 8 = 0 := by
    rw [sp2, hi]
  obtain ⟨-, -, sp3, -, mem3⟩ := rentMinimum_ok create.small ⟨by omega, by rw [← hH]; omega⟩ aligned rent
  have held3 : Holds accs t3 := held2.of_same (outside_stack mem3) slots3 (by omega)
  refine quiet_bind (creatable_quiet _ _ _) fun _ t4 creatable _ => ?_
  obtain rfl : t4 = t3 := (requireCreatable_ok creatable).1
  refine quiet_bind (fun _ _ _ => rfl) fun held t5 read _ => ?_
  obtain rfl : t5 = t4 := by cases read; rfl
  -- what follows the funding, from a state where the stack is high enough
  have rest : ∀ u : SvmState, Holds accs u → H - 1000 ≤ u.stackSp.toNat →
      Same C (cpiExecAllocate (p.slot create.system) (p.slot create.address.account) create.size group >>= fun _ =>
        cpiExecAssign (p.slot create.system) (p.slot create.address.account) p.pid group >>= fun _ =>
        (create.contents v slot new signer.bump).emit (AccountView.dataPtr (p.slot create.address.account))
          (pure ()) >>= fun _ => pure ()) u := by
    intro u heldU high
    refine allocate_same covers heldU systemIn accountIn (by omega) fun w heldW low => ?_
    unfold Lowered at low
    refine assign_same covers heldW systemIn accountIn (by omega) fun w' _ _ => ?_
    exact same_blind ((emit_blind_words _ _).bind fun _ => Blind.pure _) w'
  split
  · refine transfer_same covers held3 systemIn payerIn accountIn (by omega) fun w heldW low => ?_
    unfold Lowered at low
    exact rest w heldW (by omega)
  · exact rest _ held3 (by omega)

end LeanSVM.Verify.CpiSafeCreate

/-! ## The entry -/

namespace LeanSVM.Verify.CpiSafeCreate

open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslCreateRecord
open LeanSVM.Compiler LeanSVM.Compiler.CpiClear LeanSVM.Compiler.CpiContract LeanSVM.Compiler.CpiSafe
open LeanSVM.Compiler.LowerStackCell LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.CompileProofs
open LeanSVM.Verify.CpiInvokeClear LeanSVM.Verify.CpiSafeBound LeanSVM.Verify.CpiSafeRaw
open LeanSVM.Verify.CpiSafeParse LeanSVM.Verify.CpiSafeEntry LeanSVM.Verify.Query LeanSVM.Verify.Handler
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.CpiSafePda

/-- **A creation runs the same under the guard**, from the handler's `safe` and `bounded` alone. `noAfter`: the handler
declares nothing after the creation. -/
theorem createEntry_runsSame (C : Input → Clear)
    (covers : ∀ x m inv, Seen (CellByte true) m inv → C x m inv)
    {k n : Nat} {len : UInt64} {α β : Type} (create : CreateCall (Fin n) α β)
    (h : UInt64 → Handler k (Fin n) len α β) (small : n < 2 ^ 64)
    (safe : ∀ now, (h now).toUpdateN.Safe) (bounded : ∀ now, (h now).toUpdateN.Bounded)
    (noAfter : ∀ now v slot new p, (h now).after v slot new p = Pure.pure ()) (dupErr : UInt64) :
    RunsSameGuarded C (Handler.createEntry create h dupErr) := by
  intro x s contract _ _
  have finish : ∀ (g : LeanSVM.Compiler.StackHostFree.Handler) (step : SvmStep Unit),
      setHandler g step = withCpi g step := fun _ step => by cases step <;> rfl
  rw [finish]
  change Same (C x) (Handler.createEntry create h dupErr ACC_MEM_LO) s
  unfold Handler.createEntry
  refine signed_same create.address.gate (gateSafe_check create.address) create.owned
    (fun signer now p => ((h now).withStep (create.run signer)).run (Pure.pure now) p) small dupErr contract
    fun specs ixLen w' validW slotsW stack count fresh _ signer now' => ?_
  have body := run_runsSame (C := C x) (top := STACK_MEM_HI - 184) (g := guardHandler (C x) w'.cpiHandler)
    ((h now').withStep (create.run signer)) (safe now') (bounded now') validW slotsW stack
    count fresh rfl now'
  exact body fun a new u standing => by
    change Same (C x) (create.run signer a now' new (parsedCursor specs ixLen n) >>= fun _ =>
      (h now').after a now' new (parsedCursor specs ixLen n)) u
    rw [show (fun _ : Unit => (h now').after a now' new (parsedCursor specs ixLen n)) =
      fun _ => Pure.pure () from funext fun _ => noAfter _ _ _ _ _]
    have accounts : Holds [(parsedCursor specs ixLen n).slot create.system,
        (parsedCursor specs ixLen n).slot create.payer,
        (parsedCursor specs ixLen n).slot create.address.account] u := by
      have named : ∀ a ∈ [(parsedCursor specs ixLen n).slot create.system,
          (parsedCursor specs ixLen n).slot create.payer,
          (parsedCursor specs ixLen n).slot create.address.account], ∃ i, a = (parsedCursor specs ixLen n).slot i := by
        intro a inside
        simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
        rcases inside with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
      refine ⟨by rw [standing.stack]; decide, standing.recorded, fun a inside => ?_, fun a ha b hb => ?_⟩
      · obtain ⟨i, rfl⟩ := named a inside
        exact standing.slots i
      · obtain ⟨i, rfl⟩ := named a ha
        obtain ⟨j, rfl⟩ := named b hb
        exact standing.apart i j
    exact create_same (covers x) create signer a now' new _ accounts (by simp) (by simp) (by simp) standing.stack

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CpiSafeCreate."

end LeanSVM.Verify.CpiSafeCreate
