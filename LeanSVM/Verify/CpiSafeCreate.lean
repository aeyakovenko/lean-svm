import LeanSVM.Verify.CpiSafeEntry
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
open LeanSVM.Verify.MathSpecs

/-! ## Steps under the guard -/

/-- The run from `s` is the same under the guard. -/
def Same [GuardCode] (C : Clear) {α : Type} (act : SolanaM α) (s : SvmState) : Prop :=
  act { s with cpiHandler := guardHandler C s.cpiHandler } = withCpi (guardHandler C s.cpiHandler) (act s)

variable [GuardCode] {C : Clear}

theorem same_blind {α : Type} {act : SolanaM α} (blind : Blind act) (s : SvmState) : Same C act s := blind _ s

theorem same_bind {α β : Type} {act : SolanaM α} {next : α → SolanaM β} {s : SvmState} (first : Same C act s)
    (rest : ∀ a t, act s = .ok a t → t.cpiHandler = s.cpiHandler ∧ Same C (next a) t) : Same C (act >>= next) s := by
  change SolanaM.bind act next _ = withCpi _ (SolanaM.bind act next s)
  unfold SolanaM.bind
  rw [first]
  cases run : act s with
  | err c t => rfl
  | ok a t =>
    obtain ⟨kept, same⟩ := rest a t run
    unfold Same at same
    rw [kept] at same
    exact same

private theorem quiet_blind {α : Type} {act : SolanaM α} (quiet : CpiSafeBound.Quiet act) : Blind act := by
  intro g s
  have here := quiet s.cpiHandler s.callerSlots s
  have there := quiet g s.callerSlots s
  change act s = patch s.cpiHandler s.callerSlots (act s) at here
  change act { s with cpiHandler := g } = patch g s.callerSlots (act s) at there
  rw [there]
  cases run : act s with
  | ok a t =>
    rw [run] at here
    have same := congrArg SvmState.callerSlots (SvmStep.ok.inj here).2
    change t.callerSlots = s.callerSlots at same
    change SvmStep.ok a { t with cpiHandler := g, callerSlots := s.callerSlots } =
      SvmStep.ok a { t with cpiHandler := g }
    rw [← same]
  | err c t =>
    rw [run] at here
    have same := congrArg SvmState.callerSlots (SvmStep.err.inj here).2
    change t.callerSlots = s.callerSlots at same
    change SvmStep.err c { t with cpiHandler := g, callerSlots := s.callerSlots } =
      SvmStep.err c { t with cpiHandler := g }
    rw [← same]

/-- A step that does not look at the handler or the record. -/
private theorem quiet_bind {α β : Type} {act : SolanaM α} {next : α → SolanaM β} {s : SvmState}
    (quiet : CpiSafeBound.Quiet act)
    (rest : ∀ a t, act s = .ok a t → t.callerSlots = s.callerSlots → Same C (next a) t) :
    Same C (act >>= next) s :=
  same_bind (same_blind (quiet_blind quiet) s) fun a t run =>
    ⟨(quiet.kept run).1, rest a t run (quiet.kept run).2⟩

local macro "quiet_steps" : tactic =>
  `(tactic| repeat' (first
    | exact Quiet.pure _
    | exact storeU8_quiet _ _ _
    | exact storeU16_quiet _ _ _
    | exact storeU32_quiet _ _ _
    | exact storeU64_quiet _ _ _
    | exact loadU64_quiet _
    | exact stackAlloc_quiet _
    | exact require_quiet _ _
    | exact pubkeyEq_quiet _ _
    | exact fun _ _ _ => rfl
    | (refine CpiSafeBound.Quiet.bind ?_ (fun _ => ?_))
    | split))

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

private theorem add_toNat {p k : UInt64} (fits : p.toNat + k.toNat < 2 ^ 64) : (p + k).toNat = p.toNat + k.toNat := by
  rw [UInt64.toNat_add]
  exact Nat.mod_eq_of_lt fits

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

private theorem writeBytes_patch (g : LeanSVM.Compiler.StackHostFree.Handler) (c : List CpiCallerSlot) :
    ∀ (l : List UInt8) (s : SvmState) (p : UInt64),
      ({ s with cpiHandler := g, callerSlots := c } : SvmState).writeBytes p l =
        { s.writeBytes p l with cpiHandler := g, callerSlots := c } := by
  intro l
  induction l with
  | nil => exact fun _ _ => rfl
  | cons b rest ih =>
    intro s p
    change ((({ s with cpiHandler := g, callerSlots := c } : SvmState).writeU8 p b).writeBytes (p + 1) rest) = _
    exact ih (s.writeU8 p b) (p + 1)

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

private theorem outside_stack {s t : SvmState} (frame : MemStackOr s t (fun _ => False)) :
    ∀ a : Ptr, ACC_MEM_LO.toNat ≤ a.toNat → t.mem a = s.mem a := fun a high =>
  frame a fun h => by
    have gap : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    rcases h with below | no
    · omega
    · exact no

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

/-! ## The seeds are in the input -/

/-- What a parsed account's address is, and how far its data reaches. -/
private structure Placed (specs : List SerializedAccSpec) (ixLen : UInt64) (s : SvmState) (n : Nat) : Prop where
  slot : ∀ i : Fin n, ACC_MEM_LO.toNat ≤ ((parsedCursor specs ixLen n).slot i).toNat ∧
    ((parsedCursor specs ixLen n).slot i).toNat + 88 + ((parsedInputs s specs ixLen n).acct i).data.size < 2 ^ 64
  ix : ACC_MEM_LO.toNat ≤ (parsedCursor specs ixLen n).ix.ptr.toNat ∧
    (parsedCursor specs ixLen n).ix.ptr.toNat + (parsedInputs s specs ixLen n).ix.size + 32 ≤ 2 ^ 64 ∧
    (parsedCursor specs ixLen n).pid = (parsedCursor specs ixLen n).ix.ptr + ixLen ∧
    (parsedInputs s specs ixLen n).ix.size = ixLen.toNat

private theorem placed {specs : List SerializedAccSpec} {ixLen : UInt64} {s : SvmState} {n : Nat}
    (valid : ValidSerializedInput s ACC_MEM_LO specs ixLen)
    (slots : s.callerSlots = callerSlotsOfSpecs ACC_MEM_LO specs) (count : n ≤ specs.length)
    (fresh : ∀ i : Fin n, dupAt specs i.val = false) : Placed specs ixLen s n := by
  have noWrap := valid.noWrap
  have afterAt := valid.accPtr_toNat (k := specs.length) (Nat.le_refl _)
  have total : accOffsetNat specs specs.length = totalAccsBytes specs := by
    unfold totalAccsBytes
    rfl
  have accLo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have ixAt : (ixPtrOf specs).toNat = ACC_MEM_LO.toNat + 8 + totalAccsBytes specs + 8 := by
    unfold ixPtrOf afterAccsPtr
    rw [UInt64.toNat_add, afterAt, total]
    exact Nat.mod_eq_of_lt (by change _ + 8 < _; omega)
  have size : (parsedInputs s specs ixLen n).ix.size = ixLen.toNat := bytes_size _ _ _
  refine ⟨fun i => ?_, ?_⟩
  · have here : i.val < specs.length := by omega
    have at_ := valid.accPtr_toNat (Nat.le_of_lt here)
    have width := accOffsetNat_add_stride_le_total here
    obtain ⟨-, length, wide⟩ := parsed_account valid here (fresh i) slots
    have data : ((parsedInputs s specs ixLen n).acct i).data.size = (specs[i.val]'here).dataLen.toNat := by
      change (bytes s _ _).size = _
      rw [bytes_size, length]
    change ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs i.val).toNat ∧
      (accPtr ACC_MEM_LO specs i.val).toNat + 88 + _ < _
    rw [data]
    omega
  · change ACC_MEM_LO.toNat ≤ (ixPtrOf specs).toNat ∧ _
    refine ⟨by omega, ?_, rfl, size⟩
    change (ixPtrOf specs).toNat + _ + 32 ≤ _
    rw [size]
    omega

/-- The seeds of an address lie in the account input, above the stack. -/
private theorem seeds_above {specs : List SerializedAccSpec} {ixLen : UInt64} {s : SvmState} {n : Nat}
    (at_ : Placed specs ixLen s n) (chk : PdaCheck (Fin n))
    (bounded : chk.bounded (parsedInputs s specs ixLen n)) {sp : Ptr} (below : sp.toNat ≤ ACC_MEM_LO.toNat) :
    chk.ptrsAbove (parsedCursor specs ixLen n) sp := by
  have accLo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have within : ∀ (i : Fin n) (off : UInt64) (w : Nat),
      Query.Fits (parsedInputs s specs ixLen n) i off w →
      off.toNat + w ≤ ((parsedInputs s specs ixLen n).acct i).data.size := fun i off w fits => by
    unfold Query.Fits at fits
    have small : ((parsedInputs s specs ixLen n).acct i).data.size < 2 ^ 64 := by
      have := (at_.slot i).2
      omega
    have eq : (UInt64.ofNat ((parsedInputs s specs ixLen n).acct i).data.size).toNat =
        ((parsedInputs s specs ixLen n).acct i).data.size := Nat.mod_eq_of_lt small
    rw [eq] at fits
    exact fits
  have header : ∀ (i : Fin n) (k : UInt64), k.toNat ≤ 88 →
      (((parsedCursor specs ixLen n).slot i) + k).toNat = ((parsedCursor specs ixLen n).slot i).toNat + k.toNat :=
    fun i k le => add_toNat (by have := (at_.slot i).2; have := k.toNat_lt; omega)
  have data : ∀ (i : Fin n) (off : UInt64) (w : Nat), 0 < w → Query.Fits (parsedInputs s specs ixLen n) i off w →
      sp.toNat ≤ (AccountView.dataPtr ((parsedCursor specs ixLen n).slot i) + off).toNat ∧
        (AccountView.dataPtr ((parsedCursor specs ixLen n).slot i) + off).toNat + w ≤ 2 ^ 64 := by
    intro i off w wide fits
    have len := within i off w fits
    have room := (at_.slot i).2
    have lo := (at_.slot i).1
    have h88 := header i 88 (by decide)
    have n88 : (88 : UInt64).toNat = 88 := rfl
    have eq : (AccountView.dataPtr ((parsedCursor specs ixLen n).slot i) + off).toNat =
        ((parsedCursor specs ixLen n).slot i).toNat + 88 + off.toNat := by
      change ((((parsedCursor specs ixLen n).slot i) + 88) + off).toNat = _
      rw [add_toNat (by omega), h88, n88]
    rw [eq]
    omega
  have key : ∀ k : Query.Key (Fin n), k.fits (parsedInputs s specs ixLen n) →
      sp.toNat ≤ (k.ptr (parsedCursor specs ixLen n)).toNat ∧
        (k.ptr (parsedCursor specs ixLen n)).toNat + 32 ≤ 2 ^ 64 := by
    intro k fits
    cases k with
    | program =>
      obtain ⟨lo, room, pid, size⟩ := at_.ix
      change sp.toNat ≤ (parsedCursor specs ixLen n).pid.toNat ∧ (parsedCursor specs ixLen n).pid.toNat + 32 ≤ _
      rw [pid, add_toNat (by omega)]
      omega
    | account i =>
      have lo := (at_.slot i).1
      have room := (at_.slot i).2
      have h8 := header i 8 (by decide)
      have n8 : (8 : UInt64).toNat = 8 := rfl
      change sp.toNat ≤ (((parsedCursor specs ixLen n).slot i) + 8).toNat ∧ _ + 32 ≤ _
      change _ ∧ ((((parsedCursor specs ixLen n).slot i) + 8).toNat) + 32 ≤ _
      omega
    | owner i =>
      have lo := (at_.slot i).1
      have room := (at_.slot i).2
      have h40 := header i 40 (by decide)
      have n40 : (40 : UInt64).toNat = 40 := rfl
      change sp.toNat ≤ (((parsedCursor specs ixLen n).slot i) + 40).toNat ∧ _
      change _ ∧ ((((parsedCursor specs ixLen n).slot i) + 40).toNat) + 32 ≤ _
      omega
    | field i off => exact data i off 32 (by omega) fits
  have item : ∀ seed : PdaSeedItem (Fin n), seed.fits (parsedInputs s specs ixLen n) →
      seed.ptrAbove (parsedCursor specs ixLen n) sp := by
    intro seed fits
    cases seed with
    | none => trivial
    | u64Const _ => trivial
    | key k => exact key k fits
    | u64Ix off =>
      obtain ⟨lo, room, -, size⟩ := at_.ix
      change off.toNat + 8 ≤ (UInt64.ofNat (parsedInputs s specs ixLen n).ix.size).toNat at fits
      have eq : (UInt64.ofNat (parsedInputs s specs ixLen n).ix.size).toNat = (parsedInputs s specs ixLen n).ix.size :=
        Nat.mod_eq_of_lt (by omega)
      change sp.toNat ≤ ((parsedCursor specs ixLen n).ix.ptr + off).toNat ∧ _
      change _ ∧ (((parsedCursor specs ixLen n).ix.ptr + off).toNat) + 8 ≤ _
      rw [add_toNat (by omega)]
      omega
    | u64Field i off => exact data i off 8 (by omega) fits
  obtain ⟨prog, one, two, three⟩ := bounded
  have account := key (.account chk.account) trivial
  exact ⟨⟨key _ prog, item _ one, item _ two, item _ three⟩, account.1, account.2⟩

/-! ## The check of the address -/

private theorem readBytes_patch (g : LeanSVM.Compiler.StackHostFree.Handler) (c : List CpiCallerSlot)
    (s : SvmState) (p : UInt64) (n : Nat) :
    ({ s with cpiHandler := g, callerSlots := c } : SvmState).readBytes p n = s.readBytes p n := by
  induction n generalizing p with
  | zero => rfl
  | succ r ih =>
    unfold SvmState.readBytes
    rw [ih]
    rfl

private theorem writeByte_patch (g : LeanSVM.Compiler.StackHostFree.Handler) (c : List CpiCallerSlot)
    (s : SvmState) (p : UInt64) (v : UInt8) : ({ s with cpiHandler := g, callerSlots := c } : SvmState).writeU8 p v =
      { s.writeU8 p v with cpiHandler := g, callerSlots := c } := rfl

private theorem find_quiet (a b c d e : UInt64) : CpiSafeBound.Quiet (tryFindProgramAddress a b c d e) := by
  intro g slots s
  change sysTryFindProgramAddress a b c d e { s with cpiHandler := g, callerSlots := slots } =
    patch g slots (sysTryFindProgramAddress a b c d e s)
  have same : ({ s with cpiHandler := g, callerSlots := slots } : SvmState).mem = s.mem := rfl
  unfold sysTryFindProgramAddress
  rw [same]
  split
  · rfl
  cases decodeSignerSeedGroup s.mem a b.toNat with
  | none => rfl
  | some bytes_ =>
    dsimp only
    split
    · rfl
    unfold tryFindPdaDecoded
    dsimp only
    rw [readBytes_patch]
    cases tryFindPda bytes_ (s.readBytes c 32) with
    | none => rfl
    | some found =>
      obtain ⟨digest, bump⟩ := found
      unfold applyPdaResult
      dsimp only
      split
      · rfl
      rw [writeByte_patch, writeBytes_patch]
      rfl

private theorem check_quiet {ι : Type} (chk : PdaCheck ι) (p : Query.Cursor ι) : CpiSafeBound.Quiet (chk.run p) := by
  have length : ∀ a, CpiSafeBound.Quiet (AccountView.dataLen a) := fun a _ _ _ => rfl
  have span : ∀ a b c d, CpiSafeBound.Quiet (requireSpanFits a b c d) := fun _ _ _ _ => require_quiet _ _
  have key : ∀ (k : Query.Key ι) err, CpiSafeBound.Quiet (requireKeyFits k p err) := by
    intro k err
    cases k with
    | field i off =>
      unfold requireKeyFits
      exact (length _).bind fun _ => span _ _ _ _
    | program => exact Quiet.pure _
    | account _ => exact Quiet.pure _
    | owner _ => exact Quiet.pure _
  have item : ∀ (seed : PdaSeedItem ι) err, CpiSafeBound.Quiet (seed.requireFits p err) := by
    intro seed err
    cases seed with
    | none => exact Quiet.pure _
    | u64Const _ => exact Quiet.pure _
    | key k => exact key k err
    | u64Ix off => exact span _ _ _ _
    | u64Field i off =>
      unfold PdaSeedItem.requireFits
      exact (length _).bind fun _ => span _ _ _ _
  have table : ∀ bumpPtr bump, CpiSafeBound.Quiet (chk.toPdaSeeds.writeTable p bumpPtr bump) := by
    intro bumpPtr bump
    unfold PdaSeeds.writeTable
    have s64 := storeU64_quiet
    refine (stackAlloc_quiet _).bind fun buf => ?_
    exact (s64 _ _ _).bind fun _ => (s64 _ _ _).bind fun _ => (s64 _ _ _).bind fun _ => (s64 _ _ _).bind fun _ =>
      (s64 _ _ _).bind fun _ => (s64 _ _ _).bind fun _ => (s64 _ _ _).bind fun _ => (s64 _ _ _).bind fun _ =>
      (s64 _ _ _).bind fun _ => (s64 _ _ _).bind fun _ => (storeU32_quiet _ _ _).bind fun _ =>
      (storeU8_quiet _ _ _).bind fun _ => (s64 _ _ _).bind fun _ => (s64 _ _ _).bind fun _ =>
      (s64 _ _ _).bind fun _ => Quiet.pure _
  have fits : CpiSafeBound.Quiet (chk.toPdaSeeds.requireFits p chk.err) := by
    unfold PdaSeeds.requireFits
    exact (key _ _).bind fun _ => (item _ _).bind fun _ => (item _ _).bind fun _ => item _ _
  have find : CpiSafeBound.Quiet (chk.toPdaSeeds.findUnchecked p chk.err) := by
    unfold PdaSeeds.findUnchecked
    exact (table _ _).bind fun _ => (find_quiet _ _ _ _ _).bind fun _ => (require_quiet _ _).bind fun _ => Quiet.pure _
  unfold PdaCheck.run
  refine fits.bind fun _ => find.bind fun _ => (pubkeyEq_quiet _ _).bind fun _ => (require_quiet _ _).bind fun _ => ?_
  exact fun _ _ _ => rfl

end LeanSVM.Verify.CpiSafeCreate

/-! ## The entry -/

namespace LeanSVM.Verify.CpiSafeCreate

open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslCreateRecord
open LeanSVM.Compiler LeanSVM.Compiler.CpiClear LeanSVM.Compiler.CpiContract LeanSVM.Compiler.CpiSafe
open LeanSVM.Compiler.LowerStackCell LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.CompileProofs
open LeanSVM.Verify.CpiInvokeClear LeanSVM.Verify.CpiSafeBound LeanSVM.Verify.CpiSafeRaw
open LeanSVM.Verify.CpiSafeParse LeanSVM.Verify.CpiSafeEntry LeanSVM.Verify.Query LeanSVM.Verify.Handler
open LeanSVM.Verify.HandlerContract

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
  obtain ⟨specs, ixLen, valid, records⟩ := contract.callerSlotsValid
  rw [contract.ptrEq] at valid records
  have slots : s.callerSlots = callerSlotsOfSpecs ACC_MEM_LO specs :=
    (congrArg SvmMeta.callerSlots contract.inputRep.2.symm).trans records
  have finish : ∀ (g : LeanSVM.Compiler.StackHostFree.Handler) (step : SvmStep Unit),
      setHandler g step = withCpi g step := fun _ step => by cases step <;> rfl
  rw [finish]
  change Same (C x) (Handler.createEntry create h dupErr ACC_MEM_LO) s
  unfold Handler.createEntry
  rcases parsed valid n small dupErr with fails | ⟨count, fresh, goes⟩
  · unfold Same
    rw [fails { s with cpiHandler := guardHandler (C x) s.cpiHandler } rfl, fails s rfl]
    rfl
  unfold Same
  rw [goes { s with cpiHandler := guardHandler (C x) s.cpiHandler } rfl, goes s rfl]
  change Same (C x) (runWithSigner create.address.gate (fun signer p => slotNow >>= fun now =>
    ((h now).withStep (create.run signer)).run (Pure.pure now) p) (parsedCursor specs ixLen n) create.owned) s
  unfold runWithSigner runWithPda
  have at_ := placed valid slots count fresh
  have longZero : (0 : Nat) ≤ ixLen.toNat := Nat.zero_le _
  have dec : Query.Decodes 0 (parsedInputs s specs ixLen n) (parsedCursor specs ixLen n) s :=
    decodes valid count longZero
  have gap : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have top : s.stackSp = STACK_MEM_HI := contract.modelStackStart
  by_cases inBounds : create.address.bounded (parsedInputs s specs ixLen n)
  case neg =>
    have decG : Query.Decodes 0 (parsedInputs s specs ixLen n) (parsedCursor specs ixLen n)
        { s with cpiHandler := guardHandler (C x) s.cpiHandler } :=
      decodes (s := { s with cpiHandler := guardHandler (C x) s.cpiHandler })
        (ValidSerializedInput.of_mem_eq (s1 := s) rfl valid) count longZero
    have failed := create.address.oob_rejects dec inBounds
    have failedG := create.address.oob_rejects decG inBounds
    unfold Same
    change SolanaM.bind (create.address.run _) _ _ = withCpi _ (SolanaM.bind (create.address.run _) _ s)
    unfold SolanaM.bind
    rw [failed, failedG]
    rfl
  refine quiet_bind (check_quiet create.address _) fun bump s1 checked slots1 => ?_
  have above := seeds_above at_ create.address inBounds (sp := s.stackSp) (by rw [top]; exact gap)
  obtain ⟨s', ran, frame, -, sp1, -⟩ := create.address.run_exec dec inBounds
    (by rw [top]; decide) (by rw [top]; decide) above
  have s1Is : s1 = s' := by
    have same := ran.symm.trans checked
    split at same
    · exact (SvmStep.ok.inj same).2.symm
    · cases same
  subst s1Is
  have sp144 : s1.stackSp = STACK_MEM_HI - 144 := by rw [sp1, top]
  refine quiet_bind (show CpiSafeBound.Quiet slotNow by unfold slotNow; exact clock_quiet) fun now w clocked slots2 => ?_
  obtain ⟨now', w', clock, sp2, mem2⟩ := clock_run sp144 (by decide) (by decide) (by decide)
  have same : SvmStep.ok now' w' = SvmStep.ok now w := by
    rw [← clock]
    unfold slotNow at clocked
    exact clocked
  obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj same
  have input : ∀ a : Ptr, ACC_MEM_LO.toNat ≤ a.toNat → w'.mem a = s.mem a := fun a high =>
    (mem2 a high).trans (outside_stack frame a high)
  have validW : ValidSerializedInput w' ACC_MEM_LO specs ixLen := valid_above input valid
  have slotsW : w'.callerSlots = callerSlotsOfSpecs ACC_MEM_LO specs := slots2.trans (slots1.trans slots)
  have stack : w'.stackSp = STACK_MEM_HI - 184 := by
    rw [sp2]
    decide
  suffices ∀ signer : PdaSigner (Fin n),
      Same (C x) (((h now').withStep (create.run signer)).run (Pure.pure now') (parsedCursor specs ixLen n)) w' from
    this _
  intro signer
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
