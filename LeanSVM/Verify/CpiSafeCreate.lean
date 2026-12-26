import LeanSVM.Verify.CpiSafeEntry
import LeanSVM.Verify.CpiSafeRaw
import LeanSVM.Verify.CreateHandlerForm
import LeanSVM.Verify.DslCreateRecordRent

/-!
# A creation runs the same under the guard (`lean-svm#173`)

`Handler.createEntry` checks the address, reads the clock, runs the handler's reads, checks and writes, and then makes
the three calls of the System program. All that the program owes the certificate here follows from the handler's `safe`
and `bounded`, as `createEntry_runsSame` shows.
-/
set_option autoImplicit false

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
    (small : k < 2 ^ 64) : (buf + UInt64.ofNat k).toNat = buf.toNat + k := by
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

end LeanSVM.Verify.CpiSafeCreate
