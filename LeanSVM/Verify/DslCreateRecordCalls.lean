import LeanSVM.Verify.DslCreateRecordCpi
import LeanSVM.Verify.CallRecord

/-!
# LeanSVM.Verify.DslCreateRecordCalls

Which calls the creation of a record makes: each one is to the program whose id is in the system slot.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslCreateRecord

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SvmPeel LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.CallRecord
open LeanSVM.Verify.SplTokenSpecs (ptr_add)

/-- `m` makes no call and changes no byte of the accounts. -/
private def Quiet {α : Type} (m : SolanaM α) : Prop := ∀ s v t, m s = .ok v t →
  t.cpiCalls = s.cpiCalls ∧ ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → t.mem x = s.mem x

private theorem Quiet.bind {α β : Type} {m : SolanaM α} {k : α → SolanaM β} (hm : Quiet m) (hk : ∀ a, Quiet (k a)) :
    Quiet (m >>= k) := fun _ _ _ run => by
  obtain ⟨a, _, first, rest⟩ := (bind_ok_iff ..).mp run
  have h1 := hm _ _ _ first
  have h2 := hk a _ _ _ rest
  exact ⟨h2.1.trans h1.1, fun x hx => (h2.2 x hx).trans (h1.2 x hx)⟩

private theorem quiet_store {p off v : UInt64} (low : (p + off).toNat + 8 ≤ ACC_MEM_LO.toNat) :
    Quiet (storeU64 p off v) := fun s _ _ run => by
  cases run
  have : ACC_MEM_LO.toNat < 2 ^ 64 := by decide
  exact ⟨rfl, fun x hx => mem_writeU64_outside_span s (p + off) x v (by omega) fun h => by
    have := h.2
    have h8 : (8 : UInt64).toNat = 8 := rfl
    omega⟩

private theorem quiet_store32 {p off : UInt64} {v : UInt32} (low : (p + off).toNat + 4 ≤ ACC_MEM_LO.toNat) :
    Quiet (storeU32 p off v) := fun s _ _ run => by
  cases run
  have : ACC_MEM_LO.toNat < 2 ^ 64 := by decide
  exact ⟨rfl, fun x hx => mem_writeU32_outside s (p + off) x v (by omega) fun h => by
    have := h.2
    have h4 : (4 : UInt64).toNat = 4 := rfl
    omega⟩

private theorem quiet_store8 {p off : UInt64} {v : UInt8} (low : (p + off).toNat + 1 ≤ ACC_MEM_LO.toNat) :
    Quiet (storeU8 p off v) := fun s _ _ run => by
  cases run
  exact ⟨rfl, fun x hx => mem_writeU8_ne s (p + off) x v fun h => by
    subst h
    omega⟩

private theorem quiet_meta {p : Ptr} {a : AccountView} {w g : UInt8} (low : p.toNat + 16 ≤ ACC_MEM_LO.toNat) :
    Quiet (CPI.writeMeta p a w g) := fun s _ t run => by
  have : ACC_MEM_LO.toNat < 2 ^ 64 := by decide
  obtain ⟨-, -, -, -, -, -, -, kept⟩ := writeMeta_ok_spec _ _ _ _ _ _ (by omega) run
  refine ⟨?_, fun x hx => kept x fun h => ?_⟩
  · have stores := (writeMeta_ok run).2
    unfold storeU64 rawStoreU64 storeU8 rawStoreU8 at stores
    cases stores
    rfl
  · have := h.2
    omega

private theorem quiet_info {p : Ptr} {a : AccountView} (low : p.toNat + 56 ≤ ACC_MEM_LO.toNat) :
    Quiet (CPI.writeAccountInfo p a) := fun s _ t run => by
  have : ACC_MEM_LO.toNat < 2 ^ 64 := by decide
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, kept⟩ := writeAccountInfo_ok_spec _ _ _ _ (by omega) run
  refine ⟨?_, fun x hx => kept x fun h => ?_⟩
  · unfold CPI.writeAccountInfo AccountView.dataLen rawLoadU64 rawLoadU8 storeU64 rawStoreU64 storeU8 rawStoreU8 at run
    cases run
    rfl
  · have := h.2
    omega

/-- After quiet writes, the one call goes to the program whose id was at `key`. -/
private theorem one_call {pre : SolanaM Unit} (quiet : Quiet pre)
    {buf key metas count data len infos n sig groups : UInt64}
    (low : buf.toNat + 40 ≤ ACC_MEM_LO.toNat) (live : ACC_MEM_LO.toNat ≤ key.toNat ∧ key.toNat + 32 ≤ 2 ^ 64)
    {s t : SvmState}
    (run : (pre >>= fun _ => CPI.writeInstruction buf key metas count data len >>= fun _ =>
      sysInvokeSignedC buf infos n sig groups >>= fun rc => SolanaM.require (rc == 0) rc) s = .ok () t) :
    ∃ call, t.cpiCalls = s.cpiCalls ++ [call] ∧ call.program = pubkeyToBytes (readPubkey s key) := by
  obtain ⟨_, s1, first, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, u, header, run⟩ := (bind_ok_iff ..).mp run
  have q := quiet _ _ _ first
  have : ACC_MEM_LO.toNat < 2 ^ 64 := by decide
  obtain ⟨-, -, -, -, named, -, -, -, -, kept⟩ := writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by omega) header
  have same : u.cpiCalls = s.cpiCalls := (keeps_writeInstruction _ _ _ _ _ _ _ _ _ header).trans q.1
  let args : CpiCallArgs := ⟨buf, infos, n, sig, groups⟩
  have step : CpiStep args 0 u t := cpi_require_rc0_elim (err := id) run
  refine ⟨_, same ▸ cpiCalls_of_step step, ?_⟩
  change memReadBytes u.mem (args.inv u).progKeyPtr 32 = _
  rw [show (args.inv u).progKeyPtr = key from (memReadU64_eq_readU64 u buf).trans named]
  refine (memReadBytes_32_eq_pubkeyToBytes u key).trans (congrArg pubkeyToBytes ?_)
  refine readPubkey_eq_of_memEqRange live.2 fun x hx => ?_
  have hx' : ACC_MEM_LO.toNat ≤ x.toNat := Nat.le_trans live.1 hx.1
  refine (kept x fun h => ?_).trans (q.2 x hx')
  have := h.2
  omega

private theorem quiet_copy {p q : Ptr} (low : p.toNat + 32 ≤ ACC_MEM_LO.toNat)
    (live : ACC_MEM_LO.toNat ≤ q.toNat ∧ q.toNat + 32 ≤ 2 ^ 64) : Quiet (pubkeyCopy p q) := fun s _ t run => by
  have : ACC_MEM_LO.toNat < 2 ^ 64 := by decide
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have wrote := (pubkeyCopy_ok_iff p q s t (.inl (by omega)) (by omega) live.2).mp run
  refine ⟨?_, fun x hx => ?_⟩
  · cases run
    rfl
  · rw [wrote]
    refine mem_writePubkey_outside_span _ _ x _ (by omega) fun h => ?_
    unfold inSpan at h
    omega

/-- A buffer below the accounts: its fields lie where their offsets say. -/
private theorem at_buf {s sA : SvmState} {b n : UInt64} (whole : (n + 7 &&& 18446744073709551608) = n)
    (room : n.toNat ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (run : stackAlloc n s = .ok b sA) :
    (∀ k : UInt64, k.toNat ≤ n.toNat → (b + k).toNat = b.toNat + k.toNat) ∧
      b.toNat + n.toNat ≤ ACC_MEM_LO.toNat ∧ sA.cpiCalls = s.cpiCalls ∧ sA.mem = s.mem := by
  obtain ⟨-, top, rfl⟩ := SplTokenSpecs.stackAlloc_ok whole room.1 run
  have : ACC_MEM_LO.toNat < 2 ^ 64 := by decide
  have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  exact ⟨fun k small => u64_add_toNat_noWrap (by omega), by omega, rfl, rfl⟩

/-- The one call of a step that allocates its tables, writes them, and calls the program at `key`. -/
private def OneTo (m : SolanaM Unit) (key : Ptr) (n : UInt64) : Prop := ∀ s t,
  n.toNat ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
  ACC_MEM_LO.toNat ≤ key.toNat ∧ key.toNat + 32 ≤ 2 ^ 64 → m s = .ok () t →
  ∃ call, t.cpiCalls = s.cpiCalls ++ [call] ∧ call.program = pubkeyToBytes (readPubkey s key)

private theorem one_to {n key : UInt64} (whole : (n + 7 &&& 18446744073709551608) = n) {pre : Ptr → SolanaM Unit}
    {metas count data len infos k sig groups : Ptr → UInt64} (big : 40 ≤ n.toNat)
    (quiet : ∀ b : Ptr, (∀ k : UInt64, k.toNat ≤ n.toNat → (b + k).toNat = b.toNat + k.toNat) →
      b.toNat + n.toNat ≤ ACC_MEM_LO.toNat → Quiet (pre b)) :
    OneTo (stackAlloc n >>= fun b => pre b >>= fun _ =>
      CPI.writeInstruction b key (metas b) (count b) (data b) (len b) >>= fun _ =>
      sysInvokeSignedC b (infos b) (k b) (sig b) (groups b) >>= fun rc => SolanaM.require (rc == 0) rc) key n :=
  fun s t room live run => by
    obtain ⟨b, sA, alloc, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨at_, low, calls, mem⟩ := at_buf whole room alloc
    obtain ⟨call, grown, named⟩ := one_call (quiet b at_ low) (by omega) live run
    refine ⟨call, by rw [grown, calls], named.trans (congrArg pubkeyToBytes ?_)⟩
    exact readPubkey_eq_of_memEqRange live.2 fun x _ => congrFun mem x

private theorem transfer_one (sys payer target : AccountView) (lamports : UInt64) :
    OneTo (CPI.systemTransfer sys payer target lamports) (AccountView.keyPtr sys) 200 := by
  have same : CPI.systemTransfer sys payer target lamports = (stackAlloc 200 >>= fun b =>
      (storeU32 (b + 184) 0 2 >>= fun _ => storeU64 (b + 184) 4 lamports >>= fun _ =>
        CPI.writeMeta (b + 40) payer 1 1 >>= fun _ => CPI.writeMeta (b + 40 + 16) target 1 0 >>= fun _ =>
        CPI.writeAccountInfo (b + 72) payer >>= fun _ => CPI.writeAccountInfo (b + 72 + 56) target) >>= fun _ =>
      CPI.writeInstruction b (AccountView.keyPtr sys) (b + 40) 2 (b + 184) 12 >>= fun _ =>
      sysInvokeSignedC b (b + 72) 2 0 0 >>= fun rc => SolanaM.require (rc == 0) rc) := by
    simp only [bind_assoc]
    rfl
  rw [same]
  refine one_to (by decide) (by decide) fun b at_ low => ?_
  have h200 : (200 : UInt64).toNat = 200 := rfl
  have a184 : (b + 184).toNat = b.toNat + 184 := at_ 184 (by decide)
  have a40 : (b + 40).toNat = b.toNat + 40 := at_ 40 (by decide)
  have a72 : (b + 72).toNat = b.toNat + 72 := at_ 72 (by decide)
  have : ACC_MEM_LO.toNat < 2 ^ 64 := by decide
  have a4 : (b + 184 + 4).toNat = b.toNat + 188 := by
    rw [ptr_add 4 4 (by omega), a184]
  have a56 : (b + 40 + 16).toNat = b.toNat + 56 := by
    rw [ptr_add 16 16 (by omega), a40]
  have a128 : (b + 72 + 56).toNat = b.toNat + 128 := by
    rw [ptr_add 56 56 (by omega), a72]
  exact (quiet_store32 (by simpa using by omega)).bind fun _ => (quiet_store (by omega)).bind fun _ =>
    (quiet_meta (by omega)).bind fun _ => (quiet_meta (by omega)).bind fun _ =>
    (quiet_info (by omega)).bind fun _ => quiet_info (by omega)

private theorem allocate_one (sys target : AccountView) (space : UInt64) (sig : Ptr) :
    OneTo (cpiExecAllocate sys target space sig) (AccountView.keyPtr sys) 128 := by
  have same : cpiExecAllocate sys target space sig = (stackAlloc 128 >>= fun b =>
      (storeU32 (b + 112) 0 8 >>= fun _ => storeU64 (b + 112) 4 space >>= fun _ =>
        CPI.writeMeta (b + 40) target 1 1 >>= fun _ => CPI.writeAccountInfo (b + 56) target) >>= fun _ =>
      CPI.writeInstruction b (AccountView.keyPtr sys) (b + 40) 1 (b + 112) 12 >>= fun _ =>
      sysInvokeSignedC b (b + 56) 1 sig 1 >>= fun rc => SolanaM.require (rc == 0) rc) := by
    simp only [bind_assoc]
    rfl
  rw [same]
  refine one_to (by decide) (by decide) fun b at_ low => ?_
  have h128 : (128 : UInt64).toNat = 128 := rfl
  have a112 : (b + 112).toNat = b.toNat + 112 := at_ 112 (by decide)
  have a40 : (b + 40).toNat = b.toNat + 40 := at_ 40 (by decide)
  have a56 : (b + 56).toNat = b.toNat + 56 := at_ 56 (by decide)
  have : ACC_MEM_LO.toNat < 2 ^ 64 := by decide
  have a4 : (b + 112 + 4).toNat = b.toNat + 116 := by
    rw [ptr_add 4 4 (by omega), a112]
  exact (quiet_store32 (by simpa using by omega)).bind fun _ => (quiet_store (by omega)).bind fun _ =>
    (quiet_meta (by omega)).bind fun _ => quiet_info (by omega)

private theorem assign_one (sys target : AccountView) {owner : Ptr} (sig : Ptr)
    (live : ACC_MEM_LO.toNat ≤ owner.toNat ∧ owner.toNat + 32 ≤ 2 ^ 64) :
    OneTo (cpiExecAssign sys target owner sig) (AccountView.keyPtr sys) 152 := by
  have same : cpiExecAssign sys target owner sig = (stackAlloc 152 >>= fun b =>
      (storeU32 (b + 112) 0 1 >>= fun _ => pubkeyCopy (b + 112 + 4) owner >>= fun _ =>
        CPI.writeMeta (b + 40) target 1 1 >>= fun _ => CPI.writeAccountInfo (b + 56) target) >>= fun _ =>
      CPI.writeInstruction b (AccountView.keyPtr sys) (b + 40) 1 (b + 112) 36 >>= fun _ =>
      sysInvokeSignedC b (b + 56) 1 sig 1 >>= fun rc => SolanaM.require (rc == 0) rc) := by
    simp only [bind_assoc]
    rfl
  rw [same]
  refine one_to (by decide) (by decide) fun b at_ low => ?_
  have h152 : (152 : UInt64).toNat = 152 := rfl
  have a112 : (b + 112).toNat = b.toNat + 112 := at_ 112 (by decide)
  have a40 : (b + 40).toNat = b.toNat + 40 := at_ 40 (by decide)
  have a56 : (b + 56).toNat = b.toNat + 56 := at_ 56 (by decide)
  have : ACC_MEM_LO.toNat < 2 ^ 64 := by decide
  have a4 : (b + 112 + 4).toNat = b.toNat + 116 := by
    rw [ptr_add 4 4 (by omega), a112]
  exact (quiet_store32 (by simpa using by omega)).bind fun _ => (quiet_copy (by omega) live).bind fun _ =>
    (quiet_meta (by omega)).bind fun _ => quiet_info (by omega)

/-- Every call from `s` to `t` was to the System program. -/
def OnlySystemCalls (s t : SvmState) : Prop :=
  ∀ call ∈ t.cpiCalls, call ∈ s.cpiCalls ∨ call.program = pubkeyToBytes systemProgId

theorem OnlySystemCalls.refl (s : SvmState) : OnlySystemCalls s s := fun _ => .inl

theorem OnlySystemCalls.trans {s t u : SvmState} (h : OnlySystemCalls s t) (k : OnlySystemCalls t u) :
    OnlySystemCalls s u := fun call made => (k call made).elim (h call) .inr

private theorem OneTo.system {m : SolanaM Unit} {sys : AccountView} {n : UInt64}
    (one : OneTo m (AccountView.keyPtr sys) n) {s t : SvmState}
    (room : n.toNat ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (header : HeaderOk sys) (id : accKey s sys = systemProgId) (run : m s = .ok () t) : OnlySystemCalls s t := by
  obtain ⟨lo, hi⟩ := header
  have at8 := keyPtr_toNat_of_lt (a := sys) (by omega)
  obtain ⟨call, grown, named⟩ := one s t room ⟨by omega, by omega⟩ run
  intro c made
  rw [grown] at made
  rcases List.mem_append.mp made with old | new
  · exact .inl old
  · rw [List.mem_singleton.mp new, named]
    exact .inr (congrArg pubkeyToBytes id)

theorem fundRecord_calls {sys payer target : AccountView} {lamports : UInt64} {s t : SvmState}
    (room : 200 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (header : HeaderOk sys) (id : accKey s sys = systemProgId)
    (run : fundRecord sys payer target lamports s = .ok () t) : OnlySystemCalls s t := by
  unfold fundRecord at run
  obtain ⟨_, _, held, run⟩ := (bind_ok_iff ..).mp run
  cases held
  split at run
  · exact OneTo.system (transfer_one _ _ _ _) room header id run
  · cases run
    exact .refl _

theorem cpiExecAllocate_calls {sys target : AccountView} {space : UInt64} {sig : Ptr} {s t : SvmState}
    (room : 128 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (header : HeaderOk sys) (id : accKey s sys = systemProgId)
    (run : cpiExecAllocate sys target space sig s = .ok () t) : OnlySystemCalls s t :=
  OneTo.system (allocate_one _ _ _ _) room header id run

theorem cpiExecAssign_calls {sys target : AccountView} {owner sig : Ptr} {s t : SvmState}
    (room : 152 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (header : HeaderOk sys) (id : accKey s sys = systemProgId)
    (live : ACC_MEM_LO.toNat ≤ owner.toNat ∧ owner.toNat + 32 ≤ 2 ^ 64)
    (run : cpiExecAssign sys target owner sig s = .ok () t) : OnlySystemCalls s t :=
  OneTo.system (assign_one _ _ _ live) room header id run

private theorem init_one (tok account mint : AccountView) {owner : Ptr}
    (live : ACC_MEM_LO.toNat ≤ owner.toNat ∧ owner.toNat + 32 ≤ 2 ^ 64) :
    OneTo (CPI.tokenInitializeAccount3 tok account mint owner) (AccountView.keyPtr tok) 224 := by
  have same : CPI.tokenInitializeAccount3 tok account mint owner = (stackAlloc 224 >>= fun b =>
      (storeU8 (b + 184) 0 18 >>= fun _ => pubkeyCopy (b + 184 + 1) owner >>= fun _ =>
        CPI.writeMeta (b + 40) account 1 0 >>= fun _ => CPI.writeMeta (b + 40 + 16) mint 0 0 >>= fun _ =>
        CPI.writeAccountInfo (b + 72) account >>= fun _ => CPI.writeAccountInfo (b + 72 + 56) mint) >>= fun _ =>
      CPI.writeInstruction b (AccountView.keyPtr tok) (b + 40) 2 (b + 184) 33 >>= fun _ =>
      sysInvokeSignedC b (b + 72) 2 0 0 >>= fun rc => SolanaM.require (rc == 0) rc) := by
    simp only [bind_assoc]
    rfl
  rw [same]
  refine one_to (by decide) (by decide) fun b at_ low => ?_
  have h224 : (224 : UInt64).toNat = 224 := rfl
  have a184 : (b + 184).toNat = b.toNat + 184 := at_ 184 (by decide)
  have a40 : (b + 40).toNat = b.toNat + 40 := at_ 40 (by decide)
  have a72 : (b + 72).toNat = b.toNat + 72 := at_ 72 (by decide)
  have : ACC_MEM_LO.toNat < 2 ^ 64 := by decide
  have a1 : (b + 184 + 1).toNat = b.toNat + 185 := by
    rw [ptr_add 1 1 (by omega), a184]
  have a56 : (b + 40 + 16).toNat = b.toNat + 56 := by
    rw [ptr_add 16 16 (by omega), a40]
  have a128 : (b + 72 + 56).toNat = b.toNat + 128 := by
    rw [ptr_add 56 56 (by omega), a72]
  exact (quiet_store8 (by simpa using by omega)).bind fun _ => (quiet_copy (by omega) live).bind fun _ =>
    (quiet_meta (by omega)).bind fun _ => (quiet_meta (by omega)).bind fun _ =>
    (quiet_info (by omega)).bind fun _ => quiet_info (by omega)

/-- `InitializeAccount3` makes one call, to the program in the slot `tok`. -/
theorem tokenInitializeAccount3_calls {tok account mint : AccountView} {owner : Ptr} {s t : SvmState}
    (room : 224 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (header : HeaderOk tok)
    (live : ACC_MEM_LO.toNat ≤ owner.toNat ∧ owner.toNat + 32 ≤ 2 ^ 64)
    (run : CPI.tokenInitializeAccount3 tok account mint owner s = .ok () t) :
    ∀ call ∈ t.cpiCalls, call ∈ s.cpiCalls ∨ call.program = pubkeyToBytes (accKey s tok) := by
  obtain ⟨lo, hi⟩ := header
  have at8 := keyPtr_toNat_of_lt (a := tok) (by omega)
  obtain ⟨call, grown, named⟩ := init_one tok account mint live s t room ⟨by omega, by omega⟩ run
  intro c made
  rw [grown] at made
  rcases List.mem_append.mp made with old | new
  · exact .inl old
  · rw [List.mem_singleton.mp new, named]
    exact .inr rfl

end LeanSVM.Verify.DslCreateRecord

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslCreateRecord."
