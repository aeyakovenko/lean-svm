import LeanSVM.Verify.DslCreateRecordRun
import LeanSVM.Verify.DslCreateRecordWorks
import LeanSVM.Verify.DslCreateStepRun
import LeanSVM.Verify.EndAcceptedCall
import LeanSVM.Verify.EndAcceptedHandler
import LeanSVM.Verify.PassedWalkPass

/-!
# LeanSVM.Verify.EndAcceptedCreate

A creation step keeps owners and lengths as Solana last saw them (`EndAcceptedCall`): each of its calls to the System
program and to SPL Token does, and its own writes go to the stack and to the new account's data.
-/
set_option autoImplicit false

namespace LeanSVM.Verify

open LeanSVM LeanSVM.Verify HandlerContract TxForward TxCommitFrame LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.DslCpiBind LeanSVM.Verify.CallRecord LeanSVM.Verify.DslCpiEffect
open LeanSVM.Verify.Query LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslCreateRecord

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- Every owner and length is as last synced, and `room` bytes of stack are left. -/
structure InSync (b : TxSlotBundle c ms sg ix pid ms.length) (room : Nat) (s : SvmState) : Prop where
  synced : Synced c ms sg s
  held : SlotsHeld b s
  lens : s.callerSlotOrigDataLens = b.sPre.callerSlotOrigDataLens
  low : room ≤ s.stackSp.toNat
  top : s.stackSp.toNat ≤ STACK_MEM_HI.toNat

/-- The accounts of `views` are first mentions. -/
abbrev Named (b : TxSlotBundle c ms sg ix pid ms.length) (views : List AccountView) : Prop :=
  ∀ a ∈ views, ∃ J : Fin ms.length, (PassedCall.every b).nonDup J = true ∧ a = b.slotPtr J.val

variable {b : TxSlotBundle c ms sg ix pid ms.length}

theorem InSync.mono {room less : Nat} {s : SvmState} (at_ : InSync b room s) (le : less ≤ room) : InSync b less s :=
  ⟨at_.synced, at_.held, at_.lens, Nat.le_trans le at_.low, at_.top⟩

/-- `t` differs from `s` only in memory below the accounts. -/
structure OnStack (s t : SvmState) : Prop where
  state : t = { s with mem := t.mem }
  above : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → t.mem x = s.mem x

theorem OnStack.trans {s t u : SvmState} (first : OnStack s t) (second : OnStack t u) : OnStack s u := by
  refine ⟨?_, fun x far => (second.above x far).trans (first.above x far)⟩
  have one := second.state
  have two := first.state
  generalize u.mem = last at one ⊢
  generalize t.mem = mid at two
  rw [two] at one
  exact one

theorem OnStack.refl (s : SvmState) : OnStack s s := ⟨rfl, fun _ _ => rfl⟩

theorem onStack_u64 (s : SvmState) (p v : UInt64) (below : p.toNat + 8 ≤ STACK_MEM_HI.toNat) :
    OnStack s (s.writeU64 p v) := by
  have wide : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  refine ⟨rfl, fun x far => mem_writeU64_outside_span s p x v (by omega) fun inside => ?_⟩
  unfold inSpan at inside
  have : (8 : UInt64).toNat = 8 := rfl
  omega

theorem onStack_u32 (s : SvmState) (p : UInt64) (v : UInt32) (below : p.toNat + 4 ≤ STACK_MEM_HI.toNat) :
    OnStack s (s.writeU32 p v) := by
  have wide : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  refine ⟨rfl, fun x far => mem_writeU32_outside s p x v (by omega) fun inside => ?_⟩
  unfold inSpan at inside
  have : (4 : UInt64).toNat = 4 := rfl
  omega

theorem onStack_u8 (s : SvmState) (p : UInt64) (v : UInt8) (below : p.toNat + 1 ≤ STACK_MEM_HI.toNat) :
    OnStack s (s.writeU8 p v) :=
  ⟨rfl, fun x far => mem_writeU8_ne s p x v fun same => by
    subst same
    omega⟩

private theorem onStack_copy {s t : SvmState} {dst src : Ptr} (below : dst.toNat + 32 ≤ STACK_MEM_HI.toNat)
    (run : pubkeyCopy dst src s = .ok () t) : OnStack s t := by
  have wide : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have off (k : UInt64) (small : k.toNat ≤ 24) : (dst + k).toNat = dst.toNat + k.toNat :=
    u64_add_toNat_noWrap (by omega)
  unfold pubkeyCopy at run
  cases run
  exact ((((onStack_u64 _ _ _ (by omega)).trans (onStack_u64 _ _ _ (by
    rw [off 8 (by decide)]
    exact Nat.le_trans (by change dst.toNat + 8 + 8 ≤ dst.toNat + 32; omega) below))).trans (onStack_u64 _ _ _ (by
    rw [off 16 (by decide)]
    exact Nat.le_trans (by change dst.toNat + 16 + 8 ≤ dst.toNat + 32; omega) below))).trans (onStack_u64 _ _ _ (by
    rw [off 24 (by decide)]
    exact Nat.le_trans (by change dst.toNat + 24 + 8 ≤ dst.toNat + 32; omega) below)))

/-- Writes to the stack, and no call. -/
theorem InSync.stack_only {room used : Nat} {s t : SvmState} (at_ : InSync b room s)
    (calls : t.cpiCalls = s.cpiCalls) (lens : t.callerSlotOrigDataLens = s.callerSlotOrigDataLens)
    (mem : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → t.mem x = s.mem x)
    (sp : t.stackSp.toNat + used = s.stackSp.toNat) (le : used ≤ room) : InSync b (room - used) t := by
  have above : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have kept := at_.synced.frame (t := t) at_.held calls fun J nd x lo _ _ => mem x (by
    have := ((PassedCall.every b).slot_info nd).1
    change ACC_MEM_LO.toNat ≤ (b.slotPtr J.val).toNat at this
    omega)
  have := at_.low
  have := at_.top
  exact ⟨kept.1, kept.2, lens.trans at_.lens, by omega, by omega⟩

private theorem only_mem_metas : ∀ (es : List MetaEntry) (p : Ptr) (s t : SvmState),
    writeMetasList p es s = .ok () t → t = { s with mem := t.mem }
  | [], _, _, _, run => by
    cases run
    rfl
  | (a, w, g) :: rest, p, s, t, run => by
    obtain ⟨_, m, one, more⟩ := (bind_ok_iff ..).mp run
    have first : m = { s with mem := m.mem } := by
      cases one
      rfl
    have next := only_mem_metas rest (p + 16) m t more
    rw [first] at next
    exact next

private theorem only_mem_infos : ∀ (views : List AccountView) (p : Ptr) (s t : SvmState),
    writeInfosList p views s = .ok () t → t = { s with mem := t.mem }
  | [], _, _, _, run => by
    cases run
    rfl
  | a :: rest, p, s, t, run => by
    obtain ⟨_, m, one, more⟩ := (bind_ok_iff ..).mp run
    have first : m = { s with mem := m.mem } := by
      cases one
      rfl
    have next := only_mem_infos rest (p + 56) m t more
    rw [first] at next
    exact next

/-- One call with its tables at `buf`, metas first, below the `data` bytes of the frame that hold its instruction data.
`u` is the state once that data is written. -/
theorem InSync.tables {room used : Nat} {s u t : SvmState} (at_ : InSync b room s) {buf data groups count : Ptr}
    {program : AccountView} {ixSlice : ByteSlice} {entries : List MetaEntry} {views : List AccountView}
    (named : Named b views)
    (buffer : buf.toNat + used = s.stackSp.toNat) (le : used ≤ room)
    (fit : 40 + 16 * entries.length + 56 * views.length ≤ data.toNat) (inside : data.toNat ≤ used)
    (few : entries.length ≤ 255 ∧ views.length ≤ 255)
    (written : OnStack { s with stackSp := buf } u)
    (run : (writeMetasList (buf + 40) entries >>= fun _ =>
      writeInfosList (buf + UInt64.ofNat (40 + 16 * entries.length)) views >>= fun _ =>
      CPI.writeInstruction buf (AccountView.keyPtr program) (buf + 40) (UInt64.ofNat entries.length) ixSlice.ptr
        ixSlice.len >>= fun _ =>
      sysInvokeSignedC buf (buf + UInt64.ofNat (40 + 16 * entries.length)) (UInt64.ofNat views.length) groups
        count >>= fun rc => SolanaM.require (rc == 0) rc) u = .ok () t) :
    InSync b (room - used) t := by
  have wide : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have above : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have top := at_.top
  have sp : u.stackSp = buf := (congrArg SvmState.stackSp written.state).trans rfl
  have calls : u.cpiCalls = s.cpiCalls := (congrArg SvmState.cpiCalls written.state).trans rfl
  have lens : u.callerSlotOrigDataLens = s.callerSlotOrigDataLens :=
    (congrArg SvmState.callerSlotOrigDataLens written.state).trans rfl
  have mem : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → u.mem x = s.mem x := written.above
  have window : ∀ a ∈ views, AccWindow a := fun a member => by
    obtain ⟨J, nd, rfl⟩ := named a member
    have info := (PassedCall.every b).slot_info nd
    change AccWindow (b.slotPtr J.val)
    change ACC_MEM_LO.toNat ≤ (b.slotPtr J.val).toNat ∧ _ at info
    exact ⟨Nat.le_trans above info.1, by
      have := info.2.1
      change (b.slotPtr J.val).toNat + 88 + _ + _ < 2 ^ 64 at this
      omega⟩
  obtain ⟨_, v1, metas, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, v2, infos, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, v, instruction, run⟩ := (bind_ok_iff ..).mp run
  have step : CpiStep (metasFirstLayout buf entries views groups count).call 0 v t :=
    cpi_require_rc0_elim (err := id) run
  have write : marshalLayout .metasFirst (metasFirstLayout buf entries views groups count) program ixSlice u =
      .ok () v :=
    (bind_ok_iff ..).mpr ⟨_, v1, metas, (bind_ok_iff ..).mpr ⟨_, v2, infos, instruction⟩⟩
  have onlyMem : v = { u with mem := v.mem } := by
    have one := only_mem_metas _ _ _ _ metas
    have two := only_mem_infos _ _ _ _ infos
    have three : v = { v2 with mem := v.mem } := by
      cases instruction
      rfl
    rw [two] at three
    rw [one] at three
    exact three
  have hi : (buf + data).toNat = buf.toNat + data.toNat := u64_add_toNat_noWrap (by omega)
  have fits : (metasFirstLayout buf entries views groups count).Fits buf (buf + data) :=
    CpiBufLayout.Fits.of_metasFirst (Nat.le_refl _) (by omega) (by omega) few.1 few.2
  have scratch : CpiScratchFrame buf (buf + data) { u with stackSp := buf + data } u :=
    ⟨sp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, rfl⟩
  have wire := (marshalLayout_spec fits scratch (Nat.le_refl _) window write).1
  have wired : Wired s t program entries views :=
    ⟨{ u with stackSp := buf + data }, v, _, ixSlice, fun x far => mem x (Nat.le_trans above far), fun _ => (by
      change (buf + data).toNat ≤ _
      omega), wire, step⟩
  have called : v.cpiCalls = s.cpiCalls := by
    rw [onlyMem]
    exact calls
  have one : t.cpiCalls = s.cpiCalls ++
      [cpiCallOf v.mem t.mem ((metasFirstLayout buf entries views groups count).call.inv v)] :=
    (cpiCalls_of_step step).trans (by rw [called])
  have sameLens : t.callerSlotOrigDataLens = s.callerSlotOrigDataLens := by
    rw [CallLinked.lens_of_step step, onlyMem]
    exact lens
  have kept := at_.synced.of_wired at_.held wired one named top at_.lens sameLens
  have spAfter : t.stackSp = buf := by
    have frame := (signedCall_of_run step).frame.stack
    have same : t.stackSp = v.stackSp := by
      unfold StackStep at frame
      exact UInt64.toNat_inj.mp (by omega)
    rw [same, onlyMem]
    exact sp
  have := at_.low
  refine ⟨kept.1, kept.2, sameLens.trans at_.lens, ?_, ?_⟩
  all_goals
    rw [spAfter]
    omega

private theorem alloc_frame {n : UInt64} {s v : SvmState} {buf : Ptr} {room : Nat} (at_ : InSync b room s)
    (aligned : (n + 7 &&& 18446744073709551608) = n) (le : n.toNat ≤ room) (run : stackAlloc n s = .ok buf v) :
    v = { s with stackSp := buf } ∧ buf.toNat + n.toNat = s.stackSp.toNat := by
  have := at_.low
  obtain ⟨-, size, same⟩ := SplTokenSpecs.stackAlloc_ok aligned (by omega) run
  exact ⟨same, size⟩

/-- Offsets into a frame on the stack. -/
private theorem in_frame {buf : Ptr} {size : Nat} (below : buf.toNat + size ≤ STACK_MEM_HI.toNat) (k : UInt64)
    (small : k.toNat ≤ size) : (buf + k).toNat = buf.toNat + k.toNat := by
  have wide : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  exact u64_add_toNat_noWrap (by omega)

theorem InSync.of_systemTransfer {room : Nat} {s t : SvmState} (at_ : InSync b room s) {sys from_ to_ : AccountView}
    {lamports : UInt64} (named : Named b [from_, to_]) (le : 200 ≤ room)
    (run : CPI.systemTransfer sys from_ to_ lamports s = .ok () t) : InSync b (room - 200) t := by
  unfold CPI.systemTransfer at run
  obtain ⟨buf, v, alloc, run⟩ := (bind_ok_iff ..).mp run
  have h200 : (200 : UInt64).toNat = 200 := rfl
  obtain ⟨rfl, size⟩ := alloc_frame (n := 200) at_ (by decide) le alloc
  rw [h200] at size
  have below : buf.toNat + 200 ≤ STACK_MEM_HI.toNat := size ▸ at_.top
  have at184 : (buf + 184).toNat = buf.toNat + 184 := in_frame below 184 (by decide)
  have at188 : (buf + 184 + 4).toNat = buf.toNat + 188 := by
    rw [u64_add_assoc]
    exact in_frame below 188 (by decide)
  obtain ⟨_, u1, one, run⟩ := (bind_ok_iff ..).mp run
  cases one
  obtain ⟨_, u2, two, run⟩ := (bind_ok_iff ..).mp run
  cases two
  have written : OnStack { s with stackSp := buf } (({ s with stackSp := buf }.writeU32 (buf + 184 + 0) 2).writeU64
      (buf + 184 + 4) lamports) :=
    (onStack_u32 _ _ _ (by
      rw [u64_add_0, at184]
      omega)).trans (onStack_u64 _ _ _ (by
      rw [at188]
      omega))
  refine at_.tables (data := 184) (buf := buf) (used := 200) (program := sys) (ixSlice := ⟨buf + 184, 12⟩)
    (entries := [(from_, 1, 1), (to_, 1, 0)]) (views := [from_, to_]) (groups := 0) (count := 0) named size le
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
    ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩ written ?_
  simp only [writeMetasList, writeInfosList, bind_assoc, pure_bind]
  exact run

theorem InSync.of_allocate {room : Nat} {s t : SvmState} (at_ : InSync b room s) {sys acc : AccountView}
    {space : UInt64} {signers : Ptr} (named : Named b [acc]) (le : 128 ≤ room)
    (run : cpiExecAllocate sys acc space signers s = .ok () t) : InSync b (room - 128) t := by
  unfold cpiExecAllocate at run
  obtain ⟨buf, v, alloc, run⟩ := (bind_ok_iff ..).mp run
  have h128 : (128 : UInt64).toNat = 128 := rfl
  obtain ⟨rfl, size⟩ := alloc_frame (n := 128) at_ (by decide) le alloc
  rw [h128] at size
  have below : buf.toNat + 128 ≤ STACK_MEM_HI.toNat := size ▸ at_.top
  have at112 : (buf + 112).toNat = buf.toNat + 112 := in_frame below 112 (by decide)
  have at116 : (buf + 112 + 4).toNat = buf.toNat + 116 := by
    rw [u64_add_assoc]
    exact in_frame below 116 (by decide)
  obtain ⟨_, u1, one, run⟩ := (bind_ok_iff ..).mp run
  cases one
  obtain ⟨_, u2, two, run⟩ := (bind_ok_iff ..).mp run
  cases two
  have written : OnStack { s with stackSp := buf } (({ s with stackSp := buf }.writeU32 (buf + 112 + 0) 8).writeU64
      (buf + 112 + 4) space) :=
    (onStack_u32 _ _ _ (by
      rw [u64_add_0, at112]
      omega)).trans (onStack_u64 _ _ _ (by
      rw [at116]
      omega))
  refine at_.tables (data := 112) (buf := buf) (used := 128) (program := sys) (ixSlice := ⟨buf + 112, 12⟩)
    (entries := [(acc, 1, 1)]) (views := [acc]) (groups := signers) (count := 1) named size le
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
    ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩ written ?_
  simp only [writeMetasList, writeInfosList, bind_assoc, pure_bind]
  exact run

theorem InSync.of_assign {room : Nat} {s t : SvmState} (at_ : InSync b room s) {sys acc : AccountView}
    {owner signers : Ptr} (named : Named b [acc]) (le : 152 ≤ room)
    (run : cpiExecAssign sys acc owner signers s = .ok () t) : InSync b (room - 152) t := by
  unfold cpiExecAssign at run
  obtain ⟨buf, v, alloc, run⟩ := (bind_ok_iff ..).mp run
  have h152 : (152 : UInt64).toNat = 152 := rfl
  obtain ⟨rfl, size⟩ := alloc_frame (n := 152) at_ (by decide) le alloc
  rw [h152] at size
  have below : buf.toNat + 152 ≤ STACK_MEM_HI.toNat := size ▸ at_.top
  have at112 : (buf + 112).toNat = buf.toNat + 112 := in_frame below 112 (by decide)
  have at116 : (buf + 112 + 4).toNat = buf.toNat + 116 := by
    rw [u64_add_assoc]
    exact in_frame below 116 (by decide)
  obtain ⟨_, u1, one, run⟩ := (bind_ok_iff ..).mp run
  cases one
  obtain ⟨_, u2, two, run⟩ := (bind_ok_iff ..).mp run
  have written : OnStack { s with stackSp := buf } u2 :=
    (onStack_u32 _ _ _ (by
      rw [u64_add_0, at112]
      omega)).trans (onStack_copy (by
      rw [at116]
      omega) two)
  refine at_.tables (data := 112) (buf := buf) (used := 152) (program := sys) (ixSlice := ⟨buf + 112, 36⟩)
    (entries := [(acc, 1, 1)]) (views := [acc]) (groups := signers) (count := 1) named size le
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
    ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩ written ?_
  simp only [writeMetasList, writeInfosList, bind_assoc, pure_bind]
  exact run

theorem InSync.of_initializeAccount3 {room : Nat} {s t : SvmState} (at_ : InSync b room s)
    {tok account mint : AccountView} {owner : Ptr} (named : Named b [account, mint]) (le : 224 ≤ room)
    (run : CPI.tokenInitializeAccount3 tok account mint owner s = .ok () t) : InSync b (room - 224) t := by
  unfold CPI.tokenInitializeAccount3 at run
  obtain ⟨buf, v, alloc, run⟩ := (bind_ok_iff ..).mp run
  have h224 : (224 : UInt64).toNat = 224 := rfl
  obtain ⟨rfl, size⟩ := alloc_frame (n := 224) at_ (by decide) le alloc
  rw [h224] at size
  have below : buf.toNat + 224 ≤ STACK_MEM_HI.toNat := size ▸ at_.top
  have at184 : (buf + 184).toNat = buf.toNat + 184 := in_frame below 184 (by decide)
  have at185 : (buf + 184 + 1).toNat = buf.toNat + 185 := by
    rw [u64_add_assoc]
    exact in_frame below 185 (by decide)
  obtain ⟨_, u1, one, run⟩ := (bind_ok_iff ..).mp run
  cases one
  obtain ⟨_, u2, two, run⟩ := (bind_ok_iff ..).mp run
  have written : OnStack { s with stackSp := buf } u2 :=
    (onStack_u8 _ _ _ (by
      rw [u64_add_0, at184]
      omega)).trans (onStack_copy (by
      rw [at185]
      omega) two)
  refine at_.tables (data := 184) (buf := buf) (used := 224) (program := tok) (ixSlice := ⟨buf + 184, 33⟩)
    (entries := [(account, 1, 0), (mint, 0, 0)]) (views := [account, mint]) (groups := 0) (count := 0) named size le
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
    ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩ written ?_
  simp only [writeMetasList, writeInfosList, bind_assoc, pure_bind]
  exact run

theorem InSync.of_allocateRentExempt {room : Nat} {s t : SvmState} (at_ : InSync b room s)
    {sys payer target : AccountView} {owner signers : Ptr} {space : UInt64} {small : space ≤ 10240}
    (named : Named b [payer, target]) (le : 504 ≤ room) (aligned : s.stackSp.toNat % 8 = 0)
    (run : allocateRentExempt sys payer target owner space small signers s = .ok () t) :
    InSync b (room - 504) t := by
  have toTarget : Named b [target] := fun a member => named a (List.mem_cons_of_mem _ member)
  unfold allocateRentExempt at run
  obtain ⟨lamports, r, read, run⟩ := (bind_ok_iff ..).mp run
  have low := at_.low
  obtain ⟨-, -, sp, -, frame⟩ := rentMinimum_ok small ⟨by omega, at_.top⟩ aligned read
  have atRead : InSync b (room - 24) r := at_.stack_only (CreateCall.rent_calls read)
    (SystemCall.keeps_rentMinimum small _ _ _ read).lens
    (fun x far => frame x fun below => below.elim (fun h => absurd h (Nat.not_lt.mpr far)) id) (by omega) (by omega)
  unfold allocateRecord at run
  obtain ⟨_, w, check, creation⟩ := (bind_ok_iff ..).mp run
  obtain ⟨same, -⟩ := requireCreatable_ok check
  rw [same] at creation
  obtain ⟨_, f, fund, rest⟩ := (bind_ok_iff ..).mp creation
  have funded : InSync b (room - 224) f := by
    unfold fundRecord at fund
    obtain ⟨held, g, lamportsRead, fund⟩ := (bind_ok_iff ..).mp fund
    cases lamportsRead
    split at fund
    · exact (atRead.of_systemTransfer named (by omega) fund).mono (by omega)
    · cases fund
      exact atRead.mono (by omega)
  obtain ⟨_, a, allocate, assign⟩ := (bind_ok_iff ..).mp rest
  exact ((funded.of_allocate toTarget (by omega) allocate).of_assign toTarget (by omega) assign).mono (by omega)

private theorem only_mem_words (p : Ptr) : ∀ (words : Contract.Words) (s : SvmState),
    Contract.writeWords p s words = { s with mem := (Contract.writeWords p s words).mem }
  | [], _ => rfl
  | (off, v) :: rest, s => only_mem_words p rest (s.writeU64 (p + off) v)

/-- The first contents of a new account lie after its own header and before the next one. -/
private theorem InSync.contents {room : Nat} {s t : SvmState} (at_ : InSync b room s) {T : Fin ms.length}
    (full : b.nonDup T = true) (words : LeanSVM.Writes) {size : Nat} (small : size ≤ 10240)
    (inside : ∀ w ∈ words.words, w.1.toNat + 8 ≤ size)
    (run : words.emit (b.dataPtr T) (pure ()) s = .ok () t) : InSync b room t := by
  have written : t = Contract.writeWords (b.dataPtr T) s words.words := by
    exact (SvmStep.ok.inj (run.symm.trans (PassedWalk.emit_run words _ s))).2
  have info := b.slot_info full
  have data : (b.dataPtr T).toNat = (b.slotPtr T).toNat + 88 :=
    u64_add_toNat_noWrap (by change (b.slotPtr T.val).toNat + 88 < 2 ^ 64; omega)
  have wide : (b.dataPtr T).toNat + size < 2 ^ 64 := by
    have := info.2.1
    change (b.slotPtr T.val).toNat + 88 + _ + _ < 2 ^ 64 at this
    have cap : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    omega
  have state : t = { s with mem := t.mem } := by
    rw [written]
    exact only_mem_words _ _ _
  have kept := at_.synced.frame (t := t) at_.held ((congrArg SvmState.cpiCalls state).trans rfl)
    fun J nd x lo hi _ => by
      rw [written]
      refine writeWords_outside wide (fun covered => ?_) words.words s inside
      unfold inSpanNat at covered
      by_cases same : J = T
      · subst same
        omega
      · have jFull : (PassedCall.every b).nonDup J = true := nd
        have apart := slots_apart (PassedCall.every b) same jFull (PassedCall.every_full full)
        change (b.slotPtr J.val).toNat + 88 + (b.acct J).data.size + 10240 ≤ (b.slotPtr T).toNat ∨
          (b.slotPtr T).toNat + 88 + (b.acct T).data.size + 10240 ≤ (b.slotPtr J.val).toNat at apart
        omega
  have sp : t.stackSp = s.stackSp := (congrArg SvmState.stackSp state).trans rfl
  exact ⟨kept.1, kept.2, ((congrArg SvmState.callerSlotOrigDataLens state).trans rfl).trans at_.lens,
    sp ▸ at_.low, sp ▸ at_.top⟩

private theorem InSync.signer_write {s t : SvmState} {ι : Type} {signer : PdaSigner ι} {p : Query.Cursor ι}
    {group : Ptr} (at_ : InSync b (STACK_MEM_LO.toNat + 1024) s) (run : signer.write p s = .ok group t) :
    InSync b (STACK_MEM_LO.toNat + 1024 - 160) t ∧ t.stackSp.toNat + 160 = s.stackSp.toNat := by
  have low := at_.low
  have top := at_.top
  have enough : 160 ≤ STACK_MEM_LO.toNat + 1024 := Nat.le_trans (by decide) (Nat.le_add_left 1024 _)
  obtain ⟨w, written, shape, above⟩ := signer.write_frame p s
    ⟨Nat.le_trans (Nat.add_le_add_left (by decide) _) low, top⟩
  obtain ⟨-, same⟩ := SvmStep.ok.inj (written.symm.trans run)
  subst same
  have h160 : (160 : UInt64).toNat = 160 := rfl
  have sp : w.stackSp.toNat + 160 = s.stackSp.toNat := by
    have : (s.stackSp - 160).toNat = s.stackSp.toNat - 160 :=
      (u64_sub_toNat_noWrap (Nat.le_trans enough low)).trans (by rw [h160])
    rw [(congrArg SvmState.stackSp shape).trans rfl]
    change (s.stackSp - 160).toNat + 160 = _
    omega
  refine ⟨at_.stack_only ((congrArg SvmState.cpiCalls shape).trans rfl)
    ((congrArg SvmState.callerSlotOrigDataLens shape).trans rfl) (fun x far => above x (by
      have : STACK_MEM_HI.toNat ≤ x.toNat := far
      omega)) sp enough, sp⟩

/-- A creation of a record keeps every owner and length as last synced. -/
theorem InSync.of_createRecord {ι α β : Type} {create : CreateCall ι α β} {signer : PdaSigner ι}
    {idx : ι → Fin ms.length} (full : ∀ i, b.nonDup (idx i) = true) {p : Query.Cursor ι}
    (slots : ∀ i, p.slot i = b.slotPtr (idx i).val) {v : α} {slot : UInt64} {new : β} {s t : SvmState}
    (at_ : InSync b (STACK_MEM_LO.toNat + 1024) s) (aligned : s.stackSp.toNat % 8 = 0)
    (run : create.run signer v slot new p s = .ok () t) : Synced c ms sg t := by
  unfold CreateCall.run at run
  obtain ⟨signs, _, flag, run⟩ := (bind_ok_iff ..).mp run
  cases flag
  obtain ⟨_, _, need, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨-, same⟩ := (require_ok_iff ..).mp need
  rw [same] at run
  obtain ⟨group, w, write, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨atWrite, sp⟩ := at_.signer_write write
  obtain ⟨_, x, allocate, store⟩ := (bind_ok_iff ..).mp run
  have named : Named b [p.slot create.payer, p.slot create.address.account] := fun a member => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    all_goals exact ⟨_, PassedCall.every_full (full _), slots _⟩
  have enough : 504 ≤ STACK_MEM_LO.toNat + 1024 - 160 :=
    Nat.le_trans (by decide) (Nat.sub_le_sub_right (Nat.le_add_left 1024 _) 160)
  have still : w.stackSp.toNat % 8 = 0 := by omega
  have atAllocate := InSync.of_allocateRentExempt (s := w) (t := x) atWrite named enough still allocate
  rw [slots create.address.account] at store
  have small : create.size.toNat ≤ 10240 := UInt64.le_iff_toNat_le.mp create.small
  exact (atAllocate.contents (full _) _ small (create.inside v slot new signer.bump) store).synced

/-- A creation of a token account keeps every owner and length as last synced. -/
theorem InSync.of_createToken {ι : Type} {create : CreateTokenCall ι} {signer : PdaSigner ι}
    {idx : ι → Fin ms.length} (full : ∀ i, b.nonDup (idx i) = true) {p : Query.Cursor ι}
    (slots : ∀ i, p.slot i = b.slotPtr (idx i).val) {s t : SvmState}
    (at_ : InSync b (STACK_MEM_LO.toNat + 1024) s) (aligned : s.stackSp.toNat % 8 = 0)
    (run : create.run signer p s = .ok () t) : Synced c ms sg t := by
  unfold CreateTokenCall.run at run
  obtain ⟨signs, _, flag, run⟩ := (bind_ok_iff ..).mp run
  cases flag
  obtain ⟨_, _, need, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨-, same⟩ := (require_ok_iff ..).mp need
  rw [same] at run
  obtain ⟨_, _, classic, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨same, -⟩ := CPI.checkTokenProg_sound _ _ _ classic
  rw [same] at run
  obtain ⟨_, _, wrapped, run⟩ := (bind_ok_iff ..).mp run
  rw [(CreateTokenCall.requireNotWrappedSol_ok wrapped).1] at run
  obtain ⟨group, w, write, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨atWrite, sp⟩ := at_.signer_write write
  obtain ⟨_, x, allocate, init⟩ := (bind_ok_iff ..).mp run
  have named (i j : ι) : Named b [p.slot i, p.slot j] := fun a member => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    all_goals exact ⟨_, PassedCall.every_full (full _), slots _⟩
  have enough : 504 + 224 ≤ STACK_MEM_LO.toNat + 1024 - 160 :=
    Nat.le_trans (by decide) (Nat.sub_le_sub_right (Nat.le_add_left 1024 _) 160)
  have still : w.stackSp.toNat % 8 = 0 := by omega
  have atAllocate := InSync.of_allocateRentExempt (s := w) (t := x) atWrite (named _ _)
    (Nat.le_trans (Nat.le_add_right _ _) enough) still allocate
  exact (atAllocate.of_initializeAccount3 (named _ _) (Nat.le_sub_of_add_le (Nat.add_comm _ _ ▸ enough)) init).synced

/-- A creation step keeps every owner and length as last synced. -/
theorem InSync.of_newAccount {ι α β : Type} {new : NewAccount ι α β} {signer : PdaSigner ι}
    {idx : ι → Fin ms.length} (full : ∀ i, b.nonDup (idx i) = true) {p : Query.Cursor ι}
    (slots : ∀ i, p.slot i = b.slotPtr (idx i).val) {v : α} {slot : UInt64} {computed : β} {s t : SvmState}
    (at_ : InSync b (STACK_MEM_LO.toNat + 1024) s) (aligned : s.stackSp.toNat % 8 = 0)
    (run : new.run signer v slot computed p s = .ok () t) : Synced c ms sg t := by
  cases new with
  | record create => exact InSync.of_createRecord full slots at_ aligned run
  | token create => exact InSync.of_createToken full slots at_ aligned run

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.InSync."

end LeanSVM.Verify
