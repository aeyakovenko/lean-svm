import LeanSVM.Verify.DslCpiMintBurn

/-!
# LeanSVM.Verify.DslCpiSignedBurnStage

Staging and forward execution of the 3-seed PDA-signed SPL `Burn` CPI (`CPI.tokenBurnSigned`):
1. `SignedBurnRequest.stage` runs the wrapper up to `sysInvokeSignedC` and specifies the staged state,
2. `BurnReady.burned` executes the staged call forward with exact balance and supply deltas.

The backward direction is `SignedBurnRequest.burned_of_run` in `DslCpiBurnBackward`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslCpiMintBurn

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslCpiEffect LeanSVM.Verify.DslCpiTraceErr

/-! ### 5. Signed SPL `Burn` Staging & Forward Execution (`SignedBurn`) -/

section SignedBurn
open LeanSVM.CPI MathSpecs CpiInvokeAuto ConstructiveTokenOpsAuto CpiSlotEffect
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem)

/-- Concrete staging request for 3-seed PDA-signed `CPI.tokenBurnSigned` (opcode 8). -/
structure SignedBurnRequest where
  token   : AccountView
  account : AccountView
  mint    : AccountView
  auth    : AccountView
  amount  : UInt64
  tag     : UInt32
  seed    : Ptr
  bump    : UInt8

namespace SignedBurnRequest
variable (q : SignedBurnRequest)

abbrev run := tokenBurnSigned q.token q.account q.mint q.auth q.amount q.tag q.seed q.bump
def views : List AccountView := [q.account, q.mint, q.auth]
def entries : List MetaEntry := [(q.account, 1, 0), (q.mint, 1, 0), (q.auth, 0, 1)]
def layout (b : Ptr) : CpiBufLayout := metasFirstLayout (b - 272) (entries q) (views q) (b + 80) 1

private def table (s : SvmState) (b : Ptr) : SvmState :=
  (({ s with stackSp := b }.writeU64 (b + 0) q.account).writeU64 (b + 8) q.mint).writeU64 (b + 16) q.auth

def prepared (s : SvmState) (b : Ptr) : SvmState :=
  SvmStep.state (writePdaSigner3 (b + 24) q.tag q.seed q.bump (table q s b))

private theorem loadTable (s : SvmState) (b : Ptr) (fit : b.toNat + 96 ≤ 2 ^ 64) :
    let u := prepared q s b
    u.stackSp = b ∧ u.readU64 (b + 0) = q.account ∧ u.readU64 (b + 8) = q.mint ∧ u.readU64 (b + 16) = q.auth := by
  have base : (b + 24).toNat = b.toNat + 24 := u64_add_toNat_noWrap (show b.toNat + 24 < 2 ^ 64 by omega)
  have ok : writePdaSigner3 (b + 24) q.tag q.seed q.bump (table q s b) = .ok (b + 24 + 56) (prepared q s b) := rfl
  obtain ⟨_, sp, _, _, _, _, _, fr, _⟩ := CpiStaging.writePdaSigner3_ok_spec _ _ _ _ _ _ _ (by omega) ok
  have keep (i : Ptr) (h : i.toNat ≤ 16) :
      (prepared q s b).readU64 (b + i) = (table q s b).readU64 (b + i) := by
    have e : (b + i).toNat = b.toNat + i.toNat := u64_add_toNat_noWrap (by omega)
    refine readU64_eq_of_memEqRange (by omega) fun x hx => fr x ?_
    unfold inSpan at hx
    unfold inSpanNat
    have w : (8 : UInt64).toNat = 8 := rfl
    omega
  refine ⟨sp, ?_⟩
  rw [keep 0 (by decide), keep 8 (by decide), keep 16 (by decide)]
  have bound (i : Ptr) (h : i.toNat ≤ 16) : b.toNat + i.toNat + 8 ≤ 2 ^ 64 := by omega
  unfold table
  rw [readU64_writeU64_field_disj _ b 0 16 _ (by decide) (bound _ (by decide)) (bound _ (by decide)),
    readU64_writeU64_field_disj _ b 0 8 _ (by decide) (bound _ (by decide)) (bound _ (by decide)),
    readU64_writeU64_field_disj _ b 8 16 _ (by decide) (bound _ (by decide)) (bound _ (by decide))]
  simp

private def issue (b : Ptr) (acc m a : AccountView) : SolanaM Unit := do
  let buf ← stackAlloc 272
  let metas := buf + 40
  let infos := buf + 88
  let data := buf + 256
  storeU8 data 0 8
  storeU64 data 1 q.amount
  writeMeta metas acc 1 0
  writeMeta (metas + 16) m 1 0
  writeMeta (metas + 32) a 0 1
  writeAccountInfo infos acc
  writeAccountInfo (infos + 56) m
  writeAccountInfo (infos + 112) a
  writeInstruction buf q.token.keyPtr metas 3 data 9
  SignedMint.invoke ⟨buf, infos, 3, b + 80, 1⟩

private theorem reduce (s : SvmState) (b : Ptr) (eq : b = s.stackSp - 96) (fit : b.toNat + 96 ≤ 2 ^ 64) :
    run q s = issue q b q.account q.mint q.auth (prepared q s b) := by
  have alloc : stackAlloc 96 s = .ok b { s with stackSp := b } := by
    subst b
    rfl
  unfold run tokenBurnSigned
  rw [show ∀ k : Ptr → SolanaM Unit, (stackAlloc 96 >>= k) s = k b { s with stackSp := b }
      from fun k => by simp only [Bind.bind, SolanaM.bind, alloc]]
  have stores (k : SolanaM Unit) :
      (do
        storeU64 b 0 q.account
        storeU64 b 8 q.mint
        storeU64 b 16 q.auth
        let _ ← writePdaSigner3 (b + 24) q.tag q.seed q.bump
        k) { s with stackSp := b } = k (prepared q s b) := rfl
  unfold writePdaSigner3 at stores
  simp only [bind_assoc, pure_bind, u64_add_assoc, UInt64.reduceAdd] at stores
  simp only [u64_add_assoc, UInt64.reduceAdd]
  rw [stores]
  obtain ⟨_, acc, m, a⟩ := loadTable q s b fit
  let exec : SolanaM Unit := do
    let acc ← loadU64 b 0
    let m ← loadU64 b 8
    let a ← loadU64 b 16
    issue q b acc m a
  refine Eq.trans (b := exec (prepared q s b)) (congrFun ?_ (prepared q s b)) ?_
  · rfl
  · generalize prepared q s b = u at acc m a ⊢
    have load (off : UInt64) (f : UInt64 → SolanaM Unit) :
        (loadU64 b off >>= f) u = f (u.readU64 (b + off)) u := rfl
    unfold exec
    rw [load, acc, load, m, load, a]

private theorem seq {m : SolanaM Unit} {f : Unit → SolanaM Unit} {s t : SvmState} (ok : m s = .ok () t) :
    (m >>= f) s = f () t := by
  simp only [Bind.bind, SolanaM.bind, ok]

/-- Deterministic staged `SvmState` immediately before `sysInvokeSignedC` inside
    `CPI.tokenBurnSigned`: preserves `cpiBaselineMem`, `cpiHandler`, `txDataAllocated`,
    `callerProgramId`, `callerSlotPrivileges`, `callerSlotOrigDataLens`, and `linkedCalleeProgs`
    from `s`. -/
def staged (s : SvmState) (b : Ptr) : SvmState :=
  let L := layout q b
  let s0 := { prepared q s b with stackSp := b - 272 }
  let s2 := SvmStep.state
    ((storeU8 (b - 272 + 256) 0 8 >>= fun _ => storeU64 (b - 272 + 256) 1 q.amount) s0)
  let sM := SvmStep.state (writeMetasList L.metasPtr L.entries s2)
  let sI := SvmStep.state (writeInfosList L.infosPtr L.views sM)
  SvmStep.state (CPI.writeInstruction (b - 272) q.token.keyPtr L.metasPtr
    (UInt64.ofNat L.entries.length) (b - 272 + 256) 9 sI)

/-- Staging theorem for `CPI.tokenBurnSigned`: establishes the exact deterministic staged state
    `u := staged q s b`, `CpiInvokeSpec`, `CpiScratchFrame`, `CfgKept`, the 9-byte SPL `Burn`
    instruction `[8] ++ u64ToLeBytes q.amount`, and `run q s = SignedMint.invoke L.call u`. -/
theorem stage (s : SvmState) (room : StackRoom s 369) (mem : ∀ a ∈ views q, inAccMem a 88) :
    let b := s.stackSp - 96
    let L := layout q b
    let u := staged q s b
    CpiInvokeSpec (prepared q s b) u L.call q.token ⟨b - 272 + 256, 9⟩ L.entries L.views ∧
      CpiScratchFrame (b - 272) (prepared q s b).stackSp (prepared q s b) u ∧
      CpiStaging.CfgKept (prepared q s b) u ∧
      memReadBytes u.mem (L.call.inv u).dataPtr 9 = [8] ++ u64ToLeBytes q.amount ∧
      run q s = SignedMint.invoke L.call u := by
  intro b L u
  have lo := room.1
  have hi := room.2
  have base : b.toNat = s.stackSp.toNat - 96 := u64_sub_toNat_noWrap (show 96 ≤ s.stackSp.toNat by omega)
  have bound := s.stackSp.toNat_lt
  have fit : b.toNat + 96 ≤ 2 ^ 64 := by omega
  have sp := (loadTable q s b fit).1
  have rest : StackRoom (prepared q s b) 272 := by
    rw [StackRoom, sp]
    exact ⟨by omega, by omega⟩
  have nz : 272 < (prepared q s b).stackSp := by
    rw [sp]
    exact UInt64.lt_iff_toNat_lt.mpr (show 272 < b.toNat by omega)
  obtain ⟨alloc, bg, _⟩ := CpiScratchBudget.alloc_frame_eq (reserve := 272) rfl rest nz
    (congrArg (· - 272) sp)
  have layoutFit : L.Fits (b - 272) (prepared q s b).stackSp :=
    bg.fits_metasFirst (entries := entries q) (views := views q) (groups := b + 80) (count := 1)
      (by decide : 40 + 16 * 3 + 56 * 3 ≤ (272 : UInt64).toNat) (by decide : 3 ≤ 255) (by decide : 3 ≤ 255)
  obtain ⟨s2, sM, sI, u', data, metas, infos, hdr, wire, frame, kept, _, _, _, payload, _⟩ :=
    CpiStaging.stageWord (L := L) (km := 40) (ki := 88) (kd := 256) q.token 8 q.amount bg layoutFit mem rfl rfl rfl
      (by decide) (by decide : 40 + 16 * 3 ≤ 256) (by decide : 88 + 56 * 3 ≤ 256) (by decide)
  have hStaged : u' = u := by
    change u' = staged q s b
    simp only [staged]
    change u' = SvmStep.state (CPI.writeInstruction (b - 272) q.token.keyPtr L.metasPtr
      (UInt64.ofNat L.entries.length) (b - 272 + 256) 9
      (SvmStep.state (writeInfosList L.infosPtr L.views
        (SvmStep.state (writeMetasList L.metasPtr L.entries
          (SvmStep.state ((storeU8 (b - 272 + 256) 0 8 >>= fun _ => storeU64 (b - 272 + 256) 1 q.amount)
            { prepared q s b with stackSp := b - 272 })))))))
    rw [data]
    dsimp only [SvmStep.state]
    rw [metas]
    dsimp only [SvmStep.state]
    rw [infos]
    dsimp only [SvmStep.state]
    rw [hdr]
  subst hStaged
  have size : (8 :: u64ToLeBytes q.amount : List UInt8).length = 9 := by simp [u64ToLeBytes]
  refine ⟨wire, frame, kept, wire.bytes_of_ready_len payload size, ?_⟩
  rw [reduce q s b rfl fit]
  unfold issue
  simp only [L, layout, metasFirstLayout, entries, views, List.length_cons, List.length_nil,
    writeMetasList, writeInfosList, Nat.reduceAdd, Nat.reduceMul, show UInt64.ofNat 88 = 88 from rfl, u64_add_assoc,
    UInt64.reduceAdd] at metas infos
  simp only [bind_ok_iff] at data metas infos
  obtain ⟨⟨⟩, _, op, amt⟩ := data
  obtain ⟨⟨⟩, _, m1, ⟨⟩, _, m2, ⟨⟩, _, m3, -, rfl⟩ := metas
  obtain ⟨⟨⟩, _, i1, ⟨⟩, _, i2, ⟨⟩, _, i3, -, rfl⟩ := infos
  rw [show ∀ k : Ptr → SolanaM Unit, (stackAlloc 272 >>= k) (prepared q s b) =
    k (b - 272) { prepared q s b with stackSp := b - 272 } from fun _ => by
      simp only [Bind.bind, SolanaM.bind, alloc]]
  dsimp only
  simp only [u64_add_assoc, UInt64.reduceAdd] at op amt m1 m2 m3 i1 i2 i3 ⊢
  change writeInstruction (b - 272) q.token.keyPtr (b - 272 + 40) 3 (b - 272 + 256) 9 _ = _ at hdr
  rw [seq op, seq amt, seq m1, seq m2, seq m3, seq i1, seq i2, seq i3, seq hdr]
  rfl

/-- Every address at or above the caller's stack pointer is untouched by `SignedBurnRequest.prepared`. -/
theorem prepared_mem_above (s : SvmState) (room : StackRoom s 369) (x : Ptr)
    (hx : s.stackSp.toNat ≤ x.toNat) :
    (prepared q s (s.stackSp - 96)).mem x = s.mem x := by
  let b := s.stackSp - 96
  have lo := room.1
  have hi := room.2
  have hStackHi : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have base : b.toNat = s.stackSp.toNat - 96 := u64_sub_toNat_noWrap (show 96 ≤ s.stackSp.toNat by omega)
  have h24 : (24 : Ptr).toNat = 24 := rfl
  have base24 : (b + 24).toNat = b.toNat + 24 := u64_add_toNat_noWrap (by omega)
  have ok : writePdaSigner3 (b + 24) q.tag q.seed q.bump (table q s b) =
      .ok (b + 24 + 56) (prepared q s b) := rfl
  obtain ⟨_, _, _, _, _, _, _, fr, _⟩ :=
    CpiStaging.writePdaSigner3_ok_spec _ _ _ _ _ _ _ (by omega) ok
  rw [fr x (by
    unfold inSpanNat
    omega)]
  unfold table
  have hOut (off : Ptr) (hOff : off.toNat ≤ 16) : ¬ inSpan (b + off) 8 x := by
    unfold inSpan
    have hAdd : (b + off).toNat = b.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    have h8 : (8 : UInt64).toNat = 8 := rfl
    omega
  have hNW (off : Ptr) (hOff : off.toNat ≤ 16) : (b + off).toNat + 8 ≤ 2 ^ 64 := by
    rw [u64_add_toNat_noWrap (by omega)]
    omega
  rw [mem_writeU64_outside_span _ (b + 16) x q.auth (hNW 16 (by decide)) (hOut 16 (by decide)),
    mem_writeU64_outside_span _ (b + 8) x q.mint (hNW 8 (by decide)) (hOut 8 (by decide)),
    mem_writeU64_outside_span _ (b + 0) x q.account (hNW 0 (by decide)) (hOut 0 (by decide))]

/-- Every address at or above the caller's stack pointer is untouched by any state `u` satisfying
    `CpiInvokeSpec` over `SignedBurnRequest.prepared`
    (in particular `u = SignedBurnRequest.staged q s (s.stackSp - 96)`). -/
theorem staged_mem_above (s : SvmState) (room : StackRoom s 369)
    {u : SvmState} {call : CpiCallArgs} {ix : ByteSlice} {entries : List MetaEntry}
    {views : List AccountView}
    (hWire : CpiInvokeSpec (prepared q s (s.stackSp - 96)) u call q.token ix entries views)
    (x : Ptr) (hx : s.stackSp.toNat ≤ x.toNat) :
    u.mem x = s.mem x := by
  have lo := room.1
  have hi := room.2
  have hStackHi : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have base : (s.stackSp - 96).toNat = s.stackSp.toNat - 96 :=
    u64_sub_toNat_noWrap (show 96 ≤ s.stackSp.toNat by omega)
  have sp : (prepared q s (s.stackSp - 96)).stackSp = s.stackSp - 96 :=
    (loadTable q s (s.stackSp - 96) (by omega)).1
  exact (hWire.above x (by
    rw [sp]
    omega)).trans (prepared_mem_above q s room x hx)

/-- Exposes the staged instruction header's `metasPtr`, `metasLen`, `cpiMetaFlagsValid`, and
    the preserved 3-seed PDA signer buffer `Pda3BufAt u (b + 24) q.tag q.seed q.bump`. -/
theorem staged_wire_meta (s : SvmState) (room : StackRoom s 369) (mem : ∀ a ∈ views q, inAccMem a 88) :
    let b := s.stackSp - 96
    let L := layout q b
    let u := staged q s b
    (L.call.inv u).metasPtr = b - 272 + 40 ∧
    (L.call.inv u).metasLen = 3 ∧
    cpiMetaFlagsValid u.mem (L.call.inv u).metasPtr (L.call.inv u).metasLen.toNat = true ∧
    SplTokenSpecs.Pda3BufAt u (b + 24) q.tag q.seed q.bump := by
  intro b L u
  have lo := room.1
  have hi := room.2
  have hStackHi : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have base : b.toNat = s.stackSp.toNat - 96 := u64_sub_toNat_noWrap (show 96 ≤ s.stackSp.toNat by omega)
  have fit : b.toNat + 96 ≤ 2 ^ 64 := by omega
  have h24 : (24 : Ptr).toNat = 24 := rfl
  have base24 : (b + 24).toNat = b.toNat + 24 := u64_add_toNat_noWrap (by omega)
  have sp := (loadTable q s b fit).1
  have rest : StackRoom (prepared q s b) 272 := by
    rw [StackRoom, sp]
    exact ⟨by omega, by omega⟩
  have nz : 272 < (prepared q s b).stackSp := by
    rw [sp]
    exact UInt64.lt_iff_toNat_lt.mpr (show 272 < b.toNat by omega)
  obtain ⟨_, bg, _⟩ := CpiScratchBudget.alloc_frame_eq (reserve := 272) rfl rest nz
    (congrArg (· - 272) sp)
  have layoutFit : L.Fits (b - 272) (prepared q s b).stackSp :=
    bg.fits_metasFirst (entries := entries q) (views := views q) (groups := b + 80) (count := 1)
      (by decide : 40 + 16 * 3 + 56 * 3 ≤ (272 : UInt64).toNat) (by decide : 3 ≤ 255) (by decide : 3 ≤ 255)
  obtain ⟨_, _, _, u', data, metas, infos, hdr, wire, _, _, _, _, ixHdr, _, _, hFlags⟩ :=
    CpiStaging.stageWord (L := L) (km := 40) (ki := 88) (kd := 256) q.token 8 q.amount bg layoutFit mem rfl rfl rfl
      (by decide) (by decide : 40 + 16 * 3 ≤ 256) (by decide : 88 + 56 * 3 ≤ 256) (by decide)
  have hStaged : u' = u := by
    change u' = staged q s b
    simp only [staged]
    change u' = SvmStep.state (CPI.writeInstruction (b - 272) q.token.keyPtr L.metasPtr
      (UInt64.ofNat L.entries.length) (b - 272 + 256) 9
      (SvmStep.state (writeInfosList L.infosPtr L.views
        (SvmStep.state (writeMetasList L.metasPtr L.entries
          (SvmStep.state ((storeU8 (b - 272 + 256) 0 8 >>= fun _ => storeU64 (b - 272 + 256) 1 q.amount)
            { prepared q s b with stackSp := b - 272 })))))))
    rw [data]
    dsimp only [SvmStep.state]
    rw [metas]
    dsimp only [SvmStep.state]
    rw [infos]
    dsimp only [SvmStep.state]
    rw [hdr]
  have hM : (L.call.inv u).metasPtr = b - 272 + 40 := hStaged ▸ ixHdr.2.2.1
  have hL : (L.call.inv u).metasLen = 3 := hStaged ▸ ixHdr.2.2.2.1
  have hFl : cpiMetaFlagsValid u.mem (L.call.inv u).metasPtr (L.call.inv u).metasLen.toNat = true := by
    rw [hM, hL, ← hStaged]
    exact hFlags (fun e he => by
      simp only [L, layout, metasFirstLayout, entries, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      all_goals dsimp only
      all_goals decide)
  have ok : writePdaSigner3 (b + 24) q.tag q.seed q.bump (table q s b) =
      .ok (b + 24 + 56) (prepared q s b) := rfl
  obtain ⟨_, _, _, _, _, _, hPdaPrep, _, _⟩ :=
    CpiStaging.writePdaSigner3_ok_spec _ _ _ _ _ _ _ (by omega) ok
  have hPdaU : SplTokenSpecs.Pda3BufAt u (b + 24) q.tag q.seed q.bump := by
    rw [← hStaged]
    have hRd64 : ∀ (off : Ptr), off.toNat ≤ 64 →
        u'.readU64 (b + 24 + off) = (prepared q s b).readU64 (b + 24 + off) := by
      intro off hOff
      have hA : (b + 24 + off).toNat = b.toNat + 24 + off.toNat := by
        rw [u64_add_toNat_noWrap (by omega)]
        omega
      exact readU64_eq_of_memEqRange (by omega) fun x hx => by
        unfold inSpan at hx
        have h8 : (8 : UInt64).toNat = 8 := rfl
        exact wire.above x (by
          rw [sp]
          omega)
    refine ⟨?_, ?_,
      (hRd64 8 (by decide)).trans hPdaPrep.2.2.1,
      (hRd64 16 (by decide)).trans hPdaPrep.2.2.2.1,
      (hRd64 24 (by decide)).trans hPdaPrep.2.2.2.2.1,
      (hRd64 32 (by decide)).trans hPdaPrep.2.2.2.2.2.1,
      (hRd64 40 (by decide)).trans hPdaPrep.2.2.2.2.2.2.1,
      (hRd64 48 (by decide)).trans hPdaPrep.2.2.2.2.2.2.2.1,
      (hRd64 56 (by decide)).trans hPdaPrep.2.2.2.2.2.2.2.2.1,
      (hRd64 64 (by decide)).trans hPdaPrep.2.2.2.2.2.2.2.2.2⟩
    · rw [← hPdaPrep.1]
      exact readU32_eq_of_memEqRange (by omega) fun x hx => by
        unfold inSpan at hx
        have h4 : (4 : UInt64).toNat = 4 := rfl
        exact wire.above x (by
          rw [sp]
          omega)
    · rw [← hPdaPrep.2.1]
      have h4 : (4 : Ptr).toNat = 4 := rfl
      exact wire.above (b + 24 + 4) (by
        rw [sp, u64_add_toNat_noWrap (by omega)]
        omega)
  exact ⟨hM, hL, hFl, hPdaU⟩

end SignedBurnRequest

/-- The two SPL `Burn` word updates (source balance - amount, mint supply - amount),
    before applying the runtime write windows. -/
def signedBurnUpdate (s : SvmState) (src mint : CpiAccountInfo) (amount : UInt64) : Ptr → UInt8 :=
  memWriteU64 (memWriteU64 s.mem (src.dataPtr + 64) (s.readU64 (src.dataPtr + 64) - amount))
    (mint.dataPtr + 36) (s.readU64 (mint.dataPtr + 36) - amount)

/-- Checked SPL `Burn` fields and runtime admission conditions on the staged instruction
    (owner-only path, no matching delegate). -/
structure BurnReady (u : SvmState) (call : CpiCallArgs) (src mint auth : CpiAccountInfo)
    (amount : UInt64) : Prop where
  defaultHandler : u.cpiHandler = defaultCpiHandler
  token : isSplTokenV1Inv u.mem (call.inv u)
  resolve : resolveDefaultCpiInfos u.mem (call.inv u) = some [src, mint, auth]
  geom : ∃ vs, CpiCommitAuto.CpiSlotsGeom [src, mint, auth] vs
  passed : src ∈ (call.inv u).infos ∧ mint ∈ (call.inv u).infos
  srcWrite : cpiCalleeIsWritable u.mem (call.inv u) 0 src = true
  mintWrite : cpiCalleeIsWritable u.mem (call.inv u) 1 mint = true
  signed : cpiCalleeIsSigner u.mem (call.inv u) 2 auth = true
  srcOwner : memEq32 u.mem src.ownerPtr (call.inv u).progKeyPtr = true
  mintOwner : memEq32 u.mem mint.ownerPtr (call.inv u).progKeyPtr = true
  sizes : src.dataLen = 165 ∧ mint.dataLen = 82
  init : u.mem (mint.dataPtr + 45) = 1 ∧ u.mem (src.dataPtr + 108) = 1
  nonNative : memReadU32 u.mem (src.dataPtr + 109) = 0
  srcMint : memEq32 u.mem src.dataPtr mint.keyPtr = true
  owner : memEq32 u.mem (src.dataPtr + 32) auth.keyPtr = true
  noDelegate : (memReadU32 u.mem (src.dataPtr + 72) == 1 &&
    memEq32 u.mem (src.dataPtr + 76) auth.keyPtr) = false
  debit : amount.toNat ≤ (u.readU64 (src.dataPtr + 64)).toNat
  supply : amount.toNat ≤ (u.readU64 (mint.dataPtr + 36)).toNat
  runtime : SignedMint.Admitted u call (signedBurnUpdate u src mint amount)

/-- Forward execution theorem for a staged SPL `Burn` CPI: returns `.ok () t` with exact
    `SignedCpiCallSpec`, source balance `bal0 - amount`, and mint supply `sup0 - amount`. -/
theorem BurnReady.burned {u : SvmState} {call : CpiCallArgs} {src mint auth : CpiAccountInfo}
    {amount : UInt64} (h : BurnReady u call src mint auth amount)
    (size : (call.inv u).dataLen = 9)
    (bytes : memReadBytes u.mem (call.inv u).dataPtr 9 = [8] ++ u64ToLeBytes amount) :
    ∃ t, SignedMint.invoke call u = .ok () t ∧ SignedCpiCallSpec call u t ∧
      t.readU64 (src.dataPtr + 64) = u.readU64 (src.dataPtr + 64) - amount ∧
      t.readU64 (mint.dataPtr + 36) = u.readU64 (mint.dataPtr + 36) - amount := by
  change u.mem (call.inv u).dataPtr :: memReadBytes u.mem ((call.inv u).dataPtr + 1) 8 =
    8 :: u64ToLeBytes amount at bytes
  rw [memReadBytes_8_eq_u64ToLeBytes] at bytes
  obtain ⟨op, data⟩ := List.cons.inj bytes
  have amt := u64ToLeBytes_injective data
  have ok := burn_handler_succeeds h.token (size.symm ▸ UInt64.le_refl 9) op h.resolve
    h.srcWrite h.mintWrite h.signed h.srcOwner h.mintOwner h.sizes.1 h.sizes.2 h.init.1 h.init.2
    h.nonNative h.srcMint h.owner h.noDelegate (amt.symm ▸ h.debit) (amt.symm ▸ h.supply)
  rw [amt, ← h.defaultHandler] at ok
  obtain ⟨t, run, signed⟩ := h.runtime.exec ok
  have res : resolveCpiInfos u.mem (call.inv u) = some [src, mint, auth] := by
    have valid := h.resolve
    unfold resolveDefaultCpiInfos at valid
    split at valid
    · contradiction
    · rename_i bounds
      rw [resolveCpiInfos_eq_resolveDefaultCpiInfos _ _ (Bool.not_eq_true .. |>.mp bounds), h.resolve]
  obtain ⟨vs, geo⟩ := h.geom
  have sx := ownedSlot signed res geo (i := 0) (by simp) h.passed.1
    (cpiMetaAllowsWrite_of_calleeWritable _ _ _ _ h.srcWrite) h.srcOwner
  have mx := ownedSlot signed res geo (i := 1) (by simp) h.passed.2
    (cpiMetaAllowsWrite_of_calleeWritable _ _ _ _ h.mintWrite) h.mintOwner
  have srcW := sx.word 64 (show 64 + 8 ≤ src.dataLen.toNat by simp [h.sizes.1])
  have mintW := mx.word 36 (show 36 + 8 ≤ mint.dataLen.toNat by simp [h.sizes.2])
  have proposed : proposal call u = signedBurnUpdate u src mint amount := congrArg Prod.snd ok
  rw [proposed] at srcW mintW
  have bounds (j : Nat) (hj : j < 3) :
      ([src, mint, auth][j]'hj).dataPtr.toNat + ([src, mint, auth][j]'hj).dataLen.toNat ≤ 2 ^ 64 := by
    have sh := geo.shape j hj
    rw [sh.ptrs.2.2.2.1]
    exact Nat.le_of_lt sh.accNW
  have sb : src.dataPtr.toNat + src.dataLen.toNat ≤ 2 ^ 64 := bounds 0 (by decide)
  have mb : mint.dataPtr.toNat + mint.dataLen.toNat ≤ 2 ^ 64 := bounds 1 (by decide)
  rw [h.sizes.1] at sb
  rw [h.sizes.2] at mb
  change src.dataPtr.toNat + 165 ≤ _ at sb
  change mint.dataPtr.toNat + 82 ≤ _ at mb
  have s64 : (src.dataPtr + 64).toNat = src.dataPtr.toNat + 64 := u64_add_toNat_noWrap (by svm_frame_arith)
  have m36 : (mint.dataPtr + 36).toNat = mint.dataPtr.toNat + 36 := u64_add_toNat_noWrap (by svm_frame_arith)
  have sep := (geo.disjoint 0 1 (by simp) (by simp) (by simp)).1
  have ss := (geo.shape 0 (by simp)).ptrs.2.2.2.1
  have ms := (geo.shape 1 (by simp)).ptrs.2.2.2.1
  simp only [List.getElem_cons_zero, List.getElem_cons_succ, h.sizes.1, h.sizes.2] at sep ss ms
  have dis : spansDisjoint (src.dataPtr + 64) 8 (mint.dataPtr + 36) 8 := by
    unfold spansDisjoint
    svm_frame_arith
  have both := twoWords (mem := u.mem) (u.readU64 (src.dataPtr + 64) - amount)
    (u.readU64 (mint.dataPtr + 36) - amount) (by omega) (by omega) dis
  exact ⟨_, run, signed, srcW.trans both.1, mintW.trans both.2.1⟩

end SignedBurn

end LeanSVM.Verify.DslCpiMintBurn

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslCpiMintBurn."
