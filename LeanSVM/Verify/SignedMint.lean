import LeanSVM.Verify.ConstructiveCpiFwd
import LeanSVM.Verify.CpiSlotEffect
import LeanSVM.Verify.CpiStaging
import LeanSVM.Verify.SymExec
import LeanSVM.Verify.ConstructiveTokenOpsAuto

/-! Stage the SPL MintTo instruction used by the SDK's signed mint helper. -/
namespace LeanSVM.Verify.SignedMint
open LeanSVM LeanSVM.CPI LeanSVM.Verify MathSpecs CpiInvokeAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem)

private abbrev stepState {α : Type} : SvmStep α → SvmState := SvmStep.state

structure Request where
  token : AccountView
  mint : AccountView
  dest : AccountView
  auth : AccountView
  amount : UInt64
  tag : UInt32
  seed : Ptr
  bump : UInt8

variable (q : Request)

abbrev run := tokenMintToSigned q.token q.mint q.dest q.auth q.amount q.tag q.seed q.bump
def views := [q.mint, q.dest, q.auth]
def entries : List MetaEntry := [(q.mint, 1, 0), (q.dest, 1, 0), (q.auth, 0, 1)]
def layout (b : Ptr) : CpiBufLayout := metasFirstLayout (b - 272) (entries q) (views q) (b + 80) 1

private def table (s : SvmState) (b : Ptr) : SvmState :=
  (({ s with stackSp := b }.writeU64 (b + 0) q.mint).writeU64 (b + 8) q.dest).writeU64 (b + 16) q.auth

def prepared (s : SvmState) (b : Ptr) :=
  stepState (writePdaSigner3 (b + 24) q.tag q.seed q.bump (table q s b))

private theorem loadTable (s : SvmState) (b : Ptr) (fit : b.toNat + 96 ≤ 2 ^ 64) :
    let u := prepared q s b
    u.stackSp = b ∧ u.readU64 (b + 0) = q.mint ∧ u.readU64 (b + 8) = q.dest ∧ u.readU64 (b + 16) = q.auth := by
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

abbrev invoke (call : CpiCallArgs) : SolanaM Unit := do
  let rc ← sysInvokeSignedC call.ixPtr call.infosPtr call.infosLen call.seedsPtr call.seedsLen
  SolanaM.require (rc == 0) rc

private def issue (b : Ptr) (m d a : AccountView) : SolanaM Unit := do
  let buf ← stackAlloc 272
  let metas := buf + 40
  let infos := buf + 88
  let data := buf + 256
  storeU8 data 0 7
  storeU64 data 1 q.amount
  writeMeta metas m 1 0
  writeMeta (metas + 16) d 1 0
  writeMeta (metas + 32) a 0 1
  writeAccountInfo infos m
  writeAccountInfo (infos + 56) d
  writeAccountInfo (infos + 112) a
  writeInstruction buf q.token.keyPtr metas 3 data 9
  invoke ⟨buf, infos, 3, b + 80, 1⟩

private theorem reduce (s : SvmState) (b : Ptr) (eq : b = s.stackSp - 96) (fit : b.toNat + 96 ≤ 2 ^ 64) :
    run q s = issue q b q.mint q.dest q.auth (prepared q s b) := by
  have alloc : stackAlloc 96 s = .ok b {s with stackSp := b} := by
    subst b
    rfl
  unfold run tokenMintToSigned
  rw [show ∀ k : Ptr → SolanaM Unit, (stackAlloc 96 >>= k) s = k b {s with stackSp := b}
      from fun k => by simp only [Bind.bind, SolanaM.bind, alloc]]
  have stores (k : SolanaM Unit) :
      (do
        storeU64 b 0 q.mint
        storeU64 b 8 q.dest
        storeU64 b 16 q.auth
        let _ ← writePdaSigner3 (b + 24) q.tag q.seed q.bump
        k) {s with stackSp := b} = k (prepared q s b) := rfl
  unfold writePdaSigner3 at stores
  simp only [bind_assoc, pure_bind, u64_add_assoc, UInt64.reduceAdd] at stores
  simp only [u64_add_assoc, UInt64.reduceAdd]
  rw [stores]
  obtain ⟨_, m, d, a⟩ := loadTable q s b fit
  let exec : SolanaM Unit := do
    let m ← loadU64 b 0
    let d ← loadU64 b 8
    let a ← loadU64 b 16
    issue q b m d a
  refine Eq.trans (b := exec (prepared q s b)) (congrFun ?_ (prepared q s b)) ?_
  · rfl
  · generalize prepared q s b = u at m d a ⊢
    have load (off : UInt64) (f : UInt64 → SolanaM Unit) :
        (loadU64 b off >>= f) u = f (u.readU64 (b + off)) u := rfl
    unfold exec
    rw [load, m, load, d, load, a]

private theorem seq {m : SolanaM Unit} {f : Unit → SolanaM Unit} {s t : SvmState} (ok : m s = .ok () t) :
    (m >>= f) s = f () t := by
  simp only [Bind.bind, SolanaM.bind, ok]

/-- The SDK helper reaches the exact nine-byte instruction and the three account metas. -/
theorem stage (s : SvmState) (room : StackRoom s 369) (mem : ∀ a ∈ views q, inAccMem a 88)
    (plain : PlainWrites (prepared q s (s.stackSp - 96)) (entries q)) :
    let b := s.stackSp - 96
    let L := layout q b
    ∃ u, CpiInvokeSpec (prepared q s b) u L.call q.token ⟨b - 272 + 256, 9⟩ L.entries L.views ∧
      memReadBytes u.mem (L.call.inv u).dataPtr 9 = [7] ++ u64ToLeBytes q.amount ∧
      run q s = invoke L.call u := by
  intro b L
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
  have eWins : ∀ e ∈ entries q, AccWindow e.1 := fun e he => by
    have listed : e.1 ∈ views q := by
      simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;> simp [views]
    exact AccWindow.of_inAccMem88 (mem _ listed)
  obtain ⟨_, _, _, u, data, metas, infos, hdr, wire, _, _, _, _, _, payload, _⟩ :=
    CpiStaging.stageWord (L := L) (km := 40) (ki := 88) (kd := 256) q.token 7 q.amount bg layoutFit mem eWins plain rfl
      rfl rfl
      (by decide) (by decide : 40 + 16 * 3 ≤ 256) (by decide : 88 + 56 * 3 ≤ 256) (by decide)
  have size : (7 :: u64ToLeBytes q.amount : List UInt8).length = 9 := by simp [u64ToLeBytes]
  refine ⟨u, wire, wire.bytes_of_ready_len payload size, ?_⟩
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
    k (b - 272) {prepared q s b with stackSp := b - 272} from fun _ => by
      simp only [Bind.bind, SolanaM.bind, alloc]]
  dsimp only
  simp only [u64_add_assoc, UInt64.reduceAdd] at op amt m1 m2 m3 i1 i2 i3 ⊢
  change writeInstruction (b - 272) q.token.keyPtr (b - 272 + 40) 3 (b - 272 + 256) 9 _ = _ at hdr
  rw [seq op, seq amt, seq m1, seq m2, seq m3, seq i1, seq i2, seq i3, seq hdr]
  rfl

open ConstructiveTokenOpsAuto CpiSlotEffect
variable {q} {u : SvmState} {call : CpiCallArgs}

/-- The two SPL word updates, before applying the runtime write windows. -/
def update (s : SvmState) (m d : CpiAccountInfo) (amount : UInt64) : Ptr → UInt8 :=
  memWriteU64 (memWriteU64 s.mem (m.dataPtr + 36) (s.readU64 (m.dataPtr + 36) + amount))
    (d.dataPtr + 64) (s.readU64 (d.dataPtr + 64) + amount)

variable (u call) in
/-- Runtime admission for the concrete proposed bytes. No premise about the result of the syscall. -/
structure Admitted (next : Ptr → UInt8) : Prop where
  ix : call.ixPtr ≠ 0
  infos : call.infosPtr ≠ 0
  count : call.infosLen ≤ 255
  priv : cpiPrivilegesValid u.mem (call.inv u) = true
  accounts : cpiAccountInfosValid u.mem (call.inv u) = true
  recorded : cpiInfoLensValid u.callerSlots (decodeCpiInfos u.mem call.infosPtr call.infosLen.toNat) = true
  baseline : u.cpiBaselineMem = none
  direct : cpiModeOf u (call.inv u) = .direct
  lens : cpiDataLensValid u.mem next (call.inv u) (cpiActiveInfos u.mem (call.inv u)) = true
  budget : let inv := call.inv u
    let used := u.txDataAllocated + cpiTotalDataIncrease u.mem next inv (cpiActiveInfos u.mem inv)
    u.txDataAllocated ≤ used ∧ used ≤ MAX_TX_DATA_ALLOC

theorem Admitted.exec {next} (h : Admitted u call next)
    (balanced : cpiLamportsBalanced u.mem next (call.inv u) = true)
    (ok : u.cpiHandler u.mem (call.inv u) = (0, next)) :
    ∃ t, invoke call u = .ok () t ∧ SignedCpiCallSpec call u t := by
  have run := ConstructiveCpiFwd.sysInvokeSignedC_succeeds _ _ _ _ _ u (call.inv u) next h.ix (.inr h.infos)
    h.count rfl h.priv h.accounts h.recorded
    (by simp [h.baseline]) ok balanced h.lens h.budget.1 h.budget.2
  refine ⟨_, ?_, signedCall_of_run run⟩
  exact (bind_ok_iff ..).mpr ⟨_, _, run, rfl⟩

variable (u call) in
/-- Checked SPL fields and runtime conditions on the staged instruction. -/
structure MintReady (m d a : CpiAccountInfo) (amount : UInt64) : Prop where
  defaultHandler : u.cpiHandler = defaultCpiHandler
  token : isSplTokenV1Inv u.mem (call.inv u)
  resolve : resolveDefaultCpiInfos u.mem (call.inv u) = some [m, d, a]
  geom : ∃ vs, CpiCommitAuto.CpiSlotsGeom [m, d, a] vs
  passed : m ∈ (call.inv u).infos ∧ d ∈ (call.inv u).infos
  mintWrite : cpiCalleeIsWritable u.mem (call.inv u) 0 m = true
  destWrite : cpiCalleeIsWritable u.mem (call.inv u) 1 d = true
  signed : cpiCalleeIsSigner u.mem (call.inv u) 2 a = true
  mintOwner : memEq32 u.mem m.ownerPtr (call.inv u).progKeyPtr = true
  destOwner : memEq32 u.mem d.ownerPtr (call.inv u).progKeyPtr = true
  sizes : m.dataLen = 82 ∧ d.dataLen = 165
  init : u.mem (m.dataPtr + 45) = 1 ∧ u.mem (d.dataPtr + 108) = 1
  authority : memReadU32 u.mem m.dataPtr = 1 ∧ memEq32 u.mem (m.dataPtr + 4) a.keyPtr = true
  destMint : memEq32 u.mem d.dataPtr m.keyPtr = true
  supply : (u.readU64 (m.dataPtr + 36)).toNat + amount.toNat < 2 ^ 64
  credit : (u.readU64 (d.dataPtr + 64)).toNat + amount.toNat < 2 ^ 64
  runtime : Admitted u call (update u m d amount)
  unrecorded : ∀ a ∈ [m, d], cpiNoProgramRecord u.mem (call.inv u).callerSlots a.keyPtr
  unrecordedMetas : ∀ meta_ ∈ decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat,
    cpiNoProgramRecord u.mem (call.inv u).callerSlots meta_.pubkeyPtr

/-- The accounts the runtime writes back are among those that the metas name. -/
private theorem resolved_of_named {mem : UInt64 → UInt8} {infos l : List CpiAccountInfo}
    {callerSlots : List CpiCallerSlot} {info : CpiAccountInfo} {m : CpiAccountMeta} :
    ∀ {ms : List CpiAccountMeta}, resolveCpiMetaInfos mem infos ms callerSlots = some l → m ∈ ms →
      infos.find? (fun i => memEq32 mem i.keyPtr m.pubkeyPtr) = some info →
      cpiNoProgramRecord mem callerSlots m.pubkeyPtr → info ∈ l := by
  intro ms
  induction ms generalizing l with
  | nil => exact fun _ member => nomatch member
  | cons x rest ih =>
    intro resolved member found unrecorded
    unfold resolveCpiMetaInfos at resolved
    dsimp only at resolved
    split at resolved
    · cases resolved
    · rename_i head first
      split at resolved
      · cases resolved
      · rename_i tail later
        cases resolved
        rcases List.mem_cons.mp member with rfl | inRest
        · unfold cpiNoProgramRecord at unrecorded
          rw [unrecorded] at first
          dsimp only at first
          rw [found] at first
          cases first
          exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih later inRest found unrecorded)

private theorem active_resolved {mem : UInt64 → UInt8} {inv : CpiInvocation} {l : List CpiAccountInfo}
    (resolved : resolveDefaultCpiInfos mem inv = some l) {info : CpiAccountInfo}
    (active : info ∈ cpiActiveInfos mem inv)
    (plain : ∀ m ∈ decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat,
      cpiNoProgramRecord mem inv.callerSlots m.pubkeyPtr) : info ∈ l := by
  unfold resolveDefaultCpiInfos at resolved
  split at resolved
  · cases resolved
  unfold cpiActiveInfos at active
  obtain ⟨⟨i, idx⟩, listed, picked⟩ := List.mem_filterMap.mp active
  dsimp only at picked
  split at picked
  case isFalse => cases picked
  case isTrue named =>
  cases picked
  obtain ⟨m, nonExec, at_⟩ := List.any_eq_true.mp named
  have decoded : m ∈ decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat := by
    unfold cpiNonExecMetas at nonExec
    split at nonExec
    · cases nonExec
    · exact (List.mem_filter.mp nonExec).1
  refine resolved_of_named resolved decoded ?_ (plain m decoded)
  obtain ⟨bound, hit, before⟩ := List.findIdx?_eq_some_iff_getElem.mp (beq_iff_eq.mp at_)
  have here : inv.infos[idx] = info := by
    have := List.mem_zipIdx_iff_getElem?.mp listed
    exact (List.getElem?_eq_some_iff.mp this).2
  exact List.find?_eq_some_iff_getElem.mpr ⟨here ▸ hit, idx, bound, here, fun j small => by simpa using before j small⟩

/-- Exact mint supply and destination credit for the actual signed invocation. -/
theorem MintReady.paid {m d a amount} (h : MintReady u call m d a amount)
    (size : (call.inv u).dataLen = 9) (bytes : memReadBytes u.mem (call.inv u).dataPtr 9 = [7] ++ u64ToLeBytes amount) :
    ∃ t, invoke call u = .ok () t ∧ SignedCpiCallSpec call u t ∧
      (t.readU64 (m.dataPtr + 36)).toNat = (u.readU64 (m.dataPtr + 36)).toNat + amount.toNat ∧
      (t.readU64 (d.dataPtr + 64)).toNat = (u.readU64 (d.dataPtr + 64)).toNat + amount.toNat := by
  change u.mem (call.inv u).dataPtr :: memReadBytes u.mem ((call.inv u).dataPtr + 1) 8 =
    7 :: u64ToLeBytes amount at bytes
  rw [memReadBytes_8_eq_u64ToLeBytes] at bytes
  obtain ⟨op, data⟩ := List.cons.inj bytes
  have amt := u64ToLeBytes_injective data
  have ok := mintTo_handler_succeeds h.token (size.symm ▸ UInt64.le_refl 9) op h.resolve h.mintWrite h.destWrite
    h.signed h.mintOwner h.destOwner h.sizes.1 h.sizes.2 h.init.1 h.authority.1 h.authority.2 h.init.2 h.destMint
    (amt.symm ▸ h.supply) (amt.symm ▸ h.credit)
  rw [amt, ← h.defaultHandler] at ok
  have balanced : cpiLamportsBalanced u.mem (update u m d amount) (call.inv u) = true := by
    obtain ⟨vs, geo⟩ := h.geom
    refine beq_iff_eq.mpr (ConstructiveAuto.cpiLamportsSumDedup_eq_of_pointwise _ fun info active writable => ?_).symm
    have named := active_resolved h.resolve active h.unrecordedMetas
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp named
    change k < 3 at hk
    refine CpiCommitAuto.memReadU64_eq_of_8bytes fun n small => ?_
    have views : vs.length = 3 := geo.lenEq.symm
    have view (j : Nat) (hj : j < 3) := (geo.shape j hj).ptrs
    have room (j : Nat) (hj : j < 3) := (geo.shape j hj).accNW
    have at_ : (([m, d, a][k]'hk).lamportsPtr + UInt64.ofNat n).toNat = (vs[k]'(by rw [views]; omega)).toNat + 72 + n := by
      have := room k hk
      unfold commitDataRoom at this
      rw [u64_add_ofNat_toNat_noWrap (by rw [(view k hk).2.1]; omega), (view k hk).2.1]
    -- the write to the data of account `j` leaves the lamports of account `k`
    have away (j : Nat) (hj : j < 2) (off : UInt64) (within : off.toNat + 8 ≤ ([m, d, a][j]'(by change j < 3; omega)).dataLen.toNat)
        (mem : Ptr → UInt8) (v : UInt64) :
        memWriteU64 mem (([m, d, a][j]'(by change j < 3; omega)).dataPtr + off) v
            (([m, d, a][k]'hk).lamportsPtr + UInt64.ofNat n) =
          mem (([m, d, a][k]'hk).lamportsPtr + UInt64.ofNat n) := by
      have rj := room j (by change j < 3; omega)
      have rk := room k hk
      unfold commitDataRoom at rj rk
      have target : (([m, d, a][j]'(by change j < 3; omega)).dataPtr + off).toNat = (vs[j]'(by rw [views]; omega)).toNat + 88 + off.toNat := by
        rw [u64_add_toNat_noWrap (by rw [(view j (by change j < 3; omega)).2.2.2.1]; omega), (view j (by change j < 3; omega)).2.2.2.1]
      refine memWriteU64_outside _ _ _ _ (by rw [target]; omega) fun inside => ?_
      have h8 : (8 : UInt64).toNat = 8 := rfl
      unfold inSpan at inside
      rw [at_, target, h8] at inside
      by_cases same : j = k
      · subst same
        omega
      · have := (geo.disjoint j k (by change j < 3; omega) hk same).1
        unfold commitDataRoom at this
        omega
    change memWriteU64 (memWriteU64 u.mem (m.dataPtr + 36) _) (d.dataPtr + 64) _ _ = _
    exact (away 1 (by decide) 64 (by simp [h.sizes.2]) _ _).trans
      (away 0 (by decide) 36 (by simp [h.sizes.1]) _ _)
  obtain ⟨t, run, signed⟩ := h.runtime.exec balanced ok
  have res : resolveCpiInfos u.mem (call.inv u) = some [m, d, a] := by
    have valid := h.resolve
    unfold resolveDefaultCpiInfos at valid
    split at valid
    · contradiction
    · rename_i bounds
      rw [resolveCpiInfos_eq_resolveDefaultCpiInfos _ _ (Bool.not_eq_true .. |>.mp bounds), h.resolve]
  obtain ⟨vs, geo⟩ := h.geom
  have mx := ownedSlot signed res geo (i := 0) (by simp) h.passed.1
    (cpiMetaAllowsWrite_of_calleeWritable _ _ _ _ h.mintWrite) h.mintOwner (h.unrecorded m (by simp))
  have dx := ownedSlot signed res geo (i := 1) (by simp) h.passed.2
    (cpiMetaAllowsWrite_of_calleeWritable _ _ _ _ h.destWrite) h.destOwner (h.unrecorded d (by simp))
  have src := mx.word 36 (show 36 + 8 ≤ m.dataLen.toNat by simp [h.sizes.1])
  have dst := dx.word 64 (show 64 + 8 ≤ d.dataLen.toNat by simp [h.sizes.2])
  have proposed : proposal call u = update u m d amount := congrArg Prod.snd ok
  rw [proposed] at src dst
  have bounds (j : Nat) (hj : j < 3) :
      ([m,d,a][j]'hj).dataPtr.toNat + ([m,d,a][j]'hj).dataLen.toNat ≤ 2 ^ 64 := by
    have sh := geo.shape j hj
    have room := sh.accNW
    unfold commitDataRoom at room
    rw [sh.ptrs.2.2.2.1]
    omega
  have mb : m.dataPtr.toNat + m.dataLen.toNat ≤ 2 ^ 64 := bounds 0 (by decide)
  have db : d.dataPtr.toNat + d.dataLen.toNat ≤ 2 ^ 64 := bounds 1 (by decide)
  rw [h.sizes.1] at mb
  rw [h.sizes.2] at db
  change m.dataPtr.toNat + 82 ≤ _ at mb
  change d.dataPtr.toNat + 165 ≤ _ at db
  have m36 : (m.dataPtr + 36).toNat = m.dataPtr.toNat + 36 := u64_add_toNat_noWrap (by svm_frame_arith)
  have d64 : (d.dataPtr + 64).toNat = d.dataPtr.toNat + 64 := u64_add_toNat_noWrap (by svm_frame_arith)
  have sep := (geo.disjoint 0 1 (by simp) (by simp) (by simp)).1
  have ms := (geo.shape 0 (by simp)).ptrs.2.2.2.1
  have ds := (geo.shape 1 (by simp)).ptrs.2.2.2.1
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at sep ms ds
  have dis : spansDisjoint (m.dataPtr + 36) 8 (d.dataPtr + 64) 8 := by
    unfold spansDisjoint
    svm_frame_arith
  have both := twoWords (mem := u.mem) (u.readU64 (m.dataPtr + 36) + amount)
    (u.readU64 (d.dataPtr + 64) + amount) (by omega) (by omega) dis
  exact ⟨_, run, signed, (congrArg UInt64.toNat (src.trans both.1)).trans (MathAuto.toNat_add_eq h.supply),
    (congrArg UInt64.toNat (dst.trans both.2.1)).trans (MathAuto.toNat_add_eq h.credit)⟩

end LeanSVM.Verify.SignedMint
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.SignedMint."
