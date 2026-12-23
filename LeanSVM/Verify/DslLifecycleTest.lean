import LeanSVM.Verify.DslLifecycle
import LeanSVM.Verify.Hygiene

/-!
Unit, lifecycle, non-vacuity concrete execution, conservation, framing, init-once, and hygiene tests
for `DslLifecycle`:
1. `VerifiedCreateHandler` (PDA `CreateAccount` + concrete succeeding fresh creation with nonempty `initWrites`!)
2. `VerifiedReallocHandler` (bounded resize + concrete succeeding `.fundFromPayer` & `.refundToPayer`!)
3. `CloseWithTombstone` (final-write tombstone permanence even when `clearFields` zeroes offset 0 + drain delta!)
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslLifecycleTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.DslLifecycle

abbrev Slot4 := Fin 4
private abbrev sSys    : Slot4 := ⟨0, by decide⟩
private abbrev sPayer  : Slot4 := ⟨1, by decide⟩
private abbrev sTarget : Slot4 := ⟨2, by decide⟩
private abbrev sOther  : Slot4 := ⟨3, by decide⟩

private abbrev MAGIC_POOL : UInt64 := 0x504F4F4C00000001
private abbrev TOMBSTONE_CLOSED : UInt64 := 0xDEAD0000C105ED01
private def demoPid   : Pubkey := ⟨10, 11, 12, 13⟩
private def payerKey  : Pubkey := ⟨20, 21, 22, 23⟩
private def targetKey : Pubkey := ⟨30, 31, 32, 33⟩
private def otherKey  : Pubkey := ⟨40, 41, 42, 43⟩

private def mkIx16 (a b : UInt64) : ByteArray :=
  ⟨(u64ToLeBytes a ++ u64ToLeBytes b).toArray⟩

private def mkChain4 (payerLam : UInt64) (targetOpt : Option ChainAcct) (otherLam : UInt64)
    (hTKey : ∀ a, targetOpt = some a → a.key = targetKey) : Chain where
  accts := fun k =>
    if k = payerKey then some ⟨payerKey, systemProgId, payerLam, ByteArray.empty, false⟩
    else if k = targetKey then targetOpt
    else if k = otherKey then some ⟨otherKey, systemProgId, otherLam, ByteArray.empty, false⟩
    else none
  slot := 42
  keysConsistent := by
    intro k a ha
    by_cases h1 : k = payerKey
    · subst h1
      simp only [↓reduceIte, Option.some.injEq] at ha
      subst ha
      rfl
    · simp only [h1, ↓reduceIte] at ha
      by_cases h2 : k = targetKey
      · subst h2
        simp only [↓reduceIte] at ha
        exact hTKey a ha
      · simp only [h2, ↓reduceIte] at ha
        by_cases h3 : k = otherKey
        · subst h3
          simp only [↓reduceIte, Option.some.injEq] at ha
          subst ha
          rfl
        · simp [h3] at ha

private def mkInputs4 (c : Chain) (ix : ByteArray) : Query.Inputs Slot4 where
  key      := fun i => match i.val with | 0 => systemProgId | 1 => payerKey | 2 => targetKey | _ => otherKey
  acct     := fun i => c.acctOrEmpty
    (match i.val with | 0 => systemProgId | 1 => payerKey | 2 => targetKey | _ => otherKey)
  writable := fun i => i == sPayer || i == sTarget
  signer   := fun i => i == sPayer
  ix       := ix
  pid      := demoPid

/-! ### 1. `VerifiedCreateHandler` (InitPool / Non-Vacuous Fresh Creation + PDA Bridge) -/

private def createSpecs : List (Slot4 × AccountSpec Slot4) :=
  [ (sPayer,  { writable := true, signer := true })
  , (sTarget, { writable := true }) ]

private def createRead : Query Slot4 16 (UInt64 × UInt64) := do
  let lam ← Query.arg 0
  let space ← Query.arg 8
  return (lam, space)

private def initPoolHandler (owner group : Ptr) : VerifiedCreateHandler Slot4 16 (UInt64 × UInt64) UInt64 where
  system    := sSys
  payer     := sPayer
  target    := sTarget
  specs     := createSpecs
  distinct  := [(sPayer, sTarget)]
  read      := createRead
  compute   := fun a _ => return a.1
  lamports  := fun _ _ lam => lam
  space     := fun a _ _ => a.2
  fields    := fun _ slot _ => Writes.put 0 MAGIC_POOL (Writes.put 8 slot Writes.nil)
  createCpi := fun a _ lam cur =>
    SystemProgram.createAccount (cur.slot sSys) (cur.slot sPayer) (cur.slot sTarget) lam a.2 owner group

private theorem initPool_bounded (owner group : Ptr) : (initPoolHandler owner group).Bounded := by
  apply VerifiedCreateHandler.bounded
  · intro p hp
    simp only [initPoolHandler, createSpecs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · decide
    · decide
  · intro _ _ _ _
    refine ⟨trivial, ?_⟩
    intro _ _
    refine ⟨trivial, ?_⟩
    intro _ _
    trivial

private def demoCur4 : Query.Cursor Slot4 where
  slot := fun i => ACC_MEM_LO + UInt64.ofNat (i.val + 1) * 0x1000
  ix   := ⟨ACC_MEM_LO + 0x9000, 16⟩
  pid  := ACC_MEM_LO + 0xA000

private def mkSlot4Bytes (isSig isWr : UInt8) (key owner : Pubkey) (lam dataLen : UInt64) : ByteArray :=
  let b0 : ByteArray := ⟨Array.replicate (88 + dataLen.toNat) 0⟩
  let b1 := patch b0 0 [0xFF, isSig, isWr]
  let b2 := patch b1 8 (pubkeyToBytes key)
  let b3 := patch b2 40 (pubkeyToBytes owner)
  let b4 := patch b3 72 (u64ToLeBytes lam)
  patch b4 80 (u64ToLeBytes dataLen)

private def flatSlotMem4 (slots : Slot4 → ByteArray) (ixBytes pidBytes : ByteArray) (addr : UInt64) : UInt8 :=
  if addr < ACC_MEM_LO then 0
  else
    let rel := (addr - ACC_MEM_LO).toNat
    let page := rel / 0x1000
    let off := rel % 0x1000
    if h : 1 ≤ page ∧ page ≤ 4 then byteArrayRead (slots ⟨page - 1, by omega⟩) off
    else if page == 9 then byteArrayRead ixBytes off
    else if page == 10 then byteArrayRead pidBytes off
    else 0

private def mkDemo4State (payerLam targetLam targetLen : UInt64) (targetOwner : Pubkey) (otherLam : UInt64)
    (ix0 ix1 : UInt64) (hCpi : VerifyCpiHandler) : SvmState :=
  let priv : Ptr → Option (Bool × Bool) := fun p =>
    if p == demoCur4.slot sPayer + ABI.accLamportsOffset then some (true, true)
    else if p == demoCur4.slot sTarget + ABI.accLamportsOffset then some (true, true)
    else if p == demoCur4.slot sSys + ABI.accLamportsOffset then some (false, false)
    else if p == demoCur4.slot sOther + ABI.accLamportsOffset then some (false, false)
    else none
  let slots : Slot4 → ByteArray := fun i =>
    match i.val with
    | 0 => mkSlot4Bytes 0 0 systemProgId systemProgId 1 0
    | 1 => mkSlot4Bytes 1 1 payerKey systemProgId payerLam 0
    | 2 => mkSlot4Bytes 1 1 targetKey targetOwner targetLam targetLen
    | _ => mkSlot4Bytes 0 0 otherKey systemProgId otherLam 0
  { mem := flatSlotMem4 slots (mkIx16 ix0 ix1) ⟨(pubkeyToBytes demoPid).toArray⟩
    stackSp := STACK_MEM_HI
    cpiHandler := hCpi
    callerProgramId := pubkeyToBytes demoPid
    callerSlotPrivileges := pinCpiCallerSlots priv }

/-- Concrete System `CreateAccount (op=0)` CPI handler validating system program key,
    `op == 0`, payer balance, and fresh target, then debiting payer, crediting target,
    setting `target.dataLen := space` (in both `SolAccountInfo` and account header),
    copying `owner` pubkey, and zeroing `space` bytes. -/
private def createAccountCpiHandler : VerifyCpiHandler := fun mem inv =>
  let isSys := (memReadU64 mem inv.progKeyPtr ||| memReadU64 mem (inv.progKeyPtr + 8) |||
    memReadU64 mem (inv.progKeyPtr + 16) ||| memReadU64 mem (inv.progKeyPtr + 24)) == 0
  if !isSys || inv.dataLen < 52 || memReadU32 mem inv.dataPtr != 0 then (1, mem)
  else match inv.infos with
    | payer :: target :: _ =>
      let lam := memReadU64 mem (inv.dataPtr + 4)
      let sp := memReadU64 mem (inv.dataPtr + 12)
      let pLam := memReadU64 mem payer.lamportsPtr
      let tLam := memReadU64 mem target.lamportsPtr
      if pLam < lam || tLam != 0 || target.dataLen != 0 then (1, mem)
      else
        let m1 := memWriteU64 mem payer.lamportsPtr (pLam - lam)
        let m2 := memWriteU64 m1 target.lamportsPtr lam
        let m3 := memWriteU64 m2 (target.infoPtr + 16) sp
        let m4 := memWriteU64 m3 (target.lamportsPtr + 8) sp
        let m5 := memCopyBytes m4 target.ownerPtr (inv.dataPtr + 20) 32
        (0, memZeroBytes m5 target.dataPtr sp.toNat)
    | _ => (1, mem)

/-- P0: CONCRETE REAL `run` EXECUTION + `stepAccts` link for fresh-account creation with NONEMPTY `initWrites`:
    uses the real non-zero `demoCur4.pid` (NOT `0`!), executes `(initPoolHandler demoCur4.pid groupPtr).run`
    through `SystemProgram.createAccount` + `createAccountCpiHandler`, and proves BOTH the live SVM post-state
    (lamports `10000/0 → 5000/5000`, `dataLen = 64`, `owner = demoPid`, `MAGIC_POOL` & `slot = 42` stamped,
    `other` untouched, 1 CPI trace) AND exact agreement with `stepAccts c x 42`! -/
theorem initPool_concrete_fresh_create_succeeds :
    let c := mkChain4 10000 none 777 (fun _ h => by cases h)
    let x := mkInputs4 c (mkIx16 5000 64)
    let groupPtr : Ptr := STACK_MEM_LO + 0x100
    let h := initPoolHandler demoCur4.pid groupPtr
    let s0 := mkDemo4State 10000 0 0 systemProgId 777 5000 64 createAccountCpiHandler
    let postM := h.stepAccts c x 42
    demoCur4.pid ≠ 0 ∧
    (match h.run (pure 42) demoCur4 s0 with
      | .ok () post =>
        post.readU64 (demoCur4.slot sPayer + ABI.accLamportsOffset) = 5000 ∧
        post.readU64 (demoCur4.slot sTarget + ABI.accLamportsOffset) = 5000 ∧
        post.readU64 (demoCur4.slot sTarget + ABI.accDataLenOffset) = 64 ∧
        accOwner post (demoCur4.slot sTarget) = demoPid ∧
        post.readU64 (AccountView.dataPtr (demoCur4.slot sTarget)) = MAGIC_POOL ∧
        post.readU64 (AccountView.dataPtr (demoCur4.slot sTarget) + 8) = 42 ∧
        post.readU64 (demoCur4.slot sOther + ABI.accLamportsOffset) = 777 ∧
        post.cpiTrace.length = 1
      | .err _ _ => False) ∧
    h.eval x 42 = .ok ((5000, 64), 5000, 5000, 64, [(0, MAGIC_POOL), (8, 42)]) ∧
    postM targetKey = some (mkCreatedAcct targetKey demoPid 5000 64 [(0, MAGIC_POOL), (8, 42)]) ∧
    acctLamports postM payerKey = 5000 ∧
    acctLamports postM targetKey = 5000 ∧
    acctLamports postM otherKey = 777 := by
  dsimp only
  refine ⟨by decide +kernel, ?_, rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩
  let h := initPoolHandler demoCur4.pid (STACK_MEM_LO + 0x100)
  let s0 := mkDemo4State 10000 0 0 systemProgId 777 5000 64 createAccountCpiHandler
  have hChk : (match h.run (pure 42) demoCur4 s0 with
    | .ok () p =>
      (p.readU64 (demoCur4.slot sPayer + ABI.accLamportsOffset) == 5000) &&
      (p.readU64 (demoCur4.slot sTarget + ABI.accLamportsOffset) == 5000) &&
      (p.readU64 (demoCur4.slot sTarget + ABI.accDataLenOffset) == 64) &&
      (accOwner p (demoCur4.slot sTarget) == demoPid) &&
      (p.readU64 (AccountView.dataPtr (demoCur4.slot sTarget)) == MAGIC_POOL) &&
      (p.readU64 (AccountView.dataPtr (demoCur4.slot sTarget) + 8) == 42) &&
      (p.readU64 (demoCur4.slot sOther + ABI.accLamportsOffset) == 777) &&
      (p.cpiTrace.length == 1)
    | .err _ _ => false) = true := by decide +kernel
  cases hE : h.run (pure 42) demoCur4 s0 with
  | err _ _ =>
    rw [hE] at hChk
    exact Bool.noConfusion hChk
  | ok u post =>
    cases u
    rw [hE] at hChk
    simp only [Bool.and_eq_true, beq_iff_eq] at hChk
    exact ⟨hChk.1.1.1.1.1.1.1, hChk.1.1.1.1.1.1.2, hChk.1.1.1.1.1.2, hChk.1.1.1.1.2,
      hChk.1.1.1.2, hChk.1.1.2, hChk.1.2, hChk.2⟩

theorem initPool_rejects_already_live (owner group : Ptr) {x : Query.Inputs Slot4}
    {cur : Query.Cursor Slot4} {s w post : SvmState} {clock : SolanaM UInt64} {slot : UInt64}
    (packet : cur.ix.len.toNat = x.ix.size) (reads : 16 ≤ x.ix.size → Query.Decodes 16 x cur s)
    (time : clock s = .ok slot w)
    (hLive : w.readU64 (cur.slot sTarget + ABI.accDataLenOffset) ≠ 0 ∨
      w.readU64 (cur.slot sTarget + ABI.accLamportsOffset) ≠ 0) :
    (initPoolHandler owner group).run clock cur s ≠ .ok () post :=
  (initPoolHandler owner group).init_once_rejects_live (initPool_bounded owner group) packet reads time hLive

theorem initPool_pda_certified {owner group : Ptr} {parts : List ByteSlice}
    {x : Query.Inputs Slot4} {cur : Query.Cursor Slot4} {s w post : SvmState}
    {clock : SolanaM UInt64} {slot : UInt64} (packet : cur.ix.len.toNat = x.ix.size)
    (reads : 16 ≤ x.ix.size → Query.Decodes 16 x cur s) (time : clock s = .ok slot w)
    (env : CreateAccountInputs w (cur.slot sSys) (cur.slot sPayer) (cur.slot sTarget) owner group parts)
    (hOk : (initPoolHandler owner group).run clock cur s = .ok () post) :
    match createRead.eval x with
    | .error _ => False
    | .ok a => ∃ created u,
        w.cpiHandler u.mem ((createCall w (cur.slot sPayer) (cur.slot sTarget) group).inv u) =
          (0, proposal (createCall w (cur.slot sPayer) (cur.slot sTarget) group) u) ∧
        CreateAccountPdaSpec w u created (createCall w (cur.slot sPayer) (cur.slot sTarget) group)
          (cur.slot sSys) (cur.slot sPayer) (cur.slot sTarget) a.1 a.2 owner parts ∧
        post = Contract.writeWords (AccountView.dataPtr (cur.slot sTarget)) created
          [(0, MAGIC_POOL), (8, slot)] := by
  have hRes := (initPoolHandler owner group).backward_ok_pda
    (fun _ _ _ _ => rfl) (initPool_bounded owner group) packet reads time env hOk
  cases hR : createRead.eval x with
  | error _ => simp [initPoolHandler, hR] at hRes
  | ok a =>
    simpa [initPoolHandler, hR, Pure.pure, Scalar.pure, Scalar.eval,
      Writes.put, Writes.nil, Writes.words] using hRes

theorem initPool_lamports_conserved (owner group : Ptr) (c : Chain) (x : Query.Inputs Slot4) (slot : UInt64)
    (hAcctP : x.acct sPayer = c.acctOrEmpty (x.key sPayer))
    (hAcctT : x.acct sTarget = c.acctOrEmpty (x.key sTarget)) (hNe : x.key sPayer ≠ x.key sTarget) :
    acctLamports ((initPoolHandler owner group).stepAccts c x slot) (x.key sPayer) +
      acctLamports ((initPoolHandler owner group).stepAccts c x slot) (x.key sTarget) =
    acctLamports c.accts (x.key sPayer) + acctLamports c.accts (x.key sTarget) :=
  (initPoolHandler owner group).lamports_conserved c x slot hAcctP hAcctT hNe

theorem initPool_nonTarget_unchanged (owner group : Ptr) (c : Chain) (x : Query.Inputs Slot4) (slot : UInt64)
    {k : Pubkey} (neP : k ≠ x.key sPayer) (neT : k ≠ x.key sTarget) :
    (initPoolHandler owner group).stepAccts c x slot k = c.accts k :=
  (initPoolHandler owner group).nonTarget_unchanged c x slot neP neT

theorem initPool_protects (owner group : Ptr) {foreign : Pubkey} (c : Chain) (x : Query.Inputs Slot4)
    (slot : UInt64) (other : x.pid ≠ foreign) (hPayerOwn : (c.acctOrEmpty (x.key sPayer)).owner ≠ foreign)
    (hAcctT : x.acct sTarget = c.acctOrEmpty (x.key sTarget))
    (live : ∀ r, c.accts (x.key sTarget) = some r → r.lamports ≠ 0) :
    Contract.Protects foreign c ((initPoolHandler owner group).stepAccts c x slot) :=
  (initPoolHandler owner group).protects c x slot other hPayerOwn hAcctT live

/-! ### 2. `VerifiedReallocHandler` (Concrete Grow+Fund AND Shrink+Refund Witnesses) -/

private def reallocSpecs : List (Slot4 × AccountSpec Slot4) :=
  [ (sPayer,  { writable := true, signer := true })
  , (sTarget, { writable := true, owner := .program, minSize := 16 }) ]

private def reallocRead : Query Slot4 16 (UInt64 × UInt64) := do
  let newSz ← Query.arg 0
  let delta ← Query.arg 8
  return (newSz, delta)

private def growPoolHandler : VerifiedReallocHandler Slot4 16 (UInt64 × UInt64) UInt64 where
  system := sSys
  payer := sPayer
  target := sTarget
  specs := reallocSpecs
  distinct := [(sPayer, sTarget)]
  read := reallocRead
  compute := fun a _ => return a.1
  newLen := fun _ _ sz => sz
  move := fun a _ _ => if a.2 == 0 then .none else .fundFromPayer a.2
  fields := fun _ slot sz => Writes.put 0 sz (Writes.put 8 slot Writes.nil)

private def shrinkPoolHandler : VerifiedReallocHandler Slot4 16 (UInt64 × UInt64) UInt64 where
  system := sSys
  payer := sPayer
  target := sTarget
  specs := reallocSpecs
  distinct := [(sPayer, sTarget)]
  read := reallocRead
  compute := fun a _ => return a.1
  newLen := fun _ _ sz => sz
  move := fun a _ _ => if a.2 == 0 then .none else .refundToPayer a.2
  fields := fun _ slot sz => Writes.put 0 sz (Writes.put 8 slot Writes.nil)

private theorem growPool_bounded : growPoolHandler.Bounded := by
  apply VerifiedReallocHandler.bounded
  · intro p hp
    simp only [growPoolHandler, reallocSpecs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · decide
    · decide
  · intro _ _ _ _
    refine ⟨trivial, ?_⟩
    intro _ _
    refine ⟨trivial, ?_⟩
    intro _ _
    trivial

/-- P1: CONCRETE REAL `run` EXECUTION (via `defaultCpiHandler`) + `stepAccts` witnesses
    for BOTH `.fundFromPayer` (grow 16B → 64B, lamports `10000/2000 → 8500/3500`, real System Transfer CPI!)
    AND `.refundToPayer` (shrink 64B → 16B, lamports `8500/3500 → 9500/2500`). -/
theorem realloc_concrete_fund_and_refund :
    let t16 : ChainAcct := ⟨targetKey, demoPid, 2000, ⟨Array.replicate 16 0⟩, false⟩
    let cGrow := mkChain4 10000 (some t16) 555 (fun _ h => Option.some.inj h ▸ rfl)
    let xGrow := mkInputs4 cGrow (mkIx16 64 1500)
    let postGrow := growPoolHandler.stepAccts cGrow xGrow 50
    let sGrow := mkDemo4State 10000 2000 16 demoPid 555 64 1500 defaultCpiHandler
    let t64 : ChainAcct := ⟨targetKey, demoPid, 3500, ⟨Array.replicate 64 0⟩, false⟩
    let cShrink := mkChain4 8500 (some t64) 555 (fun _ h => Option.some.inj h ▸ rfl)
    let xShrink := mkInputs4 cShrink (mkIx16 16 1000)
    let postShrink := shrinkPoolHandler.stepAccts cShrink xShrink 51
    let sShrink := mkDemo4State 8500 3500 64 demoPid 555 16 1000 defaultCpiHandler
    (match growPoolHandler.run (pure 50) demoCur4 sGrow with
      | .ok () p =>
        p.readU64 (demoCur4.slot sPayer + ABI.accLamportsOffset) = 8500 ∧
        p.readU64 (demoCur4.slot sTarget + ABI.accLamportsOffset) = 3500 ∧
        p.readU64 (demoCur4.slot sTarget + ABI.accDataLenOffset) = 64 ∧
        p.readU64 (AccountView.dataPtr (demoCur4.slot sTarget)) = 64 ∧
        p.readU64 (AccountView.dataPtr (demoCur4.slot sTarget) + 8) = 50 ∧
        p.readU64 (demoCur4.slot sOther + ABI.accLamportsOffset) = 555 ∧
        p.cpiTrace.length = 1
      | .err _ _ => False) ∧
    (match shrinkPoolHandler.run (pure 51) demoCur4 sShrink with
      | .ok () p =>
        p.readU64 (demoCur4.slot sPayer + ABI.accLamportsOffset) = 9500 ∧
        p.readU64 (demoCur4.slot sTarget + ABI.accLamportsOffset) = 2500 ∧
        p.readU64 (demoCur4.slot sTarget + ABI.accDataLenOffset) = 16 ∧
        p.readU64 (AccountView.dataPtr (demoCur4.slot sTarget)) = 16 ∧
        p.readU64 (AccountView.dataPtr (demoCur4.slot sTarget) + 8) = 51 ∧
        p.readU64 (demoCur4.slot sOther + ABI.accLamportsOffset) = 555
      | .err _ _ => False) ∧
    (postGrow targetKey).map (fun a => (a.data.size, a.lamports)) = some (64, 3500) ∧
    acctLamports postGrow payerKey = 8500 ∧
    acctLamports postGrow otherKey = 555 ∧
    (postShrink targetKey).map (fun a => (a.data.size, a.lamports)) = some (16, 2500) ∧
    acctLamports postShrink payerKey = 9500 ∧
    acctLamports postShrink otherKey = 555 := by
  dsimp only
  refine ⟨?_, ?_, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
  · let sGrow := mkDemo4State 10000 2000 16 demoPid 555 64 1500 defaultCpiHandler
    have hChk : (match growPoolHandler.run (pure 50) demoCur4 sGrow with
      | .ok () p =>
        (p.readU64 (demoCur4.slot sPayer + ABI.accLamportsOffset) == 8500) &&
        (p.readU64 (demoCur4.slot sTarget + ABI.accLamportsOffset) == 3500) &&
        (p.readU64 (demoCur4.slot sTarget + ABI.accDataLenOffset) == 64) &&
        (p.readU64 (AccountView.dataPtr (demoCur4.slot sTarget)) == 64) &&
        (p.readU64 (AccountView.dataPtr (demoCur4.slot sTarget) + 8) == 50) &&
        (p.readU64 (demoCur4.slot sOther + ABI.accLamportsOffset) == 555) &&
        (p.cpiTrace.length == 1)
      | .err _ _ => false) = true := by decide +kernel
    cases hE : growPoolHandler.run (pure 50) demoCur4 sGrow with
    | err _ _ =>
      rw [hE] at hChk
      exact Bool.noConfusion hChk
    | ok u p =>
      cases u
      rw [hE] at hChk
      simp only [Bool.and_eq_true, beq_iff_eq] at hChk
      exact ⟨hChk.1.1.1.1.1.1, hChk.1.1.1.1.1.2, hChk.1.1.1.1.2, hChk.1.1.1.2, hChk.1.1.2, hChk.1.2, hChk.2⟩
  · let sShrink := mkDemo4State 8500 3500 64 demoPid 555 16 1000 defaultCpiHandler
    have hChk : (match shrinkPoolHandler.run (pure 51) demoCur4 sShrink with
      | .ok () p =>
        (p.readU64 (demoCur4.slot sPayer + ABI.accLamportsOffset) == 9500) &&
        (p.readU64 (demoCur4.slot sTarget + ABI.accLamportsOffset) == 2500) &&
        (p.readU64 (demoCur4.slot sTarget + ABI.accDataLenOffset) == 16) &&
        (p.readU64 (AccountView.dataPtr (demoCur4.slot sTarget)) == 16) &&
        (p.readU64 (AccountView.dataPtr (demoCur4.slot sTarget) + 8) == 51) &&
        (p.readU64 (demoCur4.slot sOther + ABI.accLamportsOffset) == 555)
      | .err _ _ => false) = true := by decide +kernel
    cases hE : shrinkPoolHandler.run (pure 51) demoCur4 sShrink with
    | err _ _ =>
      rw [hE] at hChk
      exact Bool.noConfusion hChk
    | ok u p =>
      cases u
      rw [hE] at hChk
      simp only [Bool.and_eq_true, beq_iff_eq] at hChk
      exact ⟨hChk.1.1.1.1.1, hChk.1.1.1.1.2, hChk.1.1.1.2, hChk.1.1.2, hChk.1.2, hChk.2⟩

/-- Another program in the System slot is rejected before any CPI, so it never sees the payer's
    signature. The refund path calls no program and still works. -/
theorem realloc_rejects_substituted_system_program :
    let swap := fun s : SvmState => s.writeU64 (AccountView.keyPtr (demoCur4.slot sSys)) 9
    (match growPoolHandler.run (pure 50) demoCur4 (swap (mkDemo4State 10000 2000 16 demoPid 555 64 1500
        defaultCpiHandler)) with
      | .err code p => code == Err.incorrectProgramId && p.cpiTrace.length == 0
      | .ok _ _ => false) = true ∧
    (match shrinkPoolHandler.run (pure 51) demoCur4 (swap (mkDemo4State 8500 3500 64 demoPid 555 16 1000
        defaultCpiHandler)) with
      | .err _ _ => false
      | .ok _ p => p.cpiTrace.length == 0) = true := by
  exact ⟨by decide +kernel, by decide +kernel⟩

/-- The model rejects it with the same error. -/
theorem growPool_model_rejects_substituted_system_program :
    let t16 : ChainAcct := ⟨targetKey, demoPid, 2000, ⟨Array.replicate 16 0⟩, false⟩
    let x := mkInputs4 (mkChain4 10000 (some t16) 555 (fun _ h => Option.some.inj h ▸ rfl)) (mkIx16 64 1500)
    (match growPoolHandler.eval { x with key := fun i => if i = sSys then ⟨9, 0, 0, 0⟩ else x.key i } 50 with
      | .error e => e == Err.incorrectProgramId
      | .ok _ => false) = true := by
  decide +kernel

theorem growPool_backward_ok {x : Query.Inputs Slot4} {cur : Query.Cursor Slot4}
    {s w post : SvmState} {clock : SolanaM UInt64} {slot : UInt64}
    (packet : cur.ix.len.toNat = x.ix.size) (reads : 16 ≤ x.ix.size → Query.Decodes 16 x cur s)
    (time : clock s = .ok slot w) (hOk : growPoolHandler.run clock cur s = .ok () post) :
    growPoolHandler.PostSpec x slot cur w post :=
  growPoolHandler.backward_ok growPool_bounded packet reads time hOk

theorem growPool_lamports_conserved (c : Chain) (x : Query.Inputs Slot4) (slot : UInt64)
    (hAcctP : x.acct sPayer = c.acctOrEmpty (x.key sPayer))
    (hAcctT : x.acct sTarget = c.acctOrEmpty (x.key sTarget)) (hNe : x.key sPayer ≠ x.key sTarget) :
    acctLamports (growPoolHandler.stepAccts c x slot) (x.key sPayer) +
      acctLamports (growPoolHandler.stepAccts c x slot) (x.key sTarget) =
    acctLamports c.accts (x.key sPayer) + acctLamports c.accts (x.key sTarget) :=
  growPoolHandler.lamports_conserved c x slot hAcctP hAcctT hNe

theorem growPool_protects {foreign : Pubkey} (c : Chain) (x : Query.Inputs Slot4) (slot : UInt64)
    (hTargetOwn : (c.acctOrEmpty (x.key sTarget)).owner ≠ foreign)
    (hPayerOwn : (c.acctOrEmpty (x.key sPayer)).owner ≠ foreign) :
    Contract.Protects foreign c (growPoolHandler.stepAccts c x slot) :=
  growPoolHandler.protects c x slot hTargetOwn hPayerOwn

/-! ### 3. `CloseWithTombstone` (Final-Write Tombstone Permanence + Exact Drain Delta) -/

/-- Even when `clearFields` zeroes offset `0` AND offset `8`, `CloseWithTombstone` stamps
    `TOMBSTONE_CLOSED` LAST so the final pre-reap bytes at offset 0 are permanently nonzero! -/
private def closePoolHandler : CloseWithTombstone Slot4 0 UInt64 Unit where
  target       := sTarget
  dest         := sPayer
  specs        := reallocSpecs
  distinct     := [(sTarget, sPayer)]
  tombstoneOff := 0
  tombstone    := TOMBSTONE_CLOSED
  tombstone_ne := by decide
  read         := Query.word sTarget 0
  compute      := fun _ _ => return ()
  clearFields  := fun _ _ _ => Writes.put 0 0 (Writes.put 8 0 Writes.nil)
  event        := fun _ slot _ lam => Event.mk 0xC105E slot lam 0 0

/-- P1 #4: Final pre-reap tombstone bytes at offset 0 equal `TOMBSTONE_CLOSED ≠ 0` even though
    `clearFields` attempted to write `0` to offset `0`! -/
theorem closePool_tombstone_final_data {c : Chain} {x : Query.Inputs Slot4} {slot : UInt64}
    {fs : Contract.Words} {j : Nat} (hEv : closePoolHandler.eval x slot = .ok fs) (hj : j < 8)
    (hFit : 8 ≤ (c.acctOrEmpty (x.key sTarget)).data.size) :
    byteArrayRead (((closePoolHandler.model x slot).apply c.acctOrEmpty (x.key sTarget)).data) j =
      (u64ToLeBytes TOMBSTONE_CLOSED)[j]'hj ∧ TOMBSTONE_CLOSED ≠ 0 := by
  have h := closePoolHandler.tombstone_final_data hEv hj hFit
  have h1 : byteArrayRead (((closePoolHandler.model x slot).apply c.acctOrEmpty (x.key sTarget)).data) (0 + j) =
      (u64ToLeBytes TOMBSTONE_CLOSED)[j]'hj := h.1
  rw [Nat.zero_add] at h1
  exact ⟨h1, h.2⟩

/-- P1 #4 & P1 #6: CONCRETE close witness proving `target` is reaped (`none`), `dest` receives
    exact drained lamports (`1000 + 2500 = 3500`), `other` is untouched, AND pre-reap tombstone
    bytes at offsets 0..7 equal `u64ToLeBytes TOMBSTONE_CLOSED` despite `clearFields` zeroing offset 0! -/
theorem closePool_concrete_tombstone_and_drain :
    let tAcct : ChainAcct := ⟨targetKey, demoPid, 2500, ⟨Array.replicate 16 0xAA⟩, false⟩
    let c := mkChain4 1000 (some tAcct) 999 (fun _ h => Option.some.inj h ▸ rfl)
    let x := mkInputs4 c ByteArray.empty
    let sc : Scope := ⟨demoPid,
      [⟨systemProgId, false⟩, ⟨payerKey, true⟩, ⟨targetKey, true⟩, ⟨otherKey, false⟩], [payerKey]⟩
    let preReap := (closePoolHandler.model x 70).apply c.acctOrEmpty targetKey
    let post := (closePoolHandler.model x 70).commit sc c
    post targetKey = none ∧
    acctLamports post payerKey = 3500 ∧
    acctLamports post otherKey = 999 ∧
    byteArrayRead preReap.data 0 = 0x01 ∧
    byteArrayRead preReap.data 7 = 0xDE := by
  decide +kernel

theorem closePool_lamports_conserved {c : Chain} {s : Scope} {pda : Pubkey → Pubkey → Prop}
    {ok : Bool} {result : Pubkey → Option ChainAcct} (x : Query.Inputs Slot4) (slot : UInt64)
    (hAcctT : x.acct sTarget = c.acctOrEmpty (x.key sTarget))
    (hAcctP : x.acct sPayer = c.acctOrEmpty (x.key sPayer)) (hNe : x.key sTarget ≠ x.key sPayer)
    (hWrT : metaIsWritable s.metas (x.key sTarget) = true) (hWrP : metaIsWritable s.metas (x.key sPayer) = true)
    (step : (closePoolHandler.model x slot).Outcome pda s c ok result) :
    acctLamports result (x.key sTarget) + acctLamports result (x.key sPayer) =
      acctLamports c.accts (x.key sTarget) + acctLamports c.accts (x.key sPayer) :=
  closePoolHandler.lamports_conserved x slot hAcctT hAcctP hNe hWrT hWrP step

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslLifecycle."
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslLifecycleTest."

end LeanSVM.Verify.DslLifecycleTest
