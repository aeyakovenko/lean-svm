import LeanSVM.Verify.VerifiedCpiHandler

/-!
Live non-vacuity smoke tests for `VerifiedCpiHandler` (Layer 2):
1. `demoCallee` (`VerifiedHandler`) + `demoCaller` (`VerifiedCpiHandler2`):
   - Local no-CPI branch (`amt = 0`) on a real 4-account `LocalTxSetup` (`verify_local_prefix` +
     `protects_local`), committing `pool = 100`, `user = 50`, leaving `ext` untouched.
   - Generic `cpi_compose_handler` instantiation over arbitrary linked-CPI `SvmState` (`hMem : st.mem = sPre.mem`),
     with concrete `demoCpiHook` using `invokeUnsigned` (`sol_invoke_signed_c`).
   - Concrete two-program `Exact` + `Outcome` witness (`pool: 100 -> 125`, `user: 50 -> 25`, `ext: 10 -> 35`),
     plus bidirectional rejection witnesses (caller underflow, callee overflow atomic rollback,
     `Exact.of_guard`, `Exact.of_except`).
2. `demoClose` (`VerifiedCloseHandler`):
   - Positive close + rent refund witness on a real 2-account `LocalTxSetup` (`receipt` reaped to `none`,
     `dest` receives `500 + 2000 = 2500` lamports, pre-reap receipt magic cleared to `0`).
   - Rejection witnesses: missing signer (arbitrary `VerifyCpiHandler`) and aliased prefix.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.VerifiedCpiHandlerTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.HandlerCpiForwarded
open LeanSVM.Verify.HandlerCpiWriteback LeanSVM.Verify.CpiInvokeAuto

/-! ### 0. Shared Account Specs, Account-Map Helpers, and Readback Combinators -/

def progU64Spec {ι : Type} : AccountSpec ι where
  writable := true
  owner    := .program
  minSize  := 8

def extSpec : AccountSpec (Fin 4) where
  writable := true
  minSize  := 8

private theorem fits_put0 {n : Nat} (h : 8 ≤ n) (v : UInt64) :
    Contract.Fits n (Writes.put 0 v Writes.nil).words := by
  intro f hf
  simp only [Writes.put, Writes.nil, List.mem_cons, List.not_mem_nil, or_false] at hf
  rw [hf]
  exact h

private def u64Data (v : UInt64) : ByteArray := ⟨(u64ToLeBytes v).toArray⟩
private theorem u64Data_size (v : UInt64) : (u64Data v).size = 8 := rfl

private theorem byteArrayReadU64_u64Data (v : UInt64) : byteArrayReadU64 (u64Data v) 0 = v := by
  have hPatch : u64Data v = patch (ByteArray.mk (Array.replicate 8 0)) 0 (u64ToLeBytes v) := by
    apply ByteArray.ext
    apply Array.ext
    · rfl
    · intro i hi1 _
      have hi : i < 8 := by simpa [u64Data, ByteArray.size, u64ToLeBytes] using hi1
      have hCases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals rfl
  rw [hPatch]
  exact Contract.byteArrayReadU64_patch_u64 (by decide)

private def acctFromList (xs : List ChainAcct) (k : Pubkey) : Option ChainAcct :=
  xs.find? (fun a => a.key == k)

private theorem acctFromList_keysConsistent (xs : List ChainAcct) :
    ∀ k a, acctFromList xs k = some a → a.key = k := fun k _ h =>
  eq_of_beq (List.find?_some (p := fun (a : ChainAcct) => a.key == k) h)

private theorem acctFromList_live {xs : List ChainAcct} (hLive : ∀ a ∈ xs, a.lamports ≠ 0) :
    ∀ k a, acctFromList xs k = some a → a.lamports ≠ 0 := fun _ _ h =>
  hLive _ (List.mem_of_find?_eq_some h)

private theorem committed_word_eq {c : Chain} {s : Scope} {a : Contract}
    {next : Pubkey → Option ChainAcct} {k : Pubkey} {v : UInt64} {acct : ChainAcct}
    (hNext : next = a.commit s c) (hWr : metaIsWritable s.metas k = true)
    (hApply : a.apply c.acctOrEmpty k = { acct with data := patch acct.data 0 (u64ToLeBytes v) })
    (hLam : acct.lamports ≠ 0) (hSz : 8 ≤ acct.data.size) :
    ∃ r, next k = some r ∧ byteArrayReadU64 r.data 0 = v := by
  have hAt := congrFun hNext k
  simp only [Contract.commit, hWr, ↓reduceIte, hApply, beq_iff_eq, ite_eq_right hLam] at hAt
  exact ⟨_, hAt, Contract.byteArrayReadU64_patch_u64 hSz⟩

private theorem rollback_of_disabled {a : Contract} {pda : Pubkey → Pubkey → Prop} {s : Scope}
    {c : Chain} {ok : Bool} {next : Pubkey → Option ChainAcct}
    (hOut : a.Outcome pda s c ok next) (hDis : ¬ a.Enabled pda s c.acctOrEmpty) :
    ok = false ∧ next = c.accts := by
  have hF : ok = false := by
    cases ok
    · rfl
    · exact False.elim (hDis (hOut.1.mp rfl))
  exact ⟨hF, by simpa [hF] using hOut.2⟩

/-! ### 1. Callee `VerifiedHandler` (`demoCallee`) & Caller `VerifiedCpiHandler2` (`demoCaller`) -/

def demoCallee : VerifiedHandler (Fin 1) 8 (UInt64 × UInt64) UInt64 where
  target  := 0
  specs   := [(0, progU64Spec)]
  read    := do
    let bal ← Query.word 0 0
    let delta ← Query.arg 0
    return (bal, delta)
  compute := fun v _slot => Scalar.add v.1 v.2
  fields  := fun _ _ nextBal => Writes.put 0 nextBal Writes.nil
  event   := fun _ _ nextBal => ⟨11, nextBal, 0, 0, 0⟩

@[inline] def demoCalleeEntry (input : Ptr) : SolanaM Unit :=
  demoCallee.entry noClock Err.invalidAccountData input

theorem demoCallee_bounded : demoCallee.toUpdate.Bounded :=
  demoCallee.bounded
    (fun p hp => by
      simp only [demoCallee, List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      decide)
    (fun x _ hSat _ =>
      have h0 : progU64Spec.Sat x 0 := hSat (0, progU64Spec) (by simp [demoCallee])
      ⟨h0.fits (by decide) (by decide), fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩)

theorem demoCallee_safe : demoCallee.toUpdate.Safe :=
  demoCallee.safe (specT := progU64Spec) (by simp [demoCallee]) rfl rfl
    (fun _ _ _ _ _ _ _ _ _ => fits_put0 (by decide) _)

/-- Real `sol_invoke_signed_c` hook forwarding slot 2 (`ext`, writable) to slot 3 (`calleePid`). -/
@[inline] def demoCpiHook (_amt : UInt64) (cur : Query.Cursor (Fin 4)) : SolanaM Unit :=
  invokeUnsigned 160 (cur.slot 3) cur.ix [(cur.slot 2, 1, 0)] [cur.slot 2] .infosFirst

def demoCaller (cpiHook : UInt64 → Query.Cursor (Fin 4) → SolanaM Unit) :
    VerifiedCpiHandler2 (Fin 4) 8 (UInt64 × UInt64 × UInt64) (UInt64 × UInt64 × UInt64) where
  first    := 0
  second   := 1
  specs    := [(0, progU64Spec), (1, progU64Spec), (2, extSpec)]
  distinct := [(0, 1), (0, 2), (1, 2)]
  read     := do
    let pool ← Query.word 0 0
    let user ← Query.word 1 0
    let amt ← Query.arg 0
    return (pool, user, amt)
  compute  := fun v _slot => do
    let (pool, user, amt) := v
    let newPool ← Scalar.add pool amt
    let newUser ← Scalar.sub user amt
    return (newPool, newUser, amt)
  fields₁  := fun _ _ res => Writes.put 0 res.1 Writes.nil
  fields₂  := fun _ _ res => Writes.put 0 res.2.1 Writes.nil
  after    := fun _ _ res cur => if res.2.2 == 0 then Pure.pure () else cpiHook res.2.2 cur

@[inline] def demoCallerEntry (cpiHook : UInt64 → Query.Cursor (Fin 4) → SolanaM Unit)
    (input : Ptr) : SolanaM Unit :=
  (demoCaller cpiHook).entry noClock Err.invalidAccountData input

theorem demoCaller_bounded (cpiHook : UInt64 → Query.Cursor (Fin 4) → SolanaM Unit) :
    (demoCaller cpiHook).toCpiUpdate2.Bounded :=
  (demoCaller cpiHook).bounded
    (fun p hp => by
      simp only [demoCaller, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      all_goals decide)
    (fun x _ hSat _ =>
      have h0 : progU64Spec.Sat x 0 := hSat (0, progU64Spec) (by simp [demoCaller])
      have h1 : progU64Spec.Sat x 1 := hSat (1, progU64Spec) (by simp [demoCaller])
      ⟨h0.fits (by decide) (by decide), fun _ _ =>
        ⟨h1.fits (by decide) (by decide), fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩⟩)

theorem demoCaller_safe (cpiHook : UInt64 → Query.Cursor (Fin 4) → SolanaM Unit) :
    (demoCaller cpiHook).toCpiUpdate2.Safe :=
  (demoCaller cpiHook).safe (spec₁ := progU64Spec) (spec₂ := progU64Spec)
    (Or.inl (by simp [demoCaller]))
    (by simp [demoCaller]) rfl rfl (by simp [demoCaller]) rfl rfl
    (fun _ _ _ _ _ _ _ _ _ => ⟨fits_put0 (by decide) _, fits_put0 (by decide) _⟩)

/-- Generic `cpi_compose_handler` instantiation over any linked-CPI state `st` matching `sPre.mem`. -/
theorem demoCaller_cpi_compose (cpiHook : UInt64 → Query.Cursor (Fin 4) → SolanaM Unit)
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (S : StrictInput.Prefix 4 c ms sg ix pid) {st : SvmState} (hMem : st.mem = S.slots.sPre.mem)
    (hLen : 4 ≤ ms.length) (route : Fin 1 → Fin 4 × UInt8 × UInt8)
    {child : Scope} {cx : Query.Inputs (Fin 1)} {pda : Pubkey → Pubkey → Prop}
    (hCxKey : ∀ j : Fin 1, cx.key j = routeKey hLen route j)
    (hCxAcct : ∀ j : Fin 1,
      cx.acct j = ((demoCaller cpiHook).localModel (Query.inputs c ms sg ix pid (prefixIndex 4 hLen)) 0).apply
        c.acctOrEmpty (routeKey hLen route j))
    (hChildRo : ChildRoUnforwarded c ms sg child route)
    (after_req : (demoCaller cpiHook).AfterReq S hLen 0 st child (demoCallee.model cx 0) pda)
    (after_callee : ∀ v res fs₁ fs₂ cFs,
      (demoCaller cpiHook).eval (Query.inputs c ms sg ix pid (prefixIndex 4 hLen)) 0 = .ok (v, res, fs₁, fs₂) →
      demoCallee.toUpdate.eval cx 0 = .ok cFs →
      let aLoc := (demoCaller cpiHook).localModel (Query.inputs c ms sg ix pid (prefixIndex 4 hLen)) 0
      (⟨pid, ms, sg⟩ : Scope).grants child pda →
      (demoCallee.model cx 0).Enabled pda child (aLoc.apply c.acctOrEmpty) →
      FwdStep S hLen route aLoc
        ((demoCaller cpiHook).toCpiUpdate2.midState S.slots (prefixIndex 4 hLen) st fs₁ fs₂)
        ((demoCaller cpiHook).after v 0 res (Query.slotCursor S.slots (prefixIndex 4 hLen)))
        (fun F => CalleeHandlerSlots F demoCallee.target cFs)) :
    ((demoCaller cpiHook).cpiModel (Query.inputs c ms sg ix pid (prefixIndex 4 hLen)) 0
      child (demoCallee.model cx 0)).Validates pda ⟨pid, ms, sg⟩ c
      (demoCallerEntry cpiHook ACC_MEM_LO st) :=
  (demoCaller cpiHook).cpi_compose_handler demoCallee (demoCaller_safe cpiHook)
    (demoCaller_bounded cpiHook) demoCallee_safe S hMem Err.invalidAccountData 0 0 hLen route
    (noClock_exec _) hCxKey hCxAcct hChildRo after_req after_callee

/-! ### 2. Concrete 4-Account Setup, Exact Evaluators & Witnesses -/

private def callerPid : Pubkey := ⟨10, 0, 0, 0⟩
private def calleePid : Pubkey := ⟨20, 0, 0, 0⟩
private def poolKey : Pubkey := ⟨11, 0, 0, 0⟩
private def userKey : Pubkey := ⟨12, 0, 0, 0⟩
private def extKey : Pubkey := ⟨13, 0, 0, 0⟩

private def callerAccts (poolBal userBal extBal : UInt64) : List ChainAcct :=
  [{ key := poolKey, owner := callerPid, lamports := 1000, data := u64Data poolBal },
   { key := userKey, owner := callerPid, lamports := 1000, data := u64Data userBal },
   { key := extKey, owner := calleePid, lamports := 1000, data := u64Data extBal },
   { key := calleePid, owner := systemProgId, lamports := 1000, data := ByteArray.empty, executable := true }]

private def mkCallerChain (poolBal userBal extBal : UInt64) : Chain where
  accts := acctFromList (callerAccts poolBal userBal extBal)
  slot := 0
  keysConsistent := acctFromList_keysConsistent _

private def callerMetas : List TxAccMeta :=
  [{ key := poolKey, isWritable := true }, { key := userKey, isWritable := true },
   { key := extKey, isWritable := true }, { key := calleePid, isWritable := false }]

private def childScope : Scope :=
  { program := calleePid, metas := [{ key := extKey, isWritable := true }], signers := [] }

private def mkCalleeInputs (c : Chain) (amt : UInt64) : Query.Inputs (Fin 1) where
  key _ := extKey
  acct _ := c.acctOrEmpty extKey
  writable _ := true
  signer _ := false
  ix := u64Data amt
  pid := calleePid

private theorem callerAcct_eq (poolBal userBal extBal : UInt64) :
    let c := mkCallerChain poolBal userBal extBal
    c.acctOrEmpty poolKey = { key := poolKey, owner := callerPid, lamports := 1000, data := u64Data poolBal } ∧
    c.acctOrEmpty userKey = { key := userKey, owner := callerPid, lamports := 1000, data := u64Data userBal } ∧
    c.acctOrEmpty extKey = { key := extKey, owner := calleePid, lamports := 1000, data := u64Data extBal } ∧
    c.acctOrEmpty calleePid =
      { key := calleePid, owner := systemProgId, lamports := 1000, data := ByteArray.empty, executable := true } := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals simp [mkCallerChain, acctFromList, callerAccts, Chain.acctOrEmpty,
    poolKey, userKey, extKey, calleePid]

private theorem mkCallerSetup (poolBal userBal extBal amt : UInt64) :
    LocalTxSetup (mkCallerChain poolBal userBal extBal) callerMetas [] (u64Data amt) callerPid := by
  obtain ⟨hP, hU, hE, hC⟩ := callerAcct_eq poolBal userBal extBal
  refine ⟨fun m hm => ?_, by decide, (u64Data_size amt).symm ▸ (by decide), by decide⟩
  simp only [callerMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · simp [hP, u64Data_size, MAX_PERMITTED_DATA_LENGTH]
  · simp [hU, u64Data_size, MAX_PERMITTED_DATA_LENGTH]
  · simp [hE, u64Data_size, MAX_PERMITTED_DATA_LENGTH]
  · simp [hC, MAX_PERMITTED_DATA_LENGTH]

private theorem demoCaller_eval_eq (cpiHook : UInt64 → Query.Cursor (Fin 4) → SolanaM Unit)
    (poolBal userBal extBal amt : UInt64) :
    let x := Query.inputs (mkCallerChain poolBal userBal extBal) callerMetas [] (u64Data amt) callerPid
      (prefixIndex 4 (by decide))
    (demoCaller cpiHook).eval x 0 =
      if poolBal.toNat + amt.toNat < 2 ^ 64 then
        if amt ≤ userBal then
          .ok ((poolBal, userBal, amt), (poolBal + amt, userBal - amt, amt),
            [(0, poolBal + amt)], [(0, userBal - amt)])
        else .error Err.arithmeticOverflow
      else .error Err.arithmeticOverflow := by
  obtain ⟨hP, hU, hE, _⟩ := callerAcct_eq poolBal userBal extBal
  have hRead : ((demoCaller cpiHook).toCpiUpdate2.read).eval
      (Query.inputs (mkCallerChain poolBal userBal extBal) callerMetas [] (u64Data amt) callerPid
        (prefixIndex 4 (by decide))) = .ok (poolBal, userBal, amt) := by
    rw [VerifiedCpiHandler2.toCpiUpdate2, guardedRead_eval_ok_iff]
    refine ⟨fun p hp => ?_, fun p hp => ?_, ?_⟩
    · simp only [demoCaller, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨(fun _ => by dsimp only [Query.inputs, prefixIndex, callerMetas]
                            decide),
          (fun h => by cases h),
          (by simp [Query.inputs, prefixIndex, callerMetas, hP, progU64Spec]),
          (fun _ => by simp [Query.inputs, prefixIndex, callerMetas, hP, u64Data_size, progU64Spec]),
          (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
      · exact ⟨(fun _ => by dsimp only [Query.inputs, prefixIndex, callerMetas]
                            decide),
          (fun h => by cases h),
          (by simp [Query.inputs, prefixIndex, callerMetas, hU, progU64Spec]),
          (fun _ => by simp [Query.inputs, prefixIndex, callerMetas, hU, u64Data_size, progU64Spec]),
          (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
      · exact ⟨(fun _ => by dsimp only [Query.inputs, prefixIndex, callerMetas]
                            decide),
          (fun h => by cases h), trivial,
          (fun _ => by simp [Query.inputs, prefixIndex, callerMetas, hE, u64Data_size, extSpec]),
          (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
    · simp only [demoCaller, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      all_goals dsimp only [Query.inputs, prefixIndex, callerMetas]
      all_goals decide
    · simp only [demoCaller, query_bind, query_pure, Query.word, Query.arg,
        Except.ok.injEq, exists_eq_left', Prod.mk.injEq]
      exact ⟨by simpa [Query.inputs, prefixIndex, callerMetas, hP] using byteArrayReadU64_u64Data poolBal,
        by simpa [Query.inputs, prefixIndex, callerMetas, hU] using byteArrayReadU64_u64Data userBal,
        by simpa [Query.inputs] using byteArrayReadU64_u64Data amt⟩
  dsimp only
  unfold VerifiedCpiHandler2.eval Query.CpiUpdate2.eval
  have hSz : ¬ ((u64Data amt).size < (8 : UInt64).toNat) := by
    rw [u64Data_size]
    decide
  change (if (u64Data amt).size < (8 : UInt64).toNat then _ else _) = _
  rw [ite_eq_right hSz]
  change (do let a ← (demoCaller cpiHook).toCpiUpdate2.read.eval _
             let b ← ((demoCaller cpiHook).toCpiUpdate2.compute a 0).eval
             Pure.pure (a, b, ((demoCaller cpiHook).toCpiUpdate2.fields₁ a 0 b).words,
               ((demoCaller cpiHook).toCpiUpdate2.fields₂ a 0 b).words)) = _
  simp only [Bind.bind, Except.bind, hRead]
  dsimp only [demoCaller, VerifiedCpiHandler2.toCpiUpdate2, Bind.bind, Except.bind, Pure.pure, Except.pure,
    Scalar.bind, Scalar.add, Scalar.sub, Scalar.pure]
  by_cases h1 : poolBal.toNat + amt.toNat < 2 ^ 64
  · by_cases h2 : amt ≤ userBal
    · simp only [h1, h2, ↓reduceIte]
      rfl
    · simp only [h1, h2, ↓reduceIte]
  · simp only [h1, ↓reduceIte]

private theorem demoCallee_eval_eq (poolBal userBal extBal amt : UInt64) :
    demoCallee.toUpdate.eval (mkCalleeInputs (mkCallerChain poolBal userBal extBal) amt) 0 =
      if extBal.toNat + amt.toNat < 2 ^ 64 then .ok [(0, extBal + amt)] else .error Err.arithmeticOverflow := by
  obtain ⟨_, _, hE, _⟩ := callerAcct_eq poolBal userBal extBal
  have hRead : demoCallee.toUpdate.read.eval (mkCalleeInputs (mkCallerChain poolBal userBal extBal) amt) =
      .ok (extBal, amt) := by
    rw [VerifiedHandler.toUpdate, guardedRead_eval_ok_iff]
    refine ⟨fun p hp => ?_, (fun _ hp => by cases hp), ?_⟩
    · simp only [demoCallee, List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      exact ⟨(fun _ => rfl), (fun h => by cases h), (by simp [mkCalleeInputs, hE, progU64Spec]),
        (fun _ => by simp [mkCalleeInputs, hE, u64Data_size, progU64Spec]),
        (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
    · simp only [demoCallee, query_bind, query_pure, Query.word, Query.arg,
        Except.ok.injEq, exists_eq_left', Prod.mk.injEq]
      exact ⟨by simpa [mkCalleeInputs, hE] using byteArrayReadU64_u64Data extBal,
        by simpa [mkCalleeInputs] using byteArrayReadU64_u64Data amt⟩
  unfold Query.Update.eval
  have hSz : ¬ ((u64Data amt).size < (8 : UInt64).toNat) := by
    rw [u64Data_size]
    decide
  change (if (u64Data amt).size < (8 : UInt64).toNat then _ else _) = _
  rw [ite_eq_right hSz]
  change (do let a ← demoCallee.toUpdate.read.eval _
             let b ← (demoCallee.toUpdate.compute a 0).eval
             Pure.pure (demoCallee.toUpdate.fields a 0 b).words) = _
  simp only [Bind.bind, Except.bind, hRead]
  dsimp only [demoCallee, VerifiedHandler.toUpdate, Pure.pure, Except.pure, Scalar.add]
  by_cases h1 : extBal.toNat + amt.toNat < 2 ^ 64
  · simp only [h1, ↓reduceIte]
    rfl
  · simp only [h1, ↓reduceIte]

/-- **Non-Vacuity Witness 1 (Local Branch `amt = 0`)**: On a real 4-account `LocalTxSetup`,
    `demoCallerEntry` executes the no-CPI branch via `verify_local_prefix`, succeeds, commits
    `pool = 100`, `user = 50`, and leaves `ext` protected & untouched! -/
theorem demoCaller_local_nonvacuous_ok (cpiHook : UInt64 → Query.Cursor (Fin 4) → SolanaM Unit) :
    let c := mkCallerChain 100 50 10
    let next := executeChainTxn c callerPid (demoCallerEntry cpiHook) callerMetas [] (u64Data 0)
    (∃ post, demoCallerEntry cpiHook ACC_MEM_LO (serializeTx c callerMetas [] (u64Data 0) callerPid) =
      .ok () post) ∧
    (∃ a, next.accts poolKey = some a ∧ byteArrayReadU64 a.data 0 = 100) ∧
    (∃ a, next.accts userKey = some a ∧ byteArrayReadU64 a.data 0 = 50) ∧
    next.accts extKey = c.accts extKey ∧
    Contract.Protects calleePid c next.accts := by
  let c := mkCallerChain 100 50 10
  let S := mkCallerSetup 100 50 10 0
  let P : StrictInput.Prefix 4 c callerMetas [] (u64Data 0) callerPid := StrictInput.Prefix.ofLocal 4 S
  have hEv : (demoCaller cpiHook).eval
      (Query.inputs c callerMetas [] (u64Data 0) callerPid (prefixIndex 4 (by decide))) 0 =
      .ok ((100, 50, 0), (100, 50, 0), [(0, 100)], [(0, 50)]) := by
    simpa [c] using demoCaller_eval_eq cpiHook 100 50 10 0
  have hVal : ((demoCaller cpiHook).localModel
      (Query.inputs c callerMetas [] (u64Data 0) callerPid (prefixIndex 4 (by decide))) 0).Validates
      (fun _ _ => False) ⟨callerPid, callerMetas, []⟩ c
      (demoCallerEntry cpiHook ACC_MEM_LO (serializeTx c callerMetas [] (u64Data 0) callerPid)) := by
    refine (demoCaller cpiHook).verify_local_prefix (demoCaller_safe cpiHook)
      (demoCaller_bounded cpiHook) P rfl Err.invalidAccountData 0 (by decide)
      (noClock_exec _) fun v res fs₁ fs₂ hEq => ?_
    rw [hEv] at hEq
    cases hEq
    exact ⟨_, rfl, rfl⟩
  have hEn : ((demoCaller cpiHook).localModel
      (Query.inputs c callerMetas [] (u64Data 0) callerPid (prefixIndex 4 (by decide))) 0).Enabled
      (fun _ _ => False) ⟨callerPid, callerMetas, []⟩ c.acctOrEmpty :=
    ((demoCaller cpiHook).toCpiUpdate2.localModel_enabled (demoCaller_safe cpiHook)
      (prefixIndex 4 (by decide)) 0).mpr ⟨_, hEv⟩
  obtain ⟨post, hOk, _⟩ := hVal.success hEn
  have hOut := Contract.refines hVal
  have hLiveAll : ∀ a ∈ callerAccts 100 50 10, a.lamports ≠ 0 := by
    intro a ha
    simp only [callerAccts, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    all_goals decide
  have hNextEq : (executeChainTxn c callerPid (demoCallerEntry cpiHook) callerMetas [] (u64Data 0)).accts =
      ((demoCaller cpiHook).localModel
        (Query.inputs c callerMetas [] (u64Data 0) callerPid (prefixIndex 4 (by decide))) 0).commit
        ⟨callerPid, callerMetas, []⟩ c := by
    simpa [hOut.1.mpr hEn] using hOut.2
  have hLocEq : (demoCaller cpiHook).localModel
      (Query.inputs c callerMetas [] (u64Data 0) callerPid (prefixIndex 4 (by decide))) 0 =
      .seq (.words poolKey [(0, 100)]) (.words userKey [(0, 50)]) := by
    unfold VerifiedCpiHandler2.localModel Query.CpiUpdate2.localModel
    rw [show (demoCaller cpiHook).toCpiUpdate2.eval _ 0 = _ from hEv]
    rfl
  obtain ⟨hP, hU, _, _⟩ := callerAcct_eq 100 50 10
  have hNe01 : userKey ≠ poolKey := by decide
  refine ⟨⟨post, hOk⟩, ?_, ?_, ?_, ?_⟩
  · refine committed_word_eq (acct := { key := poolKey, owner := callerPid, lamports := 1000, data := u64Data 100 })
      hNextEq (by decide) ?_ (by decide) (by decide)
    rw [hLocEq]
    simp only [Contract.apply, words_apply_other userKey poolKey _ _ hNe01.symm, words_apply_one]
    rw [show c.acctOrEmpty poolKey = _ from hP]
    rfl
  · refine committed_word_eq (acct := { key := userKey, owner := callerPid, lamports := 1000, data := u64Data 50 })
      hNextEq (by decide) ?_ (by decide) (by decide)
    rw [hLocEq]
    simp only [Contract.apply, words_apply_one, words_apply_other poolKey userKey _ _ hNe01]
    rw [show c.acctOrEmpty userKey = _ from hU]
    rfl
  · exact (demoCaller cpiHook).nonTarget_local_unchanged _ 0 hOut
      (by dsimp only [Query.inputs, prefixIndex, callerMetas, demoCaller]
          decide)
      (by dsimp only [Query.inputs, prefixIndex, callerMetas, demoCaller]
          decide)
      (acctFromList_live hLiveAll extKey)
  · exact (demoCaller cpiHook).protects_local _ 0 hOut (by decide)
      (fun k _ => acctFromList_live hLiveAll k)

/-- **Non-Vacuity Witness 2 (Two-Program CPI Exactness + Bidirectional Rejections)**:
    - `pool = 100, user = 50, ext = 10, amt = 25`: succeeds (`ok = true`), commits `pool = 125`,
      `user = 25`, `ext = 35`!
    - `amt = 60 > 50` (caller underflow): `ok = false` and full rollback (`next = c.accts`) via `exact_cpi`!
    - `ext = 0xFFFFFFFFFFFFFFFF, amt = 1` (callee overflow): `ok = false` and atomic rollback! -/
theorem demoCaller_cpi_exact_and_rejections (cpiHook : UInt64 → Query.Cursor (Fin 4) → SolanaM Unit) :
    (let c := mkCallerChain 100 50 10
     let x := Query.inputs c callerMetas [] (u64Data 25) callerPid (prefixIndex 4 (by decide))
     let m := (demoCaller cpiHook).cpiModel x 0 childScope (demoCallee.model (mkCalleeInputs c 25) 0)
     ∀ ok next, m.Outcome (fun _ _ => False) ⟨callerPid, callerMetas, []⟩ c ok next →
       ok = true ∧
       (∃ a, next poolKey = some a ∧ byteArrayReadU64 a.data 0 = 125) ∧
       (∃ a, next userKey = some a ∧ byteArrayReadU64 a.data 0 = 25) ∧
       (∃ a, next extKey = some a ∧ byteArrayReadU64 a.data 0 = 35)) ∧
    (let c := mkCallerChain 100 50 10
     let x := Query.inputs c callerMetas [] (u64Data 60) callerPid (prefixIndex 4 (by decide))
     let m := (demoCaller cpiHook).cpiModel x 0 childScope (demoCallee.model (mkCalleeInputs c 60) 0)
     ∀ ok next, m.Outcome (fun _ _ => False) ⟨callerPid, callerMetas, []⟩ c ok next →
       ok = false ∧ next = c.accts) ∧
    (let c := mkCallerChain 100 50 0xFFFFFFFFFFFFFFFF
     let x := Query.inputs c callerMetas [] (u64Data 1) callerPid (prefixIndex 4 (by decide))
     let m := (demoCaller cpiHook).cpiModel x 0 childScope (demoCallee.model (mkCalleeInputs c 1) 0)
     ∀ ok next, m.Outcome (fun _ _ => False) ⟨callerPid, callerMetas, []⟩ c ok next →
       ok = false ∧ next = c.accts) := by
  have hNe01 : userKey ≠ poolKey := by decide
  have hNe20 : extKey ≠ poolKey := by decide
  have hNe21 : extKey ≠ userKey := by decide
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    intro ok next hOut
    let c := mkCallerChain 100 50 10
    let x := Query.inputs c callerMetas [] (u64Data 25) callerPid (prefixIndex 4 (by decide))
    have hEv : (demoCaller cpiHook).eval x 0 = .ok ((100, 50, 25), (125, 25, 25), [(0, 125)], [(0, 25)]) := by
      simpa [c, x] using demoCaller_eval_eq cpiHook 100 50 10 25
    have hCEv : demoCallee.toUpdate.eval (mkCalleeInputs c 25) 0 = .ok [(0, 35)] := by
      simpa [c] using demoCallee_eval_eq 100 50 10 25
    have hModelEq : (demoCaller cpiHook).cpiModel x 0 childScope (demoCallee.model (mkCalleeInputs c 25) 0) =
        .seq (.seq (.words poolKey [(0, 125)]) (.words userKey [(0, 25)]))
          (.invoke childScope (.words extKey [(0, 35)])) := by
      unfold VerifiedCpiHandler2.cpiModel VerifiedCpiHandler2.localModel Query.CpiUpdate2.localModel
        VerifiedHandler.model Query.Update.model
      rw [show (demoCaller cpiHook).toCpiUpdate2.eval x 0 = _ from hEv, hCEv]
      rfl
    obtain ⟨hP, hU, hE, _⟩ := callerAcct_eq 100 50 10
    have hEn : ((demoCaller cpiHook).cpiModel x 0 childScope (demoCallee.model (mkCalleeInputs c 25) 0)).Enabled
        (fun _ _ => False) ⟨callerPid, callerMetas, []⟩ c.acctOrEmpty := by
      rw [hModelEq]
      refine ⟨⟨Contract.words_enabled (by decide) (by simp [c, hP]) (fits_put0 (by simp [c, hP, u64Data_size]) _),
        Contract.words_enabled (by decide) (by rw [words_apply_other poolKey userKey _ _ hNe01]
                                               simp [c, hU])
          (fits_put0 (by rw [words_apply_other poolKey userKey _ _ hNe01, hU, u64Data_size]
                         decide) _)⟩,
        ⟨fun k hk => by
          simp only [childScope, metaIsWritable, List.any_cons, List.any_nil, Bool.or_false,
            Bool.and_true, beq_iff_eq] at hk
          subst hk
          decide, fun _ hm => by cases hm⟩,
        Contract.words_enabled (by decide)
          (by rw [Contract.apply, words_apply_other userKey extKey _ _ hNe21,
                words_apply_other poolKey extKey _ _ hNe20, hE]
              rfl)
          (fits_put0 (by rw [Contract.apply, words_apply_other userKey extKey _ _ hNe21,
                words_apply_other poolKey extKey _ _ hNe20, hE, u64Data_size]
                         decide) _)⟩
    have hOk : ok = true := hOut.1.mpr hEn
    have hNext : next = (Contract.seq (.seq (.words poolKey [(0, 125)]) (.words userKey [(0, 25)]))
        (.invoke childScope (.words extKey [(0, 35)]))).commit ⟨callerPid, callerMetas, []⟩ c := by
      rw [← hModelEq]
      simpa [hOk] using hOut.2
    refine ⟨hOk, ?_, ?_, ?_⟩
    · refine committed_word_eq (acct := { key := poolKey, owner := callerPid, lamports := 1000, data := u64Data 100 })
        hNext (by decide) ?_ (by decide) (by decide)
      simp only [Contract.apply, words_apply_other extKey poolKey _ _ hNe20.symm,
        words_apply_other userKey poolKey _ _ hNe01.symm, words_apply_one]
      rw [show c.acctOrEmpty poolKey = _ from hP]
      rfl
    · refine committed_word_eq (acct := { key := userKey, owner := callerPid, lamports := 1000, data := u64Data 50 })
        hNext (by decide) ?_ (by decide) (by decide)
      simp only [Contract.apply, words_apply_other extKey userKey _ _ hNe21.symm,
        words_apply_one, words_apply_other poolKey userKey _ _ hNe01]
      rw [show c.acctOrEmpty userKey = _ from hU]
      rfl
    · refine committed_word_eq (acct := { key := extKey, owner := calleePid, lamports := 1000, data := u64Data 10 })
        hNext (by decide) ?_ (by decide) (by decide)
      simp only [Contract.apply, words_apply_one, words_apply_other userKey extKey _ _ hNe21,
        words_apply_other poolKey extKey _ _ hNe20]
      rw [show c.acctOrEmpty extKey = _ from hE]
      rfl
  · dsimp only
    intro ok next hOut
    have hErr : (demoCaller cpiHook).eval
        (Query.inputs (mkCallerChain 100 50 10) callerMetas [] (u64Data 60) callerPid (prefixIndex 4 (by decide))) 0 =
        .error Err.arithmeticOverflow := by
      simpa using demoCaller_eval_eq cpiHook 100 50 10 60
    exact rollback_of_disabled hOut fun ⟨hLocEn, _⟩ => by
      simp only [VerifiedCpiHandler2.localModel, Query.CpiUpdate2.localModel,
        show (demoCaller cpiHook).toCpiUpdate2.eval _ 0 = _ from hErr,
        Query.CpiUpdate2.localContract, Contract.Enabled] at hLocEn
      exact Bool.noConfusion hLocEn
  · dsimp only
    intro ok next hOut
    have hCalErr : demoCallee.toUpdate.eval (mkCalleeInputs (mkCallerChain 100 50 0xFFFFFFFFFFFFFFFF) 1) 0 =
        .error Err.arithmeticOverflow := by
      simpa using demoCallee_eval_eq 100 50 0xFFFFFFFFFFFFFFFF 1
    exact rollback_of_disabled hOut fun ⟨_, _, hCalEn⟩ => by
      simp only [VerifiedHandler.model, Query.Update.model, hCalErr] at hCalEn
      exact Bool.noConfusion hCalEn

/-- **Bidirectional `guardContract` / `ofExcept` Rejection Witness**:
    Both combinators reject and roll back on false guard / `.error` via `Exact.outcome_iff`. -/
theorem bidirectional_guard_and_except_reject (c : Chain) (s : Scope) (body : Contract)
    (ok1 ok2 : Bool) (next1 next2 : Pubkey → Option ChainAcct)
    (hOut1 : (guardContract false body).Outcome (fun _ _ => False) s c ok1 next1)
    (hOut2 : (ofExcept (Except.error (42 : UInt64) : Except UInt64 Unit) (fun _ => body)).Outcome
      (fun _ _ => False) s c ok2 next2) :
    (ok1 = false ∧ next1 = c.accts) ∧ (ok2 = false ∧ next2 = c.accts) := by
  have hEx1 := Exact.of_guard (pda := fun _ _ => False) (s := s) (db := c.acctOrEmpty) false body
    (fun h => Bool.noConfusion h)
  have hEx2 := Exact.of_except (pda := fun _ _ => False) (s := s) (db := c.acctOrEmpty)
    (Except.error (42 : UInt64) : Except UInt64 Unit) (fun _ => body) (fun _ h => by cases h)
  obtain ⟨_, hErr1, hRoll1, _⟩ := hEx1.outcome_iff hOut1
  obtain ⟨_, hErr2, hRoll2, _⟩ := hEx2.outcome_iff hOut2
  exact ⟨⟨hErr1.mpr (by decide), hRoll1 (by decide)⟩, ⟨hErr2.mpr (by decide), hRoll2 (by decide)⟩⟩

/-! ### 3. `VerifiedCloseHandler` (`demoClose`): Positive Close + Rent Refund + Rejections -/

def RECEIPT_MAGIC : UInt64 := 0x5245435430303031

def receiptSpec : AccountSpec (Fin 2) where
  writable := true
  owner    := .program
  minSize  := 8
  magic    := some (0, RECEIPT_MAGIC)

def destSpec : AccountSpec (Fin 2) where
  writable := true
  signer   := true

def demoClose : VerifiedCloseHandler (Fin 2) 0 Unit Unit where
  target   := 0
  dest     := 1
  specs    := [(0, receiptSpec), (1, destSpec)]
  distinct := [(0, 1)]
  read     := Pure.pure ()
  compute  := fun _ _ => Pure.pure ()
  fields   := fun _ _ _ => Writes.put 0 0 Writes.nil
  event    := fun _ _ _ lam => ⟨99, lam, 0, 0, 0⟩

@[inline] def demoCloseEntry (input : Ptr) : SolanaM Unit :=
  demoClose.entryNoClock Err.invalidAccountData input

theorem demoClose_bounded : demoClose.toClose.Bounded :=
  demoClose.bounded
    (fun p hp => by
      simp only [demoClose, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      all_goals decide)
    (fun _ _ _ _ => trivial)

theorem demoClose_safe : demoClose.toClose.Safe :=
  demoClose.safe (specT := receiptSpec) (specD := destSpec) (Or.inl (by simp [demoClose]))
    (by simp [demoClose]) rfl rfl (by simp [demoClose]) rfl
    (fun _ _ _ _ _ _ _ _ _ => fits_put0 (by decide) _)

private def receiptKey : Pubkey := ⟨41, 0, 0, 0⟩
private def destKey : Pubkey := ⟨42, 0, 0, 0⟩
private def closePid : Pubkey := ⟨40, 0, 0, 0⟩

private def closeAccts (receiptData : ByteArray) : List ChainAcct :=
  [{ key := receiptKey, owner := closePid, lamports := 2000, data := receiptData },
   { key := destKey, owner := systemProgId, lamports := 500, data := ByteArray.empty }]

private def mkCloseChain (receiptData : ByteArray) : Chain where
  accts := acctFromList (closeAccts receiptData)
  slot := 0
  keysConsistent := acctFromList_keysConsistent _

private def closeMetas : List TxAccMeta :=
  [{ key := receiptKey, isWritable := true }, { key := destKey, isWritable := true }]

private theorem mkCloseSetup (receiptData : ByteArray) (hSz : receiptData.size ≤ MAX_PERMITTED_DATA_LENGTH)
    (sg : List Pubkey) :
    LocalTxSetup (mkCloseChain receiptData) closeMetas sg ByteArray.empty closePid := by
  refine ⟨fun m hm => ?_, by decide, by decide, by decide⟩
  simp only [closeMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · simpa [mkCloseChain, acctFromList, closeAccts, Chain.acctOrEmpty] using hSz
  · simp [mkCloseChain, acctFromList, closeAccts, Chain.acctOrEmpty, receiptKey, destKey]

/-- **Positive Non-Vacuity Close + Rent Refund Witness**:
    On a real 2-account `LocalTxSetup`, `demoCloseEntry` succeeds, reaps `receiptKey` to `none`,
    credits `destKey` with `500 + 2000 = 2500` lamports, and clears `receiptKey`'s magic word to `0`! -/
theorem demoClose_nonvacuous_ok :
    let c := mkCloseChain (u64Data RECEIPT_MAGIC)
    let next := executeChainTxn c closePid demoCloseEntry closeMetas [destKey] ByteArray.empty
    let x := Query.inputs c closeMetas [destKey] ByteArray.empty closePid (prefixIndex 2 (by decide))
    (∃ post, demoCloseEntry ACC_MEM_LO (serializeTx c closeMetas [destKey] ByteArray.empty closePid) =
      .ok () post) ∧
    next.accts receiptKey = none ∧
    next.accts destKey = some { key := destKey, owner := systemProgId, lamports := 2500, data := ByteArray.empty } ∧
    byteArrayReadU64 ((demoClose.model x 0).apply c.acctOrEmpty receiptKey).data 0 = 0 := by
  let c := mkCloseChain (u64Data RECEIPT_MAGIC)
  let S := mkCloseSetup (u64Data RECEIPT_MAGIC) (by decide) [destKey]
  let P : StrictInput.Prefix 2 c closeMetas [destKey] ByteArray.empty closePid := StrictInput.Prefix.ofLocal 2 S
  let x := Query.inputs c closeMetas [destKey] ByteArray.empty closePid (prefixIndex 2 (by decide))
  have hVal : (demoClose.model x 0).Validates (fun _ _ => False) ⟨closePid, closeMetas, [destKey]⟩ c
      (demoCloseEntry ACC_MEM_LO (serializeTx c closeMetas [destKey] ByteArray.empty closePid)) :=
    (demoClose.verify_prefix_noClock demoClose_safe demoClose_bounded P Err.invalidAccountData
      STACK_MEM_HI (by decide)).valid
  have hEval : demoClose.eval x 0 = .ok [(0, 0)] := by
    rw [VerifiedCloseHandler.eval, Query.Close.eval_ok]
    refine ⟨by decide, by simp [x, Query.inputs, prefixIndex, closeMetas, c, mkCloseChain, acctFromList,
      closeAccts, Chain.acctOrEmpty, receiptKey, destKey, demoClose, VerifiedCloseHandler.toClose],
      (), ?_, (), rfl, rfl⟩
    rw [VerifiedCloseHandler.toClose, guardedRead_eval_ok_iff]
    refine ⟨fun p hp => ?_, fun p hp => ?_, rfl⟩
    · simp only [demoClose, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · refine ⟨(fun _ => by decide), (fun h => by cases h),
          (by simp [x, Query.inputs, prefixIndex, closeMetas, c, mkCloseChain, acctFromList, closeAccts,
            Chain.acctOrEmpty, receiptSpec]),
          (fun _ => by simp [x, Query.inputs, prefixIndex, closeMetas, c, mkCloseChain, acctFromList, closeAccts,
            Chain.acctOrEmpty, u64Data_size, receiptSpec]),
          (fun _ _ hEq => ?_), (fun _ _ h => by cases h)⟩
        cases hEq
        simpa [x, Query.inputs, prefixIndex, closeMetas, c, mkCloseChain, acctFromList, closeAccts,
          Chain.acctOrEmpty] using byteArrayReadU64_u64Data RECEIPT_MAGIC
      · exact ⟨(fun _ => by decide), (fun _ => by decide), trivial, (fun h => absurd h (by decide)),
          (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
    · simp only [demoClose, List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      decide
  have hEn : (demoClose.model x 0).Enabled (fun _ _ => False) ⟨closePid, closeMetas, [destKey]⟩ c.acctOrEmpty :=
    (demoClose.toClose.enabled demoClose_safe (prefixIndex 2 (by decide)) 0).mpr ⟨[(0, 0)], hEval⟩
  obtain ⟨post, hOk, _⟩ := hVal.success hEn
  have hOut := Contract.refines hVal
  have hLive : (c.acctOrEmpty (x.key demoClose.dest)).lamports +
      (c.acctOrEmpty (x.key demoClose.target)).lamports ≠ 0 := by
    simp [x, Query.inputs, prefixIndex, closeMetas, c, mkCloseChain, acctFromList, closeAccts,
      Chain.acctOrEmpty, receiptKey, destKey, demoClose]
  obtain ⟨_, hReap, hDest, _, hData⟩ :=
    demoClose.outcome_reclaimed demoClose_safe (prefixIndex 2 (by decide)) 0 hEval hLive hOut
  refine ⟨⟨post, hOk⟩, hReap, ?_, ?_⟩
  · simpa [x, Query.inputs, prefixIndex, closeMetas, c, mkCloseChain, acctFromList, closeAccts,
      Chain.acctOrEmpty, receiptKey, destKey, demoClose] using hDest
  · have hData' : ((demoClose.model x 0).apply c.acctOrEmpty receiptKey).data =
        ((Contract.words receiptKey [(0, 0)]).apply c.acctOrEmpty receiptKey).data := hData
    rw [hData', words_apply_one]
    exact Contract.byteArrayReadU64_patch_u64 (by decide)

/-- **Close Rejection Witness 1 (Missing Signer, Arbitrary `VerifyCpiHandler`)**:
    Omitting `destKey` from `signers` causes `demoCloseEntry` to reject for ANY `VerifyCpiHandler`. -/
theorem demoClose_rejects_missing_signer (hCpi : VerifyCpiHandler) :
    ∀ post, demoCloseEntry ACC_MEM_LO
      (serializeTxWithCpi (mkCloseChain (u64Data RECEIPT_MAGIC)) closeMetas [] ByteArray.empty closePid hCpi) ≠
      .ok () post := by
  intro post hOk
  let S := mkCloseSetup (u64Data RECEIPT_MAGIC) (by decide) []
  have hPost := demoClose.backward_ok_prefix demoClose_bounded S.slots hCpi STACK_MEM_HI
    Err.invalidAccountData (by decide) (fun _ => S.nonDup _) (noClock_exec _) hOk
  have hSg : decide (destKey ∈ ([] : List Pubkey)) = true :=
    (hPost.2.1 (1, destSpec) (by simp [demoClose])).signer rfl
  simp at hSg

/-- **Close Rejection Witness 2 (Aliased `[receiptKey, receiptKey]`)**:
    Passing aliased `target = dest` rejects with `Err.invalidAccountData` preserving state! -/
theorem demoClose_rejects_aliased_prefix (hCpi : VerifyCpiHandler) :
    let c := mkCloseChain (u64Data RECEIPT_MAGIC)
    let aliasMetas : List TxAccMeta :=
      [{ key := receiptKey, isWritable := true }, { key := receiptKey, isWritable := true }]
    let st := serializeTxWithCpi c aliasMetas [receiptKey] ByteArray.empty closePid hCpi
    demoCloseEntry ACC_MEM_LO st = .err Err.invalidAccountData st := by
  let c := mkCloseChain (u64Data RECEIPT_MAGIC)
  let aliasMetas : List TxAccMeta :=
    [{ key := receiptKey, isWritable := true }, { key := receiptKey, isWritable := true }]
  have hB : AgaveTxBounds c aliasMetas [receiptKey] ByteArray.empty :=
    TxBuilderAuto.agaveTxBounds_of_slot_sizes (by decide) (by decide) (fun m hm => by
      simp only [aliasMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      all_goals decide)
  have hv := serializeTxWithCpi_valid_input_of_bounds c aliasMetas [receiptKey] ByteArray.empty closePid hCpi hB
  have hAlias : StrictInput.Aliased 2 aliasMetas := by
    unfold StrictInput.Aliased
    decide
  unfold demoCloseEntry VerifiedCloseHandler.entryNoClock VerifiedCloseHandler.entry
  exact StrictInput.bind_error (parsePrefixStrict_reject_alias 2 Err.invalidAccountData hv hAlias (by decide))

end LeanSVM.Verify.VerifiedCpiHandlerTest
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.VerifiedCpiHandlerTest."
