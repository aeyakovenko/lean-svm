import LeanSVM.Verify.VerifiedCpiHandler

/-!
Live non-vacuity smoke tests for `VerifiedCpiHandler` (Layer 2):
1. `demoCallee` (`VerifiedHandler`) + `demoCaller` (`VerifiedCpiHandler2`):
   - Local no-CPI branch (`amt = 0`) on a real 3-account `LocalTxSetup` (`verify_local_prefix` + `protects_local`).
   - Generic `cpi_compose_handler` wiring `demoCaller` -> `demoCallee` through `ForwardedCpi`.
   - Concrete two-program `Exact` + `Outcome` witness (`pool: 100 -> 125`, `user: 50 -> 25`, `ext: 10 -> 35`).
   - Bidirectional `Contract` rejection witnesses (`Exact.outcome_iff`, caller insufficient balance,
     callee overflow atomic rollback, `Exact.of_guard`, `Exact.of_except`).
2. `demoClose` (`VerifiedCloseHandler`):
   - Positive close + rent refund witness on a real 2-account `LocalTxSetup` (`receipt` reaped to `none`,
     `dest` receives `500 + 2000 = 2500` lamports, pre-reap receipt magic cleared to `0`).
   - Rejection witnesses: missing signer (for arbitrary `VerifyCpiHandler`) and aliased prefix.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.VerifiedCpiHandlerTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.HandlerCpiForwarded
open LeanSVM.Verify.HandlerCpiWriteback LeanSVM.Verify.CpiInvokeAuto

/-! ### 1. Callee `VerifiedHandler` (`demoCallee`) & Caller `VerifiedCpiHandler2` (`demoCaller`) -/

def calleeAcctSpec : AccountSpec (Fin 1) where
  writable := true
  owner    := .program
  minSize  := 8

def demoCallee : VerifiedHandler (Fin 1) 8 (UInt64 × UInt64) UInt64 where
  target   := 0
  specs    := [(0, calleeAcctSpec)]
  read     := do
    let bal ← Query.word 0 0
    let delta ← Query.arg 0
    return (bal, delta)
  compute  := fun v _slot => Scalar.add v.1 v.2
  fields   := fun _ _ nextBal => Writes.put 0 nextBal Writes.nil
  event    := fun _ _ nextBal => ⟨11, nextBal, 0, 0, 0⟩

theorem demoCallee_bounded : demoCallee.toUpdate.Bounded :=
  demoCallee.bounded
    (fun p hp => by
      simp only [demoCallee, List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      decide)
    (fun x _ hSat _ => by
      have h0 : calleeAcctSpec.Sat x 0 := hSat (0, calleeAcctSpec) (by simp [demoCallee])
      exact ⟨h0.fits (by decide) (by decide), fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩)

theorem demoCallee_safe : demoCallee.toUpdate.Safe :=
  demoCallee.safe (specT := calleeAcctSpec) (by simp [demoCallee]) rfl rfl
    (fun _ _ _ _ _ _ _ _ _ f hf => by
      simp only [demoCallee, Writes.put, Writes.nil, List.mem_cons, List.not_mem_nil, or_false] at hf
      rw [hf]
      dsimp only
      decide)

def poolSpec : AccountSpec (Fin 3) where
  writable := true
  owner    := .program
  minSize  := 8

def userSpec : AccountSpec (Fin 3) where
  writable := true
  owner    := .program
  minSize  := 8

def extSpec : AccountSpec (Fin 3) where
  writable := true
  minSize  := 8

def demoCaller (cpiHook : UInt64 → Query.Cursor (Fin 3) → SolanaM Unit) :
    VerifiedCpiHandler2 (Fin 3) 8 (UInt64 × UInt64 × UInt64) (UInt64 × UInt64 × UInt64) where
  first    := 0
  second   := 1
  specs    := [(0, poolSpec), (1, userSpec), (2, extSpec)]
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

@[inline] def demoCallerEntry (cpiHook : UInt64 → Query.Cursor (Fin 3) → SolanaM Unit)
    (input : Ptr) : SolanaM Unit :=
  (demoCaller cpiHook).entry noClock Err.invalidAccountData input

theorem demoCaller_bounded (cpiHook : UInt64 → Query.Cursor (Fin 3) → SolanaM Unit) :
    (demoCaller cpiHook).toCpiUpdate2.Bounded :=
  (demoCaller cpiHook).bounded
    (fun p hp => by
      simp only [demoCaller, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · decide
      · decide
      · decide)
    (fun x _ hSat _ => by
      have h0 : poolSpec.Sat x 0 := hSat (0, poolSpec) (by simp [demoCaller])
      have h1 : userSpec.Sat x 1 := hSat (1, userSpec) (by simp [demoCaller])
      exact ⟨h0.fits (by decide) (by decide), fun _ _ =>
        ⟨h1.fits (by decide) (by decide), fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩⟩)

theorem demoCaller_safe (cpiHook : UInt64 → Query.Cursor (Fin 3) → SolanaM Unit) :
    (demoCaller cpiHook).toCpiUpdate2.Safe :=
  (demoCaller cpiHook).safe (spec₁ := poolSpec) (spec₂ := userSpec)
    (Or.inl (by simp [demoCaller]))
    (by simp [demoCaller]) rfl rfl (by simp [demoCaller]) rfl rfl
    (fun _ _ _ _ _ _ _ _ _ => ⟨fun f hf => by
      simp only [demoCaller, Writes.put, Writes.nil, List.mem_cons, List.not_mem_nil, or_false] at hf
      rw [hf]
      dsimp only
      decide,
    fun f hf => by
      simp only [demoCaller, Writes.put, Writes.nil, List.mem_cons, List.not_mem_nil, or_false] at hf
      rw [hf]
      dsimp only
      decide⟩)

/-- Generic `cpi_compose_handler` instantiation composing `demoCaller` -> `demoCallee`! -/
theorem demoCaller_cpi_compose (cpiHook : UInt64 → Query.Cursor (Fin 3) → SolanaM Unit)
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (S : StrictInput.Prefix 3 c ms sg ix pid) (sp : UInt64) (hLen : 3 ≤ ms.length)
    (route : Fin 1 → Fin 3 × UInt8 × UInt8)
    {child : Scope} {cx : Query.Inputs (Fin 1)} {pda : Pubkey → Pubkey → Prop}
    (hCxKey : ∀ j : Fin 1, cx.key j = routeKey hLen route j)
    (hCxAcct : ∀ j : Fin 1,
      cx.acct j = ((demoCaller cpiHook).localModel (Query.inputs c ms sg ix pid (prefixIndex 3 hLen)) 0).apply
        c.acctOrEmpty (routeKey hLen route j))
    (hChildRo : ChildRoUnforwarded c ms sg child route)
    (after_req : (demoCaller cpiHook).AfterReq S hLen 0 { S.slots.sPre with stackSp := sp }
      child (demoCallee.model cx 0) pda)
    (after_callee : ∀ v res fs₁ fs₂ cFs,
      (demoCaller cpiHook).eval (Query.inputs c ms sg ix pid (prefixIndex 3 hLen)) 0 = .ok (v, res, fs₁, fs₂) →
      demoCallee.eval cx 0 = .ok cFs →
      let aLoc := (demoCaller cpiHook).localModel (Query.inputs c ms sg ix pid (prefixIndex 3 hLen)) 0
      let mid := (demoCaller cpiHook).toCpiUpdate2.midState S.slots (prefixIndex 3 hLen)
        { S.slots.sPre with stackSp := sp } fs₁ fs₂
      (⟨pid, ms, sg⟩ : Scope).grants child pda →
      (demoCallee.model cx 0).Enabled pda child (aLoc.apply c.acctOrEmpty) →
      ∃ (post vSt uSt tSt cs tCal : SvmState) (call : CpiCallArgs) (prog : AccountView)
        (cpiIx : ByteSlice) (reserve : Nat) (ixLen : UInt64)
        (F : ForwardedCpi S hLen route aLoc mid vSt uSt tSt post cs tCal call prog cpiIx reserve ixLen),
        (demoCaller cpiHook).after v 0 res (Query.slotCursor S.slots (prefixIndex 3 hLen)) mid = .ok () post ∧
        CalleeHandlerSlots F demoCallee.target cFs) :
    ((demoCaller cpiHook).cpiModel (Query.inputs c ms sg ix pid (prefixIndex 3 hLen)) 0
      child (demoCallee.model cx 0)).Validates pda ⟨pid, ms, sg⟩ c
      (demoCallerEntry cpiHook ACC_MEM_LO { S.slots.sPre with stackSp := sp }) :=
  (demoCaller cpiHook).cpi_compose_handler demoCallee (demoCaller_safe cpiHook)
    (demoCaller_bounded cpiHook) demoCallee_safe S Err.invalidAccountData sp 0 0 hLen route
    (noClock_exec _) hCxKey hCxAcct hChildRo after_req after_callee

/-! ### 2. Concrete Non-Vacuity Witnesses for `demoCaller` (Local + CPI + Bidirectional Rejection) -/

private def callerPid : Pubkey := ⟨10, 0, 0, 0⟩
private def calleePid : Pubkey := ⟨20, 0, 0, 0⟩
private def poolKey : Pubkey := ⟨11, 0, 0, 0⟩
private def userKey : Pubkey := ⟨12, 0, 0, 0⟩
private def extKey : Pubkey := ⟨13, 0, 0, 0⟩

private def u64Data (v : UInt64) : ByteArray := ⟨(u64ToLeBytes v).toArray⟩

private theorem u64Data_size (v : UInt64) : (u64Data v).size = 8 := rfl

private theorem byteArrayReadU64_u64Data (v : UInt64) : byteArrayReadU64 (u64Data v) 0 = v := by
  have hPatch : u64Data v = patch (ByteArray.mk (Array.replicate 8 0)) 0 (u64ToLeBytes v) := by
    apply ByteArray.ext
    apply Array.ext
    · rfl
    · intro i hi1 hi2
      have hi : i < 8 := by simpa [u64Data, ByteArray.size, u64ToLeBytes] using hi1
      have hCases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals rfl
  rw [hPatch]
  exact Contract.byteArrayReadU64_patch_u64 (by decide)

private def mkCallerChain (poolBal userBal extBal : UInt64) : Chain where
  accts := fun k =>
    if k = poolKey then some { key := poolKey, owner := callerPid, lamports := 1000, data := u64Data poolBal }
    else if k = userKey then some { key := userKey, owner := callerPid, lamports := 1000, data := u64Data userBal }
    else if k = extKey then some { key := extKey, owner := calleePid, lamports := 1000, data := u64Data extBal }
    else none
  slot := 0
  keysConsistent := by
    intro k a h
    by_cases h1 : k = poolKey
    · subst h1
      simp only [↓reduceIte, Option.some.injEq] at h
      exact h ▸ rfl
    · by_cases h2 : k = userKey
      · subst h2
        simp only [h1, ↓reduceIte, Option.some.injEq] at h
        exact h ▸ rfl
      · by_cases h3 : k = extKey
        · subst h3
          simp only [h1, h2, ↓reduceIte, Option.some.injEq] at h
          exact h ▸ rfl
        · simp [h1, h2, h3] at h

private def callerMetas : List TxAccMeta :=
  [{ key := poolKey, isWritable := true },
   { key := userKey, isWritable := true },
   { key := extKey, isWritable := true }]

private def childScope : Scope :=
  { program := calleePid, metas := [{ key := extKey, isWritable := true }], signers := [] }

private theorem mkCallerSetup (poolBal userBal extBal amt : UInt64) :
    LocalTxSetup (mkCallerChain poolBal userBal extBal) callerMetas [] (u64Data amt) callerPid := by
  refine ⟨?_, by decide, ?_, by decide⟩
  · intro m hm
    simp only [callerMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · simp [mkCallerChain, Chain.acctOrEmpty, u64Data_size, MAX_PERMITTED_DATA_LENGTH]
    · have hNe : userKey ≠ poolKey := by decide
      simp [mkCallerChain, Chain.acctOrEmpty, hNe, u64Data_size, MAX_PERMITTED_DATA_LENGTH]
    · have hNe1 : extKey ≠ poolKey := by decide
      have hNe2 : extKey ≠ userKey := by decide
      simp [mkCallerChain, Chain.acctOrEmpty, hNe1, hNe2, u64Data_size, MAX_PERMITTED_DATA_LENGTH]
  · rw [u64Data_size]
    decide

private theorem callerSpecs_sat (poolBal userBal extBal amt : UInt64) :
    let x := Query.inputs (mkCallerChain poolBal userBal extBal) callerMetas [] (u64Data amt) callerPid
      (prefixIndex 3 (by decide))
    (∀ p ∈ [(0, poolSpec), (1, userSpec), (2, extSpec)], p.2.Sat x p.1) ∧
    (∀ p ∈ ([(0, 1), (0, 2), (1, 2)] : List (Fin 3 × Fin 3)), x.key p.1 ≠ x.key p.2) := by
  have hNe01 : userKey ≠ poolKey := by decide
  have hNe20 : extKey ≠ poolKey := by decide
  have hNe21 : extKey ≠ userKey := by decide
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · refine ⟨?_, (fun h => by cases h), ?_, ?_, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
      · intro _
        dsimp only [Query.inputs, prefixIndex, callerMetas]
        decide
      · simp [Query.inputs, prefixIndex, callerMetas, mkCallerChain, Chain.acctOrEmpty, poolSpec]
      · intro _
        simp [Query.inputs, prefixIndex, callerMetas, mkCallerChain, Chain.acctOrEmpty,
          u64Data_size, poolSpec]
    · refine ⟨?_, (fun h => by cases h), ?_, ?_, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
      · intro _
        dsimp only [Query.inputs, prefixIndex, callerMetas]
        decide
      · simp [Query.inputs, prefixIndex, callerMetas, mkCallerChain, Chain.acctOrEmpty, hNe01, userSpec]
      · intro _
        simp [Query.inputs, prefixIndex, callerMetas, mkCallerChain, Chain.acctOrEmpty, hNe01,
          u64Data_size, userSpec]
    · refine ⟨?_, (fun h => by cases h), trivial, ?_, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
      · intro _
        dsimp only [Query.inputs, prefixIndex, callerMetas]
        decide
      · intro _
        simp [Query.inputs, prefixIndex, callerMetas, mkCallerChain, Chain.acctOrEmpty, hNe20, hNe21,
          u64Data_size, extSpec]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · dsimp only [Query.inputs, prefixIndex, callerMetas]
      decide
    · dsimp only [Query.inputs, prefixIndex, callerMetas]
      decide
    · dsimp only [Query.inputs, prefixIndex, callerMetas]
      decide

private theorem demoCaller_eval_eq (cpiHook : UInt64 → Query.Cursor (Fin 3) → SolanaM Unit)
    (poolBal userBal extBal amt : UInt64)
    (hAdd : poolBal.toNat + amt.toNat < 2 ^ 64) (hSub : amt ≤ userBal) :
    (demoCaller cpiHook).eval
      (Query.inputs (mkCallerChain poolBal userBal extBal) callerMetas [] (u64Data amt) callerPid
        (prefixIndex 3 (by decide))) 0 =
      .ok ((poolBal, userBal, amt), (poolBal + amt, userBal - amt, amt),
        [(0, poolBal + amt)], [(0, userBal - amt)]) := by
  have hNe01 : userKey ≠ poolKey := by decide
  rw [VerifiedCpiHandler2.eval, Query.CpiUpdate2.eval_ok]
  refine ⟨?_, ?_, ?_, rfl, rfl⟩
  · rw [Query.inputs, u64Data_size]
    decide
  · rw [VerifiedCpiHandler2.toCpiUpdate2, guardedRead_eval_ok_iff]
    obtain ⟨hSat, hDist⟩ := callerSpecs_sat poolBal userBal extBal amt
    refine ⟨hSat, hDist, ?_⟩
    simp only [demoCaller, query_bind, query_pure, Query.word, Query.arg,
      Except.ok.injEq, exists_eq_left', Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · simpa [Query.inputs, prefixIndex, callerMetas, mkCallerChain, Chain.acctOrEmpty] using
        byteArrayReadU64_u64Data poolBal
    · simpa [Query.inputs, prefixIndex, callerMetas, mkCallerChain, Chain.acctOrEmpty, hNe01] using
        byteArrayReadU64_u64Data userBal
    · simpa [Query.inputs] using byteArrayReadU64_u64Data amt
  · simp only [demoCaller, VerifiedCpiHandler2.toCpiUpdate2, Bind.bind, Scalar.bind, Scalar.add,
      Scalar.sub, Pure.pure, Scalar.pure, Except.bind, hAdd, ↓reduceIte, hSub]

/-- **Non-Vacuity Witness 1 (Local Branch `amt = 0`)**: On a real 3-account `LocalTxSetup`,
    `demoCallerEntry` executes the no-CPI branch via `verify_local_prefix`, succeeds, commits
    `pool = 100`, `user = 50`, and leaves `ext` protected & untouched! -/
theorem demoCaller_local_nonvacuous_ok (cpiHook : UInt64 → Query.Cursor (Fin 3) → SolanaM Unit) :
    let c := mkCallerChain 100 50 10
    let next := executeChainTxn c callerPid (demoCallerEntry cpiHook) callerMetas [] (u64Data 0)
    (∃ post, demoCallerEntry cpiHook ACC_MEM_LO (serializeTx c callerMetas [] (u64Data 0) callerPid) =
      .ok () post) ∧
    next.accts extKey = c.accts extKey ∧
    Contract.Protects calleePid c next.accts := by
  let c := mkCallerChain 100 50 10
  let S := mkCallerSetup 100 50 10 0
  let P : StrictInput.Prefix 3 c callerMetas [] (u64Data 0) callerPid := StrictInput.Prefix.ofLocal 3 S
  have hEv := demoCaller_eval_eq cpiHook 100 50 10 0 (by decide) (by decide)
  have hVal : ((demoCaller cpiHook).localModel
      (Query.inputs c callerMetas [] (u64Data 0) callerPid (prefixIndex 3 (by decide))) 0).Validates
      (fun _ _ => False) ⟨callerPid, callerMetas, []⟩ c
      (demoCallerEntry cpiHook ACC_MEM_LO (serializeTx c callerMetas [] (u64Data 0) callerPid)) := by
    refine (demoCaller cpiHook).verify_local_prefix (demoCaller_safe cpiHook)
      (demoCaller_bounded cpiHook) P Err.invalidAccountData STACK_MEM_HI 0 (by decide)
      (noClock_exec _) fun v res fs₁ fs₂ hEq => ?_
    rw [hEv] at hEq
    cases hEq
    exact ⟨_, rfl, rfl⟩
  have hEn : ((demoCaller cpiHook).localModel
      (Query.inputs c callerMetas [] (u64Data 0) callerPid (prefixIndex 3 (by decide))) 0).Enabled
      (fun _ _ => False) ⟨callerPid, callerMetas, []⟩ c.acctOrEmpty :=
    ((demoCaller cpiHook).toCpiUpdate2.localModel_enabled (demoCaller_safe cpiHook)
      (prefixIndex 3 (by decide)) 0).mpr ⟨_, hEv⟩
  obtain ⟨post, hOk, _⟩ := hVal.success hEn
  have hOut := Contract.refines hVal
  refine ⟨⟨post, hOk⟩, ?_, ?_⟩
  · refine (demoCaller cpiHook).nonTarget_local_unchanged _ 0 hOut ?_ ?_ (fun r hr => by
        have hNe1 : extKey ≠ poolKey := by decide
        have hNe2 : extKey ≠ userKey := by decide
        simp [mkCallerChain, hNe1, hNe2] at hr
        subst hr
        decide)
    · dsimp only [Query.inputs, prefixIndex, callerMetas, demoCaller]
      decide
    · dsimp only [Query.inputs, prefixIndex, callerMetas, demoCaller]
      decide
  · exact (demoCaller cpiHook).protects_local _ 0 hOut (by decide) (fun k _ r hr => by
      by_cases h1 : k = poolKey
      · subst h1
        simp [mkCallerChain] at hr
        subst hr
        decide
      · by_cases h2 : k = userKey
        · subst h2
          simp [mkCallerChain, h1] at hr
          subst hr
          decide
        · by_cases h3 : k = extKey
          · subst h3
            simp [mkCallerChain, h1, h2] at hr
            subst hr
            decide
          · simp [mkCallerChain, h1, h2, h3] at hr)

/-- Helper building the callee `Query.Inputs (Fin 1)` for `extKey` after `demoCaller`'s local step. -/
private def mkCalleeInputs (c : Chain) (amt : UInt64) : Query.Inputs (Fin 1) where
  key _ := extKey
  acct _ := c.acctOrEmpty extKey
  writable _ := true
  signer _ := false
  ix := u64Data amt
  pid := calleePid

/-- **Non-Vacuity Witness 2 (Two-Program CPI Exactness + Bidirectional Rejections)**:
    - `pool = 100, user = 50, ext = 10, amt = 25`: succeeds (`ok = true`), commits `pool = 125`,
      `user = 25`, `ext = 35`!
    - `amt = 60 > 50` (caller underflow): `ok = false` and full rollback (`next = c.accts`) via `exact_cpi`!
    - `ext = 0xFFFFFFFFFFFFFFFF, amt = 1` (callee overflow): `ok = false` and atomic rollback! -/
theorem demoCaller_cpi_exact_and_rejections (cpiHook : UInt64 → Query.Cursor (Fin 3) → SolanaM Unit) :
    (let c := mkCallerChain 100 50 10
     let x := Query.inputs c callerMetas [] (u64Data 25) callerPid (prefixIndex 3 (by decide))
     let m := (demoCaller cpiHook).cpiModel x 0 childScope (demoCallee.model (mkCalleeInputs c 25) 0)
     ∀ ok next, m.Outcome (fun _ _ => False) ⟨callerPid, callerMetas, []⟩ c ok next →
       ok = true ∧
       (∃ a, next poolKey = some a ∧ byteArrayReadU64 a.data 0 = 125) ∧
       (∃ a, next userKey = some a ∧ byteArrayReadU64 a.data 0 = 25) ∧
       (∃ a, next extKey = some a ∧ byteArrayReadU64 a.data 0 = 35)) ∧
    (let c := mkCallerChain 100 50 10
     let x := Query.inputs c callerMetas [] (u64Data 60) callerPid (prefixIndex 3 (by decide))
     let m := (demoCaller cpiHook).cpiModel x 0 childScope (demoCallee.model (mkCalleeInputs c 60) 0)
     ∀ ok next, m.Outcome (fun _ _ => False) ⟨callerPid, callerMetas, []⟩ c ok next →
       ok = false ∧ next = c.accts) ∧
    (let c := mkCallerChain 100 50 0xFFFFFFFFFFFFFFFF
     let x := Query.inputs c callerMetas [] (u64Data 1) callerPid (prefixIndex 3 (by decide))
     let m := (demoCaller cpiHook).cpiModel x 0 childScope (demoCallee.model (mkCalleeInputs c 1) 0)
     ∀ ok next, m.Outcome (fun _ _ => False) ⟨callerPid, callerMetas, []⟩ c ok next →
       ok = false ∧ next = c.accts) := by
  have hNe01 : userKey ≠ poolKey := by decide
  have hNe20 : extKey ≠ poolKey := by decide
  have hNe21 : extKey ≠ userKey := by decide
  have hGrants : (⟨callerPid, callerMetas, []⟩ : Scope).grants childScope (fun _ _ => False) :=
    ⟨fun k hk => by
      simp only [childScope, metaIsWritable, List.any_cons, List.any_nil, Bool.or_false,
        Bool.and_true, beq_iff_eq] at hk
      subst hk
      decide,
     fun _ hm => by cases hm⟩
  have hCalleeEval (extBal amt : UInt64) (hNW : extBal.toNat + amt.toNat < 2 ^ 64) :
      demoCallee.eval (mkCalleeInputs (mkCallerChain 100 50 extBal) amt) 0 = .ok [(0, extBal + amt)] := by
    rw [VerifiedHandler.eval, Query.Update.eval_ok]
    refine ⟨?_, (extBal, amt), ?_, extBal + amt, ?_, rfl⟩
    · rw [mkCalleeInputs, u64Data_size]
      decide
    · rw [VerifiedHandler.toUpdate, guardedRead_eval_ok_iff]
      refine ⟨fun p hp => ?_, (fun _ hp => by cases hp), ?_⟩
      · simp only [demoCallee, List.mem_cons, List.not_mem_nil, or_false] at hp
        subst hp
        refine ⟨(fun _ => rfl), (fun h => by cases h), ?_, ?_, (fun _ _ h => by cases h),
          (fun _ _ h => by cases h)⟩
        · simp [mkCalleeInputs, mkCallerChain, Chain.acctOrEmpty, hNe20, hNe21, calleeAcctSpec]
        · intro _
          simp [mkCalleeInputs, mkCallerChain, Chain.acctOrEmpty, hNe20, hNe21,
            u64Data_size, calleeAcctSpec]
      · simp only [demoCallee, query_bind, query_pure, Query.word, Query.arg,
          Except.ok.injEq, exists_eq_left', Prod.mk.injEq]
        refine ⟨?_, ?_⟩
        · simpa [mkCalleeInputs, mkCallerChain, Chain.acctOrEmpty, hNe20, hNe21] using
            byteArrayReadU64_u64Data extBal
        · simpa [mkCalleeInputs] using byteArrayReadU64_u64Data amt
    · simp only [demoCallee, VerifiedHandler.toUpdate, Scalar.add, hNW, ↓reduceIte]
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    intro ok next hOut
    let c := mkCallerChain 100 50 10
    let x := Query.inputs c callerMetas [] (u64Data 25) callerPid (prefixIndex 3 (by decide))
    have hEv := demoCaller_eval_eq cpiHook 100 50 10 25 (by decide) (by decide)
    have hCEv := hCalleeEval 10 25 (by decide)
    have hLocEn : ((demoCaller cpiHook).localModel x 0).Enabled (fun _ _ => False)
        ⟨callerPid, callerMetas, []⟩ c.acctOrEmpty :=
      ((demoCaller cpiHook).toCpiUpdate2.localModel_enabled (demoCaller_safe cpiHook)
        (prefixIndex 3 (by decide)) 0).mpr ⟨_, hEv⟩
    have hLocExt : ((demoCaller cpiHook).localModel x 0).apply c.acctOrEmpty extKey = c.acctOrEmpty extKey := by
      unfold VerifiedCpiHandler2.localModel Query.CpiUpdate2.localModel
      rw [show (demoCaller cpiHook).toCpiUpdate2.eval x 0 = _ from hEv]
      change (Contract.words userKey _).apply ((Contract.words poolKey _).apply c.acctOrEmpty) extKey = _
      rw [words_apply_other userKey extKey _ _ hNe21, words_apply_other poolKey extKey _ _ hNe20]
    have hCalEn : (demoCallee.model (mkCalleeInputs c 25) 0).Enabled (fun _ _ => False) childScope
        (((demoCaller cpiHook).localModel x 0).apply c.acctOrEmpty) := by
      simp only [VerifiedHandler.model, Query.Update.model, VerifiedHandler.eval] at hCEv ⊢
      rw [hCEv]
      refine Contract.words_enabled (by decide) ?_ ?_
      · dsimp only [mkCalleeInputs]
        rw [hLocExt]
        simp [c, mkCallerChain, Chain.acctOrEmpty, hNe20, hNe21, childScope]
      · intro f hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        dsimp only [mkCalleeInputs]
        rw [hf, hLocExt]
        simp [c, mkCallerChain, Chain.acctOrEmpty, hNe20, hNe21, u64Data_size]
    have hOk : ok = true := hOut.1.mpr ⟨hLocEn, hGrants, hCalEn⟩
    have hModelEq : (demoCaller cpiHook).cpiModel x 0 childScope (demoCallee.model (mkCalleeInputs c 25) 0) =
        .seq (.seq (.words poolKey [(0, 125)]) (.words userKey [(0, 25)]))
          (.invoke childScope (.words extKey [(0, 35)])) := by
      unfold VerifiedCpiHandler2.cpiModel VerifiedCpiHandler2.localModel Query.CpiUpdate2.localModel
        VerifiedHandler.model Query.Update.model
      rw [show (demoCaller cpiHook).toCpiUpdate2.eval x 0 = _ from hEv,
        show demoCallee.toUpdate.eval (mkCalleeInputs c 25) 0 = _ from hCEv]
      rfl
    have hNext : next = (Contract.seq (.seq (.words poolKey [(0, 125)]) (.words userKey [(0, 25)]))
        (.invoke childScope (.words extKey [(0, 35)]))).commit ⟨callerPid, callerMetas, []⟩ c := by
      rw [← hModelEq]
      simpa [hOk] using hOut.2
    refine ⟨hOk, ?_, ?_, ?_⟩
    · have hPool := congrFun hNext poolKey
      have hWr : metaIsWritable callerMetas poolKey = true := by decide
      have hAcct : c.acctOrEmpty poolKey =
          { key := poolKey, owner := callerPid, lamports := 1000, data := u64Data 100 } := by
        simp [c, mkCallerChain, Chain.acctOrEmpty]
      simp only [Contract.commit, Contract.apply, hWr, ↓reduceIte,
        words_apply_other extKey poolKey _ _ hNe20.symm, words_apply_other userKey poolKey _ _ hNe01.symm,
        words_apply_one, hAcct] at hPool
      exact ⟨_, hPool, Contract.byteArrayReadU64_patch_u64 (by decide)⟩
    · have hUser := congrFun hNext userKey
      have hWr : metaIsWritable callerMetas userKey = true := by decide
      have hAcct : c.acctOrEmpty userKey =
          { key := userKey, owner := callerPid, lamports := 1000, data := u64Data 50 } := by
        simp [c, mkCallerChain, Chain.acctOrEmpty, hNe01]
      simp only [Contract.commit, Contract.apply, hWr, ↓reduceIte,
        words_apply_other extKey userKey _ _ hNe21.symm, words_apply_one,
        words_apply_other poolKey userKey _ _ hNe01, hAcct] at hUser
      exact ⟨_, hUser, Contract.byteArrayReadU64_patch_u64 (by decide)⟩
    · have hExt := congrFun hNext extKey
      have hWr : metaIsWritable callerMetas extKey = true := by decide
      have hAcct : c.acctOrEmpty extKey =
          { key := extKey, owner := calleePid, lamports := 1000, data := u64Data 10 } := by
        simp [c, mkCallerChain, Chain.acctOrEmpty, hNe20, hNe21]
      simp only [Contract.commit, Contract.apply, hWr, ↓reduceIte,
        words_apply_one, words_apply_other userKey extKey _ _ hNe21,
        words_apply_other poolKey extKey _ _ hNe20, hAcct] at hExt
      exact ⟨_, hExt, Contract.byteArrayReadU64_patch_u64 (by decide)⟩
  · dsimp only
    intro ok next hOut
    have hEx := (demoCaller cpiHook).exact_cpi (demoCaller_safe cpiHook) (prefixIndex 3 (by decide)) 0
      (pda := fun _ _ => False) (child := childScope)
      (body := demoCallee.model (mkCalleeInputs (mkCallerChain 100 50 10) 60) 0)
      (Q := (demoCallee.model (mkCalleeInputs (mkCallerChain 100 50 10) 60) 0).Enabled
        (fun _ _ => False) childScope
        (((demoCaller cpiHook).localModel
          (Query.inputs (mkCallerChain 100 50 10) callerMetas [] (u64Data 60) callerPid
            (prefixIndex 3 (by decide))) 0).apply (mkCallerChain 100 50 10).acctOrEmpty))
      (fun _ => Iff.rfl)
    obtain ⟨_, hErr, hRoll, _⟩ := hEx.outcome_iff hOut
    have hNotOk : ¬ (((demoCaller cpiHook).eval
        (Query.inputs (mkCallerChain 100 50 10) callerMetas [] (u64Data 60) callerPid
          (prefixIndex 3 (by decide))) 0).isOk = true ∧
        (⟨callerPid, callerMetas, []⟩ : Scope).grants childScope (fun _ _ => False) ∧
        (demoCallee.model (mkCalleeInputs (mkCallerChain 100 50 10) 60) 0).Enabled
          (fun _ _ => False) childScope
          (((demoCaller cpiHook).localModel
            (Query.inputs (mkCallerChain 100 50 10) callerMetas [] (u64Data 60) callerPid
              (prefixIndex 3 (by decide))) 0).apply (mkCallerChain 100 50 10).acctOrEmpty)) := by
      intro ⟨hEvOk, _, _⟩
      cases hE : (demoCaller cpiHook).eval
          (Query.inputs (mkCallerChain 100 50 10) callerMetas [] (u64Data 60) callerPid
            (prefixIndex 3 (by decide))) 0 with
      | error _ => simp [hE, Except.isOk, Except.toBool] at hEvOk
      | ok r =>
        rw [VerifiedCpiHandler2.eval, Query.CpiUpdate2.eval_ok] at hE
        obtain ⟨_, hFull, hComp, _, _⟩ := hE
        rw [VerifiedCpiHandler2.toCpiUpdate2, guardedRead_eval_ok_iff] at hFull
        have hRead := hFull.2.2
        simp only [demoCaller, query_bind, query_pure, Query.word, Query.arg,
          Except.ok.injEq, exists_eq_left'] at hRead
        have hU : r.1.2.1 = 50 := by
          have := congrArg (fun t : UInt64 × UInt64 × UInt64 => t.2.1) hRead
          simpa [Query.inputs, prefixIndex, callerMetas, mkCallerChain, Chain.acctOrEmpty, hNe01,
            byteArrayReadU64_u64Data] using this.symm
        have hA : r.1.2.2 = 60 := by
          have := congrArg (fun t : UInt64 × UInt64 × UInt64 => t.2.2) hRead
          simpa [Query.inputs, byteArrayReadU64_u64Data] using this.symm
        simp only [demoCaller, VerifiedCpiHandler2.toCpiUpdate2, hU, hA, Bind.bind, Scalar.bind,
          Scalar.add, Scalar.sub, Pure.pure, Scalar.pure, Except.bind] at hComp
        split at hComp
        · simp at hComp
        · cases hComp
    exact ⟨hErr.mpr hNotOk, hRoll hNotOk⟩
  · dsimp only
    intro ok next hOut
    have hDis : ¬ ((demoCaller cpiHook).cpiModel
        (Query.inputs (mkCallerChain 100 50 0xFFFFFFFFFFFFFFFF) callerMetas [] (u64Data 1) callerPid
          (prefixIndex 3 (by decide))) 0 childScope
        (demoCallee.model (mkCalleeInputs (mkCallerChain 100 50 0xFFFFFFFFFFFFFFFF) 1) 0)).Enabled
        (fun _ _ => False) ⟨callerPid, callerMetas, []⟩ (mkCallerChain 100 50 0xFFFFFFFFFFFFFFFF).acctOrEmpty := by
      intro ⟨_, _, hCalEn⟩
      simp only [VerifiedHandler.model, Query.Update.model] at hCalEn
      cases hCE : demoCallee.toUpdate.eval (mkCalleeInputs (mkCallerChain 100 50 0xFFFFFFFFFFFFFFFF) 1) 0 with
      | error _ =>
        rw [hCE] at hCalEn
        exact Bool.noConfusion hCalEn
      | ok fs =>
        rw [Query.Update.eval_ok] at hCE
        obtain ⟨_, a, hFull, b, hComp, _⟩ := hCE
        rw [VerifiedHandler.toUpdate, guardedRead_eval_ok_iff] at hFull
        have hRead := hFull.2.2
        simp only [demoCallee, query_bind, query_pure, Query.word, Query.arg,
          Except.ok.injEq, exists_eq_left'] at hRead
        subst hRead
        have hBal : byteArrayReadU64 ((mkCalleeInputs (mkCallerChain 100 50 0xFFFFFFFFFFFFFFFF) 1).acct 0).data 0 =
            0xFFFFFFFFFFFFFFFF := by
          simpa [mkCalleeInputs, mkCallerChain, Chain.acctOrEmpty, hNe20, hNe21] using
            byteArrayReadU64_u64Data 0xFFFFFFFFFFFFFFFF
        have hAmt : byteArrayReadU64 (mkCalleeInputs (mkCallerChain 100 50 0xFFFFFFFFFFFFFFFF) 1).ix 0 = 1 := by
          simpa [mkCalleeInputs] using byteArrayReadU64_u64Data 1
        dsimp only [demoCallee, VerifiedHandler.toUpdate, Scalar.add] at hComp
        simp only [show UInt64.toNat 0 = 0 from rfl, hBal, hAmt] at hComp
        have hOvf : ¬ ((0xFFFFFFFFFFFFFFFF : UInt64).toNat + (1 : UInt64).toNat < 2 ^ 64) := by decide
        rw [ite_eq_right hOvf] at hComp
        cases hComp
    have hOkF : ok = false := by
      cases ok
      · rfl
      · exact False.elim (hDis (hOut.1.mp rfl))
    exact ⟨hOkF, by simpa [hOkF] using hOut.2⟩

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
      · decide
      · decide)
    (fun _ _ _ _ => trivial)

theorem demoClose_safe : demoClose.toClose.Safe :=
  demoClose.safe (specT := receiptSpec) (specD := destSpec) (Or.inl (by simp [demoClose]))
    (by simp [demoClose]) rfl rfl (by simp [demoClose]) rfl
    (fun _ _ _ _ _ _ _ _ _ f hf => by
      simp only [demoClose, Writes.put, Writes.nil, List.mem_cons, List.not_mem_nil, or_false] at hf
      rw [hf]
      dsimp only
      decide)

private def receiptKey : Pubkey := ⟨41, 0, 0, 0⟩
private def destKey : Pubkey := ⟨42, 0, 0, 0⟩
private def closePid : Pubkey := ⟨40, 0, 0, 0⟩

private def mkCloseChain (receiptData : ByteArray) : Chain where
  accts := fun k =>
    if k = receiptKey then some { key := receiptKey, owner := closePid, lamports := 2000, data := receiptData }
    else if k = destKey then some { key := destKey, owner := systemProgId, lamports := 500, data := ByteArray.empty }
    else none
  slot := 0
  keysConsistent := by
    intro k a h
    by_cases h1 : k = receiptKey
    · subst h1
      simp only [↓reduceIte, Option.some.injEq] at h
      exact h ▸ rfl
    · by_cases h2 : k = destKey
      · subst h2
        simp only [h1, ↓reduceIte, Option.some.injEq] at h
        exact h ▸ rfl
      · simp [h1, h2] at h

private def closeMetas : List TxAccMeta :=
  [{ key := receiptKey, isWritable := true }, { key := destKey, isWritable := true }]

private theorem mkCloseSetup (receiptData : ByteArray) (hSz : receiptData.size ≤ MAX_PERMITTED_DATA_LENGTH)
    (sg : List Pubkey) :
    LocalTxSetup (mkCloseChain receiptData) closeMetas sg ByteArray.empty closePid := by
  refine ⟨?_, by decide, by decide, by decide⟩
  intro m hm
  simp only [closeMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · simpa [mkCloseChain, Chain.acctOrEmpty] using hSz
  · have hNe : destKey ≠ receiptKey := by decide
    simp [mkCloseChain, Chain.acctOrEmpty, hNe]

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
  have hVer := demoClose.verify_prefix_noClock demoClose_safe demoClose_bounded P Err.invalidAccountData
    STACK_MEM_HI (by decide)
  have hVal : (demoClose.model x 0).Validates (fun _ _ => False) ⟨closePid, closeMetas, [destKey]⟩ c
      (demoCloseEntry ACC_MEM_LO (serializeTx c closeMetas [destKey] ByteArray.empty closePid)) := hVer.valid
  have hNe : destKey ≠ receiptKey := by decide
  have hEval : demoClose.eval x 0 = .ok [(0, 0)] := by
    rw [VerifiedCloseHandler.eval, Query.Close.eval_ok]
    refine ⟨by decide, ?_, (), ?_, (), rfl, rfl⟩
    · simp [x, Query.inputs, prefixIndex, closeMetas, c, mkCloseChain, Chain.acctOrEmpty, hNe,
        demoClose, VerifiedCloseHandler.toClose]
    · rw [VerifiedCloseHandler.toClose, guardedRead_eval_ok_iff]
      refine ⟨fun p hp => ?_, fun p hp => ?_, rfl⟩
      · simp only [demoClose, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · refine ⟨(fun _ => by decide), (fun h => by cases h), ?_, ?_, ?_, (fun _ _ h => by cases h)⟩
          · simp [x, Query.inputs, prefixIndex, closeMetas, c, mkCloseChain, Chain.acctOrEmpty, receiptSpec]
          · intro _
            simp [x, Query.inputs, prefixIndex, closeMetas, c, mkCloseChain, Chain.acctOrEmpty,
              u64Data_size, receiptSpec]
          · intro off exp hEq
            cases hEq
            simpa [x, Query.inputs, prefixIndex, closeMetas, c, mkCloseChain, Chain.acctOrEmpty] using
              byteArrayReadU64_u64Data RECEIPT_MAGIC
        · refine ⟨(fun _ => by decide), (fun _ => by decide), trivial, (fun h => absurd h (by decide)),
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
    simp [x, Query.inputs, prefixIndex, closeMetas, c, mkCloseChain, Chain.acctOrEmpty, hNe, demoClose]
  obtain ⟨_, hReap, hDest, _, hData⟩ :=
    demoClose.outcome_reclaimed demoClose_safe (prefixIndex 2 (by decide)) 0 hEval hLive hOut
  refine ⟨⟨post, hOk⟩, hReap, ?_, ?_⟩
  · simpa [x, Query.inputs, prefixIndex, closeMetas, c, mkCloseChain, Chain.acctOrEmpty, hNe, demoClose] using hDest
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
  have hDest := hPost.2.1 (1, destSpec) (by simp [demoClose])
  have hSg : decide (destKey ∈ ([] : List Pubkey)) = true := hDest.signer rfl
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
      · decide
      · decide)
  have hv := serializeTxWithCpi_valid_input_of_bounds c aliasMetas [receiptKey] ByteArray.empty closePid hCpi hB
  have hAlias : StrictInput.Aliased 2 aliasMetas := by
    unfold StrictInput.Aliased
    decide
  unfold demoCloseEntry VerifiedCloseHandler.entryNoClock VerifiedCloseHandler.entry
  exact StrictInput.bind_error (parsePrefixStrict_reject_alias 2 Err.invalidAccountData hv hAlias (by decide))

end LeanSVM.Verify.VerifiedCpiHandlerTest
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.VerifiedCpiHandlerTest."
