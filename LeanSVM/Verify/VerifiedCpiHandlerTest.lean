import LeanSVM.Verify.VerifiedCpiHandler
import LeanSVM.Verify.OpContractAuto

/-!
Live non-vacuity smoke tests for `VerifiedCpiHandler` (Layer 2):
1. `demoCallee` (`VerifiedHandler`) + `demoCaller` (`VerifiedCpiHandler2`) wired via real
   `sol_invoke_signed_c` (`invokeUnsigned`) and `calleeLinkedProgramCpiHandler`:
   - Local no-CPI branch (`amt = 0`) on a real 4-account `LocalTxSetup` (`verify_local_prefix` +
     `protects_local`), committing `pool = 100`, `user = 50`, leaving `ext` untouched.
   - Real two-program linked-CPI composition (`demoCaller_linked_validates`) executing `demoCpiHook`
     -> `sol_invoke_signed_c` -> `demoCalleeEntry` using `demoCallee_bounded`, `demoCallee_safe`,
     `CalleeTxView.of_marshal`, and `invokeUnsigned_infosFirst_forward`.
   - Concrete real linked-CPI execution (`demoCaller_linked_cpi_ok`: `amt = 25`, `pool: 100 -> 125`,
     `user: 50 -> 25`, `ext: 10 -> 35`) deriving `Outcome` via `outcome_of_validates`.
   - Concrete real rejection & atomic rollback (`demoCaller_linked_cpi_reject`: post-local-write
     callee overflow `ext = 0xFFFFFFFFFFFFFFFF` + caller underflow `amt = 60`), plus `Exact.of_guard`
     / `Exact.of_except`.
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
open LeanSVM.Verify.CpiCommitAuto LeanSVM.Verify.CpiSlotEffect LeanSVM.Verify.CpiCallerTransport
open LeanSVM.Verify.CpiCallerFrame LeanSVM.Verify.WireAuto.CpiBufAuto
open LeanSVM.Verify.AgaveAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.OpContractAuto
open LeanSVM.Verify.LinkedCpiAuto
open LeanSVM.AccountView (dataPtr)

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

/-! ### 2. Concrete 4-Account Linked-CPI Setup, Evaluators & Local Witness -/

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

private def extRoute : Fin 1 → Fin 4 × UInt8 × UInt8 := fun _ => (⟨2, by decide⟩, 1, 0)

private def linkedCalleeHandler : VerifyCpiHandler :=
  calleeLinkedProgramCpiHandler calleePid demoCalleeEntry defaultCpiHandler

private def linkedCallerState (poolBal userBal extBal amt : UInt64) : SvmState :=
  { serializeTxWithCpi (mkCallerChain poolBal userBal extBal) callerMetas [] (u64Data amt)
      callerPid linkedCalleeHandler with
    linkedCalleeProgs := [pubkeyToBytes calleePid] }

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
      · exact {
          writable := (fun _ => by dsimp only [Query.inputs, prefixIndex, callerMetas]
                                   decide)
          signer := (fun h => by cases h)
          owner := (by simp [Query.inputs, prefixIndex, callerMetas, hP, progU64Spec])
          minSize := (fun _ => by simp [Query.inputs, prefixIndex, callerMetas, hP, u64Data_size, progU64Spec])
          magic := (fun _ _ h => by cases h), tag := (fun _ _ h => by cases h)
          lamports := (fun _ => by simp [Query.inputs, prefixIndex, callerMetas, hP]) }
      · exact {
          writable := (fun _ => by dsimp only [Query.inputs, prefixIndex, callerMetas]
                                   decide)
          signer := (fun h => by cases h)
          owner := (by simp [Query.inputs, prefixIndex, callerMetas, hU, progU64Spec])
          minSize := (fun _ => by simp [Query.inputs, prefixIndex, callerMetas, hU, u64Data_size, progU64Spec])
          magic := (fun _ _ h => by cases h), tag := (fun _ _ h => by cases h)
          lamports := (fun _ => by simp [Query.inputs, prefixIndex, callerMetas, hU]) }
      · exact {
          writable := (fun _ => by dsimp only [Query.inputs, prefixIndex, callerMetas]
                                   decide)
          signer := (fun h => by cases h), owner := trivial
          minSize := (fun _ => by simp [Query.inputs, prefixIndex, callerMetas, hE, u64Data_size, extSpec])
          magic := (fun _ _ h => by cases h), tag := (fun _ _ h => by cases h), lamports := (fun h => nomatch h) }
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
      exact {
          writable := (fun _ => rfl), signer := (fun h => by cases h)
          owner := (by simp [mkCalleeInputs, hE, progU64Spec])
          minSize := (fun _ => by simp [mkCalleeInputs, hE, u64Data_size, progU64Spec])
          magic := (fun _ _ h => by cases h), tag := (fun _ _ h => by cases h)
          lamports := (fun _ => by simp [mkCalleeInputs, hE]) }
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
  let P : StrictInput.Prefix 4 c callerMetas [] (u64Data 0) callerPid :=
    StrictInput.Prefix.ofLocal 4 (mkCallerSetup 100 50 10 0)
  have hEv : (demoCaller cpiHook).eval
      (Query.inputs c callerMetas [] (u64Data 0) callerPid (prefixIndex 4 (by decide))) 0 =
      .ok ((100, 50, 0), (100, 50, 0), [(0, 100)], [(0, 50)]) := by
    simpa [c] using demoCaller_eval_eq cpiHook 100 50 10 0
  have hVal : ((demoCaller cpiHook).localModel
      (Query.inputs c callerMetas [] (u64Data 0) callerPid (prefixIndex 4 (by decide))) 0).Validates
      (fun _ _ => False) ⟨callerPid, callerMetas, []⟩ c
      (demoCallerEntry cpiHook ACC_MEM_LO (serializeTx c callerMetas [] (u64Data 0) callerPid)) :=
    (demoCaller cpiHook).verify_local_prefix (demoCaller_safe cpiHook) (demoCaller_bounded cpiHook)
      P rfl Err.invalidAccountData 0 (by decide) (noClock_exec _) fun _ _ _ _ hEq => by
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
  · exact (demoCaller cpiHook).protects_local _ 0 hOut (by decide) (fun k _ => acctFromList_live hLiveAll k)

/-! ### 3. Real Two-Program Linked-CPI Execution (`demoCaller` -> `sol_invoke_signed_c` -> `demoCallee`) -/

private theorem writeU64_dirty_step {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) {s : SvmState}
    {dirty : List (Fin ms.length)} {i : Fin ms.length} (hi : i ∈ dirty)
    (hSz : 8 ≤ (S.slots.acct i).data.size) (hBase : MemStackOr S.slots.sPre s (dirtyData S.slots dirty))
    (v : UInt64) :
    MemStackOr S.slots.sPre (s.writeU64 (S.slots.dataPtr i.val + 0) v) (dirtyData S.slots dirty) := by
  have hInfo := S.slots.slot_info (S.nonDup i)
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hDp : (S.slots.dataPtr i.val).toNat = (S.slots.slotPtr i.val).toNat + 88 := u64_add_toNat_noWrap (by omega)
  have h0 : (S.slots.dataPtr i.val + 0).toNat = (S.slots.dataPtr i.val).toNat := by simp
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hInc : 0 ≤ ABI.maxPermittedDataIncrease.toNat := Nat.zero_le _
  intro x hx
  exact (mem_writeU64_outside_span s _ x v (by omega) fun hIn =>
    hx (.inr ⟨i, List.mem_map_of_mem hi, S.nonDup i, by
      unfold inSpan at hIn
      exact ⟨by omega, by omega⟩⟩)).trans (hBase x hx)

private theorem mid_props (poolBal userBal extBal amt v1 v2 : UInt64) {st : SvmState}
    (S : LocalTxSetup (mkCallerChain poolBal userBal extBal) callerMetas [] (u64Data amt) callerPid)
    (hMem : st.mem = S.slots.sPre.mem) (hPriv : st.callerSlotPrivileges = S.slots.sPre.callerSlotPrivileges)
    (hOrig : st.callerSlotOrigDataLens = S.slots.sPre.callerSlotOrigDataLens) :
    let mid := (demoCaller demoCpiHook).toCpiUpdate2.midState S.slots (prefixIndex 4 (by decide))
      st [(0, v1)] [(0, v2)]
    (∀ i : Fin 4, HdrEq S.slots.sPre mid (S.slots.slotPtr i.val)) ∧
    CallerSlotConsistent mid (S.slots.slotPtr 2) true ∧
    SplTokenSpecs.accCallerWritable mid (S.slots.slotPtr 2) = true ∧
    AccMemUnchanged S.slots.sPre mid (S.slots.dataPtr 2) 8 ∧
    AccMemUnchanged S.slots.sPre mid (TxBuilderAuto.ixSlice S.slots).ptr 8 := by
  let mid := (demoCaller demoCpiHook).toCpiUpdate2.midState S.slots (prefixIndex 4 (by decide))
    st [(0, v1)] [(0, v2)]
  obtain ⟨hP, hU, hE, _⟩ := callerAcct_eq poolBal userBal extBal
  have hSz0 : (S.slots.acct ⟨0, by decide⟩).data.size = 8 := by
    change ((mkCallerChain poolBal userBal extBal).acctOrEmpty poolKey).data.size = 8
    rw [hP, u64Data_size]
  have hSz1 : (S.slots.acct ⟨1, by decide⟩).data.size = 8 := by
    change ((mkCallerChain poolBal userBal extBal).acctOrEmpty userKey).data.size = 8
    rw [hU, u64Data_size]
  have hSz2 : (S.slots.acct ⟨2, by decide⟩).data.size = 8 := by
    change ((mkCallerChain poolBal userBal extBal).acctOrEmpty extKey).data.size = 8
    rw [hE, u64Data_size]
  have hFr : MemStackOr S.slots.sPre mid (dirtyData S.slots [⟨0, by decide⟩, ⟨1, by decide⟩]) := by
    have h1 : 8 ≤ (S.slots.acct ⟨0, by decide⟩).data.size := hSz0 ▸ Nat.le_refl 8
    have h2 : 8 ≤ (S.slots.acct ⟨1, by decide⟩).data.size := hSz1 ▸ Nat.le_refl 8
    exact writeU64_dirty_step S (by simp) h2
      (writeU64_dirty_step S (by simp) h1 (fun x _ => congrFun hMem x) v1) v2
  have hStk : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have h88u : (88 : UInt64).toNat = 88 := rfl
  have hInc : 0 ≤ ABI.maxPermittedDataIncrease.toNat := Nat.zero_le _
  refine ⟨fun i => ?_, ?_, ?_, ?_, ?_⟩
  · have hInfo := S.slots.slot_info (S.nonDup i)
    exact HdrEq.of_unchanged ⟨Nat.le_trans hStk hInfo.1, by omega⟩
      (S.slots.hdr_unchanged_of_inDirtyDataSlots hFr (S.nonDup i))
  · have hNx : (S.slots.acct ⟨2, by decide⟩).executable = false := by
      change ((mkCallerChain poolBal userBal extBal).acctOrEmpty extKey).executable = false
      rw [hE]
    exact (callerSlotCert_of_serialized S.slots (S.nonDup ⟨2, by decide⟩) (by simp [hNx])).of_memStackOr
      (s' := mid) hOrig hFr (fun _ hDirty => not_callerHeaderByte_of_inDirtyDataSlots S.slots hDirty)
  · have hB := (callerSlotCert_of_serialized (m := false) S.slots (S.nonDup ⟨2, by decide⟩) rfl).writableByte
    have hWrEq : SplTokenSpecs.accCallerWritable mid (S.slots.slotPtr 2) =
        SplTokenSpecs.accCallerWritable S.slots.sPre (S.slots.slotPtr 2) :=
      accCallerWritable_of_memStackOr (s' := mid) hPriv hFr
        (Nat.le_trans hStk (CallerHeaderByte.input_le S.slots.validInput hB))
        (fun hDirty => not_callerHeaderByte_of_inDirtyDataSlots S.slots hDirty hB)
    rw [hWrEq]
    exact S.accCallerWritable (i := ⟨2, by decide⟩) (by
      change metaIsWritable callerMetas extKey = true
      decide)
  · intro x hx
    have hInfo2 := S.slots.slot_info (S.nonDup ⟨2, by decide⟩)
    have hLo2 := hInfo2.1
    have hHi2 := hInfo2.2.1
    dsimp only at hLo2 hHi2
    have hDp2 : (S.slots.dataPtr 2).toNat = (S.slots.slotPtr 2).toNat + 88 := u64_add_toNat_noWrap (by omega)
    refine (hFr x fun bad => bad.elim (fun hLow => by
      unfold inSpan at hx
      omega) fun ⟨j, hj, _, hInJ⟩ => ?_).symm
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hj
    have hJC : j = ⟨0, by decide⟩ ∨ j = ⟨1, by decide⟩ := hj.imp Fin.ext Fin.ext
    have hNe : j ≠ ⟨2, by decide⟩ := hJC.elim (fun h => by
      subst h
      decide) (fun h => by
      subst h
      decide)
    have hSzJ : (S.slots.acct j).data.size = 8 := hJC.elim (fun h => h ▸ hSz0) (fun h => h ▸ hSz1)
    have hW : (UInt64.ofNat (8 + ABI.maxPermittedDataIncrease.toNat)).toNat =
        8 + ABI.maxPermittedDataIncrease.toNat := by decide
    have hDisj := S.dataDisjoint hNe (oi := 0) (wi := UInt64.ofNat (8 + ABI.maxPermittedDataIncrease.toNat))
      (oj := 0) (wj := 8) (by
        rw [hSzJ, hW]
        exact Nat.le_refl _) (by
        rw [hSz2]
        decide)
    have hIn1 : inSpan (S.slots.dataPtr j.val + 0) (UInt64.ofNat (8 + ABI.maxPermittedDataIncrease.toNat)) x := by
      unfold inSpan
      rw [u64_add_0, hW]
      exact ⟨hInJ.1, hSzJ ▸ hInJ.2⟩
    have hIn2' : inSpan (S.slots.dataPtr 2 + 0) 8 x := by simpa [u64_add_0] using hx
    exact not_inSpan_of_spansDisjoint hDisj hIn2' hIn1
  · intro x hx
    have hB : ACC_MEM_LO.toNat + 8 + totalAccsBytes S.slots.specs + 8 + (u64Data amt).size + 32 < 2 ^ 64 := S.bounds.2.2
    have hAfter : (afterAccsPtr ACC_MEM_LO S.slots.specs).toNat = ACC_MEM_LO.toNat + 8 + totalAccsBytes S.slots.specs :=
      S.slots.validInput.accPtr_toNat (Nat.le_refl S.slots.specs.length)
    have hIxPtr : (TxBuilderAuto.ixSlice S.slots).ptr.toNat =
        ACC_MEM_LO.toNat + 8 + totalAccsBytes S.slots.specs + 8 := by
      change (afterAccsPtr ACC_MEM_LO S.slots.specs + 8).toNat = _
      have h8 : (8 : UInt64).toNat = 8 := rfl
      rw [u64_add_toNat_noWrap (by omega), hAfter, h8]
    refine (hFr x fun bad => bad.elim (fun hLow => by
      unfold inSpan at hx
      omega) fun ⟨j, _, hjNd, hInJ⟩ => ?_).symm
    have hInfo := S.slots.slot_info hjNd
    have hDp : (S.slots.dataPtr j.val).toNat = (S.slots.slotPtr j.val).toNat + 88 := u64_add_toNat_noWrap (by omega)
    have hJSpecs : j.val < S.slots.specs.length := by
      change j.val < (txAccSpecs (mkCallerChain poolBal userBal extBal) callerMetas []).length
      rw [txAccSpecs_length]
      exact j.isLt
    have hSlotEq : (S.slots.slotPtr j.val).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat S.slots.specs j.val :=
      S.slots.validInput.accPtr_toNat (Nat.le_of_lt hJSpecs)
    have hStride := CpiCallerFrame.nonDup_stride_ge S.slots.validInput hJSpecs (S.slots.hNonDup j hjNd)
    have hDataLen : (S.slots.specs[j.val]'hJSpecs).dataLen.toNat = (S.slots.acct j).data.size := by
      have hV := S.slots.validInput.slotsValid j.val hJSpecs
      have hNdJ : (S.slots.specs[j.val]'hJSpecs).isDup = false := S.slots.hNonDup j hjNd
      simp only [ValidAccSlot, hNdJ, Bool.false_eq_true, ↓reduceIte] at hV
      rw [hV.2.2.2.2.2.2.2.1.symm.trans hInfo.2.2.2.2.2.2.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hOffLe : accOffsetNat S.slots.specs j.val + (S.slots.specs[j.val]'hJSpecs).stride.toNat ≤
        totalAccsBytes S.slots.specs := by
      have hStep := accOffsetNat_succ hJSpecs
      have hMono : accOffsetNat S.slots.specs (j.val + 1) ≤ totalAccsBytes S.slots.specs :=
        accOffsetNat_mono (accs := S.slots.specs) (Nat.succ_le_of_lt hJSpecs) (Nat.le_refl _)
      rw [hStep] at hMono
      exact hMono
    unfold inSpan at hx
    unfold inSpanNat at hInJ
    omega

/-- Lift `marshalCpiCalleeState` via `CalleeTxView.of_marshal` to `parsePrefixStrict` + `Query.Decodes`! -/
private theorem callee_marshal_view (poolBal userBal extBal amt : UInt64)
    {v u cs : SvmState} {call : CpiCallArgs}
    (S : LocalTxSetup (mkCallerChain poolBal userBal extBal) callerMetas [] (u64Data amt) callerPid)
    (wire : CpiInvokeSpec v u call (S.slots.slotPtr 3) (TxBuilderAuto.ixSlice S.slots)
      [(S.slots.slotPtr 2, 1, 0)] [S.slots.slotPtr 2])
    (hi : v.stackSp.toNat ≤ STACK_MEM_HI.toNat) (priv : cpiPrivilegesValid u.mem (call.inv u) = true)
    (hRun : marshalCpiCalleeState calleePid u.mem (call.inv u) = some cs)
    (hHdr2 : HdrEq S.slots.sPre v (S.slots.slotPtr 2))
    (hSlot2 : CallerSlotConsistent v (S.slots.slotPtr 2) true)
    (hExtV : AccMemUnchanged S.slots.sPre v (S.slots.dataPtr 2) 8)
    (hIxV : AccMemUnchanged S.slots.sPre v (TxBuilderAuto.ixSlice S.slots).ptr 8) :
    let inv := call.inv u
    let cSpecs := cpiCalleeAccSpecs u.mem inv
    let cV := calleeViewChain u.mem inv
    let msV := calleeViewMetas u.mem inv
    let sgV := calleeViewSigners u.mem inv
    let ixV := calleeViewIx u.mem inv
    ∃ (bCal : TxSlotBundle cV msV sgV ixV calleePid msV.length) (hLen : 1 ≤ msV.length),
      CalleeEntry cs cSpecs 8 ∧
      AccountImage cs (accPtr ACC_MEM_LO cSpecs 0) ((mkCallerChain poolBal userBal extBal).acctOrEmpty extKey) ∧
      (Query.slotCursor bCal (prefixIndex 1 hLen)).ix.len.toNat =
        (mkCalleeInputs (mkCallerChain poolBal userBal extBal) amt).ix.size ∧
      (Query.slotCursor bCal (prefixIndex 1 hLen)).slot 0 = accPtr ACC_MEM_LO cSpecs 0 ∧
      parsePrefixStrict 1 ACC_MEM_LO Err.invalidAccountData cs =
        .ok (Query.slotCursor bCal (prefixIndex 1 hLen)) cs ∧
      Query.Decodes 8 (mkCalleeInputs (mkCallerChain poolBal userBal extBal) amt)
        (Query.slotCursor bCal (prefixIndex 1 hLen)) cs := by
  let inv := call.inv u
  have hInfo2 := S.slots.slot_info (S.nonDup ⟨2, by decide⟩)
  have hLo2 := hInfo2.1
  have hHi2 := hInfo2.2.1
  dsimp only at hLo2 hHi2
  have hStk : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have h8u : (8 : UInt64).toNat = 8 := rfl
  have hInc : 0 ≤ ABI.maxPermittedDataIncrease.toNat := Nat.zero_le _
  have hIn2 : inAccMem (S.slots.slotPtr 2) 88 := ⟨Nat.le_trans hStk hLo2, by omega⟩
  have hDp2 : (S.slots.dataPtr 2).toNat = (S.slots.slotPtr 2).toNat + 88 := u64_add_toNat_noWrap (by omega)
  have hAfter : (afterAccsPtr ACC_MEM_LO S.slots.specs).toNat = ACC_MEM_LO.toNat + 8 + totalAccsBytes S.slots.specs :=
    S.slots.validInput.accPtr_toNat (Nat.le_refl S.slots.specs.length)
  have hB : ACC_MEM_LO.toNat + 8 + totalAccsBytes S.slots.specs + 8 + (u64Data amt).size + 32 < 2 ^ 64 := S.bounds.2.2
  have hIxPtr : (TxBuilderAuto.ixSlice S.slots).ptr.toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes S.slots.specs + 8 := by
    change (afterAccsPtr ACC_MEM_LO S.slots.specs + 8).toNat = _
    rw [u64_add_toNat_noWrap (by omega), hAfter, h8u]
  have hExtU : AccMemUnchanged S.slots.sPre u (S.slots.dataPtr 2) 8 := fun q hq =>
    (hExtV q hq).trans (wire.above q (by
      unfold inSpan at hq
      omega)).symm
  have hIxU : AccMemUnchanged S.slots.sPre u (TxBuilderAuto.ixSlice S.slots).ptr 8 := fun q hq =>
    (hIxV q hq).trans (wire.above q (by
      unfold inSpan at hq
      omega)).symm
  have hOrd := CpiSlotEffect.ordered wire hi (by simp [hIn2]) rfl (by simp)
  have hIxLen : inv.dataLen = 8 := by
    have hD := wire.dataLen
    change inv.dataLen = UInt64.ofNat (u64Data amt).size at hD
    rw [u64Data_size] at hD
    exact hD
  have hEntry : CalleeEntry cs (cpiCalleeAccSpecs u.mem inv) 8 := hIxLen ▸ CalleeEntry.of_marshal hRun hOrd.1 hOrd.2
  have hFwd : Forwarded S.slots.sPre u cs (S.slots.slotPtr 2)
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) 0) 1 0 :=
    Forwarded.of_ordered wire hi priv rfl (by simp [hIn2]) (by simp) hRun rfl hHdr2 (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      subst he
      exact hSlot2)
  obtain ⟨_, _, hE, _⟩ := callerAcct_eq poolBal userBal extBal
  have hSzExt : ((mkCallerChain poolBal userBal extBal).acctOrEmpty extKey).data.size = 8 := by rw [hE, u64Data_size]
  have hSz2 : (S.slots.acct ⟨2, by decide⟩).data.size = 8 := hSzExt
  have hImg : AccountImage cs (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) 0)
      ((mkCallerChain poolBal userBal extBal).acctOrEmpty extKey) :=
    hFwd.image (AccountImage.of_bundle S.slots (i := ⟨2, by decide⟩) (S.nonDup ⟨2, by decide⟩))
      (len := 8) hSzExt ⟨Nat.le_trans hStk (by
        change ACC_MEM_LO.toNat ≤ (S.slots.dataPtr 2).toNat
        omega), by
        change (S.slots.dataPtr 2).toNat + (8 : UInt64).toNat < 2 ^ 64
        omega⟩ hExtU
  have hView := CalleeTxView.of_marshal hRun
  have hRes : cpiResolved u.mem inv = [expectedCpiInfo v call.infosPtr (S.slots.slotPtr 2)] := by
    unfold cpiResolved
    rw [hOrd.1]
    rfl
  have hHU2 := HdrEq.of_unchanged (s := v) (s' := u) hIn2 fun q hq =>
    (wire.above q (Nat.le_trans hi (Nat.le_trans hIn2.1 hq.1))).symm
  have hKeyInfo : cpiInfoKey u.mem (expectedCpiInfo v call.infosPtr (S.slots.slotPtr 2)) = extKey :=
    hHU2.key.trans (hHdr2.key.trans hInfo2.2.2.2.1)
  have hWrInfo : cpiMetaAllowsWrite u.mem inv (expectedCpiInfo v call.infosPtr (S.slots.slotPtr 2)) = true := by
    have hMap : cpiCalleeAccSpecs u.mem inv =
        [cpiCalleeAccSpec u.mem inv (expectedCpiInfo v call.infosPtr (S.slots.slotPtr 2))] := by
      dsimp only [cpiCalleeAccSpecs]
      rw [hOrd.1]
      dsimp only
      rw [cpiCalleeAccSpecsOf_eq_map_of_nodup u.mem inv _ hOrd.2]
      rfl
    have hLen1 : 0 < (cpiCalleeAccSpecs u.mem inv).length := by simp [hMap]
    have hV0 := hEntry.valid.slotsValid 0 hLen1
    have hNd0 : (cpiCalleeAccSpecs u.mem inv)[0].isDup = false := hEntry.full 0 hLen1
    simp only [ValidAccSlot, hNd0, Bool.false_eq_true, ↓reduceIte] at hV0
    have hW := hFwd.write (by decide)
    rw [hV0.2.2.1] at hW
    simp only [hMap, List.getElem_cons_zero, cpiCalleeAccSpec] at hW
    cases hMw : cpiMetaAllowsWrite u.mem inv (expectedCpiInfo v call.infosPtr (S.slots.slotPtr 2))
    · simp [hMw] at hW
    · rfl
  have hSgInfo : cpiMetaAllowsSign u.mem inv (expectedCpiInfo v call.infosPtr (S.slots.slotPtr 2)) = false := by
    unfold cpiMetaAllowsSign
    split
    · rfl
    · rw [wire.metas]
      simp [expectedCpiMetasList, expectedCpiMeta]
  have hMsEq : calleeViewMetas u.mem inv = [⟨extKey, true⟩] := by
    simp [calleeViewMetas, hRes, hKeyInfo, hWrInfo]
  have hLen : 1 ≤ (calleeViewMetas u.mem inv).length := by simp [hMsEq]
  let bCal : TxSlotBundle (calleeViewChain u.mem inv) (calleeViewMetas u.mem inv) (calleeViewSigners u.mem inv)
      (calleeViewIx u.mem inv) calleePid (calleeViewMetas u.mem inv).length :=
    ⟨hView.bounds, Nat.le_refl _, fun _ => true, fun i _ => by
      have hi0 : i.val = 0 := Nat.lt_one_iff.mp (by simpa [hMsEq] using i.isLt)
      simp only [hMsEq, hi0]
      rfl⟩
  have hIxEq : calleeViewIx u.mem inv = u64Data amt := by
    unfold calleeViewIx
    rw [hIxLen, wire.dataPtr]
    refine readByteArray_eq_of_bytes (by rw [u64Data_size]
                                         rfl) fun k hk => ?_
    have hK : (UInt64.ofNat k).toNat = k := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hInIx : inSpan (TxBuilderAuto.ixSlice S.slots).ptr 8
        ((TxBuilderAuto.ixSlice S.slots).ptr + UInt64.ofNat k) := by
      unfold inSpan
      rw [u64_add_toNat_noWrap (by omega), hK]
      omega
    rw [← hIxU _ hInIx]
    have hLt : (UInt64.ofNat k).toNat < (u64Data amt).size := by
      rw [hK, u64Data_size]
      exact hk
    simpa [SvmState.readU8, hK] using S.ixByte (UInt64.ofNat k) hLt
  have hAcctEq : (calleeViewChain u.mem inv).acctOrEmpty extKey =
      (mkCallerChain poolBal userBal extBal).acctOrEmpty extKey := by
    have hLen2 : (expectedCpiInfo v call.infosPtr (S.slots.slotPtr 2)).dataLen = 8 := by
      change v.readU64 (S.slots.slotPtr 2 + ABI.accDataLenOffset) = 8
      rw [hHdr2.dataLen, hInfo2.2.2.2.2.2.2.1]
      change UInt64.ofNat ((mkCallerChain poolBal userBal extBal).acctOrEmpty extKey).data.size = 8
      rw [hSzExt]
      rfl
    have hE2 : S.slots.acct ⟨2, by decide⟩ =
        { key := extKey, owner := calleePid, lamports := 1000, data := u64Data extBal } := hE
    have hOwnEq : memReadPubkey u.mem (expectedCpiInfo v call.infosPtr (S.slots.slotPtr 2)).ownerPtr = calleePid := by
      change accOwner u (S.slots.slotPtr 2) = calleePid
      simpa [hE2] using hHU2.owner.trans (hHdr2.owner.trans hInfo2.2.2.2.2.1)
    have hLamEq : memReadU64 u.mem (expectedCpiInfo v call.infosPtr (S.slots.slotPtr 2)).lamportsPtr = 1000 := by
      change u.readU64 (S.slots.slotPtr 2 + ABI.accLamportsOffset) = 1000
      simpa [hE2] using hHU2.lamports.trans (hHdr2.lamports.trans hInfo2.2.2.2.2.2.1)
    have hDataEq : memBytes u.mem (expectedCpiInfo v call.infosPtr (S.slots.slotPtr 2)).dataPtr 8 = u64Data extBal := by
      change readByteArray { SvmState.empty with mem := u.mem } (S.slots.dataPtr 2) 8 = u64Data extBal
      refine readByteArray_eq_of_bytes rfl fun k hk => ?_
      have hK : (UInt64.ofNat k).toNat = k := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hInD : inSpan (S.slots.dataPtr 2) 8 (S.slots.dataPtr 2 + UInt64.ofNat k) := by
        unfold inSpan
        rw [u64_add_toNat_noWrap (by omega), hK]
        omega
      change u.mem (S.slots.dataPtr 2 + UInt64.ofNat k) = byteArrayRead (u64Data extBal) k
      rw [← hExtU _ hInD]
      have hB2 := (AccountImage.of_bundle S.slots (i := ⟨2, by decide⟩) (S.nonDup ⟨2, by decide⟩)).data
        (n := 8) hSzExt k hk
      simpa [TxSlotBundle.dataPtr, hE2] using hB2.symm
    have hExEq :
        (cpiCalleeAccSpec u.mem inv (expectedCpiInfo v call.infosPtr (S.slots.slotPtr 2))).isExecutable = 0 := by
      have hV2 := S.slots.validInput.slotsValid 2 (by simp [TxSlotBundle.specs, txAccSpecs_length, callerMetas])
      have hNd2 : (S.slots.specs[2]'(by simp [TxSlotBundle.specs, txAccSpecs_length, callerMetas])).isDup = false :=
        S.slots.hNonDup ⟨2, by decide⟩ (S.nonDup _)
      simp only [ValidAccSlot, hNd2, Bool.false_eq_true, ↓reduceIte] at hV2
      have hPreEx : S.slots.sPre.readU8 (S.slots.slotPtr 2 + ABI.accIsExecutableOffset) = 0 := by
        change S.slots.sPre.readU8 (accPtr ACC_MEM_LO S.slots.specs 2 + ABI.accIsExecutableOffset) = 0
        rw [hV2.2.2.2.1]
        dsimp only [TxSlotBundle.specs, txAccSpecs, txAccSpecsAux, callerMetas, List.getElem_cons_succ,
          List.getElem_cons_zero]
        simp only [hE]
        rfl
      have hEx := hHU2.isExecutable.trans (hHdr2.isExecutable.trans hPreEx)
      have hKeySub : AccountView.keyPtr (S.slots.slotPtr 2) - ABI.accKeyOffset = S.slots.slotPtr 2 := by
        apply UInt64.toNat_inj.mp
        have h8k : ABI.accKeyOffset.toNat = 8 := rfl
        have hAdd : (AccountView.keyPtr (S.slots.slotPtr 2)).toNat = (S.slots.slotPtr 2).toNat + 8 :=
          u64_add_toNat_noWrap (by omega)
        rw [u64_sub_toNat_noWrap (by omega), hAdd, h8k]
        omega
      simp only [cpiCalleeAccSpec, expectedCpiInfo, hKeySub,
        show u.mem (S.slots.slotPtr 2 + ABI.accIsExecutableOffset) = 0 from hEx]
      split
      · rfl
      · rfl
    rw [hE]
    simp only [Chain.acctOrEmpty, calleeViewChain, hRes, List.find?, hKeyInfo, beq_self_eq_true,
      Option.map_some, hLen2, hOwnEq, hLamEq, hExEq, show (8 : UInt64).toNat = 8 from rfl, hDataEq]
    rfl
  have hInEq : Query.inputs (calleeViewChain u.mem inv) (calleeViewMetas u.mem inv) (calleeViewSigners u.mem inv)
      (calleeViewIx u.mem inv) calleePid (prefixIndex 1 hLen) =
      mkCalleeInputs (mkCallerChain poolBal userBal extBal) amt := by
    simp only [Query.inputs, mkCalleeInputs, hIxEq]
    congr 1
    · funext j
      have hj : j = 0 := Fin.ext (Nat.lt_one_iff.mp j.isLt)
      subst hj
      simp [prefixIndex, hMsEq]
    · funext j
      have hj : j = 0 := Fin.ext (Nat.lt_one_iff.mp j.isLt)
      subst hj
      simp [prefixIndex, hMsEq, hAcctEq]
    · funext j
      have hj : j = 0 := Fin.ext (Nat.lt_one_iff.mp j.isLt)
      subst hj
      simp only [prefixIndex, hMsEq, Fin.val_zero, List.getElem_cons_zero]
      decide
    · funext j
      have hj : j = 0 := Fin.ext (Nat.lt_one_iff.mp j.isLt)
      subst hj
      simp [prefixIndex, calleeViewSigners, hRes, hSgInfo]
  refine ⟨bCal, hLen, hEntry, hImg, bCal.ixSlice_len_toNat.trans (congrArg ByteArray.size hIxEq), by
      have hOff0 (xs : List SerializedAccSpec) : accOffsetNat xs 0 = 0 := by
        cases xs with
        | nil => rfl
        | cons _ _ => rfl
      change accPtr ACC_MEM_LO bCal.specs 0 = accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) 0
      simp only [accPtr, hOff0],
    parsePrefixStrict_valid_mem 1 Err.invalidAccountData bCal hLen (fun _ => rfl) hView.mem, ?_⟩
  have hDec : Query.Decodes 8
      (Query.inputs (calleeViewChain u.mem inv) (calleeViewMetas u.mem inv) (calleeViewSigners u.mem inv)
        (calleeViewIx u.mem inv) calleePid (prefixIndex 1 hLen))
      (Query.slotCursor bCal (prefixIndex 1 hLen)) cs :=
    Query.decodeSlots bCal (prefixIndex 1 hLen) (fun _ => rfl) (Query.Update.memStackOr_of_mem_eq hView.mem)
      (by rw [hIxEq, u64Data_size]
          decide)
  rwa [hInEq] at hDec

/-- Abstracted forward linked-CPI execution of `demoCpiHook` into `demoCalleeEntry` from an opaque
    post-local state `mid` (prevents `whnf` from unfolding `linkedCallerState` / `midState`). -/
private theorem demoCpiHook_fwd (poolBal userBal extBal amt : UInt64)
    (S : LocalTxSetup (mkCallerChain poolBal userBal extBal) callerMetas [] (u64Data amt) callerPid)
    {mid : SvmState} {aLoc : Contract} (hCalAdd : extBal.toNat + amt.toNat < 2 ^ 64)
    (hSp : mid.stackSp = STACK_MEM_HI) (hCpi : mid.cpiHandler = linkedCalleeHandler)
    (hLink : mid.linkedCalleeProgs = [pubkeyToBytes calleePid]) (hNoBase : mid.cpiBaselineMem = none)
    (hTxAlloc : mid.txDataAllocated = 0)
    (hPriv : mid.callerSlotPrivileges = S.slots.sPre.callerSlotPrivileges)
    (hHdrs : ∀ i : Fin 4, HdrEq S.slots.sPre mid (S.slots.slotPtr i.val))
    (hSlot2 : CallerSlotConsistent mid (S.slots.slotPtr 2) true)
    (hWr2 : SplTokenSpecs.accCallerWritable mid (S.slots.slotPtr 2) = true)
    (hExtMid : AccMemUnchanged S.slots.sPre mid (S.slots.dataPtr 2) 8)
    (hIxMid : AccMemUnchanged S.slots.sPre mid (TxBuilderAuto.ixSlice S.slots).ptr 8)
    (hMidEnc : Contract.Encodes (mkCallerChain poolBal userBal extBal) ⟨callerPid, callerMetas, []⟩
      (aLoc.apply (mkCallerChain poolBal userBal extBal).acctOrEmpty) mid)
    (hLocExt : aLoc.apply (mkCallerChain poolBal userBal extBal).acctOrEmpty extKey =
      (mkCallerChain poolBal userBal extBal).acctOrEmpty extKey)
    (hChildRo : ChildRoUnforwarded (mkCallerChain poolBal userBal extBal) callerMetas [] childScope extRoute) :
    ∃ post, invokeUnsigned 160 (S.slots.slotPtr 3) (TxBuilderAuto.ixSlice S.slots)
        [(S.slots.slotPtr 2, 1, 0)] [S.slots.slotPtr 2] .infosFirst mid = .ok () post ∧
      Query.CpiUpdate2.CpiWriteback (mkCallerChain poolBal userBal extBal) ⟨callerPid, callerMetas, []⟩
        childScope aLoc (demoCallee.model (mkCalleeInputs (mkCallerChain poolBal userBal extBal) amt) 0) mid post := by
  let c := mkCallerChain poolBal userBal extBal
  obtain ⟨_, _, hE, _⟩ := callerAcct_eq poolBal userBal extBal
  have hInfo2 := S.slots.slot_info (S.nonDup ⟨2, by decide⟩)
  have hLo2 := hInfo2.1
  have hHi2 := hInfo2.2.1
  dsimp only at hLo2 hHi2
  have hStk : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hInc : 0 ≤ ABI.maxPermittedDataIncrease.toNat := Nat.zero_le _
  have hIn2 : inAccMem (S.slots.slotPtr 2) 88 := ⟨Nat.le_trans hStk hLo2, by omega⟩
  have hWin2 : AccWindow (S.slots.slotPtr 2) := AccWindow.of_inAccMem88 hIn2
  have hCaller2 : CallerAccount mid (S.slots.slotPtr 2) := by
    have hC2 := S.callerAccount ⟨2, by decide⟩
    unfold CallerAccount at hC2 ⊢
    rw [hPriv]
    exact hC2
  have hRoom : MathSpecs.StackRoom mid 160 :=
    ⟨by rw [hSp]
        decide, by rw [hSp]
                   exact Nat.le_refl _⟩
  have hHiMid : mid.stackSp.toNat ≤ STACK_MEM_HI.toNat := hSp ▸ Nat.le_refl _
  have mkProg {u : SvmState} {call : CpiCallArgs}
      (wire : CpiInvokeSpec mid u call (S.slots.slotPtr 3) (TxBuilderAuto.ixSlice S.slots)
        [(S.slots.slotPtr 2, 1, 0)] [S.slots.slotPtr 2]) :
      isProgInv calleePid u.mem (call.inv u) := by
    have hInfo3 := S.slots.slot_info (S.nonDup ⟨3, by decide⟩)
    have hLo3 := hInfo3.1
    have hHi3 := hInfo3.2.1
    dsimp only at hLo3 hHi3
    have hIn3 : inAccMem (S.slots.slotPtr 3) 88 := ⟨Nat.le_trans hStk hLo3, by omega⟩
    have hHU := HdrEq.of_unchanged (s := mid) (s' := u) hIn3 fun q hq =>
      (wire.above q (Nat.le_trans hHiMid (Nat.le_trans hIn3.1 hq.1))).symm
    have hEq : memReadPubkey u.mem (call.inv u).progKeyPtr = calleePid :=
      wire.programPtr ▸ hHU.key.trans ((hHdrs ⟨3, by decide⟩).key.trans hInfo3.2.2.2.1)
    exact ⟨congrArg Pubkey.w0 hEq, congrArg Pubkey.w1 hEq, congrArg Pubkey.w2 hEq, congrArg Pubkey.w3 hEq⟩
  let lay := infosFirstLayout (mid.stackSp - 160) [(S.slots.slotPtr 2, 1, 0)] [S.slots.slotPtr 2] 0 0
  have hGeom : CpiSlotsGeom (expectedCpiInfosList mid lay.call.infosPtr [S.slots.slotPtr 2]) [S.slots.slotPtr 2] :=
    CpiSlotEffect.serialized_geometry S.slots.validInput
      (fun a ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        subst ha
        exact ⟨2, by simp [TxSlotBundle.specs, txAccSpecs_length, callerMetas],
          S.slots.hNonDup ⟨2, by decide⟩ (S.nonDup _), rfl⟩)
      (fun a ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        subst ha
        exact (hHdrs ⟨2, by decide⟩).dataLen)
      (by simp)
      (by change (mid.stackSp - 160 + 40).toNat + 56 * 1 ≤ STACK_MEM_HI.toNat
          rw [hSp]
          decide)
  have hCEvOk : demoCallee.toUpdate.eval (mkCalleeInputs c amt) 0 = .ok [(0, extBal + amt)] := by
    simpa [c, hCalAdd] using demoCallee_eval_eq poolBal userBal extBal amt
  have hFwdRun : ∃ u t, invokeUnsigned 160 (S.slots.slotPtr 3) (TxBuilderAuto.ixSlice S.slots)
      [(S.slots.slotPtr 2, 1, 0)] [S.slots.slotPtr 2] .infosFirst mid = .ok () t ∧
      CpiForwardSpec mid u t lay.call (S.slots.slotPtr 3) (TxBuilderAuto.ixSlice S.slots)
        [(S.slots.slotPtr 2, 1, 0)] [S.slots.slotPtr 2] 160 := by
    refine CpiMarshalForward.invokeUnsigned_infosFirst_forward (by decide) (by simp) hRoom
      (by rw [hSp]
          decide) (by simp) (by simp)
      (fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        subst he
        exact ⟨Nat.le_refl _, Nat.zero_le _⟩)
      (fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        subst he
        exact hWin2)
      (fun a ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        subst ha
        exact hWin2) (by simp)
      (fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        subst he
        exact ⟨S.slots.slotPtr 2, by simp, rfl, hSlot2, fun _ => hWr2, fun h => absurd rfl h⟩)
      (fun _ _ hB _ hSome => by
        rw [hB, hNoBase] at hSome
        cases hSome)
      (fun u wire priv => ?_)
      (fun a ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        subst ha
        exact hCaller2)
    let inv := lay.call.inv u
    have hOrd := CpiSlotEffect.ordered wire hHiMid (by simp [hIn2]) rfl (by simp)
    have hLen2 : (expectedCpiInfo mid lay.call.infosPtr (S.slots.slotPtr 2)).dataLen = 8 := by
      change mid.readU64 (S.slots.slotPtr 2 + ABI.accDataLenOffset) = 8
      rw [(hHdrs ⟨2, by decide⟩).dataLen, hInfo2.2.2.2.2.2.2.1]
      change UInt64.ofNat (c.acctOrEmpty extKey).data.size = 8
      rw [hE, u64Data_size]
      rfl
    have hIxLen : inv.dataLen = 8 := by
      have hD := wire.dataLen
      change inv.dataLen = UInt64.ofNat (u64Data amt).size at hD
      rw [u64Data_size] at hD
      exact hD
    have hSpecs1 : cpiCalleeAccSpecs u.mem inv =
        [cpiCalleeAccSpec u.mem inv (expectedCpiInfo mid lay.call.infosPtr (S.slots.slotPtr 2))] := by
      dsimp only [cpiCalleeAccSpecs]
      rw [hOrd.1]
      dsimp only
      rw [cpiCalleeAccSpecsOf_eq_map_of_nodup u.mem inv _ hOrd.2]
      rfl
    have hMBounds : cpiCalleeMarshalBoundsBool u.mem inv = true := by
      rw [cpiCalleeMarshalBoundsBool_eq_true_iff]
      unfold CpiCalleeMarshalBounds
      rw [hOrd.1]
      refine ⟨by simp [expectedCpiInfosList], fun info hi => by
        simp only [expectedCpiInfosList, List.mem_cons, List.not_mem_nil, or_false] at hi
        rw [hi, hLen2]
        decide, by
        rw [hSpecs1, hIxLen]
        have hStr : (cpiCalleeAccSpec u.mem inv (expectedCpiInfo mid lay.call.infosPtr (S.slots.slotPtr 2))).stride =
            (8 + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
          dsimp only [cpiCalleeAccSpec, SerializedAccSpec.stride]
          rw [hLen2]
          rfl
        have hTot : totalAccsBytes
            [cpiCalleeAccSpec u.mem inv (expectedCpiInfo mid lay.call.infosPtr (S.slots.slotPtr 2))] =
            ((8 + ABI.accStrideRoundAdd) &&& ABI.align8Mask).toNat := by
          simp [totalAccsBytes, accOffsetNat, hStr]
        rw [hTot]
        simp only [ACC_MEM_LO, ABI.accStrideRoundAdd, ABI.align8Mask]
        decide⟩
    obtain ⟨cs, hMarshal⟩ : ∃ cs, marshalCpiCalleeState calleePid u.mem inv = some cs := by
      unfold marshalCpiCalleeState marshalCpiCalleeStateWith
      rw [hMBounds]
      exact ⟨_, rfl⟩
    obtain ⟨bCal, hLen, hEntry, hImg, hIxLenEq, hSlot0, hParse, hDec⟩ :=
      callee_marshal_view poolBal userBal extBal amt S wire hHiMid priv hMarshal
        (hHdrs ⟨2, by decide⟩) hSlot2 hExtMid hIxMid
    have hPerf := demoCallee.toUpdate.performs demoCallee_bounded hIxLenEq (fun _ => hDec) (noClock_exec cs).run
    rw [hCEvOk] at hPerf
    obtain ⟨ev, hRunBody⟩ := hPerf
    let dp0 := dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) 0)
    obtain ⟨tLog, hLog, hLogMem⟩ := Contract.logged ev.id ev.a ev.b ev.c ev.d (cs.writeU64 (dp0 + 0) (extBal + amt))
    have hCalOk : demoCalleeEntry ACC_MEM_LO cs = .ok () tLog := by
      unfold demoCalleeEntry VerifiedHandler.entry VerifiedHandler.run
      change (do let cur ← parsePrefixStrict 1 ACC_MEM_LO Err.invalidAccountData
                 demoCallee.toUpdate.run noClock cur) cs = .ok () tLog
      simp only [Bind.bind, SolanaM.bind, hParse, hRunBody]
      have hSlot0' : (Query.slotCursor bCal (prefixIndex 1 hLen)).slot demoCallee.toUpdate.target =
          accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) 0 := hSlot0
      rw [hSlot0']
      simpa [dp0, wordStores, storeU64, rawStoreU64, Event.emit, Bind.bind, SolanaM.bind] using hLog.run
    have hLen1 : 0 < (cpiCalleeAccSpecs u.mem inv).length := by simp [hSpecs1]
    have hOwnedFrame : MemStackOr cs tLog (OwnedData cs (cpiCalleeAccSpecs u.mem inv) [0]) := by
      have hWr0 : cs.readU8 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) 0 + ABI.accIsWritableOffset) ≠ 0 :=
        (Forwarded.of_ordered (i := 0) wire hHiMid priv rfl (by simp [hIn2]) (by simp) hMarshal rfl
          (hHdrs ⟨2, by decide⟩) (fun e he => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            subst he
            exact hSlot2)).write (by decide)
      have hOwn0 : pubkeyToBytes (accOwner cs (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) 0)) =
          cs.callerProgramId := by
        rw [show accOwner cs (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) 0) = calleePid by
          simpa [hE] using hImg.owner]
        exact (marshalCpiCalleeState_fields hMarshal).2.2.2.1.symm
      have hLen0 : (cs.readU64 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) 0 +
          ABI.accDataLenOffset)).toNat = 8 := by simpa [hE, u64Data_size] using hImg.size
      have hW1 := OwnedData.word (dirty := [0]) hEntry.valid hLen1 (hEntry.full 0 hLen1) List.mem_cons_self hWr0 hOwn0
        (off := 0) (by rw [hLen0]
                       decide)
      intro q hq
      rw [congrFun hLogMem q]
      have hNW := (record hEntry.valid hLen1 (hEntry.full 0 hLen1) (UInt64.le_refl _)).span.2
      exact mem_writeU64_outside_span cs (dp0 + 0) q (extBal + amt) (by
        rw [u64_add_0]
        dsimp only [dp0, inv, lay] at hNW hLen0 ⊢
        omega) (fun hIn => hq (.inr (hW1 q hIn)))
    have hDiff : cpiDirectDiffValid (tLog.cpiBaselineMem.getD cs.mem) tLog.mem
        (pubkeyToBytes calleePid) cs.cpiBaselineSlots = true := by
      have hBaseT : tLog.cpiBaselineMem = cs.cpiBaselineMem := by
        have hr := hLog.run
        unfold log64 at hr
        cases hr
        rfl
      rw [hBaseT, hEntry.base, Option.getD_some, hEntry.slots, ← (marshalCpiCalleeState_fields hMarshal).2.2.2.1]
      exact CpiSlotEffect.owned_valid hEntry.valid hOwnedFrame
    have hHandlerEq : mid.cpiHandler u.mem inv = (0, commitCpiCalleeWritable u.mem inv tLog) := by
      rw [hCpi]
      exact calleeLinkedCpiHandler_callee_succeeds calleePid (calleeEntryOfProgram demoCalleeEntry)
        defaultCpiHandler u.mem inv cs tLog (mkProg wire) priv hMarshal
        ((calleeEntryOfProgram_ok0_iff demoCalleeEntry cs tLog).mpr hCalOk) hDiff
    have hDataCommit := CpiSlotEffect.data_commit hEntry.valid
      (hOwnedFrame.weaken fun _ hx => hx.data hEntry.valid) hOrd.1 wire.infos hOrd.2 hGeom
      (fun i hi => by
        have hi0 : i = 0 := Nat.lt_one_iff.mp hi
        subst hi0
        have hRead := (HdrEq.of_unchanged (s := mid) (s' := u) hIn2 fun q hq =>
          (wire.above q (Nat.le_trans hHiMid (Nat.le_trans hIn2.1 hq.1))).symm).dataLen
        have hPtrEq : S.slots.slotPtr 2 + ABI.accLamportsOffset + 8 = S.slots.slotPtr 2 + ABI.accDataLenOffset := by
          rw [u64_add_assoc]
          rfl
        exact ⟨by
            change mid.readU64 (S.slots.slotPtr 2 + ABI.accDataLenOffset) =
              u.readU64 (S.slots.slotPtr 2 + ABI.accLamportsOffset + 8)
            rw [hPtrEq]
            exact hRead.symm,
          by rw [show (expectedCpiInfosList mid lay.call.infosPtr [S.slots.slotPtr 2])[0].dataLen = 8 from hLen2]
             decide⟩)
    exact ⟨commitCpiCalleeWritable u.mem inv tLog, hDataCommit.1, hHandlerEq,
      fun _ _ => hDataCommit.2.1, by
        rw [hDataCommit.2.2, hTxAlloc]
        exact ⟨Nat.le_refl _, by decide⟩⟩
  obtain ⟨_, post, hInvokeOk, _⟩ := hFwdRun
  obtain ⟨u, hML, wire, okSpec, frame⟩ := invokeUnsigned_spec (by decide) (by simp) hRoom (by simp) (by simp)
    (fun a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      subst ha
      exact hWin2) hInvokeOk
  let lay2 := unsignedLayout (mid.stackSp - 160) [(S.slots.slotPtr 2, 1, 0)] [S.slots.slotPtr 2] .infosFirst
  let hFwdSpec : CpiForwardSpec mid u post lay2.call (S.slots.slotPtr 3) (TxBuilderAuto.ixSlice S.slots)
      [(S.slots.slotPtr 2, 1, 0)] [S.slots.slotPtr 2] 160 := ⟨wire, okSpec, frame⟩
  let inv := lay2.call.inv u
  have hOrd := CpiSlotEffect.ordered wire hHiMid (by simp [hIn2]) rfl (by simp)
  have hLen1 : 0 < (cpiCalleeAccSpecs u.mem inv).length := by
    rw [cpiCalleeAccSpecs_length hOrd.1, expectedCpiInfosList_length]
    exact Nat.zero_lt_one
  obtain ⟨cs, tCal, hMarshal, _, hCalRun, hPropEq⟩ :=
    calleeLinkedProgramCpiHandler_callee_ok calleePid demoCalleeEntry defaultCpiHandler
      u.mem _ _ (mkProg wire) (hCpi ▸ wire.handler ▸ okSpec.success)
  obtain ⟨_, _, hEntry, hImg, hIxLenEq, hSlot0, hParse, hDec⟩ :=
    callee_marshal_view poolBal userBal extBal amt S wire hHiMid okSpec.privileges hMarshal
      (hHdrs ⟨2, by decide⟩) hSlot2 hExtMid hIxMid
  unfold demoCalleeEntry VerifiedHandler.entry at hCalRun
  change (do let cur ← parsePrefixStrict 1 ACC_MEM_LO Err.invalidAccountData
             demoCallee.run noClock cur) cs = .ok () tCal at hCalRun
  simp only [Bind.bind, SolanaM.bind, hParse] at hCalRun
  have hTCalMem : tCal.mem = (Contract.writeWords
      (dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) 0)) cs [(0, extBal + amt)]).mem := by
    obtain ⟨_, _, _, hM⟩ := demoCallee.backward_ok demoCallee_bounded hIxLenEq (fun _ => hDec)
      (noClock_exec cs).run hCalRun
    obtain ⟨_, ca, hFull, cb, hComp, hFs⟩ := (Query.Update.eval_ok ..).mp hCEvOk
    have hRead : demoCallee.read.eval (mkCalleeInputs (mkCallerChain poolBal userBal extBal) amt) = .ok ca :=
      ((guardedRead_eval_ok_iff ..).mp hFull).2.2
    have hComp' : (demoCallee.compute ca 0).eval = .ok cb := hComp
    simp only [hRead, hComp'] at hM
    have hSlot0' : (Query.slotCursor _ _).slot demoCallee.target =
        accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) 0 := hSlot0
    have hFs' : (demoCallee.fields ca 0 cb).words = [(0, extBal + amt)] := hFs
    rw [hSlot0', hFs'] at hM
    exact hM
  have h8u : (8 : UInt64).toNat = 8 := rfl
  have hDataFrame : MemStackOr cs tCal (DataByte ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv)) := by
    intro q hq
    rw [congrFun hTCalMem q]
    have hRec := record hEntry.valid hLen1 (hEntry.full 0 hLen1) (UInt64.le_refl _)
    have hLen0 : cs.readU64 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) 0 + ABI.accDataLenOffset) = 8 :=
      hImg.length (n := 8) (by rw [hE, u64Data_size]
                               rfl)
    exact mem_writeU64_outside_span cs _ q (extBal + amt) (by
      rw [u64_add_0]
      have hSp2 := hRec.span.2
      rw [hLen0] at hSp2
      dsimp only [inv, lay2] at hSp2 ⊢
      omega) fun hIn => hq (.inr ⟨0, 8, hLen0 ▸ hRec, by simpa [u64_add_0] using hIn⟩)
  have hCommitted : cpiModeOf u inv = .committed := by
    have hLinkU : u.linkedCalleeProgs = [pubkeyToBytes calleePid] := by
      unfold marshalLayout writeInfosList writeMetasList CPI.writeAccountInfo CPI.writeMeta
        CPI.writeInstruction at hML
      simp only [Bind.bind, SolanaM.bind, Pure.pure, storeU64, rawStoreU64, storeU8] at hML
      cases hML
      exact hLink
    have hProgU := mkProg wire
    have hEq : memReadPubkey u.mem inv.progKeyPtr = calleePid := by
      unfold memReadPubkey
      dsimp only [inv, lay2]
      rw [hProgU.1, hProgU.2.1, hProgU.2.2.1, hProgU.2.2.2]
    unfold cpiModeOf
    rw [hLinkU, memReadBytes_32_eq_pubkeyToBytes_mem, hEq]
    simp
  let F : ForwardedCpi (StrictInput.Prefix.ofLocal 4 S) (by decide) extRoute aLoc
      mid mid u post post cs tCal lay2.call (S.slots.slotPtr 3) (TxBuilderAuto.ixSlice S.slots) 160 8 :=
    ⟨hFwdSpec, hHiMid, MemStackOr.refl _ _, rfl, hPropEq, hCommitted, hEntry.valid, hDataFrame,
      fun _ _ _ => Subsingleton.elim _ _, hHdrs, hGeom, hMidEnc,
      fun j _ _ => by
        have hj : j = 0 := Fin.ext (Nat.lt_one_iff.mp j.isLt)
        subst hj
        exact hWr2⟩
  refine ⟨post, hInvokeOk, CpiWriteback.of_forwarded F hChildRo fun j _ _ mkCom => ?_⟩
  have hj : j = 0 := Fin.ext (Nat.lt_one_iff.mp j.isLt)
  subst hj
  have hSzExt : (aLoc.apply c.acctOrEmpty extKey).data.size = 8 := by rw [hLocExt, hE, u64Data_size]
  have hCom := mkCom 8 (hEntry.full 0 hLen1) hSzExt (by decide) (hLocExt.symm ▸ hImg)
  have hNW0 : (dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) 0)).toNat + 8 ≤ 2 ^ 64 := by
    have hRec := (record hEntry.valid hLen1 (hEntry.full 0 hLen1) (UInt64.le_refl _)).span.2
    have hLen0 : (cs.readU64 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) 0 +
        ABI.accDataLenOffset)).toNat = 8 := by simpa [hE, u64Data_size] using hImg.size
    dsimp only [inv, lay2] at hRec hLen0 ⊢
    omega
  have hFit : Contract.Fits (aLoc.apply c.acctOrEmpty extKey).data.size [(0, extBal + amt)] := by
    rw [hLocExt]
    exact (demoCallee_safe (mkCalleeInputs c amt) 0 _ hCEvOk).2.2
  change readChainAcctFromSlot post extKey (S.slots.slotPtr 2) (c.acctOrEmpty extKey).executable = _
  rw [(aLoc.metadata c.acctOrEmpty extKey).2.2.1.symm]
  refine (slot_committed_of_writeWords hCom (hSzExt.symm ▸ hNW0) hFit
    (fun off hoff => ((hLocExt.symm ▸ hImg).data (n := 8) hSzExt off (by
      change off < (aLoc.apply c.acctOrEmpty extKey).data.size at hoff
      have h8n : (8 : UInt64).toNat = 8 := rfl
      omega)).symm) hTCalMem).trans ?_
  simp only [VerifiedHandler.model, Query.Update.model, VerifiedHandler.toUpdate] at hCEvOk ⊢
  rw [hCEvOk]
  rfl

/-- **Real Two-Program Linked-CPI Composition (`demoCaller` -> `sol_invoke_signed_c` -> `demoCallee`)**:
    Proves `Validates` for `linkedCallerState` for any `(poolBal, userBal, extBal, amt)` with `amt ≠ 0`,
    using `cpi_compose_prefix`, `demoCallee_bounded`, `demoCallee_safe`, `CalleeTxView.of_marshal`,
    `invokeUnsigned_spec`, and `invokeUnsigned_infosFirst_forward` — ZERO assumed `Outcome`! -/
theorem demoCaller_linked_validates (poolBal userBal extBal amt : UInt64) (hAmt : amt ≠ 0) :
    let c := mkCallerChain poolBal userBal extBal
    let x := Query.inputs c callerMetas [] (u64Data amt) callerPid (prefixIndex 4 (by decide))
    let st := linkedCallerState poolBal userBal extBal amt
    ((demoCaller demoCpiHook).cpiModel x 0 childScope (demoCallee.model (mkCalleeInputs c amt) 0)).Validates
      (fun _ _ => False) ⟨callerPid, callerMetas, []⟩ c
      (demoCallerEntry demoCpiHook ACC_MEM_LO st) := by
  let c := mkCallerChain poolBal userBal extBal
  let S := mkCallerSetup poolBal userBal extBal amt
  let P : StrictInput.Prefix 4 c callerMetas [] (u64Data amt) callerPid := StrictInput.Prefix.ofLocal 4 S
  let st := linkedCallerState poolBal userBal extBal amt
  let x := Query.inputs c callerMetas [] (u64Data amt) callerPid (prefixIndex 4 (by decide))
  have hGrants : (⟨callerPid, callerMetas, []⟩ : Scope).grants childScope (fun _ _ => False) :=
    ⟨fun k hk => by
      simp only [childScope, metaIsWritable, List.any_cons, List.any_nil, Bool.or_false,
        Bool.and_true, beq_iff_eq] at hk
      subst hk
      decide, fun _ hm => by cases hm⟩
  have hAmtBeq : (amt == 0) = false := beq_false_of_ne hAmt
  have hLocExt : ((demoCaller demoCpiHook).localModel x 0).apply c.acctOrEmpty extKey = c.acctOrEmpty extKey := by
    unfold VerifiedCpiHandler2.localModel Query.CpiUpdate2.localModel
    cases (demoCaller demoCpiHook).toCpiUpdate2.eval x 0 with
    | error _ => rfl
    | ok _ =>
      change (Contract.words userKey _).apply ((Contract.words poolKey _).apply c.acctOrEmpty) extKey = _
      rw [words_apply_other userKey extKey _ _ (by decide), words_apply_other poolKey extKey _ _ (by decide)]
  have hChildRo : ChildRoUnforwarded c callerMetas [] childScope extRoute := by
    intro q hq _ hNotWr
    have hq2 : q ≠ 2 := hNotWr 0 (by decide)
    have hCases : q = 0 ∨ q = 1 ∨ q = 3 := by
      have : q < 4 := hq
      omega
    rcases hCases with rfl | rfl | rfl
    all_goals simp [childScope, callerMetas, metaIsWritable, poolKey, userKey, extKey, calleePid]
  refine (demoCaller demoCpiHook).cpi_compose_prefix (demoCaller_safe demoCpiHook)
    (demoCaller_bounded demoCpiHook) P (st := st) rfl Err.invalidAccountData 0 (by decide)
    (noClock_exec _) ?_ ?_
  · intro v res fs₁ fs₂ post hEv hAfter
    have hEv' := demoCaller_eval_eq demoCpiHook poolBal userBal extBal amt
    rw [hEv'] at hEv
    split at hEv
    · split at hEv
      · cases hEv
        have hProps := mid_props poolBal userBal extBal amt (poolBal + amt) (userBal - amt) (st := st) S rfl rfl rfl
        have hInv : invokeUnsigned 160 (S.slots.slotPtr 3) (TxBuilderAuto.ixSlice S.slots)
            [(S.slots.slotPtr 2, 1, 0)] [S.slots.slotPtr 2] .infosFirst
            ((demoCaller demoCpiHook).toCpiUpdate2.midState S.slots (prefixIndex 4 (by decide)) st
              [(0, poolBal + amt)] [(0, userBal - amt)]) = .ok () post := by
          dsimp only [demoCaller] at hAfter
          rw [hAmtBeq] at hAfter
          exact hAfter
        have hInfo2 := S.slots.slot_info (S.nonDup ⟨2, by decide⟩)
        have hLo2 := hInfo2.1
        have hHi2 := hInfo2.2.1
        dsimp only at hLo2 hHi2
        have hStk : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
        have hInc : 0 ≤ ABI.maxPermittedDataIncrease.toNat := Nat.zero_le _
        have hWin2 : AccWindow (S.slots.slotPtr 2) := AccWindow.of_inAccMem88 ⟨Nat.le_trans hStk hLo2, by omega⟩
        obtain ⟨u, _, wire, okSpec, _⟩ := invokeUnsigned_spec (by decide) (by simp)
          ⟨by change (160 : Nat) ≤ STACK_MEM_HI.toNat
              decide, Nat.le_refl _⟩ (by simp) (by simp)
          (fun a ha => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
            subst ha
            exact hWin2) hInv
        have hProg : isProgInv calleePid u.mem ((unsignedLayout
            (((demoCaller demoCpiHook).toCpiUpdate2.midState S.slots (prefixIndex 4 (by decide)) st
              [(0, poolBal + amt)] [(0, userBal - amt)]).stackSp - 160)
            [(S.slots.slotPtr 2, 1, 0)] [S.slots.slotPtr 2] .infosFirst).call.inv u) := by
          have hInfo3 := S.slots.slot_info (S.nonDup ⟨3, by decide⟩)
          have hLo3 := hInfo3.1
          have hHi3 := hInfo3.2.1
          dsimp only at hLo3 hHi3
          have hIn3 : inAccMem (S.slots.slotPtr 3) 88 := ⟨Nat.le_trans hStk hLo3, by omega⟩
          have hHU := HdrEq.of_unchanged (s := _) (s' := u) hIn3 fun q hq =>
            (wire.above q (Nat.le_trans (Nat.le_refl _) (Nat.le_trans hIn3.1 hq.1))).symm
          have hEq : memReadPubkey u.mem ((unsignedLayout
              (((demoCaller demoCpiHook).toCpiUpdate2.midState S.slots (prefixIndex 4 (by decide)) st
                [(0, poolBal + amt)] [(0, userBal - amt)]).stackSp - 160)
              [(S.slots.slotPtr 2, 1, 0)] [S.slots.slotPtr 2] .infosFirst).call.inv u).progKeyPtr = calleePid := by
            rw [wire.programPtr]
            exact hHU.key.trans ((hProps.1 ⟨3, by decide⟩).key.trans hInfo3.2.2.2.1)
          exact ⟨congrArg Pubkey.w0 hEq, congrArg Pubkey.w1 hEq, congrArg Pubkey.w2 hEq, congrArg Pubkey.w3 hEq⟩
        obtain ⟨cs, cs', hMarshal, _, hCalRun, _⟩ :=
          calleeLinkedProgramCpiHandler_callee_ok calleePid demoCalleeEntry defaultCpiHandler
            u.mem _ _ hProg (wire.handler ▸ okSpec.success)
        obtain ⟨_, _, _, _, hIxLenEq, _, hParse, hDec⟩ :=
          callee_marshal_view poolBal userBal extBal amt S wire (Nat.le_refl _)
            okSpec.privileges hMarshal (hProps.1 ⟨2, by decide⟩) hProps.2.1 hProps.2.2.2.1 hProps.2.2.2.2
        unfold demoCalleeEntry VerifiedHandler.entry at hCalRun
        change (do let cur ← parsePrefixStrict 1 ACC_MEM_LO Err.invalidAccountData
                   demoCallee.run noClock cur) cs = .ok () cs' at hCalRun
        simp only [Bind.bind, SolanaM.bind, hParse] at hCalRun
        obtain ⟨hIxL, hS, hD, hR⟩ := demoCallee.backward_ok demoCallee_bounded hIxLenEq (fun _ => hDec)
          (noClock_exec cs).run hCalRun
        cases hRE : demoCallee.read.eval (mkCalleeInputs (mkCallerChain poolBal userBal extBal) amt) with
        | error _ => simp only [hRE] at hR
        | ok ca =>
          simp only [hRE] at hR
          cases hCE : (demoCallee.compute ca 0).eval with
          | error _ => simp only [hCE] at hR
          | ok cb =>
            have hCEv : demoCallee.toUpdate.eval (mkCalleeInputs c amt) 0 = .ok (demoCallee.fields ca 0 cb).words :=
              (Query.Update.eval_ok ..).mpr ⟨hIxL, ca, (guardedRead_eval_ok_iff ..).mpr ⟨hS, hD, hRE⟩, cb, hCE, rfl⟩
            obtain ⟨_, hOwn, hFit⟩ := demoCallee_safe (mkCalleeInputs c amt) 0 _ hCEv
            refine ⟨hGrants, ?_⟩
            simp only [VerifiedHandler.model, Query.Update.model]
            rw [hCEv]
            dsimp only [mkCalleeInputs, demoCallee]
            exact Contract.words_enabled (by decide) (by rw [show _ = c.acctOrEmpty extKey from hLocExt]
                                                         exact hOwn)
              (by rw [show _ = c.acctOrEmpty extKey from hLocExt]
                  exact hFit)
      · cases hEv
    · cases hEv
  · intro v res fs₁ fs₂ hEv _ hCalEn
    have hEv' := demoCaller_eval_eq demoCpiHook poolBal userBal extBal amt
    have hCEv' := demoCallee_eval_eq poolBal userBal extBal amt
    rw [hEv'] at hEv
    split at hEv
    · split at hEv
      · cases hEv
        rename_i hAdd hSub
        have hCalAdd : extBal.toNat + amt.toNat < 2 ^ 64 := Classical.byContradiction fun hOvf => by
          simp only [VerifiedHandler.model, Query.Update.model] at hCalEn
          rw [show demoCallee.toUpdate.eval (mkCalleeInputs c amt) 0 = .error Err.arithmeticOverflow by
            simpa [c, hOvf] using hCEv'] at hCalEn
          exact Bool.noConfusion hCalEn
        have hProps := mid_props poolBal userBal extBal amt (poolBal + amt) (userBal - amt) (st := st) S rfl rfl rfl
        have hMidEnc : Contract.Encodes c ⟨callerPid, callerMetas, []⟩
            (((demoCaller demoCpiHook).localModel x 0).apply c.acctOrEmpty)
            ((demoCaller demoCpiHook).toCpiUpdate2.midState S.slots (prefixIndex 4 (by decide)) st
              [(0, poolBal + amt)] [(0, userBal - amt)]) :=
          ((demoCaller demoCpiHook).toCpiUpdate2.run_to_mid_state (demoCaller_safe demoCpiHook)
            (demoCaller_bounded demoCpiHook) S.slots (prefixIndex 4 (by decide))
            (fun j => S.nonDup _) (st := st) rfl 0 (noClock_exec _) (by
              show (demoCaller demoCpiHook).eval x 0 = _
              rw [hEv', ite_eq_left hAdd, ite_eq_left hSub])).2
        obtain ⟨post, hInvOk, hWb⟩ := demoCpiHook_fwd poolBal userBal extBal amt S
          (mid := (demoCaller demoCpiHook).toCpiUpdate2.midState S.slots (prefixIndex 4 (by decide)) st
            [(0, poolBal + amt)] [(0, userBal - amt)])
          (aLoc := (demoCaller demoCpiHook).localModel x 0)
          hCalAdd rfl rfl rfl rfl rfl rfl
          hProps.1 hProps.2.1 hProps.2.2.1 hProps.2.2.2.1 hProps.2.2.2.2 hMidEnc hLocExt hChildRo
        exact ⟨post, by
          dsimp only [demoCaller]
          rw [hAmtBeq]
          exact hInvOk, hWb⟩
      · cases hEv
    · cases hEv

/-! ### 4. Real Linked-CPI Execution (`100→125, 50→25, 10→35`) & Atomic Rollback Witnesses -/

/-- **Non-Vacuity Witness 2 (Real Two-Program Linked-CPI Execution)**:
    Executes `demoCallerEntry demoCpiHook` on `linkedCallerState 100 50 10 25` (`sol_invoke_signed_c`
    -> `demoCalleeEntry`), deriving `Outcome` from `demoCaller_linked_validates` via
    `outcome_of_validates`, and committing `pool = 125`, `user = 25`, `ext = 35`! -/
theorem demoCaller_linked_cpi_ok :
    let c := mkCallerChain 100 50 10
    let r := demoCallerEntry demoCpiHook ACC_MEM_LO (linkedCallerState 100 50 10 25)
    let next := (commitStep c ⟨callerPid, callerMetas, []⟩ r).accts
    (∃ post, r = .ok () post) ∧
    (∃ a, next poolKey = some a ∧ byteArrayReadU64 a.data 0 = 125) ∧
    (∃ a, next userKey = some a ∧ byteArrayReadU64 a.data 0 = 25) ∧
    (∃ a, next extKey = some a ∧ byteArrayReadU64 a.data 0 = 35) := by
  let c := mkCallerChain 100 50 10
  let x := Query.inputs c callerMetas [] (u64Data 25) callerPid (prefixIndex 4 (by decide))
  have hVal := demoCaller_linked_validates 100 50 10 25 (by decide)
  have hOut := outcome_of_validates hVal
  have hEv : (demoCaller demoCpiHook).eval x 0 = .ok ((100, 50, 25), (125, 25, 25), [(0, 125)], [(0, 25)]) := by
    simpa [c, x] using demoCaller_eval_eq demoCpiHook 100 50 10 25
  have hCEv : demoCallee.toUpdate.eval (mkCalleeInputs c 25) 0 = .ok [(0, 35)] := by
    simpa [c] using demoCallee_eval_eq 100 50 10 25
  have hModelEq : (demoCaller demoCpiHook).cpiModel x 0 childScope (demoCallee.model (mkCalleeInputs c 25) 0) =
      .seq (.seq (.words poolKey [(0, 125)]) (.words userKey [(0, 25)]))
        (.invoke childScope (.words extKey [(0, 35)])) := by
    unfold VerifiedCpiHandler2.cpiModel VerifiedCpiHandler2.localModel Query.CpiUpdate2.localModel
      VerifiedHandler.model Query.Update.model
    rw [show (demoCaller demoCpiHook).toCpiUpdate2.eval x 0 = _ from hEv, hCEv]
    rfl
  obtain ⟨hP, hU, hE, _⟩ := callerAcct_eq 100 50 10
  have hNe01 : userKey ≠ poolKey := by decide
  have hNe20 : extKey ≠ poolKey := by decide
  have hNe21 : extKey ≠ userKey := by decide
  have hEn : ((demoCaller demoCpiHook).cpiModel x 0 childScope (demoCallee.model (mkCalleeInputs c 25) 0)).Enabled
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
  obtain ⟨post, hOk, _⟩ := hVal.success hEn
  have hNext : (commitStep c ⟨callerPid, callerMetas, []⟩
      (demoCallerEntry demoCpiHook ACC_MEM_LO (linkedCallerState 100 50 10 25))).accts =
      (Contract.seq (.seq (.words poolKey [(0, 125)]) (.words userKey [(0, 25)]))
        (.invoke childScope (.words extKey [(0, 35)]))).commit ⟨callerPid, callerMetas, []⟩ c := by
    rw [← hModelEq]
    simpa [hOut.1.mpr hEn] using hOut.2
  refine ⟨⟨post, hOk⟩, ?_, ?_, ?_⟩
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

/-- **Non-Vacuity Witness 3 (Real Linked-CPI Post-Local-Write Callee Rejection & Atomic Rollback)**:
    1. **Post-local-write callee overflow (`ext = 0xFFFFFFFFFFFFFFFF, amt = 1`)** on `linkedCallerState`:
       caller local step succeeds, invokes `demoCallee` via `sol_invoke_signed_c`, `demoCallee` rejects
       on overflow, and the entire tx rolls back atomically (`ok = false`, `next = c.accts`).
    2. Caller underflow (`amt = 60 > 50`) on `linkedCallerState`: rejects & rolls back (`next = c.accts`). -/
theorem demoCaller_linked_cpi_reject :
    (let c := mkCallerChain 100 50 0xFFFFFFFFFFFFFFFF
     let x := Query.inputs c callerMetas [] (u64Data 1) callerPid (prefixIndex 4 (by decide))
     let r := demoCallerEntry demoCpiHook ACC_MEM_LO (linkedCallerState 100 50 0xFFFFFFFFFFFFFFFF 1)
     ((demoCaller demoCpiHook).eval x 0).isOk = true ∧
     Contract.succeeded r = false ∧ (commitStep c ⟨callerPid, callerMetas, []⟩ r).accts = c.accts) ∧
    (let c := mkCallerChain 100 50 10
     let r := demoCallerEntry demoCpiHook ACC_MEM_LO (linkedCallerState 100 50 10 60)
     Contract.succeeded r = false ∧ (commitStep c ⟨callerPid, callerMetas, []⟩ r).accts = c.accts) := by
  refine ⟨?_, ?_⟩
  · have hOut := outcome_of_validates (demoCaller_linked_validates 100 50 0xFFFFFFFFFFFFFFFF 1 (by decide))
    have hLocOk : ((demoCaller demoCpiHook).eval
        (Query.inputs (mkCallerChain 100 50 0xFFFFFFFFFFFFFFFF) callerMetas [] (u64Data 1) callerPid
          (prefixIndex 4 (by decide))) 0).isOk = true := by
      have hEv := demoCaller_eval_eq demoCpiHook 100 50 0xFFFFFFFFFFFFFFFF 1
      simpa [Except.isOk, Except.toBool] using congrArg Except.isOk hEv
    have hCalErr : demoCallee.toUpdate.eval (mkCalleeInputs (mkCallerChain 100 50 0xFFFFFFFFFFFFFFFF) 1) 0 =
        .error Err.arithmeticOverflow := by
      simpa using demoCallee_eval_eq 100 50 0xFFFFFFFFFFFFFFFF 1
    exact ⟨hLocOk, Query.Update.outcome_rollback_of_disabled (run := hOut) fun hEn => by
      have hCalEn := hEn.2.2
      simp only [VerifiedHandler.model, Query.Update.model, hCalErr] at hCalEn
      exact Bool.noConfusion hCalEn⟩
  · have hOut := outcome_of_validates (demoCaller_linked_validates 100 50 10 60 (by decide))
    have hErr : (demoCaller demoCpiHook).eval
        (Query.inputs (mkCallerChain 100 50 10) callerMetas [] (u64Data 60) callerPid (prefixIndex 4 (by decide))) 0 =
        .error Err.arithmeticOverflow := by
      simpa using demoCaller_eval_eq demoCpiHook 100 50 10 60
    exact Query.Update.outcome_rollback_of_disabled (run := hOut) fun hEn => by
      have hLocEn := hEn.1
      simp only [VerifiedCpiHandler2.localModel, Query.CpiUpdate2.localModel,
        show (demoCaller demoCpiHook).toCpiUpdate2.eval _ 0 = _ from hErr,
        Query.CpiUpdate2.localContract, Contract.Enabled] at hLocEn
      exact Bool.noConfusion hLocEn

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

/-! ### 5. `VerifiedCloseHandler` (`demoClose`): Positive Close + Rent Refund + Rejections -/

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
  demoClose.bounded (fun p hp => by
    simp only [demoClose, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    all_goals decide) (fun _ _ _ _ => trivial)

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
  let P : StrictInput.Prefix 2 c closeMetas [destKey] ByteArray.empty closePid :=
    StrictInput.Prefix.ofLocal 2 (mkCloseSetup (u64Data RECEIPT_MAGIC) (by decide) [destKey])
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
      · refine {
          writable := (fun _ => by decide), signer := (fun h => by cases h)
          owner := (by simp [x, Query.inputs, prefixIndex, closeMetas, c, mkCloseChain, acctFromList, closeAccts,
                     Chain.acctOrEmpty, receiptSpec])
          minSize := (fun _ => by simp [x, Query.inputs, prefixIndex, closeMetas, c, mkCloseChain,
            acctFromList, closeAccts,
                       Chain.acctOrEmpty, u64Data_size, receiptSpec])
          magic := (fun _ _ hEq => ?_), tag := (fun _ _ h => by cases h)
          lamports := (fun _ => by simp [x, Query.inputs, prefixIndex, closeMetas, c, mkCloseChain,
            acctFromList, closeAccts,
                        Chain.acctOrEmpty]) }
        cases hEq
        simpa [x, Query.inputs, prefixIndex, closeMetas, c, mkCloseChain, acctFromList, closeAccts,
          Chain.acctOrEmpty] using byteArrayReadU64_u64Data RECEIPT_MAGIC
      · exact {
          writable := (fun _ => by decide), signer := (fun _ => by decide), owner := trivial
          minSize := (fun h => absurd h (by decide)), magic := (fun _ _ h => by cases h)
          tag := (fun _ _ h => by cases h), lamports := (fun h => nomatch h) }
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
  unfold demoCloseEntry VerifiedCloseHandler.entryNoClock VerifiedCloseHandler.entry
  exact StrictInput.bind_error (parsePrefixStrict_reject_alias 2 Err.invalidAccountData hv
    (by unfold StrictInput.Aliased
        decide) (by decide))

end LeanSVM.Verify.VerifiedCpiHandlerTest
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.VerifiedCpiHandlerTest."
