import LeanSVM.Verify.CalleeAnswersTransfer
import LeanSVM.Verify.TransactionHandlerTransferTest

/-!
Regression fixture for `VerifiedCpiHandler.runs_of_transfer` and `AnswersIfRuns` (`lean-svm#235`), reusing
`TransactionHandlerTransferTest` (`payOut`, `take`, `take_safe`, `take_bounded`):
- Proves `Runs` unconditionally on seven account metas over six stored accounts via `runs_of_transfer` and
  `Handler.works_transfer`.
- Applies the explicit deployment premise `AnswersIfRuns` to derive `Accepts`.
- Negative controls: `reentrant_caller_not_runs` (violating `caller ≠ splTokenProgId`) and `missing_signer_not_runs`
  (violating the `{ signer := true }` spec on account 5).
-/
set_option autoImplicit false

namespace LeanSVM.Verify.CalleeAnswersTransferTest

open LeanSVM LeanSVM.Verify ConstructiveChainAuto TxForward HandlerContract
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.CallRecord
open LeanSVM.Verify.VerifiedHandler (prefixIndex)
open LeanSVM.Verify.TransactionHandlerTransferTest

/-- `TransactionHandlerTransferTest.take` with `payOut` unconditional, matching `runs_of_transfer`. -/
def takeAlways (now : UInt64) : Handler 1 (Fin 7) 9 UInt64 Unit :=
  { take now with after := fun a _ b p => payOut.run a b p }

private def caller : Pubkey := ⟨2, 0, 0, 0⟩
private def programId : Pubkey := ⟨1, 0, 0, 0⟩
private def holder : Pubkey := ⟨21, 0, 0, 0⟩
private def signer : Pubkey := ⟨3, 0, 0, 0⟩
private def mintKey : Pubkey := ⟨4, 0, 0, 0⟩
private def authority : Pubkey :=
  ⟨16242679921708619763, 6457702222603756747, 17684989156512526887, 12027092332299844430⟩
private def receiver : Pubkey := ⟨10, 0, 0, 0⟩
private def vault : Pubkey := ⟨11, 0, 0, 0⟩
private def record : Pubkey := ⟨13, 0, 0, 0⟩

private def account (key owner : Pubkey) (data : List UInt8) (executable : Bool := false) : ChainAcct :=
  { key, owner, lamports := 1, data := ByteArray.mk data.toArray, executable }

private def tokens (owner : Pubkey) (amount : UInt64) : List UInt8 :=
  pubkeyToBytes mintKey ++ pubkeyToBytes owner ++ u64ToLeBytes amount ++ List.replicate 36 0 ++ [1] ++
    List.replicate 56 0

private def mintData : List UInt8 := List.replicate 44 0 ++ [6, 1] ++ List.replicate 36 0

private def holdings : List ChainAcct :=
  [account receiver splTokenProgId (tokens holder 0), account vault splTokenProgId (tokens authority 100),
   account mintKey splTokenProgId mintData, account splTokenProgId ⟨0, 0, 0, 0⟩ [] true,
   account signer ⟨0, 0, 0, 0⟩ [], account record programId (List.replicate 8 0)]

private def start : Chain :=
  { slot := 100
    accts := fun k => holdings.find? (·.key == k)
    keysConsistent := fun _ _ found => by
      have h := List.find?_some found
      exact beq_iff_eq.mp h }

def accounts : List (Pubkey × Bool × Bool) :=
  [(receiver, true, false), (vault, true, false), (authority, false, false), (mintKey, false, false),
   (splTokenProgId, false, false), (signer, false, true), (record, true, false)]

def accountsNoSigner : List (Pubkey × Bool × Bool) :=
  [(receiver, true, false), (vault, true, false), (authority, false, false), (mintKey, false, false),
   (splTokenProgId, false, false), (signer, false, false), (record, true, false)]

def data : List UInt8 := 0 :: u64ToLeBytes 40
private def packet : ByteArray := ByteArray.mk data.toArray

private def deployment : Deployment :=
  { progId := programId, entrypoint := Handler.entry takeAlways getClockSlot 1, isOffCurve := fun k => k = authority,
    isProgPda := fun k => k = authority, userSigns := fun k => k ≠ authority, pdaSigns := fun k => k ≠ authority }

private theorem count : 7 ≤ (metasOf accounts).length := by decide

private def given : Inputs (Fin 7) :=
  trailingInputs start (metasOf accounts) [signer] packet programId (prefixIndex 7 count) 7

private theorem bounds : AgaveTxBounds start (metasOf accounts) [signer] packet := by
  unfold AgaveTxBounds
  decide +kernel

private theorem signed : ExtendedSignerOk deployment.isOffCurve deployment.userSigns deployment.pdaSigns [signer] := by
  intro k member
  obtain rfl := List.mem_singleton.mp member
  have ne : signer ≠ authority := by decide +kernel
  exact Or.inl ⟨ne, ne⟩

private theorem sat : ∀ p ∈ (takeAlways start.slot).specs, p.2.Sat given p.1 := by
  intro p member
  simp only [takeAlways, take, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact { writable := fun no => (nomatch no), signer := fun _ => by decide +kernel, owner := trivial,
            minSize := fun no => absurd no (by decide), magic := fun _ _ no => (nomatch no),
            tag := fun _ _ no => (nomatch no), lamports := fun no => (nomatch no) }
  · exact { writable := fun _ => by decide +kernel, signer := fun no => (nomatch no),
            owner := show (given.acct 6).owner = given.pid by decide +kernel,
            minSize := fun _ => by decide +kernel, magic := fun _ _ no => (nomatch no),
            tag := fun _ _ no => (nomatch no), lamports := fun _ => by decide +kernel }

private theorem clean_pair : ∀ i : Fin 1, (takeAlways start.slot).targets i ≠ payOut.src ∧
    (takeAlways start.slot).targets i ≠ payOut.dst := fun _ => ⟨by
  change (6 : Fin 7) ≠ 1
  decide, by
  change (6 : Fin 7) ≠ 0
  decide⟩

private theorem ranCalling_of_ok {accts : List (Pubkey × Bool × Bool)} {sg : List Pubkey} {ix : ByteArray}
    {post : SvmState}
    (hOk : Handler.entry takeAlways getClockSlot 1 ACC_MEM_LO
      { serializeTxWithCpi start (metasOf accts) sg ix programId defaultCpiHandler with
        linkedCalleeProgs := [], cpiReturnDataHandler := fun _ _ => none } = .ok () post) :
    RanCalling (Handler.entry takeAlways getClockSlot 1) start (metasOf accts) sg ix programId
      (commitIx start (metasOf accts) sg post) post.cpiCalls :=
  ⟨{ serializeTxWithCpi start (metasOf accts) sg ix programId defaultCpiHandler with
      linkedCalleeProgs := [], cpiReturnDataHandler := fun _ _ => none },
   post, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   defaultCpiHandler_satisfies_cpiPolicyNested _, unlinked_nil, hOk, rfl, rfl⟩

/-- Modeled fact: `takeAlways` satisfies `Runs` on seven account metas over six stored accounts via
`runs_of_transfer`. -/
theorem takeAlways_runs :
    Runs caller programId (Handler.entry takeAlways getClockSlot 1) data accounts start := by
  have facts : SplTransferFacts (given.acct 1) (given.acct 3) (given.acct 0)
      (given.key 3) (given.key 2) 40 6 := by
    constructor
    all_goals decide +kernel
  have can : Handler.CanSend payOut given [signer] 40 () := by
    refine ⟨by decide +kernel, facts, ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
    change pdaDerive (pda3SeedsBytes 0x746c7576 (given.key 3) 254) (pubkeyToBytes given.pid) =
      pubkeyToBytes (given.key 2) ∧ ConcreteIsOffCurvePda (given.key 2)
    unfold ConcreteIsOffCurvePda
    decide +kernel
  have hSg : ∀ key, key ∈ [signer] ↔ ∃ w, (key, w, true) ∈ accounts := fun k =>
    ⟨fun hk => ⟨false, by
        rw [List.mem_singleton.mp hk]
        simp [accounts]⟩,
     fun ⟨_, hw⟩ => by
        simp [accounts] at hw
        exact List.mem_singleton.mpr hw.1⟩
  refine runs_of_transfer takeAlways (take_safe _) (take_bounded _) (spl := payOut)
    (fun _ _ _ _ => rfl) rfl (by decide) clean_pair (by rfl) (by decide +kernel) (by decide)
    (ix := packet) rfl hSg (by decide) bounds (fun inner linked returns policy unlinked => ?_)
  have hClean3 : ∀ i : Fin 1, (takeAlways start.slot).targets i ≠ payOut.src ∧
      (takeAlways start.slot).targets i ≠ payOut.mint ∧ (takeAlways start.slot).targets i ≠ payOut.dst :=
    fun i => ⟨(clean_pair i).1, by
      change (6 : Fin 7) ≠ 3
      decide, (clean_pair i).2⟩
  have done := Handler.works_transfer (c := start) (ms := metasOf accounts) (sg := [signer]) (ix := packet)
    takeAlways (take_safe _) (take_bounded _) (spl := payOut) (when_ := fun _ _ _ => true)
    (fun _ _ _ _ => rfl) (dupErr := 1) deployment (cpi := inner) (linked := linked) (returns := returns)
    policy unlinked rfl signed bounds count (by decide +kernel) (by decide) (v := 40) (new := ()) sat
    (fun _ member => nomatch member) (by rfl) rfl (by decide) hClean3 (fun _ => can)
  obtain ⟨_, _, _, _, post, run, -⟩ := done
  exact ⟨post, run⟩

/-- Under the explicit Solana premise `AnswersIfRuns`, `Accepts` follows for `takeAlways`. -/
theorem takeAlways_accepts {cpi : VerifyCpiHandler}
    (deployed : AnswersIfRuns cpi caller programId (Handler.entry takeAlways getClockSlot 1) data accounts start) :
    Accepts cpi programId data accounts start :=
  deployed (by decide) takeAlways_runs

/-- Negative control 1: violating `caller ≠ splTokenProgId` breaks `Runs` (disallowed reentrancy into caller). -/
theorem reentrant_caller_not_runs :
    ¬ Runs splTokenProgId programId (Handler.entry takeAlways getClockSlot 1) data accounts start := by
  intro hRuns
  obtain ⟨sg, ix, _, _, _, hBounds, hAll⟩ := hRuns
  obtain ⟨post, hOk, _, _, hNoCaller⟩ :=
    hAll defaultCpiHandler [] (fun _ _ => none) (defaultCpiHandler_satisfies_cpiPolicyNested _) unlinked_nil
  obtain ⟨hCnt, _, _, _, _, _, _, _, _, ⟨made, hCalls, hIs⟩, _⟩ :=
    Handler.ran_transfer takeAlways (take_safe _) (take_bounded _) (spl := payOut)
      (when_ := fun _ _ _ => true) (fun _ _ _ _ => rfl) hBounds (ranCalling_of_ok hOk) (by decide) clean_pair
  have hTok : (trailingInputs start (metasOf accounts) sg ix programId (prefixIndex 7 hCnt) 7).key payOut.tokProg =
      splTokenProgId := rfl
  have hProg : made.program = pubkeyToBytes splTokenProgId := by
    rw [hIs.1, hTok]
  exact hNoCaller made (by simp [hCalls]) hProg

/-- Negative control 2: dropping the signer flag on account 5 violates `{ signer := true }`, so `Runs` fails. -/
theorem missing_signer_not_runs :
    ¬ Runs caller programId (Handler.entry takeAlways getClockSlot 1) data accountsNoSigner start := by
  intro hRuns
  obtain ⟨sg, ix, _, hSg, _, hBounds, hAll⟩ := hRuns
  obtain ⟨post, hOk, -⟩ :=
    hAll defaultCpiHandler [] (fun _ _ => none) (defaultCpiHandler_satisfies_cpiPolicyNested _) unlinked_nil
  obtain ⟨_, _, _, hSaw, hSat, -⟩ := Handler.ran_transfer takeAlways (take_safe _) (take_bounded _) (spl := payOut)
    (when_ := fun _ _ _ => true) (fun _ _ _ _ => rfl) hBounds (ranCalling_of_ok hOk) (by decide) clean_pair
  have hIn : signer ∈ sg := hSaw.signed (hSat (5, { signer := true }) (List.Mem.head _)) rfl
  obtain ⟨_, hw⟩ := (hSg signer).mp hIn
  simp [accountsNoSigner] at hw

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CalleeAnswersTransferTest."

end LeanSVM.Verify.CalleeAnswersTransferTest
