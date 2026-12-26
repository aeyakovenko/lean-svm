import LeanSVM.Verify.TransactionHandlerSignedWorks
import LeanSVM.Verify.TransactionHandlerSignedTest

/-!
`Handler.works_signed` is not vacuous. The pool of `TransactionHandlerSignedTest`, with a call to a program that only
reads: the pool's address is passed as a signer. All premises hold on a concrete chain, both when rewards are due (the
instruction is a step of the transaction model with one call) and when none are (a step with no call).
-/
set_option autoImplicit false

namespace LeanSVM.Verify.TransactionHandlerSignedWorksTest

open LeanSVM LeanSVM.Verify ConstructiveChainAuto TxForward HandlerContract
open LeanSVM.Verify.Query LeanSVM.Verify.CallRecord LeanSVM.Verify.DslBoundCpiExt
open LeanSVM.Verify.VerifiedHandler (prefixIndex)
open LeanSVM.Verify.TransactionHandlerSignedTest LeanSVM.Verify.DslPdaExt LeanSVM.Verify.VerifiedHandler

private def programId : Pubkey := ⟨1, 0, 0, 0⟩
private def calleeId : Pubkey := ⟨99, 0, 0, 0⟩
private def pool : Pubkey := ⟨11, 0, 0, 0⟩
private def vault : Pubkey := ⟨13, 0, 0, 0⟩
private def staking : Pubkey := ⟨14, 0, 0, 0⟩

/-- The address of `pool` with number 5, at bump 255. -/
private def pda : Pubkey := ⟨5734459557553534251, 5184284971611924122, 13982338523880286995, 17409046322433086968⟩

/-- The program in slot 4 gets the data byte 7 and the pool's address, as a signer. -/
def signedPing : BoundCpiSpecExt (Fin 5) UInt64 Unit :=
  BoundCpiSpecExt.unsigned (.const calleeId) 4 128 8 (fun _ _ _ => IxBytes.u8 7 IxBytes.nil)
    (fun _ _ _ => BoundEntries.cons 1 false true BoundEntries.nil)

/-- What the called program does: it accepts every call to it, and changes nothing. -/
def reader : VerifyCpiHandler := fun mem inv =>
  if memReadBytes mem inv.progKeyPtr 32 = pubkeyToBytes calleeId then (0, mem) else defaultCpiHandler mem inv

theorem reader_policy (pid : Pubkey) : CpiPolicyNested pid reader := by
  have word : ∀ (mem : UInt64 → UInt8) (p : UInt64), memReadBytes mem p 32 = pubkeyToBytes calleeId →
      memReadU64 mem p = 99 ∧ memReadU64 mem (p + 8) = 0 ∧ memReadU64 mem (p + 16) = 0 ∧
        memReadU64 mem (p + 24) = 0 := fun mem p same => by
    rw [memReadBytes_32_eq_pubkeyToBytes_mem] at same
    have key := pubkeyToBytes_injective same
    exact ⟨congrArg Pubkey.w0 key, congrArg Pubkey.w1 key, congrArg Pubkey.w2 key, congrArg Pubkey.w3 key⟩
  refine ⟨fun mem inv known => ?_, fun mem mem' inv other self run => ?_⟩
  · refine ite_eq_right fun accepted => ?_
    obtain ⟨w0, w1, w2, w3⟩ := word mem _ accepted
    rcases known with ⟨system, -⟩ | ⟨spl, -⟩
    · have zero : memIsZero32 mem inv.progKeyPtr = true := system
      simp only [memIsZero32, w0, w1, w2, w3] at zero
      exact absurd zero (by decide)
    · exact absurd (spl.1.symm.trans w0) (by decide)
  unfold reader at run
  split at run
  · cases run
    exact ⟨fun _ _ => rfl, fun _ _ _ _ _ _ _ => Nat.le_refl _, fun _ _ _ _ => rfl,
      fun _ _ _ notOurs ours _ _ => absurd ours notOurs⟩
  · exfalso
    have fails : (defaultCpiHandler mem inv).1 = 1 := by
      by_cases builtin : isSplTokenV1Inv mem inv ∨ isSystemProgInv mem inv
      · exact defaultCpiHandler_unmodelled_fails builtin other
      have system : ((memReadU64 mem inv.progKeyPtr ||| memReadU64 mem (inv.progKeyPtr + 8) |||
          memReadU64 mem (inv.progKeyPtr + 16) ||| memReadU64 mem (inv.progKeyPtr + 24)) == 0) = false := by
        refine Bool.eq_false_iff.mpr fun yes => builtin (Or.inr ?_)
        exact yes
      have spl : (memReadU64 mem inv.progKeyPtr == 0x93a165d7e1f6dd06 &&
          memReadU64 mem (inv.progKeyPtr + 8) == 0xac79ebce46e1cbd9 &&
          memReadU64 mem (inv.progKeyPtr + 16) == 0x91375b5fed85b41c &&
          memReadU64 mem (inv.progKeyPtr + 24) == 0xa900ff7e85f58c3a) = false := by
        refine Bool.eq_false_iff.mpr fun yes => builtin (Or.inl ?_)
        simp only [Bool.and_eq_true, beq_iff_eq] at yes
        exact ⟨yes.1.1.1, yes.1.1.2, yes.1.2, yes.2⟩
      unfold defaultCpiHandler
      split
      · rfl
      simp only [system, spl, Bool.false_eq_true, ↓reduceIte]
    rw [run] at fails
    exact absurd (show (0 : UInt64) = 1 from fails) (by decide)

/-- The reader accepts a call with the pool's address as a readonly signer, whatever the chain. -/
private theorem reader_accepts (c : Chain) : Accepts reader calleeId [7] [(pda, false, true)] c := by
  intro mem inv shown
  have readonly : ∀ info, cpiMetaAllowsWrite mem inv info = false := fun info => by
    unfold cpiMetaAllowsWrite
    split
    · rfl
    refine List.any_eq_false.mpr fun m member => ?_
    have listed := List.mem_map_of_mem
      (f := fun m : CpiAccountMeta => (memReadBytes mem m.pubkeyPtr 32, m.isWritable, m.isSigner)) member
    rw [shown.metas] at listed
    simp only [List.map_cons, List.map_nil, List.mem_singleton, Prod.mk.injEq] at listed
    simp [listed.2.1]
  have lens : cpiDataLensValid mem mem inv (cpiActiveInfos mem inv) = true :=
    List.all_eq_true.mpr fun info active => by
      simp [readonly info, ← shown.lengths info (cpiActiveInfos_mem active)]
      split
      · rfl
      · exact decide_eq_true (shown.recorded info (cpiActiveInfos_mem active) _ (by assumption))
  have sum : ∀ (proposed other : UInt64 → UInt8) (infos : List CpiAccountInfo),
      cpiLamportsSumDedup mem proposed inv other infos = 0 := fun proposed other infos => by
    induction infos with
    | nil => rfl
    | cons info rest ih => simp [cpiLamportsSumDedup, readonly info, ih]
  have increase : ∀ infos : List CpiAccountInfo, cpiTotalDataIncrease mem mem inv infos = 0 := fun infos => by
    induction infos with
    | nil => rfl
    | cons info rest ih => simp [cpiTotalDataIncrease, readonly info, ih]
  refine ⟨mem, ite_eq_left shown.program, lens, ?_, ?_⟩
  · unfold cpiLamportsBalanced
    simp [sum]
  · rw [increase]
    exact Nat.zero_le _

private def account (key holder : Pubkey) (data : List UInt8) (executable : Bool := false) : ChainAcct :=
  { key, owner := holder, lamports := 1, data := ByteArray.mk data.toArray, executable }

/-- The pool with `due` rewards, its address, two accounts that the epoch does not use, and the called program. -/
private def holdings (due : UInt64) : List ChainAcct :=
  [account pool programId (u64ToLeBytes 5 ++ u64ToLeBytes due ++ u64ToLeBytes 0 ++ [255] ++ List.replicate 7 0),
   account pda ⟨0, 0, 0, 0⟩ [], account vault programId [], account staking programId [],
   account calleeId ⟨2, 0, 0, 0⟩ [] true]

private def chain (due : UInt64) : Chain :=
  { slot := 100
    accts := fun k => (holdings due).find? (·.key == k)
    keysConsistent := fun k a found => by
      have := List.find?_some found
      exact beq_iff_eq.mp this }

private def metas : List TxAccMeta :=
  [{ key := pool, isWritable := true }, { key := pda, isWritable := false }, { key := vault, isWritable := true },
   { key := staking, isWritable := true }, { key := calleeId, isWritable := false }]

private def packet : ByteArray := ByteArray.mk #[2]

/-- The check of the pool's address, as `signedEntry` takes it. -/
def gate : PdaGate (Fin 5) := authority

private def entrypoint : Ptr → SolanaM Unit :=
  Handler.signedEntry gate startEpoch signedPing (fun due _ _ => due != 0)

private def deployment : Deployment :=
  { progId := programId, entrypoint, isOffCurve := fun _ => False, isProgPda := fun _ => False,
    userSigns := fun _ => True, pdaSigns := fun _ => False }

private theorem sized : Handler.WellSized signedPing := by
  refine ⟨by decide, fun _ _ _ => ?_, by decide, fun _ _ _ => ?_, fun _ _ _ => ?_, fun _ h => nomatch h⟩
  · change 1 ≤ 8
    decide
  all_goals
    simp only [signedPing, BoundCpiSpecExt.unsigned]
    decide

/-- The one spec of the epoch, from facts about the pool's account. -/
theorem sat_pool (x : Query.Inputs (Fin 5)) (now : UInt64) (writable : x.writable 0 = true)
    (owner : (x.acct 0).owner = x.pid) (size : (x.acct 0).data.size = 32) (lamports : (x.acct 0).lamports ≠ 0) :
    ∀ p ∈ (startEpoch now).specs, p.2.Sat x p.1 := by
  intro p member
  simp only [startEpoch, List.mem_singleton] at member
  subst member
  refine ⟨fun _ => writable, fun no => (nomatch no), owner, fun _ => ?_, fun _ _ no => (nomatch no),
    fun _ _ no => (nomatch no), fun _ => lamports, fun _ no => (nomatch no)⟩
  change 32 ≤ UInt64.ofNat (x.acct 0).data.size
  rw [size]
  decide

/-- The seeds of the pool's address are within the pool's account. -/
theorem bounded_pool (x : Query.Inputs (Fin 5)) (size : (x.acct 0).data.size = 32) : gate.bounded x := by
  refine ⟨trivial, trivial, ?_, trivial⟩
  change AccountRegion.fits (UInt64.ofNat (x.acct 0).data.size).toNat 0 8
  rw [size]
  decide

/-- The premises of `works_signed` on `chain due`, but for those about the call. -/
private theorem epoch (due : UInt64) (bounds : AgaveTxBounds (chain due) metas [] packet)
    (bounded_ : gate.bounded (trailingInputs (chain due) metas [] packet programId
      (prefixIndex 5 (by decide)) 5))
    (sat : ∀ p ∈ (startEpoch 100).specs, p.2.Sat (trailingInputs (chain due) metas [] packet programId
      (prefixIndex 5 (by decide)) 5) p.1)
    (accepted : gate.matchesPda (trailingInputs (chain due) metas [] packet programId
      (prefixIndex 5 (by decide)) 5) = true)
    (read : (startEpoch 100).read.eval (trailingInputs (chain due) metas [] packet programId
      (prefixIndex 5 (by decide)) 5) = .ok due)
    (can : (due != 0) = true → Handler.CanCall (trailingInputs (chain due) metas [] packet programId
      (prefixIndex 5 (by decide)) 5) [pda] calleeId signedPing due 100 ())
    (key : gate.key.get (trailingInputs (chain due) metas [] packet programId
      (prefixIndex 5 (by decide)) 5) = pda)
    (signerKey : (trailingInputs (chain due) metas [] packet programId (prefixIndex 5 (by decide)) 5).key 1 = pda) :
    ∃ calls c', EntryStep deployment (chain due) (.ours metas [] packet calls) c' ∧
      Handler.Called (trailingInputs (chain due) metas [] packet programId (prefixIndex 5 (by decide)) 5)
        (if (due != 0) = true then some signedPing else none) due 100 () calls := by
  have signed : ExtendedSignerOk deployment.isOffCurve deployment.userSigns deployment.pdaSigns [] :=
    fun _ no => nomatch no
  have done := Handler.works_signed (c := chain due) (ms := metas) (sg := []) (ix := packet) (authority := gate)
    startEpoch (call := signedPing) (when_ := fun due _ _ => due != 0) (dupErr := Err.invalidAccountData)
    (owned := rfl) (unsigned := fun _ _ _ => rfl) (safe _) (bounded _) sized deployment
    (cpi := reader) (linked := []) (returns := fun _ _ => none) (reader_policy _) unlinked_nil rfl signed bounds
    (by decide) (by decide) (by decide) (v := due) (new := ())
    bounded_ accepted sat
    (fun _ no => nomatch no) read rfl
    (fun yes => by
      change Handler.CanCall (trailingInputs (chain due) metas [] packet programId (prefixIndex 5 (by decide)) 5)
        [gate.key.get (trailingInputs (chain due) metas [] packet programId (prefixIndex 5 (by decide)) 5)]
        calleeId signedPing due 100 ()
      rw [key]
      exact can yes)
    (fun _ c₁ _ => by
      have accounts : Handler.calledWith (trailingInputs (chain due) metas [] packet deployment.progId
          (prefixIndex 5 (by decide)) 5) signedPing due (chain due).slot () = [(pda, false, true)] := by
        change [(_, false, true)] = _
        rw [show (trailingInputs (chain due) metas [] packet deployment.progId (prefixIndex 5 (by decide)) 5).key 1 =
          pda from signerKey]
      rw [accounts]
      exact reader_accepts c₁)
  obtain ⟨calls, c', step, called, -⟩ := done
  exact ⟨calls, c', step, called⟩

/-- Rewards are due: the instruction is a step of the transaction model, and it made the signed call. -/
theorem works_due : ∃ made c', EntryStep deployment (chain 40) (.ours metas [] packet [made]) c' := by
  obtain ⟨calls, c', step, called⟩ := epoch 40 (by
      unfold AgaveTxBounds
      decide +kernel) (bounded_pool _ (by decide +kernel))
    (sat_pool _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) rfl
    (fun _ => ⟨by decide +kernel, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩,
      (fun e member wants => by
        obtain rfl := List.mem_singleton.mp member
        exact absurd wants (by decide)),
      (fun e member _ => by
        obtain rfl := List.mem_singleton.mp member
        exact List.mem_singleton.mpr (by decide +kernel))⟩)
    (by decide +kernel) (by decide +kernel)
  obtain ⟨made, one, -⟩ := called
  exact ⟨made, c', one ▸ step⟩

/-- Nothing is due: a step of the transaction model without a call, with no premise about one. -/
theorem works_idle : ∃ c', EntryStep deployment (chain 0) (.ours metas [] packet []) c' := by
  obtain ⟨calls, c', step, called⟩ := epoch 0 (by
      unfold AgaveTxBounds
      decide +kernel) (bounded_pool _ (by decide +kernel))
    (sat_pool _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) rfl (fun no => absurd no (by decide)) (by decide +kernel)
    (by decide +kernel)
  have none_ : calls = [] := called
  exact ⟨c', none_ ▸ step⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.TransactionHandlerSignedWorksTest."

end LeanSVM.Verify.TransactionHandlerSignedWorksTest
