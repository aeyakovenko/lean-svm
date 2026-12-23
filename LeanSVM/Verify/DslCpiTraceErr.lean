import LeanSVM.Verify.Footprint
import LeanSVM.Verify.VerifiedCpiHandler
import LeanSVM.Verify.DslCpiEffect
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.ChainExt

/-!
# LeanSVM.Verify.DslCpiTraceErr
Error-side `cpiTrace` preservation (`PreservesCpiTraceErr` / `PreservesCpiTraceBoth`) for raw
`SolanaM` computations, `sysInvokeSignedC`, SPL/Token-2022 CPI helpers, `Query.CpiUpdate2`,
`VerifiedCpiHandler2`, and `VerifiedCpiEffectHandler`.
Complements `PreservesCpiTrace` (which covers `.ok` paths only) so proving "rejects before any
CPI leaves `cpiTrace` unchanged" (or `post.cpiTrace = []` from empty trace) is a 1-3 line call.
-/
set_option autoImplicit false
namespace LeanSVM.Verify.DslCpiTraceErr
open LeanSVM LeanSVM.Token2022 LeanSVM.Verify LeanSVM.Verify.Query
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslCpiEffect LeanSVM.Verify.DslGenericEntry
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward TxCommitFrame

/-! ### 1. Core Error-Side & Both-Side Predicates -/
/-- `PreservesCpiTraceErr m` asserts that every error path of `m` leaves `cpiTrace` unchanged. -/
def PreservesCpiTraceErr {α : Type} (m : SolanaM α) : Prop :=
  ∀ s e s', m s = .err e s' → s'.cpiTrace = s.cpiTrace
/-- `PreservesCpiTraceBoth m` asserts that both `.ok` and `.err` paths leave `cpiTrace` unchanged. -/
def PreservesCpiTraceBoth {α : Type} (m : SolanaM α) : Prop :=
  PreservesCpiTrace m ∧ PreservesCpiTraceErr m
/-- `PureErr m` asserts that every error path of `m` leaves the entire `SvmState` unchanged. -/
def PureErr {α : Type} (m : SolanaM α) : Prop :=
  ∀ s e s', m s = .err e s' → s' = s
/-- `PureBoth m` asserts that both `.ok` and `.err` paths leave the entire `SvmState` unchanged. -/
def PureBoth {α : Type} (m : SolanaM α) : Prop := PureM m ∧ PureErr m
/-- Typeclass witness for both-side `cpiTrace` preservation (all non-CPI operations). -/
class CpiTraceBothSafe {α : Type} (m : SolanaM α) : Prop where preserves : PreservesCpiTraceBoth m
/-- Typeclass witness for error-side `cpiTrace` preservation (including single-CPI handlers). -/
class CpiTraceErrSafe {α : Type} (m : SolanaM α) : Prop where preservesErr : PreservesCpiTraceErr m
instance (priority := 100) cpiTraceErrSafe_of_both {α : Type} (m : SolanaM α)
    [h : CpiTraceBothSafe m] : CpiTraceErrSafe m := ⟨h.preserves.2⟩
theorem PureErr.preservesCpiTraceErr {α : Type} {m : SolanaM α} (hp : PureErr m) :
    PreservesCpiTraceErr m := fun s e s' h => congrArg SvmState.cpiTrace (hp s e s' h)
theorem PureBoth.preservesCpiTraceBoth {α : Type} {m : SolanaM α} (hp : PureBoth m) :
    PreservesCpiTraceBoth m := ⟨PreservesCpiTrace.of_pureM hp.1, hp.2.preservesCpiTraceErr⟩

/-! ### 2. Compositional Rules (`PureBoth`, `PreservesCpiTraceErr`, `PreservesCpiTraceBoth`) -/
namespace PureBoth
theorem pure {α : Type} (a : α) : PureBoth (Pure.pure a : SolanaM α) :=
  ⟨PureM.pure a, fun _ _ _ h => by cases h⟩
theorem solanaPure {α : Type} (a : α) : PureBoth (SolanaM.pure a) :=
  ⟨PureM.solanaPure a, fun _ _ _ h => by cases h⟩
theorem fail {α : Type} (code : UInt64) : PureBoth (SolanaM.fail code : SolanaM α) :=
  ⟨PureM.fail code, fun _ _ _ h => (SvmStep.err.inj h).2.symm⟩
theorem require (cond : Bool) (code : UInt64) : PureBoth (SolanaM.require cond code) := by
  refine ⟨PureM.require cond code, fun s e s' h => ?_⟩
  unfold SolanaM.require at h
  cases cond
  · exact (SvmStep.err.inj h).2.symm
  · cases h
theorem bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : PureBoth m) (hf : ∀ a, PureBoth (f a)) : PureBoth (m >>= f) := by
  refine ⟨PureM.bind hm.1 (fun a => (hf a).1), fun s e s' h => ?_⟩
  change SolanaM.bind m f s = .err e s' at h
  unfold SolanaM.bind at h
  cases hM : m s with
  | err _ _ => rw [hM] at h
               cases h
               exact hm.2 s e s' hM
  | ok a s1 => rw [hM] at h
               rw [hm.1 s a s1 hM] at h
               exact (hf a).2 s e s' h
theorem seqRight {α β : Type} {m : SolanaM α} {n : SolanaM β}
    (hm : PureBoth m) (hn : PureBoth n) : PureBoth (m >>= fun _ => n) := bind hm (fun _ => hn)
theorem ite {α : Type} (c : Prop) [Decidable c] {t e : SolanaM α}
    (ht : c → PureBoth t) (he : ¬ c → PureBoth e) : PureBoth (if c then t else e) := by
  refine ⟨PureM.ite c (fun h => (ht h).1) (fun h => (he h).1), fun s code s' h => ?_⟩
  by_cases hc : c
  · exact (ht hc).2 s code s' (by simpa [hc] using h)
  · exact (he hc).2 s code s' (by simpa [hc] using h)
theorem dite {α : Type} (c : Prop) [Decidable c] {t : c → SolanaM α} {e : ¬ c → SolanaM α}
    (ht : ∀ hc, PureBoth (t hc)) (he : ∀ hnc, PureBoth (e hnc)) :
    PureBoth (if hc : c then t hc else e hc) := by
  refine ⟨PureM.dite c (fun h => (ht h).1) (fun h => (he h).1), fun s code s' h => ?_⟩
  by_cases hc : c
  · exact (ht hc).2 s code s' (by simpa [hc] using h)
  · exact (he hc).2 s code s' (by simpa [hc] using h)
theorem rawLoadU8 (p : Ptr) : PureBoth (LeanSVM.rawLoadU8 p) := ⟨PureM.rawLoadU8 p, fun _ _ _ h => by cases h⟩
theorem rawLoadU16 (p : Ptr) : PureBoth (LeanSVM.rawLoadU16 p) := ⟨PureM.rawLoadU16 p, fun _ _ _ h => by cases h⟩
theorem rawLoadU32 (p : Ptr) : PureBoth (LeanSVM.rawLoadU32 p) := ⟨PureM.rawLoadU32 p, fun _ _ _ h => by cases h⟩
theorem rawLoadU64 (p : Ptr) : PureBoth (LeanSVM.rawLoadU64 p) := ⟨PureM.rawLoadU64 p, fun _ _ _ h => by cases h⟩
theorem loadU8 (p : Ptr) (off : UInt64 := 0) : PureBoth (LeanSVM.loadU8 p off) := rawLoadU8 (p + off)
theorem loadU16 (p : Ptr) (off : UInt64 := 0) : PureBoth (LeanSVM.loadU16 p off) := rawLoadU16 (p + off)
theorem loadU32 (p : Ptr) (off : UInt64 := 0) : PureBoth (LeanSVM.loadU32 p off) := rawLoadU32 (p + off)
theorem loadU64 (p : Ptr) (off : UInt64 := 0) : PureBoth (LeanSVM.loadU64 p off) := rawLoadU64 (p + off)
theorem checkedAdd64 (a b : UInt64) : PureBoth (LeanSVM.checkedAdd64 a b) := bind (require _ _) fun _ => pure _
theorem checkedSub64 (a b err : UInt64) : PureBoth (LeanSVM.checkedSub64 a b err) := bind (require _ _) fun _ => pure _
theorem checkedMul64 (a b : UInt64) : PureBoth (LeanSVM.checkedMul64 a b) :=
  ite _ (fun _ => pure _) (fun _ => bind (require _ _) fun _ => pure _)
theorem pubkeyEq (p1 p2 : Ptr) : PureBoth (LeanSVM.pubkeyEq p1 p2) := by
  unfold LeanSVM.pubkeyEq
  exact bind (rawLoadU64 _) fun _ => bind (rawLoadU64 _) fun _ =>
    ite _ (fun _ => pure _) (fun _ => bind (rawLoadU64 _) fun _ => bind (rawLoadU64 _) fun _ =>
      ite _ (fun _ => pure _) (fun _ => bind (rawLoadU64 _) fun _ => bind (rawLoadU64 _) fun _ =>
        ite _ (fun _ => pure _) (fun _ => bind (rawLoadU64 _) fun _ => bind (rawLoadU64 _) fun _ => pure _)))
theorem keyIsSplToken (key : Ptr) : PureBoth (Token2022.keyIsSplToken key) :=
  bind (loadU64 key 0) fun _ => bind (loadU64 key 8) fun _ =>
    bind (loadU64 key 16) fun _ => bind (loadU64 key 24) fun _ => pure _
theorem keyIsToken2022 (key : Ptr) : PureBoth (Token2022.keyIsToken2022 key) :=
  bind (loadU64 key 0) fun _ => bind (loadU64 key 8) fun _ =>
    bind (loadU64 key 16) fun _ => bind (loadU64 key 24) fun _ => pure _
theorem isSigner (acc : AccountView) : PureBoth (AccountView.isSigner acc) := bind (rawLoadU8 _) fun _ => pure _
theorem isWritable (acc : AccountView) : PureBoth (AccountView.isWritable acc) := bind (rawLoadU8 _) fun _ => pure _
theorem isExecutable (acc : AccountView) : PureBoth (AccountView.isExecutable acc) := bind (rawLoadU8 _) fun _ => pure _
theorem dataLen (acc : AccountView) : PureBoth (AccountView.dataLen acc) := rawLoadU64 _
theorem requireNonDup (acc : AccountView) (err : UInt64 := Err.invalidAccountData) :
    PureBoth (AccountView.requireNonDup acc err) := bind (rawLoadU8 _) fun _ => require _ _
theorem requireSigner (acc : AccountView) (err : UInt64 := Err.missingRequiredSignature) :
    PureBoth (AccountView.requireSigner acc err) := bind (isSigner acc) fun _ => require _ _
theorem requireWritable (acc : AccountView) (err : UInt64 := Err.invalidAccountData) :
    PureBoth (AccountView.requireWritable acc err) := bind (isWritable acc) fun _ => require _ _
theorem nextCursor (acc : AccountView) : PureBoth (AccountView.nextCursor acc) :=
  bind (rawLoadU8 _) fun _ => ite _ (fun _ => bind (rawLoadU64 _) fun _ => pure _) (fun _ => pure _)
theorem numAccounts (input : Ptr) : PureBoth (Input.numAccounts input) := rawLoadU64 input
theorem skipAccounts (cur count : UInt64) : PureBoth (Input.skipAccounts cur count) := by
  refine ⟨PureM.skipAccounts cur count, ?_⟩
  suffices h : ∀ (n : Nat) (c cur0 : UInt64), c.toNat = n → PureErr (Input.skipAccounts cur0 c) from
    h count.toNat count cur rfl
  intro n
  induction n with
  | zero =>
    intro c cur0 h0 s e s' hErr
    rw [Input.skipAccounts] at hErr
    have hz : c = 0 := by
      cases c with | ofBitVec bv => cases bv with | ofFin f => rw [show f = ⟨0, by decide⟩ from Fin.ext h0]
                                                               rfl
    simp only [hz, ↓reduceDIte] at hErr
    cases hErr
  | succ k ih =>
    intro c cur0 hk s e s' hErr
    rw [Input.skipAccounts] at hErr
    have hnz : c ≠ 0 := fun h0 => by
      rw [h0] at hk
      cases hk
    simp only [hnz, ↓reduceDIte] at hErr
    change SolanaM.bind (AccountView.nextCursor cur0) (fun nxt => Input.skipAccounts nxt (c - 1)) s = .err e s' at hErr
    unfold SolanaM.bind at hErr
    cases hN : AccountView.nextCursor cur0 s with
    | err _ _ => rw [hN] at hErr
                 cases hErr
                 exact (nextCursor cur0).2 s e s' hN
    | ok nxt s1 =>
      rw [hN] at hErr
      rw [(nextCursor cur0).1 s nxt s1 hN] at hErr
      have h1n : (1 : UInt64).toNat = 1 := rfl
      have h1 : (1 : UInt64) ≤ c := UInt64.le_iff_toNat_le.mpr (by omega)
      exact ih (c - 1) nxt (by rw [UInt64.toNat_sub_of_le c 1 h1]
                               omega) s e s' hErr
theorem parseSlotsStrict (k : Nat) (cur : Ptr) (dupErr : UInt64) :
    PureBoth (VerifiedHandler.parseSlotsStrict k cur dupErr) := by
  induction k generalizing cur with
  | zero => exact pure _
  | succ k ih =>
    exact bind (requireNonDup cur dupErr) fun _ => bind (nextCursor cur) fun next => bind (ih next) fun _ => pure _
theorem parsePrefixStrict (n : Nat) (input : Ptr) (dupErr : UInt64 := Err.invalidAccountData) :
    PureBoth (VerifiedHandler.parsePrefixStrict n input dupErr) :=
  bind (numAccounts input) fun _ => bind (require _ _) fun _ =>
    bind (parseSlotsStrict n _ dupErr) fun _ => bind (skipAccounts _ _) fun _ => bind (rawLoadU64 _) fun _ => pure _
theorem parsePrefixFlat (n : Nat) (input : Ptr) (dupErr : UInt64 := Err.invalidAccountData) :
    PureBoth (DslGenericEntry.parsePrefixFlat n input dupErr) := by
  rw [parsePrefixFlat_eq_parsePrefixStrict n input dupErr]
  exact parsePrefixStrict n input dupErr
theorem requirePubkeyEq (acc : AccountView) (expected : Pubkey) (err : UInt64 := Err.incorrectProgramId) :
    PureBoth (DslCpiEffect.requirePubkeyEq acc expected err) :=
  bind (loadU64 _ 0) fun _ => bind (loadU64 _ 8) fun _ =>
    bind (loadU64 _ 16) fun _ => bind (loadU64 _ 24) fun _ => require _ _
theorem tokenPrograms_check (t : VerifiedCpiHandler.TokenPrograms) (tokProg : AccountView) :
    PureBoth (t.check tokProg) := by
  constructor
  · intro s a s' h
    rw [t.check_eq] at h
    split at h
    · exact (SvmStep.ok.inj h).2.symm
    · cases h
  · intro s e s' h
    rw [t.check_eq] at h
    split at h
    · cases h
    · exact (SvmStep.err.inj h).2.symm
theorem requireTokenAccount2022 (acc tokProg : AccountView)
    (ownerErr : UInt64 := Err.illegalOwner) (lenErr : UInt64 := Err.invalidAccountData) :
    PureBoth (DslCpiEffect.requireTokenAccount2022 acc tokProg ownerErr lenErr) :=
  bind (pubkeyEq _ _) fun _ => bind (require _ _) fun _ => bind (dataLen _) fun _ =>
    ite _ (fun _ => pure _) (fun _ => bind (keyIsToken2022 _) fun _ => bind (require _ _) fun _ =>
      bind (require _ _) fun _ => bind (loadU8 _ _) fun _ => require _ _)
theorem scanExtensions (dataPtr remaining cursor found : UInt64) (selector : UInt32) :
    PureBoth (Token2022.scanExtensions dataPtr remaining cursor found selector) := by
  suffices h : ∀ (n : Nat) (rem cur fnd : UInt64), rem.toNat = n →
      PureBoth (Token2022.scanExtensions dataPtr rem cur fnd selector) from h remaining.toNat remaining cursor found rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro rem cur fnd hN
    rw [Token2022.scanExtensions]
    refine ite _ (fun _ => pure _) (fun _ => ite _ (fun _ => bind (loadU8 _ _) fun _ =>
      bind (require _ _) fun _ => pure _) (fun _ => bind (loadU16 _ _) fun _ =>
      ite _ (fun _ => pure _) (fun _ => bind (require _ _) fun _ =>
      dite _ (fun h4 => bind (loadU16 _ _) fun sz => dite _ (fun hSz =>
        bind (require _ _) fun _ => ih (rem - 4 - sz.toUInt64).toNat (by
          rw [UInt64.toNat_sub_of_le _ _ hSz, UInt64.toNat_sub_of_le _ _ h4]
          have h4n : (4 : UInt64).toNat = 4 := rfl
          have hRem := UInt64.le_iff_toNat_le.mp h4
          omega) _ _ _ rfl) (fun _ => fail _)) (fun _ => fail _))))
theorem scanAccountExtensions (dataPtr dataLen : UInt64) (selector : UInt32) :
    PureBoth (Token2022.scanAccountExtensions dataPtr dataLen selector) :=
  bind (require _ _) fun _ => scanExtensions _ _ _ _ _
theorem findExtensionOffset (dataPtr dataLen : UInt64) (targetType : UInt16) :
    PureBoth (Token2022.findExtensionOffset dataPtr dataLen targetType) :=
  ite _ (fun _ => pure _) (fun _ => scanAccountExtensions _ _ _)
theorem requireCollateralMint (mint tokProg : AccountView) (decimals : UInt8)
    (allowKyc : Bool) (ownerErr lenErr uninitErr paramErr : UInt64) :
    PureBoth (Token2022.requireCollateralMint mint tokProg decimals allowKyc
      ownerErr lenErr uninitErr paramErr) := by
  unfold Token2022.requireCollateralMint
  refine bind (pubkeyEq _ _) fun _ => bind (require _ _) fun _ => bind (dataLen _) fun _ => ?_
  have hTail : PureBoth (do
      SolanaM.require ((← LeanSVM.loadU8 (AccountView.dataPtr mint) 45) == 1) uninitErr
      SolanaM.require ((← LeanSVM.loadU8 (AccountView.dataPtr mint) 44) == decimals) paramErr
      if !allowKyc then SolanaM.require ((← LeanSVM.loadU32 (AccountView.dataPtr mint) 46) == 0) paramErr
      else Pure.pure ()) :=
    bind (loadU8 _ _) fun _ => bind (require _ _) fun _ => bind (loadU8 _ _) fun _ =>
    bind (require _ _) fun _ => ite _ (fun _ => bind (loadU32 _ _) fun _ => require _ _) (fun _ => pure _)
  exact ite _ (fun _ => hTail) (fun _ =>
    bind (keyIsToken2022 _) fun _ => bind (require _ _) fun _ => bind (require _ _) fun _ =>
    bind (loadU8 _ _) fun _ => bind (require _ _) fun _ => bind (scanAccountExtensions _ _ _) fun _ => hTail)
theorem requireSafeCollateralMint (mint tokProg : AccountView) (decimals : UInt8) (allowKyc : Bool)
    (ownerErr lenErr uninitErr paramErr : UInt64) :
    PureBoth (DslCpiEffect.requireSafeCollateralMint mint tokProg decimals allowKyc
      ownerErr lenErr uninitErr paramErr) :=
  bind (requireCollateralMint _ _ _ _ _ _ _ _) fun _ =>
    bind (dataLen _) fun _ => bind (findExtensionOffset _ _ _) fun _ => require _ _
theorem scalarRun {α : Type} (v : Query.Scalar α) : PureBoth v.run := by
  refine ⟨fun s a s' h => ?_, fun s e s' h => ?_⟩
  · rw [v.valid s] at h
    cases hEv : v.eval with
    | error _ => exact nomatch (hEv ▸ h)
    | ok _ => exact (SvmStep.ok.inj (hEv ▸ h)).2.symm
  · rw [v.valid s] at h
    cases hEv : v.eval with
    | error _ => exact (SvmStep.err.inj (hEv ▸ h)).2.symm
    | ok _ => exact nomatch (hEv ▸ h)
end PureBoth

namespace PreservesCpiTraceErr
theorem pure {α : Type} (a : α) : PreservesCpiTraceErr (Pure.pure a : SolanaM α) :=
  (PureBoth.pure a).2.preservesCpiTraceErr
theorem fail {α : Type} (code : UInt64) : PreservesCpiTraceErr (SolanaM.fail code : SolanaM α) :=
  (PureBoth.fail code).2.preservesCpiTraceErr
theorem require (cond : Bool) (code : UInt64) : PreservesCpiTraceErr (SolanaM.require cond code) :=
  (PureBoth.require cond code).2.preservesCpiTraceErr
/-- If `m` preserves `cpiTrace` on both `.ok` and `.err`, and `f a` preserves `cpiTrace` on `.err`,
    then `m >>= f` preserves `cpiTrace` on `.err`. -/
theorem bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : PreservesCpiTraceBoth m) (hf : ∀ a, PreservesCpiTraceErr (f a)) :
    PreservesCpiTraceErr (m >>= f) := by
  intro s e s' h
  change SolanaM.bind m f s = .err e s' at h
  unfold SolanaM.bind at h
  cases hM : m s with
  | err _ _ => rw [hM] at h
               cases h
               exact hm.2 s e s' hM
  | ok a s1 => rw [hM] at h
               exact (hf a s1 e s' h).trans (hm.1 s a s1 hM)
theorem seqRight {α β : Type} {m : SolanaM α} {n : SolanaM β}
    (hm : PreservesCpiTraceBoth m) (hn : PreservesCpiTraceErr n) :
    PreservesCpiTraceErr (m >>= fun _ => n) := bind hm (fun _ => hn)
theorem ite {α : Type} (c : Prop) [Decidable c] {t e : SolanaM α}
    (ht : c → PreservesCpiTraceErr t) (he : ¬ c → PreservesCpiTraceErr e) :
    PreservesCpiTraceErr (if c then t else e) := by
  intro s code s' h
  by_cases hc : c
  · exact ht hc s code s' (by simpa [hc] using h)
  · exact he hc s code s' (by simpa [hc] using h)
theorem cond {α : Type} (b : Bool) {t e : SolanaM α}
    (ht : b = true → PreservesCpiTraceErr t) (he : b = false → PreservesCpiTraceErr e) :
    PreservesCpiTraceErr (if b then t else e) :=
  ite (b = true) ht (fun h => he (Bool.eq_false_iff.mpr h))
/-- Left-rejection rule (`rejects_before_cpi`): when pre-CPI guard `m` fails, `m >>= cpiTail`
    rejects with the same error and unchanged `cpiTrace` for ANY continuation `cpiTail`. -/
theorem bind_err_left {α β : Type} {m : SolanaM α} {cpiTail : α → SolanaM β}
    {s s' : SvmState} {e : UInt64} (hm : PreservesCpiTraceErr m) (hErr : m s = .err e s') :
    (m >>= cpiTail) s = .err e s' ∧ s'.cpiTrace = s.cpiTrace :=
  ⟨by change SolanaM.bind m cpiTail s = .err e s'
      simp only [SolanaM.bind, hErr], hm s e s' hErr⟩
abbrev rejects_before_cpi := @bind_err_left
/-- Right-rejection rule: when `m` succeeds without CPI and `f a` rejects while preserving
    `cpiTrace` on error, `m >>= f` rejects with unchanged `cpiTrace`. -/
theorem bind_err_right {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {s s1 s' : SvmState} {a : α} {e : UInt64} (hm : PreservesCpiTrace m)
    (hf : PreservesCpiTraceErr (f a)) (hOk : m s = .ok a s1) (hErr : f a s1 = .err e s') :
    (m >>= f) s = .err e s' ∧ s'.cpiTrace = s.cpiTrace :=
  ⟨by change SolanaM.bind m f s = .err e s'
      simp only [SolanaM.bind, hOk, hErr], (hf s1 e s' hErr).trans (hm s a s1 hOk)⟩
theorem require_err_cpiTrace {β : Type} {cond : Bool} {code : UInt64} {cpiTail : Unit → SolanaM β}
    {s s' : SvmState} {e : UInt64} (hFalse : cond = false)
    (hErr : (SolanaM.require cond code >>= cpiTail) s = .err e s') :
    e = code ∧ s' = s ∧ s'.cpiTrace = s.cpiTrace := by
  have h1 : SolanaM.require cond code s = .err code s := by simp [SolanaM.require, SolanaM.fail, hFalse]
  rw [(bind_err_left (require cond code) h1 (cpiTail := cpiTail)).1] at hErr
  exact ⟨(SvmStep.err.inj hErr).1.symm, (SvmStep.err.inj hErr).2.symm,
    congrArg SvmState.cpiTrace (SvmStep.err.inj hErr).2.symm⟩
theorem when_err_cpiTrace {α : Type} {cond : Bool} {code : UInt64} {cpiTail : SolanaM α}
    {s s' : SvmState} {e : UInt64} (hFalse : cond = false)
    (hErr : (if cond then cpiTail else SolanaM.fail code) s = .err e s') :
    e = code ∧ s' = s ∧ s'.cpiTrace = s.cpiTrace := by
  simp only [hFalse, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at hErr
  exact ⟨(SvmStep.err.inj hErr).1.symm, (SvmStep.err.inj hErr).2.symm,
    congrArg SvmState.cpiTrace (SvmStep.err.inj hErr).2.symm⟩
theorem eq_nil {α : Type} {m : SolanaM α} (hm : PreservesCpiTraceErr m)
    {s s' : SvmState} {e : UInt64} (hEmpty : s.cpiTrace = []) (hErr : m s = .err e s') :
    s'.cpiTrace = [] := (hm s e s' hErr).trans hEmpty
end PreservesCpiTraceErr

namespace PreservesCpiTraceBoth
theorem pure {α : Type} (a : α) : PreservesCpiTraceBoth (Pure.pure a : SolanaM α) :=
  (PureBoth.pure a).preservesCpiTraceBoth
theorem fail {α : Type} (code : UInt64) : PreservesCpiTraceBoth (SolanaM.fail code : SolanaM α) :=
  (PureBoth.fail code).preservesCpiTraceBoth
theorem require (cond : Bool) (code : UInt64) : PreservesCpiTraceBoth (SolanaM.require cond code) :=
  (PureBoth.require cond code).preservesCpiTraceBoth
theorem bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : PreservesCpiTraceBoth m) (hf : ∀ a, PreservesCpiTraceBoth (f a)) :
    PreservesCpiTraceBoth (m >>= f) :=
  ⟨PreservesCpiTrace.bind hm.1 (fun a => (hf a).1), PreservesCpiTraceErr.bind hm (fun a => (hf a).2)⟩
theorem seqRight {α β : Type} {m : SolanaM α} {n : SolanaM β}
    (hm : PreservesCpiTraceBoth m) (hn : PreservesCpiTraceBoth n) :
    PreservesCpiTraceBoth (m >>= fun _ => n) := bind hm (fun _ => hn)
theorem ite {α : Type} (c : Prop) [Decidable c] {t e : SolanaM α}
    (ht : c → PreservesCpiTraceBoth t) (he : ¬ c → PreservesCpiTraceBoth e) :
    PreservesCpiTraceBoth (if c then t else e) :=
  ⟨PreservesCpiTrace.ite c (fun h => (ht h).1) (fun h => (he h).1),
   PreservesCpiTraceErr.ite c (fun h => (ht h).2) (fun h => (he h).2)⟩
theorem rawStoreU8 (p : Ptr) (v : UInt8) : PreservesCpiTraceBoth (LeanSVM.rawStoreU8 p v) :=
  ⟨PreservesCpiTrace.rawStoreU8 p v, fun _ _ _ h => by cases h⟩
theorem rawStoreU16 (p : Ptr) (v : UInt16) : PreservesCpiTraceBoth (LeanSVM.rawStoreU16 p v) :=
  ⟨PreservesCpiTrace.rawStoreU16 p v, fun _ _ _ h => by cases h⟩
theorem rawStoreU32 (p : Ptr) (v : UInt32) : PreservesCpiTraceBoth (LeanSVM.rawStoreU32 p v) :=
  ⟨PreservesCpiTrace.rawStoreU32 p v, fun _ _ _ h => by cases h⟩
theorem rawStoreU64 (p v : UInt64) : PreservesCpiTraceBoth (LeanSVM.rawStoreU64 p v) :=
  ⟨PreservesCpiTrace.rawStoreU64 p v, fun _ _ _ h => by cases h⟩
theorem storeU8 (p off : UInt64) (v : UInt8) : PreservesCpiTraceBoth (LeanSVM.storeU8 p off v) := rawStoreU8 _ v
theorem storeU16 (p off : UInt64) (v : UInt16) : PreservesCpiTraceBoth (LeanSVM.storeU16 p off v) := rawStoreU16 _ v
theorem storeU32 (p off : UInt64) (v : UInt32) : PreservesCpiTraceBoth (LeanSVM.storeU32 p off v) := rawStoreU32 _ v
theorem storeU64 (p off v : UInt64) : PreservesCpiTraceBoth (LeanSVM.storeU64 p off v) := rawStoreU64 _ v
theorem stackAlloc (sz : UInt64) : PreservesCpiTraceBoth (LeanSVM.stackAlloc sz) :=
  ⟨PreservesCpiTrace.stackAlloc sz, fun _ _ _ h => by cases h⟩
theorem getClock (outPtr : UInt64) : PreservesCpiTraceBoth (LeanSVM.getClock outPtr) := by
  have hBoth : ∀ s, (∀ a s', sysGetClock outPtr s = .ok a s' → s'.cpiTrace = s.cpiTrace) ∧
      (∀ e s', sysGetClock outPtr s = .err e s' → s'.cpiTrace = s.cpiTrace) := fun s => by
    unfold sysGetClock
    split
    · exact ⟨fun _ _ h => congrArg SvmState.cpiTrace (SvmStep.ok.inj h).2.symm, fun _ _ h => (nomatch h)⟩
    · split
      · exact ⟨fun _ _ h => (nomatch h), fun _ _ h => congrArg SvmState.cpiTrace (SvmStep.err.inj h).2.symm⟩
      · exact ⟨fun _ _ h => by
          cases h
          simp [writeU64_cpiTrace], fun _ _ h => (nomatch h)⟩
  exact ⟨fun s => (hBoth s).1, fun s => (hBoth s).2⟩
theorem getClockSlot : PreservesCpiTraceBoth LeanSVM.getClockSlot :=
  bind (stackAlloc 40) fun buf => bind (getClock buf) fun _ =>
    bind (require _ _) fun _ => (PureBoth.rawLoadU64 buf).preservesCpiTraceBoth
theorem setReturnData (bytesPtr len : UInt64) : PreservesCpiTraceBoth (LeanSVM.setReturnData bytesPtr len) :=
  ⟨PreservesCpiTrace.setReturnData bytesPtr len, fun s _ s' h => by
    unfold LeanSVM.setReturnData sysSetReturnData at h
    split at h
    · exact congrArg SvmState.cpiTrace (SvmStep.err.inj h).2.symm
    · cases h⟩
theorem wordStores_err {p : Ptr} {fs : Contract.Words} {tail : SolanaM Unit}
    (hTail : PreservesCpiTraceErr tail) : PreservesCpiTraceErr (LeanSVM.wordStores p fs tail) := by
  induction fs with
  | nil => exact hTail
  | cons f _ ih => exact PreservesCpiTraceErr.bind (storeU64 p f.1 f.2) (fun _ => ih)
theorem writesEmit_err (w : LeanSVM.Writes) (p : Ptr) {tail : SolanaM Unit}
    (hTail : PreservesCpiTraceErr tail) : PreservesCpiTraceErr (w.emit p tail) := fun s e s' h =>
  wordStores_err hTail s e s' (w.valid p tail ▸ h)
theorem writeMeta (metaPtr : Ptr) (acc : AccountView) (writable signer : UInt8) :
    PreservesCpiTraceBoth (CPI.writeMeta metaPtr acc writable signer) :=
  bind (storeU64 _ _ _) fun _ => bind (storeU8 _ _ _) fun _ => storeU8 _ _ _
theorem writeAccountInfo (infoPtr : Ptr) (acc : AccountView) :
    PreservesCpiTraceBoth (CPI.writeAccountInfo infoPtr acc) :=
  bind (PureBoth.dataLen acc).preservesCpiTraceBoth fun _ => bind (PureBoth.rawLoadU8 _).preservesCpiTraceBoth fun _ =>
  bind (PureBoth.rawLoadU8 _).preservesCpiTraceBoth fun _ => bind (PureBoth.rawLoadU8 _).preservesCpiTraceBoth fun _ =>
  bind (storeU64 _ _ _) fun _ => bind (storeU64 _ _ _) fun _ => bind (storeU64 _ _ _) fun _ =>
  bind (storeU64 _ _ _) fun _ => bind (storeU64 _ _ _) fun _ => bind (storeU64 _ _ _) fun _ =>
  bind (storeU8 _ _ _) fun _ => bind (storeU8 _ _ _) fun _ => storeU8 _ _ _
theorem writeInstruction (ixPtr progKeyPtr metasPtr numMetas dataPtr dataLen : UInt64) :
    PreservesCpiTraceBoth (CPI.writeInstruction ixPtr progKeyPtr metasPtr numMetas dataPtr dataLen) :=
  bind (storeU64 _ _ _) fun _ => bind (storeU64 _ _ _) fun _ =>
    bind (storeU64 _ _ _) fun _ => bind (storeU64 _ _ _) fun _ => storeU64 _ _ _
end PreservesCpiTraceBoth

/-! ### 3. `sysInvokeSignedC`, SPL / Token-2022 CPI, and `CpiEffect` Error-Side Preservation -/

theorem sysInvokeSignedC_err_state (ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64)
    {s s' : SvmState} {e : UInt64}
    (hErr : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .err e s') : s' = s := by
  unfold sysInvokeSignedC at hErr
  split at hErr
  · exact (SvmStep.err.inj hErr).2.symm
  · dsimp only at hErr
    split at hErr
    · exact (SvmStep.err.inj hErr).2.symm
    · split at hErr
      · exact (SvmStep.err.inj hErr).2.symm
      · split at hErr
        · exact (SvmStep.err.inj hErr).2.symm
        · split at hErr
          · exact (SvmStep.err.inj hErr).2.symm
          · split at hErr
            · exact (SvmStep.err.inj hErr).2.symm
            · split at hErr
              · exact (SvmStep.err.inj hErr).2.symm
              · cases hErr
theorem sysInvokeSignedC_err_cpiTrace (ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64) :
    PreservesCpiTraceErr (sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen) :=
  fun _ _ _ h => congrArg SvmState.cpiTrace (sysInvokeSignedC_err_state _ _ _ _ _ h)
theorem sysInvokeSignedC_ok_rc_zero (ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64)
    {s s' : SvmState} {rc : UInt64}
    (hOk : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok rc s') : rc = 0 := by
  unfold sysInvokeSignedC at hOk
  split at hOk
  · cases hOk
  · dsimp only at hOk
    split at hOk
    · cases hOk
    · split at hOk
      · cases hOk
      · split at hOk
        · cases hOk
        · split at hOk
          · cases hOk
          · split at hOk
            · cases hOk
            · split at hOk
              · cases hOk
              · exact (SvmStep.ok.inj hOk).1.symm
theorem sysInvokeSignedC_checked_err_cpiTrace (ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64) :
    PreservesCpiTraceErr (do
      let rc ← sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen
      SolanaM.require (rc == 0) rc) := by
  intro s e s' h
  change SolanaM.bind (sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen)
    (fun rc => SolanaM.require (rc == 0) rc) s = .err e s' at h
  unfold SolanaM.bind at h
  cases hSys : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s with
  | err _ _ => rw [hSys] at h
               cases h
               exact sysInvokeSignedC_err_cpiTrace _ _ _ _ _ s e s' hSys
  | ok rc _ =>
    rw [hSys] at h
    have hZero : rc = 0 := sysInvokeSignedC_ok_rc_zero _ _ _ _ _ hSys
    subst hZero
    simp [SolanaM.require] at h
    cases h
private theorem bErr {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : PreservesCpiTraceBoth m) (hf : ∀ a, PreservesCpiTraceErr (f a)) :
    PreservesCpiTraceErr (m >>= f) := PreservesCpiTraceErr.bind hm hf
private theorem transferChecked_body_err_cpiTrace (tokProg : AccountView) (accs4Ptr : Ptr)
    (amount : UInt64) (decimals : UInt8) (signersPtr : Ptr) :
    PreservesCpiTraceErr (do
      let source ← loadU64 accs4Ptr 0
      let mint ← loadU64 accs4Ptr 8
      let dest ← loadU64 accs4Ptr 16
      let authority ← loadU64 accs4Ptr 24
      let buf ← stackAlloc 344
      let metas := buf + 40
      let infos := buf + 104
      let data := buf + 328
      storeU8 data 0 12
      storeU64 data 1 amount
      storeU8 data 9 decimals
      CPI.writeMeta metas source 1 0
      CPI.writeMeta (metas + 16) mint 0 0
      CPI.writeMeta (metas + 32) dest 1 0
      CPI.writeMeta (metas + 48) authority 0 1
      CPI.writeAccountInfo infos source
      CPI.writeAccountInfo (infos + 56) mint
      CPI.writeAccountInfo (infos + 112) dest
      CPI.writeAccountInfo (infos + 168) authority
      CPI.writeInstruction buf (AccountView.keyPtr tokProg) metas 4 data 10
      let signersLen : UInt64 := if signersPtr == 0 then 0 else 1
      let rc ← sysInvokeSignedC buf infos 4 signersPtr signersLen
      SolanaM.require (rc == 0) rc) :=
  let l := fun o => (PureBoth.loadU64 accs4Ptr o).preservesCpiTraceBoth
  bErr (l 0) fun _ => bErr (l 8) fun _ => bErr (l 16) fun _ => bErr (l 24) fun _ =>
  bErr (PreservesCpiTraceBoth.stackAlloc 344) fun _ => bErr (PreservesCpiTraceBoth.storeU8 _ _ _) fun _ =>
  bErr (PreservesCpiTraceBoth.storeU64 _ _ _) fun _ => bErr (PreservesCpiTraceBoth.storeU8 _ _ _) fun _ =>
  bErr (PreservesCpiTraceBoth.writeMeta _ _ _ _) fun _ => bErr (PreservesCpiTraceBoth.writeMeta _ _ _ _) fun _ =>
  bErr (PreservesCpiTraceBoth.writeMeta _ _ _ _) fun _ => bErr (PreservesCpiTraceBoth.writeMeta _ _ _ _) fun _ =>
  bErr (PreservesCpiTraceBoth.writeAccountInfo _ _) fun _ => bErr (PreservesCpiTraceBoth.writeAccountInfo _ _) fun _ =>
  bErr (PreservesCpiTraceBoth.writeAccountInfo _ _) fun _ => bErr (PreservesCpiTraceBoth.writeAccountInfo _ _) fun _ =>
  bErr (PreservesCpiTraceBoth.writeInstruction _ _ _ _ _ _) fun _ => sysInvokeSignedC_checked_err_cpiTrace _ _ _ _ _
theorem tokenTransferChecked_err_cpiTrace (tokenProg source mint dest authority : AccountView)
    (amount : UInt64) (decimals : UInt8) :
    PreservesCpiTraceErr (CPI.tokenTransferChecked tokenProg source mint dest authority amount decimals) := by
  unfold CPI.tokenTransferChecked
  refine bErr (PreservesCpiTraceBoth.stackAlloc 32) fun accs4 => bErr (PreservesCpiTraceBoth.storeU64 _ _ _) fun _ =>
    bErr (PreservesCpiTraceBoth.storeU64 _ _ _) fun _ => bErr (PreservesCpiTraceBoth.storeU64 _ _ _) fun _ =>
    bErr (PreservesCpiTraceBoth.storeU64 _ _ _) fun _ => ?_
  exact transferChecked_body_err_cpiTrace tokenProg accs4 amount decimals 0
theorem tokenTransferCheckedSigned_err_cpiTrace (tokenProg source mint dest pdaAuthority : AccountView)
    (amount : UInt64) (decimals : UInt8) (tagU32 : UInt32) (keySeedPtr : Ptr) (bump : UInt8) :
    PreservesCpiTraceErr (CPI.tokenTransferCheckedSigned tokenProg source mint dest pdaAuthority
      amount decimals tagU32 keySeedPtr bump) := by
  unfold CPI.tokenTransferCheckedSigned
  refine bErr (PreservesCpiTraceBoth.stackAlloc 104) fun sbuf => bErr (PreservesCpiTraceBoth.storeU64 _ _ _) fun _ =>
    bErr (PreservesCpiTraceBoth.storeU64 _ _ _) fun _ => bErr (PreservesCpiTraceBoth.storeU64 _ _ _) fun _ =>
    bErr (PreservesCpiTraceBoth.storeU64 _ _ _) fun _ => bErr (PreservesCpiTraceBoth.storeU32 _ _ _) fun _ =>
    bErr (PreservesCpiTraceBoth.storeU8 _ _ _) fun _ => bErr (PreservesCpiTraceBoth.storeU64 _ _ _) fun _ =>
    bErr (PreservesCpiTraceBoth.storeU64 _ _ _) fun _ => bErr (PreservesCpiTraceBoth.storeU64 _ _ _) fun _ =>
    bErr (PreservesCpiTraceBoth.storeU64 _ _ _) fun _ => bErr (PreservesCpiTraceBoth.storeU64 _ _ _) fun _ =>
    bErr (PreservesCpiTraceBoth.storeU64 _ _ _) fun _ => bErr (PreservesCpiTraceBoth.storeU64 _ _ _) fun _ =>
    bErr (PreservesCpiTraceBoth.storeU64 _ _ _) fun _ => ?_
  exact transferChecked_body_err_cpiTrace tokenProg sbuf amount decimals (sbuf + 88)
theorem splTransferCall_err_cpiTrace {ι α β : Type} (spl : SplTransferCall ι α β)
    (a : α) (b : β) (p : Query.Cursor ι) : PreservesCpiTraceErr (spl.run a b p) := by
  refine PreservesCpiTraceErr.bind (PureBoth.tokenPrograms_check _ _).preservesCpiTraceBoth fun _ => ?_
  unfold SplTransferCall.send
  cases spl.auth with
  | signer _ => exact tokenTransferChecked_err_cpiTrace _ _ _ _ _ _ _
  | pda _ _ _ _ => exact tokenTransferCheckedSigned_err_cpiTrace _ _ _ _ _ _ _ _ _ _
theorem runSplTransfer2022_err_cpiTrace {ι α β : Type} (call : SplTransferCall ι α β)
    (allowKyc : Bool) (a : α) (b : β) (cur : Query.Cursor ι) :
    PreservesCpiTraceErr (CpiEffect.runSplTransfer2022 call allowKyc a b cur) :=
  PreservesCpiTraceErr.bind (PureBoth.requireTokenAccount2022 _ _).preservesCpiTraceBoth fun _ =>
  PreservesCpiTraceErr.bind (PureBoth.requireTokenAccount2022 _ _).preservesCpiTraceBoth fun _ =>
  PreservesCpiTraceErr.bind (PureBoth.requireSafeCollateralMint _ _ _ _ _ _ _ _).preservesCpiTraceBoth fun _ =>
  splTransferCall_err_cpiTrace call a b cur
/-- Predicate ensuring a `CpiEffect`'s `toAfter` continuation preserves `cpiTrace` on error.
    Holds trivially (`True`) for `.none`, `.splTransfer`, and `.splTransfer2022`. -/
def CpiEffectErrTraceSafe {ι α β : Type} : CpiEffect ι α β → Prop
  | .none => True | .splTransfer _ => True | .splTransfer2022 _ _ => True
  | .calleeCall prog _ spec => ∀ a slot b cur, PreservesCpiTraceErr (spec.invoke (cur.slot prog) a slot b cur)
theorem cpiEffect_toAfter_err_cpiTrace {ι α β : Type} {eff : CpiEffect ι α β}
    (hSafe : CpiEffectErrTraceSafe eff) (a : α) (slot : UInt64) (b : β) (cur : Query.Cursor ι) :
    PreservesCpiTraceErr (eff.toAfter a slot b cur) := by
  cases eff with
  | none => exact PreservesCpiTraceErr.pure ()
  | splTransfer call => exact splTransferCall_err_cpiTrace call a b cur
  | splTransfer2022 call allowKyc => exact runSplTransfer2022_err_cpiTrace call allowKyc a b cur
  | calleeCall _ _ _ =>
    exact PreservesCpiTraceErr.bind (PureBoth.requirePubkeyEq _ _ _).preservesCpiTraceBoth fun _ => hSafe a slot b cur

/-! ### 4. Typeclass Instances (`CpiTraceBothSafe` / `CpiTraceErrSafe`) -/
section Instances
instance {α : Type} (a : α) : CpiTraceBothSafe (Pure.pure a : SolanaM α) := ⟨PreservesCpiTraceBoth.pure a⟩
instance {α : Type} (code : UInt64) : CpiTraceBothSafe (SolanaM.fail code : SolanaM α) :=
  ⟨PreservesCpiTraceBoth.fail code⟩
instance (cond : Bool) (code : UInt64) : CpiTraceBothSafe (SolanaM.require cond code) :=
  ⟨PreservesCpiTraceBoth.require cond code⟩
instance {α β : Type} (m : SolanaM α) (f : α → SolanaM β)
    [hm : CpiTraceBothSafe m] [hf : ∀ a, CpiTraceBothSafe (f a)] : CpiTraceBothSafe (m >>= f) :=
  ⟨PreservesCpiTraceBoth.bind hm.preserves (fun a => (hf a).preserves)⟩
instance {α β : Type} (m : SolanaM α) (f : α → SolanaM β)
    [hm : CpiTraceBothSafe m] [hf : ∀ a, CpiTraceErrSafe (f a)] : CpiTraceErrSafe (m >>= f) :=
  ⟨PreservesCpiTraceErr.bind hm.preserves (fun a => (hf a).preservesErr)⟩
instance (p : Ptr) : CpiTraceBothSafe (LeanSVM.rawLoadU64 p) := ⟨(PureBoth.rawLoadU64 p).preservesCpiTraceBoth⟩
instance (p : Ptr) (off : UInt64) : CpiTraceBothSafe (LeanSVM.loadU64 p off) :=
  ⟨(PureBoth.loadU64 p off).preservesCpiTraceBoth⟩
instance (p off v : UInt64) : CpiTraceBothSafe (LeanSVM.storeU64 p off v) := ⟨PreservesCpiTraceBoth.storeU64 p off v⟩
instance (sz : UInt64) : CpiTraceBothSafe (LeanSVM.stackAlloc sz) := ⟨PreservesCpiTraceBoth.stackAlloc sz⟩
instance : CpiTraceBothSafe LeanSVM.getClockSlot := ⟨PreservesCpiTraceBoth.getClockSlot⟩
instance (n : Nat) (input : Ptr) (dupErr : UInt64) :
    CpiTraceBothSafe (VerifiedHandler.parsePrefixStrict n input dupErr) :=
  ⟨(PureBoth.parsePrefixStrict n input dupErr).preservesCpiTraceBoth⟩
instance (n : Nat) (input : Ptr) (dupErr : UInt64) :
    CpiTraceBothSafe (DslGenericEntry.parsePrefixFlat n input dupErr) :=
  ⟨(PureBoth.parsePrefixFlat n input dupErr).preservesCpiTraceBoth⟩
instance {α : Type} (v : Query.Scalar α) : CpiTraceBothSafe v.run := ⟨(PureBoth.scalarRun v).preservesCpiTraceBoth⟩
instance (ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64) :
    CpiTraceErrSafe (sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen) :=
  ⟨sysInvokeSignedC_err_cpiTrace ixPtr infosPtr infosLen seedsPtr seedsLen⟩
instance (tokProg src mint dst auth : AccountView) (amount : UInt64) (decimals : UInt8) :
    CpiTraceErrSafe (CPI.tokenTransferChecked tokProg src mint dst auth amount decimals) :=
  ⟨tokenTransferChecked_err_cpiTrace tokProg src mint dst auth amount decimals⟩
instance (tokProg src mint dst auth : AccountView) (amount : UInt64) (decimals : UInt8)
    (tag : UInt32) (seedPtr : Ptr) (bump : UInt8) :
    CpiTraceErrSafe (CPI.tokenTransferCheckedSigned tokProg src mint dst auth amount decimals tag seedPtr bump) :=
  ⟨tokenTransferCheckedSigned_err_cpiTrace tokProg src mint dst auth amount decimals tag seedPtr bump⟩
instance {ι α β : Type} (spl : SplTransferCall ι α β) (a : α) (b : β) (p : Query.Cursor ι) :
    CpiTraceErrSafe (spl.run a b p) := ⟨splTransferCall_err_cpiTrace spl a b p⟩
instance {ι α β : Type} (call : SplTransferCall ι α β) (allowKyc : Bool) (a : α) (b : β)
    (cur : Query.Cursor ι) : CpiTraceErrSafe (CpiEffect.runSplTransfer2022 call allowKyc a b cur) :=
  ⟨runSplTransfer2022_err_cpiTrace call allowKyc a b cur⟩
end Instances

/-! ### 5. Declarative DSL Error-Side `cpiTrace` Theorems -/
section DslCpiTraceErr
variable {ι α β : Type} {len : UInt64}

/-- Exact pre-CPI rejection for `Query.CpiUpdate2`: whenever `u.eval x slot = .error e`,
    `u.run` returns `.err e t` with `t.cpiTrace = s.cpiTrace` (and `t = s ∨ t = w`), for ANY `u.after`. -/
theorem cpiUpdate2_eval_err_cpiTrace (u : Query.CpiUpdate2 ι len α β) (bound : u.Bounded)
    {x : Query.Inputs ι} {p : Query.Cursor ι} {s w : SvmState} {clock : SolanaM UInt64} {slot e : UInt64}
    (packet : p.ix.len.toNat = x.ix.size) (reads : len.toNat ≤ x.ix.size → Query.Decodes len.toNat x p s)
    (time : clock s = .ok slot w) (hClockTr : w.cpiTrace = s.cpiTrace) (hErr : u.eval x slot = .error e) :
    ∃ t, u.run clock p s = .err e t ∧ (t = s ∨ t = w) ∧ t.cpiTrace = s.cpiTrace := by
  have enough : decide (p.ix.len ≥ len) = true ↔ len.toNat ≤ x.ix.size := by
    rw [decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le, packet]
  unfold Query.CpiUpdate2.run
  unfold Query.CpiUpdate2.eval at hErr
  by_cases h : len.toNat ≤ x.ix.size
  · simp only [SolanaM.require, enough.mpr h, Nat.not_lt.mpr h, ↓reduceIte, Bind.bind, SolanaM.bind,
      Pure.pure, SolanaM.pure, Except.pure, u.read.valid (reads h) (bound x h), Except.bind] at hErr ⊢
    cases hq : u.read.eval x with
    | error _ => simp only [hq, Query.result] at hErr ⊢
                 cases hErr
                 exact ⟨s, rfl, Or.inl rfl, rfl⟩
    | ok a =>
      simp only [hq, Query.result, time, Query.Scalar.valid] at hErr ⊢
      cases hc : (u.compute a slot).eval with
      | error _ => simp only [hc] at hErr ⊢
                   cases hErr
                   exact ⟨w, rfl, Or.inr rfl, hClockTr⟩
      | ok _ => simp only [hc] at hErr
                cases hErr
  · simp only [SolanaM.require, mt enough.mp h, Nat.lt_of_not_ge h, ↓reduceIte] at hErr ⊢
    cases hErr
    exact ⟨s, rfl, Or.inl rfl, rfl⟩

/-- Backward form: given `u.run clock p s = .err e t` and `u.eval x slot = .error e'`,
    concludes `e = e' ∧ t.cpiTrace = s.cpiTrace`. -/
theorem cpiUpdate2_run_err_of_eval_err (u : Query.CpiUpdate2 ι len α β) (bound : u.Bounded)
    {x : Query.Inputs ι} {p : Query.Cursor ι} {s w t : SvmState} {clock : SolanaM UInt64} {slot e e' : UInt64}
    (packet : p.ix.len.toNat = x.ix.size) (reads : len.toNat ≤ x.ix.size → Query.Decodes len.toNat x p s)
    (time : clock s = .ok slot w) (hClockTr : w.cpiTrace = s.cpiTrace)
    (hEvalErr : u.eval x slot = .error e') (hRunErr : u.run clock p s = .err e t) :
    e = e' ∧ t.cpiTrace = s.cpiTrace := by
  obtain ⟨_, hEq, _, hTr⟩ := cpiUpdate2_eval_err_cpiTrace u bound packet reads time hClockTr hEvalErr
  rw [hEq] at hRunErr
  cases hRunErr
  exact ⟨rfl, hTr⟩

/-- Total error-side `cpiTrace` preservation for `Query.CpiUpdate2.run` across ALL error branches
    (pre-CPI guards, clock failure, AND post-local-write `u.after` errors) under `Decodes`. -/
theorem cpiUpdate2_run_err_cpiTrace (u : Query.CpiUpdate2 ι len α β) (bound : u.Bounded)
    {x : Query.Inputs ι} {p : Query.Cursor ι} {s t : SvmState} {clock : SolanaM UInt64} {e : UInt64}
    (packet : p.ix.len.toNat = x.ix.size) (reads : len.toNat ≤ x.ix.size → Query.Decodes len.toNat x p s)
    (hClock : PreservesCpiTraceBoth clock) (hAfter : ∀ a slot b, PreservesCpiTraceErr (u.after a slot b p))
    (hErr : u.run clock p s = .err e t) : t.cpiTrace = s.cpiTrace := by
  have enough : decide (p.ix.len ≥ len) = true ↔ len.toNat ≤ x.ix.size := by
    rw [decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le, packet]
  unfold Query.CpiUpdate2.run at hErr
  by_cases h : len.toNat ≤ x.ix.size
  · simp only [SolanaM.require, enough.mpr h, ↓reduceIte, Bind.bind, SolanaM.bind, SolanaM.pure] at hErr
    rw [u.read.valid (reads h) (bound x h)] at hErr
    cases hq : u.read.eval x with
    | error _ => rw [hq] at hErr
                 cases hErr
                 rfl
    | ok a =>
      rw [hq] at hErr
      dsimp only [Query.result] at hErr
      cases hClk : clock s with
      | err _ _ => rw [hClk] at hErr
                   cases hErr
                   exact hClock.2 s e t hClk
      | ok slot w =>
        rw [hClk] at hErr
        have hWTr : w.cpiTrace = s.cpiTrace := hClock.1 s slot w hClk
        simp only [Query.Scalar.valid] at hErr
        cases hc : (u.compute a slot).eval with
        | error _ => rw [hc] at hErr
                     cases hErr
                     exact hWTr
        | ok b =>
          rw [hc] at hErr
          dsimp only [Query.result] at hErr
          exact (PreservesCpiTraceBoth.writesEmit_err (u.fields₁ a slot b) (AccountView.dataPtr (p.slot u.first))
            (PreservesCpiTraceBoth.writesEmit_err (u.fields₂ a slot b) (AccountView.dataPtr (p.slot u.second))
              (hAfter a slot b)) w e t hErr).trans hWTr
  · simp only [SolanaM.require, mt enough.mp h] at hErr
    cases hErr
    rfl

section Prefix
variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} {n : Nat}
  (b : TxSlotBundle c ms sg ix pid ms.length) {st : SvmState} (hMem : st.mem = b.sPre.mem)
  (dupErr : UInt64) (hLen : n ≤ ms.length) (hNd : ∀ j : Fin n, b.nonDup (prefixIndex n hLen j) = true)
include b hMem hLen hNd

/-- Prefix-entry pre-CPI rejection for `VerifiedCpiHandler2`: whenever `h.eval x slot = .error e`,
    `h.entry` rejects with exact error `e` AND unchanged `cpiTrace` (for ANY `h.after`). -/
theorem verifiedCpiHandler2_eval_err_cpiTrace_prefix (h : VerifiedCpiHandler2 (Fin n) len α β)
    (bound : h.toCpiUpdate2.Bounded) {clock : SolanaM UInt64} {slot e : UInt64} {w : SvmState}
    (time : clock st = .ok slot w) (hClockTr : w.cpiTrace = st.cpiTrace)
    (hEvalErr : h.eval (Query.inputs c ms sg ix pid (prefixIndex n hLen)) slot = .error e) :
    ∃ post, h.entry clock dupErr ACC_MEM_LO st = .err e post ∧ post.cpiTrace = st.cpiTrace := by
  have hRoute : h.entry clock dupErr ACC_MEM_LO st =
      h.toCpiUpdate2.run clock (Query.slotCursor b (prefixIndex n hLen)) st := by
    unfold VerifiedCpiHandler2.entry VerifiedCpiHandler2.run
    simp only [Bind.bind, SolanaM.bind, parsePrefixStrict_valid_mem n dupErr b hLen hNd hMem]
  rw [hRoute]
  obtain ⟨post, hErr, _, hTr⟩ := cpiUpdate2_eval_err_cpiTrace h.toCpiUpdate2 bound
    (x := Query.inputs c ms sg ix pid (prefixIndex n hLen)) (p := Query.slotCursor b (prefixIndex n hLen))
    b.ixSlice_len_toNat (Query.decodeSlots (t := st) b (prefixIndex n hLen) hNd
      (Query.Update.memStackOr_of_mem_eq hMem)) time hClockTr hEvalErr
  exact ⟨post, hErr, hTr⟩
/-- Prefix-entry pre-CPI rejection for `VerifiedCpiEffectHandler`. -/
theorem verifiedCpiEffectHandler_eval_err_cpiTrace_prefix (h : VerifiedCpiEffectHandler (Fin n) len α β)
    (bound : h.toCpiUpdate2.Bounded) {clock : SolanaM UInt64} {slot e : UInt64} {w : SvmState}
    (time : clock st = .ok slot w) (hClockTr : w.cpiTrace = st.cpiTrace)
    (hEvalErr : h.eval (Query.inputs c ms sg ix pid (prefixIndex n hLen)) slot = .error e) :
    ∃ post, h.entry clock dupErr ACC_MEM_LO st = .err e post ∧ post.cpiTrace = st.cpiTrace :=
  verifiedCpiHandler2_eval_err_cpiTrace_prefix b hMem dupErr hLen hNd h.toCpiHandler bound time hClockTr hEvalErr
/-- `serializeTxWithCpi` specialization: any pre-CPI `h.eval` rejection yields `post.cpiTrace = []`. -/
theorem verifiedCpiEffectHandler_eval_err_cpiTrace_empty (h : VerifiedCpiEffectHandler (Fin n) len α β)
    (bound : h.toCpiUpdate2.Bounded) (hEmpty : st.cpiTrace = []) {clock : SolanaM UInt64} {slot e : UInt64}
    {w : SvmState} (time : clock st = .ok slot w) (hClockTr : w.cpiTrace = st.cpiTrace)
    (hEvalErr : h.eval (Query.inputs c ms sg ix pid (prefixIndex n hLen)) slot = .error e) :
    ∃ post, h.entry clock dupErr ACC_MEM_LO st = .err e post ∧ post.cpiTrace = [] := by
  obtain ⟨post, hErr, hTr⟩ :=
    verifiedCpiEffectHandler_eval_err_cpiTrace_prefix b hMem dupErr hLen hNd h bound time hClockTr hEvalErr
  exact ⟨post, hErr, hTr.trans hEmpty⟩
/-- Total error-side `cpiTrace` preservation for `VerifiedCpiEffectHandler.entry` on ANY error
    (short ix, `AccountSpec`, `distinct`, `Query`, `Scalar`, Token-2022 ATA/mint guards, or failing
    CPI) — discharges `.none`/`.splTransfer`/`.splTransfer2022` with `trivial`! -/
theorem verifiedCpiEffectHandler_entry_err_cpiTrace (h : VerifiedCpiEffectHandler (Fin n) len α β)
    (bound : h.toCpiUpdate2.Bounded) {post : SvmState} {clock : SolanaM UInt64} {e : UInt64}
    (hClock : PreservesCpiTraceBoth clock) (hEffSafe : CpiEffectErrTraceSafe h.effect)
    (hErr : h.entry clock dupErr ACC_MEM_LO st = .err e post) : post.cpiTrace = st.cpiTrace := by
  have hRoute : h.entry clock dupErr ACC_MEM_LO st =
      h.toCpiUpdate2.run clock (Query.slotCursor b (prefixIndex n hLen)) st := by
    unfold VerifiedCpiEffectHandler.entry VerifiedCpiHandler2.entry VerifiedCpiHandler2.run
    simp only [Bind.bind, SolanaM.bind, parsePrefixStrict_valid_mem n dupErr b hLen hNd hMem]
    rfl
  rw [hRoute] at hErr
  exact cpiUpdate2_run_err_cpiTrace h.toCpiUpdate2 bound
    (x := Query.inputs c ms sg ix pid (prefixIndex n hLen)) (p := Query.slotCursor b (prefixIndex n hLen))
    b.ixSlice_len_toNat (Query.decodeSlots (t := st) b (prefixIndex n hLen) hNd
      (Query.Update.memStackOr_of_mem_eq hMem)) hClock
    (fun a slot bVal => cpiEffect_toAfter_err_cpiTrace hEffSafe a slot bVal _) hErr
/-- `withPrefixFlat` / `dsl_entry` equivalent of `verifiedCpiEffectHandler_entry_err_cpiTrace`. -/
theorem verifiedCpiEffectHandler_flat_err_cpiTrace (h : VerifiedCpiEffectHandler (Fin n) len α β)
    (bound : h.toCpiUpdate2.Bounded) {post : SvmState} {clock : SolanaM UInt64} {e : UInt64}
    (hClock : PreservesCpiTraceBoth clock) (hEffSafe : CpiEffectErrTraceSafe h.effect)
    (hErr : withPrefixFlat n ACC_MEM_LO dupErr (h.run clock) st = .err e post) : post.cpiTrace = st.cpiTrace := by
  rw [withPrefixFlat_eq_parsePrefixStrict] at hErr
  exact verifiedCpiEffectHandler_entry_err_cpiTrace b hMem dupErr hLen hNd h bound hClock hEffSafe hErr
end Prefix

/-- Prefix-failure-safe variant: even when `parsePrefixStrict` ITSELF rejects (e.g.
    `notEnoughAccountKeys` or duplicate account) before reaching `h.run`, `post.cpiTrace = st.cpiTrace`. -/
theorem entry_err_cpiTrace_of_prefix_err {n : Nat}
    {prog : Query.Cursor (Fin n) → SolanaM Unit} {dupErr e : UInt64} {st post : SvmState}
    (hPrefixErr : parsePrefixStrict n ACC_MEM_LO dupErr st = .err e post) :
    (parsePrefixStrict n ACC_MEM_LO dupErr >>= prog) st = .err e post ∧ post.cpiTrace = st.cpiTrace :=
  PreservesCpiTraceErr.bind_err_left (PureBoth.parsePrefixStrict n ACC_MEM_LO dupErr).2.preservesCpiTraceErr hPrefixErr
/-- Empty-trace wrapper for `serializeTxWithCpi` states (with any stack pointer `sp`). -/
theorem serializeTxWithCpi_stack_cpiTrace_empty (c : Chain) (metas : List TxAccMeta)
    (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey) (hCpi : VerifyCpiHandler) (sp : UInt64) :
    ({ serializeTxWithCpi c metas signers ix progId hCpi with stackSp := sp }).cpiTrace = [] :=
  serializeTxWithCpi_cpiTrace_empty c metas signers ix progId hCpi
end DslCpiTraceErr
end LeanSVM.Verify.DslCpiTraceErr
