import LeanSVM.Verify.DslSplSpecsTlv
import LeanSVM.Verify.DslSplForwardCall
import LeanSVM.Verify.DslPubkeyQuery

/-!
# LeanSVM.Verify.DslSplSpecs

Declarative SPL Token & Token-2022 account and mint validation specs (`lean-svm#144`).

Provides read-only, kernel-verified `Query` combinators replacing hand-written `checkSplMint`,
`checkSplAccount`, `checkInitializedTokAcc`, and `checkToken2022MintTlv` boilerplate:
- `TokOpts`, `ExtPolicy`, `MintOpts`: declarative option records with safe defaults.
- `splToken` (`Query ι l Unit`): validates SPL Token v1 (165B) or Token-2022 (165B / extended TLV)
  token accounts (`owner`, `mint`, authority, initialized state, non-native, close-authority, delegate).
- `splMint` (`Query ι l Unit`): validates SPL Token v1 (82B) or Token-2022 (82B / extended TLV under
  `MINT_POLICY` or `KYC_MINT_POLICY`) mint accounts (`owner`, size/TLV policy, initialized, optional
  `decimals` query, `freezeNone`).
- `isNativeMint`: pure/compiled check for the canonical wrapped-SOL native mint (`So11111...1112`).
- `splToken_bounded`, `splToken_eval_ok_iff`, `splMint_bounded`, `splMint_eval_ok_iff`: exact `iff`
  characterizations and boundedness proofs.
- `mkSplChainPreV1_of_specs` & `mkSplChainPre2022_of_specs`: direct one-step bridges discharging the
  token/mint fields of `SplChainPreV1` and `SplChainPre2022` for SPL CPI theorems.
-/

set_option autoImplicit false

namespace LeanSVM.Verify.DslSplSpecs

open LeanSVM LeanSVM.Token2022 LeanSVM.Token2022.ExtensionType
open LeanSVM.Verify LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.DslSplForward
open LeanSVM.Verify.DslPubkeyQuery

/-! ### 1. Declarative Options & Token-2022 Mint Extension Policies -/

/-- Declarative validation options for an SPL Token / Token-2022 token account. -/
structure TokOpts where
  writable          : Bool := false
  initialized       : Bool := true
  noCloseAuth       : Bool := true
  noDelegate        : Bool := false
  notNative         : Bool := true
  allowToken2022Ext : Bool := false
  errWritable       : UInt64 := Err.invalidAccountData
  errOwner          : UInt64 := Err.illegalOwner
  errSize           : UInt64 := Err.invalidAccountData
  errMint           : UInt64 := Err.invalidAccountData
  errAuth           : UInt64 := Err.invalidAccountData
  errState          : UInt64 := Err.invalidAccountData
  errNative         : UInt64 := Err.invalidAccountData
  errCloseAuth      : UInt64 := Err.invalidAccountData
  errDelegate       : UInt64 := Err.invalidAccountData

/-- Token-2022 mint TLV extension validation policy. -/
inductive ExtPolicy where
  /-- Accept only exact 82-byte base mints (classic SPL Token or base Token-2022). -/
  | classicOnly
  /-- Accept 82B base mints OR Token-2022 extended mints passing `MINT_POLICY`. -/
  | noForbidden
  /-- Accept 82B base mints OR Token-2022 extended mints passing `KYC_MINT_POLICY`. -/
  | allowKyc
  deriving DecidableEq, Repr

/-- Declarative error and writability options for an SPL Token / Token-2022 mint account. -/
structure MintOpts where
  writable    : Bool := false
  initialized : Bool := true
  errWritable : UInt64 := Err.invalidAccountData
  errOwner    : UInt64 := Err.illegalOwner
  errSize     : UInt64 := Err.invalidAccountData
  errInit     : UInt64 := Err.invalidAccountData
  errDecimals : UInt64 := Err.invalidAccountData
  errFreeze   : UInt64 := Err.invalidAccountData

/-- Canonical wrapped-SOL native mint pubkey (re-exported from `LeanSVM.Verify.nativeMintPubkey`). -/
abbrev wsolMintPubkey : Pubkey := LeanSVM.Verify.nativeMintPubkey

/-! ### 2. Small `Query` Building Blocks -/

private theorem u64_eq_nat_iff {n m : Nat} (hLt : n < 2 ^ 64) (hm : m < 2 ^ 64) :
    (UInt64.ofNat n == UInt64.ofNat m) = true ↔ n = m := by
  rw [beq_iff_eq]
  constructor
  · intro h
    have := congrArg UInt64.toNat h
    rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt, Nat.mod_eq_of_lt hm] at this
    exact this
  · intro h
    subst h
    rfl

private theorem u64_ge_166_iff {n : Nat} (hLt : n < 2 ^ 64) :
    decide (TLV_START_OFF ≤ UInt64.ofNat n) = true ↔ 166 ≤ n := by
  rw [decide_eq_true_eq, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt]
  rfl

private theorem u64_ne_355_iff {n : Nat} (hLt : n < 2 ^ 64) :
    (UInt64.ofNat n != 355) = true ↔ n ≠ 355 := by
  rw [bne_iff_ne]
  constructor
  · intro h hEq
    apply h
    rw [hEq]
    rfl
  · intro h hEq
    apply h
    have := congrArg UInt64.toNat hEq
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt] at this
    exact this

private theorem fits_of_ge {ι : Type} {x : Query.Inputs ι} {i : ι} {off : UInt64} {w : Nat}
    (hSzLt : (x.acct i).data.size < 2 ^ 64) (hLe : off.toNat + w ≤ (x.acct i).data.size) :
    Query.Fits x i off w := by
  unfold Query.Fits AccountRegion.fits
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hSzLt]
  exact hLe

private theorem qbind_ok {ι α : Type} {l : Nat} {x : Query.Inputs ι}
    (q : Query ι l α) (f : α → Query ι l Unit) :
    (q >>= f).eval x = .ok () ↔ ∃ a, q.eval x = .ok a ∧ (f a).eval x = .ok () := by
  change (q.eval x >>= fun a => (f a).eval x) = .ok () ↔ _
  cases q.eval x with
  | error _ => simp [Bind.bind, Except.bind]
  | ok _ => simp [Bind.bind, Except.bind]

private theorem qseq_ok {ι : Type} {l : Nat} {x : Query.Inputs ι}
    (q r : Query ι l Unit) :
    (q >>= fun _ => r).eval x = .ok () ↔ q.eval x = .ok () ∧ r.eval x = .ok () := by
  rw [qbind_ok]
  exact ⟨fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨(), h1, h2⟩⟩

private theorem qcheck_ok {ι : Type} {l : Nat} {x : Query.Inputs ι} (b : Bool) (e : UInt64) :
    (Query.check (ι := ι) (l := l) b e).eval x = .ok () ↔ b = true := by
  cases b
  · simp [Query.check]
  · simp [Query.check]

@[inline] private def guardIf {ι : Type} {l : Nat} (cond : Bool) (q : Query ι l Unit) : Query ι l Unit :=
  if cond then q else Query.pure ()

private theorem guardIf_bounded {ι : Type} {l : Nat} (cond : Bool) (q : Query ι l Unit)
    (x : Query.Inputs ι) (h : cond = true → q.bounded x) : (guardIf cond q).bounded x := by
  cases cond
  · trivial
  · exact h rfl

private theorem guardIf_eval_ok {ι : Type} {l : Nat} (cond : Bool) (q : Query ι l Unit)
    (x : Query.Inputs ι) : (guardIf cond q).eval x = .ok () ↔ (cond = true → q.eval x = .ok ()) := by
  cases cond
  · simp [guardIf, Query.pure]
  · simp [guardIf]

@[inline] private def reqWritable {ι : Type} {l : Nat} (i : ι) (err : UInt64) : Query ι l Unit :=
  Query.writable i >>= fun b => Query.check b err

@[inline] private def reqSame {ι : Type} {l : Nat} (a b : Query.Key ι) (err : UInt64) : Query ι l Unit :=
  Query.same a b >>= fun ok => Query.check ok err

@[inline] private def reqByte {ι : Type} {l : Nat} (i : ι) (off : UInt64) (val : UInt8)
    (err : UInt64) : Query ι l Unit :=
  Query.byte i off >>= fun v => Query.check (v == val) err

@[inline] private def reqTag {ι : Type} {l : Nat} (i : ι) (off : UInt64) (val : UInt32)
    (err : UInt64) : Query ι l Unit :=
  Query.tag i off >>= fun v => Query.check (v == val) err

@[inline] private def isToken2022Key {ι : Type} {l : Nat} (k : Query.Key ι) : Query ι l Bool :=
  ⟨fun p => keyIsToken2022 (k.ptr p),
   fun x => .ok (decide (k.get x = splToken2022ProgId)),
   fun x => k.fits x,
   fun hDec hFit => (Token2022Specs.keyIsToken2022_spec (k.ptr _) _ _ _).mpr ⟨rfl, by rw [hDec.key k hFit]⟩⟩

private theorem reqWritable_ok {ι : Type} {l : Nat} (i : ι) (err : UInt64) (x : Query.Inputs ι) :
    (reqWritable (l := l) i err).eval x = .ok () ↔ x.writable i = true := by
  simp [reqWritable, qbind_ok, Query.writable, qcheck_ok]

private theorem reqSame_ok {ι : Type} {l : Nat} (a b : Query.Key ι) (err : UInt64) (x : Query.Inputs ι) :
    (reqSame (l := l) a b err).eval x = .ok () ↔ a.get x = b.get x := by
  simp [reqSame, qbind_ok, Query.same, qcheck_ok]

private theorem reqByte_ok {ι : Type} {l : Nat} (i : ι) (off : UInt64) (val : UInt8) (err : UInt64)
    (x : Query.Inputs ι) :
    (reqByte (l := l) i off val err).eval x = .ok () ↔ byteArrayRead (x.acct i).data off.toNat = val := by
  simp [reqByte, qbind_ok, Query.byte, qcheck_ok]

private theorem reqTag_ok {ι : Type} {l : Nat} (i : ι) (off : UInt64) (val : UInt32) (err : UInt64)
    (x : Query.Inputs ι) :
    (reqTag (l := l) i off val err).eval x = .ok () ↔ byteArrayReadU32 (x.acct i).data off.toNat = val := by
  simp [reqTag, qbind_ok, Query.tag, qcheck_ok]

/-! ### 3. `splToken`: Declarative SPL Token / Token-2022 Token Account Spec -/

/-- Pure specification satisfied by a valid SPL Token / Token-2022 token account under `opts`. -/
def SplTokenSat {ι : Type} (i : ι) (prog mint owner : Query.Key ι) (opts : TokOpts)
    (x : Query.Inputs ι) : Prop :=
  (opts.writable = true → x.writable i = true) ∧
  (x.acct i).owner = prog.get x ∧
  ((x.acct i).data.size = 165 ∨
    (opts.allowToken2022Ext = true ∧ prog.get x = splToken2022ProgId ∧
     166 ≤ (x.acct i).data.size ∧ (x.acct i).data.size ≠ 355 ∧
     byteArrayRead (x.acct i).data 165 = ACCT_TYPE_ACCOUNT)) ∧
  byteArrayReadPubkey (x.acct i).data 0 = mint.get x ∧
  byteArrayReadPubkey (x.acct i).data 32 = owner.get x ∧
  (opts.initialized = true → byteArrayRead (x.acct i).data 108 = 1) ∧
  (opts.notNative = true → byteArrayReadU32 (x.acct i).data 109 = 0) ∧
  (opts.noCloseAuth = true → byteArrayReadU32 (x.acct i).data 129 = 0) ∧
  (opts.noDelegate = true → byteArrayReadU32 (x.acct i).data 72 = 0)

@[inline] private def checkTokSize {ι : Type} {l : Nat} (i : ι) (prog : Query.Key ι)
    (allowExt : Bool) (errSize : UInt64) : Query ι l Unit :=
  Query.size i >>= fun sz =>
    if allowExt then
      if sz == BASE_ACCOUNT_SIZE then Query.pure ()
      else
        (isToken2022Key prog >>= fun ok => Query.check ok errSize) >>= fun _ =>
        Query.check (decide (TLV_START_OFF ≤ sz) && sz != 355) errSize >>= fun _ =>
        reqByte i ACCOUNT_TYPE_OFF ACCT_TYPE_ACCOUNT errSize
    else Query.check (sz == BASE_ACCOUNT_SIZE) errSize

/-- Declarative `Query` validating an SPL Token v1 or Token-2022 token account at slot `i`. -/
@[inline] def splToken {ι : Type} {l : Nat} (i : ι) (prog mint owner : Query.Key ι)
    (opts : TokOpts := {}) : Query ι l Unit :=
  guardIf opts.writable (reqWritable i opts.errWritable) >>= fun _ =>
  reqSame (.owner i) prog opts.errOwner >>= fun _ =>
  checkTokSize i prog opts.allowToken2022Ext opts.errSize >>= fun _ =>
  reqSame (.field i 0) mint opts.errMint >>= fun _ =>
  reqSame (.field i 32) owner opts.errAuth >>= fun _ =>
  guardIf opts.initialized (reqByte i 108 1 opts.errState) >>= fun _ =>
  guardIf opts.notNative (reqTag i 109 0 opts.errNative) >>= fun _ =>
  guardIf opts.noCloseAuth (reqTag i 129 0 opts.errCloseAuth) >>= fun _ =>
  guardIf opts.noDelegate (reqTag i 72 0 opts.errDelegate)

private theorem checkTokSize_eval_ok {ι : Type} {l : Nat} (i : ι) (prog : Query.Key ι)
    (allowExt : Bool) (errSize : UInt64) (x : Query.Inputs ι) (hSzLt : (x.acct i).data.size < 2 ^ 64) :
    (checkTokSize (l := l) i prog allowExt errSize).eval x = .ok () ↔
      ((x.acct i).data.size = 165 ∨
        (allowExt = true ∧ prog.get x = splToken2022ProgId ∧
         166 ≤ (x.acct i).data.size ∧ (x.acct i).data.size ≠ 355 ∧
         byteArrayRead (x.acct i).data 165 = ACCT_TYPE_ACCOUNT)) := by
  have h165 : BASE_ACCOUNT_SIZE = UInt64.ofNat 165 := rfl
  unfold checkTokSize
  rw [qbind_ok]
  simp only [Query.size, Except.ok.injEq, exists_eq_left']
  cases allowExt with
  | false =>
    simp only [Bool.false_eq_true, false_and, or_false, ↓reduceIte, qcheck_ok, h165]
    exact u64_eq_nat_iff hSzLt (by omega)
  | true =>
    by_cases hEq : (x.acct i).data.size = 165
    · simp [hEq, Query.pure]
    · have hB : (UInt64.ofNat (x.acct i).data.size == BASE_ACCOUNT_SIZE) = false :=
        Bool.eq_false_iff.mpr fun h => hEq ((u64_eq_nat_iff hSzLt (by omega)).mp (by simpa [h165] using h))
      simp only [hB, Bool.false_eq_true, ↓reduceIte, hEq, false_or, true_and]
      rw [qseq_ok, qseq_ok, qbind_ok, qcheck_ok, reqByte_ok]
      simp only [isToken2022Key, qcheck_ok, Except.ok.injEq, exists_eq_left', Bool.and_eq_true,
        decide_eq_true_eq, u64_ge_166_iff hSzLt, u64_ne_355_iff hSzLt, and_assoc]
      rfl

theorem splToken_bounded {ι : Type} {l : Nat} (i : ι) (prog mint owner : Query.Key ι)
    (opts : TokOpts) (x : Query.Inputs ι)
    (hProg : prog.fits x) (hMint : mint.fits x) (hOwner : owner.fits x)
    (hSzLt : (x.acct i).data.size < 2 ^ 64) :
    (splToken (l := l) i prog mint owner opts).bounded x := by
  unfold splToken
  refine ⟨guardIf_bounded _ _ _ (fun _ => ⟨trivial, fun _ _ => trivial⟩), fun _ _ =>
    ⟨⟨⟨trivial, hProg⟩, fun _ _ => trivial⟩, fun _ _ => ⟨?_, fun _ hSzOk => ?_⟩⟩⟩
  · unfold checkTokSize
    refine ⟨trivial, fun sz hSz => ?_⟩
    simp only [Query.size, Except.ok.injEq] at hSz
    subst hSz
    cases opts.allowToken2022Ext with
    | false => trivial
    | true =>
      by_cases hEq : (UInt64.ofNat (x.acct i).data.size == BASE_ACCOUNT_SIZE) = true
      · simp [hEq, Query.pure]
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte]
        refine ⟨⟨hProg, fun _ _ => trivial⟩, fun _ _ => ⟨trivial, fun _ hG => ?_⟩⟩
        have h166 := (u64_ge_166_iff hSzLt).mp ((Bool.and_eq_true _ _).mp ((qcheck_ok _ _).mp hG)).1
        have hFit166 : 165 + 1 ≤ (x.acct i).data.size := by omega
        exact ⟨fits_of_ge hSzLt hFit166, fun _ _ => trivial⟩
  · have hGe165 : 165 ≤ (x.acct i).data.size := by
      rcases (checkTokSize_eval_ok i prog opts.allowToken2022Ext opts.errSize x hSzLt).mp hSzOk with
        h165 | ⟨_, _, h166, _⟩
      · omega
      · omega
    have hFit0 : (0 : UInt64).toNat + 32 ≤ (x.acct i).data.size := by
      change 0 + 32 ≤ _
      omega
    have hFit32 : (32 : UInt64).toNat + 32 ≤ (x.acct i).data.size := by
      change 32 + 32 ≤ _
      omega
    have hFit108 : (108 : UInt64).toNat + 1 ≤ (x.acct i).data.size := by
      change 108 + 1 ≤ _
      omega
    have hFit109 : (109 : UInt64).toNat + 4 ≤ (x.acct i).data.size := by
      change 109 + 4 ≤ _
      omega
    have hFit129 : (129 : UInt64).toNat + 4 ≤ (x.acct i).data.size := by
      change 129 + 4 ≤ _
      omega
    have hFit72 : (72 : UInt64).toNat + 4 ≤ (x.acct i).data.size := by
      change 72 + 4 ≤ _
      omega
    refine ⟨⟨⟨fits_of_ge hSzLt hFit0, hMint⟩, fun _ _ => trivial⟩, fun _ _ =>
      ⟨⟨⟨fits_of_ge hSzLt hFit32, hOwner⟩, fun _ _ => trivial⟩, fun _ _ =>
        ⟨guardIf_bounded _ _ _ (fun _ => ⟨fits_of_ge hSzLt hFit108, fun _ _ => trivial⟩),
          fun _ _ => ⟨guardIf_bounded _ _ _ (fun _ => ⟨fits_of_ge hSzLt hFit109, fun _ _ => trivial⟩),
            fun _ _ => ⟨guardIf_bounded _ _ _ (fun _ => ⟨fits_of_ge hSzLt hFit129, fun _ _ => trivial⟩),
              fun _ _ => guardIf_bounded _ _ _ (fun _ => ⟨fits_of_ge hSzLt hFit72, fun _ _ => trivial⟩)⟩⟩⟩⟩⟩

/-- Exact `iff` soundness and completeness of `splToken`. -/
theorem splToken_eval_ok_iff {ι : Type} {l : Nat} (i : ι) (prog mint owner : Query.Key ι)
    (opts : TokOpts) (x : Query.Inputs ι) (hSzLt : (x.acct i).data.size < 2 ^ 64) :
    (splToken (l := l) i prog mint owner opts).eval x = .ok () ↔
      SplTokenSat i prog mint owner opts x := by
  unfold splToken SplTokenSat
  simp only [qseq_ok, guardIf_eval_ok, reqWritable_ok, reqSame_ok, reqByte_ok, reqTag_ok,
    checkTokSize_eval_ok i prog opts.allowToken2022Ext opts.errSize x hSzLt, Query.Key.get]
  rfl

/-! ### 4. `splMint`: Declarative SPL Token / Token-2022 Mint Spec -/

/-- Pure specification satisfied by a valid SPL Token / Token-2022 mint account. -/
def SplMintSat {ι : Type} {l : Nat} (i : ι) (prog : Query.Key ι)
    (decimals : Option (Query ι l UInt8)) (freezeNone : Bool) (ext : ExtPolicy) (opts : MintOpts)
    (x : Query.Inputs ι) : Prop :=
  (opts.writable = true → x.writable i = true) ∧
  (x.acct i).owner = prog.get x ∧
  ((x.acct i).data.size = 82 ∨
    (ext ≠ .classicOnly ∧ prog.get x = splToken2022ProgId ∧
     166 ≤ (x.acct i).data.size ∧ (x.acct i).data.size ≠ 355 ∧
     byteArrayRead (x.acct i).data 165 = ACCT_TYPE_MINT ∧
     mintTlvBytesOk (x.acct i).data (if ext = .allowKyc then KYC_MINT_POLICY else MINT_POLICY) = true)) ∧
  (opts.initialized = true → byteArrayRead (x.acct i).data 45 = 1) ∧
  (match decimals with
   | none => True
   | some dq => ∃ d, dq.eval x = .ok d ∧ byteArrayRead (x.acct i).data 44 = d) ∧
  (freezeNone = true → byteArrayReadU32 (x.acct i).data 46 = 0)

@[inline] private def checkExtMint {ι : Type} {l : Nat} (i : ι) (prog : Query.Key ι)
    (sz errSize : UInt64) (sel : UInt32) (hSel : sel = MINT_POLICY ∨ sel = KYC_MINT_POLICY) : Query ι l Unit :=
  if sz == BASE_MINT_SIZE then Query.pure ()
  else
    (isToken2022Key prog >>= fun ok => Query.check ok errSize) >>= fun _ =>
    Query.check (decide (TLV_START_OFF ≤ sz) && sz != 355) errSize >>= fun _ =>
    reqByte i ACCOUNT_TYPE_OFF ACCT_TYPE_MINT errSize >>= fun _ =>
    checkMintTlvQuery i sel hSel

@[inline] private def checkMintSize {ι : Type} {l : Nat} (i : ι) (prog : Query.Key ι)
    (ext : ExtPolicy) (errSize : UInt64) : Query ι l Unit :=
  Query.size i >>= fun sz =>
    match ext with
    | .classicOnly => Query.check (sz == BASE_MINT_SIZE) errSize
    | .noForbidden => checkExtMint i prog sz errSize MINT_POLICY (Or.inl rfl)
    | .allowKyc => checkExtMint i prog sz errSize KYC_MINT_POLICY (Or.inr rfl)

@[inline] private def checkDecimalsOpt {ι : Type} {l : Nat} (i : ι)
    (decimals : Option (Query ι l UInt8)) (errDec : UInt64) : Query ι l Unit :=
  match decimals with
  | none => Query.pure ()
  | some dq => dq >>= fun d => reqByte i 44 d errDec

/-- Declarative `Query` validating an SPL Token v1 or Token-2022 mint account at slot `i`. -/
@[inline] def splMint {ι : Type} {l : Nat} (i : ι) (prog : Query.Key ι)
    (decimals : Option (Query ι l UInt8) := none) (freezeNone : Bool := true)
    (ext : ExtPolicy := .classicOnly) (opts : MintOpts := {}) : Query ι l Unit :=
  guardIf opts.writable (reqWritable i opts.errWritable) >>= fun _ =>
  reqSame (.owner i) prog opts.errOwner >>= fun _ =>
  checkMintSize i prog ext opts.errSize >>= fun _ =>
  guardIf opts.initialized (reqByte i 45 1 opts.errInit) >>= fun _ =>
  checkDecimalsOpt i decimals opts.errDecimals >>= fun _ =>
  guardIf freezeNone (reqTag i 46 0 opts.errFreeze)

private theorem checkMintTlv_ok {ι : Type} {l : Nat} (i : ι) (sel : UInt32)
    (hSel : sel = MINT_POLICY ∨ sel = KYC_MINT_POLICY) (x : Query.Inputs ι) :
    (checkMintTlvQuery (l := l) i sel hSel).eval x = .ok () ↔
      mintTlvBytesOk (x.acct i).data sel = true := by
  unfold checkMintTlvQuery
  dsimp only
  cases mintTlvBytesOk (x.acct i).data sel
  · simp
  · simp

private theorem checkExtMint_eval_ok {ι : Type} {l : Nat} (i : ι) (prog : Query.Key ι)
    (errSize : UInt64) (sel : UInt32) (hSel : sel = MINT_POLICY ∨ sel = KYC_MINT_POLICY)
    (x : Query.Inputs ι) (hSzLt : (x.acct i).data.size < 2 ^ 64) :
    (checkExtMint (l := l) i prog (UInt64.ofNat (x.acct i).data.size) errSize sel hSel).eval x = .ok () ↔
      ((x.acct i).data.size = 82 ∨
        (prog.get x = splToken2022ProgId ∧ 166 ≤ (x.acct i).data.size ∧ (x.acct i).data.size ≠ 355 ∧
         byteArrayRead (x.acct i).data 165 = ACCT_TYPE_MINT ∧ mintTlvBytesOk (x.acct i).data sel = true)) := by
  have h82 : BASE_MINT_SIZE = UInt64.ofNat 82 := rfl
  unfold checkExtMint
  by_cases hEq : (x.acct i).data.size = 82
  · simp [hEq, Query.pure]
  · have hB : (UInt64.ofNat (x.acct i).data.size == BASE_MINT_SIZE) = false :=
      Bool.eq_false_iff.mpr fun h => hEq ((u64_eq_nat_iff hSzLt (by omega)).mp (by simpa [h82] using h))
    simp only [hB, Bool.false_eq_true, ↓reduceIte, hEq, false_or]
    rw [qseq_ok, qseq_ok, qseq_ok, qbind_ok, qcheck_ok, reqByte_ok, checkMintTlv_ok]
    simp only [isToken2022Key, qcheck_ok, Except.ok.injEq, exists_eq_left', Bool.and_eq_true,
      decide_eq_true_eq, u64_ge_166_iff hSzLt, u64_ne_355_iff hSzLt, and_assoc]
    rfl

private theorem checkMintSize_eval_ok {ι : Type} {l : Nat} (i : ι) (prog : Query.Key ι)
    (ext : ExtPolicy) (errSize : UInt64) (x : Query.Inputs ι) (hSzLt : (x.acct i).data.size < 2 ^ 64) :
    (checkMintSize (l := l) i prog ext errSize).eval x = .ok () ↔
      ((x.acct i).data.size = 82 ∨
        (ext ≠ .classicOnly ∧ prog.get x = splToken2022ProgId ∧
         166 ≤ (x.acct i).data.size ∧ (x.acct i).data.size ≠ 355 ∧
         byteArrayRead (x.acct i).data 165 = ACCT_TYPE_MINT ∧
         mintTlvBytesOk (x.acct i).data (if ext = .allowKyc then KYC_MINT_POLICY else MINT_POLICY) = true)) := by
  have h82 : BASE_MINT_SIZE = UInt64.ofNat 82 := rfl
  unfold checkMintSize
  rw [qbind_ok]
  simp only [Query.size, Except.ok.injEq, exists_eq_left']
  cases ext with
  | classicOnly =>
    simp only [ne_eq, not_true_eq_false, false_and, or_false, qcheck_ok, h82]
    exact u64_eq_nat_iff hSzLt (by omega)
  | noForbidden =>
    rw [checkExtMint_eval_ok _ _ _ _ _ x hSzLt]
    simp
  | allowKyc =>
    rw [checkExtMint_eval_ok _ _ _ _ _ x hSzLt]
    simp

private theorem checkExtMint_bounded {ι : Type} {l : Nat} (i : ι) (prog : Query.Key ι)
    (errSize : UInt64) (sel : UInt32) (hSel : sel = MINT_POLICY ∨ sel = KYC_MINT_POLICY)
    (x : Query.Inputs ι) (hProg : prog.fits x) (hSzLt : (x.acct i).data.size < 2 ^ 64)
    (hPtrNW : ∀ p : Query.Cursor ι, (AccountView.dataPtr (p.slot i)).toNat + (x.acct i).data.size < 2 ^ 64) :
    (checkExtMint (l := l) i prog (UInt64.ofNat (x.acct i).data.size) errSize sel hSel).bounded x := by
  unfold checkExtMint
  by_cases hEq : (UInt64.ofNat (x.acct i).data.size == BASE_MINT_SIZE) = true
  · simp [hEq, Query.pure]
  · simp only [hEq, Bool.false_eq_true, ↓reduceIte]
    refine ⟨⟨hProg, fun _ _ => trivial⟩, fun _ _ => ⟨trivial, fun _ hG => ?_⟩⟩
    have h166 := (u64_ge_166_iff hSzLt).mp ((Bool.and_eq_true _ _).mp ((qcheck_ok _ _).mp hG)).1
    have hFit166 : (165 : UInt64).toNat + 1 ≤ (x.acct i).data.size := by
      change 165 + 1 ≤ _
      omega
    exact ⟨⟨fits_of_ge hSzLt hFit166, fun _ _ => trivial⟩,
      fun _ _ => ⟨hSzLt, hPtrNW⟩⟩

theorem splMint_bounded {ι : Type} {l : Nat} (i : ι) (prog : Query.Key ι)
    (decimals : Option (Query ι l UInt8)) (freezeNone : Bool) (ext : ExtPolicy) (opts : MintOpts)
    (x : Query.Inputs ι) (hProg : prog.fits x) (hSzLt : (x.acct i).data.size < 2 ^ 64)
    (hDecBnd : match decimals with | none => True | some dq => dq.bounded x)
    (hPtrNW : ext ≠ .classicOnly →
      ∀ p : Query.Cursor ι, (AccountView.dataPtr (p.slot i)).toNat + (x.acct i).data.size < 2 ^ 64) :
    (splMint i prog decimals freezeNone ext opts).bounded x := by
  unfold splMint
  refine ⟨guardIf_bounded _ _ _ (fun _ => ⟨trivial, fun _ _ => trivial⟩), fun _ _ =>
    ⟨⟨⟨trivial, hProg⟩, fun _ _ => trivial⟩, fun _ _ => ⟨?_, fun _ hSzOk => ?_⟩⟩⟩
  · unfold checkMintSize
    refine ⟨trivial, fun sz hSz => ?_⟩
    simp only [Query.size, Except.ok.injEq] at hSz
    subst hSz
    cases ext with
    | classicOnly => trivial
    | noForbidden => exact checkExtMint_bounded i prog opts.errSize _ _ x hProg hSzLt (hPtrNW (by decide))
    | allowKyc => exact checkExtMint_bounded i prog opts.errSize _ _ x hProg hSzLt (hPtrNW (by decide))
  · have hGe82 : 82 ≤ (x.acct i).data.size := by
      rcases (checkMintSize_eval_ok i prog ext opts.errSize x hSzLt).mp hSzOk with h82 | ⟨_, _, h166, _⟩
      · omega
      · omega
    have hFit45 : (45 : UInt64).toNat + 1 ≤ (x.acct i).data.size := by
      change 45 + 1 ≤ _
      omega
    have hFit46 : (46 : UInt64).toNat + 4 ≤ (x.acct i).data.size := by
      change 46 + 4 ≤ _
      omega
    have hFit44 : (44 : UInt64).toNat + 1 ≤ (x.acct i).data.size := by
      change 44 + 1 ≤ _
      omega
    refine ⟨guardIf_bounded _ _ _ (fun _ => ⟨fits_of_ge hSzLt hFit45, fun _ _ => trivial⟩),
      fun _ _ => ⟨?_, fun _ _ =>
        guardIf_bounded _ _ _ (fun _ => ⟨fits_of_ge hSzLt hFit46, fun _ _ => trivial⟩)⟩⟩
    cases decimals with
    | none => trivial
    | some dq => exact ⟨hDecBnd, fun _ _ => ⟨fits_of_ge hSzLt hFit44, fun _ _ => trivial⟩⟩

/-- Exact `iff` soundness and completeness of `splMint`. -/
theorem splMint_eval_ok_iff {ι : Type} {l : Nat} (i : ι) (prog : Query.Key ι)
    (decimals : Option (Query ι l UInt8)) (freezeNone : Bool) (ext : ExtPolicy) (opts : MintOpts)
    (x : Query.Inputs ι) (hSzLt : (x.acct i).data.size < 2 ^ 64) :
    (splMint i prog decimals freezeNone ext opts).eval x = .ok () ↔
      SplMintSat i prog decimals freezeNone ext opts x := by
  have hDec : (checkDecimalsOpt i decimals opts.errDecimals).eval x = .ok () ↔
      (match decimals with
       | none => True
       | some dq => ∃ d, dq.eval x = .ok d ∧ byteArrayRead (x.acct i).data 44 = d) := by
    cases decimals with
    | none => simp [checkDecimalsOpt, Query.pure]
    | some dq =>
      simp only [checkDecimalsOpt, qbind_ok, reqByte_ok]
      rfl
  unfold splMint SplMintSat
  simp only [qseq_ok, guardIf_eval_ok, reqWritable_ok, reqSame_ok, reqByte_ok, reqTag_ok,
    checkMintSize_eval_ok i prog ext opts.errSize x hSzLt, hDec, Query.Key.get]
  rfl

/-- Query checking whether account `i`'s key equals the canonical wrapped-SOL native mint. -/
@[inline] def isNativeMint {ι : Type} {l : Nat} (i : ι) : Query ι l Bool :=
  keyEqConst (.account i) LeanSVM.Verify.nativeMintPubkey

theorem isNativeMint_eval {ι : Type} {l : Nat} (i : ι) (x : Query.Inputs ι) :
    (isNativeMint (l := l) i).eval x = .ok (decide (x.key i = LeanSVM.Verify.nativeMintPubkey)) := rfl

/-! ### 5. Direct Bridges to `SplChainPreV1` & `SplChainPre2022` -/

/-- Assemble `SplChainPreV1` directly from `splToken` (`src`, `dst`) and `splMint` (`mint`) proofs. -/
theorem mkSplChainPreV1_of_specs {ι α β : Type} {l : Nat}
    {spl : SplTransferCall ι α β} {x : Query.Inputs ι} {v : α} {pid : Pubkey}
    {optsSrc optsDst : TokOpts} {optsMint : MintOpts} {freezeNone : Bool} {dstOwner : Query.Key ι}
    (hTokKey : x.key spl.tokProg = splTokenProgId)
    (hSrcSzLt : (x.acct spl.src).data.size < 2 ^ 64)
    (hDstSzLt : (x.acct spl.dst).data.size < 2 ^ 64)
    (hMintSzLt : (x.acct spl.mint).data.size < 2 ^ 64)
    (hSrcOpts : optsSrc.allowToken2022Ext = false ∧ optsSrc.initialized = true ∧
      optsSrc.notNative = true ∧ optsSrc.noDelegate = true)
    (hDstOpts : optsDst.allowToken2022Ext = false ∧ optsDst.initialized = true ∧
      optsDst.notNative = true)
    (hMintInit : optsMint.initialized = true)
    (hSrcOk : (splToken (l := l) spl.src (.account spl.tokProg) (.account spl.mint)
      (.account spl.authAcct) optsSrc).eval x = .ok ())
    (hDstOk : (splToken (l := l) spl.dst (.account spl.tokProg) (.account spl.mint)
      dstOwner optsDst).eval x = .ok ())
    (hMintOk : (splMint (l := l) spl.mint (.account spl.tokProg)
      (some (Query.pure (spl.decimals v))) freezeNone .classicOnly optsMint).eval x = .ok ())
    (hSrcNonExec : (x.acct spl.src).executable = false)
    (hDstNonExec : (x.acct spl.dst).executable = false)
    (hAuthLenMax : (x.acct spl.authAcct).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat)
    (hPdaOk : match spl.auth with
      | .signer _ => True
      | .pda auth tag seedAcct bump =>
        pdaDerive (pda3SeedsBytes tag (x.key seedAcct) (bump v)) (pubkeyToBytes pid) =
          pubkeyToBytes (x.key auth) ∧ ConcreteIsOffCurvePda (x.key auth)) :
    SplChainPreV1 spl x v pid := by
  have hS := (splToken_eval_ok_iff _ _ _ _ _ x hSrcSzLt).mp hSrcOk
  have hD := (splToken_eval_ok_iff _ _ _ _ _ x hDstSzLt).mp hDstOk
  have hM := (splMint_eval_ok_iff _ _ _ _ _ _ x hMintSzLt).mp hMintOk
  have hSrc165 : (x.acct spl.src).data.size = 165 := by
    rcases hS.2.2.1 with h165 | ⟨hExt, _⟩
    · exact h165
    · rw [hSrcOpts.1] at hExt
      exact absurd hExt (by decide)
  have hDst165 : (x.acct spl.dst).data.size = 165 := by
    rcases hD.2.2.1 with h165 | ⟨hExt, _⟩
    · exact h165
    · rw [hDstOpts.1] at hExt
      exact absurd hExt (by decide)
  have hMint82 : (x.acct spl.mint).data.size = 82 := by
    rcases hM.2.2.1 with h82 | ⟨hNe, _⟩
    · exact h82
    · exact absurd rfl hNe
  obtain ⟨d, hdEq, hDec⟩ := hM.2.2.2.2.1
  simp only [Query.pure, Except.ok.injEq] at hdEq
  subst hdEq
  exact
    { tokKey := hTokKey, srcOwn := hS.2.1.trans hTokKey, dstOwn := hD.2.1.trans hTokKey
      mintOwn := hM.2.1.trans hTokKey, srcSz := hSrc165, dstSz := hDst165, mintSz := hMint82
      mintInit := hM.2.2.2.1 hMintInit, mintDec := hDec
      srcState := hS.2.2.2.2.2.1 hSrcOpts.2.1, dstState := hD.2.2.2.2.2.1 hDstOpts.2.1
      srcNotNative := hS.2.2.2.2.2.2.1 hSrcOpts.2.2.1, dstNotNative := hD.2.2.2.2.2.2.1 hDstOpts.2.2
      srcMint := hS.2.2.2.1, dstMint := hD.2.2.2.1, srcAuth := hS.2.2.2.2.1
      srcNoDel := hS.2.2.2.2.2.2.2.2 hSrcOpts.2.2.2, srcNonExec := hSrcNonExec
      dstNonExec := hDstNonExec, authLenMax := hAuthLenMax, pdaOk := hPdaOk }

/-- Assemble `SplChainPre2022` directly from `splToken` (`src`, `dst`) and `splMint` (`mint`) proofs. -/
theorem mkSplChainPre2022_of_specs {ι α β : Type} {l : Nat}
    {spl : SplTransferCall ι α β} {allowKyc : Bool} {x : Query.Inputs ι} {v : α} {pid : Pubkey}
    {optsSrc optsDst : TokOpts} {optsMint : MintOpts} {dstOwner : Query.Key ι}
    (hTokKey : x.key spl.tokProg = splToken2022ProgId)
    (hSrcSzLt : (x.acct spl.src).data.size < 2 ^ 64)
    (hDstSzLt : (x.acct spl.dst).data.size < 2 ^ 64)
    (hMintSzLt : (x.acct spl.mint).data.size < 2 ^ 64)
    (hSrcOpts : optsSrc.initialized = true ∧ optsSrc.notNative = true ∧
      optsSrc.noCloseAuth = true ∧ optsSrc.noDelegate = true)
    (hDstOpts : optsDst.initialized = true ∧ optsDst.notNative = true ∧ optsDst.noCloseAuth = true)
    (hMintInit : optsMint.initialized = true)
    (hSrcOk : (splToken (l := l) spl.src (.account spl.tokProg) (.account spl.mint)
      (.account spl.authAcct) optsSrc).eval x = .ok ())
    (hDstOk : (splToken (l := l) spl.dst (.account spl.tokProg) (.account spl.mint)
      dstOwner optsDst).eval x = .ok ())
    (hMintOk : (splMint (l := l) spl.mint (.account spl.tokProg)
      (some (Query.pure (spl.decimals v))) (!allowKyc) .classicOnly optsMint).eval x = .ok ())
    (hSrcLay : ChainAcct2022Layout (x.acct spl.src))
    (hDstLay : ChainAcct2022Layout (x.acct spl.dst))
    (hMintAuthOpt : byteArrayReadU32 (x.acct spl.mint).data 0 = 0 ∨
      byteArrayReadU32 (x.acct spl.mint).data 0 = 1)
    (hMintFrzKyc : allowKyc = true →
      byteArrayReadU32 (x.acct spl.mint).data 46 = 0 ∨
      byteArrayReadU32 (x.acct spl.mint).data 46 = 1)
    (hDstDelOpt : byteArrayReadU32 (x.acct spl.dst).data 72 = 0 ∨
      byteArrayReadU32 (x.acct spl.dst).data 72 = 1)
    (hSrcNonExec : (x.acct spl.src).executable = false)
    (hDstNonExec : (x.acct spl.dst).executable = false)
    (hAuthLenMax : (x.acct spl.authAcct).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat)
    (hPdaOk : match spl.auth with
      | .signer _ => True
      | .pda auth tag seedAcct bump =>
        pdaDerive (pda3SeedsBytes tag (x.key seedAcct) (bump v)) (pubkeyToBytes pid) =
          pubkeyToBytes (x.key auth) ∧ ConcreteIsOffCurvePda (x.key auth)) :
    SplChainPre2022 spl allowKyc x v pid := by
  have hS := (splToken_eval_ok_iff _ _ _ _ _ x hSrcSzLt).mp hSrcOk
  have hD := (splToken_eval_ok_iff _ _ _ _ _ x hDstSzLt).mp hDstOk
  have hM := (splMint_eval_ok_iff _ _ _ _ _ _ x hMintSzLt).mp hMintOk
  have hMint82 : (x.acct spl.mint).data.size = 82 := by
    rcases hM.2.2.1 with h82 | ⟨hNe, _⟩
    · exact h82
    · exact absurd rfl hNe
  obtain ⟨d, hdEq, hDec⟩ := hM.2.2.2.2.1
  simp only [Query.pure, Except.ok.injEq] at hdEq
  subst hdEq
  have hFrzOpt : byteArrayReadU32 (x.acct spl.mint).data 46 = 0 ∨
      (allowKyc = true ∧ byteArrayReadU32 (x.acct spl.mint).data 46 = 1) := by
    cases hK : allowKyc with
    | false => exact Or.inl (hM.2.2.2.2.2 (by simp [hK]))
    | true =>
      rcases hMintFrzKyc hK with h0 | h1
      · exact Or.inl h0
      · exact Or.inr ⟨rfl, h1⟩
  exact
    { tokKey := hTokKey, srcOwn := hS.2.1.trans hTokKey, dstOwn := hD.2.1.trans hTokKey
      mintOwn := hM.2.1.trans hTokKey, srcLayout := hSrcLay, dstLayout := hDstLay
      mintSz := hMint82, mintInit := hM.2.2.2.1 hMintInit, mintDec := hDec
      mintAuthOpt := hMintAuthOpt, mintFrzOpt := hFrzOpt
      srcState := hS.2.2.2.2.2.1 hSrcOpts.1, dstState := hD.2.2.2.2.2.1 hDstOpts.1
      srcNotNative := hS.2.2.2.2.2.2.1 hSrcOpts.2.1, dstNotNative := hD.2.2.2.2.2.2.1 hDstOpts.2.1
      srcNoDel := hS.2.2.2.2.2.2.2.2 hSrcOpts.2.2.2, dstDelOpt := hDstDelOpt
      srcCloseOpt := Or.inl (hS.2.2.2.2.2.2.2.1 hSrcOpts.2.2.1)
      dstCloseOpt := Or.inl (hD.2.2.2.2.2.2.2.1 hDstOpts.2.2)
      srcMint := hS.2.2.2.1, dstMint := hD.2.2.2.1, srcAuth := hS.2.2.2.2.1
      srcNonExec := hSrcNonExec, dstNonExec := hDstNonExec
      authLenMax := hAuthLenMax, pdaOk := hPdaOk }

end LeanSVM.Verify.DslSplSpecs
