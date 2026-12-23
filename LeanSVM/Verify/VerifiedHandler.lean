import LeanSVM.Verify.QueryMultiUpdate
import LeanSVM.Verify.StrictInputCore

/-!
Anchor-like `VerifiedHandler` Proving DSL (Layer 1):
1. Generic `n`-account strict prefix parser (`parsePrefixStrict`) and `Query.run` dispatch bridge
   for arbitrary `n : Nat` and arbitrary `VerifyCpiHandler` (`sPreCpi`).
2. Declarative `AccountSpec` (`writable`, `signer`, `owner`, `minSize`, `magic`, `tag`) compiling
   directly into `Query` checks so the handler IS the formal model.
3. `VerifiedHandler` (1-target, backed by `Query.Update`) and `VerifiedHandler2` (2-target,
   backed by `Query.Update2`) with the 4 generic Layer-1 extractors:
   `bounded`/`safe`, existential-free `backward_ok`/`backward_ok_prefix`,
   `protects`/`outcome_readOnly_unchanged`/`nonTarget_unchanged`, and `verify_prefix`/`checked_result`.
-/
namespace LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward
open LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.CheckedDispatch

/-! ### 1. Generic `n`-Account Prefix Parser & `Query.run` Dispatch Bridge -/

/-- Canonical index map embedding `Fin n` into `Fin ms.length` when `n ≤ ms.length`. -/
def prefixIndex {ms : List TxAccMeta} (n : Nat) (hLen : n ≤ ms.length) : Fin n → Fin ms.length :=
  fun j => ⟨j.val, Nat.lt_of_lt_of_le j.isLt hLen⟩

/-- Walk `k` consecutive serialized accounts from `cur`, enforcing `requireNonDup` on each slot
    and returning the `Fin k → AccountView` slot table together with the post-prefix cursor. -/
@[inline] def parseSlotsStrict : (k : Nat) → Ptr → UInt64 → SolanaM ((Fin k → AccountView) × Ptr)
  | 0, cur, _ => pure (Fin.elim0, cur)
  | k + 1, cur, dupErr => do
    AccountView.requireNonDup cur dupErr
    let next ← AccountView.nextCursor cur
    let (rest, after) ← parseSlotsStrict k next dupErr
    return (Fin.cases cur rest, after)

/-- Generic `n`-account strict prefix parser returning a `Query.Cursor (Fin n)`. -/
@[inline] def parsePrefixStrict (n : Nat) (input : Ptr)
    (dupErr : UInt64 := Err.invalidAccountData) : SolanaM (Query.Cursor (Fin n)) := do
  let num ← Input.numAccounts input
  SolanaM.require (num >= UInt64.ofNat n) Err.notEnoughAccountKeys
  let (slots, cur) ← parseSlotsStrict n (Input.firstAccount input) dupErr
  let after ← Input.skipAccounts cur (num - UInt64.ofNat n)
  let ixLen ← rawLoadU64 after
  let ixPtr := after + 8
  return Query.Cursor.fixed slots { ptr := ixPtr, len := ixLen } (ixPtr + ixLen)

theorem memStackOr_sPreCpi {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {k : Nat}
    (b : TxSlotBundle c ms sg ix pid k) (hCpi : VerifyCpiHandler) (sp : UInt64) :
    MemStackOr b.sPre { b.sPreCpi hCpi with stackSp := sp } (fun _ => False) :=
  Query.Update.memStackOr_of_mem_eq rfl

/-- The first steps of an entry that parses `n` accounts, on a valid serialized input. -/
theorem parsePrefix_head {s : SvmState} {accs : List SerializedAccSpec} {ixLen : UInt64}
    (n : Nat) (hv : ValidSerializedInput s ACC_MEM_LO accs ixLen) (hN : n ≤ accs.length) :
    Input.numAccounts ACC_MEM_LO s = .ok (UInt64.ofNat accs.length) s ∧
    SolanaM.require (UInt64.ofNat accs.length >= UInt64.ofNat n) Err.notEnoughAccountKeys = Pure.pure () ∧
    Input.firstAccount ACC_MEM_LO = accPtr ACC_MEM_LO accs 0 := by
  have hLt64 : accs.length < 2 ^ 64 := hv.lenLt64
  have hGe : decide (UInt64.ofNat accs.length >= UInt64.ofNat n) = true := by
    rw [decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le,
      UInt64.toNat_ofNat', UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt hLt64, Nat.mod_eq_of_lt (by omega)]
    exact hN
  refine ⟨?_, ?_, ?_⟩
  · change SvmStep.ok (s.readU64 ACC_MEM_LO) s = .ok (UInt64.ofNat accs.length) s
    rw [hv.numAccsEq]
  · simp only [SolanaM.require, hGe, ↓reduceIte]
    rfl
  · unfold Input.firstAccount accPtr
    have h0 : accOffsetNat accs 0 = 0 := by
      cases accs
      · rfl
      · rfl
    rw [h0, show UInt64.ofNat 0 = 0 from rfl, u64_add_0]

theorem parseSlotsStrict_valid {s : SvmState} {input : Ptr}
    {accs : List SerializedAccSpec} {ixLen : UInt64} (dupErr : UInt64)
    (hv : ValidSerializedInput s input accs ixLen) :
    ∀ k idx (_hBound : idx + k ≤ accs.length),
      (∀ j : Fin k, (accs[idx + j.val]'(by omega)).isDup = false) →
      parseSlotsStrict k (accPtr input accs idx) dupErr s =
        .ok (fun j : Fin k => accPtr input accs (idx + j.val), accPtr input accs (idx + k)) s := by
  intro k
  induction k with
  | zero =>
    intro idx _ _
    simp only [parseSlotsStrict, Pure.pure, SolanaM.pure, Nat.add_zero]
    congr 2
    funext j
    exact Fin.elim0 j
  | succ k ih =>
    intro idx hBound hNd
    unfold parseSlotsStrict
    have hNd0 : (accs[idx]'(by omega)).isDup = false := by
      simpa using hNd ⟨0, Nat.zero_lt_succ k⟩
    have hReq := hv.requireNonDup_at (k := idx) (by omega) hNd0 dupErr
    have hNext := hv.nextCursor_at (k := idx) (by omega)
    have hRest := ih (idx + 1) (by omega) (fun j => by
      have h := hNd ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
      simpa [Nat.add_assoc, Nat.add_comm 1 j.val] using h)
    rw [bind_ok hReq, bind_ok hNext, bind_ok hRest]
    simp only [Pure.pure, SolanaM.pure]
    congr 2
    · funext j
      refine Fin.cases ?_ ?_ j
      · simp
      · intro j'
        simp [Nat.add_assoc, Nat.add_comm 1 j'.val]
    · rw [Nat.add_assoc, Nat.add_comm 1 k]

/-- Under any `ValidSerializedInput s ACC_MEM_LO specs ixLen` (including marshaled CPI callee states),
    `parsePrefixStrict n` succeeds with the exact positional `Query.Cursor (Fin n)` and preserves `s`. -/
theorem parsePrefixStrict_valid_specs {s : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (n : Nat) (dupErr : UInt64) (hv : ValidSerializedInput s ACC_MEM_LO specs ixLen)
    (hLen : n ≤ specs.length) (hNd : ∀ j : Fin n, (specs[j.val]'(Nat.lt_of_lt_of_le j.isLt hLen)).isDup = false) :
    parsePrefixStrict n ACC_MEM_LO dupErr s =
      .ok (Query.Cursor.fixed (fun j : Fin n => accPtr ACC_MEM_LO specs j.val)
        { ptr := afterAccsPtr ACC_MEM_LO specs + 8, len := ixLen }
        (afterAccsPtr ACC_MEM_LO specs + 8 + ixLen)) s := by
  have hLt64 : specs.length < 2 ^ 64 := hv.lenLt64
  obtain ⟨hNum, hReq, hFirst⟩ := parsePrefix_head n hv hLen
  have hSub : UInt64.ofNat specs.length - UInt64.ofNat n = UInt64.ofNat (specs.length - n) := by
    apply UInt64.toNat_inj.mp
    rw [u64_sub_toNat_noWrap, UInt64.toNat_ofNat', UInt64.toNat_ofNat', UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt hLt64, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt64, Nat.mod_eq_of_lt (by omega)]
    exact hLen
  have hSlots : parseSlotsStrict n (accPtr ACC_MEM_LO specs 0) dupErr s =
      .ok (fun j : Fin n => accPtr ACC_MEM_LO specs j.val, accPtr ACC_MEM_LO specs n) s := by
    simpa [Nat.zero_add] using parseSlotsStrict_valid dupErr hv n 0 (by omega)
      (fun j => by simpa [Nat.zero_add] using hNd j)
  have hIxLen : rawLoadU64 (afterAccsPtr ACC_MEM_LO specs) s = .ok ixLen s := by
    change SvmStep.ok (s.readU64 (afterAccsPtr ACC_MEM_LO specs)) s = .ok ixLen s
    rw [hv.ixLenEq]
  unfold parsePrefixStrict
  rw [bind_ok hNum, hReq, pure_bind, hFirst, bind_ok hSlots]
  dsimp only
  rw [hSub, bind_ok (hv.skipAccounts_valid n hLen), bind_ok hIxLen]
  rfl

/-- Under `ValidSerializedInput` and non-duplicate prefix slots, `parsePrefixStrict n` succeeds
    with the exact `Query.slotCursor` and preserves `s` completely (for ANY `cpiHandler` and `stackSp`). -/
theorem parsePrefixStrict_valid {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {s : SvmState} (n : Nat) (dupErr : UInt64)
    (b : TxSlotBundle c ms sg ix pid ms.length)
    (hv : ValidSerializedInput s ACC_MEM_LO b.specs (UInt64.ofNat ix.size))
    (hLen : n ≤ ms.length)
    (hNd : ∀ j : Fin n, b.nonDup (prefixIndex n hLen j) = true) :
    parsePrefixStrict n ACC_MEM_LO dupErr s = .ok (Query.slotCursor b (prefixIndex n hLen)) s := by
  have hNLe : n ≤ b.specs.length := by
    rw [TxSlotBundle.specs, txAccSpecs_length]
    exact hLen
  exact parsePrefixStrict_valid_specs n dupErr hv hNLe
    (fun j => by simpa [TxSlotBundle.specs, prefixIndex] using b.hNonDup (prefixIndex n hLen j) (hNd j))

theorem parsePrefixStrict_valid_mem {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {s : SvmState} (n : Nat) (dupErr : UInt64)
    (b : TxSlotBundle c ms sg ix pid ms.length) (hLen : n ≤ ms.length)
    (hNd : ∀ j : Fin n, b.nonDup (prefixIndex n hLen j) = true) (hMem : s.mem = b.sPre.mem) :
    parsePrefixStrict n ACC_MEM_LO dupErr s = .ok (Query.slotCursor b (prefixIndex n hLen)) s :=
  parsePrefixStrict_valid n dupErr b (validSerializedInput_of_mem_eq hMem b.validInput) hLen hNd

private theorem parseSlotsStrict_fail {s : SvmState} {input : Ptr}
    {accs : List SerializedAccSpec} {ixLen : UInt64} (dupErr : UInt64)
    (hv : ValidSerializedInput s input accs ixLen) :
    ∀ k idx (_hBound : idx + k ≤ accs.length),
      (¬ ∀ j : Fin k, s.mem (accPtr input accs (idx + j.val)) = ABI.nonDupMarker) →
      parseSlotsStrict k (accPtr input accs idx) dupErr s = .err dupErr s := by
  intro k
  induction k with
  | zero =>
    intro idx _ hFail
    exact False.elim (hFail fun j => Fin.elim0 j)
  | succ k ih =>
    intro idx hBound hFail
    unfold parseSlotsStrict
    by_cases h0 : s.mem (accPtr input accs idx) = ABI.nonDupMarker
    · have hReq : AccountView.requireNonDup (accPtr input accs idx) dupErr s = .ok () s :=
        (AccountView.requireNonDup_ok_iff _ dupErr s s).mpr ⟨h0, rfl⟩
      have hNext := hv.nextCursor_at (k := idx) (by omega)
      have hRestFail : ¬ ∀ j : Fin k, s.mem (accPtr input accs (idx + 1 + j.val)) = ABI.nonDupMarker := by
        intro hAll
        apply hFail
        intro j
        refine Fin.cases ?_ ?_ j
        · simpa using h0
        · intro j'
          simpa [Nat.add_assoc, Nat.add_comm 1 j'.val] using hAll j'
      rw [bind_ok hReq, bind_ok hNext, StrictInput.bind_error (ih (idx + 1) (by omega) hRestFail)]
    · exact StrictInput.bind_error (requireNonDup_rejects_dup_preserves_state _ _ _ h0)

/-- With a repeated account among the first `n`, the strict walk over them fails. -/
theorem parseSlotsStrict_reject_alias {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ixLen : UInt64} {s : SvmState} (n : Nat) (dupErr : UInt64)
    (hv : ValidSerializedInput s ACC_MEM_LO (txAccSpecs c ms sg) ixLen)
    (hAlias : StrictInput.Aliased n ms) (hLen : n ≤ ms.length) :
    parseSlotsStrict n (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0) dupErr s = .err dupErr s := by
  have hSpecsLen : (txAccSpecs c ms sg).length = ms.length := txAccSpecs_length c ms sg
  have hNLeSpecs : n ≤ (txAccSpecs c ms sg).length := by rwa [hSpecsLen]
  have hFail : ¬ ∀ j : Fin n, s.mem (accPtr ACC_MEM_LO (txAccSpecs c ms sg) (0 + j.val)) = ABI.nonDupMarker := by
    intro hAll
    apply hAlias
    rw [List.Nodup, List.pairwise_iff_getElem]
    intro i j hi hj hlt
    simp only [List.length_map, List.length_take] at hi hj
    have hNd (k : Nat) (hk : k < n) : ((txAccSpecs c ms sg)[k]'(by omega)).isDup = false :=
      nonDup_of_marker_on_validInput hv (k := k) (by omega) (by simpa using hAll ⟨k, hk⟩)
    rw [List.getElem_map, List.getElem_map, List.getElem_take, List.getElem_take]
    exact txAccSpecs_nonDup_key_ne c ms sg (i := i) (j := j) (by omega) (by omega)
      (Nat.ne_of_lt hlt) (hNd i (by omega)) (hNd j (by omega))
  exact parseSlotsStrict_fail dupErr hv n 0 (by omega) hFail

/-- Generic `n`-account alias rejection: `parsePrefixStrict n` rejects any `StrictInput.Aliased n ms`
    with `.err dupErr s`, preserving the full state `s` (generalizing `StrictInput.pair`/`four` to all `n`). -/
theorem parsePrefixStrict_reject_alias {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ixLen : UInt64} {s : SvmState} (n : Nat) (dupErr : UInt64)
    (hv : ValidSerializedInput s ACC_MEM_LO (txAccSpecs c ms sg) ixLen)
    (hAlias : StrictInput.Aliased n ms) (hLen : n ≤ ms.length) :
    parsePrefixStrict n ACC_MEM_LO dupErr s = .err dupErr s := by
  have hNLeSpecs : n ≤ (txAccSpecs c ms sg).length := by rwa [txAccSpecs_length]
  obtain ⟨hNum, hReq, hFirst⟩ := parsePrefix_head n hv hNLeSpecs
  unfold parsePrefixStrict
  rw [bind_ok hNum, hReq, pure_bind, hFirst,
    StrictInput.bind_error (parseSlotsStrict_reject_alias n dupErr hv hAlias hLen)]

section PrefixBridge
variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- **Parser-Agnostic `Query.run` Dispatch Bridge**:
    Works for ANY cursor parser (`parsePrefixStrict n`, `Input.parseStrict2..8`, etc.), ANY
    `VerifyCpiHandler` (`sPreCpi`), and ANY `stackSp`. -/
theorem cursor_query_bind_eq {ι α β : Type} {l : Nat} {s : SvmState}
    {parse : Ptr → SolanaM (Query.Cursor ι)} (b : TxSlotBundle c ms sg ix pid ms.length)
    (index : ι → Fin ms.length) (q : Query ι l α) (cont : Query.Cursor ι → α → SolanaM β)
    (hParse : parse ACC_MEM_LO s = .ok (Query.slotCursor b index) s)
    (hFull : ∀ i, b.nonDup (index i) = true) (hMem : MemStackOr b.sPre s (fun _ => False))
    (hIx : l ≤ ix.size) (hBound : q.bounded (Query.inputs c ms sg ix pid index)) :
    (parse ACC_MEM_LO >>= fun cur => q.run cur >>= cont cur) s =
    match q.eval (Query.inputs c ms sg ix pid index) with
    | .error e => .err e s
    | .ok a => cont (Query.slotCursor b index) a s := by
  have hDec := Query.decodeSlots b index hFull hMem hIx
  have hRun := q.valid hDec hBound
  simp only [Bind.bind, SolanaM.bind, hParse, hRun]
  cases q.eval (Query.inputs c ms sg ix pid index) with
  | error e => rfl
  | ok a => rfl

/-- **Generic `n`-Account Prefix + `Query.run` ⇒ `dispatch` Bridge**:
    For ANY `n : Nat`, ANY `TxSlotBundle`, and ANY `SvmState` sharing serialized account memory
    (`s.mem = b.sPre.mem` — covering `b.sPre`, `b.sPreCpi hCpi`, and `{ b.sPreCpi hCpi with stackSp := sp }`),
    evaluating `parsePrefixStrict n` + `q.run` + `cont` reduces in ONE step to matching `q.eval`. -/
theorem prefix_query_bind_eq {α β : Type} {l : Nat} {s : SvmState}
    (n : Nat) (dupErr : UInt64) (b : TxSlotBundle c ms sg ix pid ms.length) (hLen : n ≤ ms.length)
    (hNd : ∀ j : Fin n, b.nonDup (prefixIndex n hLen j) = true) (hMem : s.mem = b.sPre.mem)
    (q : Query (Fin n) l α) (cont : Query.Cursor (Fin n) → α → SolanaM β)
    (hIx : l ≤ ix.size) (hBound : q.bounded (Query.inputs c ms sg ix pid (prefixIndex n hLen))) :
    (parsePrefixStrict n ACC_MEM_LO dupErr >>= fun cur => q.run cur >>= cont cur) s =
    match q.eval (Query.inputs c ms sg ix pid (prefixIndex n hLen)) with
    | .error e => .err e s
    | .ok a => cont (Query.slotCursor b (prefixIndex n hLen)) a s :=
  cursor_query_bind_eq (parse := fun p => parsePrefixStrict n p dupErr)
    b (prefixIndex n hLen) q cont (parsePrefixStrict_valid_mem n dupErr b hLen hNd hMem)
    hNd (Query.Update.memStackOr_of_mem_eq hMem) hIx hBound

/-- Corollary of `prefix_query_bind_eq` for `StrictInput.Prefix n` with arbitrary `cpiHandler` and `stackSp`. -/
theorem prefix_query_bind_eq_ofPrefix {α β : Type} {l : Nat}
    (n : Nat) (dupErr : UInt64) (S : StrictInput.Prefix n c ms sg ix pid)
    (hCpi : VerifyCpiHandler) (sp : UInt64) (hLen : n ≤ ms.length)
    (q : Query (Fin n) l α) (cont : Query.Cursor (Fin n) → α → SolanaM β)
    (hIx : l ≤ ix.size) (hBound : q.bounded (Query.inputs c ms sg ix pid (prefixIndex n hLen))) :
    let st := { S.slots.sPreCpi hCpi with stackSp := sp }
    (parsePrefixStrict n ACC_MEM_LO dupErr >>= fun cur => q.run cur >>= cont cur) st =
    match q.eval (Query.inputs c ms sg ix pid (prefixIndex n hLen)) with
    | .error e => .err e st
    | .ok a => cont (Query.slotCursor S.slots (prefixIndex n hLen)) a st :=
  prefix_query_bind_eq (s := { S.slots.sPreCpi hCpi with stackSp := sp })
    n dupErr S.slots hLen (fun j => S.full _ j.isLt) rfl q cont hIx hBound

/-- Corollary of `prefix_query_bind_eq` for `LocalTxSetup` with arbitrary `cpiHandler` and `stackSp`. -/
theorem prefix_query_bind_eq_local {α β : Type} {l : Nat}
    (n : Nat) (dupErr : UInt64) (S : LocalTxSetup c ms sg ix pid)
    (hCpi : VerifyCpiHandler) (sp : UInt64) (hLen : n ≤ ms.length)
    (q : Query (Fin n) l α) (cont : Query.Cursor (Fin n) → α → SolanaM β)
    (hIx : l ≤ ix.size) (hBound : q.bounded (Query.inputs c ms sg ix pid (prefixIndex n hLen))) :
    let st := { S.slots.sPreCpi hCpi with stackSp := sp }
    (parsePrefixStrict n ACC_MEM_LO dupErr >>= fun cur => q.run cur >>= cont cur) st =
    match q.eval (Query.inputs c ms sg ix pid (prefixIndex n hLen)) with
    | .error e => .err e st
    | .ok a => cont (Query.slotCursor S.slots (prefixIndex n hLen)) a st :=
  prefix_query_bind_eq (s := { S.slots.sPreCpi hCpi with stackSp := sp })
    n dupErr S.slots hLen (fun _ => S.nonDup _) rfl q cont hIx hBound

end PrefixBridge

/-! ### 2. Anchor-Like Declarative `AccountSpec` -/

/-- Owner constraint for a declared account slot (all variants compare header/program keys). -/
inductive OwnerReq (ι : Type) where
  | any
  | program
  | account (j : ι)
  | ownerOf (j : ι)

/-- Whether `AccountSpec.check` also asks for lamports: yes, if the spec names an owner. With `.any` it does
    not, although such an account can belong to the program too. -/
def OwnerReq.needsLamports {ι : Type} : OwnerReq ι → Bool
  | .any => false
  | .program | .account _ | .ownerOf _ => true

/-- Anchor-like declarative specification for a single transaction account slot.
    Compiles directly into `Query` checks so the handler IS the formal model.

    A spec without `owner` means `.any`, so neither the owner nor the lamports are checked. An account that is
    not listed in `specs` has no checks at all. This also holds for an account the handler writes: `Safe` asks
    that the program owns it, not that it holds lamports. -/
structure AccountSpec (ι : Type) where
  writable    : Bool := false
  signer      : Bool := false
  /-- Who must own the account. Unless this is `.any`, the account must also hold lamports, because the runtime
      removes an account without lamports at the end of the transaction, together with its data. For `.any`
      there is `Query.requireLamports`; what the check does and does not promise is explained there. -/
  owner       : OwnerReq ι := .any
  minSize     : UInt64 := 0
  magic       : Option (UInt64 × UInt64) := none
  tag         : Option (UInt64 × UInt32) := none
  errWritable : UInt64 := Err.invalidAccountData
  errSigner   : UInt64 := Err.missingRequiredSignature
  errOwner    : UInt64 := Err.illegalOwner
  errSize     : UInt64 := Err.invalidAccountData
  errMagic    : UInt64 := Err.invalidAccountData
  errTag      : UInt64 := Err.invalidAccountData
  errLamports : UInt64 := Err.accountNotRentExempt
  /-- The data must have exactly this length; refused with `errSize`. `minSize` is still what a handler's
      offsets are checked against, so give both. -/
  exactSize   : Option UInt64 := none

namespace AccountSpec

variable {ι : Type} {l : Nat}

/-- Static well-formedness: any declared magic (`UInt64`) or tag (`UInt32`) fits within `minSize`. -/
def WellFormed (spec : AccountSpec ι) : Prop :=
  (match spec.magic with | none => True | some (off, _) => off.toNat + 8 ≤ spec.minSize.toNat) ∧
  (match spec.tag with | none => True | some (off, _) => off.toNat + 4 ≤ spec.minSize.toNat)

instance (spec : AccountSpec ι) : Decidable spec.WellFormed := by
  unfold WellFormed
  cases spec.magic
  all_goals cases spec.tag
  all_goals exact inferInstance

/-- Pure declarative semantics of an `AccountSpec` on `Query.Inputs`. -/
structure Sat (x : Query.Inputs ι) (i : ι) (spec : AccountSpec ι) : Prop where
  writable : spec.writable = true → x.writable i = true
  signer   : spec.signer = true → x.signer i = true
  owner    : match spec.owner with
    | .any => True
    | .program => (x.acct i).owner = x.pid
    | .account j => (x.acct i).owner = x.key j
    | .ownerOf j => (x.acct i).owner = (x.acct j).owner
  minSize  : spec.minSize > 0 → spec.minSize ≤ UInt64.ofNat (x.acct i).data.size
  magic    : ∀ off expected, spec.magic = some (off, expected) →
    byteArrayReadU64 (x.acct i).data off.toNat = expected
  tag      : ∀ off expected, spec.tag = some (off, expected) →
    byteArrayReadU32 (x.acct i).data off.toNat = expected
  lamports : spec.owner.needsLamports = true → (x.acct i).lamports ≠ 0
  exactSize : ∀ n, spec.exactSize = some n → UInt64.ofNat (x.acct i).data.size = n := by
    intro _ none; exact nomatch none

/-- `Sat` implies the `Nat` data-length lower bound `spec.minSize.toNat ≤ (x.acct i).data.size`. -/
theorem Sat.minSize_le {x : Query.Inputs ι} {i : ι} {spec : AccountSpec ι}
    (h : spec.Sat x i) : spec.minSize.toNat ≤ (x.acct i).data.size := by
  by_cases hz : spec.minSize > 0
  · exact Query.u64_le_ofNat_le (h.minSize hz)
  · have hNotLt : ¬ 0 < spec.minSize.toNat := fun hlt => hz (UInt64.lt_iff_toNat_lt.mpr hlt)
    omega

/-- Any nonempty field within `spec.minSize` automatically satisfies `Query.Fits`. -/
theorem Sat.fits {x : Query.Inputs ι} {i : ι} {spec : AccountSpec ι}
    (h : spec.Sat x i) {off : UInt64} {w : Nat} (hw : 0 < w)
    (hFit : off.toNat + w ≤ spec.minSize.toNat) : Query.Fits x i off w := by
  have hPos : spec.minSize > 0 := UInt64.lt_iff_toNat_lt.mpr (by
    change 0 < spec.minSize.toNat
    omega)
  exact Nat.le_trans hFit (UInt64.le_iff_toNat_le.mp (h.minSize hPos))

/-- Any `Contract.Words` fitting within `spec.minSize` automatically satisfies `Contract.Fits`. -/
theorem Sat.fitsWords {x : Query.Inputs ι} {i : ι} {spec : AccountSpec ι}
    (h : spec.Sat x i) {fs : Contract.Words}
    (hFit : Contract.Fits spec.minSize.toNat fs) : Contract.Fits (x.acct i).data.size fs :=
  fun f hf => Nat.le_trans (hFit f hf) h.minSize_le

/-- Compile an `AccountSpec` directly into a checked `Query` guard sequence (no CPS join points). -/
@[inline] def check (i : ι) (spec : AccountSpec ι) : Query ι l Unit :=
  (if spec.writable then Query.writable i >>= fun b => Query.check b spec.errWritable else Pure.pure ()) >>= fun _ =>
  (if spec.signer then Query.signer i >>= fun b => Query.check b spec.errSigner else Pure.pure ()) >>= fun _ =>
  (match spec.owner with
    | .any => Pure.pure ()
    | .program => Query.same (.owner i) .program >>= fun b => Query.check b spec.errOwner
    | .account j => Query.same (.owner i) (.account j) >>= fun b => Query.check b spec.errOwner
    | .ownerOf j => Query.same (.owner i) (.owner j) >>= fun b => Query.check b spec.errOwner) >>= fun _ =>
  (match spec.owner with
    | .any => Pure.pure ()
    | .program | .account _ | .ownerOf _ => Query.requireLamports i spec.errLamports) >>= fun _ =>
  (if spec.minSize > 0 then Query.size i >>= fun s => Query.check (s >= spec.minSize) spec.errSize
    else Pure.pure ()) >>= fun _ =>
  (match spec.magic with
    | none => Pure.pure ()
    | some (off, expected) => Query.word i off >>= fun v => Query.check (v == expected) spec.errMagic) >>= fun _ =>
  (match spec.tag with
    | none => Pure.pure ()
    | some (off, expected) => Query.tag i off >>= fun v => Query.check (v == expected) spec.errTag) >>= fun _ =>
  match spec.exactSize with
  | none => Pure.pure ()
  | some n => Query.size i >>= fun s => Query.check (s == n) spec.errSize

/-- Any well-formed `AccountSpec.check` is unconditionally bounded (automatic SIMD-0460 read safety). -/
theorem check_bounded (i : ι) (spec : AccountSpec ι) (hWf : spec.WellFormed) (x : Query.Inputs ι) :
    (spec.check (l := l) i).bounded x := by
  unfold check
  have hEx : (match spec.exactSize with
      | none => (Pure.pure () : Query ι l Unit)
      | some n => Query.size i >>= fun s => Query.check (s == n) spec.errSize).bounded x := by
    cases spec.exactSize with
    | none => trivial
    | some n => exact ⟨trivial, fun _ _ => trivial⟩
  have hMT (hLe : spec.minSize.toNat ≤ (UInt64.ofNat (x.acct i).data.size).toNat) :
      ((match spec.magic with
        | none => (Pure.pure () : Query ι l Unit)
        | some (off, expected) => Query.word i off >>= fun v => Query.check (v == expected) spec.errMagic) >>= fun _ =>
       (match spec.tag with
        | none => (Pure.pure () : Query ι l Unit)
        | some (off, expected) => Query.tag i off >>= fun v => Query.check (v == expected) spec.errTag) >>= fun _ =>
       match spec.exactSize with
       | none => (Pure.pure () : Query ι l Unit)
       | some n => Query.size i >>= fun s => Query.check (s == n) spec.errSize).bounded x := by
    refine ⟨?_, fun _ _ => ⟨?_, fun _ _ => hEx⟩⟩
    · cases hm : spec.magic with
      | none => trivial
      | some p => exact ⟨Nat.le_trans (by simpa [WellFormed, hm] using hWf.1) hLe, fun _ _ => trivial⟩
    · cases ht : spec.tag with
      | none => trivial
      | some p => exact ⟨Nat.le_trans (by simpa [WellFormed, ht] using hWf.2) hLe, fun _ _ => trivial⟩
  have hTail : ((if spec.minSize > 0 then Query.size i >>= fun s => Query.check (s >= spec.minSize) spec.errSize
      else (Pure.pure () : Query ι l Unit)) >>= fun _ =>
      (match spec.magic with
        | none => (Pure.pure () : Query ι l Unit)
        | some (off, expected) => Query.word i off >>= fun v => Query.check (v == expected) spec.errMagic) >>= fun _ =>
      (match spec.tag with
        | none => (Pure.pure () : Query ι l Unit)
        | some (off, expected) => Query.tag i off >>= fun v => Query.check (v == expected) spec.errTag) >>= fun _ =>
      match spec.exactSize with
      | none => (Pure.pure () : Query ι l Unit)
      | some n => Query.size i >>= fun s => Query.check (s == n) spec.errSize).bounded x := by
    split
    · refine ⟨⟨trivial, fun _ _ => trivial⟩, fun _ hOk => ?_⟩
      simp only [query_bind, Query.size, Query.check, Except.ok.injEq, exists_eq_left',
        succeeds_test, decide_eq_true_eq, ge_iff_le, and_true] at hOk
      exact hMT (UInt64.le_iff_toNat_le.mp hOk)
    · rename_i hNotPos
      have hNotLt : ¬ 0 < spec.minSize.toNat := fun hlt => hNotPos (UInt64.lt_iff_toNat_lt.mpr hlt)
      exact ⟨trivial, fun _ _ => hMT (by omega)⟩
  refine ⟨?_, fun _ _ => ⟨?_, fun _ _ => ⟨?_, fun _ _ => ⟨?_, fun _ _ => hTail⟩⟩⟩⟩
  · cases spec.writable
    · trivial
    · exact ⟨trivial, fun _ _ => trivial⟩
  · cases spec.signer
    · trivial
    · exact ⟨trivial, fun _ _ => trivial⟩
  · cases spec.owner
    · trivial
    all_goals exact ⟨⟨trivial, trivial⟩, fun _ _ => trivial⟩
  · cases spec.owner
    case any => trivial
    all_goals exact Query.requireLamports_bounded i spec.errLamports x

/-- Exact characterization: `spec.check` succeeds iff `spec.Sat x i` holds. -/
theorem check_eval_ok_iff (i : ι) (spec : AccountSpec ι) (x : Query.Inputs ι) :
    (spec.check (l := l) i).eval x = .ok () ↔ spec.Sat x i := by
  unfold check
  have hWr : (if spec.writable = true then Query.writable (l := l) i >>= fun b => Query.check b spec.errWritable
      else Pure.pure ()).eval x = .ok () ↔ (spec.writable = true → x.writable i = true) := by
    cases spec.writable
    · simp [Pure.pure, Query.pure]
    · simp [query_bind, Query.writable, Query.check]
  have hSg : (if spec.signer = true then Query.signer (l := l) i >>= fun b => Query.check b spec.errSigner
      else Pure.pure ()).eval x = .ok () ↔ (spec.signer = true → x.signer i = true) := by
    cases spec.signer
    · simp [Pure.pure, Query.pure]
    · simp [query_bind, Query.signer, Query.check]
  have hOwn : (match spec.owner with
      | .any => (Pure.pure () : Query ι l Unit)
      | .program => Query.same (.owner i) .program >>= fun b => Query.check b spec.errOwner
      | .account j => Query.same (.owner i) (.account j) >>= fun b => Query.check b spec.errOwner
      | .ownerOf j => Query.same (.owner i) (.owner j) >>= fun b => Query.check b spec.errOwner).eval x = .ok () ↔
      (match spec.owner with
        | .any => True
        | .program => (x.acct i).owner = x.pid
        | .account j => (x.acct i).owner = x.key j
        | .ownerOf j => (x.acct i).owner = (x.acct j).owner) := by
    cases spec.owner
    · simp [Pure.pure, Query.pure]
    all_goals
      simp only [query_bind, Query.same, Query.check, succeeds_test, Except.ok.injEq,
        exists_eq_left', decide_eq_true_eq, and_true]
      rfl
  have hLam : (match spec.owner with
      | .any => Pure.pure ()
      | .program | .account _ | .ownerOf _ => Query.requireLamports (l := l) i spec.errLamports).eval x = .ok () ↔
      (spec.owner.needsLamports = true → (x.acct i).lamports ≠ 0) := by
    cases spec.owner
    case any => simp [OwnerReq.needsLamports, Pure.pure, Query.pure]
    all_goals simp [OwnerReq.needsLamports, Query.requireLamports_eval_ok_iff]
  have hSz : (if spec.minSize > 0 then Query.size (l := l) i >>= fun s => Query.check (s >= spec.minSize) spec.errSize
      else Pure.pure ()).eval x = .ok () ↔ (spec.minSize > 0 → spec.minSize ≤ UInt64.ofNat (x.acct i).data.size) := by
    split
    · rename_i hPos
      simp [query_bind, Query.size, Query.check, ge_iff_le, hPos]
    · rename_i hNotPos
      simp [Pure.pure, Query.pure, hNotPos]
  have hMag : (match spec.magic with
      | none => (Pure.pure () : Query ι l Unit)
      | some (off, exp) => Query.word i off >>= fun v => Query.check (v == exp) spec.errMagic).eval x = .ok () ↔
      (∀ off expected, spec.magic = some (off, expected) → byteArrayReadU64 (x.acct i).data off.toNat = expected) := by
    rcases spec.magic with _ | ⟨_, _⟩
    · simp [Pure.pure, Query.pure]
    · simp [query_bind, Query.word, Query.check]
  have hTag : (match spec.tag with
      | none => (Pure.pure () : Query ι l Unit)
      | some (off, exp) => Query.tag i off >>= fun v => Query.check (v == exp) spec.errTag).eval x = .ok () ↔
      (∀ off expected, spec.tag = some (off, expected) → byteArrayReadU32 (x.acct i).data off.toNat = expected) := by
    rcases spec.tag with _ | ⟨_, _⟩
    · simp [Pure.pure, Query.pure]
    · simp [query_bind, Query.tag, Query.check]
  have hEx : (match spec.exactSize with
      | none => (Pure.pure () : Query ι l Unit)
      | some n => Query.size i >>= fun s => Query.check (s == n) spec.errSize).eval x = .ok () ↔
      (∀ n, spec.exactSize = some n → UInt64.ofNat (x.acct i).data.size = n) := by
    rcases spec.exactSize with _ | _
    · simp [Pure.pure, Query.pure]
    · simp [query_bind, Query.size, Query.check]
  simp only [query_bind, exists_unit, hWr, hSg, hOwn, hLam, hSz, hMag, hTag, hEx]
  exact ⟨fun ⟨w, sg, own, lam, sz, mag, tg, ex⟩ => ⟨w, sg, own, sz, mag, tg, lam, ex⟩,
    fun ⟨w, sg, own, sz, mag, tg, lam, ex⟩ => ⟨w, sg, own, lam, sz, mag, tg, ex⟩⟩

end AccountSpec

/-- Check a declarative list of `(slot, AccountSpec)` constraints sequentially. -/
@[inline] def checkSpecs {ι : Type} {l : Nat} : List (ι × AccountSpec ι) → Query ι l Unit
  | [] => Pure.pure ()
  | (i, s) :: rest => s.check i >>= fun _ => checkSpecs rest

theorem checkSpecs_bounded {ι : Type} {l : Nat} (specs : List (ι × AccountSpec ι))
    (hWf : ∀ p ∈ specs, p.2.WellFormed) (x : Query.Inputs ι) :
    (checkSpecs (l := l) specs).bounded x := by
  induction specs with
  | nil => trivial
  | cons p rest ih =>
    exact ⟨AccountSpec.check_bounded p.1 p.2 (hWf p List.mem_cons_self) x,
      fun _ _ => ih (fun q hq => hWf q (List.mem_cons_of_mem _ hq))⟩

theorem checkSpecs_eval_ok_iff {ι : Type} {l : Nat} (specs : List (ι × AccountSpec ι))
    (x : Query.Inputs ι) :
    (checkSpecs (l := l) specs).eval x = .ok () ↔ ∀ p ∈ specs, p.2.Sat x p.1 := by
  induction specs with
  | nil => simp [checkSpecs, Pure.pure, Query.pure]
  | cons p rest ih =>
    simp only [checkSpecs, query_bind, exists_unit, AccountSpec.check_eval_ok_iff, ih,
      List.forall_mem_cons]

/-- Check that every declared pair `(i, j)` has distinct account pubkeys (`key i ≠ key j`). -/
@[inline] def checkDistinct {ι : Type} {l : Nat} (err : UInt64 := Err.invalidAccountData) :
    List (ι × ι) → Query ι l Unit
  | [] => Pure.pure ()
  | (i, j) :: rest =>
    Query.same (.account i) (.account j) >>= fun eq =>
    Query.check (!eq) err >>= fun _ =>
    checkDistinct err rest

theorem checkDistinct_bounded {ι : Type} {l : Nat} (err : UInt64) (pairs : List (ι × ι))
    (x : Query.Inputs ι) :
    (checkDistinct (l := l) err pairs).bounded x := by
  induction pairs with
  | nil => trivial
  | cons p rest ih =>
    exact ⟨⟨trivial, trivial⟩, fun _ _ => ⟨trivial, fun _ _ => ih⟩⟩

theorem checkDistinct_eval_ok_iff {ι : Type} {l : Nat} (err : UInt64) (pairs : List (ι × ι))
    (x : Query.Inputs ι) :
    (checkDistinct (l := l) err pairs).eval x = .ok () ↔ ∀ p ∈ pairs, x.key p.1 ≠ x.key p.2 := by
  induction pairs with
  | nil => simp [checkDistinct, Pure.pure, Query.pure]
  | cons p rest ih =>
    simp only [checkDistinct, query_bind, exists_unit, Query.same, Query.check,
      succeeds_test, Except.ok.injEq, exists_eq_left', Bool.not_eq_true', decide_eq_false_iff_not,
      ih, List.forall_mem_cons, and_true]
    rfl

/-- Clockless handler helper: trivial zero-cost clock returning `0` with no memory writes. -/
@[inline] def noClock : SolanaM UInt64 := Pure.pure 0

theorem noClock_exec (s : SvmState) : TxExecState (fun _ => False) noClock s 0 s :=
  fwd_pure s 0

/-! ### Shared Layer-1 Helpers (Factored Once Across 1-Target and 2-Target Handlers) -/

/-- Compiled guard + read phase shared by all `VerifiedHandler*` combinators. -/
@[inline] def guardedRead {ι α : Type} {l : Nat}
    (specs : List (ι × AccountSpec ι)) (errAlias : UInt64) (distinct : List (ι × ι))
    (read : Query ι l α) : Query ι l α := do
  checkSpecs specs
  checkDistinct errAlias distinct
  read

theorem guardedRead_bounded {ι α : Type} {len : UInt64}
    (specs : List (ι × AccountSpec ι)) (errAlias : UInt64) (distinct : List (ι × ι))
    (read : Query ι len.toNat α)
    (hWf : ∀ p ∈ specs, p.2.WellFormed)
    (hRead : ∀ x, len.toNat ≤ x.ix.size →
      (∀ p ∈ specs, p.2.Sat x p.1) → (∀ p ∈ distinct, x.key p.1 ≠ x.key p.2) → read.bounded x) :
    ∀ x : Query.Inputs ι, len.toNat ≤ x.ix.size → (guardedRead specs errAlias distinct read).bounded x := by
  intro x hIx
  refine ⟨checkSpecs_bounded specs hWf x, fun _ hSpecs => ?_⟩
  have hSat := (checkSpecs_eval_ok_iff specs x).mp hSpecs
  refine ⟨checkDistinct_bounded errAlias distinct x, fun _ hDist => ?_⟩
  exact hRead x hIx hSat ((checkDistinct_eval_ok_iff errAlias distinct x).mp hDist)

theorem guardedRead_eval_ok_iff {ι α : Type} {l : Nat}
    (specs : List (ι × AccountSpec ι)) (errAlias : UInt64) (distinct : List (ι × ι))
    (read : Query ι l α) (x : Query.Inputs ι) (a : α) :
    (guardedRead specs errAlias distinct read).eval x = .ok a ↔
      (∀ p ∈ specs, p.2.Sat x p.1) ∧ (∀ p ∈ distinct, x.key p.1 ≠ x.key p.2) ∧ read.eval x = .ok a := by
  simp only [guardedRead, query_bind, exists_unit, checkSpecs_eval_ok_iff, checkDistinct_eval_ok_iff]

theorem wordStores_ok_tail {p : Ptr} {fs : Contract.Words} {tail : SolanaM Unit}
    {s post : SvmState} (hRun : wordStores p fs tail s = .ok () post) :
    tail (Contract.writeWords p s fs) = .ok () post := by
  induction fs generalizing s with
  | nil => exact hRun
  | cons f rest ih =>
    simp only [wordStores, storeU64, rawStoreU64, Bind.bind, SolanaM.bind] at hRun
    exact ih hRun

private theorem event_emit_ok_mem {ev : Event} {s post : SvmState}
    (h : ev.emit s = .ok () post) : post.mem = s.mem := by
  unfold Event.emit at h
  rw [(fwd_log64 ..).run] at h
  cases h
  rfl

theorem outcome_readOnly_unchanged {c : Chain} {s : Scope} {a : Contract} {pda : Pubkey → Pubkey → Prop}
    {ok : Bool} {result : Pubkey → Option ChainAcct} {k : Pubkey}
    (step : a.Outcome pda s c ok result) (ro : metaIsWritable s.metas k = false) :
    result k = c.accts k := by
  rcases step.lookup k with keep | ⟨_, wr, _⟩
  · exact keep
  · exact False.elim (Bool.noConfusion (ro.symm.trans wr))

theorem outcome_unchanged_of_apply_eq {c : Chain} {s : Scope} {a : Contract} {pda : Pubkey → Pubkey → Prop}
    {ok : Bool} {result : Pubkey → Option ChainAcct} {k : Pubkey}
    (step : a.Outcome pda s c ok result) (hApp : a.apply c.acctOrEmpty k = c.acctOrEmpty k)
    (live : ∀ r, c.accts k = some r → r.lamports ≠ 0) :
    result k = c.accts k := by
  rcases step.lookup k with keep | ⟨_, _, write⟩
  · exact keep
  · rw [write, hApp]
    cases hc : c.accts k with
    | none => simp [Chain.acctOrEmpty, hc]
    | some r =>
      have hNz := live r hc
      simp [Chain.acctOrEmpty, hc, hNz]

/-! ### 3. Layer-1 `VerifiedHandler` (1 Writable Target, Backed by `Query.Update`) -/

/-- Anchor-like declarative 1-target verified handler.
    Compiles directly to `Query.Update` so the handler IS the formal model. -/
structure VerifiedHandler (ι : Type) (len : UInt64) (α β : Type) where
  target   : ι
  specs    : List (ι × AccountSpec ι)
  distinct : List (ι × ι) := []
  errAlias : UInt64 := Err.invalidAccountData
  read     : Query ι len.toNat α
  compute  : α → UInt64 → Scalar β
  fields   : α → UInt64 → β → LeanSVM.Writes
  event    : α → UInt64 → β → Event

namespace VerifiedHandler
variable {ι α β : Type} {len : UInt64} (h : VerifiedHandler ι len α β)

/-- Direct compilation to `Query.Update` (zero separate functional model). -/
@[inline] def toUpdate : Query.Update ι len α β where
  target  := h.target
  read    := guardedRead h.specs h.errAlias h.distinct h.read
  compute := h.compute
  fields  := h.fields
  event   := h.event

@[inline] def run (clock : SolanaM UInt64) (p : Query.Cursor ι) : SolanaM Unit :=
  h.toUpdate.run clock p

def model (x : Query.Inputs ι) (slot : UInt64) : Contract :=
  h.toUpdate.model x slot

/-- Entrypoint wrapper combining `parsePrefixStrict n` with `h.run`. -/
@[inline] def entry {n : Nat} (h : VerifiedHandler (Fin n) len α β)
    (clock : SolanaM UInt64) (dupErr : UInt64 := Err.invalidAccountData) (input : Ptr) : SolanaM Unit := do
  let cur ← parsePrefixStrict n input dupErr
  h.run clock cur

/-- **Extractor 1a (`bounded`)**: automatic SIMD-0460 read safety from `WellFormed` specs + read bounds. -/
theorem bounded (hWf : ∀ p ∈ h.specs, p.2.WellFormed)
    (hRead : ∀ x, len.toNat ≤ x.ix.size → (∀ p ∈ h.specs, p.2.Sat x p.1) →
      (∀ p ∈ h.distinct, x.key p.1 ≠ x.key p.2) → h.read.bounded x) : h.toUpdate.Bounded :=
  guardedRead_bounded h.specs h.errAlias h.distinct h.read hWf hRead

/-- **Extractor 1b (`safe`)**: automatic write permission, owner, and bounds safety from declared `AccountSpec`. -/
theorem safe {specT : AccountSpec ι} (hMem : (h.target, specT) ∈ h.specs)
    (hWr : specT.writable = true) (hOwn : specT.owner = .program)
    (hFields : ∀ x a slot b, len.toNat ≤ x.ix.size → (∀ p ∈ h.specs, p.2.Sat x p.1) →
      (∀ p ∈ h.distinct, x.key p.1 ≠ x.key p.2) → h.read.eval x = .ok a → (h.compute a slot).eval = .ok b →
      Contract.Fits specT.minSize.toNat (h.fields a slot b).words) : h.toUpdate.Safe := by
  intro x slot fs hOk
  rw [Query.Update.eval_ok] at hOk
  obtain ⟨hIx, a, hFull, b, hComp, rfl⟩ := hOk
  obtain ⟨hSatAll, hDistAll, hReadOk⟩ := (guardedRead_eval_ok_iff h.specs h.errAlias h.distinct h.read x a).mp hFull
  have hSatT := hSatAll (h.target, specT) hMem
  have hOwnEq : (x.acct h.target).owner = x.pid := by simpa [hOwn] using hSatT.owner
  exact ⟨hSatT.writable hWr, hOwnEq, hSatT.fitsWords (hFields x a slot b hIx hSatAll hDistAll hReadOk hComp)⟩

/-- Existential-free backward post-specification: pins EVERY declared guard, the exact `read` value `a`,
    the exact `compute` value `b`, and the exact post-state memory writes. -/
def PostSpec (x : Query.Inputs ι) (slot : UInt64) (w post : SvmState) (p : Ptr) : Prop :=
  len.toNat ≤ x.ix.size ∧ (∀ q ∈ h.specs, q.2.Sat x q.1) ∧ (∀ q ∈ h.distinct, x.key q.1 ≠ x.key q.2) ∧
  match h.read.eval x with
  | .error _ => False
  | .ok a =>
    match (h.compute a slot).eval with
    | .error _ => False
    | .ok b => post.mem = (Contract.writeWords p w (h.fields a slot b).words).mem

/-- **Extractor 2a (`backward_ok`)**: From `h.run clock cur s = .ok () post` (for ANY `cpiHandler`!),
    extracts `PostSpec` with ZERO existentials. -/
theorem backward_ok (bound : h.toUpdate.Bounded) {x : Query.Inputs ι} {cur : Query.Cursor ι}
    {s w post : SvmState} {clock : SolanaM UInt64} {slot : UInt64}
    (packet : cur.ix.len.toNat = x.ix.size) (reads : len.toNat ≤ x.ix.size → Query.Decodes len.toNat x cur s)
    (time : clock s = .ok slot w) (hOk : h.run clock cur s = .ok () post) :
    h.PostSpec x slot w post (AccountView.dataPtr (cur.slot h.target)) := by
  have hPerf := h.toUpdate.performs bound packet reads time
  cases hEv : h.toUpdate.eval x slot with
  | error _ =>
    rw [hEv] at hPerf
    obtain ⟨_, hErr⟩ := hPerf
    rw [show h.toUpdate.run clock cur s = .ok () post from hOk] at hErr
    cases hErr
  | ok fs =>
    rw [hEv] at hPerf
    obtain ⟨_, hRun⟩ := hPerf
    obtain ⟨hIx, a, hFull, b, hComp, hFs⟩ := (Query.Update.eval_ok ..).mp hEv
    obtain ⟨hSat, hDist, hRead⟩ := (guardedRead_eval_ok_iff h.specs h.errAlias h.distinct h.read x a).mp hFull
    rw [show h.toUpdate.run clock cur s = .ok () post from hOk] at hRun
    refine ⟨hIx, hSat, hDist, ?_⟩
    dsimp only [toUpdate] at hComp hFs
    simp only [hRead, hComp]
    simpa [toUpdate, hFs] using event_emit_ok_mem (wordStores_ok_tail hRun.symm)

section ChainExtractors
variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {s : Scope} {pda : Pubkey → Pubkey → Prop} {ok : Bool} {result : Pubkey → Option ChainAcct}

/-- **Extractor 2b (`backward_ok_prefix`)**: Direct backward extraction from `h.entry` on `sPreCpi`
    for ANY `n : Nat`, ANY `VerifyCpiHandler`, and ANY `stackSp`. -/
theorem backward_ok_prefix {n : Nat} (h : VerifiedHandler (Fin n) len α β) (bound : h.toUpdate.Bounded)
    (b : TxSlotBundle c ms sg ix pid ms.length) (hCpi : VerifyCpiHandler) (sp dupErr : UInt64)
    (hLen : n ≤ ms.length) (hNd : ∀ j : Fin n, b.nonDup (prefixIndex n hLen j) = true)
    {clock : SolanaM UInt64} {slot : UInt64} {w post : SvmState}
    (time : clock { b.sPreCpi hCpi with stackSp := sp } = .ok slot w)
    (hOk : h.entry clock dupErr ACC_MEM_LO { b.sPreCpi hCpi with stackSp := sp } = .ok () post) :
    let idx := prefixIndex n hLen
    h.PostSpec (Query.inputs c ms sg ix pid idx) slot w post (b.dataPtr (idx h.target).val) := by
  let st := { b.sPreCpi hCpi with stackSp := sp }
  let idx := prefixIndex n hLen
  unfold entry at hOk
  rw [bind_ok (parsePrefixStrict_valid_mem (s := st) n dupErr b hLen hNd rfl)] at hOk
  exact h.backward_ok bound b.ixSlice_len_toNat
    (fun hIx => Query.decodeSlots b idx hNd (memStackOr_sPreCpi b hCpi sp) hIx) time hOk

/-- **Extractor 3 (`protects`, `nonTarget_unchanged`)**: Foreign-owner protection and non-target
    preservation (combine with `outcome_readOnly_unchanged` for read-only slots). -/
theorem protects {owner : Pubkey} (x : Query.Inputs ι) (slot : UInt64)
    (step : (h.model x slot).Outcome pda s c ok result) (other : s.program ≠ owner)
    (live : ∀ k, metaIsWritable s.metas k = true → ∀ r, c.accts k = some r → r.lamports ≠ 0) :
    Contract.Protects owner c result :=
  step.protects (h.toUpdate.foreign x slot other) live

theorem nonTarget_apply_eq (x : Query.Inputs ι) (slot : UInt64) (db : AccountDb) {k : Pubkey}
    (ne : k ≠ x.key h.target) : (h.model x slot).apply db k = db k := by
  unfold model Query.Update.model
  cases h.toUpdate.eval x slot with
  | error => rfl
  | ok fs => exact Query.Update2.words_other (x.key h.target) k fs db ne

theorem nonTarget_unchanged {k : Pubkey} (x : Query.Inputs ι) (slot : UInt64)
    (step : (h.model x slot).Outcome pda s c ok result) (ne : k ≠ x.key h.target)
    (live : ∀ r, c.accts k = some r → r.lamports ≠ 0) : result k = c.accts k :=
  outcome_unchanged_of_apply_eq step (h.nonTarget_apply_eq x slot c.acctOrEmpty ne) live

/-- **Extractor 4a (`verify_prefix`)**: One-shot forward + bidirectional validation directly for
    `h.entry clock dupErr ACC_MEM_LO` on `StrictInput.Prefix n` (for arbitrary `slot : UInt64`,
    or call `h.toUpdate.verifySlots` / `h.toUpdate.verify` directly for custom routing). -/
theorem verify_prefix {n : Nat} (h : VerifiedHandler (Fin n) len α β)
    (safe : h.toUpdate.Safe) (bound : h.toUpdate.Bounded)
    (S : StrictInput.Prefix n c ms sg ix pid) (dupErr sp slot : UInt64)
    (hLen : n ≤ ms.length) {clock : SolanaM UInt64} {w : SvmState}
    (time : TxExecState (fun _ => False) clock { S.slots.sPre with stackSp := sp } slot w) :
    let idx := prefixIndex n hLen
    let i := idx h.target
    let x := Query.inputs c ms sg ix pid idx
    Verified (h.model x slot) (fun _ _ => False) ⟨pid, ms, sg⟩ c { S.slots.sPre with stackSp := sp }
      (h.entry clock dupErr ACC_MEM_LO) (dirtyData S.slots [i])
      (h.toUpdate.Written x slot (S.slots.dataPtr i) S.slots.sPre) :=
  h.toUpdate.verifySlots safe bound S.slots (prefixIndex n hLen) (fun j => S.full _ j.isLt) sp slot time (by
    dsimp only [entry]
    rw [bind_ok (parsePrefixStrict_valid_mem (s := { S.slots.sPre with stackSp := sp })
      n dupErr S.slots hLen (fun j => S.full _ j.isLt) rfl)]
    rfl)

end ChainExtractors

end VerifiedHandler

/-! ### 4. Layer-1 `VerifiedHandler2` (2 Writable Targets, Backed by `Query.Update2`) -/

/-- Anchor-like declarative 2-target verified handler.
    Compiles directly to `Query.Update2` so the handler IS the formal model. -/
structure VerifiedHandler2 (ι : Type) (len : UInt64) (α β : Type) where
  first    : ι
  second   : ι
  specs    : List (ι × AccountSpec ι)
  distinct : List (ι × ι) := []
  errAlias : UInt64 := Err.invalidAccountData
  read     : Query ι len.toNat α
  compute  : α → UInt64 → Scalar β
  fields₁  : α → UInt64 → β → LeanSVM.Writes
  fields₂  : α → UInt64 → β → LeanSVM.Writes
  event    : α → UInt64 → β → Event

namespace VerifiedHandler2
variable {ι α β : Type} {len : UInt64} (h : VerifiedHandler2 ι len α β)

@[inline] def toUpdate2 : Query.Update2 ι len α β where
  first   := h.first
  second  := h.second
  read    := guardedRead h.specs h.errAlias h.distinct h.read
  compute := h.compute
  fields₁ := h.fields₁
  fields₂ := h.fields₂
  event   := h.event

@[inline] def run (clock : SolanaM UInt64) (p : Query.Cursor ι) : SolanaM Unit :=
  h.toUpdate2.run clock p

def model (x : Query.Inputs ι) (slot : UInt64) : Contract :=
  h.toUpdate2.model x slot

@[inline] def entry {n : Nat} (h : VerifiedHandler2 (Fin n) len α β)
    (clock : SolanaM UInt64) (dupErr : UInt64 := Err.invalidAccountData) (input : Ptr) : SolanaM Unit := do
  let cur ← parsePrefixStrict n input dupErr
  h.run clock cur

/-- **Extractor 1a (`bounded`)**: automatic SIMD-0460 read safety for 2-target handlers. -/
theorem bounded (hWf : ∀ p ∈ h.specs, p.2.WellFormed)
    (hRead : ∀ x, len.toNat ≤ x.ix.size → (∀ p ∈ h.specs, p.2.Sat x p.1) →
      (∀ p ∈ h.distinct, x.key p.1 ≠ x.key p.2) → h.read.bounded x) : h.toUpdate2.Bounded :=
  guardedRead_bounded h.specs h.errAlias h.distinct h.read hWf hRead

/-- **Extractor 1b (`safe`)**: automatic distinctness, write permissions, owners, and bounds for both targets. -/
theorem safe {spec₁ spec₂ : AccountSpec ι}
    (hDist : (h.first, h.second) ∈ h.distinct ∨ (h.second, h.first) ∈ h.distinct)
    (hMem₁ : (h.first, spec₁) ∈ h.specs) (hWr₁ : spec₁.writable = true) (hOwn₁ : spec₁.owner = .program)
    (hMem₂ : (h.second, spec₂) ∈ h.specs) (hWr₂ : spec₂.writable = true) (hOwn₂ : spec₂.owner = .program)
    (hFields : ∀ x a slot b, len.toNat ≤ x.ix.size → (∀ p ∈ h.specs, p.2.Sat x p.1) →
      (∀ p ∈ h.distinct, x.key p.1 ≠ x.key p.2) → h.read.eval x = .ok a → (h.compute a slot).eval = .ok b →
      Contract.Fits spec₁.minSize.toNat (h.fields₁ a slot b).words ∧
      Contract.Fits spec₂.minSize.toNat (h.fields₂ a slot b).words) : h.toUpdate2.Safe := by
  intro x slot fs₁ fs₂ hOk
  rw [Query.Update2.eval_ok] at hOk
  obtain ⟨hIx, a, hFull, b, hComp, rfl, rfl⟩ := hOk
  obtain ⟨hSatAll, hDistAll, hReadOk⟩ := (guardedRead_eval_ok_iff h.specs h.errAlias h.distinct h.read x a).mp hFull
  have hSat₁ := hSatAll (h.first, spec₁) hMem₁
  have hSat₂ := hSatAll (h.second, spec₂) hMem₂
  have hNe : x.key h.first ≠ x.key h.second := hDist.elim (hDistAll _) fun hm => (hDistAll _ hm).symm
  have hOwnEq₁ : (x.acct h.first).owner = x.pid := by simpa [hOwn₁] using hSat₁.owner
  have hOwnEq₂ : (x.acct h.second).owner = x.pid := by simpa [hOwn₂] using hSat₂.owner
  obtain ⟨hFit₁, hFit₂⟩ := hFields x a slot b hIx hSatAll hDistAll hReadOk hComp
  exact ⟨hNe, hSat₁.writable hWr₁, hOwnEq₁, hSat₁.fitsWords hFit₁,
    hSat₂.writable hWr₂, hOwnEq₂, hSat₂.fitsWords hFit₂⟩

/-- Existential-free backward post-specification for 2-target handlers. -/
def PostSpec (x : Query.Inputs ι) (slot : UInt64) (w post : SvmState) (p₁ p₂ : Ptr) : Prop :=
  len.toNat ≤ x.ix.size ∧ (∀ q ∈ h.specs, q.2.Sat x q.1) ∧ (∀ q ∈ h.distinct, x.key q.1 ≠ x.key q.2) ∧
  match h.read.eval x with
  | .error _ => False
  | .ok a =>
    match (h.compute a slot).eval with
    | .error _ => False
    | .ok b =>
      post.mem = (Contract.writeWords p₂
        (Contract.writeWords p₁ w (h.fields₁ a slot b).words) (h.fields₂ a slot b).words).mem

/-- **Extractor 2a (`backward_ok`)**: From `h.run clock cur s = .ok () post` (for ANY `cpiHandler`!),
    extracts `PostSpec` with ZERO existentials. -/
theorem backward_ok (bound : h.toUpdate2.Bounded) {x : Query.Inputs ι} {cur : Query.Cursor ι}
    {s w post : SvmState} {clock : SolanaM UInt64} {slot : UInt64}
    (packet : cur.ix.len.toNat = x.ix.size) (reads : len.toNat ≤ x.ix.size → Query.Decodes len.toNat x cur s)
    (time : clock s = .ok slot w) (hOk : h.run clock cur s = .ok () post) :
    h.PostSpec x slot w post (AccountView.dataPtr (cur.slot h.first))
      (AccountView.dataPtr (cur.slot h.second)) := by
  have hPerf := h.toUpdate2.performs bound packet reads time
  cases hEv : h.toUpdate2.eval x slot with
  | error _ =>
    rw [hEv] at hPerf
    obtain ⟨_, hErr⟩ := hPerf
    rw [show h.toUpdate2.run clock cur s = .ok () post from hOk] at hErr
    cases hErr
  | ok fs =>
    obtain ⟨fs₁, fs₂⟩ := fs
    rw [hEv] at hPerf
    obtain ⟨_, hRun⟩ := hPerf
    obtain ⟨hIx, a, hFull, b, hComp, hFs₁, hFs₂⟩ := (h.toUpdate2.eval_ok x slot fs₁ fs₂).mp hEv
    obtain ⟨hSat, hDist, hRead⟩ := (guardedRead_eval_ok_iff h.specs h.errAlias h.distinct h.read x a).mp hFull
    rw [show h.toUpdate2.run clock cur s = .ok () post from hOk] at hRun
    refine ⟨hIx, hSat, hDist, ?_⟩
    dsimp only [toUpdate2] at hComp hFs₁ hFs₂
    simp only [hRead, hComp]
    simpa [toUpdate2, hFs₁, hFs₂] using
      event_emit_ok_mem (wordStores_ok_tail (wordStores_ok_tail hRun.symm))

section ChainExtractors
variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {s : Scope} {pda : Pubkey → Pubkey → Prop} {ok : Bool} {result : Pubkey → Option ChainAcct}

/-- **Extractor 2b (`backward_ok_prefix`)**: Direct backward extraction from `h.entry` on `sPreCpi`
    for ANY `n : Nat`, ANY `VerifyCpiHandler`, and ANY `stackSp`. -/
theorem backward_ok_prefix {n : Nat} (h : VerifiedHandler2 (Fin n) len α β) (bound : h.toUpdate2.Bounded)
    (b : TxSlotBundle c ms sg ix pid ms.length) (hCpi : VerifyCpiHandler) (sp dupErr : UInt64)
    (hLen : n ≤ ms.length) (hNd : ∀ j : Fin n, b.nonDup (prefixIndex n hLen j) = true)
    {clock : SolanaM UInt64} {slot : UInt64} {w post : SvmState}
    (time : clock { b.sPreCpi hCpi with stackSp := sp } = .ok slot w)
    (hOk : h.entry clock dupErr ACC_MEM_LO { b.sPreCpi hCpi with stackSp := sp } = .ok () post) :
    let idx := prefixIndex n hLen
    h.PostSpec (Query.inputs c ms sg ix pid idx) slot w post
      (b.dataPtr (idx h.first).val) (b.dataPtr (idx h.second).val) := by
  let st := { b.sPreCpi hCpi with stackSp := sp }
  let idx := prefixIndex n hLen
  unfold entry at hOk
  rw [bind_ok (parsePrefixStrict_valid_mem (s := st) n dupErr b hLen hNd rfl)] at hOk
  exact h.backward_ok bound b.ixSlice_len_toNat
    (fun hIx => Query.decodeSlots b idx hNd (memStackOr_sPreCpi b hCpi sp) hIx) time hOk

/-- **Extractor 3 (`protects`, `nonTarget_unchanged`)**: Foreign-owner protection and non-target
    preservation (combine with `outcome_readOnly_unchanged` for read-only slots). -/
theorem protects {owner : Pubkey} (x : Query.Inputs ι) (slot : UInt64)
    (step : (h.model x slot).Outcome pda s c ok result) (other : s.program ≠ owner)
    (live : ∀ k, metaIsWritable s.metas k = true → ∀ r, c.accts k = some r → r.lamports ≠ 0) :
    Contract.Protects owner c result :=
  step.protects (h.toUpdate2.foreign x slot other) live

theorem nonTarget_apply_eq (x : Query.Inputs ι) (slot : UInt64) (db : AccountDb) {k : Pubkey}
    (ne₁ : k ≠ x.key h.first) (ne₂ : k ≠ x.key h.second) :
    (h.model x slot).apply db k = db k := by
  unfold model Query.Update2.model
  cases h.toUpdate2.eval x slot with
  | error => rfl
  | ok fs =>
    simp only [Query.Update2.contract, Contract.apply, toUpdate2]
    rw [Query.Update2.words_other (x.key h.second) k fs.2 _ ne₂,
      Query.Update2.words_other (x.key h.first) k fs.1 _ ne₁]

theorem nonTarget_unchanged {k : Pubkey} (x : Query.Inputs ι) (slot : UInt64)
    (step : (h.model x slot).Outcome pda s c ok result)
    (ne₁ : k ≠ x.key h.first) (ne₂ : k ≠ x.key h.second)
    (live : ∀ r, c.accts k = some r → r.lamports ≠ 0) : result k = c.accts k :=
  outcome_unchanged_of_apply_eq step (h.nonTarget_apply_eq x slot c.acctOrEmpty ne₁ ne₂) live

/-- **Extractor 4a (`verify_prefix`)**: One-shot forward + bidirectional validation directly for
    `h.entry clock dupErr ACC_MEM_LO` on `StrictInput.Prefix n` (call `h.toUpdate2.verifySlots` /
    `h.toUpdate2.verify` directly for custom routing). -/
theorem verify_prefix {n : Nat} (h : VerifiedHandler2 (Fin n) len α β)
    (safe : h.toUpdate2.Safe) (bound : h.toUpdate2.Bounded)
    (S : StrictInput.Prefix n c ms sg ix pid) (dupErr sp slot : UInt64)
    (hLen : n ≤ ms.length) {clock : SolanaM UInt64} {w : SvmState}
    (time : TxExecState (fun _ => False) clock { S.slots.sPre with stackSp := sp } slot w) :
    let idx := prefixIndex n hLen
    let i := idx h.first
    let j := idx h.second
    let x := Query.inputs c ms sg ix pid idx
    Verified (h.model x slot) (fun _ _ => False) ⟨pid, ms, sg⟩ c { S.slots.sPre with stackSp := sp }
      (h.entry clock dupErr ACC_MEM_LO) (dirtyData S.slots [i, j])
      (h.toUpdate2.Written x slot (S.slots.dataPtr i) (S.slots.dataPtr j) S.slots.sPre) :=
  h.toUpdate2.verifySlots safe bound S.slots (prefixIndex n hLen) (fun j => S.full _ j.isLt) sp slot time (by
    dsimp only [entry]
    rw [bind_ok (parsePrefixStrict_valid_mem (s := { S.slots.sPre with stackSp := sp })
      n dupErr S.slots hLen (fun j => S.full _ j.isLt) rfl)]
    rfl)

end ChainExtractors

end VerifiedHandler2

end LeanSVM.Verify.VerifiedHandler
