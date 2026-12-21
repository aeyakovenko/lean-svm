import LeanSVM.Verify.DslCpiEffect
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslCpiBind

Deliverable for `lean-svm#128` Item `#26` — Binding CPI Target + Account Metas + Signer Seeds:
- `invokeBoundSigned`: pins the 32-byte target program pubkey (`requirePubkeyEq program targetProg`)
  before marshaling and invoking `CpiInvokeAuto.invokeSigned`.
- `BoundCpiTrace`: declarative post-state predicate asserting that execution appended **exactly one**
  CPI invocation to `cpiTrace`, targeting the exact 32-byte `targetProg`, with exact `entries`
  account metas, exact `views` infos, exact signer-seeds pointer/count, and valid CPI privileges
  (so any escalated signer is cryptographically authorized by PDA(`seeds`, `callerProgramId`)).
- `invokeBoundSigned_spec` & `invokeBoundSigned_rejects_wrong_target`: generic soundness and
  wrong-target rejection theorems.
- `CpiUpdate2.only_invokes_bound_target` & `VerifiedCpiHandler2.only_invokes_bound_target`:
  end-to-end handler theorems tying `CpiUpdate2` / `VerifiedCpiHandler2` directly to `BoundCpiTrace`
  and exact PDA signer seed derivation (directly usable by Oracle crank → Core `UpdateOracle`).
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslCpiBind

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.AccountFrameAuto LeanSVM.Verify.DslCpiEffect
open LeanSVM.Verify.DispatchAuto LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward

/-! ### 1. Bound CPI Combinator (`invokeBoundSigned`) & Target/Meta/PDA Predicates -/

/-- Declarative account-meta entry `(account, isWritable, isSigner)` (definitionally equal to
    `CpiInvokeAuto.MetaEntry`, avoiding `CpiInvokeAuto` leaks in `Svm.Decl` `Impl` signatures). -/
abbrev BoundMetaEntry := AccountView × UInt8 × UInt8

/-- Invoke a CPI via `invokeSigned` after checking that `program`'s 32-byte key equals `targetProg`. -/
@[inline] def invokeBoundSigned (targetProg : Pubkey) (reserve : UInt64)
    (program : AccountView) (ix : ByteSlice) (entries : List BoundMetaEntry)
    (views : List AccountView) (groups count : Ptr)
    (err : UInt64 := Err.incorrectProgramId) : SolanaM Unit := do
  requirePubkeyEq program targetProg err
  invokeSigned reserve program ix entries views groups count

/-- Declarative witness that a CPI transition from `s` to `t` (through marshaled state `u` and
    call arguments `call`) invoked **only** a single CPI to exact 32-byte `targetProg`, with
    exact `entries` account metas, exact `views` infos, exact signer seeds `(groups, count)`,
    and valid runtime privilege escalation. -/
structure BoundCpiTrace (targetProg : Pubkey) (program : AccountView) (ix : ByteSlice)
    (entries : List MetaEntry) (views : List AccountView) (groups count : Ptr)
    (s u t : SvmState) (call : CpiCallArgs) : Prop where
  wire       : CpiInvokeSpec s u call program ix entries views
  signed     : SignedCpiCallSpec call u t
  targetEq   : readPubkey u (call.inv u).progKeyPtr = targetProg
  metasEq    : decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat =
                 expectedCpiMetasList entries
  infosEq    : (call.inv u).infos = expectedCpiInfosList s call.infosPtr views
  seedsEq    : (call.inv u).seedsPtr = groups ∧ (call.inv u).seedsLen = count
  privValid  : cpiPrivilegesValid u.mem (call.inv u) = true
  onlyThis   : t.cpiTrace = s.cpiTrace ++ [call.inv u]

/-- Extract the exact PDA signer derivation from a `BoundCpiTrace` for any escalated signer meta
    `(i, m, info)` that was NOT already a caller transaction signer. -/
theorem BoundCpiTrace.escalated_signer_is_pda
    {targetProg : Pubkey} {program : AccountView} {ix : ByteSlice}
    {entries : List MetaEntry} {views : List AccountView} {groups count : Ptr}
    {s u t : SvmState} {call : CpiCallArgs}
    (_b : BoundCpiTrace targetProg program ix entries views groups count s u t call)
    {i : Nat} {m : CpiAccountMeta} {info : CpiAccountInfo}
    (entry : CpiMetaSpec u.mem (call.inv u) i m info)
    (hSg : m.isSigner = true)
    (hNotCallerSigner : (cpiCallerPrivileges u.callerSlotPrivileges u.mem info).1 = false) :
    ∃ seeds ∈ CpiCallSpec.decodedSignerSeeds call u,
      pdaDerive seeds u.callerProgramId = pubkeyToBytes (readPubkey u info.keyPtr) ∧
      Ed25519.isOffCurveBytes (pdaDerive seeds u.callerProgramId) = true :=
  entry.pda hSg hNotCallerSigner

/-- When the caller supplies a single decoded signer seed group `[expectedSeeds]` (`decodedSignerSeeds
    = [expectedSeeds]`), any escalated signer MUST be the exact PDA(`expectedSeeds`, `pid`)! -/
theorem BoundCpiTrace.escalated_signer_eq_pda
    {targetProg pid : Pubkey} {program : AccountView} {ix : ByteSlice}
    {entries : List MetaEntry} {views : List AccountView} {groups count : Ptr}
    {s u t : SvmState} {call : CpiCallArgs}
    (b : BoundCpiTrace targetProg program ix entries views groups count s u t call)
    {i : Nat} {m : CpiAccountMeta} {info : CpiAccountInfo}
    {expectedSeeds : List UInt8}
    (hPid : s.callerProgramId = pubkeyToBytes pid)
    (hSeeds : CpiCallSpec.decodedSignerSeeds call u = [expectedSeeds])
    (entry : CpiMetaSpec u.mem (call.inv u) i m info)
    (hSg : m.isSigner = true)
    (hNotCallerSigner : (cpiCallerPrivileges u.callerSlotPrivileges u.mem info).1 = false) :
    pdaDerive expectedSeeds (pubkeyToBytes pid) = pubkeyToBytes (readPubkey u info.keyPtr) ∧
    Ed25519.isOffCurveBytes (pdaDerive expectedSeeds (pubkeyToBytes pid)) = true := by
  obtain ⟨seeds, hMem, hDer, hCurve⟩ := b.escalated_signer_is_pda entry hSg hNotCallerSigner
  rw [hSeeds, List.mem_singleton] at hMem
  subst hMem
  rw [b.wire.caller, hPid] at hDer hCurve
  exact ⟨hDer, hCurve⟩

/-- When `s.cpiTrace = []` (fresh transaction entry), `BoundCpiTrace` guarantees `t.cpiTrace`
    contains literally ONE invocation (to `targetProg`), and zero other CPIs. -/
theorem BoundCpiTrace.singleton_trace
    {targetProg : Pubkey} {program : AccountView} {ix : ByteSlice}
    {entries : List MetaEntry} {views : List AccountView} {groups count : Ptr}
    {s u t : SvmState} {call : CpiCallArgs}
    (b : BoundCpiTrace targetProg program ix entries views groups count s u t call)
    (hEmpty : s.cpiTrace = []) :
    t.cpiTrace = [call.inv u] := by
  rw [b.onlyThis, hEmpty, List.nil_append]

private theorem readPubkey_eq_above {s u : SvmState} {p : Ptr}
    (hAbove : ∀ x, s.stackSp.toNat ≤ x.toNat → u.mem x = s.mem x)
    (hLo : s.stackSp.toNat ≤ p.toNat) (hNW : p.toNat + 32 ≤ 2 ^ 64) :
    readPubkey u p = readPubkey s p := by
  have hByte : ∀ k : Nat, k < 32 → u.mem (p + UInt64.ofNat k) = s.mem (p + UInt64.ofNat k) := by
    intro k hk
    apply hAbove
    have hK : (UInt64.ofNat k).toNat = k := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    rw [UInt64.toNat_add, hK, Nat.mod_eq_of_lt (by omega)]
    omega
  have hWord : ∀ off : Nat, off + 8 ≤ 32 →
      u.readU64 (p + UInt64.ofNat off) = s.readU64 (p + UInt64.ofNat off) := by
    intro off hOff
    have hSub : ∀ j : Nat, j < 8 →
        u.mem ((p + UInt64.ofNat off) + UInt64.ofNat j) =
          s.mem ((p + UInt64.ofNat off) + UInt64.ofNat j) := by
      intro j hj
      have hEq : (p + UInt64.ofNat off) + UInt64.ofNat j = p + UInt64.ofNat (off + j) := by
        apply UInt64.toNat_inj.mp
        have hO : (UInt64.ofNat off).toNat = off := by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        have hJ : (UInt64.ofNat j).toNat = j := by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        have hOJ : (UInt64.ofNat (off + j)).toNat = off + j := by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add, hO, hJ, hOJ,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      rw [hEq]
      exact hByte (off + j) (by omega)
    have hU32 : ∀ q : Ptr, (∀ j < 4, u.mem (q + UInt64.ofNat j) = s.mem (q + UInt64.ofNat j)) →
        u.readU32 q = s.readU32 q := by
      intro q hq
      unfold SvmState.readU32
      have h0 := hq 0 (by decide)
      have h1 := hq 1 (by decide)
      have h2 := hq 2 (by decide)
      have h3 := hq 3 (by decide)
      simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0,
        show UInt64.ofNat 1 = 1 from rfl,
        show UInt64.ofNat 2 = 2 from rfl,
        show UInt64.ofNat 3 = 3 from rfl] at h0 h1 h2 h3
      rw [h0, h1, h2, h3]
    unfold SvmState.readU64
    have hLo32 := hU32 (p + UInt64.ofNat off) (fun j hj => hSub j (by omega))
    have hHi32 := hU32 ((p + UInt64.ofNat off) + 4) (fun j hj => by
      have hEq : ((p + UInt64.ofNat off) + 4) + UInt64.ofNat j =
          (p + UInt64.ofNat off) + UInt64.ofNat (4 + j) := by
        apply UInt64.toNat_inj.mp
        have hO : (UInt64.ofNat off).toNat = off := by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        have hJ : (UInt64.ofNat j).toNat = j := by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        have h4J : (UInt64.ofNat (4 + j)).toNat = 4 + j := by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        have hPO : (p + UInt64.ofNat off).toNat = p.toNat + off := by
          rw [UInt64.toNat_add, hO, Nat.mod_eq_of_lt (by omega)]
        rw [UInt64.toNat_add, UInt64.toNat_add, hPO, UInt64.toNat_add, hPO,
          show (4 : UInt64).toNat = 4 from rfl, hJ, h4J,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      rw [hEq]
      exact hSub (4 + j) (by omega))
    rw [hLo32, hHi32]
  unfold readPubkey
  have h0 := hWord 0 (by decide)
  have h8 := hWord 8 (by decide)
  have h16 := hWord 16 (by decide)
  have h24 := hWord 24 (by decide)
  simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at h0
  change Pubkey.mk (u.readU64 p) (u.readU64 (p + UInt64.ofNat 8))
      (u.readU64 (p + UInt64.ofNat 16)) (u.readU64 (p + UInt64.ofNat 24)) =
    Pubkey.mk (s.readU64 p) (s.readU64 (p + UInt64.ofNat 8))
      (s.readU64 (p + UInt64.ofNat 16)) (s.readU64 (p + UInt64.ofNat 24))
  rw [h0, h8, h16, h24]

private theorem readU64_eq_above {s u : SvmState} {p : Ptr}
    (hAbove : ∀ x, s.stackSp.toNat ≤ x.toNat → u.mem x = s.mem x)
    (hLo : s.stackSp.toNat ≤ p.toNat) (hNW : p.toNat + 8 ≤ 2 ^ 64) :
    u.readU64 p = s.readU64 p :=
  readU64_eq_of_memEqRange hNW fun x hx => hAbove x (Nat.le_trans hLo hx.1)

/-- **True 32-Byte Meta-Key Binding (`BoundCpiTrace.meta_keys_bound`)**:
    Every decoded `CpiAccountMeta` in the invoked CPI resolves in `u` to the exact 32-byte key
    `accKey s (entries[i].1)` and exact `(isWritable, isSigner)` flags of `entries[i]`! -/
theorem BoundCpiTrace.meta_keys_bound
    {targetProg : Pubkey} {program : AccountView} {ix : ByteSlice}
    {entries : List MetaEntry} {views : List AccountView} {groups count : Ptr}
    {s u t : SvmState} {call : CpiCallArgs}
    (b : BoundCpiTrace targetProg program ix entries views groups count s u t call)
    (hKeysLive : ∀ e ∈ entries, s.stackSp.toNat ≤ e.1.keyPtr.toNat ∧ e.1.keyPtr.toNat + 32 ≤ 2 ^ 64) :
    let decoded := decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat
    decoded.map (fun m => (readPubkey u m.pubkeyPtr, m.isWritable, m.isSigner)) =
      entries.map (fun e => (accKey s e.1, e.2.1 != 0, e.2.2 != 0)) := by
  dsimp only
  rw [b.metasEq]
  have hAbove := b.wire.above
  clear b
  induction entries with
  | nil => rfl
  | cons e rest ih =>
    have hE := hKeysLive e List.mem_cons_self
    have hRest := ih (fun e' he' => hKeysLive e' (List.mem_cons_of_mem e he'))
    simp only [expectedCpiMetasList, List.map_cons, List.cons.injEq, Prod.mk.injEq, accKey]
    exact ⟨⟨readPubkey_eq_above hAbove hE.1 hE.2, rfl, rfl⟩, hRest⟩

/-- Valid ABI bounds on each seed slice in a `SeedTable` (each slice `≤ MAX_PDA_SEED_LEN` and
    non-null when non-empty). -/
def SeedPartsValid (parts : List ByteSlice) : Prop :=
  parts.length ≤ MAX_PDA_SEEDS.toNat ∧
  ∀ part ∈ parts, part.len ≤ MAX_PDA_SEED_LEN ∧ (part.len ≠ 0 → part.ptr ≠ 0)

private theorem memReadBytes_eq_readBytes (s : SvmState) (p : Ptr) :
    ∀ n : Nat, memReadBytes s.mem p n = s.readBytes p n
  | 0 => rfl
  | n + 1 => by
    simp only [memReadBytes, SvmState.readBytes, SvmState.readU8, memReadBytes_eq_readBytes s (p + 1) n]

private theorem seedTable_decode_some {s u : SvmState} {p : Ptr} {parts : List ByteSlice}
    (table : SeedTable s p parts)
    (agree : ∀ x, s.stackSp.toNat ≤ x.toNat → u.mem x = s.mem x)
    (hValid : ∀ part ∈ parts, part.len ≤ MAX_PDA_SEED_LEN ∧ (part.len ≠ 0 → part.ptr ≠ 0)) :
    decodeSignerSeedGroup u.mem p parts.length = some (seedBytes s parts) := by
  induction table with
  | nil _ => rfl
  | @cons p part rest lo nw ptr len live endPtr _ ih =>
    have hPart := hValid part List.mem_cons_self
    have hRest := ih (fun q hq => hValid q (List.mem_cons_of_mem part hq))
    have at8 : (p + 8).toNat = p.toNat + 8 :=
      u64_add_ofNat_toNat_noWrap (a := p) (k := 8) (by omega)
    have p0 : u.readU64 p = part.ptr := (readU64_eq_above agree lo (by omega)).trans ptr
    have p8 : u.readU64 (p + 8) = part.len :=
      (readU64_eq_above (p := p + 8) agree (by omega) (by omega)).trans len
    have hNotBad : (part.len > MAX_PDA_SEED_LEN || (part.len != 0 && part.ptr == 0)) = false := by
      have h1 : decide (part.len > MAX_PDA_SEED_LEN) = false :=
        decide_eq_false (Nat.not_lt.mpr (UInt64.le_iff_toNat_le.mp hPart.1))
      have h2 : (part.len != 0 && part.ptr == 0) = false := by
        by_cases hz : part.len = 0
        · simp [hz]
        · have hPtrNe := hPart.2 hz
          have hBeq : (part.ptr == 0) = false := beq_false_of_ne hPtrNe
          simp [hBeq]
      simp [h1, h2]
    simp only [List.length_cons, decodeSignerSeedGroup, memReadU64_eq_readU64, p0, p8, hNotBad,
      Bool.false_eq_true, ↓reduceIte, hRest]
    change some (memReadBytes u.mem part.ptr part.len.toNat ++ seedBytes s rest) =
      some (s.readBytes part.ptr part.len.toNat ++ seedBytes s rest)
    rw [memReadBytes_eq_readBytes]
    congr 1
    exact congrArg (· ++ seedBytes s rest) (SvmState.readBytes_eq_of_mem_eq _ _ _ _ endPtr
      fun x low _ => agree x (Nat.le_trans live low))

/-- **True Signer-Seed Byte Binding (`BoundCpiTrace.decoded_signer_seeds_eq`)**:
    Given caller-owned `SignerGroup s groups parts` (with `count = 1`, `groups ≠ 0`, valid seed
    slice bounds, and 32B `callerProgramId`), proves DIRECTLY from stack/memory descriptors that
    the invoked CPI's decoded signer seeds equal `[seedBytes s parts]` — ZERO assumptions! -/
theorem BoundCpiTrace.decoded_signer_seeds_eq
    {targetProg : Pubkey} {program : AccountView} {ix : ByteSlice}
    {entries : List MetaEntry} {views : List AccountView} {groups : Ptr}
    {s u t : SvmState} {call : CpiCallArgs} {parts : List ByteSlice}
    (b : BoundCpiTrace targetProg program ix entries views groups 1 s u t call)
    (hCallSeeds : call.seedsPtr = groups ∧ call.seedsLen = 1)
    (hGrpNe : groups ≠ 0)
    (hPidLen : s.callerProgramId.length = 32)
    (hGroup : SignerGroup s groups parts)
    (hTableNe : parts.length ≠ 0 → s.readU64 groups ≠ 0)
    (hPartsValid : SeedPartsValid parts) :
    CpiCallSpec.decodedSignerSeeds call u = [seedBytes s parts] := by
  rcases call with ⟨ixP, infP, infL, sP, sL⟩
  dsimp only at hCallSeeds
  rcases hCallSeeds with ⟨hSP, hSL⟩
  cases hSP
  cases hSL
  obtain ⟨lo, nw, hCnt, hTable⟩ := hGroup
  have at8 : (groups + 8).toNat = groups.toNat + 8 :=
    u64_add_ofNat_toNat_noWrap (a := groups) (k := 8) (by omega)
  have uBase : u.readU64 groups = s.readU64 groups := readU64_eq_above b.wire.above lo (by omega)
  have uCnt : u.readU64 (groups + 8) = s.readU64 (groups + 8) :=
    readU64_eq_above (p := groups + 8) b.wire.above (by omega) (by omega)
  have hCntLe : s.readU64 (groups + 8) ≤ MAX_PDA_SEEDS := by
    rw [UInt64.le_iff_toNat_le, hCnt]
    exact hPartsValid.1
  have hDecode : decodeSignerSeedGroup u.mem (u.readU64 groups) (u.readU64 (groups + 8)).toNat =
      some (seedBytes s parts) := by
    rw [uBase, uCnt, hCnt]
    exact seedTable_decode_some hTable b.wire.above hPartsValid.2
  have hNotSkip : ((1 : UInt64) == 0 || (1 : UInt64) > MAX_CPI_SIGNERS || groups == 0) = false := by
    have hNe : (groups == 0) = false := beq_false_of_ne hGrpNe
    simp [hNe, MAX_CPI_SIGNERS]
  have hNotBadGrp : (u.readU64 (groups + 8) > MAX_PDA_SEEDS ||
      (u.readU64 (groups + 8) != 0 && u.readU64 groups == 0) ||
      u.callerProgramId.length != 32) = false := by
    have hA : decide (u.readU64 (groups + 8) > MAX_PDA_SEEDS) = false := by
      rw [uCnt]
      exact decide_eq_false (Nat.not_lt.mpr (UInt64.le_iff_toNat_le.mp hCntLe))
    have hB : (u.readU64 (groups + 8) != 0 && u.readU64 groups == 0) = false := by
      rw [uBase, uCnt]
      by_cases hz : (s.readU64 (groups + 8)) = 0
      · simp [hz]
      · have hPos : parts.length ≠ 0 := by
          rw [← hCnt]
          intro hZ
          exact hz (UInt64.toNat_inj.mp hZ)
        have hBeq : (s.readU64 groups == 0) = false := beq_false_of_ne (hTableNe hPos)
        simp [hBeq]
    have hC : (u.callerProgramId.length != 32) = false := by
      rw [b.wire.caller, hPidLen]
      rfl
    simp [hA, hB, hC]
  have hNotBadMem : (memReadU64 u.mem (groups + 8) > MAX_PDA_SEEDS ||
      (memReadU64 u.mem (groups + 8) != 0 && memReadU64 u.mem groups == 0) ||
      u.callerProgramId.length != 32) = false := by
    simp only [memReadU64_eq_readU64]
    exact hNotBadGrp
  unfold CpiCallSpec.decodedSignerSeeds
  dsimp only
  rw [hNotSkip]
  simp only [Bool.false_eq_true, ↓reduceIte,
    List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Nat.mul_zero,
    show UInt64.ofNat 0 = 0 from rfl, u64_add_0]
  change (List.filterMap id [if (memReadU64 u.mem (groups + 8) > MAX_PDA_SEEDS ||
      (memReadU64 u.mem (groups + 8) != 0 && memReadU64 u.mem groups == 0) ||
      u.callerProgramId.length != 32) = true then none
    else decodeSignerSeedGroup u.mem (memReadU64 u.mem groups) (memReadU64 u.mem (groups + 8)).toNat]) = _
  rw [hNotBadMem]
  simp only [Bool.false_eq_true, ↓reduceIte, memReadU64_eq_readU64, hDecode, List.filterMap, id]

/-- **End-to-End Discharged PDA Signer Binding (`BoundCpiTrace.escalated_signer_eq_pda_of_group`)**:
    Combines `decoded_signer_seeds_eq` and `SignerGroup.derives` to prove with ZERO seed assumptions
    that ANY escalated signer meta `(i, m, info)` is signed by the EXACT `seedBytes s parts`
    under `pid` AND is off-curve (`ConcreteIsOffCurvePda`)! -/
theorem BoundCpiTrace.escalated_signer_eq_pda_of_group
    {targetProg pid : Pubkey} {program : AccountView} {ix : ByteSlice}
    {entries : List MetaEntry} {views : List AccountView} {groups : Ptr}
    {s u t : SvmState} {call : CpiCallArgs} {parts : List ByteSlice}
    (b : BoundCpiTrace targetProg program ix entries views groups 1 s u t call)
    (hCallSeeds : call.seedsPtr = groups ∧ call.seedsLen = 1)
    (hGrpNe : groups ≠ 0)
    (hPid : s.callerProgramId = pubkeyToBytes pid)
    (hGroup : SignerGroup s groups parts)
    (hTableNe : parts.length ≠ 0 → s.readU64 groups ≠ 0)
    (hPartsValid : SeedPartsValid parts)
    {i : Nat} {m : CpiAccountMeta} {info : CpiAccountInfo}
    (entry : CpiMetaSpec u.mem (call.inv u) i m info)
    (hSg : m.isSigner = true)
    (hNotCallerSigner : (cpiCallerPrivileges u.callerSlotPrivileges u.mem info).1 = false) :
    CpiCallSpec.decodedSignerSeeds call u = [seedBytes s parts] ∧
    pdaDerive (seedBytes s parts) (pubkeyToBytes pid) = pubkeyToBytes (readPubkey u info.keyPtr) ∧
    ConcreteIsOffCurvePda (readPubkey u info.keyPtr) := by
  have hPidLen : s.callerProgramId.length = 32 := by
    rw [hPid]
    simp [pubkeyToBytes, u64ToLeBytes]
  have hSeeds := b.decoded_signer_seeds_eq hCallSeeds hGrpNe hPidLen hGroup hTableNe hPartsValid
  have hValid : cpiSignedBySeeds u.mem u.callerProgramId info.keyPtr (call.inv u).seedsPtr
      (call.inv u).seedsLen = true :=
    (entry.signer hSg).resolve_left (by
      change (cpiCallerPrivileges u.callerSlotPrivileges u.mem info).1 = true → _
      rw [hNotCallerSigner]
      decide)
  rw [b.seedsEq.1, b.seedsEq.2] at hValid
  have hDer := hGroup.derives b.wire.above hValid
  rw [b.wire.caller, hPid] at hDer
  exact ⟨hSeeds, hDer.1, hDer.2⟩

/-- **Main Soundness Theorem (`invokeBoundSigned_spec`)**:
    Any successful execution of `invokeBoundSigned` produces a full `BoundCpiTrace` proving:
    - Exact 32-byte target program pubkey (`targetProg`),
    - Exact account metas (`entries`) and infos (`views`),
    - Exact signer-seeds pointer/count `(groups, count)` and valid privilege escalation (PDA seeds),
    - Single CPI appended to `cpiTrace`, plus caller frame preservation. -/
theorem invokeBoundSigned_spec {targetProg : Pubkey} {reserve : UInt64} {s t : SvmState}
    {program : AccountView} {ix : ByteSlice} {entries : List MetaEntry}
    {views : List AccountView} {groups count err : UInt64}
    (aligned : ((reserve + 7) &&& 0xfffffffffffffff8) = reserve)
    (fit : 40 + 16 * entries.length + 56 * views.length ≤ reserve.toNat)
    (room : StackRoom s reserve.toNat)
    (headers : ∀ a ∈ views, ACC_MEM_LO.toNat ≤ a.toNat ∧ a.toNat + 88 ≤ 2 ^ 64)
    (hProgAbove : s.stackSp.toNat ≤ program.keyPtr.toNat)
    (hProgNW : program.keyPtr.toNat + 32 ≤ 2 ^ 64)
    (run : invokeBoundSigned targetProg reserve program ix entries views groups count err s = .ok () t) :
    ∃ u, BoundCpiTrace targetProg program ix entries views groups count s u t
      (callArgs (s.stackSp - reserve) entries views groups count) := by
  unfold invokeBoundSigned at run
  obtain ⟨⟨⟩, s₁, hPin, hInv⟩ := (bind_ok_iff ..).mp run
  obtain ⟨hS1, hKeyEq⟩ := requirePubkeyEq_ok_iff.mp hPin
  cases hS1
  obtain ⟨u, _, wire, signed, _⟩ := invokeSigned_spec aligned fit room headers hInv
  have hTarget : readPubkey u ((callArgs (s.stackSp - reserve) entries views groups count).inv u).progKeyPtr =
      targetProg := by
    rw [wire.programPtr, readPubkey_eq_above wire.above hProgAbove hProgNW]
    exact hKeyEq
  have hTrace : t.cpiTrace = s.cpiTrace ++
      [(callArgs (s.stackSp - reserve) entries views groups count).inv u] := by
    rw [signed.trace, wire.trace]
  exact ⟨u, {
    wire      := wire
    signed    := signed
    targetEq  := hTarget
    metasEq   := wire.metas
    infosEq   := wire.infos
    seedsEq   := ⟨rfl, rfl⟩
    privValid := signed.privileges
    onlyThis  := hTrace
  }⟩

/-- **Wrong-Target Rejection Theorem**: if `program`'s 32-byte key differs from `targetProg`,
    `invokeBoundSigned` immediately rejects with `err` without mutating state or `cpiTrace`. -/
theorem invokeBoundSigned_rejects_wrong_target {targetProg : Pubkey} {reserve : UInt64}
    {s : SvmState} {program : AccountView} {ix : ByteSlice} {entries : List MetaEntry}
    {views : List AccountView} {groups count err : UInt64}
    (hNe : accKey s program ≠ targetProg) :
    invokeBoundSigned targetProg reserve program ix entries views groups count err s = .err err s := by
  unfold invokeBoundSigned requirePubkeyEq accKey readPubkey at *
  cases targetProg with
  | mk w0 w1 w2 w3 =>
    simp only [Bind.bind, SolanaM.bind, loadU64, rawLoadU64, u64_add_0, SolanaM.require]
    have hF : (s.readU64 (AccountView.keyPtr program) == w0 &&
        s.readU64 (AccountView.keyPtr program + 8) == w1 &&
        s.readU64 (AccountView.keyPtr program + 16) == w2 &&
        s.readU64 (AccountView.keyPtr program + 24) == w3) = false := by
      cases hB : (s.readU64 (AccountView.keyPtr program) == w0 &&
          s.readU64 (AccountView.keyPtr program + 8) == w1 &&
          s.readU64 (AccountView.keyPtr program + 16) == w2 &&
          s.readU64 (AccountView.keyPtr program + 24) == w3) with
      | false => rfl
      | true =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hB
        exact absurd (by
          simp only [Pubkey.mk.injEq]
          exact ⟨hB.1.1.1, hB.1.1.2, hB.1.2, hB.2⟩) hNe
    simp [hF, SolanaM.fail]

/-! ### 2. Pairing `Query.CpiUpdate2` & `VerifiedCpiHandler2` with `BoundCpiTrace` -/

/-- Specification bundle for a `CpiUpdate2` whose `after` continuation invokes `invokeBoundSigned`. -/
structure BoundCpiSpec (ι α β : Type) where
  targetProg : Pubkey
  reserve    : UInt64
  progSlot   : ι
  ixSlice    : α → UInt64 → β → Query.Cursor ι → ByteSlice
  entries    : α → UInt64 → β → Query.Cursor ι → List BoundMetaEntry
  views      : α → UInt64 → β → Query.Cursor ι → List AccountView
  groups     : α → UInt64 → β → Query.Cursor ι → Ptr
  count      : α → UInt64 → β → Query.Cursor ι → Ptr
  err        : UInt64 := Err.incorrectProgramId

/-- Canonical `after` continuation for `CpiUpdate2` / `VerifiedCpiHandler2` invoking `invokeBoundSigned`. -/
@[inline] def BoundCpiSpec.toAfter {ι α β : Type} (spec : BoundCpiSpec ι α β)
    (a : α) (slot : UInt64) (b : β) (p : Query.Cursor ι) : SolanaM Unit :=
  invokeBoundSigned spec.targetProg spec.reserve (p.slot spec.progSlot)
    (spec.ixSlice a slot b p) (spec.entries a slot b p) (spec.views a slot b p)
    (spec.groups a slot b p) (spec.count a slot b p) spec.err

private theorem writeWords_eq_fold (p : Ptr) (fs : Contract.Words) (tail : SolanaM Unit) (w : SvmState) :
    wordStores p fs tail w = tail (Contract.writeWords p w fs) := by
  induction fs generalizing w with
  | nil => rfl
  | cons _ _ ih => exact ih _

/-- **Handler-Level Binding Theorem (`CpiUpdate2.only_invokes_bound_target`)**:
    For ANY `Query.CpiUpdate2` whose `after` is `spec.toAfter`, every successful `u.run clock p s = .ok () t`
    guarantees:
    1. `u.eval x slot = .ok (a, b, fs₁, fs₂)`, and
    2. From the post-local-write `mid` state, execution produces a full `BoundCpiTrace` targeting
       EXACT 32-byte `spec.targetProg`, with EXACT metas/views/seeds and single-CPI `cpiTrace`! -/
theorem CpiUpdate2.only_invokes_bound_target {ι α β : Type} {len : UInt64}
    (u : Query.CpiUpdate2 ι len α β) (spec : BoundCpiSpec ι α β)
    (hAfter : u.after = spec.toAfter) (bound : u.Bounded)
    {x : Query.Inputs ι} {p : Query.Cursor ι} {s w t : SvmState}
    {clock : SolanaM UInt64} {slot : UInt64}
    (packet : p.ix.len.toNat = x.ix.size)
    (reads : len.toNat ≤ x.ix.size → Query.Decodes len.toNat x p s)
    (time : clock s = .ok slot w)
    (aligned : ((spec.reserve + 7) &&& 0xfffffffffffffff8) = spec.reserve)
    (hFit : ∀ a b, 40 + 16 * (spec.entries a slot b p).length +
        56 * (spec.views a slot b p).length ≤ spec.reserve.toNat)
    (hRoom : ∀ a b fs₁ fs₂,
      let mid := Contract.writeWords (AccountView.dataPtr (p.slot u.second))
        (Contract.writeWords (AccountView.dataPtr (p.slot u.first)) w fs₁) fs₂
      u.eval x slot = .ok (a, b, fs₁, fs₂) → StackRoom mid spec.reserve.toNat)
    (hHeaders : ∀ a b, ∀ v ∈ spec.views a slot b p,
      ACC_MEM_LO.toNat ≤ v.toNat ∧ v.toNat + 88 ≤ 2 ^ 64)
    (hProgAbove : w.stackSp.toNat ≤ (p.slot spec.progSlot).keyPtr.toNat)
    (hProgNW : (p.slot spec.progSlot).keyPtr.toNat + 32 ≤ 2 ^ 64)
    (run : u.run clock p s = .ok () t) :
    ∃ a b fs₁ fs₂ uPost, u.eval x slot = .ok (a, b, fs₁, fs₂) ∧
      let mid := Contract.writeWords (AccountView.dataPtr (p.slot u.second))
        (Contract.writeWords (AccountView.dataPtr (p.slot u.first)) w fs₁) fs₂
      BoundCpiTrace spec.targetProg (p.slot spec.progSlot)
        (spec.ixSlice a slot b p) (spec.entries a slot b p) (spec.views a slot b p)
        (spec.groups a slot b p) (spec.count a slot b p) mid uPost t
        (callArgs (mid.stackSp - spec.reserve) (spec.entries a slot b p) (spec.views a slot b p)
          (spec.groups a slot b p) (spec.count a slot b p)) := by
  have perf := u.performs bound packet reads time
  cases hEv : u.eval x slot with
  | error e =>
    rw [hEv] at perf
    obtain ⟨t', hErr⟩ := perf
    rw [run] at hErr
    cases hErr
  | ok r =>
    obtain ⟨a, b, fs₁, fs₂⟩ := r
    rw [hEv] at perf
    dsimp only [Query.CpiUpdate2.Performs] at perf
    rw [writeWords_eq_fold, writeWords_eq_fold, hAfter] at perf
    rw [run] at perf
    have hCall : invokeBoundSigned spec.targetProg spec.reserve (p.slot spec.progSlot)
        (spec.ixSlice a slot b p) (spec.entries a slot b p) (spec.views a slot b p)
        (spec.groups a slot b p) (spec.count a slot b p) spec.err
        (Contract.writeWords (AccountView.dataPtr (p.slot u.second))
          (Contract.writeWords (AccountView.dataPtr (p.slot u.first)) w fs₁) fs₂) = .ok () t :=
      perf.symm
    have hSpMid : (Contract.writeWords (AccountView.dataPtr (p.slot u.second))
        (Contract.writeWords (AccountView.dataPtr (p.slot u.first)) w fs₁) fs₂).stackSp = w.stackSp := by
      have hSp : ∀ (ptr : Ptr) (st : SvmState) (fs : Contract.Words),
          (Contract.writeWords ptr st fs).stackSp = st.stackSp := by
        intro ptr st fs
        induction fs generalizing st with
        | nil => rfl
        | cons _ _ ih => exact ih _
      rw [hSp, hSp]
    obtain ⟨uPost, hTrace⟩ := invokeBoundSigned_spec aligned (hFit a b) (hRoom a b fs₁ fs₂ hEv)
      (hHeaders a b) (hSpMid ▸ hProgAbove) hProgNW hCall
    exact ⟨a, b, fs₁, fs₂, uPost, rfl, hTrace⟩

/-- Direct wrapper of `CpiUpdate2.only_invokes_bound_target` for `VerifiedCpiHandler2`. -/
theorem VerifiedCpiHandler2.only_invokes_bound_target {ι α β : Type} {len : UInt64}
    (h : VerifiedCpiHandler2 ι len α β) (spec : BoundCpiSpec ι α β)
    (hAfter : h.after = spec.toAfter) (bound : h.toCpiUpdate2.Bounded)
    {x : Query.Inputs ι} {p : Query.Cursor ι} {s w t : SvmState}
    {clock : SolanaM UInt64} {slot : UInt64}
    (packet : p.ix.len.toNat = x.ix.size)
    (reads : len.toNat ≤ x.ix.size → Query.Decodes len.toNat x p s)
    (time : clock s = .ok slot w)
    (aligned : ((spec.reserve + 7) &&& 0xfffffffffffffff8) = spec.reserve)
    (hFit : ∀ a b, 40 + 16 * (spec.entries a slot b p).length +
        56 * (spec.views a slot b p).length ≤ spec.reserve.toNat)
    (hRoom : ∀ a b fs₁ fs₂,
      let mid := Contract.writeWords (AccountView.dataPtr (p.slot h.second))
        (Contract.writeWords (AccountView.dataPtr (p.slot h.first)) w fs₁) fs₂
      h.eval x slot = .ok (a, b, fs₁, fs₂) → StackRoom mid spec.reserve.toNat)
    (hHeaders : ∀ a b, ∀ v ∈ spec.views a slot b p,
      ACC_MEM_LO.toNat ≤ v.toNat ∧ v.toNat + 88 ≤ 2 ^ 64)
    (hProgAbove : w.stackSp.toNat ≤ (p.slot spec.progSlot).keyPtr.toNat)
    (hProgNW : (p.slot spec.progSlot).keyPtr.toNat + 32 ≤ 2 ^ 64)
    (run : h.run clock p s = .ok () t) :
    ∃ a b fs₁ fs₂ uPost, h.eval x slot = .ok (a, b, fs₁, fs₂) ∧
      let mid := Contract.writeWords (AccountView.dataPtr (p.slot h.second))
        (Contract.writeWords (AccountView.dataPtr (p.slot h.first)) w fs₁) fs₂
      BoundCpiTrace spec.targetProg (p.slot spec.progSlot)
        (spec.ixSlice a slot b p) (spec.entries a slot b p) (spec.views a slot b p)
        (spec.groups a slot b p) (spec.count a slot b p) mid uPost t
        (callArgs (mid.stackSp - spec.reserve) (spec.entries a slot b p) (spec.views a slot b p)
          (spec.groups a slot b p) (spec.count a slot b p)) :=
  CpiUpdate2.only_invokes_bound_target h.toCpiUpdate2 spec hAfter bound packet reads time aligned
    hFit hRoom hHeaders hProgAbove hProgNW run

end LeanSVM.Verify.DslCpiBind

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslCpiBind."
