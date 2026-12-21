import LeanSVM.Verify.DslIdTable
import LeanSVM.Verify.DslArithU128
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.Hygiene

/-!
Tests, hygiene audit, and 0-heap sBPF entrypoint fixtures for `LeanSVM.Verify.DslIdTable`
(`lean-svm#145`, `.u8` and `.u64` count widths, partial-copy and over-cap wrapper refinement)
and `LeanSVM.Verify.DslArithU128` (`lean-svm#146`, dynamic-exponent `scaleE6`, `scaleU128ToE6`,
`mulDiv64Sat`, `mulDiv64CeilSat`).
-/

set_option autoImplicit false

namespace LeanSVM.Verify.DslIdTableTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslIdTable
open LeanSVM.Verify.DslArithU128 LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.DslGenericEntry

private def mkU64Bytes (v : UInt64) : List UInt8 :=
  [v.toUInt8, (v >>> 8).toUInt8, (v >>> 16).toUInt8, (v >>> 24).toUInt8,
   (v >>> 32).toUInt8, (v >>> 40).toUInt8, (v >>> 48).toUInt8, (v >>> 56).toUInt8]

/-- Percolator-style `.u8` count layout: 5-byte prefix + `u8` count at off 5 + sentinel `0xAB` at
    off 6 + pad `0xCD` at off 7 + `cap` u64 IDs at off 8. -/
private def mkU8TableBytes (count : UInt8) (ids : List UInt64) (cap : Nat) : ByteArray :=
  let padded := ids ++ List.replicate (cap - ids.length) 0
  let hdr : List UInt8 := [0, 0, 0, 0, 0, count, 0xAB, 0xCD]
  ByteArray.mk (hdr ++ padded.flatMap mkU64Bytes).toArray

private def mkU64TableBytes (count : UInt64) (ids : List UInt64) (cap : Nat) : ByteArray :=
  let padded := ids ++ List.replicate (cap - ids.length) 0
  ByteArray.mk (mkU64Bytes count ++ padded.flatMap mkU64Bytes).toArray

/-- Default `.u8` count-width tables (Percolator `PercolatorVault`-style off 5 count, off 8 ids). -/
private def tbl0 : IdTable (Fin 2) := { acct := 0, countOff := 5, baseOff := 8, cap := 4 }
private def tbl1 : IdTable (Fin 2) := { acct := 1, countOff := 5, baseOff := 8, cap := 4 }

/-- Explicit `.u64` count-width table (`countOff = 0`, `baseOff = 8`, `cap = 4`). -/
private def tbl0U64 : IdTable (Fin 2) :=
  { acct := 0, countOff := 0, baseOff := 8, cap := 4, countWidth := .u64 }

private def mkInputs (b0 b1 ix : ByteArray) : Query.Inputs (Fin 2) :=
  { key := fun _ => Pubkey.zero
    acct := fun i =>
      { key := Pubkey.zero
        owner := Pubkey.zero
        lamports := 0
        data := if i.val == 0 then b0 else b1 }
    writable := fun _ => true
    signer := fun _ => false
    ix := ix
    pid := Pubkey.zero }

private def sampleA : ByteArray := mkU8TableBytes 3 [10, 20, 30] 4
private def sampleB : ByteArray := mkU8TableBytes 4 [5, 10, 20, 30] 4
private def sampleDup : ByteArray := mkU8TableBytes 3 [10, 20, 10] 4
private def sampleAU64 : ByteArray := mkU64TableBytes 3 [10, 20, 30] 4
private def sampleIx : ByteArray := ByteArray.mk ([100, 200].flatMap mkU64Bytes).toArray

private def isOk {α : Type} [BEq α] (x : Except UInt64 α) (v : α) : Bool :=
  match x with
  | .ok a => a == v
  | .error _ => false

private def isErr {α : Type} (x : Except UInt64 α) (e : UInt64) : Bool :=
  match x with
  | .ok _ => false
  | .error e' => e' == e

/-! ### 1. `#guard` Tests on `.u8` & `.u64` `IdTable` Queries + `idIndexOrFail` Rejection -/

#guard isOk ((Query.idContains (l := 16) tbl0 20).eval (mkInputs sampleA sampleB sampleIx)) true
#guard isOk ((Query.idContains (l := 16) tbl0 99).eval (mkInputs sampleA sampleB sampleIx)) false
#guard isOk ((Query.idContains (l := 16) tbl0U64 30).eval (mkInputs sampleAU64 sampleB sampleIx)) true
#guard isOk ((Query.idIndex (l := 16) tbl0 30).eval (mkInputs sampleA sampleB sampleIx)) 2
#guard isOk ((Query.idIndex (l := 16) tbl0 99).eval (mkInputs sampleA sampleB sampleIx)) 4
#guard isOk ((Query.idIndexOrFail (l := 16) tbl0 30 0x4444).eval (mkInputs sampleA sampleB sampleIx)) 2
#guard isErr ((Query.idIndexOrFail (l := 16) tbl0 99 0x4444).eval (mkInputs sampleA sampleB sampleIx)) 0x4444
#guard isOk ((Query.idSubset (l := 16) tbl0 tbl1).eval (mkInputs sampleA sampleB sampleIx)) true
#guard isOk ((Query.idSubset (l := 16) tbl1 tbl0).eval (mkInputs sampleA sampleB sampleIx)) false
#guard isOk ((Query.idNoDup (l := 16) tbl0).eval (mkInputs sampleA sampleB sampleIx)) true
#guard isOk ((Query.idNoDup (l := 16) tbl0).eval (mkInputs sampleDup sampleB sampleIx)) false

/-! ### 2. Formal `List UInt64` Specification, `idIndexOrFail` Rejection, Partial & Over-Cap Witnesses -/

/-- End-to-end Vault/Matcher membership + subset + uniqueness check on `.u8` `IdTable`. -/
theorem vault_market_checks_spec {x : Query.Inputs (Fin 2)} {target : UInt64}
    (ht0 : tbl0.Fits x) (ht1 : tbl1.Fits x)
    (hMem : (Query.idContains (l := 16) tbl0 target).eval x = .ok true)
    (hSub : (Query.idSubset (l := 16) tbl0 tbl1).eval x = .ok true)
    (hNd : (Query.idNoDup (l := 16) tbl0).eval x = .ok true) :
    target ∈ tbl0.ids x ∧ target ∈ tbl1.ids x ∧ (tbl0.ids x).Nodup := by
  have h1 := (idContains_eval_iff tbl0 target ht0).mp hMem
  have h2 := (idSubset_eval_iff tbl0 tbl1 ht0 ht1).mp hSub
  have h3 := (idNoDup_eval_iff tbl0 ht0).mp hNd
  exact ⟨h1, h2 target h1, h3⟩

/-- Formal `idIndexOrFail` rejection witness on `List UInt64`. -/
theorem idIndexOrFail_reject_witness :
    (Query.idIndexOrFail (l := 16) tbl0 99 0x4444).eval (mkInputs sampleA sampleB sampleIx) =
      .error 0x4444 := by
  have hFits : tbl0.Fits (mkInputs sampleA sampleB sampleIx) := ⟨by decide, by decide, by decide⟩
  rw [idIndexOrFail_eval_err_iff tbl0 99 0x4444 hFits]
  decide

/-- Count-width-aware byte-preserving `ByteWrites.idCopyFromIx` witness for `.u8` table. -/
theorem idCopyFromIxByte_u8_witness :
    (idCopyFromIxByte (l := 16) tbl0 0 2 0xEE).eval (mkInputs sampleA sampleB sampleIx) =
      .ok (DslLoop.ByteWrites.idCopyFromIx tbl0 sampleIx 0 2) := by
  apply idCopyFromIxByte_eval_ok tbl0 0 2 0xEE (by decide) (by decide) (by decide) (by decide)

/-- Word-only `Writes.idCopyFromIx` witness restricted to `.u64` count-width table `tbl0U64`. -/
theorem idCopyFromIx_u64_witness :
    (idCopyFromIx (l := 16) tbl0U64 rfl 0 2 0xEE).eval (mkInputs sampleAU64 sampleB sampleIx) =
      .ok (LeanSVM.Writes.idCopyFromIx tbl0U64 rfl sampleIx 0 2) := by
  apply idCopyFromIx_eval_ok tbl0U64 rfl 0 2 0xEE (by decide) (by decide) (by decide) (by decide)

/-- Concrete `idCopyFromIxExec` wrapper witness for a PARTIAL copy (`n = 2 < cap = 4`) on a `.u8`
    count-width table: updates count at `dp + 5`, copies IDs `0..1`, preserves adjacent sentinel
    byte at `dp + 6`, and preserves untouched tail slots `2..3` (`dp + 24`, `dp + 32`). -/
theorem idCopyFromIxExec_partial_u8_witness (c : Query.Cursor (Fin 2)) (s : SvmState)
    (hDp : AccountView.dataPtr (c.slot 0) = 0x1000)
    (hIx : c.ix.ptr = 0x2000) :
    let dp : Ptr := 0x1000
    let s' := idCopyFromIxState dp 0x2000 8 0 2 0 2 (tbl0.writeCountState dp 2 s)
    idCopyFromIxExec tbl0 0 2 0xEE c s = .ok () s' ∧
    s'.readU8 (dp + 5) = 2 ∧
    s'.mem (dp + 6) = s.mem (dp + 6) ∧
    s'.readU64 (dp + 8) = s.readU64 0x2000 ∧
    s'.readU64 (dp + 16) = s.readU64 0x2008 ∧
    s'.readU64 (dp + 24) = s.readU64 (dp + 24) := by
  have hDp' : AccountView.dataPtr (c.slot tbl0.acct) = 0x1000 := hDp
  have hSpec := idCopyFromIxExec_ok_spec tbl0 0 2 0xEE c s
    (by decide) (by decide)
    (by
      rw [hDp']
      decide)
    (fun k hk => by
      have hk0 : k = 0 := by
        simp only [tbl0, IdTable.countSize] at hk
        omega
      subst hk0
      rw [hDp']
      unfold inSpan
      decide)
    (fun i k hi hk => by
      have hi2 : i < 2 := hi
      have h2k : (0x2000 : UInt64).toNat = 0x2000 := rfl
      rw [hDp', hIx]
      unfold inSpan
      have hC : ((0x1000 : UInt64) + tbl0.countOff).toNat = 0x1005 := by decide
      have h1 : (UInt64.ofNat tbl0.countSize).toNat = 1 := by decide
      have h8i : (UInt64.ofNat (8 * i)).toNat = 8 * i := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hk64 : (UInt64.ofNat k).toNat = k := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hAddr : ((0x2000 : UInt64) + (0 + UInt64.ofNat (8 * i)) + UInt64.ofNat k).toNat =
          0x2000 + 8 * i + k := by
        have h0 : ((0 : UInt64) + UInt64.ofNat (8 * i)).toNat = 8 * i := by
          rw [UInt64.zero_add, h8i]
        have h2 : ((0x2000 : UInt64) + (0 + UInt64.ofNat (8 * i))).toNat = 0x2000 + 8 * i := by
          rw [u64_add_toNat_noWrap (by omega), h2k, h0]
        rw [u64_add_toNat_noWrap (by omega), h2, hk64]
      rw [hC, h1, hAddr]
      omega)
    (fun i k hi hk => by
      have hi2 : i < 2 := hi
      have h2k : (0x2000 : UInt64).toNat = 0x2000 := rfl
      rw [hDp', hIx]
      unfold inSpan
      have hB : ((0x1000 : UInt64) + tbl0.baseOff).toNat = 0x1008 := by decide
      have h16 : (UInt64.ofNat (8 * (2 : UInt64).toNat)).toNat = 16 := by decide
      have h8i : (UInt64.ofNat (8 * i)).toNat = 8 * i := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hk64 : (UInt64.ofNat k).toNat = k := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hAddr : ((0x2000 : UInt64) + (0 + UInt64.ofNat (8 * i)) + UInt64.ofNat k).toNat =
          0x2000 + 8 * i + k := by
        have h0 : ((0 : UInt64) + UInt64.ofNat (8 * i)).toNat = 8 * i := by
          rw [UInt64.zero_add, h8i]
        have h2 : ((0x2000 : UInt64) + (0 + UInt64.ofNat (8 * i))).toNat = 0x2000 + 8 * i := by
          rw [u64_add_toNat_noWrap (by omega), h2k, h0]
        rw [u64_add_toNat_noWrap (by omega), h2, hk64]
      rw [hB, h16, hAddr]
      omega)
    (by
      rw [hDp']
      decide)
    (by decide)
  rw [hDp', hIx] at hSpec
  obtain ⟨hRun, hCnt, hIds, hOut⟩ := hSpec
  refine ⟨hRun, ?_, ?_, ?_, ?_, ?_⟩
  · have hCnt' : ((idCopyFromIxState 0x1000 0x2000 8 0 2 0 2
        (tbl0.writeCountState 0x1000 2 s)).readU8 (0x1000 + 5)).toUInt64 = 2 := hCnt
    apply UInt8.toNat_inj.mp
    have := congrArg UInt64.toNat hCnt'
    simpa [UInt8.toNat_toUInt64] using this
  · exact hOut (0x1000 + 6)
      (by
        unfold inSpan
        decide)
      (by
        unfold inSpan
        decide)
  · simpa [tbl0, IdTable.elemOff] using hIds 0 (by decide)
  · simpa [tbl0, IdTable.elemOff] using hIds 1 (by decide)
  · apply MemBytes.readU64_congr
    intro k hk
    apply hOut
    · unfold inSpan
      have hC : ((0x1000 : UInt64) + tbl0.countOff).toNat = 0x1005 := by decide
      have h1 : (UInt64.ofNat tbl0.countSize).toNat = 1 := by decide
      have hk64 : (UInt64.ofNat k).toNat = k := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hA : ((0x1000 : UInt64) + 24 + UInt64.ofNat k).toNat = 0x1018 + k := by
        have h24 : ((0x1000 : UInt64) + 24).toNat = 0x1018 := by decide
        rw [u64_add_toNat_noWrap (by omega), h24, hk64]
      rw [hC, h1, hA]
      omega
    · unfold inSpan
      have hB : ((0x1000 : UInt64) + tbl0.baseOff).toNat = 0x1008 := by decide
      have h16 : (UInt64.ofNat (8 * (2 : UInt64).toNat)).toNat = 16 := by decide
      have hk64 : (UInt64.ofNat k).toNat = k := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hA : ((0x1000 : UInt64) + 24 + UInt64.ofNat k).toNat = 0x1018 + k := by
        have h24 : ((0x1000 : UInt64) + 24).toNat = 0x1018 := by decide
        rw [u64_add_toNat_noWrap (by omega), h24, hk64]
      rw [hB, h16, hA]
      omega

/-- Concrete over-cap rejection witness (`n = 5 > cap = 4`): returns `.err 0xEE s` unchanged. -/
theorem idCopyFromIxExec_overCap_witness (c : Query.Cursor (Fin 2)) (s : SvmState) :
    idCopyFromIxExec tbl0 0 5 0xEE c s = .err 0xEE s :=
  idCopyFromIxExec_err_cap tbl0 0 5 0xEE c s (by decide) (by decide)

/-! ### 3. Zero-Heap sBPF Entrypoints Exercising `.u8` `IdTable` + Full `DslArithU128` -/

def ERR_MARKET_NOT_ALLOWED : UInt64 := 0x2001
def ERR_SUBSET : UInt64 := 0x2002
def ERR_DUP : UInt64 := 0x2003
def ERR_CAP : UInt64 := 0x2004
def ERR_DATA_LEN : UInt64 := 0x2005

/-- Declarative `VerifiedHandler` exercising `.u8` `IdTable` (`Query.idContains`, `Query.idSubset`,
    `Query.idNoDup`, `Query.idIndex`), `Scalar.mulHi`, `Scalar.divU128`, dynamic-exponent
    `Scalar.scaleE6`, and `mulDiv64Sat`. -/
def dslPrimitivesHandler :
    VerifiedHandler (Fin 2) 32 (UInt64 × UInt64 × UInt64 × UInt32) UInt64 where
  target := 0
  specs := [(0, { writable := true, minSize := 48 }), (1, { minSize := 48 })]
  read := do
    let target ← Query.arg 0
    let rawPrice ← Query.arg 8
    let mult ← Query.arg 16
    let expoWord ← Query.arg 24
    let okMem ← Query.idContains (l := 32) tbl0 target
    Query.check okMem ERR_MARKET_NOT_ALLOWED
    let okSub ← Query.idSubset (l := 32) tbl0 tbl1
    Query.check okSub ERR_SUBSET
    let okNd ← Query.idNoDup (l := 32) tbl0
    Query.check okNd ERR_DUP
    let idx ← Query.idIndex (l := 32) tbl0 target
    return (idx, rawPrice, mult, expoWord.toUInt32)
  compute r _slot := do
    let hi ← Scalar.mulHi r.2.1 r.2.2.1
    let lo := r.2.1 * r.2.2.1
    let quot ← Scalar.divU128 hi lo 100 true
    let scaled64 ← Scalar.scaleE6 quot r.2.2.2 false
    let sat1 ← mulDiv64Sat scaled64 r.2.2.1 1000
    pure (sat1 + r.1)
  fields _ _ res := Writes.put 40 res Writes.nil
  event _ _ res := ⟨1, res, 0, 0, 0⟩

/-- Declarative `VerifiedHandler` exercising dynamic-exponent `Scalar.scaleU128ToE6` and
    saturating `mulDiv64CeilSat`. -/
def scaleU128SatHandler :
    VerifiedHandler (Fin 1) 32 (UInt64 × UInt64 × UInt32) UInt64 where
  target := 0
  specs := [(0, { writable := true, minSize := 48 })]
  read := do
    let hi ← Query.arg 0
    let lo ← Query.arg 8
    let expoWord ← Query.arg 16
    return (hi, lo, expoWord.toUInt32)
  compute r _slot := do
    let scaled128 ← Scalar.scaleU128ToE6 r.1 r.2.1 r.2.2 true
    mulDiv64CeilSat scaled128 1000 3
  fields _ _ res := Writes.put 40 res Writes.nil
  event _ _ res := ⟨2, res, 0, 0, 0⟩

/-- Zero-heap compiled entrypoint for `dslPrimitivesHandler`. -/
def dslPrimitivesEntry (input : Ptr) : SolanaM Unit :=
  unroll_entry [tbl0, tbl1, IdTable.acct, IdTable.countOff, IdTable.baseOff, IdTable.cap,
    IdTable.countWidth, IdTable.countCap, IdTable.readCountQ, IdTable.elemOff,
    Query.idContains, DslIdTable.idContains, DslIdTable.idContainsFrom,
    Query.idIndex, DslIdTable.idIndex, DslIdTable.idIndexFrom,
    Query.idSubset, DslIdTable.idSubset, DslIdTable.idSubsetFrom,
    Query.idNoDup, DslIdTable.idNoDup, DslIdTable.idNoDupFrom]
    (dslPrimitivesHandler.entry noClock Err.invalidAccountData input)

theorem dslPrimitivesEntry_eq :
    dslPrimitivesEntry = dslPrimitivesHandler.entry noClock Err.invalidAccountData :=
  funext fun _ => DslEvent.verifiedBody_eq _ _

/-- Zero-heap compiled entrypoint for `scaleU128SatHandler`. -/
def scaleU128SatEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry scaleU128SatHandler noClock Err.invalidAccountData input

theorem scaleU128SatEntry_eq :
    scaleU128SatEntry = scaleU128SatHandler.entry noClock Err.invalidAccountData :=
  funext fun _ => DslEvent.verifiedBody_eq _ _

/-- Zero-heap compiled entrypoint for `.u8` `idCopyFromIxExec` (`withPrefixFlat` + `unroll_entry_flat`). -/
def idCopyFromIxEntry (input : Ptr) : SolanaM Unit :=
  unroll_entry_flat [tbl1, IdTable.acct, IdTable.countOff, IdTable.baseOff, IdTable.cap,
    IdTable.countWidth, IdTable.countCap, IdTable.writeCountExec,
    idCopyFromIxExec, idCopyFromIxExecLoop]
    (withPrefixFlat 2 input Err.invalidAccountData (fun c => do
      SolanaM.require (c.ix.len >= 32) Err.invalidInstructionData
      let len1 ← AccountView.dataLen (c.slot 1)
      SolanaM.require (len1 >= 48) ERR_DATA_LEN
      let nCopy ← loadU64 c.ix.ptr 24
      idCopyFromIxExec tbl1 0 nCopy ERR_CAP c))

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslIdTable."
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslIdTableTest."

end LeanSVM.Verify.DslIdTableTest
