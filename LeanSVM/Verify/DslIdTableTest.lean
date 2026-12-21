import LeanSVM.Verify.DslIdTable
import LeanSVM.Verify.DslArithU128
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.Hygiene

/-!
Tests, hygiene audit, and 0-heap sBPF entrypoint fixture for `LeanSVM.Verify.DslIdTable`
(`lean-svm#145`) + `LeanSVM.Verify.DslArithU128` (`lean-svm#146`).
-/

set_option autoImplicit false

namespace LeanSVM.Verify.DslIdTableTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslIdTable
open LeanSVM.Verify.DslArithU128 LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.DslGenericEntry

private def mkU64Bytes (v : UInt64) : List UInt8 :=
  [v.toUInt8, (v >>> 8).toUInt8, (v >>> 16).toUInt8, (v >>> 24).toUInt8,
   (v >>> 32).toUInt8, (v >>> 40).toUInt8, (v >>> 48).toUInt8, (v >>> 56).toUInt8]

private def mkTableBytes (count : UInt64) (ids : List UInt64) (cap : Nat) : ByteArray :=
  let padded := ids ++ List.replicate (cap - ids.length) 0
  ByteArray.mk (mkU64Bytes count ++ padded.flatMap mkU64Bytes).toArray

private def tbl0 : IdTable (Fin 2) := ⟨0, 0, 8, 4⟩
private def tbl1 : IdTable (Fin 2) := ⟨1, 0, 8, 4⟩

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

private def sampleA : ByteArray := mkTableBytes 3 [10, 20, 30] 4
private def sampleB : ByteArray := mkTableBytes 4 [5, 10, 20, 30] 4
private def sampleDup : ByteArray := mkTableBytes 3 [10, 20, 10] 4
private def sampleIx : ByteArray := ByteArray.mk ([100, 200].flatMap mkU64Bytes).toArray

private def isOk {α : Type} [BEq α] (x : Except UInt64 α) (v : α) : Bool :=
  match x with
  | .ok a => a == v
  | .error _ => false

/-! ### 1. `#guard` Tests on `idContains`, `idIndex`, `idSubset`, `idNoDup`, `idCopyFromIx` -/

#guard isOk ((Query.idContains (l := 16) tbl0 20).eval (mkInputs sampleA sampleB sampleIx)) true
#guard isOk ((Query.idContains (l := 16) tbl0 99).eval (mkInputs sampleA sampleB sampleIx)) false
#guard isOk ((Query.idIndex (l := 16) tbl0 30).eval (mkInputs sampleA sampleB sampleIx)) 2
#guard isOk ((Query.idIndex (l := 16) tbl0 99).eval (mkInputs sampleA sampleB sampleIx)) 4
#guard isOk ((Query.idSubset (l := 16) tbl0 tbl1).eval (mkInputs sampleA sampleB sampleIx)) true
#guard isOk ((Query.idSubset (l := 16) tbl1 tbl0).eval (mkInputs sampleA sampleB sampleIx)) false
#guard isOk ((Query.idNoDup (l := 16) tbl0).eval (mkInputs sampleA sampleB sampleIx)) true
#guard isOk ((Query.idNoDup (l := 16) tbl0).eval (mkInputs sampleDup sampleB sampleIx)) false

/-! ### 2. Formal `List UInt64` Specification Witnesses -/

/-- End-to-end Vault/Matcher membership + subset + uniqueness check on `List UInt64`. -/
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

/-- Exact copy-from-ix `Writes` readback witness (`ixIdList` = `[100, 200]`). -/
theorem idCopyFromIx_witness :
    (idCopyFromIx (l := 16) tbl0 0 2 0xEE).eval (mkInputs sampleA sampleB sampleIx) =
      .ok (Writes.idCopyFromIx tbl0 sampleIx 0 2) := by
  apply idCopyFromIx_eval_ok tbl0 0 2 0xEE (by decide) (by decide) (by decide) (by decide)

/-! ### 3. Zero-Heap sBPF Entrypoints Exercising `IdTable` + `DslArithU128` -/

def ERR_MARKET_NOT_ALLOWED : UInt64 := 0x2001
def ERR_SUBSET : UInt64 := 0x2002
def ERR_DUP : UInt64 := 0x2003
def ERR_CAP : UInt64 := 0x2004
def ERR_DATA_LEN : UInt64 := 0x2005

/-- Declarative `VerifiedHandler` exercising `Query.idContains`, `Query.idSubset`,
    `Query.idNoDup`, `Query.idIndex`, and `Scalar.mulHi` / `Scalar.divU128` / `Scalar.scaleE6`. -/
def dslPrimitivesHandler : VerifiedHandler (Fin 2) 32 (UInt64 × UInt64 × UInt64) UInt64 where
  target := 0
  specs := [(0, { writable := true, minSize := 48 }), (1, { minSize := 48 })]
  read := do
    let target ← Query.arg 0
    let rawPrice ← Query.arg 8
    let mult ← Query.arg 16
    let okMem ← Query.idContains (l := 32) tbl0 target
    Query.check okMem ERR_MARKET_NOT_ALLOWED
    let okSub ← Query.idSubset (l := 32) tbl0 tbl1
    Query.check okSub ERR_SUBSET
    let okNd ← Query.idNoDup (l := 32) tbl0
    Query.check okNd ERR_DUP
    let idx ← Query.idIndex (l := 32) tbl0 target
    return (idx, rawPrice, mult)
  compute r _slot := do
    let hi ← Scalar.mulHi r.2.1 r.2.2
    let lo := r.2.1 * r.2.2
    let quot ← Scalar.divU128 hi lo 100 true
    let scaled ← Scalar.scaleE6 quot 0xFFFFFFF8 false
    pure (scaled + r.1)
  fields _ _ res := Writes.put 40 res Writes.nil
  event _ _ res := ⟨1, res, 0, 0, 0⟩

/-- Zero-heap compiled entrypoint for `dslPrimitivesHandler`. -/
def dslPrimitivesEntry (input : Ptr) : SolanaM Unit :=
  unroll_entry [tbl0, tbl1, IdTable.acct, IdTable.countOff, IdTable.baseOff, IdTable.cap,
    IdTable.elemOff, Query.idContains, DslIdTable.idContains, DslIdTable.idContainsFrom,
    Query.idIndex, DslIdTable.idIndex, DslIdTable.idIndexFrom,
    Query.idSubset, DslIdTable.idSubset, DslIdTable.idSubsetFrom,
    Query.idNoDup, DslIdTable.idNoDup, DslIdTable.idNoDupFrom]
    (dslPrimitivesHandler.entry noClock Err.invalidAccountData input)

theorem dslPrimitivesEntry_eq :
    dslPrimitivesEntry = dslPrimitivesHandler.entry noClock Err.invalidAccountData :=
  funext fun _ => DslEvent.verifiedBody_eq _ _

/-- Zero-heap compiled entrypoint for `idCopyFromIxExec` (`withPrefixFlat` + `unroll_entry_flat`). -/
def idCopyFromIxEntry (input : Ptr) : SolanaM Unit :=
  unroll_entry_flat [tbl1, IdTable.acct, IdTable.countOff, IdTable.baseOff, IdTable.cap,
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
