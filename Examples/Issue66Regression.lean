/-
  Examples.Issue66Regression
  Kernel-checked regressions for lean-svm#66: `sysInvokeSignedC` must reject a CPI
  whose `SolAccountInfo.dataLen` disagrees with the backing serialized account
  length at `acc + 80`, and must reject any data length above the Agave
  10 MiB cap (`MAX_ACCOUNT_DATA_LEN`, called `maxPermittedDataLength` here),
  even when the entry length matches `acc + 80`. A matching length at or
  below the cap succeeds and commits normally.

  The account layout below is exactly the one `CPI.writeAccountInfo` emits
  for a serialized account at `acct`: `keyPtr = acct + 8`,
  `lamportsPtr = acct + 72` (so the account-view data-length slot at
  `lamportsPtr + 8` is `acct + 80`), `dataPtr = acct + 88`, and
  `ownerPtr = acct + 40`. The callee program key is four words of `7` and
  the account owner is the same four words, so the account is callee-owned.
  Every theorem is proved by kernel `decide` over the concrete
  `sysInvokeSignedC` transition. No `sorry` and no `native_decide`.
-/
import LeanSVM

open LeanSVM

namespace Examples.Issue66Regression

/-- Agave `MAX_PERMITTED_DATA_LENGTH`: the 10 MiB absolute per-account cap. -/
def maxPermittedDataLength : UInt64 := 10485760

/-- The local name denotes the same cap as `MAX_ACCOUNT_DATA_LEN` in `Runtime`. -/
theorem maxPermittedDataLength_eq : maxPermittedDataLength = MAX_ACCOUNT_DATA_LEN := by
  decide

/-- The cap is exactly 10 MiB. -/
theorem maxPermittedDataLength_value : maxPermittedDataLength = 10485760 := by
  decide

def progKey : Ptr := 0x400000000
def acct : Ptr := 0x400001000
def ixPtr : Ptr := 0x200001000
def metaPtr : Ptr := 0x200001100
def infoPtr : Ptr := 0x200001200

/-- Extract little-endian byte `i` of a `UInt64`. -/
def u64Byte (v i : UInt64) : UInt8 :=
  (v >>> (i * 8)).toUInt8

/-- A callee that proposes no writes at all (the read-only callee path). -/
def noopHandler : (UInt64 → UInt8) → CpiInvocation → UInt64 × (UInt64 → UInt8) :=
  fun mem _ => (0, mem)

/-- A callee that reallocs: it writes `newLen` to both length copies
    (`infoPtr + 16` and the account-view slot at `acct + 80`, which is
    `lamportsPtr + 8`) and writes one data byte at `acct + 88`. -/
def growHandler (newLen : UInt64) :
    (UInt64 → UInt8) → CpiInvocation → UInt64 × (UInt64 → UInt8) :=
  fun mem _ =>
    (0, fun a =>
      if a == acct + 88 then 0xAB
      else if infoPtr + 16 ≤ a && a < infoPtr + 24 then u64Byte newLen (a - (infoPtr + 16))
      else if acct + 80 ≤ a && a < acct + 88 then u64Byte newLen (a - (acct + 80))
      else mem a)

/-- Flat caller memory for one callee-owned writable account (`accLen` at `acct + 80`,
    `infoLen` at `infoPtr + 16`, one writable meta). -/
def mkMem (accLen infoLen : UInt64) (a : UInt64) : UInt8 :=
  if progKey ≤ a && a < progKey + 32 then u64Byte 7 ((a - progKey) &&& 7)
  else if a == acct + 2 then 1
  else if acct + 8 ≤ a && a < acct + 16 then u64Byte 1 (a - (acct + 8))
  else if acct + 40 ≤ a && a < acct + 72 then u64Byte 7 ((a - (acct + 40)) &&& 7)
  else if acct + 80 ≤ a && a < acct + 88 then u64Byte accLen (a - (acct + 80))
  else if ixPtr ≤ a && a < ixPtr + 8 then u64Byte progKey (a - ixPtr)
  else if ixPtr + 8 ≤ a && a < ixPtr + 16 then u64Byte metaPtr (a - (ixPtr + 8))
  else if ixPtr + 16 ≤ a && a < ixPtr + 24 then u64Byte 1 (a - (ixPtr + 16))
  else if metaPtr ≤ a && a < metaPtr + 8 then u64Byte (acct + 8) (a - metaPtr)
  else if a == metaPtr + 8 then 1
  else if infoPtr ≤ a && a < infoPtr + 8 then u64Byte (acct + 8) (a - infoPtr)
  else if infoPtr + 8 ≤ a && a < infoPtr + 16 then u64Byte (acct + 72) (a - (infoPtr + 8))
  else if infoPtr + 16 ≤ a && a < infoPtr + 24 then u64Byte infoLen (a - (infoPtr + 16))
  else if infoPtr + 24 ≤ a && a < infoPtr + 32 then u64Byte (acct + 88) (a - (infoPtr + 24))
  else if infoPtr + 32 ≤ a && a < infoPtr + 40 then u64Byte (acct + 40) (a - (infoPtr + 32))
  else if a == infoPtr + 49 then 1
  else 0

/-- Concrete caller state: one callee-owned writable account whose serialized
    length at `acct + 80` is `accLen`, passed through a `SolAccountInfo` whose
    `dataLen` field is `infoLen`, with one writable meta. -/
def mkState (accLen infoLen : UInt64)
    (handler : (UInt64 → UInt8) → CpiInvocation → UInt64 × (UInt64 → UInt8)) : SvmState :=
  { mem := mkMem accLen infoLen, cpiHandler := handler }

/-- The single-account CPI transition used by every case below. -/
def runCpi (s : SvmState) : SvmStep UInt64 :=
  sysInvokeSignedC ixPtr infoPtr 1 0 0 s

/-- Return code of a CPI step (the error code for an `.err` step). -/
def stepRc (r : SvmStep UInt64) : UInt64 :=
  match r with
  | .ok rc _ => rc
  | .err c _ => c

/-- Final state of a CPI step. -/
def stepState (r : SvmStep UInt64) : SvmState :=
  match r with
  | .ok _ s => s
  | .err _ s => s

/-! ## 1. Entry `dataLen` must match the serialized account length at `acc + 80` -/

/-- `info.dataLen = 166` disagrees with `acc + 80 = 165`: the CPI fails. -/
def sMismatchGt : SvmState := mkState 165 166 noopHandler

theorem mismatch_gt_fails : stepRc (runCpi sMismatchGt) = 1 := by
  decide

theorem mismatch_gt_preserves_acc_len :
    (stepState (runCpi sMismatchGt)).readU64 (acct + 80) = 165 := by
  decide

theorem mismatch_gt_preserves_info_len :
    (stepState (runCpi sMismatchGt)).readU64 (infoPtr + 16) = 166 := by
  decide

/-- `info.dataLen = 164` disagrees with `acc + 80 = 165`: the CPI fails. -/
def sMismatchLt : SvmState := mkState 165 164 noopHandler

theorem mismatch_lt_fails : stepRc (runCpi sMismatchLt) = 1 := by
  decide

theorem mismatch_lt_preserves_acc_len :
    (stepState (runCpi sMismatchLt)).readU64 (acct + 80) = 165 := by
  decide

/-- An entry mismatch cannot be cured by the callee: even proposing the
    correct length `165` in both copies still fails and preserves state. -/
def sMismatchUnfixable : SvmState := mkState 165 999 (growHandler 165)

theorem mismatch_unfixable_fails : stepRc (runCpi sMismatchUnfixable) = 1 := by
  decide

theorem mismatch_unfixable_preserves_info_len :
    (stepState (runCpi sMismatchUnfixable)).readU64 (infoPtr + 16) = 999 := by
  decide

theorem mismatch_unfixable_preserves_data :
    (stepState (runCpi sMismatchUnfixable)).mem (acct + 88) = 0 := by
  decide

/-! ## 2. Lengths above `maxPermittedDataLength` fail even when they match `acc + 80` -/

/-- Entry length `10485761` matches `acc + 80` but exceeds the 10 MiB cap.
    The no-write (read-only callee) path already fails. -/
def sOversizedEntry : SvmState := mkState 10485761 10485761 noopHandler

theorem oversized_entry_fails : stepRc (runCpi sOversizedEntry) = 1 := by
  decide

theorem oversized_entry_preserves_acc_len :
    (stepState (runCpi sOversizedEntry)).readU64 (acct + 80) = 10485761 := by
  decide

/-- Realloc path: entry length is exactly the cap and matches `acc + 80`,
    but the callee proposes `10485761` in both copies. Growth is only one
    byte, well under `MAX_PERMITTED_DATA_INCREASE`, yet the CPI fails. -/
def sOversizedRealloc : SvmState := mkState 10485760 10485760 (growHandler 10485761)

theorem oversized_realloc_fails : stepRc (runCpi sOversizedRealloc) = 1 := by
  decide

theorem oversized_realloc_preserves_acc_len :
    (stepState (runCpi sOversizedRealloc)).readU64 (acct + 80) = 10485760 := by
  decide

theorem oversized_realloc_preserves_info_len :
    (stepState (runCpi sOversizedRealloc)).readU64 (infoPtr + 16) = 10485760 := by
  decide

theorem oversized_realloc_preserves_data :
    (stepState (runCpi sOversizedRealloc)).mem (acct + 88) = 0 := by
  decide

/-- Realloc path past the per-call growth room: entry `165` matches
    `acc + 80`, both proposed copies agree at `20000`, but `20000` exceeds
    `165 + MAX_PERMITTED_DATA_INCREASE`, so the CPI fails (Agave
    `InvalidRealloc`) and the caller state is preserved. -/
def sExcessGrow : SvmState := mkState 165 165 (growHandler 20000)

theorem excess_grow_fails : stepRc (runCpi sExcessGrow) = 1 := by
  decide

theorem excess_grow_preserves_acc_len :
    (stepState (runCpi sExcessGrow)).readU64 (acct + 80) = 165 := by
  decide

theorem excess_grow_preserves_data :
    (stepState (runCpi sExcessGrow)).mem (acct + 88) = 0 := by
  decide

/-! ## 3. Matching lengths at or below the cap succeed and commit normally -/

/-- Matching entry `165`, callee grows both copies to `200` and writes a
    data byte: the CPI succeeds and every proposed write commits. -/
def sOkGrow : SvmState := mkState 165 165 (growHandler 200)

theorem ok_grow_succeeds : stepRc (runCpi sOkGrow) = 0 := by
  decide

theorem ok_grow_commits_acc_len :
    (stepState (runCpi sOkGrow)).readU64 (acct + 80) = 200 := by
  decide

theorem ok_grow_commits_info_len :
    (stepState (runCpi sOkGrow)).readU64 (infoPtr + 16) = 200 := by
  decide

theorem ok_grow_commits_data :
    (stepState (runCpi sOkGrow)).mem (acct + 88) = 0xAB := by
  decide

/-- Boundary: growth of exactly `MAX_PERMITTED_DATA_INCREASE` succeeds. -/
def sOkGrowLimit : SvmState := mkState 165 165 (growHandler 10405)

theorem ok_grow_limit_succeeds : stepRc (runCpi sOkGrowLimit) = 0 := by
  decide

theorem ok_grow_limit_commits_acc_len :
    (stepState (runCpi sOkGrowLimit)).readU64 (acct + 80) = 10405 := by
  decide

/-- Boundary: an entry length of exactly `maxPermittedDataLength` succeeds. -/
def sOkMax : SvmState := mkState 10485760 10485760 noopHandler

theorem ok_max_succeeds : stepRc (runCpi sOkMax) = 0 := by
  decide

/-- Sanity: a matching small entry length with a no-write callee succeeds. -/
def sOkNoop : SvmState := mkState 165 165 noopHandler

theorem ok_noop_succeeds : stepRc (runCpi sOkNoop) = 0 := by
  decide

/-! ## 4. Wrap-around repro: proposing `2^64 - 1` in both length copies is rejected -/

/-- Victim byte past the maximum writable data window
    (`dataPtr + 165 + 10240`, plus `5000` further bytes). -/
def victimAddr : Ptr := acct + 88 + 165 + 10240 + 5000

/-- Wrap-around callee: proposes `0xFFFFFFFFFFFFFFFF` for both length
    copies and writes `0x99` to the victim byte past the writable window. -/
def wrapHandler : (UInt64 → UInt8) → CpiInvocation → UInt64 × (UInt64 → UInt8) :=
  fun mem _ =>
    (0, fun a =>
      if a == victimAddr then 0x99
      else if infoPtr + 16 ≤ a && a < infoPtr + 24 then 0xFF
      else if acct + 80 ≤ a && a < acct + 88 then 0xFF
      else mem a)

/-- Initial wrap-around state: entry length `165` matches `acct + 80`,
    and the victim byte holds `0x11`. -/
def sWrap : SvmState :=
  { mem := fun a => if a == victimAddr then 0x11 else mkMem 165 165 a,
    cpiHandler := wrapHandler }

/-- Exact #66 wrap-around repro: proposing `0xFFFFFFFFFFFFFFFF` for both
    `acct + 80` and `infoPtr + 16` while writing `0x99` past
    `165 + 10240 + 5000` is rejected, leaving `acct + 80 = 165` and the
    victim byte `0x11` untouched, and a second call still leaves both
    untouched. -/
theorem wrap_repro_rejected_and_preserves :
    stepRc (runCpi sWrap) = 1 ∧
    (stepState (runCpi sWrap)).readU64 (acct + 80) = 165 ∧
    (stepState (runCpi sWrap)).readU64 (infoPtr + 16) = 165 ∧
    (stepState (runCpi sWrap)).mem (acct + 88 + 165 + 10240 + 5000) = 0x11 ∧
    stepRc (runCpi (stepState (runCpi sWrap))) = 1 ∧
    (stepState (runCpi (stepState (runCpi sWrap)))).readU64 (acct + 80) = 165 ∧
    (stepState (runCpi (stepState (runCpi sWrap)))).mem
      (acct + 88 + 165 + 10240 + 5000) = 0x11 := by
  decide

end Examples.Issue66Regression
