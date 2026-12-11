/-
  Examples.Issue62Regression
  Regression suite for lean-svm#62: SPL Token `SetAuthority` (op 6) in
  `defaultCpiHandler`. Revoking a mint authority on chain must succeed in the
  Lean model, a revoked authority must never be re-enabled, and only the
  current authority (signing) may rotate `MintTokens`, `FreezeAccount`,
  `AccountOwner`, or `CloseAccount` authority.
-/
import LeanSVM
import LeanSVM.Verify.Hygiene

open LeanSVM

namespace Examples.Issue62Regression

/-- Little-endian byte `off` of `v`. -/
def leB (v : UInt64) (off : UInt64) : UInt8 := (v >>> (off * 8)).toUInt8

/-- Byte `off` of the SPL Token v1 program id. -/
def tokB (off : UInt64) : UInt8 :=
  if off < 8 then leB 0x93a165d7e1f6dd06 off
  else if off < 16 then leB 0xac79ebce46e1cbd9 (off - 8)
  else if off < 24 then leB 0x91375b5fed85b41c (off - 16)
  else if off < 32 then leB 0xa900ff7e85f58c3a (off - 24)
  else 0

/-- Byte `off` of a 56-byte `SolAccountInfo` whose account base is `acc`. -/
def infoB (acc len : UInt64) (sig w : UInt8) (off : UInt64) : UInt8 :=
  if off < 8 then leB (acc + 8) off
  else if off < 16 then leB (acc + 72) (off - 8)
  else if off < 24 then leB len (off - 16)
  else if off < 32 then leB (acc + 88) (off - 24)
  else if off < 40 then leB (acc + 40) (off - 32)
  else if off == 48 then sig
  else if off == 49 then w
  else 0

/-- Byte `off` of a 16-byte `SolAccountMeta`. -/
def metaB (keyPtr : UInt64) (w sig : UInt8) (off : UInt64) : UInt8 :=
  if off < 8 then leB keyPtr off
  else if off == 8 then w
  else if off == 9 then sig
  else 0

/-- Parameterized `SetAuthority` CPI test state with O(1) page-dispatched memory.
    Instruction at `0x200000040`, infos at `0x200000100`, metas at `0x200000200`,
    data at `0x200000080`. Target account base `0x400000100` (data at `+88`),
    authority account base `0x400000300`. Pubkeys are uniform `u64` fills so a
    single `readU64` pins all 32 bytes. Privilege flags default to the valid
    signer/writable configuration and are overridden in negative tests. -/
def mkSetAuthState (mint : Bool) (authType newOpt : UInt8)
    (tgtLen dataLen authKey mintOpt mintAuth freezeOpt freezeKey ownerKey : UInt64 := 0)
    (delKey delAmt closeKey newAuthKey : UInt64 := 0)
    (delOpt isNative closeOpt : UInt32 := 0) (state : UInt8 := 1)
    (authSigInfo authSigMeta tgtWInfo tgtWMeta : UInt8 := 1) : SvmState :=
  let mem : UInt64 → UInt8 := fun a =>
    let page := a >>> 8
    let off := a &&& 0xFF
    if page == 0x2000000 then
      if off < 32 then tokB off
      else if off >= 64 && off < 72 then leB 0x200000000 (off - 64)
      else if off >= 72 && off < 80 then leB 0x200000200 (off - 72)
      else if off >= 80 && off < 88 then leB 2 (off - 80)
      else if off >= 88 && off < 96 then leB 0x200000080 (off - 88)
      else if off >= 96 && off < 104 then leB dataLen (off - 96)
      else if off == 128 then 6
      else if off == 129 then authType
      else if off == 130 then newOpt
      else if off >= 131 && off < 163 then leB newAuthKey ((off - 131) &&& 7)
      else 0
    else if page == 0x2000001 then
      if off < 56 then infoB 0x400000100 tgtLen 0 tgtWInfo off
      else if off < 112 then infoB 0x400000300 0 authSigInfo 0 (off - 56)
      else 0
    else if page == 0x2000002 then
      if off < 16 then metaB 0x400000108 tgtWMeta 0 off
      else if off < 32 then metaB 0x400000308 0 authSigMeta (off - 16)
      else 0
    else if page == 0x4000001 then
      if off == 2 then tgtWInfo
      else if off >= 8 && off < 16 then leB 1 (off - 8)
      else if off >= 40 && off < 72 then tokB (off - 40)
      else if off >= 72 && off < 80 then leB 5000 (off - 72)
      else if off >= 80 && off < 88 then leB tgtLen (off - 80)
      else if off >= 88 then
        let d := off - 88
        if mint then
          if d < 4 then leB mintOpt d
          else if d >= 4 && d < 36 then leB mintAuth ((d - 4) &&& 7)
          else if d == 45 then 1
          else if d >= 46 && d < 50 then leB freezeOpt (d - 46)
          else if d >= 50 && d < 82 then leB freezeKey ((d - 50) &&& 7)
          else 0
        else
          if d >= 32 && d < 64 then leB ownerKey ((d - 32) &&& 7)
          else if d >= 72 && d < 76 then leB delOpt.toUInt64 (d - 72)
          else if d >= 76 && d < 108 then leB delKey ((d - 76) &&& 7)
          else if d == 108 then state
          else if d >= 109 && d < 113 then leB isNative.toUInt64 (d - 109)
          else if d >= 121 && d < 129 then leB delAmt (d - 121)
          else if d >= 129 && d < 133 then leB closeOpt.toUInt64 (d - 129)
          else if d >= 133 && d < 165 then leB closeKey ((d - 133) &&& 7)
          else 0
      else 0
    else if page == 0x4000003 then
      if off == 1 then authSigInfo
      else if off >= 8 && off < 40 then leB authKey ((off - 8) &&& 7)
      else if off >= 72 && off < 80 then leB 1000 (off - 72)
      else 0
    else 0
  { SvmState.empty with mem := mem }

/-- Run the two-account `SetAuthority` CPI at the fixed test addresses. -/
def runSetAuth (s : SvmState) : SvmStep UInt64 :=
  sysInvokeSignedC 0x200000040 0x200000100 2 0 0 s

/-- `true` iff the CPI succeeds and `p` holds on the resulting state. -/
def ok0 (s : SvmState) (p : SvmState → Bool) : Bool :=
  match runSetAuth s with
  | .ok 0 s' => p s'
  | _ => false

/-- `true` iff the CPI is rejected with `rc = 1`. -/
def rej (s : SvmState) : Bool :=
  match runSetAuth s with
  | .err 1 _ => true
  | _ => false

/-- Data base of the target account in every test state. -/
def tgtData : UInt64 := 0x400000100 + 88

/-- Issue repro: `SetAuthority(MintTokens, None)` clears the tag while preserving the key. -/
theorem mintTokens_revoke_succeeds :
    ok0 (mkSetAuthState true 0 0 (tgtLen := 82) (dataLen := 3) (authKey := 4)
      (mintOpt := 1) (mintAuth := 4))
      (fun s' => s'.readU32 tgtData == 0 && s'.readU64 (tgtData + 4) == 4 &&
        s'.readU64 (tgtData + 28) == 4) = true := rfl

/-- `SetAuthority(MintTokens, Some k)` rotates the mint authority. -/
theorem mintTokens_rotate_succeeds :
    ok0 (mkSetAuthState true 0 1 (tgtLen := 82) (dataLen := 35) (authKey := 4)
      (mintOpt := 1) (mintAuth := 4) (newAuthKey := 9))
      (fun s' => s'.readU32 tgtData == 1 && s'.readU64 (tgtData + 4) == 9 &&
        s'.readU64 (tgtData + 28) == 9) = true := rfl

/-- A revoked (`None`) mint authority can never be re-enabled. -/
theorem mintTokens_revoked_cannot_be_reenabled :
    rej (mkSetAuthState true 0 1 (tgtLen := 82) (dataLen := 35) (authKey := 4)
      (mintOpt := 0) (mintAuth := 0) (newAuthKey := 9)) = true := rfl

/-- Chained repro: after revoking, a second `SetAuthority(MintTokens, Some k)`
    CPI on the resulting state fails and leaves the authority revoked. -/
theorem mintTokens_revoke_then_reenable_fails :
    (match runSetAuth (mkSetAuthState true 0 0 (tgtLen := 82) (dataLen := 3)
        (authKey := 4) (mintOpt := 1) (mintAuth := 4)) with
     | .ok 0 s1 =>
       let s2 := s1.writeU8 0x200000082 1
       let s3 := s2.writeU64 0x200000060 35
       let s4 := s3.writeU64 0x200000083 9
       let s5 := s4.writeU64 0x20000008B 9
       let s6 := s5.writeU64 0x200000093 9
       let s7 := s6.writeU64 0x20000009B 9
       (match runSetAuth s7 with
        | .err 1 s8 => s8.readU32 tgtData == 0 && s8.readU64 (tgtData + 4) == 4
        | _ => false)
     | _ => false) = true := rfl

/-- A signer who is not the current mint authority is rejected. -/
theorem mintTokens_wrong_authority_rejected :
    rej (mkSetAuthState true 0 0 (tgtLen := 82) (dataLen := 3) (authKey := 9)
      (mintOpt := 1) (mintAuth := 4)) = true := rfl

/-- A non-signer current authority is rejected (caller info flag cleared). -/
theorem mintTokens_nonsigner_rejected :
    rej (mkSetAuthState true 0 0 (tgtLen := 82) (dataLen := 3) (authKey := 4)
      (mintOpt := 1) (mintAuth := 4) (authSigInfo := 0)) = true := rfl

/-- A non-signer current authority is rejected (callee meta flag cleared). -/
theorem mintTokens_meta_nonsigner_rejected :
    rej (mkSetAuthState true 0 0 (tgtLen := 82) (dataLen := 3) (authKey := 4)
      (mintOpt := 1) (mintAuth := 4) (authSigMeta := 0)) = true := rfl

/-- `SetAuthority(FreezeAccount, None)` clears the freeze authority tag and preserves the key. -/
theorem freezeAccount_revoke_succeeds :
    ok0 (mkSetAuthState true 1 0 (tgtLen := 82) (dataLen := 3) (authKey := 4)
      (freezeOpt := 1) (freezeKey := 4))
      (fun s' => s'.readU32 (tgtData + 46) == 0 &&
        s'.readU64 (tgtData + 50) == 4) = true := rfl

/-- `SetAuthority(FreezeAccount, Some k)` rotates the freeze authority. -/
theorem freezeAccount_rotate_succeeds :
    ok0 (mkSetAuthState true 1 1 (tgtLen := 82) (dataLen := 35) (authKey := 4)
      (freezeOpt := 1) (freezeKey := 4) (newAuthKey := 9))
      (fun s' => s'.readU32 (tgtData + 46) == 1 && s'.readU64 (tgtData + 50) == 9 &&
        s'.readU64 (tgtData + 74) == 9) = true := rfl

/-- A revoked freeze authority can never be re-enabled. -/
theorem freezeAccount_revoked_cannot_be_reenabled :
    rej (mkSetAuthState true 1 1 (tgtLen := 82) (dataLen := 35) (authKey := 4)
      (freezeOpt := 0) (freezeKey := 0) (newAuthKey := 9)) = true := rfl

/-- `SetAuthority(AccountOwner, Some k)` on a native account rotates the owner,
    sets delegate/close tags to `0` while preserving key slots, and zeroes delegated amount. -/
theorem accountOwner_rotate_clears_delegate_and_native_close :
    ok0 (mkSetAuthState false 2 1 (tgtLen := 165) (dataLen := 35) (authKey := 4)
      (ownerKey := 4) (newAuthKey := 9) (delOpt := 1) (delKey := 8) (delAmt := 300)
      (isNative := 1) (closeOpt := 1) (closeKey := 7))
      (fun s' => s'.readU64 (tgtData + 32) == 9 && s'.readU64 (tgtData + 56) == 9 &&
        s'.readU32 (tgtData + 72) == 0 && s'.readU64 (tgtData + 76) == 8 &&
        s'.readU64 (tgtData + 121) == 0 && s'.readU32 (tgtData + 129) == 0 &&
        s'.readU64 (tgtData + 133) == 7) = true := rfl

/-- `SetAuthority(AccountOwner, Some k)` on a non-native account preserves the
    close authority. -/
theorem accountOwner_rotate_preserves_close_when_not_native :
    ok0 (mkSetAuthState false 2 1 (tgtLen := 165) (dataLen := 35) (authKey := 4)
      (ownerKey := 4) (newAuthKey := 9) (closeOpt := 1) (closeKey := 7))
      (fun s' => s'.readU64 (tgtData + 32) == 9 && s'.readU32 (tgtData + 129) == 1 &&
        s'.readU64 (tgtData + 133) == 7) = true := rfl

/-- `SetAuthority(AccountOwner, None)` is rejected (owner cannot be `None`). -/
theorem accountOwner_none_rejected :
    rej (mkSetAuthState false 2 0 (tgtLen := 165) (dataLen := 3) (authKey := 4)
      (ownerKey := 4)) = true := rfl

/-- `SetAuthority(CloseAccount, None)` signed by the close authority clears tag and preserves key. -/
theorem closeAccount_by_close_authority_succeeds :
    ok0 (mkSetAuthState false 3 0 (tgtLen := 165) (dataLen := 3) (authKey := 8)
      (ownerKey := 4) (closeOpt := 1) (closeKey := 8))
      (fun s' => s'.readU32 (tgtData + 129) == 0 &&
        s'.readU64 (tgtData + 133) == 8) = true := rfl

/-- `SetAuthority(CloseAccount, Some k)` signed by the owner works when no
    close authority is set. -/
theorem closeAccount_by_owner_when_unset_succeeds :
    ok0 (mkSetAuthState false 3 1 (tgtLen := 165) (dataLen := 35) (authKey := 4)
      (ownerKey := 4) (closeOpt := 0) (newAuthKey := 9))
      (fun s' => s'.readU32 (tgtData + 129) == 1 &&
        s'.readU64 (tgtData + 133) == 9) = true := rfl

/-- The owner cannot set the close authority when a close authority is set. -/
theorem closeAccount_owner_rejected_when_close_set :
    rej (mkSetAuthState false 3 0 (tgtLen := 165) (dataLen := 3) (authKey := 4)
      (ownerKey := 4) (closeOpt := 1) (closeKey := 8)) = true := rfl

/-- Malformed instruction data (`Some` with length 3) is rejected. -/
theorem malformed_some_len3_rejected :
    rej (mkSetAuthState true 0 1 (tgtLen := 82) (dataLen := 3) (authKey := 4)
      (mintOpt := 1) (mintAuth := 4) (newAuthKey := 9)) = true := rfl

/-- Unknown authority type (4) is rejected. -/
theorem unknown_auth_type_4_rejected :
    rej (mkSetAuthState true 4 0 (tgtLen := 82) (dataLen := 3) (authKey := 4)
      (mintOpt := 1) (mintAuth := 4)) = true := rfl

run_cmd Lean.Elab.Command.liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Examples.Issue62Regression."

end Examples.Issue62Regression
