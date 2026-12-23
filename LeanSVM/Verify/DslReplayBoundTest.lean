import LeanSVM.Verify.DslBoundCpiExt
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Compiler.CertifyDriver

/-!
# Regression: a handler with many nested branches certifies

Forwards up to 16 trailing accounts to a call, one unrolled slot each. Strict certification replays the
lowered program under a search bound; with `blocks * 4` this handler ran out of it
("replay fuel exhausted").
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslReplayBoundTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslGenericEntry

/-- `left` slots at `i`, all holding `acc`, so that no account info the certifier reads is unwritten. -/
syntax "fill_slots " ident ident ident num num : term
macro_rules
  | `(fill_slots $metas $infos $acc $i $left) => do
    let n := i.getNat
    let lit (k : Nat) := Lean.Syntax.mkNumLit (toString k)
    match left.getNat with
    | 0 => `((pure () : SolanaM Unit))
    | l + 1 =>
      `(do
        CPI.writeMeta ($metas + $(lit (16 * n))) $acc 0 0
        CPI.writeAccountInfo ($infos + $(lit (56 * n))) $acc
        fill_slots $metas $infos $acc $(lit (n + 1)) $(lit l))

/-- The first `count` of the accounts from `cur` on, each nested inside the one before. -/
syntax "copy_slots " ident ident ident ident num num : term
macro_rules
  | `(copy_slots $metas $infos $count $cur $i $left) => do
    let n := i.getNat
    let lit (k : Nat) := Lean.Syntax.mkNumLit (toString k)
    match left.getNat with
    | 0 => `((pure () : SolanaM Unit))
    | l + 1 =>
      `(do
        if ($(lit n) : UInt64) < $count then
          AccountView.requireNonDup $cur Err.invalidAccountData
          CPI.writeMeta ($metas + $(lit (16 * n))) $cur 0 0
          CPI.writeAccountInfo ($infos + $(lit (56 * n))) $cur
          if ($(lit (n + 1)) : UInt64) < $count then
            let next ← AccountView.nextCursor $cur
            copy_slots $metas $infos $count next $(lit (n + 1)) $(lit l))

/-- Accounts: three that are unused here, the program to call, then up to 16 to forward with `x`. -/
def forwardEntry (input : Ptr) : SolanaM Unit :=
  unroll_entry
    (do
      let num ← Input.numAccounts input
      SolanaM.require (num >= 4) Err.notEnoughAccountKeys
      parseSlotsFlat 4 (Input.firstAccount input) Err.invalidAccountData fun slots cur => do
        let rest := num - 4
        SolanaM.require (rest <= 16) Err.invalidArgument
        let after ← Input.skipAccounts cur rest
        let ixLen ← rawLoadU64 after
        SolanaM.require (ixLen >= 8) Err.invalidInstructionData
        let x ← loadU64 (after + 8) 0
        -- 17 infos at 0, 17 metas at 952, the instruction at 1224, its data at 1264
        let sc ← stackAlloc 1280
        let infos := sc + 56
        let metas := sc + 968
        let box := slots 1
        storeU64 (sc + 1264) 0 x
        CPI.writeMeta (sc + 952) box 1 0
        CPI.writeAccountInfo sc box
        fill_slots metas infos box 0 16
        copy_slots metas infos rest cur 0 16
        let count : UInt64 := 1 + if rest < 16 then rest else 16
        CPI.writeInstruction (sc + 1224) (AccountView.keyPtr (slots 3)) (sc + 952) count (sc + 1264) 8
        let rc ← sysInvokeSignedC (sc + 1224) sc count 0 0
        SolanaM.require (rc == 0) rc : SolanaM Unit)

#eval show Lean.Elab.Command.CommandElabM Unit from do
  match LeanSVM.Compiler.compileEntrypointCertifiedStrict (← Lean.getEnv) ``forwardEntry with
  | .ok cert =>
    if !cert.lowerValid || cert.heapBytes != 0 then
      throwError "strict cert failed for forwardEntry: lowerValid={cert.lowerValid} heap={cert.heapBytes}"
  | .error err => throwError "compileEntrypointCertifiedStrict failed for forwardEntry: {err}"

end LeanSVM.Verify.DslReplayBoundTest
