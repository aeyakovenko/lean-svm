import LeanSVM.Verify.CpiPolicyNested
import LeanSVM.Verify.Hygiene

/-!
# Each modelled instruction can succeed (`lean-svm#185`)

`CpiPolicyNested` pins the calls of `IsModelledCall` to `defaultCpiHandler`, so a listed instruction that the
handler did not implement would be refused in the model although it can succeed on chain. Here every listed one
succeeds on one concrete call. `defaultCpiHandler_unmodelled_fails` is the other direction.
-/

set_option autoImplicit false

namespace LeanSVM.Verify.CpiModelledTest
open LeanSVM LeanSVM.Verify

/-- Memory holding the given bytes at the given addresses, and zero elsewhere. -/
def memOf (cells : List (UInt64 × List UInt8)) : UInt64 → UInt8 := fun a =>
  match cells.find? (fun cell => cell.1 ≤ a && a - cell.1 < UInt64.ofNat cell.2.length) with
  | some cell => cell.2.getD (a - cell.1).toNat 0
  | none => 0

def le64 (v : UInt64) : List UInt8 := (List.range 8).map fun i => (v >>> UInt64.ofNat (8 * i)).toUInt8

/-- Account `i` has key `(i, 0, ..)`, and its fields are in its own page. -/
def base (i : Nat) : UInt64 := 0x400000000 + UInt64.ofNat i * 0x1000

def account (i : Nat) (dataLen owner : UInt64) : CpiAccountInfo :=
  { infoPtr := base i + 0x200, keyPtr := base i, lamportsPtr := base i + 0x100, dataLen,
    dataPtr := base i + 0x400, ownerPtr := owner, isSigner := true, isWritable := true }

/-- The program id is at 1000, the instruction data at 3000, one writable signer meta per account at 2000. -/
def call (accounts : List CpiAccountInfo) (data : List UInt8) : CpiInvocation :=
  { progKeyPtr := 1000, metasPtr := 2000, metasLen := UInt64.ofNat accounts.length, dataPtr := 3000,
    dataLen := UInt64.ofNat data.length, infos := accounts, seedsPtr := 0, seedsLen := 0,
    callerSlotPrivileges := fun _ => some (true, true) }

def memory (program data : List UInt8) (count : Nat) (cells : List (UInt64 × List UInt8)) : UInt64 → UInt8 :=
  memOf ([(1000, program), (3000, data)] ++
    (List.range count).flatMap (fun i =>
      [(2000 + UInt64.ofNat (16 * i), le64 (base i) ++ [1, 1]), (base i, [UInt8.ofNat i])]) ++ cells)

/-- The call succeeds and is an instruction of the lists. -/
def Succeeds (program data : List UInt8) (accounts : List CpiAccountInfo)
    (cells : List (UInt64 × List UInt8)) : Prop :=
  let mem := memory program data accounts.length cells
  let inv := call accounts data
  (defaultCpiHandler mem inv).1 = 0 ∧ IsModelledCall mem inv

instance (mem : UInt64 → UInt8) (inv : CpiInvocation) : Decidable (IsModelledCall mem inv) := by
  unfold IsModelledCall isSystemProgInv isSplTokenV1Inv
  infer_instance

instance (program data : List UInt8) (accounts : List CpiAccountInfo) (cells : List (UInt64 × List UInt8)) :
    Decidable (Succeeds program data accounts cells) := by
  unfold Succeeds
  infer_instance

def system : List UInt8 := List.replicate 32 0
def token : List UInt8 := pubkeyToBytes splTokenProgId
def zeros (n : Nat) : List UInt8 := List.replicate n 0

/-- A System account, whose owner bytes are zero. -/
def plain (i : Nat) : CpiAccountInfo := account i 0 (base i + 0x300)
/-- A token account and a mint of SPL Token. -/
def held (i : Nat) : CpiAccountInfo := account i 165 1000
def mint (i : Nat) : CpiAccountInfo := account i 82 1000

/-- Token account data: mint, owner, state initialized. -/
def holding (i : Nat) (mintKey owner : UInt8) : List (UInt64 × List UInt8) :=
  [(base i + 0x400, [mintKey]), (base i + 0x420, [owner]), (base i + 0x400 + 108, [1])]

/-- Mint data: authority set to account `auth`, initialized. -/
def minting (i : Nat) (auth : UInt8) : List (UInt64 × List UInt8) :=
  [(base i + 0x400, [1]), (base i + 0x404, [auth]), (base i + 0x400 + 45, [1])]

theorem assign : Succeeds system ([1, 0, 0, 0] ++ zeros 32) [plain 0] [] := by decide +kernel

theorem transfer : Succeeds system ([2, 0, 0, 0] ++ zeros 8) [plain 0, plain 1] [] := by decide +kernel

theorem allocate : Succeeds system ([8, 0, 0, 0] ++ zeros 8) [plain 0] [] := by decide +kernel

theorem token_transfer :
    Succeeds token (3 :: zeros 8) [held 0, held 1, plain 2] (holding 0 0 2 ++ holding 1 0 2) := by
  decide +kernel

theorem set_authority : Succeeds token [6, 0, 0] [mint 0, plain 1] (minting 0 1) := by decide +kernel

theorem mint_to : Succeeds token (7 :: zeros 8) [mint 0, held 1, plain 2] (minting 0 2 ++ holding 1 0 2) := by
  decide +kernel

theorem burn : Succeeds token (8 :: zeros 8) [held 0, mint 1, plain 2] (holding 0 1 2 ++ minting 1 2) := by
  decide +kernel

theorem transfer_checked :
    Succeeds token (12 :: zeros 9) [held 0, mint 1, held 2, plain 3]
      (holding 0 1 3 ++ minting 1 3 ++ holding 2 1 3) := by
  decide +kernel

/-- The new account holds the rent minimum (lean-svm#181). -/
theorem initialize_account3 :
    Succeeds token (18 :: zeros 32) [held 0, mint 1] ((base 0 + 0x100, le64 1000000000) :: minting 1 1) := by
  decide +kernel

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CpiModelledTest."

end LeanSVM.Verify.CpiModelledTest
