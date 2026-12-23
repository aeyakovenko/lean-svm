import LeanSVM.Verify.DslCpiBurnSigned

/-!
# LeanSVM.Verify.DslSplProgramCheckTest

Each declared SPL call checks the program in slot `tokProg` before the call. Here the callee accepts
everything, so only that check can reject. `calls` is the number of calls that were made.
-/

set_option autoImplicit false

namespace LeanSVM.Verify.DslSplProgramCheckTest

open LeanSVM LeanSVM.Token2022 LeanSVM.Verify LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.DslCpiMintBurn

/-- With this bump the authority address below is a valid PDA. -/
def bump : UInt8 := 254

def slot (i : Fin 7) : AccountView := 0x400000008 + UInt64.ofNat i.val * 10336

def cursor : Query.Cursor (Fin 7) := { slot := slot, ix := ⟨0x400020000, 0⟩, pid := 0x400020100 }

def putKey (m : UInt64 → UInt8) (p : UInt64) (k : Pubkey) : UInt64 → UInt8 := fun x =>
  if p ≤ x ∧ x < p + 32 then (pubkeyToBytes k)[(x - p).toNat]! else m x

def other : Pubkey := ⟨9, 9, 9, 9⟩

/-- Program `program` is in slot 0, the authority in slot 4 is the PDA of the key in slot 5, every account
    is a writable signer, and the callee accepts everything. -/
def start (program : Pubkey) : SvmState :=
  let m := (List.finRange 7).foldl
    (fun m i => putKey m (slot i + 8) ⟨100 + UInt64.ofNat i.val, 1, 1, 1⟩) (fun _ => 0)
  let m := putKey m (slot 0 + 8) program
  let m := putKey m (slot 4 + 8)
    (bytesToPubkey (pdaDerive (pda3SeedsBytes 1 ⟨105, 1, 1, 1⟩ bump) (List.replicate 32 0)))
  let m := fun x => if (List.finRange 7).any (fun i => x == slot i + 1 || x == slot i + 2) then 1 else m x
  { (SvmState.empty : SvmState) with mem := m, stackSp := STACK_MEM_HI, cpiHandler := fun m _ => (0, m) }

def transfer (auth : SplAuthKind (Fin 7) Unit) (programs : TokenPrograms) : SplTransferCall (Fin 7) Unit Unit where
  tokProg := 0
  src := 1
  mint := 2
  dst := 3
  auth := auth
  amount := fun _ _ => 5
  decimals := fun _ => 6
  programs := programs

def byPda : SplAuthKind (Fin 7) Unit := .pda 4 1 5 fun _ => bump

def mint : SplMintToCall (Fin 7) Unit Unit where
  tokProg := 0
  mint := 1
  dest := 2
  auth := 4
  tag := 1
  seedAcct := 5
  bump := fun _ => bump
  amount := fun _ _ => 5

def burn : SplBurnCall (Fin 7) Unit Unit where
  tokProg := 0
  account := 1
  mint := 2
  auth := 4
  amount := fun _ _ => 5

def burnSigned : SplBurnSignedCall (Fin 7) Unit where
  tokProg := 0
  account := 1
  mint := 2
  auth := 4
  tag := 1
  seedAcct := 5
  bump := fun _ => bump
  amount := fun _ => 5

/-- The error code, or 0 for success, and the number of calls made, for each program in slot 0:
    another program, SPL Token, Token-2022. -/
def results (run : SolanaM Unit) : List (UInt64 × Nat) :=
  [other, splTokenProgId, splToken2022ProgId].map fun program =>
    match run (start program) with
    | .ok _ t => (0, t.cpiTrace.length)
    | .err e t => (e, t.cpiTrace.length)

def rejected : UInt64 × Nat := (Err.incorrectProgramId, 0)

#guard results ((transfer (.signer 4) .tokenOr2022).run () () cursor) == [rejected, (0, 1), (0, 1)]
#guard results ((transfer byPda .tokenOr2022).run () () cursor) == [rejected, (0, 1), (0, 1)]
#guard results ((transfer (.signer 4) .classic).run () () cursor) == [rejected, (0, 1), rejected]
#guard results ((transfer byPda .classic).run () () cursor) == [rejected, (0, 1), rejected]
#guard results (mint.run () () cursor) == [rejected, (0, 1), rejected]
#guard results (burn.run () () cursor) == [rejected, (0, 1), rejected]
#guard results (burnSigned.run () cursor) == [rejected, (0, 1), rejected]

/-- `transfer` without `programs` accepts both token programs. -/
def byDefault : SplTransferCall (Fin 7) Unit Unit :=
  { tokProg := 0, src := 1, mint := 2, dst := 3, auth := byPda, amount := fun _ _ => 5, decimals := fun _ => 6 }

example : byDefault = transfer byPda .tokenOr2022 := rfl

/-- The three signed calls with another program in the slot: the state is the one before the call, so
    no call was made and no signature was given. -/
theorem signed_calls_other_program {s : SvmState} (h : accKey s (slot 0) = other) :
    byDefault.run () () cursor s = .err Err.incorrectProgramId s ∧
    mint.run () () cursor s = .err Err.incorrectProgramId s ∧
    burnSigned.run () cursor s = .err Err.incorrectProgramId s := by
  have ne : accKey s (slot 0) ≠ splTokenProgId := by
    rw [h]
    decide
  refine ⟨byDefault.run_other_program ?_, mint.run_other_program ne, burnSigned.run_other_program ne⟩
  change TokenPrograms.allows .tokenOr2022 (accKey s (slot 0)) = false
  rw [h]
  decide

/-! `CpiEffect.calleeCall prog` checks slot `prog`. The three specs call exactly that account, also when
`prog` is not the `tokProg` of the declaration. -/

example (prog : AccountView) (n : UInt64) :
    mint.toCalleePostSpec.invoke prog () n () cursor = mint.send prog () () cursor := rfl
example (prog : AccountView) (n : UInt64) :
    burn.toCalleePostSpec.invoke prog () n () cursor = burn.send prog () () cursor := rfl
example (prog : AccountView) (n : UInt64) :
    (burnSigned.toCalleePostSpec (β := Unit)).invoke prog () n () cursor = burnSigned.send prog () cursor := rfl

end LeanSVM.Verify.DslSplProgramCheckTest

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslSplProgramCheckTest."
