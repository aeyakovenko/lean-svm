/-
  LeanSVM.Compiler.DataLenBoundsWalk
  Relational facts for the account walk over a runtime account count (`skipAccounts`,
  `aeyakovenko/lean-svm#136`).

  Writing `n` for the serialized account count, *boundary* `i` is the header of slot `i` when
  `i < n` and the `ix_len` field when `i = n`.  A walk fact about a register `x` may mention a
  counter register `r`, with `R` its value: the walk then stands at boundary `n - R`.
-/
import LeanSVM.Compiler.IR

set_option autoImplicit false

namespace LeanSVM.Compiler.DataLenBounds

open LeanSVM LeanSVM.Compiler

/-- A fact about one register, kept alongside its `PtrKind`. -/
inductive WalkFact where
  /-- Boundary `k`, reached by `k` inline account steps. -/
  | first (k : Nat)
  /-- `n - k`, with `k ≤ n`. -/
  | numDec (k : Nat)
  /-- Boundary `n - R`, with `R ≤ n`. -/
  | cur (r : VReg)
  /-- The header of slot `n - R`, with `0 < R ≤ n`. -/
  | slot (r : VReg)
  /-- The `data_len` of slot `n - R`. -/
  | len (r : VReg)
  /-- `data_len + 10343` of slot `n - R`. -/
  | strideU (r : VReg)
  /-- The aligned stride of slot `n - R`. -/
  | stride (r : VReg)
  /-- Boundary `n - R + 1`, with `0 < R ≤ n`. -/
  | next (r : VReg)
  /-- `R - 1`. -/
  | dec (r : VReg)
  -- Inside a helper that has no counter register, relative to a register holding a header.
  /-- The header of some account. -/
  | hdr
  /-- The `data_len` of the account whose header is in `r`. -/
  | lenOf (r : VReg)
  /-- `data_len + 10343` of that account. -/
  | strideUOf (r : VReg)
  /-- The aligned stride of that account. -/
  | strideOf (r : VReg)
  /-- The boundary after that account. -/
  | after (r : VReg)
  -- About a loop index and the instruction data.
  /-- Less than the value of `r`. -/
  | below (r : VReg)
  /-- `c * r + k`, without wrap. -/
  | times (c k : Nat) (r : VReg)
  /-- `c` times the value, plus `k`, is at most `ix_len`. -/
  | ixFits (c k : Nat)
  -- About a loop that counts `r` down while an offset moves up by `c`.
  /-- The value plus `c * r` is at most `k`. -/
  | sumLe (c k : Nat) (r : VReg)
  /-- The same, with `0 < r`. -/
  | sumPos (c k : Nat) (r : VReg)
  /-- The offset has moved and `r` not yet: `0 < r` and the value plus `c * r` is at most
      `k + c`. -/
  | sumNext (c k : Nat) (r : VReg)
  deriving Repr, DecidableEq, Inhabited

instance : BEq WalkFact := ⟨fun a b => decide (a = b)⟩

instance : LawfulBEq WalkFact where
  rfl := decide_eq_true rfl
  eq_of_beq h := of_decide_eq_true h

/-- The other register a fact mentions. -/
def WalkFact.ref : WalkFact → Option VReg
  | .first _ | .numDec _ | .hdr | .ixFits _ _ => none
  | .below r | .times _ _ r | .sumLe _ _ r | .sumPos _ _ r | .sumNext _ _ r => some r
  | .lenOf r | .strideUOf r | .strideOf r | .after r => some r
  | .cur r | .slot r | .len r | .strideU r | .stride r | .next r | .dec r => some r

/-- Replace the counter register a fact mentions. -/
def WalkFact.withRef (s : VReg) : WalkFact → WalkFact
  | .first k => .first k
  | .numDec k => .numDec k
  | .cur _ => .cur s
  | .slot _ => .slot s
  | .len _ => .len s
  | .strideU _ => .strideU s
  | .stride _ => .stride s
  | .next _ => .next s
  | .dec _ => .dec s
  | .hdr => .hdr
  | .lenOf _ => .lenOf s
  | .strideUOf _ => .strideUOf s
  | .strideOf _ => .strideOf s
  | .after _ => .after s
  | .below _ => .below s
  | .times c k _ => .times c k s
  | .ixFits c k => .ixFits c k
  | .sumLe c k _ => .sumLe c k s
  | .sumPos c k _ => .sumPos c k s
  | .sumNext c k _ => .sumNext c k s

/-- First walk fact recorded for `r`. -/
def walkGet (w : List (VReg × WalkFact)) (r : VReg) : Option WalkFact :=
  (w.find? (fun p => p.1 == r)).map (·.2)

/-- Drop every fact about `d` or mentioning `d`. -/
def walkKill (w : List (VReg × WalkFact)) (d : VReg) : List (VReg × WalkFact) :=
  w.filter (fun p => p.1 != d && p.2.ref != some d)

/-- Carry a fact across a block jump that binds `pairs = params.zip args`.  `(q, a) ∈ pairs`
    means parameter `q` receives the old value of `a`. -/
def walkRename (params : List VReg) (pairs : List (VReg × VReg)) (f : WalkFact) :
    Option WalkFact :=
  match f.ref with
  | none => some f
  | some r =>
    match pairs.find? (fun q => q.2 == r) with
    | some q => some (f.withRef q.1)
    | none => if params.contains r then none else some f

/-- The fact parameter `p` inherits from its argument `a`.  A cursor one step ahead of the old
    counter becomes the current cursor of the decremented counter. -/
def walkBind (w : List (VReg × WalkFact)) (params : List VReg) (pairs : List (VReg × VReg))
    (a : VReg) : Option WalkFact :=
  match walkGet w a with
  | none => none
  | some (.first k) =>
    match pairs.find? (fun q => walkGet w q.2 == some (.numDec k)) with
    | some q => some (.cur q.1)
    | none => some (.first k)
  | some (.next r) =>
    match pairs.find? (fun q => walkGet w q.2 == some (.dec r)) with
    | some q => some (.cur q.1)
    | none => walkRename params pairs (.next r)
  | some (.sumNext c k r) =>
    match pairs.find? (fun q => walkGet w q.2 == some (.dec r)) with
    | some q => some (.sumLe c k q.1)
    | none => walkRename params pairs (.sumNext c k r)
  | some f => walkRename params pairs f

end LeanSVM.Compiler.DataLenBounds
