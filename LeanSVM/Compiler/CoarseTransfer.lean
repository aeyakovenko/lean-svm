/- THROWAWAY (measurement for lean-svm#173, no soundness). -/
import LeanSVM.Compiler.SpillTransfer

namespace LeanSVM.Compiler.SpillTransfer
open LeanSVM LeanSVM.SBPF LeanSVM.Compiler

/-- Offsets below this added to an input address stay far above the stack. -/
def coarseBound : Int := 2 ^ 40

private def bounded (v : SpillVal) : Option (Int × Int) :=
  -- a value compared against an account's data length is at most the largest data length
  let (l, h) := match v with
    | .acc0 (.fixedDataBound ..) | .acc0 (.fixedDataLen ..) | .acc0 .dataLen => ((0 : Int), (2 : Int) ^ 24)
    | _ => spillRange v
  if 0 ≤ l && l ≤ h && h ≤ coarseBound then some (l, h) else none

/-- Bounds of the offset of an input address. -/
private def inputOff : SpillVal → Option (Int × Int)
  | .inputPtr l h => if 0 ≤ l && h ≤ coarseBound then some (l, h) else none
  | .accWalk .. | .accWalkOff .. => some (0, 2 ^ 32)
  | .callerBox _ n z => if z != .belowAcc && 4096 < n then some (0, 2 ^ 32) else none
  | _ => none

private def pow2Above (h : Int) : Int := Id.run do
  let mut p : Int := 1
  for _ in [:64] do if p ≤ h then p := 2 * p
  return p

def coarse (op : BinOp) (a b : SpillVal) : SpillVal :=
  match op with
  | .add64 =>
      let ptr (p q : SpillVal) : Option SpillVal :=
        match inputOff p, bounded q with
        | some (l1, h1), some (l2, h2) =>
            some (if h1 + h2 ≤ coarseBound then .inputPtr (l1 + l2) (h1 + h2) else .unknown)
        | _, _ => none
      if let some v := ptr a b then v else if let some v := ptr b a then v
      else match bounded a, bounded b with
        | some (l1, h1), some (l2, h2) => .range (l1 + l2) (h1 + h2)
        | _, _ => .unknown
  | .mul64 => match bounded a, bounded b with
      | some (l1, h1), some (l2, h2) => if h1 * h2 ≤ coarseBound then .range (l1 * l2) (h1 * h2) else .unknown
      | _, _ => .unknown
  | .or64 | .xor64 => match bounded a, bounded b with
      | some (_, h1), some (_, h2) => .range 0 (pow2Above (max h1 h2))
      | _, _ => .unknown
  | .lsh64 => match bounded a, bounded b with
      | some (l1, h1), some (l2, h2) =>
          if l2 == h2 && h2 < 32 && h1 * 2 ^ h2.toNat ≤ coarseBound then .range (l1 * 2 ^ h2.toNat) (h1 * 2 ^ h2.toNat) else .unknown
      | _, _ => .unknown
  | _ => .unknown

/-- STAND-IN for a summary entry "what the callee stores through its out-pointer": `listed`
    (5 arguments, third the constant 0, fourth `0..8`) stores `0..7`. -/
def outSlots (env : SpillEnv) (args : Array VReg) (post : SpillEnv) : SpillEnv :=
  if args.size == 5 && env.get args[2]! == .const 0 && env.get args[3]! == .range 0 8 then
    match env.get args[4]! with
    | .stackPtr _ _ l h => if l == h then { post with stackSlots := (l, .range 0 7) :: post.stackSlots } else post
    | _ => post
  else post

def spillStmtEnvRangeC (spLo spHi frameLo : Int) (stackAllocBytes : Nat) (env : SpillEnv)
    (s : Stmt) (useWalk : Bool := false) (accClean : Bool := true) (allocLo : Option Int := none) : SpillEnv :=
  let out := spillStmtEnvRange spLo spHi frameLo stackAllocBytes env s useWalk accClean allocLo
  let fill (d : VReg) (v : SpillVal) : SpillEnv :=
    if out.get d == .unknown && v != .unknown then out.set d v else out
  match s with
  | .binOp op d l r => fill d (coarse op (env.get l) (env.get r))
  | .binImm op d l i =>
      fill d (coarse op (env.get l) (.const (LeanSVM.Compiler.Proofs.signExt32 i)))
  | .loadStack .b8 d off =>
      match env.stackSlots.find? (fun kv => kv.1 == off.toInt) with
      | some (_, v) => fill d v
      | none => out
  | _ => out

end LeanSVM.Compiler.SpillTransfer
