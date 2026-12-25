import LeanSVM

set_option autoImplicit false

namespace Spike

open LeanSVM

@[noinline] def bump (p : Ptr) : SolanaM Unit := do
  let x ← rawLoadU64 p
  rawStoreU64 p (x + 1)

@[noinline] def sum (p : Ptr) (n acc : UInt64) : SolanaM UInt64 := do
  if h : n = 0 then
    return acc
  else
    let x ← rawLoadU64 p
    sum (p + 8) (n - 1) (acc + x)
termination_by n.toNat
decreasing_by
  have : n.toNat ≠ 0 := fun e => h (UInt64.toNat_inj.mp e)
  have : (n - 1).toNat = n.toNat - 1 := UInt64.toNat_sub_of_le _ _ (by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_one]; omega)
  omega

def entry (input : Ptr) : SolanaM Unit := do
  let n ← rawLoadU64 input
  let mut a : UInt64 := 0
  if n > 3 then
    rawStoreU64 (input + 48) n
    a := n + 1
  else
    a := 2
  rawStoreU64 (input + 8) a
  let mut b : UInt64 := 7
  if n == 5 then
    b ← rawLoadU64 (input + 16)
  let mut c : UInt64 := 3
  if n == 9 then
    c ← rawLoadU64 (input + 72)
  rawStoreU64 (input + 80) c
  rawStoreU64 (input + 56) (a + b)
  bump (input + 24)
  bump (input + 32)
  let t ← sum (input + 64) (n &&& 7) 0
  rawStoreU64 (input + 40) t

end Spike
