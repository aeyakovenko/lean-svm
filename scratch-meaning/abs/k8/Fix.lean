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
  let mut x1 : UInt64 := 3
  if n == 5 then
    x1 ← rawLoadU64 (input + 16)
  rawStoreU64 (input + 24) x1
  let mut x2 : UInt64 := 3
  if n == 6 then
    x2 ← rawLoadU64 (input + 32)
  rawStoreU64 (input + 40) x2
  let mut x3 : UInt64 := 3
  if n == 7 then
    x3 ← rawLoadU64 (input + 48)
  rawStoreU64 (input + 56) x3
  let mut x4 : UInt64 := 3
  if n == 8 then
    x4 ← rawLoadU64 (input + 64)
  rawStoreU64 (input + 72) x4
  let mut x5 : UInt64 := 3
  if n == 9 then
    x5 ← rawLoadU64 (input + 80)
  rawStoreU64 (input + 88) x5
  let mut x6 : UInt64 := 3
  if n == 10 then
    x6 ← rawLoadU64 (input + 96)
  rawStoreU64 (input + 104) x6
  let mut x7 : UInt64 := 3
  if n == 11 then
    x7 ← rawLoadU64 (input + 112)
  rawStoreU64 (input + 120) x7
  let mut x8 : UInt64 := 3
  if n == 12 then
    x8 ← rawLoadU64 (input + 128)
  rawStoreU64 (input + 136) x8
  bump (input + 24)
  bump (input + 32)
  let t ← sum (input + 64) (n &&& 7) 0
  rawStoreU64 (input + 40) t

end Spike
