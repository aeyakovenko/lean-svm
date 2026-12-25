/-
  LeanSVM.Svm.CertScaleProg (`lean-svm#173`): sixteen loads, each with its own early return
  (864 bytes of ELF). `certify --kernel-proof` must pass it at Lean's default limits
  (`scripts/check-certify-kernel.sh`): a certificate written as one literal does not.
-/
import LeanSVM.Runtime

set_option autoImplicit false

namespace LeanSVM.Svm.CertScaleProg

open LeanSVM

def branches16Entry : Ptr → SolanaM Unit := fun input => do
  if (← rawLoadU64 (input + 96)) != 0 then
    SolanaM.fail 1
  else
  if (← rawLoadU64 (input + 104)) != 1 then
    SolanaM.fail 2
  else
  if (← rawLoadU64 (input + 112)) != 2 then
    SolanaM.fail 3
  else
  if (← rawLoadU64 (input + 120)) != 3 then
    SolanaM.fail 4
  else
  if (← rawLoadU64 (input + 128)) != 4 then
    SolanaM.fail 5
  else
  if (← rawLoadU64 (input + 136)) != 5 then
    SolanaM.fail 6
  else
  if (← rawLoadU64 (input + 144)) != 6 then
    SolanaM.fail 7
  else
  if (← rawLoadU64 (input + 152)) != 7 then
    SolanaM.fail 8
  else
  if (← rawLoadU64 (input + 160)) != 8 then
    SolanaM.fail 9
  else
  if (← rawLoadU64 (input + 168)) != 9 then
    SolanaM.fail 10
  else
  if (← rawLoadU64 (input + 176)) != 10 then
    SolanaM.fail 11
  else
  if (← rawLoadU64 (input + 184)) != 11 then
    SolanaM.fail 12
  else
  if (← rawLoadU64 (input + 192)) != 12 then
    SolanaM.fail 13
  else
  if (← rawLoadU64 (input + 200)) != 13 then
    SolanaM.fail 14
  else
  if (← rawLoadU64 (input + 208)) != 14 then
    SolanaM.fail 15
  else
  if (← rawLoadU64 (input + 216)) != 15 then
    SolanaM.fail 16
  else
  pure ()

end LeanSVM.Svm.CertScaleProg
