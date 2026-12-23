import Percolator.Core.Impl.TradeFill
import Percolator.Core.Impl.Portfolio
import LeanSVM.Verify.OfferCallRun
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.PassedWalkCommand
import LeanSVM.Compiler.CertifyDriver
set_option autoImplicit false

open Lean Elab Term in
elab "unroll_reached " root:ident " [" ds:ident,* "] " t:term : term => do
  let w ← realizeGlobalConstNoOverload root
  let ids : Array Ident := ds.getElems ++ (LeanSVM.Verify.PassedWalk.reached (← getEnv) w).map mkIdent
  elabTerm (← `(unroll_entry_flat [$ids,*] $t)) none

namespace CoreSpike
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslGenericEntry LeanSVM.Verify.OfferCall
open LeanSVM.Verify.DslArith Percolator Percolator.Core.Impl
open LeanSVM.Verify.PassedWalk (View Table)

/-! ### The calculation, apart -/
