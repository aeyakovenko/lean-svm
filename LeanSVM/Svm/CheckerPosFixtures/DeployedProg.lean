import LeanSVM.CPI
import LeanSVM.Token2022
import LeanSVM.Verify.QueryByte

/-!
# LeanSVM.Svm.CheckerPosFixtures.DeployedProg

Positive test fixture representing a deployed on-chain program module passed in `extraAllowed`
to `#audit_check`. Imported only by `LeanSVM.Svm.CheckerTest` (never by `LeanSVM.lean`).
Exercises calls into `LeanSVM.CPI`, `LeanSVM.Runtime`, `LeanSVM.Token2022`, and
`LeanSVM.Verify.QueryByte` so `CheckerTest` verifies deployed-program runtime reachability and
honest `SvmAud` accounting while `Audit/` & `Impl/` remain strictly barred from direct imports.
-/

set_option autoImplicit false

namespace LeanSVM.Svm.CheckerPosFixtures.DeployedProg

open LeanSVM

def checkTokenProg (key : Ptr) : SolanaM Bool :=
  LeanSVM.Token2022.keyIsToken2022 key

def runCheck (key : UInt64) : Bool :=
  match checkTokenProg key { mem := fun _ => 0 } with
  | .ok b _ => b
  | .err _ _ => false

def dummyUpdate : LeanSVM.Verify.Query.ByteUpdate Unit Unit :=
  { target := ()
    offset := 0
    read := LeanSVM.Verify.Query.pure ()
    value := fun _ _ => LeanSVM.Verify.Query.pure 1 }

def deployedTag : UInt64 :=
  LeanSVM.CPI.TOKEN_2022_W0 + dummyUpdate.offset

end LeanSVM.Svm.CheckerPosFixtures.DeployedProg
