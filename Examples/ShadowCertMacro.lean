/-
  Regression fixture for `lean-svm#175`. A macro of the module under certification replaces the
  statement of `certifiedElf_so` or `chainRefines_so` in the generated certificate by `True`, which `_root_` names
  cannot prevent. The driver's kernel check of the statement must refuse it, see
  `scripts/check-certify-kernel.sh`.
-/
import LeanSVM

set_option autoImplicit false

open Lean in
macro_rules
  | `(theorem $n:ident : $t := $_) =>
    if (n.getId == `certifiedElf_so || n.getId == `chainRefines_so) && !t.raw.isIdent then
      `(theorem $n:ident : _root_.True := _root_.True.intro)
    else Macro.throwUnsupported

namespace Examples.ShadowCertMacro

open LeanSVM

def entry (input : Ptr) : SolanaM Unit := do
  let n ← rawLoadU64 input
  if n == 0 then SolanaM.fail 1
  else rawStoreU64 (input + 96) n

end Examples.ShadowCertMacro
