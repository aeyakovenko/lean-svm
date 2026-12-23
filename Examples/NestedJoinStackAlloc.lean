/-
  Examples.NestedJoinStackAlloc

  Build-time regression for the constant `stackAlloc` size. Lean shares a literal between uses, so a size can
  reach the `stackAlloc` through the parameters of many nested join points. The compiler must follow every
  chain, however long, and must still refuse a size that differs on one path.
-/
import LeanSVM.Compiler.Certify

namespace Examples.NestedJoinStackAlloc
open LeanSVM

/-- The size is one literal, returned through eight nested join points. -/
def handler (input : Ptr) : SolanaM Unit := do
  let a ← loadU64 input 8
  let n ← if a > 0 then do
      let n ← if a > 1 then do
          let n ← if a > 2 then do
              let n ← if a > 3 then do
                  let n ← if a > 4 then do
                      let n ← if a > 5 then do
                          let n ← if a > 6 then do
                              let n ← if a > 7 then pure (72 : UInt64) else pure (72 : UInt64)
                              log64 n 7 0 0 0
                              pure n
                            else pure (72 : UInt64)
                          log64 n 6 0 0 0
                          pure n
                        else pure (72 : UInt64)
                      log64 n 5 0 0 0
                      pure n
                    else pure (72 : UInt64)
                  log64 n 4 0 0 0
                  pure n
                else pure (72 : UInt64)
              log64 n 3 0 0 0
              pure n
            else pure (72 : UInt64)
          log64 n 2 0 0 0
          pure n
        else pure (72 : UInt64)
      log64 n 1 0 0 0
      pure n
    else pure (72 : UInt64)
  let buf ← stackAlloc n
  storeU64 buf 0 a
  let r ← loadU64 buf 0
  setReturnData buf 8
  log64 r 0 0 0 0

def entrypoint (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (handler input) s

/-- The same, with one path that asks for 64 bytes: not a constant size. -/
def handlerTwoSizes (input : Ptr) : SolanaM Unit := do
  let a ← loadU64 input 8
  let n ← if a > 0 then do
      let n ← if a > 1 then do
          let n ← if a > 2 then do
              let n ← if a > 3 then do
                  let n ← if a > 4 then do
                      let n ← if a > 5 then do
                          let n ← if a > 6 then do
                              let n ← if a > 7 then pure (72 : UInt64) else pure (64 : UInt64)
                              log64 n 7 0 0 0
                              pure n
                            else pure (72 : UInt64)
                          log64 n 6 0 0 0
                          pure n
                        else pure (72 : UInt64)
                      log64 n 5 0 0 0
                      pure n
                    else pure (72 : UInt64)
                  log64 n 4 0 0 0
                  pure n
                else pure (72 : UInt64)
              log64 n 3 0 0 0
              pure n
            else pure (72 : UInt64)
          log64 n 2 0 0 0
          pure n
        else pure (72 : UInt64)
      log64 n 1 0 0 0
      pure n
    else pure (72 : UInt64)
  let buf ← stackAlloc n
  storeU64 buf 0 a
  let r ← loadU64 buf 0
  setReturnData buf 8
  log64 r 0 0 0 0

def entrypointTwoSizes (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (handlerTwoSizes input) s

open Lean Elab Command LeanSVM.Compiler in
run_cmd do
  let env ← getEnv
  match compileEntrypointCertified env ``entrypoint with
  | .error e => throwError s!"nested-join stackAlloc must certify, got: {e}"
  | .ok res =>
    unless res.lowerValid && res.optValid && res.refinementValid do
      throwError "nested-join stackAlloc is missing a certificate"
  match compileEntrypoint env ``entrypointTwoSizes with
  | .ok _ => throwError "a stackAlloc with two sizes must be rejected"
  | .error e =>
    unless (e.splitOn "compile-time constant byte size").length > 1 do
      throwError s!"two-size stackAlloc rejected for another reason: {e}"

end Examples.NestedJoinStackAlloc
