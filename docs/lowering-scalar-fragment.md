# Concrete scalar lowering correspondence

Base: 041d5cf01461f7c27a1ee78e7b0be847a3da3db4.

The module uses the actual upstream MonoHalts and IRHalts definitions. Its reference lowering emits a one-block IR program for a UInt64 literal or addition of two arbitrary UInt64 constants. Both executions are intended to halt with the same return value, untouched memory and host state, for arbitrary Input. The forward theorem has no assumed LowerRefines premise; reverse correspondence and exact observation equality are also stated.

This is a reference fragment, not validation of the production MetaM lowering output. There is no claim of coverage of arbitrary LCNF, calls, errors, memory, control flow, extraction, or the production --certify pipeline. Kernel status is pending. A later step must connect accepted actual compiler outputs to this checked fragment (or prove a broader semantic simulation). The upstream compiler remains in the trusted computing base.

Run: lake build LeanSVM.Compiler.LoweringScalarFragment
