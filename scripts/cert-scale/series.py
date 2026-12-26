#!/usr/bin/env python3
"""Writes `Series.lean`: programs `fN` that call N different `@[noinline]` helpers, one after
the other. Each helper is `b32` of `Scale.lean` (32 loads with early returns) with its own
offsets, compare constants and error codes, so the compiler does not merge them.
`pN` is the same with pure helpers: straight-line `UInt64` arithmetic with one return each.
Usage: series.py [--checks K] <out.lean> <N>..."""
import sys

args = sys.argv[1:]
checks = 32
if args[0] == "--checks":
    checks, args = int(args[1]), args[2:]
out, ns = args[0], [int(a) for a in args[1:]]

src = ["import LeanSVM.Runtime", "set_option autoImplicit false", "namespace Series",
       "open LeanSVM", ""]
for k in range(max(ns)):
    src.append(f"@[noinline] def h{k} : Ptr → SolanaM Unit := fun input => do")
    for i in range(checks):
        j = k * checks + i
        src += [f"  if (← rawLoadU64 (input + {96 + 8 * j})) != {1000 + j} then",
                f"    SolanaM.fail {1 + j}", "  else"]
    src += ["  pure ()", ""]
for n in ns:
    src.append(f"def f{n} : Ptr → SolanaM Unit := fun input => do")
    src += [f"  h{k} input" for k in range(n)]
    src.append("")
for k in range(max(ns)):
    src.append(f"@[noinline] def g{k} (x : UInt64) : UInt64 :=")
    for i in range(36):
        j = k * 36 + i
        src.append(f"  let x := (x ^^^ (x >>> {1 + j % 60})) * {2 * j + 3} + {j + 7}")
    src += ["  x", ""]
for n in ns:
    src += [f"def p{n} : Ptr → SolanaM Unit := fun input => do",
            "  let x ← rawLoadU64 (input + 96)"]
    src += [f"  let x := g{k} x" for k in range(n)]
    src += ["  rawStoreU64 (input + 104) x", ""]
src.append("end Series")
open(out, "w").write("\n".join(src) + "\n")
