#!/usr/bin/env python3
# mk.py K : writes k<K>/Fix.lean, a program with K join points in a row, and k<K>/Gen.lean
import os, sys
k = int(sys.argv[1])
here = os.path.dirname(os.path.abspath(__file__))
d = os.path.join(here, "k%d" % k)
os.makedirs(d, exist_ok=True)
base = open(os.path.join(here, "..", "Fix.lean")).read()
head = base[:base.index("def entry")]
body = "def entry (input : Ptr) : SolanaM Unit := do\n  let n ← rawLoadU64 input\n"
for i in range(1, k + 1):
    body += ("  let mut x%d : UInt64 := 3\n  if n == %d then\n    x%d ← rawLoadU64 (input + %d)\n"
             "  rawStoreU64 (input + %d) x%d\n") % (i, 4 + i, i, 16 * i, 16 * i + 8, i)
body += ("  bump (input + 24)\n  bump (input + 32)\n  let t ← sum (input + 64) (n &&& 7) 0\n"
         "  rawStoreU64 (input + 40) t\n\nend Spike\n")
open(os.path.join(d, "Fix.lean"), "w").write(head + body)
open(os.path.join(d, "Gen.lean"), "w").write(
    open(os.path.join(here, "..", "Gen.lean")).read().replace('/ "scratch-meaning"',
        '/ "scratch-meaning" / "abs" / "k%d"' % k))
