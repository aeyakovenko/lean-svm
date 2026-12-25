#!/usr/bin/env python3
"""Cuts the front-end theorems (`svm_safe_exec` and what uses them) out of a certificate that
`certify --kernel-proof` wrote, so that the rest (data, lowering, machine, ELF and hash) can be
checked on programs the front end cannot yet do. Usage: nofrontend.py <in.lean> <out.lean>."""
import re
import sys

src = open(sys.argv[1]).read()
start = src.index("/-! ## Front-end discharge")
end = src.index("/-- The bytes of the `.so` under certification")
src = src[:start] + src[end:]
for name in ("certifiedElf_so", "chainRefines_so"):
    m = re.search(r"^theorem %s\b.*?(?=\n\n|\Z)" % name, src, re.M | re.S)
    if m:
        src = src[:m.start()] + src[m.end():]
src = re.sub(r"^#(check|print axioms) @?(certifiedElf_so|chainRefines_so|frontend\w+|neverErr0)\n", "", src, flags=re.M)
open(sys.argv[2], "w").write(src)
