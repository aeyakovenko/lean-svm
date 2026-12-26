#!/usr/bin/env python3
"""No proof in the library or the examples uses a tactic that trusts the compiler. Stdlib only."""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
found = []
for path in sorted([*ROOT.glob("LeanSVM/**/*.lean"), *ROOT.glob("Examples/**/*.lean"), *ROOT.glob("*.lean")]):
    text = path.read_text()
    # Comments and strings may name the tactics. Blank them, keeping the line breaks.
    text = re.sub(r'/-.*?-/|--[^\n]*|"(?:\\.|[^"\\\n])*"', lambda m: re.sub(r"[^\n]", " ", m[0]), text, flags=re.S)
    for number, line in enumerate(text.split("\n"), 1):
        if re.search(r"\b(bv_decide|native_decide)\b", line):
            found.append(f"{path.relative_to(ROOT)}:{number}: {line.strip()}")
print("\n".join(found))
sys.exit(bool(found))
