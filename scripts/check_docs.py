#!/usr/bin/env python3
"""The guides name only what is in the tree: every relative link leads to a file, and every name or path
in backticks occurs in the code. Stdlib only."""
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
GUIDES = ["README.md", "AUDIT.md", "LeanSVM/Svm/Spec/README.md",
          ".agents/skills/lean-svm-verification/SKILL.md"]
# Names that belong to Solana, to a program's own repository or to a placeholder.
OUTSIDE = set(
    # Solana instructions and errors; Agave and SPL names; shell and editor words.
    "FreezeAccount CopyOverlapping TransferFee TransferHook spl_token spl_token_2022 O_TRUNC copy2 killall pkill "
    "edit_file has_one "
    # Agave runtime features.
    "account_data_direct_mapping replace_spl_token_with_p_token raise_cpi_nesting_limit_to_8 syscall_parameter_address_restrictions "
    "virtual_address_space_adjustments direct_account_pointers_in_program_input "
    # Placeholders for the files and names of a program's own repository.
    "Allocate Assign gov Assumptions.lean Audit/Common.lean Audit/Core.lean Check.lean Dispatch.lean Fixtures.lean MyProg.lean "
    "MyProtocol.lean SimpleOps.lean TypedHygieneCheck.lean VaultOps.lean FooNV dispatch_op_eq maxMoveBps progOk FooWitness "
    "runProg splV1AuthOk PostGen.othersNone set_f".split())

files = subprocess.check_output(["git", "ls-files"], cwd=ROOT, text=True).split("\n")
words = set()
for f in files:
    if f.endswith((".lean", ".rs", ".sh", ".py", ".toml")):
        text = (ROOT / f).read_text(errors="replace")
        if f.endswith(".lean"):  # a deleted name that a comment still mentions is not in the code
            text = re.sub(r"/-.*?-/", " ", text, flags=re.S)
            text = re.sub(r"--[^\n]*", " ", text)
        words.update(re.findall(r"[A-Za-z_][\w']*", text))

errors = []
for guide in GUIDES:
    text = (ROOT / guide).read_text()
    text = re.sub(r"^```.*?^```", "", text, flags=re.S | re.M)
    for target in re.findall(r"\]\(([^)\s]+)\)", text):
        path = target.split("#")[0]
        if path and "://" not in path and not (ROOT / guide).parent.joinpath(path).exists():
            errors.append(f"{guide}: no file {target}")
    for token in re.findall(r"`([^`\n]+)`", text):
        if re.fullmatch(r"[\w./-]+\.(lean|rs|sh|py|md|toml)", token) and "<" not in token:
            if token not in OUTSIDE and not any(("/" + f).endswith("/" + token.removeprefix("./")) for f in files):
                errors.append(f"{guide}: no file `{token}`")
        elif re.fullmatch(r"[A-Za-z_][\w']*(\.[A-Za-z_][\w']*)*", token):
            name = token.split(".")[-1]
            if name not in words and token not in OUTSIDE:
                errors.append(f"{guide}: no name `{token}`")

for e in sorted(set(errors)):
    print(e)
sys.exit(bool(errors))
