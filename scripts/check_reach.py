#!/usr/bin/env python3
"""Every module that build-and-test.sh, check-certify-examples.sh or an svm-runner test compiles is built by a plain
`lake build`. Otherwise those tests stop on a clean checkout, or run against an old object file."""
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
MODULE = re.compile(r"\b(?:Examples|LeanSVM)(?:\.[A-Z]\w*)+")
IMPORT = re.compile(r"^(?:public )?(?:meta )?import (?:all )?([\w.]+)", re.M)


def path(module):
    return ROOT / (module.replace(".", "/") + ".lean")


reached, todo = set(), ["LeanSVM", "Examples", "Main", "Tests"]
while todo:
    module = todo.pop()
    if module not in reached and path(module).exists():
        reached.add(module)
        todo += IMPORT.findall(path(module).read_text())

users = [ROOT / "scripts/build-and-test.sh", ROOT / "scripts/check-certify-examples.sh"]
users += sorted((ROOT / "svm-runner").glob("tests/*.rs")) + sorted((ROOT / "svm-runner").glob("src/**/*.rs"))
missing = 0
for user in users:
    for module in sorted(set(MODULE.findall(user.read_text()))):
        if module not in reached:
            if path(module).with_suffix("").is_dir() and not path(module).exists():
                continue  # a folder of modules
            missing += 1
            why = "no root imports it" if path(module).exists() else "there is no such file"
            print(f"{user.relative_to(ROOT)}: {module}: {why}")
print(f"MODULES_NOT_BUILT={missing}")
sys.exit(missing != 0)
