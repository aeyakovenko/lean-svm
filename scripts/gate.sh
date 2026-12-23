#!/usr/bin/env bash
# Gate before a push: rebase, then build what you changed and every file that imports it directly.
#   scripts/gate.sh          rebase on origin/main, build, repeat while main moves; it never pushes
#   scripts/gate.sh --many   also when more than 40 modules are to be built
#   scripts/gate.sh --list [base]   only print the list for the changes since base (default: origin/main)
# The list is made from the files on disk after the last rebase. Users two imports away are not in it.
set -euo pipefail
help=$(sed -n 2,6p "$0")
cd "$(git rev-parse --show-toplevel)"
many=0 list=0 base=origin/main
case "${1:-}" in --many) many=1 ;; --list) list=1 base=${2:-origin/main} ;; "") ;; *) echo "$help"; exit 2 ;; esac
is_root() { [[ $1 =~ ^(Main|Tests|Examples|LeanSVM|LeanSVM\.Verify|Percolator|(.*\.)?(PromiseMasterIndex|Check))$ ]]; }
modules() { grep '\.lean$' | grep -v '^scripts/' | sed 's/\.lean$//; s|/|.|g' || true; }

# Fills `build` and `left` (roots, and files that import a root: they pull in nearly everything).
collect() {
  local changed all m imports hit r
  changed=$(git diff --name-only --diff-filter=d "$base" -- | modules)
  gone=$(git diff --name-only --no-renames --diff-filter=D "$base" -- | modules)
  all=$(git ls-files -co --exclude-standard | sort -u | modules)
  build=() left=()
  for m in $all; do
    f=${m//.//}.lean; [ -f "$f" ] || continue
    imports=$(sed -nE 's/^(public )?(meta )?import (all )?([A-Za-z0-9_.]+).*/\4/p' "$f")
    hit=0; grep -qxF "$m" <<<"$changed" && hit=1
    for r in $imports; do
      if ! is_root "$r" && grep -qxF "$r" <<<"$changed"$'\n'"$gone"; then hit=1; fi
    done
    [ $hit = 1 ] || continue
    for r in "$m" $imports; do if is_root "$r"; then hit=2; fi; done
    if [ $hit = 2 ]; then left+=("$m"); else build+=("$m"); fi
  done
}

while :; do
  if [ $list = 0 ]; then
    [ -z "$(git status --porcelain -uno)" ] || { echo "commit your changes first"; exit 2; }
    git fetch -q origin
    git rebase -q origin/main || { echo "conflict: resolve it, then run the gate again"; exit 1; }
    main=$(git rev-parse origin/main)
    ! git grep -nE '^(<{7}|>{7}) ' || { echo "conflict markers left in the files above"; exit 1; }
    if [ -f scripts/check_orphans.py ]; then
      python3 -B scripts/check_orphans.py || { echo "import the modules above in Percolator.lean"; exit 1; }
    fi
  fi
  collect
  [ ${#build[@]} = 0 ] || printf '%s\n' "${build[@]}"
  echo "${#build[@]} modules to build; left to the full build: ${left[*]:-none}"
  if git diff --name-only "$base" -- | grep -qE '^LeanSVM/(Compiler/|Svm/Checker)|^lakefile|^lake-manifest'; then
    echo "NOTE compiler, certifier, checker or version pin: this list is not enough. Certify programs, ask for a full"
    echo "     build, and let the coordinator read the change before you push."
  fi
  [ $list = 0 ] || exit 0
  if [ ${#build[@]} -gt 40 ] && [ $many = 0 ]; then echo "more than 40 modules: go on with --many"; exit 3; fi
  # Is every Dsl module in one of the checker's lists? The test imports LeanSVM.Verify only so that Lake runs it again;
  # without that import it takes a second.
  surface=LeanSVM/Svm/CheckerSurfaceTest.lean
  if [ -f $surface ]; then
    nice -n 10 lake build LeanSVM.Svm.Checker
    sed '/^import LeanSVM\.Verify$/d' $surface | lake env lean --stdin || { echo "see $surface"; exit 1; }
  fi
  [ ${#build[@]} = 0 ] || nice -n 10 lake build --wfail "${build[@]}"
  git fetch -q origin
  [ "$(git rev-parse origin/main)" != "$main" ] || break
  echo "origin/main has moved: once more"
done
echo "gate green for $(git rev-parse HEAD)"
