#!/usr/bin/env bash
# How much of a program does the kernel proof read back (lean-svm#173)? Prints one line per function:
# whether it is read, whether Lean accepts the generated text, and the first error.
#   scripts/check-read-back.sh <Module> <entry> [<Module> <entry> ...]
# Run it in the directory of the programs, with their modules built. At most four run at a time.
# This is no certificate: the function has to pass alone, while `certify` also has to accept the program.
#   READ_BACK_GEN   LEAN_PATH for reading the programs    (default: that of `lake env`)
#   READ_BACK_CHECK LEAN_PATH for checking the text       (default: the same)
#   LEAN_SVM        the lean-svm binary                   (default: that of `lake env`)
set -euo pipefail
paths=$(lake env printenv LEAN_PATH)
export READ_BACK_GEN=${READ_BACK_GEN:-$paths}
export READ_BACK_CHECK=${READ_BACK_CHECK:-$READ_BACK_GEN}
export LEAN_SVM=${LEAN_SVM:-$(lake env sh -c 'command -v lean-svm' || echo .lake/build/bin/lean-svm)}
export READ_BACK_WORK=${READ_BACK_WORK:-.lake/build/read-back}
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-8}
mkdir -p "$READ_BACK_WORK"

one() {
  local at="$READ_BACK_WORK/$2"
  if ! LEAN_PATH=$READ_BACK_GEN "$LEAN_SVM" read-back "$1" "$2" "$at.lean" >"$at.unread" 2>"$at.err"; then
    echo "$2: $(head -c 300 "$at.err")"
    return 1
  fi
  local code=0
  LEAN_PATH=$READ_BACK_CHECK lean "$at.lean" >"$at.log" 2>&1 || code=$?
  python3 -I - "$2" "$at" "$code" <<'PY'
import re, sys
entry, at, code = sys.argv[1], sys.argv[2], int(sys.argv[3])
lines = open(at + '.lean').read().split('\n')
# A function starts twice: its text, and after the table that its code computes what the table says.
starts = [(i, l[len('-- function '):]) for i, l in enumerate(lines, 1) if l.startswith('-- function ')]
errors, other = {}, []
for m in re.finditer(r'^\S*?\.lean:(\d+):\d+: error(?:\([^)]*\))?: (.*)', open(at + '.log').read(), re.M):
    above = [name for i, name in starts if i <= int(m[1])]
    if above:
        errors.setdefault(above[-1], []).append(f'line {m[1]}: {m[2]}')
    else:
        other.append(f'line {m[1]}: {m[2]}')
# Lean goes on after an error, so a function only counts if everything that it uses does.
names = list(dict.fromkeys(name for _, name in starts))
uses = {name: (set(lines[i][len('-- calls '):].split()) & set(names)) - {name} for i, name in starts}
failed = set(errors)
for name in names:
    if uses[name] & failed:
        failed.add(name)
unread = [l[len('not read '):] for l in open(at + '.unread').read().split('\n') if l.startswith('not read ')]
# Without a clean exit or an error that says why, nothing counts as checked.
broken = bool(other) or (code != 0 and not errors)
out = [f'== {entry}: {len(names) + len(unread)} functions, {len(names)} read, '
       f'{0 if broken else len(names) - len(failed)} checked by Lean']
if broken:
    out.append(f'  Lean stopped (exit code {code}): ' + (other or ['see ' + at + '.log'])[0][:200])
for name in names:
    if name in errors:
        out.append(f'  read, NOT checked  {name}: {errors[name][0][:160]} ({len(errors[name])} errors)')
    elif name in failed:
        out.append(f'  read, NOT checked  {name}: it uses {", ".join(sorted(uses[name] & failed))[:160]}')
    else:
        out.append(f'  read, {"not known" if broken else "checked"}  {name}')
out += [f'  not read  {l[:200]}' for l in unread]
print('\n'.join(out))
PY
}
export -f one
printf '%s %s\n' "$@" | xargs -P4 -L1 bash -c 'one "$0" "$1"'
