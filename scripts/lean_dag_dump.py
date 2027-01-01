#!/usr/bin/env python3
"""Static Lean 4 Module & Declaration DAG pre-dumper.

Usage:
  python3 /tmp/lean_dag_dump.py --repo /home/ubuntu/perc-cdsl-payouts --root Percolator/Insurance --out /tmp/dag_ins.txt
  python3 /tmp/lean_dag_dump.py --repo /home/ubuntu/lsvm-dsl-a --root LeanSVM/Svm --max-decls 1
"""
import argparse
import os
import re
from collections import defaultdict

# Match the optional modifiers from Lean.Parser.Module.Syntax.import (Lean 4.36).
IMP_RE = re.compile(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.]+)")
DECL_RE = re.compile(r"^(?:(?:private|protected|noncomputable|partial|unsafe|@\[[^\]]+\])\s+)*(def|abbrev|theorem|lemma|structure|inductive|class)\s+([A-Za-z0-9_'.]+)")


def module_of_path(repo: str, path: str) -> str:
    rel = os.path.relpath(path, repo)
    if rel.endswith(".lean"):
        rel = rel[:-5]
    return rel.replace(os.sep, ".")


def scan_repo(repo: str, prefixes: tuple[str, ...]):
    mod_to_path = {}
    imports = defaultdict(list)
    imported_by = defaultdict(list)
    loc = {}
    decls = defaultdict(list)  # mod -> [(line, kind, name)]

    for pfx in prefixes:
        base = os.path.join(repo, pfx)
        if not os.path.exists(base):
            continue
        for root, _, files in os.walk(base):
            for fn in files:
                if not fn.endswith(".lean"):
                    continue
                fp = os.path.join(root, fn)
                mod = module_of_path(repo, fp)
                mod_to_path[mod] = fp
                with open(fp, errors="ignore") as source:
                    lines = source.read().splitlines()
                loc[mod] = len(lines)
                for idx, line in enumerate(lines, 1):
                    m = IMP_RE.match(line)
                    if m:
                        dep = m.group(1)
                        imports[mod].append(dep)
                        imported_by[dep].append(mod)
                    dm = DECL_RE.match(line)
                    if dm:
                        decls[mod].append((idx, dm.group(1), dm.group(2)))
    return mod_to_path, imports, imported_by, loc, decls


def topo_layers(mods: set[str], imports: dict[str, list[str]]) -> list[list[str]]:
    in_deg = {m: 0 for m in mods}
    rev = defaultdict(list)
    for m in mods:
        for d in imports.get(m, []):
            if d in mods:
                in_deg[m] += 1
                rev[d].append(m)
    layers = []
    ready = sorted([m for m, deg in in_deg.items() if deg == 0])
    seen = set()
    while ready:
        layers.append(ready)
        seen.update(ready)
        nxt = []
        for u in ready:
            for v in rev[u]:
                in_deg[v] -= 1
                if in_deg[v] == 0:
                    nxt.append(v)
        ready = sorted(nxt)
    rem = sorted(mods - seen)
    if rem:
        layers.append(rem)
    return layers


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--repo", required=True)
    ap.add_argument("--root", required=True, help="Subdirectory or module prefix (e.g. Percolator/Insurance)")
    ap.add_argument("--out", default="", help="Optional output path (prints to stdout if omitted)")
    ap.add_argument("--max-decls", type=int, default=8, help="Max key decls printed per module")
    args = ap.parse_args()

    prefixes = ("Percolator", "LeanSVM")
    mod_to_path, imports, imported_by, loc, decls = scan_repo(args.repo, prefixes)
    mod_pfx = args.root.rstrip("/").replace("/", ".")
    target_mods = {m for m in mod_to_path if m == mod_pfx or m.startswith(mod_pfx + ".")}
    layers = topo_layers(target_mods, imports)

    ext_deps = sorted({d for m in target_mods for d in imports.get(m, []) if d not in target_mods})
    rev_ext = sorted({u for m in target_mods for u in imported_by.get(m, []) if u not in target_mods})

    out_lines = [
        f"# Pre-Dumped Lean DAG: {mod_pfx} ({len(target_mods)} modules, {sum(loc[m] for m in target_mods):,} LOC)",
        f"External upstream deps ({len(ext_deps)}): {', '.join(ext_deps[:25])}" + (" ..." if len(ext_deps) > 25 else ""),
        f"External downstream consumers ({len(rev_ext)}): {', '.join(rev_ext[:20])}" + (" ..." if len(rev_ext) > 20 else ""),
        "",
        "## Topological Build/Proof Layers (Leaves -> Roots)",
    ]
    for li, layer in enumerate(layers):
        out_lines.append(f"### Layer {li} ({len(layer)} mods)")
        for m in layer:
            internal_deps = [d.split(".")[-1] for d in imports.get(m, []) if d in target_mods]
            ds = decls.get(m, [])
            key_ds = [f"{nm}@{ln}" for ln, _, nm in ds[:args.max_decls]]
            more = f" (+{len(ds)-args.max_decls})" if len(ds) > args.max_decls else ""
            out_lines.append(
                f"- `{m}` ({loc[m]}L) <- [{', '.join(internal_deps)}] | decls: {', '.join(key_ds)}{more}"
            )

    text = "\n".join(out_lines) + "\n"
    if args.out:
        with open(args.out, "w") as f:
            f.write(text)
        print(f"Wrote {len(out_lines)} lines ({len(text)} bytes) to {args.out}")
    else:
        print(text)


if __name__ == "__main__":
    main()
