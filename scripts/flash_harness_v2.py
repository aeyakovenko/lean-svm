#!/usr/bin/env python3
"""
Flash-Harness v2: Zero-token context packager + compact error-only Lake build wrapper
for Lean 4 / lean-svm / percolator-lean workers.

Subcommands:
  pack  --repo DIR --files F1 [F2 ...] [--symbols S1 S2 ...] --out OUT.md
        Emits a compact (<25 KB) markdown dossier containing:
        - Module DAG & downstream consumers
        - Exact signatures of all structures/defs/theorems in target files
        - Textual usages of requested symbols across Lean source files (not semantic references)
  build --repo DIR [--] <lake build args...>
        Runs `lake build --wfail <args...>` and filters out 95 KB of cached
        "Replayed ..." / "[Hygiene & Axiom Audit PASSED]" noise, printing ONLY:
        - Build status + elapsed time + job count
        - Any `error:` / `warning:` blocks with 3 lines of source context
        - Target module's own `[Hygiene & Axiom Audit PASSED]` summary line
"""
import argparse, os, re, subprocess, sys, time
from pathlib import Path

DECL_RE = re.compile(
    r'^(?:@\[.*?\]\s*)*(?:private\s+|protected\s+|noncomputable\s+|abbrev\s+|'
    r'def\s+|theorem\s+|lemma\s+|structure\s+|inductive\s+|class\s+|instance\s+)'
    r'([A-Za-z0-9_.\']+)'
)

def find_symbol_hits(repo, files, symbols):
    """Find literal, case-sensitive symbol mentions in one source-tree pass.

    Ignore hidden directories and generated build output. Retain at most 25
    preview lines per symbol, but count every matching source line.
    """
    excluded = {(repo / f).resolve() for f in files}
    hits = {sym: (0, []) for sym in symbols}
    needles = {sym: sym.encode("utf-8") for sym in hits}
    for root, dirs, names in os.walk(repo):
        dirs[:] = sorted(d for d in dirs if not d.startswith(".") and d != "build")
        for name in sorted(names):
            if not name.endswith(".lean") or name.startswith("."):
                continue
            path = Path(root) / name
            if path in excluded or (path.is_symlink() and path.resolve() in excluded):
                continue
            text = path.read_bytes()
            rel = path.relative_to(repo).as_posix()
            for sym, (count, preview) in hits.items():
                start, number = 0, 1
                while start < len(text):
                    pos = text.find(needles[sym], start)
                    if pos < 0:
                        break
                    number += text.count(b"\n", start, pos)
                    end = text.find(b"\n", pos)
                    if end < 0:
                        end = len(text)
                    if len(preview) < 25:
                        beginning = max(start, text.rfind(b"\n", start, pos) + 1)
                        line = text[beginning:end].decode("utf-8", errors="replace").rstrip("\r")
                        preview.append(f"{rel}:{number}:{line}"[:140])
                    count += 1
                    # Count a line once even if it mentions this symbol repeatedly.
                    start, number = end + 1, number + 1
                hits[sym] = (count, preview)
    return hits


def cmd_pack(args):
    repo = Path(args.repo).resolve()
    out_lines = [f"# Flash-Harness v2 Context Dossier\n", f"Repo: `{repo}`\n"]

    # 1. File overview + imports + declaration signatures
    for rel in args.files:
        p = repo / rel
        if not p.exists():
            out_lines.append(f"\n## MISSING: `{rel}`\n")
            continue
        lines = p.read_text(errors="replace").splitlines()
        imports = [l.strip() for l in lines[:80] if l.strip().startswith("import ")]
        out_lines.append(f"\n## File: `{rel}` ({len(lines)} LOC)\n")
        if imports:
            out_lines.append("Imports: " + ", ".join(f"`{i[7:]}`" for i in imports) + "\n")
        out_lines.append("Declarations (signature preview):\n```lean\n")
        i = 0
        decl_count = 0
        while i < len(lines):
            line = lines[i]
            m = DECL_RE.match(line.lstrip())
            if m and not line.startswith("  "):
                decl_count += 1
                # Grab up to 4 lines of signature until := or where
                sig = [f"-- L{i+1}"]
                for j in range(i, min(i + 5, len(lines))):
                    sig.append(lines[j])
                    if ":=" in lines[j] or lines[j].rstrip().endswith("where"):
                        break
                out_lines.append("\n".join(sig) + "\n")
            i += 1
        out_lines.append(f"```\n(Total top-level decls: {decl_count})\n")

    # 2. Downstream call sites for requested symbols
    if args.symbols:
        out_lines.append("\n## Downstream Call Sites\n")
        hits_by_symbol = find_symbol_hits(repo, args.files, args.symbols)
        for sym in args.symbols:
            count, preview = hits_by_symbol[sym]
            out_lines.append(f"\n### `{sym}` ({count} external hits)\n")
            for h in preview:
                out_lines.append(f"- `{h}`\n")
            if count > len(preview):
                out_lines.append(f"- ... (+{count - len(preview)} more)\n")

    text = "".join(out_lines)
    if args.out:
        Path(args.out).write_text(text)
        print(f"Wrote {len(text)} bytes ({len(text.splitlines())} lines) to {args.out}")
    else:
        print(text)

def cmd_build(args):
    repo = Path(args.repo).resolve()
    targets = [t for t in args.targets if t != "--"]
    cmd = ["lake", "build", "--wfail"] + targets
    t0 = time.time()
    proc = subprocess.run(cmd, cwd=repo, capture_output=True, text=True)
    dt = time.time() - t0
    combined = proc.stdout + "\n" + proc.stderr
    lines = combined.splitlines()

    # Keep errors, warnings, Built lines, target hygiene lines, and final summary
    kept = []
    in_err_block = False
    target_names = set(targets)
    for l in lines:
        s = l.strip()
        if not s:
            if in_err_block:
                kept.append("")
                in_err_block = False
            continue
        # Strip carriage-return progress spinners
        if "\r" in l:
            s = l.split("\r")[-1].strip()
        if s.startswith(("error:", "warning:", "✖", "Some required targets", "Build completed")):
            in_err_block = s.startswith(("error:", "warning:"))
            kept.append(s)
        elif in_err_block:
            if s.startswith(("ℹ [", "✔ [", "trace:", "info:")):
                in_err_block = False
            else:
                kept.append("  " + s)
        elif s.startswith("ℹ [") and "Built " in s:
            kept.append(s)
        elif "[Hygiene & Axiom Audit" in s:
            # Keep FAIL always, or PASS for one of the requested targets
            if "FAILED" in s or any(t in s for t in target_names):
                kept.append(s)
        elif "error:" in s.lower() and not s.startswith("trace:"):
            kept.append(s)

    # Deduplicate consecutive identical lines & cap output to 160 lines
    print(f"[flash_harness_v2 build] exit={proc.returncode} time={dt:.1f}s targets={' '.join(targets)}")
    if kept:
        for l in kept[:160]:
            print(l)
        if len(kept) > 160:
            print(f"... ({len(kept) - 160} more lines truncated)")
    elif proc.returncode != 0:
        for l in lines[-40:]:
            print(l)
    sys.exit(proc.returncode)

def main():
    p = argparse.ArgumentParser()
    sub = p.add_subparsers(dest="cmd", required=True)
    pp = sub.add_parser("pack")
    pp.add_argument("--repo", required=True)
    pp.add_argument("--files", nargs="+", required=True)
    pp.add_argument("--symbols", nargs="*", default=[])
    pp.add_argument("--out", default=None)

    pb = sub.add_parser("build")
    pb.add_argument("--repo", required=True)
    pb.add_argument("targets", nargs=argparse.REMAINDER)

    args = p.parse_args()
    if args.cmd == "pack":
        cmd_pack(args)
    else:
        cmd_build(args)

if __name__ == "__main__":
    main()
