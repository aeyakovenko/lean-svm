#!/usr/bin/env python3
"""Exact audit-surface LOC & dead-module analyzer for `lean-svm` (`lean-svm#124`).

Parses Lean 4 `import` graphs starting from `LeanSVM/Svm/{Spec,Decl,Chain,Checker}.lean`
(and optionally a target consumer program's `Audit/` directory) and reports:
  1. Per-layer reachable module counts and exact `non-thm / code / total` LOC:
     - `Svm/Spec`    (`LeanSVM.Svm.Spec`)
     - `Svm/Decl`    (`LeanSVM.Svm.Decl`)
     - `Svm/Chain`   (`LeanSVM.Svm.Chain`)
     - `Svm/Checker` (`LeanSVM.Svm.Checker`)
     - Combined `Svm/{Spec,Decl,Chain}` audit surface
     - Full `LeanSVM/` workspace summary
     - Optional consumer `Audit/` closure (`--audit-dir`)
  2. Top largest transitive modules pulled into each `Svm/*` layer (to guide trimming).
  3. Unreachable ("dead") `.lean` files under `LeanSVM/` not transitively imported by
     any live root (`LeanSVM.lean`, `Tests.lean`, `Examples.lean`, `Main.lean`,
     `LeanSVM/Verify/HygieneCheck.lean`, `LeanSVM/Svm/*.lean`, plus optional external
     consumer roots such as `--consumer /home/ubuntu/perc-compiler/Percolator`).

Definitions:
  - `total`   : raw line count of each `.lean` file.
  - `code`    : non-blank lines containing at least one token outside `--` / `/- ... -/`
                comments.
  - `non-thm` : `code` lines outside top-level `theorem` / `lemma` / `example`
                declarations (i.e. definitions, `structure`, `inductive`, `abbrev`,
                `class`, `instance`, `def`, `macro`, `syntax`, `import`, `namespace`).
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from collections import deque
from dataclasses import dataclass
from pathlib import Path

IMPORT_RE = re.compile(r"^\s*(?:public\s+)?import\s+([A-Za-z0-9_.]+)")

TOP_DECL_KW_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*"
    r"(?:(?:private|protected|noncomputable|unsafe|partial|local|scoped|meta)\s+)*"
    r"(theorem|lemma|example|def|abbrev|structure|inductive|class|instance|"
    r"axiom|opaque|constant|macro|macro_rules|syntax|elab|elab_rules|declare_syntax_cat|"
    r"notation|prefix|infix|infixl|infixr|postfix|attribute|initialize|builtin_initialize|"
    r"namespace|end|section|open|variable|universe|set_option|import|export|mutual|"
    r"deriving|register_simp_attr|add_aesop_rules|run_cmd|#eval|#check|#print|#guard|"
    r"#audit_check|#audit_report)\b"
)

THM_KINDS = {"theorem", "lemma", "example"}

DEFAULT_LAYERS = [
    ("Svm/Spec", ["LeanSVM.Svm.Spec"]),
    ("Svm/Decl", ["LeanSVM.Svm.Decl"]),
    ("Svm/Chain", ["LeanSVM.Svm.Chain"]),
    ("Svm/Checker", ["LeanSVM.Svm.Checker"]),
]


@dataclass(frozen=True)
class FileMetrics:
    mod: str
    rel_path: str
    total_loc: int
    code_loc: int
    non_thm_loc: int
    imports: tuple[str, ...]


def strip_comments_per_line(text: str) -> list[str]:
    """Return comment-stripped text per line, handling nested `/- ... -/`, `--`, and strings."""
    out_lines: list[str] = []
    block_depth = 0
    for raw in text.splitlines():
        n = len(raw)
        i = 0
        in_str = False
        buf: list[str] = []
        while i < n:
            ch = raw[i]
            nxt = raw[i + 1] if i + 1 < n else ""
            if block_depth > 0:
                if ch == "/" and nxt == "-":
                    block_depth += 1
                    i += 2
                elif ch == "-" and nxt == "/":
                    block_depth -= 1
                    i += 2
                else:
                    i += 1
            elif in_str:
                buf.append(ch)
                if ch == "\\" and i + 1 < n:
                    buf.append(nxt)
                    i += 2
                elif ch == '"':
                    in_str = False
                    i += 1
                else:
                    i += 1
            else:
                if ch == "-" and nxt == "-":
                    break
                if ch == "/" and nxt == "-":
                    block_depth += 1
                    i += 2
                elif ch == '"':
                    in_str = True
                    buf.append(ch)
                    i += 1
                else:
                    buf.append(ch)
                    i += 1
        out_lines.append("".join(buf))
    return out_lines


def analyze_lean_file(repo: Path, path: Path, mod: str) -> FileMetrics:
    text = path.read_text(encoding="utf-8")
    raw_lines = text.splitlines()
    stripped = strip_comments_per_line(text)

    imports: list[str] = []
    code_loc = 0
    non_thm_loc = 0
    in_thm = False
    pending_attr_at_col0 = False

    for line in stripped:
        s = line.strip()
        if not s:
            continue
        code_loc += 1

        m_imp = IMPORT_RE.match(line)
        if m_imp:
            imports.append(m_imp.group(1))

        # Track top-level declarations (column 0).
        if not line[0].isspace():
            if s.startswith("@["):
                # Attribute line preceding a top-level declaration: check if keyword is on same line.
                m_kw = TOP_DECL_KW_RE.match(line)
                if m_kw:
                    in_thm = m_kw.group(1) in THM_KINDS
                    pending_attr_at_col0 = False
                else:
                    # Wait for the declaration keyword on the next col-0 line; don't prematurely
                    # credit attribute lines of a theorem if followed by `theorem`? Keep simple:
                    # attribute lines themselves are 1 line of metadata; reset `in_thm` until kw.
                    in_thm = False
                    pending_attr_at_col0 = True
            else:
                m_kw = TOP_DECL_KW_RE.match(line)
                if m_kw:
                    in_thm = m_kw.group(1) in THM_KINDS
                    pending_attr_at_col0 = False
                elif pending_attr_at_col0:
                    pending_attr_at_col0 = False
                # Lines starting with `|`, `where`, `deriving`, `by`, etc. at col 0 stay in current decl.

        if not in_thm:
            non_thm_loc += 1

    rel = path.relative_to(repo).as_posix()
    return FileMetrics(
        mod=mod,
        rel_path=rel,
        total_loc=len(raw_lines),
        code_loc=code_loc,
        non_thm_loc=non_thm_loc,
        imports=tuple(imports),
    )


def path_to_mod(repo: Path, path: Path) -> str:
    rel = path.relative_to(repo).with_suffix("")
    return ".".join(rel.parts)


def load_workspace_modules(repo: Path) -> dict[str, FileMetrics]:
    """Load all `.lean` modules in `repo` (excluding `.lake/` and build directories)."""
    mods: dict[str, FileMetrics] = {}
    for p in sorted(repo.rglob("*.lean")):
        rel_parts = p.relative_to(repo).parts
        if any(part.startswith(".") or part in ("build", "scripts", "svm-runner") for part in rel_parts):
            continue
        mod = path_to_mod(repo, p)
        mods[mod] = analyze_lean_file(repo, p, mod)
    return mods


def reachable_closure(
    mods: dict[str, FileMetrics], roots: list[str], prefix: str | None = None
) -> set[str]:
    seen: set[str] = set()
    q: deque[str] = deque()
    for r in roots:
        if r in mods and r not in seen:
            seen.add(r)
            q.append(r)
    while q:
        cur = q.popleft()
        fm = mods.get(cur)
        if fm is None:
            continue
        for dep in fm.imports:
            if dep in mods and dep not in seen:
                seen.add(dep)
                q.append(dep)
    if prefix is not None:
        return {m for m in seen if m == prefix or m.startswith(prefix + ".")}
    return seen


def summarize(mods: dict[str, FileMetrics], mod_set: set[str]) -> dict[str, int]:
    total = sum(mods[m].total_loc for m in mod_set)
    code = sum(mods[m].code_loc for m in mod_set)
    non_thm = sum(mods[m].non_thm_loc for m in mod_set)
    return {
        "modules": len(mod_set),
        "non_thm_loc": non_thm,
        "code_loc": code,
        "total_loc": total,
    }


def scan_external_lean_imports(consumer_dirs: list[Path]) -> dict[str, list[str]]:
    """Return map `LeanSVM.* module -> list of external consumer file paths importing it`."""
    used_by: dict[str, list[str]] = {}
    for cdir in consumer_dirs:
        if not cdir.exists():
            continue
        for p in sorted(cdir.rglob("*.lean")):
            if any(part.startswith(".") or part == "build" for part in p.parts):
                continue
            stripped = strip_comments_per_line(p.read_text(encoding="utf-8"))
            for line in stripped:
                m_imp = IMPORT_RE.match(line)
                if m_imp:
                    dep = m_imp.group(1)
                    if dep == "LeanSVM" or dep.startswith("LeanSVM."):
                        used_by.setdefault(dep, []).append(p.as_posix())
    return used_by


def find_dead_leansvm_modules(
    repo: Path,
    mods: dict[str, FileMetrics],
    consumer_dirs: list[Path],
    include_examples_main: bool = True,
) -> tuple[list[FileMetrics], dict[str, list[str]]]:
    """Find `LeanSVM/**/*.lean` files unreachable from live roots and external consumers."""
    roots: list[str] = []
    for base in ("LeanSVM", "Tests", "LeanSVM.Verify.HygieneCheck"):
        if base in mods:
            roots.append(base)
    if include_examples_main:
        for base in ("Examples", "Main"):
            if base in mods:
                roots.append(base)
    # Include all LeanSVM/Svm/*.lean top-level modules as roots.
    svm_dir = repo / "LeanSVM" / "Svm"
    if svm_dir.exists():
        for p in sorted(svm_dir.glob("*.lean")):
            m = path_to_mod(repo, p)
            if m in mods:
                roots.append(m)

    ext_imports = scan_external_lean_imports(consumer_dirs)
    for dep in ext_imports:
        if dep in mods:
            roots.append(dep)

    live = reachable_closure(mods, roots, prefix="LeanSVM")
    all_lsvm = {m for m in mods if m.startswith("LeanSVM.")}
    dead_names = sorted(all_lsvm - live)
    return [mods[m] for m in dead_names], ext_imports


def shortest_import_path(
    mods: dict[str, FileMetrics], roots: list[str], target: str
) -> list[str]:
    """Return shortest import chain from any root in `roots` to `target`."""
    parent: dict[str, str | None] = {}
    q: deque[str] = deque()
    for r in roots:
        if r in mods and r not in parent:
            parent[r] = None
            q.append(r)
    while q:
        cur = q.popleft()
        if cur == target:
            path: list[str] = []
            node: str | None = cur
            while node is not None:
                path.append(node)
                node = parent[node]
            path.reverse()
            return path
        fm = mods.get(cur)
        if fm is None:
            continue
        for dep in fm.imports:
            if dep in mods and dep not in parent:
                parent[dep] = cur
                q.append(dep)
    return []


def find_project_root(path: Path) -> Path:
    """Walk upward from `path` looking for a Lake project root (`lakefile.toml`/`lakefile.lean`)."""
    cur = path.resolve()
    for d in (cur, *cur.parents):
        if (d / "lakefile.toml").exists() or (d / "lakefile.lean").exists():
            return d
    return cur


def analyze_audit_dir(
    repo: Path, mods: dict[str, FileMetrics], audit_dir: Path
) -> tuple[dict[str, int], dict[str, int], dict[str, int], set[str]]:
    """Analyze a consumer program's `Audit/` directory and its transitive `LeanSVM.*` closure.

    Also follows imports inside the consumer project root (e.g. `Audit/` -> `Impl/` -> `LeanSVM.*`).
    """
    audit_dir = audit_dir.resolve()
    proj_root = find_project_root(audit_dir)
    consumer_mods = load_workspace_modules(proj_root) if proj_root != repo else {}

    audit_files = sorted(p for p in audit_dir.rglob("*.lean") if ".lake" not in p.parts)
    audit_total = 0
    audit_code = 0
    audit_non_thm = 0
    audit_mod_names: list[str] = []
    lsvm_roots: set[str] = set()

    for p in audit_files:
        fm = analyze_lean_file(audit_dir, p, p.stem)
        audit_total += fm.total_loc
        audit_code += fm.code_loc
        audit_non_thm += fm.non_thm_loc
        if proj_root != repo:
            mname = path_to_mod(proj_root, p)
            if mname in consumer_mods:
                audit_mod_names.append(mname)
        for dep in fm.imports:
            if dep == "LeanSVM" or dep.startswith("LeanSVM."):
                lsvm_roots.add(dep)

    # Walk consumer-internal imports (e.g. Audit -> Impl -> Layout -> LeanSVM.*).
    consumer_closure = reachable_closure(consumer_mods, audit_mod_names) if consumer_mods else set()
    for cm in consumer_closure:
        for dep in consumer_mods[cm].imports:
            if dep == "LeanSVM" or dep.startswith("LeanSVM."):
                lsvm_roots.add(dep)

    lsvm_closure = reachable_closure(mods, sorted(lsvm_roots), prefix="LeanSVM")
    audit_stats = {
        "modules": len(audit_files),
        "non_thm_loc": audit_non_thm,
        "code_loc": audit_code,
        "total_loc": audit_total,
    }
    consumer_stats = summarize(consumer_mods, consumer_closure) if consumer_closure else audit_stats
    return audit_stats, consumer_stats, summarize(mods, lsvm_closure), lsvm_closure


def fmt_int(n: int) -> str:
    return f"{n:,}"


def main() -> int:
    ap = argparse.ArgumentParser(
        description="Audit-surface reachable LOC report & dead-module detector for lean-svm."
    )
    ap.add_argument("--repo", default=".", help="lean-svm repository root (default: cwd)")
    ap.add_argument(
        "--consumer",
        action="append",
        default=[],
        help="External consumer Lean directory to include as live roots (repeatable, read-only)",
    )
    ap.add_argument(
        "--audit-dir",
        default="",
        help="Optional target program's Audit/ directory to measure alongside LeanSVM/Svm/*",
    )
    ap.add_argument(
        "--top",
        type=int,
        default=15,
        help="Show top N largest transitive modules per Svm layer (default: 15, 0 to skip)",
    )
    ap.add_argument(
        "--show-paths",
        action="store_true",
        help="Show shortest import chain from each Svm layer to each top transitive module",
    )
    ap.add_argument(
        "--check-dead",
        action="store_true",
        help="Exit non-zero if any unreachable LeanSVM/**/*.lean files exist",
    )
    ap.add_argument(
        "--json",
        action="store_true",
        help="Emit machine-readable JSON instead of text tables",
    )
    args = ap.parse_args()

    repo = Path(args.repo).resolve()
    mods = load_workspace_modules(repo)
    consumer_dirs = [Path(c).resolve() for c in args.consumer]

    layer_results: dict[str, dict] = {}
    closures: dict[str, set[str]] = {}
    for label, roots in DEFAULT_LAYERS:
        cl = reachable_closure(mods, roots, prefix="LeanSVM")
        closures[label] = cl
        layer_results[label] = summarize(mods, cl)

    combined_roots = ["LeanSVM.Svm.Spec", "LeanSVM.Svm.Decl", "LeanSVM.Svm.Chain"]
    cl_combined = reachable_closure(mods, combined_roots, prefix="LeanSVM")
    closures["Svm/{Spec,Decl,Chain}"] = cl_combined
    layer_results["Svm/{Spec,Decl,Chain}"] = summarize(mods, cl_combined)

    all_lsvm = {m for m in mods if m == "LeanSVM" or m.startswith("LeanSVM.")}
    layer_results["All LeanSVM/"] = summarize(mods, all_lsvm)

    dead_mods, ext_imports = find_dead_leansvm_modules(repo, mods, consumer_dirs)

    audit_info = None
    if args.audit_dir:
        adir = Path(args.audit_dir).resolve()
        if not adir.exists():
            print(f"ERROR: --audit-dir not found: {adir}", file=sys.stderr)
            return 2
        a_stats, c_stats, l_stats, l_cl = analyze_audit_dir(repo, mods, adir)
        audit_info = {
            "audit_dir": str(adir),
            "audit_files": a_stats,
            "consumer_closure": c_stats,
            "transitive_leansvm": l_stats,
            "transitive_modules": sorted(l_cl),
        }

    if args.json:
        payload = {
            "repo": str(repo),
            "layers": layer_results,
            "dead_modules": [
                {
                    "module": fm.mod,
                    "path": fm.rel_path,
                    "non_thm_loc": fm.non_thm_loc,
                    "code_loc": fm.code_loc,
                    "total_loc": fm.total_loc,
                }
                for fm in dead_mods
            ],
            "external_consumer_direct_imports": len(ext_imports),
            "audit_dir_report": audit_info,
        }
        print(json.dumps(payload, indent=2))
        return 1 if (args.check_dead and dead_mods) else 0

    print("=== LeanSVM Audit-Surface Reachable LOC Report ===")
    print(f"Repository: {repo}")
    if consumer_dirs:
        print(f"Consumers : {', '.join(str(c) for c in consumer_dirs)}")
    print()
    print(f"{'Layer':<24} {'Mods':>6} {'Non-Thm LOC':>13} {'Code LOC':>11} {'Total LOC':>11}")
    print("-" * 70)
    for label in [
        "Svm/Spec",
        "Svm/Decl",
        "Svm/Chain",
        "Svm/Checker",
        "Svm/{Spec,Decl,Chain}",
        "All LeanSVM/",
    ]:
        st = layer_results[label]
        print(
            f"{label:<24} {st['modules']:>6} "
            f"{fmt_int(st['non_thm_loc']):>13} "
            f"{fmt_int(st['code_loc']):>11} "
            f"{fmt_int(st['total_loc']):>11}"
        )

    if audit_info is not None:
        print()
        print(f"=== Target Audit Directory: {audit_info['audit_dir']} ===")
        af = audit_info["audit_files"]
        cf = audit_info["consumer_closure"]
        tl = audit_info["transitive_leansvm"]
        print(
            f"{'Audit/ files':<24} {af['modules']:>6} "
            f"{fmt_int(af['non_thm_loc']):>13} "
            f"{fmt_int(af['code_loc']):>11} "
            f"{fmt_int(af['total_loc']):>11}"
        )
        print(
            f"{'Consumer closure':<24} {cf['modules']:>6} "
            f"{fmt_int(cf['non_thm_loc']):>13} "
            f"{fmt_int(cf['code_loc']):>11} "
            f"{fmt_int(cf['total_loc']):>11}"
        )
        print(
            f"{'Transitive LeanSVM/':<24} {tl['modules']:>6} "
            f"{fmt_int(tl['non_thm_loc']):>13} "
            f"{fmt_int(tl['code_loc']):>11} "
            f"{fmt_int(tl['total_loc']):>11}"
        )

    if args.top > 0:
        layer_roots = dict(DEFAULT_LAYERS)
        for label in ("Svm/Spec", "Svm/Decl", "Svm/Chain"):
            cl = closures[label]
            ranked = sorted(
                (mods[m] for m in cl),
                key=lambda fm: (fm.total_loc, fm.non_thm_loc),
                reverse=True,
            )[: args.top]
            print()
            print(f"--- Top {min(args.top, len(ranked))} transitive modules in {label} (of {len(cl)}) ---")
            print(f"{'Module':<46} {'Non-Thm':>9} {'Code':>9} {'Total':>9}")
            for fm in ranked:
                print(
                    f"{fm.mod:<46} {fmt_int(fm.non_thm_loc):>9} "
                    f"{fmt_int(fm.code_loc):>9} {fmt_int(fm.total_loc):>9}"
                )
                if args.show_paths and fm.mod not in layer_roots[label]:
                    sp = shortest_import_path(mods, layer_roots[label], fm.mod)
                    if sp:
                        print(f"    via: {' -> '.join(sp)}")

    print()
    print(f"=== Unreachable (Dead) LeanSVM/**/*.lean Files: {len(dead_mods)} ===")
    if dead_mods:
        dead_total = sum(fm.total_loc for fm in dead_mods)
        dead_code = sum(fm.code_loc for fm in dead_mods)
        dead_non_thm = sum(fm.non_thm_loc for fm in dead_mods)
        print(
            f"Total dead LOC: {fmt_int(dead_non_thm)} non-thm / "
            f"{fmt_int(dead_code)} code / {fmt_int(dead_total)} total"
        )
        for fm in dead_mods:
            print(
                f"  {fm.rel_path:<52} "
                f"{fmt_int(fm.non_thm_loc):>7} / {fmt_int(fm.code_loc):>7} / {fmt_int(fm.total_loc):>7}"
            )
    else:
        print("  (none)")

    if args.check_dead and dead_mods:
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
