#!/usr/bin/env python3
"""
Track Flash (v1/v2) vs Historical Neon worker performance from local conversation transcripts.
Usage: python3 /tmp/flash_vs_neon_tracker.py LABEL:MODEL:HARNESS:TIER:CID [...]
"""
import json, pathlib, re, sys
from datetime import datetime

TS_RE = re.compile(r"Created At:\s*([0-9T:\-Z]+)")
END_RE = re.compile(r"Completed At:\s*([0-9T:\-Z]+)")
DUR_RE = re.compile(r"Duration:\s*(?:(\d+)m)?(?:(\d+)s)?")

def pts(s):
    try:
        return datetime.fromisoformat(s.replace("Z", "+00:00")).timestamp()
    except Exception:
        return None

def analyze(cid):
    p = pathlib.Path(f"{pathlib.Path.home()}/.gemini/antigravity-cli/brain/{cid}/.system_generated/logs/transcript.jsonl")
    if not p.exists():
        return None
    turns = fin = crd = out = maxc = 0
    bld = thk = oth = 0.0
    prev_end = None
    for l in p.read_text(errors="replace").splitlines():
        try:
            d = json.loads(l)
        except Exception:
            continue
        i = d.get("input_tokens") or 0
        cr = d.get("cache_read_tokens") or 0
        o = d.get("output_tokens") or 0
        if i or cr or o:
            turns += 1
            fin += i
            crd += cr
            out += o
            if i + cr > maxc:
                maxc = i + cr
        c = str(d.get("content", ""))
        m1 = TS_RE.search(c)
        m2 = END_RE.search(c)
        t1 = pts(m1.group(1)) if m1 else pts(d.get("timestamp", ""))
        t2 = pts(m2.group(1)) if m2 else t1
        if t1 and prev_end and t1 > prev_end:
            g = t1 - prev_end
            if g < 900:
                thk += g
        dm = DUR_RE.search(c)
        if d.get("type") == "SYSTEM_MESSAGE" and dm and ("lake " in c or "flash_harness" in c or "Built " in c or "cargo " in c):
            bld += int(dm.group(1) or 0) * 60 + int(dm.group(2) or 0)
        elif t1 and t2:
            dur = max(0.0, t2 - t1)
            if "lake " in c or "flash_harness" in c or "cargo " in c:
                bld += dur
            else:
                oth += dur
        if t2 and (not prev_end or t2 > prev_end):
            prev_end = t2
    wall = max(1.0, bld + thk + oth)
    avgc = (fin + crd) / turns if turns else 0.0
    return {
        "wall_m": wall / 60.0, "turns": turns,
        "avg_k": avgc / 1000.0, "max_k": maxc / 1000.0,
        "tot_m": (fin + crd + out) / 1e6,
        "new_m": (fin + out) / 1e6,
        "bld_pct": 100.0 * bld / wall,
    }

HDR = f"{'Task':18s}| {'Model':5s}| {'Harn':4s}| {'Tier':9s}| {'Wall':>5s}| {'Trns':>4s}| {'AvgC':>5s}| {'MaxC':>5s}| {'TotTok':>6s}| {'Bld%':>5s}"
print(HDR)
print("-" * len(HDR))
for spec in sys.argv[1:]:
    label, model, harn, tier, cid = spec.split(":", 4)
    st = analyze(cid)
    if not st:
        print(f"{label:18s}| {model:5s}| {harn:4s}| {tier:9s}| missing")
        continue
    print(f"{label:18s}| {model:5s}| {harn:4s}| {tier:9s}| {st['wall_m']:4.1f}m| {st['turns']:4d}| "
          f"{st['avg_k']:4.0f}K| {st['max_k']:4.0f}K| {st['tot_m']:5.2f}M| {st['bld_pct']:4.1f}%")
