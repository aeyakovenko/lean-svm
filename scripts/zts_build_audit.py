import json, pathlib, re, sys
from datetime import datetime

DUR_RE = re.compile(r"Duration:\s*(?:(\d+)m)?(?:(\d+)s)?")
TS_RE = re.compile(r"Created At:\s*([0-9T:\-Z]+)")
END_RE = re.compile(r"Completed At:\s*([0-9T:\-Z]+)")


def pts(s):
    try:
        return datetime.fromisoformat(s.replace("Z", "+00:00")).timestamp()
    except Exception:
        return None


HDR = (
    f"{'Worker':15s}| {'Wall':>5s} | {'Thk%':>5s} | {'Bld%':>5s} | {'Oth%':>5s} | "
    f"{'Turns':>5s} | {'AvgC':>5s} | {'MaxC':>5s} | {'TotTok':>7s} | {'Strk':>4s} | Flags"
)
print(HDR)
print("-" * len(HDR))
tot_thk = tot_bld = tot_oth = tot_wall = 0.0
tot_turns = tot_tok = 0

for arg in sys.argv[1:]:
    if "=" not in arg:
        continue
    name, cid = arg.split("=", 1)
    p = pathlib.Path(f"{pathlib.Path.home()}/.gemini/antigravity-cli/brain/{cid}/.system_generated/logs/transcript.jsonl")
    if not p.exists():
        print(f"{name:15s}| missing")
        continue
    bld = thk = oth = 0.0
    gt60 = strk = 0
    prev_end = None
    turns = fin = crd = out = maxc = 0
    for l in p.read_text().splitlines():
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
        if d.get("type") == "SYSTEM_MESSAGE" and dm and ("lake " in c or "Built " in c or "cargo " in c or "Build completed" in c):
            dur = int(dm.group(1) or 0) * 60 + int(dm.group(2) or 0)
            bld += dur
            if dur >= 60:
                gt60 += 1
                strk += 1
            else:
                strk = 0
        elif t1 and t2:
            dur = max(0.0, t2 - t1)
            if "lake " in c or "cargo " in c:
                bld += dur
                if dur >= 60:
                    gt60 += 1
                    strk += 1
                elif dur > 0:
                    strk = 0
            else:
                oth += dur
        if t2 and (not prev_end or t2 > prev_end):
            prev_end = t2

    wall = max(1.0, bld + thk + oth)
    wtok = fin + crd + out
    avgc = (fin + crd) / turns if turns else 0.0
    tot_thk += thk
    tot_bld += bld
    tot_oth += oth
    tot_wall += wall
    tot_turns += turns
    tot_tok += wtok
    bp = 100.0 * bld / wall
    flags = []
    if strk >= 3:
        flags.append("STREAK>=3")
    if bp > 35.0:
        flags.append("BLD%>35")
    if turns > 220 or maxc > 350_000 or wtok > 50_000_000:
        flags.append("HANDOFF_NOW")
    elif turns > 150 or avgc > 200_000 or wtok > 30_000_000:
        flags.append("QUAD_TOK")
    print(
        f"{name:15s}| {int(wall/60):4d}m | {100*thk/wall:4.1f}% | {bp:4.1f}% | {100*oth/wall:4.1f}% | "
        f"{turns:5d} | {int(avgc/1000):4d}K | {int(maxc/1000):4d}K | {wtok/1e6:6.1f}M | {strk:4d} | {','.join(flags)}"
    )

print("-" * len(HDR))
if tot_wall > 0:
    print(
        f"{'FLEET TOTAL':15s}| {int(tot_wall/60):4d}m | {100*tot_thk/tot_wall:4.1f}% | "
        f"{100*tot_bld/tot_wall:4.1f}% | {100*tot_oth/tot_wall:4.1f}% | "
        f"{tot_turns:5d} | {'-':>5s} | {'-':>5s} | {tot_tok/1e6:6.1f}M |"
    )
