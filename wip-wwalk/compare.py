# python3 compare.py cargo.log out.lean : a Lean file that checks the stored words against the Lean calculation
import sys
log, out = sys.argv[1], sys.argv[2]
ins, outs, caps = {}, {}, {}
for l in open(log):
    f = l.split()
    if not f: continue
    if f[0] == 'IN': ins[(int(f[1]), int(f[2]))] = [int(x) for x in f[3:]]
    if f[0] == 'OUT': outs[(int(f[1]), int(f[2]))] = [int(x) for x in f[3:]]
    if f[0] == 'CAP': caps[int(f[1])] = (int(f[2]), int(f[3]))
def L(xs): return "[" + ", ".join(map(str, xs)) + "]"
cases = []
for (k, i), v in sorted(ins.items()):
    mark, qty, w, a, b = v[0], v[1], v[2:32], v[32:39], v[39:46]
    cases.append(f"({k}, {L(w)}, {L(a)}, {L(b)}, {qty}, {mark + mark // 200}, {L(outs[(k, i)])})")
open(out, 'w').write("""import Percolator.Core.Impl.TradeFill
open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslArith Percolator Percolator.Core.Impl

def pos (l : List UInt64) : TradeFill.Position := ⟨l[0]!, l[1]!, l[2]!, l[3]!, l[4]!, l[5]!, l[6]!⟩
def words (x : TradeFill.Position) : List UInt64 := [x.long, x.short, x.entryK, x.unpaid, x.mm, x.im, x.lock]

/-- The stored words the calculation expects, and what each side gets back into its capital. -/
def expected (w a b : List UInt64) (qty price : UInt64) : Option (List UInt64 × UInt64 × UInt64) :=
  let t : TradeStep.Terms :=
    { mark := w[20]!, imBps := w[21]!, mmBps := w[22]!, minMargin := w[23]!, lendBps := w[24]!, active := w[25]! == 1
      feeBps := w[26]!, maxContracts := w[27]!, maxMoveBps := w[28]!, premium := w[29]! == 1 }
  let book : TradeFill.Book := ⟨⟨w[1]!, w[2]!, w[3]!⟩, ⟨w[4]!, w[5]!, w[6]!⟩,
    ⟨w[11]!, w[12]!, w[13]!, w[14]!, w[15]!, w[16]!⟩, w[17]!, w[18]!, w[19]!⟩
  match (TradeFill.fill t ⟨4, qty, price⟩ book (pos a) (pos b)).eval with
  | .error _ => none
  | .ok (m, (x, n), (y, k)) =>
    let market := [w[0]!, w[1]!, m.long.contracts, m.long.units, w[4]!, m.short.contracts, m.short.units,
      w[7]!, w[8]!, w[9]!, w[10]!, m.pool.cash, m.pool.insurance, m.pool.owed, m.pool.lent, m.pool.lentEver,
      m.pool.repaidEver, m.openLegs, m.fees, m.premium] ++ w.drop 20
    -- the top-up fills the lock to the maintenance margin (there is free capital)
    let gain (n : TradeFill.Tally) (p : TradeFill.Position) := n.freed + n.gets - n.debt - n.pays - (p.mm - p.lock)
    some (market ++ words { x with lock := x.mm } ++ words { y with lock := y.mm }, gain n x, gain k y)

def cases : List (Nat × List UInt64 × List UInt64 × List UInt64 × UInt64 × UInt64 × List UInt64) := [
""" + ",\n".join("  " + c for c in cases) + f"""]

def caps : List (Nat × UInt64 × UInt64) := {L(f"({k}, {t}, {m})" for k, (t, m) in sorted(caps.items()))}

def check : List String :=
  (cases.filterMap fun (k, w, a, b, qty, price, stored) =>
    match expected w a b qty price with
    | some (e, _, _) => if e == stored then none else some s!"k={{k}} market {{w[0]!}}: {{e}} stored {{stored}}"
    | none => some s!"k={{k}} market {{w[0]!}}: the calculation fails") ++
  (caps.filterMap fun (k, t, m) =>
    let sums := (cases.filter (·.1 == k)).foldl (fun (x, y) (_, w, a, b, qty, price, _) =>
      match expected w a b qty price with
      | some (_, g, h) => (x + g, y + h)
      | none => (x, y)) ((1000000000 : UInt64), (1000000000 : UInt64))
    if sums == (t, m) then none else some s!"k={{k}} capital: {{sums}} stored {{(t, m)}}")

#eval (cases.length, check)
""")
