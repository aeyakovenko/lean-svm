# python3 gen.py FULL|C outdir : head.lean + rest.lean with the copy lines generated
import sys
v,out=sys.argv[1],sys.argv[2]
def seq(pairs, src, dst='inp'):
    return [f"  storeU64 {dst} {8*w} (← loadU64 {src} {off})" for w,off in pairs]
# market -> calculation words
mkt=[(0,304),(1,320),(2,336),(3,312),(4,328),(5,344),(10,360),(11,368),(12,376),(13,384),(16,352),(17,400),(18,296),
     (40,280),(41,208),(42,216),(43,256),(44,0),(46,232),(47,248),(48,240),(50,288),(51,264)]
rec=[0,48,56,64,72,80,88]
copyin=seq(mkt,'d')+seq([(20+k,o) for k,o in enumerate(rec)],'rt')+seq([(30+k,o) for k,o in enumerate(rec)],'rm')
# calculation words -> accounts
back=[f"  storeU64 d {off} (← loadU64 out {8*w})" for w,off in enumerate([320,336,328,344,360,368,376,384,352,400,296])]
for k,off in enumerate(rec):
    back+=[f"  storeU64 rt {off} (← loadU64 out {8*(20+k)})",f"  storeU64 rm {off} (← loadU64 out {8*(30+k)})"]
tally=[f"  storeU64 run {192+8*j} (← checkedAdd64 (← loadU64 run {192+8*j}) (← loadU64 out {8*(40+j)}))"
    for j in range(12) if j!=4 and j!=9]
tally+=[f"  storeU64 run {192+8*j} (← checkedAdd64 (← loadU64 run {192+8*j}) (← loadU64 out {8*(40+j)}))" for j in [4,9]]
ask=[(0,8),(1,320),(2,336),(3,304),(4,328),(5,344),(6,312),(7,360),(8,368),(9,376),(10,384),(11,280),(12,208),(13,216),
     (14,256),(15,0),(16,288),(17,264),(18,232)]
# market: id 8, long (k 304, contracts 320, units 336), short (312, 328, 344)
ask=[(0,8),(1,304),(2,320),(3,336),(4,312),(5,328),(6,344),(7,360),(8,368),(9,376),(10,384),(11,280),(12,208),(13,216),
     (14,256),(15,0),(16,288),(17,264)]
askcopy=[f"  storeU64 buf {8*w} (← loadU64 data {off})" for w,off in ask]
askcopy+=[f"  storeU64 buf {8*(20+k)} (← loadU64 pt {o})" for k,o in enumerate(rec)]
askcopy+=[f"  storeU64 buf {8*(27+k)} (← loadU64 pm {o})" for k,o in enumerate(rec)]
rest=open('rest.lean').read()
rest=(rest.replace('--COPYIN','\n'.join(copyin)).replace('--BACK','\n'.join(back)).replace('--TALLY','\n'.join(tally))
      .replace('--ASKCOPY','\n'.join(askcopy)))
if v=='M':   # main alone: empty loops
    a=rest.index("def askLoop "); b=rest.index("@[noinline] def callQuoter")
    rest=rest[:a]+''.join(f"@[noinline] def {l} (_acc _firstT _firstM _run _i : UInt64) : SolanaM Unit := pure ()\n" for l in ['askLoop','stepLoop','topLoop'])+"\n"+rest[b:]
if v=='C':
    for loop,one in [('askLoop','askOne'),('stepLoop','stepOne'),('topLoop','topOne')]:
        a=rest.index(f"def {loop} "); b=rest.index("decreasing_by exact PassedWalk.up h",a)+len("decreasing_by exact PassedWalk.up h\n")
        rest=rest[:a]+f"def {loop} (acc firstT firstM run i : UInt64) : SolanaM Unit := {one} acc firstT firstM run i\n"+rest[b:]
open(out+'/CoreSpike.lean','w').write(open('head.lean').read()+rest)
