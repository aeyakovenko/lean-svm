# python3 gen.py FULL|A|B|C outdir
import sys,re
v,out=sys.argv[1],sys.argv[2]
copyin=[f"  storeU64 inp {8*k} (← loadU64 d {8*(1+k)})" for k in range(19)]
copyin+=[f"  storeU64 inp {8*(40+k)} (← loadU64 d {8*(20+k)})" for k in range(10)]
for k in range(7):
    copyin+=[f"  storeU64 inp {8*(20+k)} (← loadU64 rt {48+8*k})",f"  storeU64 inp {8*(30+k)} (← loadU64 rm {48+8*k})"]
back=[f"  storeU64 d {8*(1+m)} (← loadU64 out {8*o})" for o,m in
    [(0,1),(1,2),(2,4),(3,5),(4,10),(5,11),(6,12),(7,13),(8,14),(9,15),(10,16),(11,17),(12,18)]]
for k in range(7):
    back+=[f"  storeU64 rt {48+8*k} (← loadU64 out {8*(20+k)})",f"  storeU64 rm {48+8*k} (← loadU64 out {8*(30+k)})"]
tally=[f"  storeU64 run {192+8*j} (← checkedAdd64 (← loadU64 run {192+8*j}) (← loadU64 out {8*o}))"
    for j,o in enumerate([50,51,52,53,58,54,55,56,57,59,60,61])]
calc=open('calcdefs.lean').read()
rest=open('rest.lean').read().replace('--COPYIN','\n'.join(copyin)).replace('--BACK','\n'.join(back)).replace('--TALLY','\n'.join(tally))
if v=='A':
    a=rest.index("  topUp := some topUp"); b=rest.index("def core :")
    rest=rest[:a]+"""  check s _ _ _ _ := Scalar.pure ⟨s.fT, s.fM⟩
  takerHead c := .put 0 c.capT .nil
  makerHead c := .put 0 c.capM .nil

"""+rest[b:]
    a=rest.index("@[noinline] def topOne"); b=rest.index("@[noinline] def callQuoter")
    rest=rest[:a]+"def topLoop (_acc _firstT _firstM _run _i : UInt64) : SolanaM Unit := pure ()\n\n"+rest[b:]
if v=='B':
    body="".join(f"  p o {n} (← w i {n%50})\n" for n in list(range(13))+list(range(20,27))+list(range(30,37))+list(range(50,60)))
    calc="""@[inline] def w (i : Ptr) (n : UInt64) : SolanaM UInt64 := loadU64 i (n * 8)
@[inline] def p (o : Ptr) (n v : UInt64) : SolanaM Unit := storeU64 o (n * 8) v
@[inline, dsl_unroll] def body (i o : Ptr) : SolanaM Unit := do
"""+body+"@[noinline] def calcF (i o : Ptr) : SolanaM Unit := unroll_entry_flat [body] (body i o)\n"
if v=='C':
    for loop,one in [('askLoop','askOne'),('stepLoop','stepOne'),('topLoop','topOne')]:
        a=rest.index(f"def {loop} "); b=rest.index("decreasing_by exact PassedWalk.up h",a)+len("decreasing_by exact PassedWalk.up h\n")
        rest=rest[:a]+f"def {loop} (acc firstT firstM run i : UInt64) : SolanaM Unit := {one} acc firstT firstM run i\n"+rest[b:]
if v in ('B1','B2'):
    calc_body="".join(f"  p o {n} (← w i {n%50})\n" for n in list(range(13))+list(range(20,27))+list(range(30,37))+list(range(50,60)))
    calc="""@[inline] def w (i : Ptr) (n : UInt64) : SolanaM UInt64 := loadU64 i (n * 8)
@[inline] def p (o : Ptr) (n v : UInt64) : SolanaM Unit := storeU64 o (n * 8) v
@[inline, dsl_unroll] def body (i o : Ptr) : SolanaM Unit := do
"""+calc_body+"@[noinline] def calcF (i o : Ptr) : SolanaM Unit := unroll_entry_flat [body] (body i o)\n"
if v=='B1':   # no top up loop
    rest=rest.replace("  topUp := some topUp\n","")
    a=rest.index("@[noinline] def topOne"); b=rest.index("@[noinline] def callQuoter")
    rest=rest[:a]+"def topLoop (_acc _firstT _firstM _run _i : UInt64) : SolanaM Unit := pure ()\n\n"+rest[b:]
if v=='B2':   # top up loop, no sums and no check
    a=rest.index("  takerSums :="); b=rest.index("def core :")
    rest=rest[:a]+"""  check s _ _ _ _ := Scalar.pure ⟨s.fT, s.fM⟩
  takerHead c := .put 0 c.capT .nil
  makerHead c := .put 0 c.capM .nil

"""+rest[b:]
open(out+'/CoreSpike.lean','w').write(open('head.lean').read()+calc+rest)
