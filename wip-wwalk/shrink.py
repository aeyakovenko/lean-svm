# python3 shrink.py opts outdir : variant C with dummy fill, minus the named pieces (notop,nocheck,nostep,noask,nosettle)
import sys,subprocess
opts,out=sys.argv[1].split(','),sys.argv[2]
subprocess.run(['python3','gen.py','C',out],check=True)
s=open(out+'/CoreSpike.lean').read()
if 'dummy' in opts or True:
    body="".join(f"  p o {n} (← w i {n%50})\n" for n in list(range(13))+list(range(20,27))+list(range(30,37))+list(range(50,60)))
    a=s.index("@[inline] def w (i : Ptr)"); b=s.index("/-! ### The instance -/")
    s=s[:a]+"""@[inline] def w (i : Ptr) (n : UInt64) : SolanaM UInt64 := loadU64 i (n * 8)
@[inline] def p (o : Ptr) (n v : UInt64) : SolanaM Unit := storeU64 o (n * 8) v
@[inline, dsl_unroll] def body (i o : Ptr) : SolanaM Unit := do
"""+body+"@[noinline] def calcF (i o : Ptr) : SolanaM Unit := unroll_entry_flat [body] (body i o)\n\n"+s[b:]
def pure_loop(n):
    global s
    a=s.index(f"def {n} "); b=s.index("\n",s.index(":= ",a))+1
    s=s[:a]+f"def {n} (_acc _firstT _firstM _run _i : UInt64) : SolanaM Unit := pure ()\n"+s[b:]
if 'notop' in opts: s=s.replace("  topUp := some topUp\n",""); pure_loop('topLoop')
if 'nostep' in opts: pure_loop('stepLoop')
if 'noask' in opts: pure_loop('askLoop')
if 'nosettle' in opts:
    a=s.index("  settle s a _ := do"); b=s.index("  takerSums :=") if "  takerSums :=" in s else a
    b=s.index("\n    return ⟨s.dT, t,",a); b=s.index("\n",b+1)+1
    s=s[:a]+s[b:]
if 'nocheck' in opts:
    a=s.index("  takerSums :="); b=s.index("def core :")
    s=s[:a]+"""  check s _ _ _ _ := Scalar.pure ⟨s.fT, s.fM⟩
  takerHead c := .put 0 c.capT .nil
  makerHead c := .put 0 c.capM .nil

"""+s[b:]
def chk(sums, body):
    global s
    a=s.index("  takerSums :="); b=s.index("  takerHead c :=")
    s=s[:a]+sums+body+s[b:]
S3="  takerSums := [96, 80, 88]\n  makerSums := [96, 80, 88]\n"
plain="  check s _ _ _ _ := Scalar.pure ⟨s.fT, s.fM⟩\n"
req="  check s _ _ _ _ := do\n    Scalar.require (s.aT == 0) Err.insufficientFunds\n    return ⟨s.fT, s.fM⟩\n"
if 'k_sums' in opts: chk(S3,plain)
if 'k_req' in opts: chk("",req)
if 'k_match' in opts: chk(S3,"""  check s _ _ t m :=
    match t, m with
    | [lockT, _, _], [lockM, _, _] => Scalar.pure ⟨s.fT + lockT, s.fM + lockM⟩
    | _, _ => Scalar.pure ⟨0, 0⟩
""")
def m(body): chk(S3,"  check s _ _ t m :=\n    match t, m with\n    | [lockT, mmT, imT], [lockM, mmM, imM] => "+body+"\n    | _, _ => Scalar.pure ⟨0, 0⟩\n")
if 'm_one' in opts: m("do\n      Scalar.require (imT ≤ s.fT + lockT) Err.insufficientFunds\n      return ⟨s.fT, mmT + lockM + mmM + imM⟩")
if 'm_two' in opts: m("do\n      Scalar.require (imT ≤ s.fT + lockT) Err.insufficientFunds\n      Scalar.require (imM ≤ s.fM + lockM) Err.insufficientFunds\n      return ⟨s.fT, mmT + mmM⟩")
if 'm_bool' in opts: m("do\n      let free := lockT == mmT && lockM == mmM\n      Scalar.require (s.aT == 0 || free) Err.insufficientFunds\n      return ⟨s.fT + imT, s.fM + imM⟩")
if 'm_two_b' in opts: m("do\n      Scalar.require (imT ≤ lockT) Err.insufficientFunds\n      Scalar.require (imM ≤ lockM) Err.insufficientFunds\n      return ⟨s.fT + mmT, s.fM + mmM⟩")
def q(c): m("do\n      Scalar.require ("+c+") Err.insufficientFunds\n      return ⟨s.fT + imT, s.fM + imM⟩")
if 'q_or' in opts: q("s.aT == 0 || lockT == mmT")
if 'q_and' in opts: q("lockT == mmT && lockM == mmM")
if 'q_bit' in opts: q("s.aT == 0 || ((lockT ^^^ mmT) ||| (lockM ^^^ mmM)) == 0")
if 'k_onesum' in opts: chk("  takerSums := [96]\n",plain)
open(out+'/CoreSpike.lean','w').write(s)
