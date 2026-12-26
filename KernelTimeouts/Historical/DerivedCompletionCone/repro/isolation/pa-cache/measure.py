import os,re,subprocess
from concurrent.futures import ThreadPoolExecutor
H=os.path.expanduser("~"); R="../../simplified/"
W="./work/"; os.makedirs(W,exist_ok=True)
TAIL='''
open Lean Meta in
run_meta do
  let env ← getEnv
  let some (ConstantInfo.defnInfo d) := env.find? `canonicalSections | throwError "none"
  let ty ← inferType d.value
  let t0 ← IO.getNumHeartbeats
  let r := Lean.Kernel.isDefEq env {} ty d.type
  let ok := match r with | .ok b => toString b | .error _ => "err"
  let t1 ← IO.getNumHeartbeats
  logInfo m!"ROW {ok} HB={t1 - t0}"
'''
pa=open(R+"TargetsForwardAbbrev.lean").read(); no=open(R+"variants/NoPAAbbrev.lean").read()
def one(s,a,b): assert s.count(a)==1,a; return s.replace(a,b)
V={"PA":pa,"NoPA":no,"PAdef":open(R+"TargetsForwardDef.lean").read()}
V["NoPA_keyY"]=one(one(no,"instance instZM {Y : SH}","-- The same structure, written so that the term depends on Y.\ndef paFor (_ : SH) : RawPA := paEval\n\ninstance instZM {Y : SH}"),"  zero X := (paEval.homGroup X Y).zero","  zero X := ((paFor Y).homGroup X Y).zero")
q=one(pa,"class PA (Y : SH) where\n  homGroup : (X : SH) → G (Hom X Y)\n  stable : ∀ (W X : SH) (f : Hom W X), compose f (homGroup X).zero = (homGroup W).zero",
"class PA where\n  homGroup : (Y X : SH) → G (Hom X Y)\n  stable : ∀ (Y W X : SH) (f : Hom W X), compose f (homGroup Y X).zero = (homGroup Y W).zero")
q=one(q,"instance instPABuild {Y : SH} [StableZero (zerosOf paEval)] : PA Y where\n  homGroup X := paEval.homGroup X Y\n  stable W X :=","instance instPABuild [StableZero (zerosOf paEval)] : PA where\n  homGroup Y X := paEval.homGroup X Y\n  stable Y W X :=")
q=one(q,"instance instZM {Y : SH} [p : PA Y] : ZM Y where\n  zero X := (p.homGroup X).zero\n  precompose := p.stable","instance instZM {Y : SH} [p : PA] : ZM Y where\n  zero X := (p.homGroup Y X).zero\n  precompose := p.stable Y")
V["PA_noY"]=q
def go(a):
    v,n,bl,tr=a
    s=V[v]; s,k=re.subn(r"Sections Y \d+ :=\n  zeroSections Y \d+",f"Sections Y {n} :=\n  zeroSections Y {n}",s); assert k==1,v
    f=f"{W}{v}_{n}.lean"
    if not os.path.exists(f): open(f,"w").write(s.replace("import Init","import Lean",1)+TAIL)
    e=dict(os.environ,LEAN_NUM_THREADS="1",KV="-"); t=f"{W}{v}_{n}_{bl or 'none'}.trace"
    if tr: e["KTRACE"]=t
    if bl: e["KBLOCK"]=bl; e["KTRACE"]=t if tr else "/dev/null"
    p=subprocess.run([os.environ["LEAN"],f],env=e,capture_output=True,text=True)
    return a,re.findall(r"ROW.*|.*error.*",p.stdout+p.stderr)[:2]
J=[(v,n,"",False) for v in V for n in (1,2,3,16,17)]
J+=[(v,n,b,n<=3) for v in ("PA","NoPA","PA_noY") for n in (1,2,3,16,17) for b in ("ZeroDiagram.RawPA","ZeroDiagram.PA")]
with ThreadPoolExecutor(8) as ex:
    for a,r in ex.map(go,J): print(a[0],a[1],a[2] or "-",*r)
