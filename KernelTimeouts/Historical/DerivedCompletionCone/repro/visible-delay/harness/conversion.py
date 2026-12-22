"""Stock cost of the final conversion. Usage: conversion.py SlowSource.lean FastSource.lean compile_repeats sizes..."""
import os,re,statistics as S,subprocess,sys,time,shutil,json
E={**os.environ,"LEAN_NUM_THREADS":"1"}; L=[os.path.expanduser("~/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean")]
PROBE='''import Lean
import %s
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let some (.defnInfo info) := env.find? `canonicalSections | throwError "missing"
  let .ok inferred := Kernel.check env .empty info.value | throwError "check"
  let auxs := inferred.getUsedConstants.filter fun n => (n.toString.splitOn "_proof_").length > 1
  let own := auxs.filter fun n => (`canonicalSections).isPrefixOf n
  let aligned := inferred.replace fun t => match t with
    | .const n _ => if own.contains n then (env.find? n).get!.value? (allowOpaque := true) else none
    | _ => none
  for label in #["throwaway", "H", "aligned"] do
    let e := if label == "aligned" then aligned else inferred
    let t0 ← liftIO IO.getNumHeartbeats
    let n0 ← liftIO IO.monoNanosNow
    let r : Bool := match Kernel.isDefEq env .empty e info.type with | .ok b => b | .error _ => false
    let n1 ← liftIO IO.monoNanosNow
    let t1 ← liftIO IO.getNumHeartbeats
    unless r do logError "not defeq"
    logInfo m!"{label} structural={e == info.type} HB={t1-t0} ns={n1-n0} aux={own}"
'''
def resize(s,n):
    m=re.search(r"def canonicalSections[^0-9]*([0-9]+)",s).group(1)
    return re.sub(rf"\b{m}\b",str(n),s)
def lean(d,*a):
    t=time.time(); p=subprocess.run([*L,*a],cwd=d,env={**E,"LEAN_PATH":"."},text=True,capture_output=True); return p.returncode,p.stdout+p.stderr,1000*(time.time()-t)
def one(src,n,reps,d,tag):
    s=open(src).read(); s=resize(s,n); m=f"M{tag}{n}"; open(f"{d}/{m}.lean","w").write(s); T=[]
    for _ in range(reps):
        rc,o,t=lean(d,"-o",m+".olean",m+".lean")
        if rc: return {"n":n,"v":tag,"fail":o[:600]}
        T.append(t)
    open(f"{d}/P{m}.lean","w").write(PROBE%m); X=[]
    for _ in range(3):
        rc,q,_=lean(d,f"P{m}.lean")
        if rc: return {"n":n,"v":tag,"probefail":q[:600]}
        X.append({k:(int(h),int(ns)) for k,h,ns in re.findall(r"(H|aligned) structural=\w+ HB=(\d+) ns=(\d+)",q)})
    return {"n":n,"v":tag,"H":S.median(x["H"][0] for x in X),"ms":round(S.median(x["H"][1] for x in X)/1e6,2),"al":S.median(x["aligned"][0] for x in X),"file_ms":round(S.median(T)),"files":[round(t) for t in T],"ax":re.findall(r"axioms: (\[.*?\])",o),"aux":re.findall(r"aux=(#?\[.*?\])",q)[:1],"warn":len(re.findall("warning",o))}
if __name__=="__main__":
    a,b,reps=sys.argv[1],sys.argv[2],int(sys.argv[3]); d="w_"+os.path.basename(a)[:-5]; os.makedirs(d,exist_ok=True)
    for n in map(int,sys.argv[4:]):
        for src,tag in ((a,"Slow"),(b,"Fast")): print(json.dumps(one(src,n,reps,d,tag)),flush=True)
