"""Stock measurements: three fresh compiles and three fresh probes per file; medians."""
import csv,os,re,statistics as S,subprocess,time
E={**os.environ,"LEAN_NUM_THREADS":"1"}; L=[os.path.expanduser("~/.elan/bin/elan"),"run","leanprover/lean4:v4.33.1","lean"]
def lean(*a,path="."):
    p=subprocess.run(["timeout","3600",*L,*a],env={**E,"LEAN_PATH":path},text=True,capture_output=True); assert p.returncode==0,p.stdout+p.stderr; return p.stdout
for f in ("TargetsRich","TargetsFour","IndexedRich","IndexedFour"): lean("-o",f+".olean",f+".lean")
rows=[]
for b in ("Rich","Four"):
  for n in (1,2,4,8,16):
    r={"base":b,"n":n}
    for v in ("Slow","Fast"):
        m=f"N{b}{v}{n}"; t=[]
        for _ in range(3):
            a=time.time(); lean("-o",f"calibration/{m}.olean",f"calibration/{m}.lean"); t.append(1000*(time.time()-a))
        r[v+"_file_ms"]=round(S.median(t))
        o=[lean(f"harness/Probe{m}.lean",path=".:calibration") for _ in range(3)]
        for lab in ("H","aligned"):
            x=[tuple(map(int,re.search(rf" {lab} structural=\w+ HB=(\d+) ns=(\d+)",q).groups())) for q in o]
            r[f"{v}_{lab}_HB"]=S.median([i[0] for i in x]); r[f"{v}_{lab}_ns"]=S.median([i[1] for i in x])
    rows.append(r); print(r,flush=True)
with open("targets.csv","w") as f: w=csv.DictWriter(f,rows[0].keys()); w.writeheader(); w.writerows(rows)
