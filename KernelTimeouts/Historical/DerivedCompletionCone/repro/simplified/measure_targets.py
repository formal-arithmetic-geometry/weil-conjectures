"""Paired whole-file wall times. Usage: measure_targets.py [--repeats N] [--stem TargetsGraph] sizes...
Writes CSV to stdout. Runs the two versions alternately, each in a fresh process with one thread."""
import argparse,csv,os,re,statistics,subprocess,sys,tempfile,time
p=argparse.ArgumentParser(); p.add_argument("--repeats",type=int,default=5); p.add_argument("--stem",default="TargetsGraph"); p.add_argument("--lean",default=os.path.expanduser("~/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean")); p.add_argument("sizes",type=int,nargs="+"); a=p.parse_args()
w=csv.writer(sys.stdout); w.writerow(["n","status","abbrev_ms","def_ms","median_paired_difference_ms","abbrev_runs","def_runs"])
E={**os.environ,"LEAN_NUM_THREADS":"1"}
with tempfile.TemporaryDirectory() as d:
    for n in a.sizes:
        T={"Abbrev":[],"Def":[]}; status="ok"
        for v in T:
            s=open(a.stem+v+".lean").read(); m=re.search(r"def canonicalSections .*? (\d+) :=",s,re.S).group(1); open(f"{d}/{v}.lean","w").write(re.sub(rf"\b{m}\b",str(n),s))
        for _ in range(a.repeats):
            for v in T:
                t=time.perf_counter(); r=subprocess.run([a.lean,v+".lean"],cwd=d,env=E,text=True,capture_output=True); T[v].append(1000*(time.perf_counter()-t))
                if r.returncode: status=v+": "+(r.stdout+r.stderr)[:300].replace("\n"," ")
        M=statistics.median
        w.writerow([n,status,round(M(T["Abbrev"])),round(M(T["Def"])),round(M(x-y for x,y in zip(T["Abbrev"],T["Def"])))]+[" ".join(str(round(x)) for x in T[v]) for v in T]); sys.stdout.flush()
        if status!="ok": break
