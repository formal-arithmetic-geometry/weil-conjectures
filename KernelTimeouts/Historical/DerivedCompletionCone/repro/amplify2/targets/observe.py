"""Observer counts (instrumented kernel, separate from stock HB). OBS points to the Step 1 observer build."""
import collections,csv,os,subprocess
OBS=os.environ["OBS"]; rows=[]
def run(src,decl,path):
    fr="frames.zst"; env={**os.environ,"LEAN_NUM_THREADS":"1","LEAN_SYSROOT":OBS,"LEAN_PATH":f"{path}:{OBS}/lib/lean","LD_LIBRARY_PATH":f"{OBS}/lib/lean:{OBS}/lib","LEAN_DEFEQ_ANATOMY":"trace","DCC_NS_TARGET":"ZeroDiagram."+decl,"DCC_HB_FRAME_PATH":fr}
    subprocess.run([OBS+"/bin/lean",src],env=env,check=True,capture_output=True)
    q=subprocess.run(["zstd","-dcq",fr],capture_output=True,text=True).stdout; os.remove(fr)
    R=[r for r in csv.DictReader(q.splitlines(),delimiter="\t") if r["operation"]=="defeq"]
    h=[r for r in R if r["leftHead"]==r["rightHead"]=="ZeroDiagram.RawPA.homGroup"]
    z=[r for r in R if r["leftHead"]==r["rightHead"]=="ZeroDiagram.ZM.zero"]
    e=[r for r in h if int(r["inclusive"])>=1000]
    return {"group_pairs":len(h),"expensive":len(e),"distinct_expensive":len({(r["leftHash"],r["rightHash"]) for r in e}),"expensive_observer_hb":";".join(sorted({r["inclusive"] for r in e})),"zero_pairs":len(z),"zero_pairs_closed_early":sum(int(r["inclusive"])<1000 for r in z),"structurally_equal_pairs":sum(r["leftHash"]==r["rightHash"] for r in R),"all_pairs":len(R)}
for b in ("Rich","Four"):
    for n in (1,2,4,8,16):
        rows.append({"file":f"N{b}Slow{n}",**run(f"calibration/N{b}Slow{n}.lean","exampleSlow",".")}); print(rows[-1],flush=True)
    for n in (1,2,4,8):
        rows.append({"file":f"Indexed{b} zeroSlow{n}",**run(f"Indexed{b}.lean",f"zeroSlow{n}",".")}); print(rows[-1],flush=True)
with open("observer.csv","w") as f: w=csv.DictWriter(f,rows[0].keys()); w.writeheader(); w.writerows(rows)
