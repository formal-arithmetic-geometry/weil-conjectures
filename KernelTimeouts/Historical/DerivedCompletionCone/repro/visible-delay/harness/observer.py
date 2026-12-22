import collections,csv,os,re,subprocess,sys
OBS=os.environ["OBS"]  # instrumented Step 1 kernel build
def resize(s,n):
    m=re.search(r"def canonicalSections[^0-9]*([0-9]+)",s).group(1)
    return re.sub(rf"\b{m}\b",str(n),s)
def run(src,n):
    s=resize(open(src).read(),n); open("obs_tmp.lean","w").write(s); fr="obs.zst"
    env={**os.environ,"LEAN_NUM_THREADS":"1","LEAN_SYSROOT":OBS,"LEAN_PATH":f".:{OBS}/lib/lean","LD_LIBRARY_PATH":f"{OBS}/lib/lean:{OBS}/lib","LEAN_DEFEQ_ANATOMY":"trace","DCC_NS_TARGET":"canonicalSections","DCC_HB_FRAME_PATH":fr}
    subprocess.run([OBS+"/bin/lean","obs_tmp.lean"],env=env,check=True,capture_output=True)
    p=subprocess.Popen(["zstd","-dcq",fr],stdout=subprocess.PIPE,text=True)
    c=collections.Counter(); e=set(); l=set(); r_=set(); z=set(); inc=collections.Counter()
    for r in csv.DictReader(p.stdout,delimiter="\t"):
        if r["operation"]!="defeq": continue
        c["all"]+=1; c["identical"]+=r["leftHash"]==r["rightHash"]; h=r["leftHead"].replace("ZeroDiagram.",""); i=int(r["inclusive"]); k=(r["leftHash"],r["rightHash"])
        if h!=r["rightHead"].replace("ZeroDiagram.",""): c["mixedheads"]+=1; continue
        if h=="RawPA.homGroup": c["group"]+=1; c["group_exp"]+=i>=1000; e.add(k); l.add(k[0]); r_.add(k[1]); inc[i]+=1
        if h=="ZM.zero": c["zero"]+=1; c["zero_early"]+=i<1000; z.add(k)
        if h in("middleObjects","Section","TwoStep.mk","DiagramFamily.mk"): c[h]+=1
    os.remove(fr); print(src,n,dict(c),"distinct group",len(e),"left",len(l),"right",len(r_),"distinct zero",len(z),"groupcost",dict(inc),flush=True)
for a in sys.argv[1:]:
    s,n=a.split(":"); run(s,int(n))
