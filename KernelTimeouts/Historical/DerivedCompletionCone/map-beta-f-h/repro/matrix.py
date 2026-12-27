import sys,collections,os,csv
from trace import *
O="out/"
rows=[]
for t in "m1a m1b m1c m1d dd p2 p34 info".split():
    if not os.path.exists(O+t+".txt"): continue
    for l in open(O+t+".txt"):
        if not l.startswith("RUN"): continue
        _,n,g,tag,ok=l.rstrip("\n").split("\t"); f=O+f"{t}.trace.{n}"
        F,G,E=load(f); sh=[i for i,x in G.items() if x[2].startswith("CategoryTheory.Sheaf")]
        c=collections.Counter()
        for i in sh:
            a=anc(F,i); q=[k for k in a if int(F[k][2]) in F and F[int(F[k][2])][5].startswith("Quot.lift/") and F[k][3]!="-1"]
            c[AN[int(F[q[0]][3])] if q else "-"]+=1
        hit=sum(G[i][-4]=="1" for i in sh)
        first=min(sh) if sh else None
        fs=" > ".join(F[k][5].split("/")[0].replace("CategoryTheory.","") for k in anc(F,first)[:4]) if first else ""
        rows.append(["skip d≫d=0: "+tag if t=="dd" else tag,ok,E.get(1,(None,))[0],(E.get(1,(0,))[0]-sum(E[i][0] for i in sh)),len(sh),c["β"],c["f"],c["h"],c["-"],len({G[i][-2] for i in sh}),len({G[i][-1] for i in sh}),hit,len(sh)-hit,fs,g])
for r in rows: print(r)
