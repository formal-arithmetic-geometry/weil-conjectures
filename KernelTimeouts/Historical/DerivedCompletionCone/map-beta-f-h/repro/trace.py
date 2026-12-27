import sys,collections
def load(f):
    F={};G={};E={}
    for l in open(f):
        p=l.rstrip("\n").split("\t")
        if p[0]=="F": F[int(p[1])]=p
        elif p[0]=="G": G[int(p[1])]=p
        elif p[0]=="E" and len(p)>3: E[int(p[1])]=(int(p[2]),int(p[3]))
    return F,G,E
def anc(F,i):
    r=[]
    while i in F: r.append(i); i=int(F[i][2])
    return r[::-1]
AN="α r β f h q".split()
if __name__=="__main__":
    F,G,E=load("out/m1.trace.1")
    sh={i for i,g in G.items() if g[2].startswith("CategoryTheory.Sheaf")}
    A={i:anc(F,i) for i in sh}
    L=[i for i in F if F[i][5].startswith("Quot.lift/")]
    print(len(sh),L)
    for l in L:
        for c in sorted(i for i in F if int(F[i][2])==l):
            hg=sorted(i for i in sh if c in A[i]); p=F[c]
            fst=hg[0] if hg else None
            print(l,c,"pos",p[3],AN[int(p[3])],p[5][:40],"eq",p[9],"leaf",p[10],"steps",E[c],"hg",len(hg),"first",fst,"before first",(int(F[fst][11])-int(p[11])) if fst else None,"in hg",sum(E[i][0] for i in hg),"norm",len({G[i][-2] for i in hg}),"recv",len({(G[i][6].split(",")[0]) for i in hg}))
    m=[i for i in sh if any(F[k][3]=="5" and k==589656 for k in A[i])]
    print("M1",len(m),"norm distinct",len({G[i][-2] for i in m}),"all",len(sh),len({G[i][-2] for i in sh}),"recv",len({G[i][-1] for i in sh}))
    byp=collections.defaultdict(set)
    for i in m:
        c=[k for k in A[i] if k in F and int(F[k][2]) in L]; byp[AN[int(F[c[0]][3])] if c else "none"].add(G[i][-2])
    ks=list(byp)
    for a in ks: print(a,len(byp[a]),{b:len(byp[a]&byp[b]) for b in ks if b!=a})
