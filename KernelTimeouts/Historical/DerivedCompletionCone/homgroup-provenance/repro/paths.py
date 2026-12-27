import sys,collections
exec(open("parse.py").read().split("print(\"homGroup\"")[0].replace("sys.argv[1]","'out/full.trace.1'"))
def path(i):
    r=[]
    while i in F: r.append(i); i=F[i][0]
    return r[::-1]
sh=[g for g in G if lv(g[2])=="Sheaf"]
print(len(G),collections.Counter(lv(g[2]) for g in G),len(F),"root",E.get(1))
def show(i,full=True):
    for k in path(i):
        a=F[k]; print(k,f"[{a[1]}]","<types>" if a[2] else "",a[3].replace("CategoryTheory.",""),"" if a[3]==a[4] else "=?= "+a[4].replace("CategoryTheory.",""),E.get(k,("?",))[0])
show(1766769)
# classify by first Quot.lift, position of its child
c=collections.Counter(); st=collections.Counter(); lifts=collections.defaultdict(lambda:[0,0,None])
for g in sh:
    i=int(g[1]); p=path(i); L=[k for k in p if F[k][3].startswith("Quot.lift/")]
    if not L: key=("no lift",)
    else:
        q=[]
        for l in L:
            ch=p[p.index(l)+1]; q.append((F[ch][1]))
        key=("lift",len(L),tuple(q))
        for l in L[:1]: lifts[l][0]+=1; lifts[l][1]+=E[i][0]; lifts[l][2]=(F[l],E[l][0])
    c[key]+=1; st[key]+=E[i][0]
for k in c: print(k,c[k],st[k])
print(len(lifts))
for l,v in sorted(lifts.items()): print(l,v)
print("cached flags",collections.Counter((g[-2],g[-1]) for g in sh)); print("operand flags",collections.Counter(tuple(x.split(",",2)[2] for x in g[4:9]) for g in sh))
