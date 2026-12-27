import sys,collections
f=sys.argv[1]; F={};G=[];E={}
for l in open(f):
    p=l.rstrip("\n").split("\t")
    if p[0]=="F": F[int(p[1])]=(int(p[2]),int(p[3]),p[4]=="1",p[5],p[6])
    elif p[0]=="G": G.append(p)
    elif p[0]=="E": E[int(p[1])]=(int(p[2]),int(p[3]))
def lv(h): return "Sheaf" if h.startswith("CategoryTheory.Sheaf") else "Functor" if h.startswith("CategoryTheory.Functor") else "ModuleCat" if h.startswith("ModuleCat") else h
print("homGroup",len(G),collections.Counter(lv(g[2]) for g in G),"frames",len(F))
sh=[g for g in G if lv(g[2])=="Sheaf"]
print("first",[(g[1],E.get(int(g[1]))) for g in sh[:5]])
def path(i):
    r=[]
    while i in F: r.append(i); i=F[i][0]
    return r[::-1]
g=sh[int(sys.argv[2]) if len(sys.argv)>2 else 0]
for i in path(int(g[1])):
    a=F[i]; print(i,"pos",a[1],"[types of two proofs]" if a[2] else "",a[3],"" if a[3]==a[4] else "=?= "+a[4],E.get(i))
print(g)
