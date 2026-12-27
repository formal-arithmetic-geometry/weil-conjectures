import csv
O="pub/"
def an(f):
    F={};E={};K={}
    for l in open(f):
        p=l.rstrip("\n").split("\t")
        if p[0]=="F": i=int(p[1]); F[i]=(int(p[2]),p[4]=="1",p[5]); K.setdefault(int(p[2]),[]).append(i)
        elif p[0]=="E": E[int(p[1])]=int(p[2])
    C={"s":0,"l":0,"n":0}; nn=0; st=[(1,"s")]; nid=0
    ro=E[1]-sum(E[k] for k in K.get(1,[]))
    while st:
        i,c=st.pop()
        if "Preadditive.homGroup" in F[i][2] and i!=1:
            nn+=1
            c="n"
        elif c=="s" and F[i][1]: c="l"
        C[c]+=E[i]-sum(E[k] for k in K.get(i,[])); st+=[(k,c) for k in K.get(i,[])]
    return E[1],ro,C,nn,len(F)
w=csv.writer(open(O+"homgroup-single-cost.tsv","w"),delimiter="\t",lineterminator="\n")
w.writerow(["probe","result","inclusive_steps","root_call_own_steps","structure_steps","law_statement_steps_outside_nested_group","nested_functor_homGroup_steps","nested_homGroup_comparisons","recursive_comparisons","projection_cache_disabled"])
for t,b in (("pr","no"),("prblock","yes")):
    n=0
    for l in open(f"out/{t}.txt"):
        if not l.startswith("PROBE"): continue
        n+=1
        if n==1: continue
        p=l.rstrip("\n").split("\t"); a=an(f"out/{t}.trace.{n}")
        assert sum(a[2].values())==a[0]
        if b=="yes" and ("group." in p[1] or "aligned: " in p[1]): continue
        w.writerow([p[1],p[2],a[0],a[1],a[2]["s"],a[2]["l"],a[2]["n"],a[3],a[4],b])
