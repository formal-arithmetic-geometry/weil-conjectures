import collections,os,re
O="out/"
S=lambda h:h.replace("CategoryTheory.","")
LAW={"Function.Injective.addSemigroup._proof_2":"add_assoc","AddZeroClass.zero_add":"zero_add","AddZeroClass.add_zero":"add_zero","Function.Injective.addMonoid._proof_3":"nsmul_zero","Function.Injective.addMonoid._proof_4":"nsmul_succ","Function.Injective.subNegMonoid._proof_5":"sub_eq_add_neg","Function.Injective.subNegMonoid._proof_6":"zsmul_zero'","Function.Injective.subNegMonoid._proof_7":"zsmul_succ'","Function.Injective.subNegMonoid._proof_8":"zsmul_neg'","Function.Injective.addGroup._proof_2":"neg_add_cancel"}
for i,n in zip(range(2,13),["add_assoc","zero_add","add_zero","nsmul_zero","nsmul_succ","sub_eq_add_neg","zsmul_zero'","zsmul_succ'","zsmul_neg'","neg_add_cancel","add_comm"]): LAW[f"Preadditive.fullSubcategory._proof_{i}"]=n
for i,n in zip([2]+list(range(5,15)),["add_assoc","zero_add","add_zero","nsmul_zero","nsmul_succ","sub_eq_add_neg","zsmul_zero'","zsmul_succ'","zsmul_neg'","neg_add_cancel","add_comm"]): LAW[f"functorCategoryPreadditive._proof_{i}"]=n
def load(f):
    F={};E={};K=collections.defaultdict(list);T=None
    for l in open(f):
        p=l.rstrip("\n").split("\t")
        if p[0]=="F" and len(p)>11: F[int(p[1])]=p; K[int(p[2])].append(int(p[1]))
        elif p[0]=="E" and len(p)>3: E[int(p[1])]=int(p[2])
        elif p[0]=="T": T=int(p[1])
    return F,E,K,T
hd=lambda F,i:S(F[i][5]).split("/")[0]
def split(f,rootlaw=None):
    """disjoint regions of one run: (group,region)->steps ; law->(statement, op proofs); op proof visits"""
    F,E,K,T=load(f); own=lambda i:E[i]-sum(E[k] for k in K[i])
    C=collections.Counter();L=collections.Counter();V=collections.Counter();VS=collections.Counter();D=collections.Counter()
    st=[(1,"law" if rootlaw else "data","outer",rootlaw)]
    while st:
        i,c,g,l=st.pop()
        if hd(F,i)=="Preadditive.homGroup" and i!=1: g="nested" if g=="outer" else "base"
        if F[i][4]=="1":
            ph=hd(F,int(F[i][2]))
            if c=="data":
                if ph in LAW: c,l="law",LAW[ph]
                else: c="op proof in data"
                if c!="law": V[ph]+=1;VS[ph]+=E[i]
            elif c=="law" and ph not in LAW: c="op proof in law";V[ph]+=1;VS[ph]+=E[i]
        C[(g,c)]+=own(i)
        if F[i][9]=="0": D[(g,c)]+=1
        if "law" in c: L[(g,l,"op" if "op" in c else "st")]+=own(i)
        st+=[(k,c,g,l) for k in K[i]]
    return T,C,L,V,VS,D,F,E,K
def runs(t):
    r=[]
    for l in open(O+t+".txt"):
        if l.startswith("RUN"): p=l.rstrip("\n").split("\t"); r.append((int(p[1]),p[2],p[3],p[4]))
    return r
if __name__=="__main__":
    for t in ("o","n"):
        R=runs(t+"_none"); tab=collections.OrderedDict()
        for m in ("none","laws","ops","all"):
            assert runs(f"{t}_{m}")==R or print("DIFF",t,m)
            for n,g,x,ok in R:
                v=None
                for l in open(O+f"{t}_{m}.trace.{n}"):
                    if l[0]=="T": v=int(l.split("\t")[1])
                tab.setdefault((g,x,ok),[]).append(v)
        print("==",t)
        for k,v in tab.items(): print(*k,v)
    for t in ("o","n"):
        T,C,L,V,VS,D,F,E,K=split(O+t+"_none.trace.2"); print(t,T,dict(C)); print(dict(L)); print({k:(V[k],VS[k]) for k in V}); print(dict(D))
