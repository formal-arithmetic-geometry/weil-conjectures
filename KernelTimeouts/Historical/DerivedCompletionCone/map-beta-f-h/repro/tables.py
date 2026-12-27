import sys,collections,csv,os,re
from trace import *
P="pub/"; os.makedirs(P,exist_ok=True)
F,G,E=load("out/m1.trace.1")
S=lambda h:h.replace("CategoryTheory.","")
sh=sorted(i for i,g in G.items() if g[2].startswith("CategoryTheory.Sheaf")); A={i:anc(F,i) for i in sh}; m=[i for i in sh if 589656 in A[i]]
W=lambda n:csv.writer(open(P+n,"w"),delimiter="\t",lineterminator="\n")
w=W("dcc-map-beta-f-h-boundaries.tsv")
w.writerow(["lift","argument_position","parameter","call","parent_stack","left_head","right_head","left_hash","right_hash","operands","parameter_type","left_contains_P1_P3","right_contains_P1_P3","first_child","first_child_head","first_homGroup","proof_field_of_first_homGroup","inclusive_steps","steps_outside_recorded_children","steps_before_first_homGroup","steps_in_homGroup","sheaf_homGroup_requests","comparison_cache"])
L=1766461; ks=sorted(i for i in F if int(F[i][2])==L)
ty={"α":"Type","r":"α → α → Prop","β":"Type","f":"α → β","h":"∀ a b, r a b → f a = f b","q":"Quot r"}
par={}
for c in ks:
    n=AN[int(F[c][3])]; par[n]=c; p=F[c]; hg=[i for i in m if c in A[i]]; ch=sorted(i for i in F if int(F[i][2])==c)
    rec=lambda i:[re.search(r"mapBifunctorHomologicalComplexObj\.(_proof_\d)",F[k][5]) for k in A[i]]
    f=hg[0] if hg else None
    w.writerow([L,p[3],n,c," > ".join(f"{k}:{S(F[k][5])}" for k in anc(F,L)[anc(F,L).index(589656):]),S(p[5]),S(p[6]),p[7],p[8],"lift-arguments-explicit.txt" if n in "βfh" else "../homgroup-provenance/first-lift-arguments.txt",ty[n],f"{p[10][0]}/{p[10][1]}",f"{p[10][2]}/{p[10][3]}",ch[0] if ch else "not recorded",S(F[ch[0]][5]) if ch else "",f or "none",[x.group(1) for x in rec(f) if x][-1] if f else "",E[c][0],(E[c][0]-sum(E[k][0] for k in ch)) if hg else "",int(F[f][11])-int(p[11]) if f else "",sum(E[i][0] for i in hg),len(hg),"miss"])
def cls(i):
    p=A[i]; c=[k for k in p if int(F[k][2])==L]
    par="no lift"; q=p[p.index(589656)+1:]; side="-"
    if c: par=AN[int(F[c[0]][3])]; q=p[p.index(c[0])+1:]
    H=[S(F[k][5]).split("/")[0] for k in q]
    if par=="β": nt=[k for k in q if S(F[int(F[k][2])][5]).startswith("NatTrans/")][0]; side={"4":"source functor","5":"target functor"}[F[nt][3]]
    if par=="f": side="naturality statement" if "Functor.map₂HomologicalComplex._proof_7" in H else "component map"
    if par=="h": e=[k for k in q if S(F[int(F[k][2])][5]).startswith("Eq/")][0]; side={"1":"left side","2":"right side"}[F[e][3]]
    pr=[x for x in H if x in("Quotient.lift₂._proof_2","Functor.map₂HomologicalComplex._proof_3","Functor.map₂HomologicalComplex._proof_5","Functor.map₂HomologicalComplex._proof_7","ShrinkHoms.instCategory._proof_1")]
    where=("statement of "+pr[-1]) if pr else ("morphism map" if "HomologicalComplex.mapBifunctorMap" in H or any(x.startswith("HomologicalComplex.mapBifunctorMap") for x in H) else "object")
    ex="existence of the total complex" if "HomologicalComplex.instHasTensorOfHasTensorX" in H else "total complex itself"
    return par,side,where,ex
C=collections.OrderedDict()
for i in m: C.setdefault(cls(i),[]).append(i)
w=W("dcc-map-beta-f-h-counts.tsv"); w.writerow(["parameter","part","reached_in","through","requests","different_up_to_variable_names","proof_1/2/3/4","steps_in_homGroup","first_request"])
for k,v in C.items():
    pf=collections.Counter([re.search(r"ComplexObj\._proof_(\d)",F[x][5]).group(1) for i in v for x in A[i] if re.search(r"ComplexObj\._proof_(\d)",F[x][5])][:])
    w.writerow([*k,len(v),len({G[i][-2] for i in v}),"/".join(str(pf[str(j)]) for j in range(1,5)),sum(E[i][0] for i in v),v[0]])
print(open(P+"dcc-map-beta-f-h-counts.tsv").read())
o=["# One complete path for each of `β`, `f` and `h`","","The three paths share the part from the field `map` to the lift, call 1766461. Position is the argument of the parent, counted from 0; `-1` means that the kernel unfolded or reduced a side first. A `yes` marks a comparison of the statements of two proofs. Steps are inclusive.",""]
def tabl(l):
    o.extend(["| Call | Position | Statements of two proofs | Head | Steps |","|---:|---:|:-:|---|---:|"])
    for k in l: o.append(f"| {k} | {F[k][3]} | {'yes' if F[k][4]=='1' else ''} | `{S(F[k][5])}` | {E[k][0]:,} |" if k in E else f"| {k} | {F[k][3]} | {'yes' if F[k][4]=='1' else ''} | `{S(F[k][5])}` | – |")
    o.append("")
o.append("## From the field `map` to the lift"); o.append(""); a=anc(F,L); tabl(a[a.index(589656):])
for n in "βfh":
    i=[i for i in m if par[n] in A[i]][0]; o.append(f"## `{n}`: to its first `homGroup`, call {i}"); o.append(""); tabl(A[i][A[i].index(par[n]):])
open(P+"dcc-map-beta-trace.md","w").write("\n".join(o)); print("\n".join(o)[:200]); 
for n in "fh":
    i=[i for i in m if par[n] in A[i]][0]; print(n,[S(F[k][5])+("*" if F[k][4]=="1" else "") for k in A[i][A[i].index(par[n]):]])
print(open(P+"dcc-map-beta-f-h-boundaries.tsv").read()[:2500])
