import csv,collections,os
O="out/"
P="pub/"; os.makedirs(P,exist_ok=True)
def tab(t):
    n=0;r=collections.OrderedDict()
    for l in open(O+t+".txt"):
        if l.startswith("PROBE"):
            n+=1; p=l.rstrip("\n").split("\t")
            if n==1: continue
            for m in open(O+f"{t}.trace.{n}"):
                if m.startswith("E\t1\t"): r[p[1]]=int(m.split("\t")[2])
    return r
T={m:tab(m) for m in ("sc","sclaws","scops","scall")}
D={}
for l in open(O+"sc.txt"):
    if l.startswith("DIFF"): p=l.rstrip("\n").split("\t"); D[p[1]]=p[2]
w=csv.writer(open(P+"homgroup-field-split.tsv","w"),delimiter="\t",lineterminator="\n")
w.writerow(["comparison","differing_subterms_as_written","steps","steps_group_laws_not_compared","steps_proofs_inside_operations_not_compared","steps_no_proofs_compared"])
for k in T["sc"]:
    if ("exposed" in k and k!="group exposed AddCommGroup.mk") or "aligned: " in k or "checker" in k or k.startswith("after") or k.startswith("copy") or k.startswith("same"): continue
    w.writerow([k,D.get(k.replace(" (law)",""),""),*[T[m][k] for m in ("sc","sclaws","scops","scall")]])
print(open(P+"homgroup-field-split.tsv").read()) if 0 else None
F={};E={};K=collections.defaultdict(list)
for l in open(O+"sc.trace.2"):
    p=l.rstrip("\n").split("\t")
    if p[0]=="F": F[int(p[1])]=p; K[int(p[2])].append(int(p[1]))
    elif p[0]=="E" and len(p)>3: E[int(p[1])]=int(p[2])
own=lambda i:E[i]-sum(E[k] for k in K[i])
print("direct P frames",sum("realInlineCone" in F[i][5] or "realInlineCone" in F[i][6] for i in F),"eq",collections.Counter(F[i][9] for i in F),"leaf",collections.Counter((F[i][9],F[i][10]) for i in F))
print("own by leaf",{k:sum(own(i) for i in F if F[i][9]=="0" and F[i][10]==k) for k in ("0000","1000","0100","1100")})
def law(h):
    n=h.split("/")[0]
    if n.startswith("Function.Injective.") or n.startswith("AddZeroClass.") or n.startswith("CategoryTheory.Preadditive.fullSubcategory._proof_"): return 1
    p="CategoryTheory.functorCategoryPreadditive._proof_"
    return n.startswith(p) and (int(n[len(p):])==2 or int(n[len(p):])>=5)
# state: s structure/data, L law, O op proof (outside laws); remember op proofs inside laws
C=collections.Counter();N=collections.Counter(); st=[(1,"data","outer")]
while st:
    i,c,g=st.pop()
    if "Preadditive.homGroup" in F[i][5] and i!=1: g="nested"
    if F[i][4]=="1":
        ph=F[int(F[i][2])][5]
        if law(ph) and c=="data": c="law"
        elif c=="data": c="op proof in data"
        elif c=="law" and not law(ph): c="op proof in law"
    C[(g,c)]+=own(i); N[(g,c)]+=1
    st+=[(k,c,g) for k in K[i]]
for k in sorted(C): print(k,C[k],N[k])
fld=collections.Counter()
# data by operation: nearest first mk field outside laws, nested group separately
names={"AddSemigroup":"add","NSMul":"nsmul","Neg":"neg","Sub":"sub","ZSMul":"zsmul","Zero":"zero"}
