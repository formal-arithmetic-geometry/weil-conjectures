import os,collections,re,shutil,subprocess
from dt import *
D="KernelTimeouts/Historical/DerivedCompletionCone/homgroup-data-fields/"; os.makedirs(D+"repro",exist_ok=True)
def steps(t,n):
    for l in open(f"{O}{t}.trace.{n}"):
        if l.startswith("T\t"): v=int(l.split("\t")[1])
    return v
M=("none","ops","laws","all"); REF=dict(o=801905,n=291266); LV=dict(o="outer",n="nested")
RR={t:runs(t+"_none") for t in "on"}
def N(t,g,x): return [r[0] for r in RR[t] if r[1]==g and r[2]==x][0]
def st(t,g,x,m="none"): return steps(f"{t}_{m}",N(t,g,x))
DATA=["add","neg","sub","nsmul","zsmul","zero"]
LAWS=["zsmul_zero'","nsmul_zero","add_assoc","nsmul_succ","zsmul_succ'","zsmul_neg'","sub_eq_add_neg","neg_add_cancel","add_comm","zero_add","add_zero"]
HEAD={};LEAF={};LST={};OPR={}
for t in "on":
    for l in open(f"out/{t}_none.txt"):
        p=l.rstrip("\n").split("\t")
        if p[0]=="HEAD": HEAD[t,p[1]]=p[2:]
        if p[0]=="LEAF": LEAF[t,p[1],p[2]]=S(p[3]).replace("(some (","").replace("))","").replace("HistoricalR2.","")
        if p[0]=="LAW": LST[t,p[1]]=S(p[2])
        if p[0]=="OPERATION": OPR[t,p[1]]=S(p[2])
# in-context attribution in the whole pair
CTX={}
FM={"Equiv.add":"add","Equiv.Neg":"neg","Equiv.sub":"sub","instAddHomFunctor":"add","instNegHomFunctor":"neg","instZeroHomFunctor":"zero","AddZero.toZero":"zero_first","Add.mk":"add","Neg.mk":"neg","Sub.mk":"sub","NSMul.mk":"nsmul","ZSMul.mk":"zsmul","Zero.mk":"zero"}
def ctx(t):
    F,E,K,T=load(f"{O}{t}_none.trace.2"); own=lambda i:E[i]-sum(E[k] for k in K[i])
    A=collections.Counter(); V=collections.Counter(); inc=collections.Counter(); PS=collections.defaultdict(list)
    st=[(1,None,None,False,False)]
    while st:
        i,f,l,op,nest=st.pop(); h=hd(F,i); ph=hd(F,int(F[i][2])) if i!=1 else ""
        if h=="Preadditive.homGroup" and i!=1: nest=True
        if not nest:
            if f is None and l is None and h in FM: f=FM[h]; inc[f]+=E[i]
            if f is None and l is None and h in LAW: l=LAW[h]; inc[l]+=E[i]; PS[l].append((i,E[i])); PS[l].sort()
            if F[i][4]=="1" and ph not in LAW: 
                if not op: pass
                op=True; V[(f or l,ph)]+=1
        A[(f or l or "constructors",("nested" if nest else "op" if op else "direct"))]+=own(i)
        st+=[(k,f,l,op,nest) for k in K[i]]
    assert sum(A.values())==T,(sum(A.values()),T)
    return A,V,inc,PS
C={t:ctx(t) for t in "on"}
def opened(t,n):
    F,E,K,T=load(f"{O}{t}_none.trace.{n}"); c=collections.Counter()
    for i in F:
        h=hd(F,i)
        if h.endswith(".mk") or h.endswith("homMk") or h=="Preadditive.homGroup": c[h.split(".0.")[-1]]+=1
    pr=collections.Counter(hd(F,int(F[i][2])) for i in F if F[i][4]=="1" and i!=1)
    return c,pr,E[1]-sum(E[k] for k in K[1]),T
W=lambda f,h:(lambda o:(o.write("\t".join(h)+"\n"),o)[1])(open(D+f,"w"))
o=W("dcc-homgroup-data-fields.tsv",["comparison","field","type_head","steps_alone","own_steps_of_field_frame","descendant_steps","steps_type_of_field_alone","steps_in_whole_comparison","direct_in_whole","operation_proofs_in_whole","nested_homGroup_in_whole","embedded_proofs_compared","constructors_opened","first_P1","first_P3","cache_state_alone"])
for t in "on":
    A,V,inc,PS=C[t]
    for f in DATA:
        c,pr,ow,T=opened(t,N(t,"data",f))
        o.write("\t".join(map(str,[LV[t],f,S(HEAD[t,f][2]),T,ow,T-ow,st(t,"datatype",f),inc[f],A[f,"direct"],A[f,"op"],A[f,"nested"],"; ".join(f"{k} x{v}" for k,v in pr.most_common(12)),"; ".join(f"{k} x{v}" for k,v in c.most_common(14)),LEAF[t,f,"_proof_1"],LEAF[t,f,"_proof_3"],"cold (fresh checker)"]))+"\n")
        print(t,f,T,ow,inc[f],A[f,"direct"],A[f,"op"],A[f,"nested"],dict(c.most_common(8)))
o.close()
o=W("dcc-homgroup-operation-proof-probes.tsv",["comparison","field","probe","steps","steps_operation_proofs_skipped","steps_law_proofs_skipped","steps_all_proofs_skipped"])
for t in "on":
    for f in DATA:
        for g,w in (("data","original"),("exposed","unfolded to constructors, proofs unchanged"),("proofsaligned","unfolded to constructors, embedded proofs aligned"),("P1","P1 aligned"),("P3","P3 aligned"),("P1P3","P1 and P3 aligned")):
            o.write("\t".join(map(str,[LV[t],f,w]+[st(t,g,f,m) for m in M]))+"\n")
o.close()
o=W("dcc-homgroup-operation-proof-visits.tsv",["comparison","field_or_law","embedded_proof","times_compared_in_whole_comparison"])
for t in "on":
    for (f,p),v in sorted(C[t][1].items(),key=lambda x:(str(x[0][0]),-x[1])): o.write(f"{LV[t]}\t{f}\t{p}\t{v}\n")
o.close()
o=W("dcc-homgroup-law-field-split.tsv",["comparison","law","statement","steps_alone","statement_alone","own_steps","P1_aligned","P3_aligned","P1_P3_aligned","alone_operation_proofs_skipped","steps_in_whole_comparison","first_copy_in_whole","second_copy_in_whole","statement_in_whole","operation_proofs_in_whole","embedded_proofs_compared_alone","constructors_opened_alone","first_P1","first_P3"])
for t in "on":
    A,V,inc,PS=C[t]
    for f in LAWS:
        c,pr,ow,T=opened(t,N(t,"law",f)); pr={k:v for k,v in pr.items() if k not in LAW}
        o.write("\t".join(map(str,[LV[t],f,LST[t,f],T,st(t,"lawstatement",f),ow,st(t,"P1",f),st(t,"P3",f),st(t,"P1P3",f),st(t,"law",f,"ops"),inc[f],PS[f][0][1] if len(PS[f])>1 or f=="add_assoc" or t=="n" else 0,PS[f][-1][1] if len(PS[f])>1 or (f=="add_comm" and t=="o") else 0,A[f,"direct"],A[f,"op"],"; ".join(f"{k} x{v}" for k,v in sorted(pr.items(),key=lambda x:-x[1])[:12]),"; ".join(f"{k} x{v}" for k,v in c.most_common(12)),LEAF[t,f,"_proof_1"],LEAF[t,f,"_proof_3"]]))+"\n")
        print(t,f,T,inc[f],A[f,"direct"],A[f,"op"],dict(c.most_common(9)))
o.close()
o=W("dcc-homgroup-data-law-matrix.tsv",["comparison","kind","control","steps","steps_operation_proofs_skipped","steps_law_proofs_skipped","steps_all_proofs_skipped"])
for t in "on":
    for g in ("pair","matrix"):
        for r in RR[t]:
            if r[1]==g: o.write("\t".join(map(str,[LV[t],"endpoints" if g=="pair" else "fields",r[2]]+[steps(f"{t}_{m}",r[0]) for m in M]))+"\n")
for n,g,x,ok in runs("z_none"):
    if g in("zero","group"): o.write("\t".join(map(str,["outer","zero field alone" if g=="zero" else "group rebuilt from constructors",x,steps("z_none",n),"","",""]))+"\n")
for n,g,x,ok in runs("e_none"):
    if g=="source": o.write("\t".join(["outer","source of the group",x,str(steps("e_none",n)),"","",""])+"\n")
o.close()
o=W("dcc-homgroup-partition.tsv",["comparison","region","steps","percent"])
for t in "on":
    A,V,inc,PS=C[t]; T=REF[t]; R=collections.OrderedDict()
    for (f,k),v in A.items():
        r="nested Functor-level homGroup" if k=="nested" else ("operation proofs inside law statements" if k=="op" else "law statements") if f in LAWS else ("proofs carried inside operations" if k=="op" else "direct operation unfolding") if f in DATA else ("other, proofs" if k=="op" else "other: objects, types and constructors")
        R[r]=R.get(r,0)+v
    assert sum(R.values())==steps(t+"_none",2)
    for r,v in R.items(): o.write(f"{LV[t]}\t{r}\t{v}\t{100*v/T:.1f}\n"); print(t,r,v,round(100*v/T,1))
o.close()
for t in "on":
    A,V,inc,PS=C[t]; print(t,{k:v for k,v in A.items() if k[0]=="constructors"}, "ops visits laws",sum(v for (f,p),v in V.items() if f in LAWS),"data",sum(v for (f,p),v in V.items() if f in DATA))
    for p in ("instAddHomFunctor._proof_2","functorCategoryPreadditive._proof_1","LinearMap.instAdd._proof_1","functorCategoryPreadditive._proof_4","functorCategoryPreadditive._proof_3","instNegHomFunctor._proof_2"):
        print("  ",p,{f:v for (f,q),v in V.items() if q==p})
# operands
import io
for t in "on":
    txt=open(f"out/{t}_none.txt").read(); r="\n".join(re.findall(r"RAW .*?(?=\nENDRAW)",txt,re.S))
    r+="\n\nOPERATIONS (right side, unfolded to constructors)\n"+"\n".join(f"{f}: {OPR[t,f]}" for f in DATA)
    open(D+f"data-field-operands-{LV[t]}.txt","w").write(r+"\n")
    subprocess.run(["zstd","-q","-19","-f","--rm",D+f"data-field-operands-{LV[t]}.txt"])
for f in ("Data.lean","Nest.lean","Src.lean"): shutil.copy(f,D+"repro/"+f)
for f,g in (("df.py","tables.py"),("zstack.py","zero_stack.py"),("dt.py","dt.py")):
    open(D+"repro/"+g,"w").write(open(f).read().replace("/home/"+"ubuntu/kt/repo/","").replace("/dev/"+"shm/dccq/",""))
for t in "on":
    for f in ("add","zero"): print(t,f,OPR[t,f][:500])
    print(LST[t,"zsmul_zero'"],"|",LST[t,"add_comm"])
