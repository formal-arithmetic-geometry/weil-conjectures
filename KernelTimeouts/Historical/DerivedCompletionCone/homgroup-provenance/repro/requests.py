import collections,os,csv,re
exec(open("paths.py").read().split("print(len(G)")[0])
S=lambda h:h.replace("CategoryTheory.","")
O="pub"; os.makedirs(O,exist_ok=True)
FR=36; FIELD={4:"obj",5:"map",6:"map_id (statement)",7:"map_comp (statement)"}
M={589656:"M1",15290999:"M2",37636277:"M3",28227663:"M4"}
AN={0:"α",1:"r",2:"β",3:"f",4:"h",5:"q"}
nest={}
for g in G:
    i=int(g[1]); p=path(i)[:-1]; sp=[k for k in p if "Preadditive.homGroup" in F[k][3]]
    if len(sp)==1: nest[sp[0]]=nest.get(sp[0],0)+E[i][0]
# exact partner key: old hgeq substitution classes
rows=[];need=set();FF=197548
for g in sh:
    i=int(g[1]); p=path(i); need|=set(p)
    m=[k for k in p if k in M]; L=[k for k in p if F[k][3].startswith("Quot.lift/")]
    fld="before tensorLeft functor"
    if FF in p and p.index(FF)+1<len(p): fld="Functor.mk."+FIELD.get(F[p[p.index(FF)+1]][1],"?%d"%F[p[p.index(FF)+1]][1])
    side=""
    if L:
        c=p[p.index(L[0])+1]; b=F[c][1]
        q=p[p.index(c)+1:]
        if b==2:
            nt=[k for k in q if F[k][3].startswith("CategoryTheory.Functor.obj/")][0]; side={2:"source functor",3:"target functor",4:"source functor",5:"target functor"}[F[nt][1]]
            side+=" (NatTrans)" if F[nt][1]>3 else " (Quiver.Hom)"
        elif b==4:
            e=[k for k in q if F[k][3].startswith("Eq/")][0]; side="equation side %d"%F[p[p.index(e)+1]][1]
        else:
            side="naturality statement" if any("_proof_7" in F[k][3] for k in q) else "component map"
    k=[re.search(r"mapBifunctorHomologicalComplexObj\._proof_(\d)",F[x][3]) for x in p]; k=[x.group(1) for x in k if x]
    pt=sum(F[x][2] for x in p)
    ab=[x.split(",") for x in g[4:9]]
    rows.append([i,"Sheaf",M[m[0]] if m else "-",fld,L[0] if L else "none",(str(F[p[p.index(L[0])+1]][1])+" "+AN[F[p[p.index(L[0])+1]][1]]) if L else "-",side or "-","_proof_"+k[-1] if k else "?",pt,F[i][0],
      *[f"{ab[j][0]}/{ab[j][1]}" for j in (2,3,4)],*[f"{ab[j][3]}/{ab[j][4]}" for j in (2,3,4)],
      "cold" if g[-2]=="0" else "hit","entered (no earlier result for this pair)",E[i][0],nest[i],E[i][0]-nest[i],E[i][1]+1])
H=["request","level","map","functor_field","first_quot_lift","lift_argument","position_inside_argument","square_zero_field","proof_types_crossed","parent_call","instance_hash_L/R","source_hash_L/R","target_hash_L/R","instance_P1P3_L/R","source_P1P3_L/R","target_P1P3_L/R","whnf_cache_of_group_projection","comparison_cache","inclusive_steps","nested_functor_homGroup_steps","steps_without_nested","recursive_comparisons"]
w=csv.writer(open(O+"/sheaf-homgroup-requests.tsv","w"),delimiter="\t",lineterminator="\n"); w.writerow(H); w.writerows(rows)
w=csv.writer(open(O+"/ancestor-frames.tsv","w"),delimiter="\t",lineterminator="\n"); w.writerow(["call","parent","argument_position","types_of_two_proofs","left_head","right_head","inclusive_steps"])
for k in sorted(need): a=F[k]; w.writerow([k,a[0],a[1],int(a[2]),a[3],a[4],E[k][0]])
L=collections.OrderedDict()
for r in rows:
    k=(r[2],r[3],r[4],r[5],r[6]); L.setdefault(k,[]).append(r)
w=csv.writer(open(O+"/quot-lift-to-homgroup-ledger.tsv","w"),delimiter="\t",lineterminator="\n"); w.writerow(["map","functor_field","first_quot_lift","lift_inclusive_steps","lift_argument","position_inside_argument","sheaf_requests","proof_1/2/3/4","inclusive_steps","first_request","last_request"])
for k,v in L.items():
    c=collections.Counter(x[7] for x in v)
    w.writerow([k[0],k[1],k[2],E[k[2]][0] if k[2]!="none" else "-",k[3],k[4],len(v),"/".join(str(c["_proof_%d"%j]) for j in range(1,5)),sum(x[18] for x in v),v[0][0],v[-1][0]])
print(len(rows),len(need),collections.Counter(r[8] for r in rows)); print(open(O+"/quot-lift-to-homgroup-ledger.tsv").read())
print("no proof_types:",sum(r[8]==0 for r in rows)); print("all below equal: total",sum(r[18] for r in rows))
# lifts not containing homGroup
print([ (k,E[k][0]) for k in F if F[k][3].startswith("Quot.lift/")])
