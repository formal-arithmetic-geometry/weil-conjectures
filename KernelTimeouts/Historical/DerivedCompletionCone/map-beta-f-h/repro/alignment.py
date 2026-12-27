import csv,sys,subprocess,re
sys.argv=["x"]; src=open("matrix.py").read().replace('"m1a m1b m1c m1d dd p2 p34 info"','"m1a m1b m1c m1d dd p2 p34 b2 f2 fv2 h2"').replace("for r in rows: print(r)","")
exec(src)
P="pub/"
w=csv.writer(open(P+"dcc-map-beta-f-h-alignment.tsv","w"),delimiter="\t",lineterminator="\n")
w.writerow(["comparison","result","inclusive_steps","steps_outside_homGroup","sheaf_homGroup_requests","under_β","under_f","under_h","no_lift_in_this_run","different_up_to_variable_names","distinct_group_instances","group_projection_cache_hits","group_projection_cache_misses","first_heads_above_first_request"])
for r in rows:
    t=r[0]
    if t.startswith("aligned"): t="whole lift, "+(t if t!="aligned []" else "nothing aligned")
    if t.startswith("skip"): t="whole lift, nothing aligned, kernel does not compare the four d ≫ d = 0 proofs"
    if r[2] is None: r[2]="not recorded"; r[3]="not recorded"
    w.writerow([t]+r[1:-1])
for r in rows: print(r[0],r[1],r[2],r[4:9])
L={}
D={}
for l in open(O+"i2.txt"):
    p=l.rstrip("\n").split("\t")
    if p[0]=="LEAF": L.setdefault(p[1],{})[p[2]]=p[3]
    if p[0]=="DIFF": D[p[1]]=p[3]
w=csv.writer(open(P+"dcc-map-beta-f-h-proof-leaves.tsv","w"),delimiter="\t",lineterminator="\n"); w.writerow(["term","first_P1_on_the_left","first_P3_on_the_left","differing_subterms_as_written"])
cl=lambda x:"none" if x=="none" else x[6:-1].replace("CategoryTheory.","")
for k,v in L.items(): w.writerow([k,cl(v["_proof_1"]),cl(v["_proof_3"]),D.get(k,"").replace("CategoryTheory.","")]); 
print(list(L))
t=open(O+"i2.txt").read(); i=t.index("HTYPE LEFT"); 
j=min([x for x in (t.find("\nLEAF",i),t.find("\nRUN",i),t.find("\nBODY",i)) if x>0]); open(P+"lift-arguments-explicit.txt","w").write(t[i:j]); print(j-i)
