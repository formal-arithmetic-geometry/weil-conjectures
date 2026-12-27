import sys,re
t=sys.argv[1]; n=0;bad=0
for l in open(f"out/{t}.txt"):
    if l.startswith("PROBE"):
        n+=1; p=l.rstrip("\n").split("\t")
        x=None
        for m in open(f"out/{t}.trace.{n}"):
            if m.startswith("E\t1\t"): x=m.split("\t")[2]
        if x is None or int(x)!=int(p[3]): bad+=1; print("MISMATCH",n,p[1],p[3],x)
print(t,"probes",n,"mismatches",bad)
