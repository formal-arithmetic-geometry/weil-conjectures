import csv,subprocess,sys,io
def tree(f,mx,mn):
    t=subprocess.run(["zstd","-dc",f],capture_output=True,text=True).stdout
    R=list(csv.DictReader(io.StringIO(t),delimiter="\t"))
    D={r["frame"]:r for r in R}; ch={}
    for r in R:
        p=r["parent"]
        while p in D and D[p]["operation"]!="defeq" and "eq" not in D[p]["operation"].lower(): p=D[p]["parent"]
        if "eq" in r["operation"].lower(): ch.setdefault(p,[]).append(r)
    print(sorted({r["operation"] for r in R}))
    def pr(r,d):
        if int(r["inclusive"])<mn or d>mx: return
        print("  "*d+f"{r[chr(108)+chr(101)+chr(102)+chr(116)+chr(72)+chr(101)+chr(97)+chr(100)]} | {r[chr(114)+chr(105)+chr(103)+chr(104)+chr(116)+chr(72)+chr(101)+chr(97)+chr(100)]} {r[chr(105)+chr(110)+chr(99)+chr(108)+chr(117)+chr(115)+chr(105)+chr(118)+chr(101)]}")
        for c in sorted(ch.get(r["frame"],[]),key=lambda x:int(x["start"])): pr(c,d+1)
    tops=[r for p in ch for r in ch[p] if p not in D]
    for r in sorted(tops,key=lambda x:-int(x["inclusive"]))[:1]: pr(r,0)
tree(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]))
