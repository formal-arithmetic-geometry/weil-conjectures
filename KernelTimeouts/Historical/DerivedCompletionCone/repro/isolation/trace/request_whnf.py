import csv
import subprocess
import sys

for path in sys.argv[1:]:
    proc = subprocess.Popen(["zstd", "-dcq", path], stdout=subprocess.PIPE, text=True)
    rows = list(csv.DictReader(proc.stdout, delimiter="\t"))
    assert proc.wait() == 0
    by_id = {r["frame"]: r for r in rows}
    zeros = [r for r in rows if r["operation"] == "defeq" and r["leftHead"] == "ZeroDiagram.ZM.zero"]
    zeros.sort(key=lambda r: int(r["start"]))
    print("FILE", path)
    for z in zeros:
        print("ZERO", z["frame"], "call", z["defeqCall"], "hb", z["inclusive"])
        own = []
        for r in rows:
            p = r
            while p and p["frame"] != z["frame"]:
                p = by_id.get(p["parent"])
            if p and r["operation"] == "whnf" and (r["leftHead"].startswith("ZeroDiagram.") or r["leftHead"] == "6"):
                own.append(r)
        own.sort(key=lambda r: int(r["start"]))
        print(" RECEIVERS", [(r["leftHash"], r["inclusive"]) for r in own if r["leftHead"] == "ZeroDiagram.instZM"][:4])
        for r in own[:30]:
            print(" ", r["frame"], "parent", r["parent"], r["leftHead"], r["leftHash"], "hb", r["inclusive"])
