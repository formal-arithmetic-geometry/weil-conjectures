import csv
import subprocess
import sys


def load(path):
    proc = subprocess.Popen(["zstd", "-dcq", path], stdout=subprocess.PIPE, text=True)
    rows = list(csv.DictReader(proc.stdout, delimiter="\t"))
    if proc.wait():
        raise RuntimeError(path)
    return rows


for path in sys.argv[1:]:
    rows = load(path)
    by_id = {r["frame"]: r for r in rows}
    roots = [r for r in rows if r["operation"] == "defeq" and r["parent"] == "0"]
    roots.sort(key=lambda r: int(r["inclusive"]), reverse=True)
    print("FILE", path, "rows", len(rows), "roots", [(r["frame"], r["inclusive"], r["leftHead"], r["rightHead"]) for r in roots[:5]])
    if not roots:
        continue
    root = roots[0]
    def ancestor(r):
        p = r
        out = []
        while p:
            out.append(p)
            p = by_id.get(p["parent"])
        return list(reversed(out))
    descendants = [r for r in rows if ancestor(r)[0]["frame"] == root["frame"]]
    named = {"ZeroDiagram.Sections", "ZeroDiagram.Sections._f", "ZeroDiagram.Section", "ZeroDiagram.middleObjects", "ZeroDiagram.DiagramFamily.middle", "ZeroDiagram.DiagramFamily.objects", "ZeroDiagram.present", "ZeroDiagram.forwardFamily", "ZeroDiagram.reverseFamily", "ZeroDiagram.TwoStep.mk", "ZeroDiagram.pair"}
    print("ROUTE", [(r["frame"], r["parent"], r["leftHead"], r["rightHead"], r["inclusive"]) for r in sorted(descendants, key=lambda q: int(q["start"])) if r["operation"] == "defeq" and r["leftHead"] in named][:30])
    focus = [r for r in descendants if r["operation"] == "defeq" and r["leftHead"] in ("ZeroDiagram.RawPA.homGroup", "ZeroDiagram.ZM.zero")]
    focus.sort(key=lambda r: int(r["start"]))
    print("FOCUS", [(r["frame"], r["leftHead"], r["rightHead"], r["inclusive"], r["leftHash"], r["rightHash"]) for r in focus])
    for r in focus:
        if r["leftHead"] != "ZeroDiagram.RawPA.homGroup" or int(r["inclusive"]) < 1000:
            continue
        print("PATH", r["frame"])
        for p in ancestor(r):
            print("\t".join(p[k] for k in ("frame", "parent", "operation", "defeqCall", "leftHead", "rightHead", "leftHash", "rightHash", "inclusive", "exclusive")))
