"""Partition one declaration root into disjoint observer costs."""
from pathlib import Path
import collections
import csv
import json
import subprocess
import sys

for filename in sys.argv[1:]:
    p = subprocess.Popen(["zstd", "-dcq", filename], stdout=subprocess.PIPE, text=True)
    rows = {int(r["frame"]): r for r in csv.DictReader(p.stdout, delimiter="\t")}
    children = collections.defaultdict(list)
    for k, r in rows.items():
        children[int(r["parent"])].append(k)
    roots = [k for k, r in rows.items() if r["operation"] == "defeq" and r["parent"] == "0"]
    root = max(roots, key=lambda k: int(rows[k]["inclusive"]))
    total = collections.Counter()
    section = []
    pending = [(root, "outer")]
    while pending:
        k, scope = pending.pop()
        r = rows[k]
        h = r["leftHead"]
        if h == r["rightHead"] == "ZeroDiagram.TwoStep.mk" and scope == "outer":
            scope = "diagram_outside_zero"
        if h == r["rightHead"] == "ZeroDiagram.ZM.zero" and scope != "algebra_group":
            scope = "zero_outside_group"
        if h == r["rightHead"] == "ZeroDiagram.RawPA.homGroup":
            scope = "algebra_group"
        total[scope] += int(r["exclusive"])
        if h == r["rightHead"] == "ZeroDiagram.Section":
            section.append(int(r["inclusive"]))
        pending.extend((c, scope) for c in children[k])
    result = dict(trace=Path(filename).name, root=root,
                  inclusive=int(rows[root]["inclusive"]), partition=dict(total),
                  partition_sum=sum(total.values()), section_costs=section)
    print(json.dumps(result))
