"""Summarize disjoint child costs in an anatomy frame trace."""
import collections
import csv
import subprocess
import sys

path = sys.argv[1]
p = subprocess.Popen(["zstd", "-dcq", path], stdout=subprocess.PIPE, text=True)
rows = {int(r["frame"]): r for r in csv.DictReader(p.stdout, delimiter="\t")}
children = collections.defaultdict(list)
for k, r in rows.items():
    children[int(r["parent"])].append(k)


def n(r, key):
    return int(r[key])


def show(k, depth=0):
    r = rows[k]
    print("  " * depth, k, "parent", r["parent"], r["operation"],
          r["leftHead"], r["rightHead"], "inc", r["inclusive"],
          "exc", r["exclusive"], "children", len(children[k]))


expensive = [k for k, r in rows.items() if r["operation"] == "defeq"
             and r["leftHead"] == "ZeroDiagram.RawPA.homGroup"
             and n(r, "inclusive") >= 1000]
print("frames", len(rows), "costly groups", len(expensive))
for k in expensive:
    print("ANCESTORS")
    stack = []
    q = k
    while q in rows:
        stack.append(q)
        q = n(rows[q], "parent")
    for i, a in enumerate(reversed(stack)):
        show(a, i)
    print("GROUP IMMEDIATE CHILDREN")
    for q in sorted(children[k], key=lambda x: n(rows[x], "inclusive"), reverse=True):
        show(q)
    gmk = [q for q in rows if rows[q]["leftHead"] == "ZeroDiagram.G.mk"
           and n(rows[q], "inclusive") >= 1000]
    for g in gmk:
        q = g
        while q in rows and q != k:
            q = n(rows[q], "parent")
        if q != k:
            continue
        print("G.MK", g)
        show(g)
        for j, c in enumerate(sorted(children[g], key=lambda x: n(rows[x], "start"))):
            print("FIELD-CANDIDATE", j, end=" ")
            show(c)
            if j >= 11:
                subtotal = collections.Counter()
                pending_field = [c]
                while pending_field:
                    d = pending_field.pop()
                    rr = rows[d]
                    subtotal[(rr["operation"], rr["leftHead"])] += n(rr, "exclusive")
                    pending_field.extend(children[d])
                print("  FIELD EXCLUSIVE", subtotal.most_common(8))
        totals = collections.Counter()
        pending = [g]
        while pending:
            q = pending.pop()
            rr = rows[q]
            totals[(rr["operation"], rr["leftHead"])] += n(rr, "exclusive")
            pending.extend(children[q])
        print("EXCLUSIVE BY HEAD", totals.most_common(25))
