#!/usr/bin/env python3
"""Read the files that a Lean with defeq-trace.patch writes and show where a definitional equality check spends its steps.

  defeq_report.py PREFIX.RUN               summary: expensive path, cost by name, pairs of different proofs
  defeq_report.py PREFIX.RUN --name C      for the comparisons of two terms with head C: which proofs they come from
                                           (needs a run with DEFEQ_NAME=C)
  defeq_report.py PREFIX.RUN --splits      only the comparisons where the cost splits over several parts
"""
import argparse, collections, csv, os, sys

csv.field_size_limit(1 << 30)
ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
ap.add_argument("run"); ap.add_argument("--name"); ap.add_argument("--rows", type=int, default=15)
ap.add_argument("--splits", action="store_true"); ap.add_argument("--keep", type=float, default=0.9, help="--splits: go on without printing while one part has this share")
ap.add_argument("--min", type=float, default=0.05, help="--splits: smallest share of the total that is printed")
ap.add_argument("--depth", type=int, default=60, help="length of the expensive path")
a = ap.parse_args()

def read(kind):
    p = f"{a.run}.{kind}.tsv"
    if not os.path.exists(p): return []
    with open(p, newline="") as f: return list(csv.DictReader(f, delimiter="\t", quoting=csv.QUOTE_NONE))

tree = {}
kids = collections.defaultdict(list)
for r in read("tree"):
    n = int(r["id"]); r["cost"] = int(r["cost"]); r["parent"] = int(r["parent"]); tree[n] = r; kids[r["parent"]].append(n)
if 1 not in tree: sys.exit("no tree file, or the check costs less than DEFEQ_MIN steps")
total = tree[1]["cost"]
heads = lambda r: r["left"] if r["left"] == r["right"] else f"{r['left']} =?= {r['right']}"
reached = lambda r: {"statement": "statement of the proof", "reduced": "after reduction"}.get(r["reached"], f"{r['reached']} of {r['of']}")

if a.name:
    where = collections.defaultdict(lambda: [0, 0])
    for n, r in tree.items():
        if not (r["left"] == r["right"] == a.name): continue
        p, proof, inside = n, None, False
        while p:
            q = tree[p]["parent"]
            if q and heads(tree[q]) == a.name: inside = True; break
            if proof is None and tree[p]["reached"] == "statement" and q: proof = heads(tree[q])
            p = q
        if inside: continue
        w = where[proof or "(no proof above)"]; w[0] += 1; w[1] += r["cost"]
    k, c = sum(w[0] for w in where.values()), sum(w[1] for w in where.values())
    print(f"{a.name}: {k} comparisons (nested ones not counted), {c:,} of {total:,} steps ({c/total:.1%})\n")
    print("They occur in the statements of these proofs (closest proof above):\n\n  count          cost   share  proof")
    for p, w in sorted(where.items(), key=lambda x: -x[1][1])[:a.rows]: print(f"{w[0]:7} {w[1]:13,} {w[1]/total:7.1%}  {p}")
    sys.exit()

if a.splits:
    print(f"Total: {total:,} steps. Comparisons where no single part has {a.keep:.0%} of the cost; parts from {a.min:.0%} of the total on.\n")
    def show(n, indent):
        skipped, last = 0, None
        while True:
            r = tree[n]; ks = sorted(kids[n], key=lambda k: -tree[k]["cost"])
            u = [x for x in r["unfolded"].split(",") if x]
            if u: last = u[0].replace(".(abbrev)", " (abbrev)")
            if not ks or tree[ks[0]]["cost"] < a.keep * r["cost"]: break
            n = ks[0]; skipped += 1
        pad = "    " * indent
        print(f"{pad}{r['cost']/total:6.1%}  {heads(r)}  [comparisons skipped above: {skipped}{'; last unfolded: ' + last if last else ''}]")
        for k in ks:
            if tree[k]["cost"] < a.min * total: break
            print(f"{pad}        {tree[k]['cost']/r['cost']:4.0%} of it: {reached(tree[k])}, {heads(tree[k])}")
        for k in ks:
            if tree[k]["cost"] < a.min * total: break
            show(k, indent + 1)
    show(1, 0); sys.exit()

print(f"Total: {total:,} steps, {int(tree[1]['comparisons']):,} comparisons\n")
print("1. The most expensive path (at each step the most expensive comparison below)\n\n   share  comparison  [how it is reached; definitions unfolded there]")
n, last, same, shown = 1, None, 0, 0
while True:
    r = tree[n]; u = [x.replace(".(abbrev)", " (abbrev)") for x in r["unfolded"].split(",") if x]
    line = f"{heads(r)}  [{reached(r) if n > 1 else 'start'}{'; unfolds ' + ', '.join(u[:8]) + (' ...' if len(u) > 8 else '') if u else ''}]"
    if line == last: same += 1
    else:
        if same: print(f"          (the same {same} more times)")
        if shown == a.depth: print("     ..."); break
        print(f"{r['cost']/total:8.1%}  {line}"); last, same, shown = line, 0, shown + 1
    if not kids[n]:
        if same: print(f"          (the same {same} more times)")
        break
    n = max(kids[n], key=lambda k: tree[k]["cost"])

names = read("names")
for r in names: r.update({k: int(r[k]) for k in ("cost", "own_cost", "count", "outermost")}, depth=float(r["depth"]))
names = [r for r in names if r["head"] not in ("forall", "fun", "Eq", "Sort", "variable", "literal", "other")]
names.sort(key=lambda r: -r["cost"])
print("\n2. Cost by name (both terms have this head; a comparison inside another one of the same name is not counted again)")
print("\n   share   own      count  outermost  depth  name")
for r in names[:a.rows * 2]: print(f"{r['cost']/total:8.1%} {r['own_cost']/total:5.1%} {r['count']:10,} {r['outermost']:10,} {r['depth']:6.0f}  {r['head']}")
print("""
   outermost: comparisons not inside another one of the same name; depth: mean number of comparisons above these.
   Names with the same share and the same outermost count usually lie on one path. Take the deepest of them before
   the share drops. To see where it comes from, run again with DEFEQ_NAME set to it and use --name.""")

proofs = read("proofs")
if proofs:
    k = [x for x in proofs[0] if "=?=" in x][0]
    proofs.sort(key=lambda r: -int(r["cost"]))
    print("\n3. Pairs of proofs with different heads (their statements are compared)\n\n   share      count  proofs")
    for r in proofs[:a.rows]: print(f"{int(r['cost'])/total:8.1%} {int(r['count']):10,}  {r[k]}")
    print("\n   A name `_proof_i` against another proof: Lean abstracted this proof on one side only. Such a pair can be cheap itself\n   and still be the origin of the problem: the terms that contain it are no longer literally the same.")
