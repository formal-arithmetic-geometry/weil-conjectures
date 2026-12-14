#!/usr/bin/env python3
"""Sum only disjoint Eq-side composition obligations by operation family."""

import csv
import sys
from collections import defaultdict
from pathlib import Path


source, destination = map(Path, sys.argv[1:3])
families = ("HAdd.hAdd", "HSMul.hSMul", "HSub.hSub", "Neg.neg", "OfNat.ofNat")
groups = defaultdict(list)
all_selected = []
with source.open() as f:
    for row in csv.DictReader(f, delimiter="\t"):
        if row["parent_head"] != "Eq":
            continue
        family = next((name for name in families if name in row["argument_signature"]), None)
        if family:
            groups[(int(row["region"]), family)].append(row)
            all_selected.append(row)

ordered = sorted(all_selected, key=lambda r: int(r["start"]))
assert all(int(a["end"]) <= int(b["start"]) for a, b in zip(ordered, ordered[1:]))
assert len({r["pair_id"] for r in ordered}) == len(ordered)
rows = []
for (region, family), members in sorted(groups.items()):
    rows.append({"field": "map" if region == 1 else "map_comp", "family": family,
                 "events": len(members), "distinct_exact_pairs": len({r["pair_id"] for r in members}),
                 "kernel_heartbeats": sum(int(r["heartbeats"]) for r in members),
                 "recursive_defeq_calls": sum(int(r["calls"]) for r in members),
                 "first_call": min(int(r["call"]) for r in members),
                 "interval_overlap": "false", "cost_class": "same-root disjoint subtrees"})
with destination.open("w", newline="") as f:
    writer = csv.DictWriter(f, list(rows[0]), delimiter="\t")
    writer.writeheader()
    writer.writerows(rows)
print(f"families={len(rows)} events={len(ordered)} heartbeats={sum(int(r['heartbeats']) for r in ordered)}")
