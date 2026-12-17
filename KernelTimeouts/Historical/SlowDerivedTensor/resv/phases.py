#!/usr/bin/env python3
"""Partition declaration checkpoints by nonoverlapping Kernel DefEq roots."""

import csv
import json
import sys
from pathlib import Path

archive, analysis, target, run = Path(sys.argv[1]), Path(sys.argv[2]), sys.argv[3], sys.argv[4]
events = [json.loads(line) for line in (archive / f"{target}-cost-{run}-checkpoints.jsonl").read_text().splitlines()]
roots = list(csv.DictReader((analysis / f"{target}-roots.tsv").open(), delimiter="\t"))
intervals = []
entry = None
for event in events:
    if event["event"] == "elab_add_entry":
        if entry is not None:
            raise ValueError("nested declaration entry")
        entry = event
    elif event["event"] == "elab_add_exit":
        if entry is None:
            raise ValueError("orphan declaration exit")
        intervals.append((entry, event))
        entry = None
if entry is not None:
    raise ValueError("unclosed declaration")

targets = [e for e in events if e["event"] == "target_entry"]
target_ns = targets[0]["steadyNs"] if targets else None
claimed = set()
rows = []
for index, (entry, exit) in enumerate(intervals, 1):
    lo, hi = entry["steadyNs"], exit["steadyNs"]
    inside = [r for r in roots if lo <= int(r["startNs"]) and int(r["endNs"]) <= hi]
    root_ns = sum(int(r["rootWallNs"]) for r in inside)
    root_hb = sum(int(r["rootHB"]) for r in inside)
    wall_ns = hi - lo
    hb = exit["counter"]
    if wall_ns < root_ns or hb < root_hb:
        raise ValueError(f"negative residual at declaration {index}")
    for root in inside:
        if root["root"] in claimed:
            raise ValueError(f"duplicate root {root['root']}")
        claimed.add(root["root"])
    rows.append(dict(declaration=index, target=int(target_ns is not None and lo <= target_ns <= hi),
                     wallNs=wall_ns, hb=hb, rootCount=len(inside), rootNs=root_ns, rootHB=root_hb,
                     outsideRootNs=wall_ns - root_ns, outsideRootHB=hb - root_hb,
                     rootIDs=",".join(r["root"] for r in inside)))

out = analysis / f"{target}-declarations.tsv"
with out.open("w", newline="") as f:
    writer = csv.DictWriter(f, fieldnames=list(rows[0]), delimiter="\t")
    writer.writeheader()
    writer.writerows(rows)
print(f"{target}: {len(rows)} declarations, {len(claimed)} roots inside, "
      f"{len(roots)-len(claimed)} roots outside; declaration wall={sum(r['wallNs'] for r in rows)/1e9:.3f}s")
