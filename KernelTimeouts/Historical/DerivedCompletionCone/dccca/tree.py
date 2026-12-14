#!/usr/bin/env python3
"""Build a nearest-recorded-ancestor tree from the bounded event ledger."""

import csv
import sys
from collections import defaultdict
from pathlib import Path


source, destination = map(Path, sys.argv[1:3])
rows = list(csv.DictReader(source.open(), delimiter="\t"))
for row in rows:
    for key in ("call", "parent", "calls", "heartbeats", "left_hash", "right_hash",
                "start", "end"):
        row[key] = int(row[key])
    row["end_call"] = row["call"] + row["calls"] - 1
rows.sort(key=lambda x: x["call"])
by_call = {r["call"]: r for r in rows}
children = defaultdict(list)
stack = []
for row in rows:
    while stack and row["call"] > stack[-1]["end_call"]:
        stack.pop()
    if stack:
        assert row["end_call"] <= stack[-1]["end_call"], (row["call"], stack[-1]["call"])
        children[stack[-1]["call"]].append(row)
    stack.append(row)

out = []
for root_call in (589656, 589679, 14506855, 15290999, 27835600):
    current = by_call[root_call]
    for level in range(25):
        ranked = sorted(children[current["call"]], key=lambda x: x["heartbeats"], reverse=True)
        out.append({"root": root_call, "level": level, "call": current["call"],
                    "parent": current["parent"], "head": current["left"],
                    "child_kind": current["child_kind"], "branch": current["branch"],
                    "heartbeats": current["heartbeats"], "recursive_calls": current["calls"],
                    "recorded_children": len(ranked),
                    "top_child": ranked[0]["call"] if ranked else "",
                    "top_child_head": ranked[0]["left"] if ranked else "",
                    "top_child_hb": ranked[0]["heartbeats"] if ranked else "",
                    "second_child": ranked[1]["call"] if len(ranked) > 1 else "",
                    "second_child_hb": ranked[1]["heartbeats"] if len(ranked) > 1 else "",
                    "recorded_disjoint_hb": sum(r["heartbeats"] for r in ranked),
                    "residual_hb": current["heartbeats"] - sum(r["heartbeats"] for r in ranked)})
        if not ranked or ranked[0]["heartbeats"] < 1000000:
            break
        current = ranked[0]

with destination.open("w", newline="") as f:
    writer = csv.DictWriter(f, list(out[0]), delimiter="\t")
    writer.writeheader()
    writer.writerows(out)
for root_call in (589656, 589679, 14506855, 15290999, 27835600):
    print(f"root={root_call}")
    for row in out:
        if row["root"] == root_call:
            print(row["level"], row["call"], row["head"], row["heartbeats"],
                  "children", row["recorded_children"], "top", row["top_child"],
                  row["top_child_hb"], "residual", row["residual_hb"])
