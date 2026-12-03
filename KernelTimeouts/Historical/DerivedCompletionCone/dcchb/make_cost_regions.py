#!/usr/bin/env python3
"""Partition a completed final DefEq into disjoint measured subtrees."""

import csv
import re
import sys
from pathlib import Path

ledger = Path(sys.argv[1])
capture = Path(sys.argv[2])
dest = Path(sys.argv[3])
frames = {}
with ledger.open() as f:
    for row in csv.DictReader(f, delimiter="\t"):
        if row["operation"] == "defeq":
            frames[int(row["defeqCall"])] = row

region_details = {}
for line in capture.read_text().splitlines():
    if line.startswith("DCC_HB_REGION "):
        values = dict(re.findall(r"(\w+)=([^ ]+)", line))
        region_details[int(values["call"])] = values


def frame(call):
    if call not in frames:
        raise RuntimeError(f"missing frame for call {call}")
    return frames[call]


def entry(call, name, partition, rank):
    row = frame(call)
    detail = region_details.get(call, {})
    return {"partition": partition, "rank": rank, "name": name,
            "frame": row["frame"], "defeq_call": call, "parent_frame": row["parent"],
            "left_head": row["leftHead"], "right_head": row["rightHead"],
            "left_hash": row["leftHash"], "right_hash": row["rightHash"],
            "start": row["start"], "end": row["end"],
            "region_exclusive_heartbeats": row["inclusive"],
            "atomic_frame_exclusive": row["exclusive"],
            "recursive_defeq_calls": detail.get("recursiveCalls", ""),
            "wall_ms": detail.get("wallMs", ""), "status": row["status"]}


def residual(partition, total, selected):
    remainder = total - sum(int(frame(call)["inclusive"]) for call in selected)
    if remainder < 0:
        raise RuntimeError(f"negative residual: {partition}")
    return {"partition": partition, "rank": "residual", "name": "all other work",
            "region_exclusive_heartbeats": remainder, "status": "completed"}


def verify_disjoint(calls):
    intervals = sorted((int(frame(call)["start"]), int(frame(call)["end"]), call)
                       for call in calls)
    for (_, end, a), (next_start, _, b) in zip(intervals, intervals[1:]):
        if end > next_start:
            raise RuntimeError(f"overlapping regions: {a}, {b}")


def write(name, rows):
    columns = ["partition", "rank", "name", "frame", "defeq_call", "parent_frame",
               "left_head", "right_head", "left_hash", "right_hash", "start", "end",
               "region_exclusive_heartbeats", "atomic_frame_exclusive",
               "recursive_defeq_calls", "wall_ms", "status"]
    with (dest / name).open("w", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=columns, delimiter="\t")
        writer.writeheader()
        writer.writerows(rows)


final_total = int(frame(1)["inclusive"])
leaf = [27835600, 15290999, 1766479, 9998477, 8038405]
verify_disjoint(leaf)
leaf.sort(key=lambda call: int(frame(call)["inclusive"]), reverse=True)
write("heartbeat-cost-regions.tsv",
      [entry(call, {27835600: "late CategoryStruct.comp A",
                    15290999: "late CategoryStruct.comp B",
                    1766479: "early Quiver.Hom",
                    9998477: "early Quotient.lift proof",
                    8038405: "early binder 6"}[call], "final_defeq_disjoint", rank)
       for rank, call in enumerate(leaf, 1)] +
      [residual("final_defeq_disjoint", final_total, leaf)])

hierarchy = []
for partition, parent, children in (
    ("final_defeq", 1, [(197548, "Functor.mk field")]),
    ("Functor.mk field", 197548, [(14506855, "late binder 6"),
                                   (589656, "early binder 6")]),
    ("late binder 6", 14506855, [(27835600, "CategoryStruct.comp A"),
                                    (15290999, "CategoryStruct.comp B")]),
    ("early binder 6", 589656, [(1766461, "Quot.lift parent")]),
    ("Quot.lift parent", 1766461, [(1766479, "Quiver.Hom"),
                                     (9998477, "Quotient.lift proof"),
                                     (8038405, "binder 6")]),
):
    calls = [call for call, _ in children]
    verify_disjoint(calls)
    hierarchy.extend(entry(call, label, partition, rank)
                     for rank, (call, label) in enumerate(children, 1))
    hierarchy.append(residual(partition, int(frame(parent)["inclusive"]), calls))
write("heartbeat-subtree-hierarchy.tsv", hierarchy)
