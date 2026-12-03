#!/usr/bin/env python3
"""Stream a compressed frame trace into exclusive-heartbeat ledgers."""

import csv
import heapq
import json
import subprocess
import sys
from bisect import bisect_right
from collections import Counter
from pathlib import Path

trace = Path(sys.argv[1])
out = Path(sys.argv[2])
out.mkdir(exist_ok=True)
selected_calls = {1, 1766479, 8038405, 9998477}
intervals = []
if len(sys.argv) > 3:
    for line in Path(sys.argv[3]).read_text().splitlines():
        if line.startswith("DCC_HB_CHILD_REGION "):
            values = dict(part.split("=", 1) for part in line.split() if "=" in part)
            if int(values["delta"]) >= 30000000:
                selected_calls.add(int(values["call"]))
                intervals.append({"call": int(values["call"]), "left_head": values["left"],
                                  "right_head": values["right"], "start": int(values["start"]),
                                  "end": int(values["end"]), "heartbeats": int(values["delta"]),
                                  "defeq_frames": 0, "whnf_frames": 0, "infer_frames": 0,
                                  "sum_frame_exclusive": 0})
intervals.sort(key=lambda r: r["start"])
interval_starts = [r["start"] for r in intervals]
selected = []
top = []
top_inclusive = []
groups = Counter()
operation = Counter()
status = Counter()
count = 0
exclusive_total = 0
root_inclusive_total = 0
bad = 0
proc = subprocess.Popen(["zstd", "-dc", str(trace)], stdout=subprocess.PIPE, text=True)
header = next(proc.stdout).rstrip("\n").split("\t")
for line in proc.stdout:
    parts = line.rstrip("\n").split("\t")
    if len(parts) != len(header):
        bad += 1
        continue
    row = dict(zip(header, parts))
    for key in ("frame", "parent", "defeqCall", "leftHash", "rightHash", "start", "end", "inclusive", "exclusive"):
        row[key] = int(row[key])
    count += 1
    exc = row["exclusive"]
    exclusive_total += exc
    if row["parent"] == 0:
        root_inclusive_total += row["inclusive"]
    group = (row["operation"], row["leftHead"], row["rightHead"])
    groups[group] += exc
    operation[row["operation"]] += exc
    status[row["status"]] += 1
    interval_idx = bisect_right(interval_starts, row["start"]) - 1
    if interval_idx >= 0 and row["end"] <= intervals[interval_idx]["end"]:
        region = intervals[interval_idx]
        region[f"{row['operation']}_frames"] += 1
        region["sum_frame_exclusive"] += exc
    if row["operation"] == "defeq" and (
        row["defeqCall"] in selected_calls - {1} or
        (row["defeqCall"] == 1 and row["leftHash"] == 1400702302 and row["rightHash"] == 2936456747)
    ):
        selected.append(row)
    rank = (exc, row["frame"])
    if len(top) < 100:
        heapq.heappush(top, (rank, row))
    elif rank > top[0][0]:
        heapq.heapreplace(top, (rank, row))
    inclusive_rank = (row["inclusive"], row["frame"])
    if len(top_inclusive) < 100:
        heapq.heappush(top_inclusive, (inclusive_rank, row))
    elif inclusive_rank > top_inclusive[0][0]:
        heapq.heapreplace(top_inclusive, (inclusive_rank, row))
if proc.wait() != 0:
    raise RuntimeError("zstd decompression failed")

with (out / "heartbeat-frame-ledger.tsv").open("w", newline="") as f:
    columns = ["selection", *header]
    writer = csv.DictWriter(f, fieldnames=columns, delimiter="\t")
    writer.writeheader()
    for _, row in sorted(top, reverse=True):
        writer.writerow({"selection": "top_exclusive", **row})
    for _, row in sorted(top_inclusive, reverse=True):
        writer.writerow({"selection": "top_inclusive", **row})
    for row in selected:
        writer.writerow({"selection": "selected_region_or_root", **row})

with (out / "heartbeat-frame-groups.tsv").open("w", newline="") as f:
    writer = csv.writer(f, delimiter="\t")
    writer.writerow(["operation", "left_head", "right_head", "exclusive_heartbeats"])
    for (kind, left, right), cost in groups.most_common(200):
        writer.writerow([kind, left, right, cost])

(out / "heartbeat-frame-coverage.json").write_text(json.dumps({
    "frames": count, "malformed_lines": bad,
    "sum_exclusive": exclusive_total,
    "sum_root_inclusive": root_inclusive_total,
    "operation_exclusive": operation,
    "status_counts": status,
    "selected": selected,
    "regions": intervals,
}, indent=2))
with (out / "heartbeat-region-frame-counts.tsv").open("w", newline="") as f:
    columns = list(intervals[0]) if intervals else ["call", "left_head", "right_head", "start", "end", "heartbeats", "defeq_frames", "whnf_frames", "infer_frames", "sum_frame_exclusive"]
    writer = csv.DictWriter(f, fieldnames=columns, delimiter="\t")
    writer.writeheader()
    writer.writerows(intervals)
