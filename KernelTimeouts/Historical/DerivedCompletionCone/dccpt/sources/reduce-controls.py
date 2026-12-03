#!/usr/bin/env python3
"""Reduce bounded DCC path and region logs without expanding archived Exprs."""
import csv
import json
import re
import subprocess
import sys
from pathlib import Path

root = Path(sys.argv[1])
archive = Path(sys.argv[2])
dest = root / "reduced"
dest.mkdir(exist_ok=True)
runs = ["baseline", "all", "align_1_3", "align_1", "align_3", "only_1", "only_3"]
fields = {0: "source", 1: "source_category", 2: "target", 3: "target_category",
          4: "obj", 5: "map", 6: "map_id", 7: "map_comp"}
region_re = re.compile(r"(\w+)=([^ ]+)")


def table(name, header, rows):
    with (dest / name).open("w", newline="") as f:
        writer = csv.writer(f, delimiter="\t", lineterminator="\n")
        writer.writerow(header)
        writer.writerows(rows)


paths = []
regions = []
summaries = []
for run in runs:
    path_file = archive / f"{run}-path.tsv.zst"
    if not path_file.exists() or path_file.stat().st_size == 0:
        continue
    with subprocess.Popen(["zstd", "-dc", str(path_file)], stdout=subprocess.PIPE,
                          text=True) as proc:
        entries = {int(r["call"]): r for r in csv.DictReader(proc.stdout, delimiter="\t")}
        if proc.wait():
            raise RuntimeError(path_file)
    observed = []
    err = root / ("early-binder.err" if run == "baseline" and
                  (root / "early-binder.err").exists() else f"{run}.err")
    if err.exists():
        for line in err.open(errors="replace"):
            if "DCC_PT_REGION " in line:
                observed.append(dict(region_re.findall(line.split("DCC_PT_REGION ", 1)[1].strip())))
    functors = [r for r in observed if r["kind"] == "functor"]
    functor = max(functors, key=lambda r: int(r["heartbeats"])) if functors else None
    if run == "baseline":
        functor_call = 197548
        functor_cost = 715427451
    else:
        functor_call = int(functor["call"]) if functor else None
        functor_cost = int(functor["heartbeats"]) if functor else None
    if functor_call:
        chain = []
        current = functor_call
        while current in entries:
            chain.append(entries[current])
            parent = int(entries[current]["parent"])
            if parent == 0:
                break
            current = parent
        chain.reverse()
    else:
        chain = [entries[1]] if 1 in entries else []
    for depth, r in enumerate(chain):
        paths.append([run, depth, r["call"], r["parent"], r["leftHead"],
                      r["rightHead"], r["leftHash"], r["rightHash"],
                      r["childKind"], r["childIndex"], r["reducedSide"],
                      r["exposed"], r["context"]])
    region_fields = [r for r in observed if r["kind"] == "field" and
                     functor_call and int(r["parent"]) == functor_call and
                     r["childKind"] == "argument"]
    for r in region_fields:
        idx = int(r["childIndex"])
        regions.append([run, r["call"], functor_call, idx, fields.get(idx, "?"),
                        r["leftHash"], r["rightHash"], r["structural"],
                        r["heartbeats"], r["start"], r["end"]])
    checkpoints = root / f"{run}-checkpoints.jsonl"
    totals = {}
    if checkpoints.exists():
        for line in checkpoints.open(errors="replace"):
            try:
                event = json.loads(line)
            except json.JSONDecodeError:
                continue
            if event.get("event") in ("final_defeq_start", "final_defeq_end", "target_exit"):
                totals[event["event"]] = int(event["counter"])
    final_cost = totals.get("final_defeq_end", 0) - totals.get("final_defeq_start", 0)
    summaries.append([run, entries.get(1, {}).get("leftHash", ""),
                      entries.get(1, {}).get("rightHash", ""),
                      totals.get("target_exit", ""), final_cost if final_cost > 0 else "",
                      functor_call or "", functor_cost or "", len(chain),
                      chain[1]["leftHead"] if len(chain) > 1 else "root-equal"])

table("root-to-functormk-path.tsv",
      ["run", "depth", "call", "parent", "left_head", "right_head", "left_hash",
       "right_hash", "child_kind", "child_index", "reduced_side", "exposed",
       "context_fingerprint"], paths)
table("functor-field-control-regions.tsv",
      ["run", "call", "functor_call", "argument", "field", "left_hash", "right_hash",
       "structural_equal", "heartbeats", "start", "end"], regions)
table("heartbeat-control-summary.tsv",
      ["run", "root_left_hash", "root_right_hash", "target_heartbeats",
       "final_defeq_heartbeats", "functor_call", "functor_heartbeats",
       "chain_length", "first_child_head"], summaries)
