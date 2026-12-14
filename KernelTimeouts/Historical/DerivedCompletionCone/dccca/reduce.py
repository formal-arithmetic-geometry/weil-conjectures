#!/usr/bin/env python3
"""Reduce a bounded DCC field observer capture without replaying child pairs."""

import csv
import json
import subprocess
import sys
from collections import Counter, defaultdict
from pathlib import Path


source, output = map(Path, sys.argv[1:3])
output.mkdir(parents=True, exist_ok=True)
events = []
args = defaultdict(list)
operands = []
terminals = []
ancestry = []
proc = subprocess.Popen(["zstd", "-dc", str(source)], stdout=subprocess.PIPE, text=True)
for line in proc.stdout:
    parts = line.rstrip("\n").split("\t")
    if parts[0] == "EVENT":
        events.append(dict(zip(
            ["tag", "region", "call", "parent", "calls", "left", "right",
             "left_hash", "right_hash", "start", "end", "heartbeats", "pair_id",
             "branch", "child_kind", "parent_head", "child_index", "cache_hits",
             "exclusive_heartbeats"], parts)))
    elif parts[0] == "ARG":
        args[int(parts[1])].append(parts)
    elif parts[0] == "OPERAND":
        operands.append(parts)
    elif parts[0] == "TERMINAL":
        terminals.append(parts[1:])
    elif parts[0] == "ANCESTRY":
        ancestry.append(parts[1:])
    else:
        raise ValueError(parts[0])
assert proc.wait() == 0
for e in events:
    for key in ("region", "call", "parent", "calls", "left_hash", "right_hash",
                "start", "end", "heartbeats", "pair_id", "child_index",
                "cache_hits", "exclusive_heartbeats"):
        e[key] = int(e[key])


def write_tsv(name, rows, columns):
    with (output / name).open("w", newline="") as f:
        writer = csv.DictWriter(f, columns, delimiter="\t", extrasaction="ignore")
        writer.writeheader()
        writer.writerows(rows)


event_cols = list(events[0])
write_tsv("observer-events.tsv", sorted(events, key=lambda x: x["call"]), event_cols)
with (output / "operand-skeletons.tsv").open("w", newline="") as f:
    writer = csv.writer(f, delimiter="\t")
    writer.writerow(["call", "side", "bounded_expr_skeleton"])
    writer.writerows(parts[1:] for parts in operands)
if terminals:
    with (output / "terminal-samples.tsv").open("w", newline="") as f:
        writer = csv.writer(f, delimiter="\t")
        writer.writerow(["region", "call", "parent", "major", "branch", "cache_hits",
                         "left_hash", "right_hash", "left_skeleton", "right_skeleton"])
        writer.writerows(terminals)
if ancestry:
    with (output / "comp-ancestry.tsv").open("w", newline="") as f:
        writer = csv.writer(f, delimiter="\t")
        writer.writerow(["call", "field_to_comp_path"])
        writer.writerows(ancestry)

by_call = {e["call"]: e for e in events}
partitions = []
for parent_call in (589656, 14506855, 15290999, 27835600):
    parent = by_call[parent_call]
    candidates = [e for e in events if e["region"] == parent["region"]
                  and e["call"] != parent_call and e["start"] >= parent["start"]
                  and e["end"] <= parent["end"] and e["heartbeats"] >= 1000000]
    selected = [by_call[c] for c in (15290999, 27835600)] if parent_call == 14506855 else []
    for e in sorted(candidates, key=lambda x: x["heartbeats"], reverse=True):
        if all(e["end"] <= s["start"] or s["end"] <= e["start"] for s in selected):
            selected.append(e)
    used = sum(e["heartbeats"] for e in selected)
    assert used <= parent["heartbeats"]
    for e in sorted(selected, key=lambda x: x["start"]):
        partitions.append({"parent": parent_call, "call": e["call"], "parent_call": e["parent"],
                           "head": e["left"], "heartbeats": e["heartbeats"],
                           "recursive_calls": e["calls"], "branch": e["branch"],
                           "left_hash": e["left_hash"], "right_hash": e["right_hash"],
                           "class": "same-root disjoint child"})
    partitions.append({"parent": parent_call, "call": "residual", "parent_call": "",
                       "head": "all other work", "heartbeats": parent["heartbeats"] - used,
                       "recursive_calls": "", "branch": "", "left_hash": "",
                       "right_hash": "", "class": "same-root residual"})
write_tsv("cost-partitions.tsv", partitions,
          ["parent", "call", "parent_call", "head", "heartbeats", "recursive_calls",
           "branch", "left_hash", "right_hash", "class"])

comps = [e for e in events if e["left"] == "CategoryTheory.CategoryStruct.comp"
         and e["right"] == "CategoryTheory.CategoryStruct.comp"]
census = []
clusters = defaultdict(list)
cluster_ids = {}
for e in sorted(comps, key=lambda x: x["call"]):
    argrows = args[e["call"]]
    assert argrows
    signature = ";".join(f"{p[2]}:{p[3]}|{p[4]}:{p[7]}" for p in argrows)
    key = (e["region"], e["parent_head"], e["child_kind"],
           e["child_index"], signature)
    if key not in cluster_ids:
        cluster_ids[key] = "C" + str(len(cluster_ids) + 1)
    clusters[key].append(e)
    census.append({**e, "cluster": cluster_ids[key], "argument_signature": signature,
                   "argument_hash_pairs": ";".join(f"{p[2]}:{p[5]}/{p[6]}" for p in argrows)})
write_tsv("obligation-census.tsv", census, event_cols +
          ["cluster", "argument_signature", "argument_hash_pairs"])
cluster_rows = []
for key, members in clusters.items():
    multiplicities = Counter(e["pair_id"] for e in members)
    cluster_rows.append({"cluster": cluster_ids[key], "region": key[0],
                         "parent_head": key[1], "child_kind": key[2],
                         "child_index": key[3], "argument_signature": key[4],
                         "events": len(members), "distinct_exact_pairs": len(multiplicities),
                         "repeated_pair_events": sum(n - 1 for n in multiplicities.values()),
                         "max_multiplicity": max(multiplicities.values()),
                         "max_inclusive_heartbeats": max(e["heartbeats"] for e in members),
                         "first_call": members[0]["call"]})
write_tsv("obligation-clusters.tsv", cluster_rows, list(cluster_rows[0]))

pair_counts = Counter(e["pair_id"] for e in comps)
summary = {"logged_events": len(events), "comp_events": len(comps),
           "distinct_exact_comp_pairs": len(pair_counts),
           "repeated_comp_events": sum(n - 1 for n in pair_counts.values()),
           "max_pair_multiplicity": max(pair_counts.values()),
           "comp_events_by_region": dict(Counter(e["region"] for e in comps)),
           "comp_branch_counts": dict(Counter(e["branch"] for e in comps)),
           "comp_cache_hit_events": sum(bool(e["cache_hits"]) for e in comps),
           "census_capped": any(e["pair_id"] == 0 for e in comps)}
(output / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
print(json.dumps(summary, indent=2))
