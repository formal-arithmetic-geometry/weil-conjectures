#!/usr/bin/env python3
"""Extract type, ancestry, and terminal samples from the non-baseline probe."""

import csv
import re
import subprocess
import sys
from pathlib import Path


type_source, event_source, output = map(Path, sys.argv[1:4])
output.mkdir(parents=True, exist_ok=True)


def lines(path):
    proc = subprocess.Popen(["zstd", "-dc", str(path)], stdout=subprocess.PIPE, text=True)
    for line in proc.stdout:
        yield line.rstrip("\n")
    assert proc.wait() == 0, path


types = []
row = None
for line in lines(type_source):
    if line.startswith("TYPE_EVENT "):
        if row:
            types.append(row)
        row = dict(re.findall(r"(\w+)=([^ ]+)", line))
    elif line.startswith("LEFT_TYPE_SKELETON "):
        row["left_type_skeleton"] = line.removeprefix("LEFT_TYPE_SKELETON ")
    elif line.startswith("RIGHT_TYPE_SKELETON "):
        row["right_type_skeleton"] = line.removeprefix("RIGHT_TYPE_SKELETON ")
if row:
    types.append(row)
assert len({(r["leftHash"], r["rightHash"]) for r in types}) == 3, len(types)
type_cols = ["call", "leftHash", "rightHash", "leftTypeHash", "rightTypeHash",
             "left_type_skeleton", "right_type_skeleton"]
with (output / "dominant-inferred-types.tsv").open("w", newline="") as f:
    writer = csv.DictWriter(f, type_cols, delimiter="\t")
    writer.writeheader()
    writer.writerows(types)

terminals = []
ancestry = []
for line in lines(event_source):
    parts = line.split("\t")
    if parts[0] == "TERMINAL":
        terminals.append(parts[1:])
    elif parts[0] == "ANCESTRY":
        ancestry.append(parts[1:])
with (output / "terminal-samples.tsv").open("w", newline="") as f:
    writer = csv.writer(f, delimiter="\t")
    writer.writerow(["region", "call", "parent", "major", "branch", "cache_hits",
                     "left_hash", "right_hash", "left_skeleton", "right_skeleton"])
    writer.writerows(terminals)
with (output / "comp-ancestry.tsv").open("w", newline="") as f:
    writer = csv.writer(f, delimiter="\t")
    writer.writerow(["call", "field_to_comp_path"])
    writer.writerows(ancestry)
print(f"type_pairs={len(types)} terminal_samples={len(terminals)} comp_ancestry={len(ancestry)}")
