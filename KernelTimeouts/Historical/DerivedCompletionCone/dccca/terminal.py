#!/usr/bin/env python3
"""Extract bounded baseline-compatible terminal samples from a field capture."""

import csv
import subprocess
import sys
from collections import Counter
from pathlib import Path


source, output = map(Path, sys.argv[1:3])
output.parent.mkdir(parents=True, exist_ok=True)
proc = subprocess.Popen(["zstd", "-dc", str(source)], stdout=subprocess.PIPE, text=True)
rows = []
for line in proc.stdout:
    if line.startswith("TERMINAL\t"):
        rows.append(line.rstrip("\n").split("\t")[1:])
assert proc.wait() == 0
with output.open("w", newline="") as f:
    writer = csv.writer(f, delimiter="\t")
    writer.writerow(["region", "call", "parent", "major", "branch", "cache_hits",
                     "left_hash", "right_hash", "left_skeleton", "right_skeleton"])
    writer.writerows(rows)
print("samples", len(rows), "branches", dict(Counter((r[3], r[4], r[5]) for r in rows)))
