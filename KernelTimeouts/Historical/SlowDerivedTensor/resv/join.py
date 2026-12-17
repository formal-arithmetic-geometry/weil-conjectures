#!/usr/bin/env python3
"""Join per-comparison costs with separately captured compact identities."""

import csv
import subprocess
import sys
from pathlib import Path

archive, analysis, target, cost_run, hash_run = map(str, sys.argv[1:6])
archive, analysis = Path(archive), Path(analysis)
stream = subprocess.Popen(
    ["zstd", "-dc", str(archive / f"{target}-hash-{hash_run}-hash.tsv.zst")],
    stdout=subprocess.PIPE, text=True)
identities = {}
for row in csv.DictReader(stream.stdout, delimiter="\t"):
    key = (row["root"], row["call"])
    if key in identities:
        raise ValueError(f"duplicate identity {key}")
    identities[key] = row
if stream.wait() != 0:
    raise ValueError("invalid identity stream")

source = analysis / f"{target}-hom-all.tsv"
destination = archive / f"{target}-cost-{cost_run}-complete.tsv.zst"
compress = subprocess.Popen(["zstd", "-q", "-T1", "-3", "-c"],
                            stdin=subprocess.PIPE, stdout=destination.open("wb"), text=True)
count = 0
with source.open(newline="") as f:
    reader = csv.DictReader(f, delimiter="\t")
    fields = reader.fieldnames + ["leftTypeHash", "rightTypeHash", "contextDigest",
                                 "contextCount", "contextIdentifiers"]
    writer = csv.DictWriter(compress.stdin, fieldnames=fields, delimiter="\t")
    writer.writeheader()
    for row in reader:
        key = (row["root"], row["call"])
        ident = identities.pop(key)
        if (row["leftHash"], row["rightHash"]) != (ident["leftHash"], ident["rightHash"]):
            raise ValueError(f"expression identity mismatch {key}")
        row.update({field: ident[field] for field in fields if field not in row})
        writer.writerow(row)
        count += 1
compress.stdin.close()
if compress.wait() != 0 or identities:
    raise ValueError(f"join failure, leftover={len(identities)}")
print(f"{target}: {count} complete rows -> {destination.name}")
