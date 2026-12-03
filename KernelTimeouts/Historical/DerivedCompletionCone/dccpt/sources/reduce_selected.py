#!/usr/bin/env python3
"""Split a compressed selected-expression stream by captured Kernel call."""

import csv
import hashlib
import re
import subprocess
import sys
from pathlib import Path

source = Path(sys.argv[1])
dest = Path(sys.argv[2])
dest.mkdir(parents=True, exist_ok=True)
reader = subprocess.Popen(["zstd", "-dc", str(source)], stdout=subprocess.PIPE)
writer = None
output = None
row = None
rows = []
ordinal = 0


def close_block():
    global writer, output, row
    if writer is None:
        return
    writer.stdin.close()
    if writer.wait() != 0:
        raise RuntimeError(f"zstd failed for {output.name}")
    output.close()
    row["compressed_bytes"] = (dest / row["file"]).stat().st_size
    row["sha256_uncompressed"] = row.pop("hash").hexdigest()
    rows.append(row)
    writer = None
    output = None
    row = None


for line in reader.stdout:
    if line.startswith(b"DCC_HB_SELECTED "):
        close_block()
        ordinal += 1
        header = line.decode("utf-8", "replace").strip()
        values = dict(re.findall(r"(\w+)=([^ ]+)", header))
        name = f"{ordinal:02d}-call-{values['call']}-{values['label']}.txt.zst"
        output = (dest / name).open("wb")
        writer = subprocess.Popen(["zstd", "-q", "-T1", "-c"], stdin=subprocess.PIPE, stdout=output)
        row = {"file": name, "ordinal": ordinal, "call": values["call"],
               "parent": values["parent"], "label": values["label"],
               "left_hash": values["leftHash"], "right_hash": values["rightHash"],
               "uncompressed_bytes": 0, "hash": hashlib.sha256(), "local_declarations": ""}
    if writer is None:
        continue
    writer.stdin.write(line)
    row["hash"].update(line)
    row["uncompressed_bytes"] += len(line)
    if line.startswith(b"LOCAL_CONTEXT_COUNT="):
        row["local_declarations"] = line.decode().strip().split("=", 1)[1]
close_block()
if reader.wait() != 0:
    raise RuntimeError("source decompression failed")
with (dest / "INDEX.tsv").open("w", newline="") as f:
    columns = ["ordinal", "call", "parent", "label", "left_hash", "right_hash",
               "local_declarations", "uncompressed_bytes", "compressed_bytes",
               "sha256_uncompressed", "file"]
    writer = csv.DictWriter(f, fieldnames=columns, delimiter="\t")
    writer.writeheader()
    writer.writerows(rows)
