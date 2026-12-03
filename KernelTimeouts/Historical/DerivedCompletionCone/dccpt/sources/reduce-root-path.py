#!/usr/bin/env python3
"""Recover the target parent chain from the compressed Kernel event stream."""
import json
import sys

TARGET = 197548
entries = {}
for line in sys.stdin:
    row = json.loads(line)
    if row.get("event") != "enter" or row.get("root") != 1843:
        continue
    call = row["call"]
    entries[call] = row
    if call == TARGET:
        break

if TARGET not in entries:
    raise SystemExit("target call not present")

chain = []
call = TARGET
while call:
    row = entries.get(call)
    if row is None:
        raise SystemExit(f"missing parent call {call}")
    chain.append(row)
    call = row["parent"]

for row in reversed(chain):
    print(json.dumps(row, separators=(",", ":")))
