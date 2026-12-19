#!/usr/bin/env python3
"""Validate focused DCC capture completeness and pinned-source replay identity."""

import json
import re
from pathlib import Path

round_dir = Path.home() / "wtl"


def rows(name):
    return [json.loads(line) for line in (round_dir / name).open()]


def keyed(records):
    return {(row["kind"], row["id"], row["block"], row["argument"]): row
            for row in records}


new = keyed(rows("comparison-block-index.jsonl"))
prior = keyed(rows("prior-comparison-index.jsonl") + rows("prior-composition-index.jsonl"))
origins = rows("origin-block-index.jsonl")
forward = rows("forward-block-index.jsonl")
reductions = rows("reduction-block-index.jsonl")
checks = []
for identity, block, argument in (("35", "LEFT", None), ("35", "RIGHT", None),
                                  ("35", "ARG_LEFT", "2"),
                                  ("35", "ARG_RIGHT", "2"),
                                  ("589679", "ARG_LEFT", "5"),
                                  ("589679", "ARG_RIGHT", "5"),
                                  ("589679", "ARG_LEFT", "6"),
                                  ("589679", "ARG_RIGHT", "6")):
    key = ("comparison", identity, block, argument)
    match = key in new and key in prior and new[key]["sha256"] == prior[key]["sha256"]
    checks.append((f"pinned-replay:{identity}:{block}:{argument or '-'}", str(match).lower(),
                   new[key]["sha256"] if key in new else "missing"))

for identity in ("35", "36", "44", "197548", "589656", "589679",
                 "1766345", "1766346", "1766459", "1766460", "1766461"):
    present = all(("comparison", identity, block, None) in new
                  for block in ("LEFT", "RIGHT", "LEFT_TYPE", "RIGHT_TYPE"))
    checks.append((f"comparison:{identity}:bilateral-types", str(present).lower(), ""))

origin_by_id = {}
for row in origins:
    origin_by_id.setdefault(row["id"], set()).add(row["block"])
for identity in ("1766346.14", "1766459.2"):
    present = {"BEFORE", "AFTER", "BEFORE_TYPE", "AFTER_TYPE"} <= origin_by_id.get(identity, set())
    checks.append((f"origin:{identity}:full-and-types", str(present).lower(), ""))

forward_by_id = {}
for row in forward:
    forward_by_id.setdefault(row["id"], set()).add(row["block"])
named = {row["event_id"] for row in rows("whisker-occurrences.jsonl")}
for identity in sorted(named):
    present = {"BEFORE", "AFTER", "BEFORE_TYPE", "AFTER_TYPE"} <= forward_by_id.get(identity, set())
    checks.append((f"forward:{identity}:full-and-types", str(present).lower(), ""))

root = re.search(r"RESV_ROOT root=1843 .*?result=(\w+)",
                 (round_dir / "dcc.err").read_text())
checks.append(("ordinary-root-1843-completed", str(root is not None and root.group(1) == "true").lower(),
               root.group(0) if root else "missing"))
wrapper = (round_dir / "wrapper.out").read_text()
checks.append(("wrapper-B2-result", str("RESULT cell=B2 root=true" in wrapper).lower(), ""))
checks.append(("origin-block-count", str(len(origins)), ""))
checks.append(("reduction-block-count", str(len(reductions)), ""))

with (round_dir / "VALIDATION.tsv").open("w") as stream:
    stream.write("check\tresult\tdetail\n")
    for key, result, detail in checks:
        stream.write(f"{key}\t{result}\t{detail}\n")
failed = [key for key, result, _ in checks if result == "false"]
print(len(checks), "checks", len(failed), "failed", failed)
