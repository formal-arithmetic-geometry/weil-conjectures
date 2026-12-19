#!/usr/bin/env python3
"""Record every named whisker in the new selected DCC origin capture."""

import json
import subprocess
import sys
from pathlib import Path

home = Path.home()
sys.path.insert(0, str(home / "fwtr"))
from inspect_event import inspect  # noqa: E402

round_dir = home / "wtl"
archive = home / "wtl-archive"
index = [json.loads(line) for line in (round_dir / "origin-block-index.jsonl").open()]
meta = {(row["id"], row["block"]): row for row in index}
wanted = {(row["id"], row["block"]) for row in index
          if row["block"] in ("BEFORE", "AFTER") and
          any(row["named_whiskers"].values())}
reader = subprocess.Popen(["zstdcat", str(archive / "dcc-origin-events.txt.zst")],
                          stdout=subprocess.PIPE, text=True)
current = None
block = None
parts = []
parsed = {}
rows = []


def emit(event, blocks):
    if event is None:
        return
    before = blocks.get("BEFORE", {"whiskerRight_occurrence_paths": [],
                                   "whiskerLeft_occurrence_paths": []})
    after = blocks.get("AFTER", {"whiskerRight_occurrence_paths": [],
                                 "whiskerLeft_occurrence_paths": []})
    for phase, parsed_block in (("BEFORE", before), ("AFTER", after)):
        for family in ("Right", "Left"):
            entries = parsed_block[f"whisker{family}_occurrence_paths"]
            later = after[f"whisker{family}_occurrence_paths"]
            for entry in entries:
                vanished = phase == "BEFORE" and not any(
                    other["name"] == entry["name"] for other in later)
                block_meta = meta[(event["event"], phase)]
                stack = {int(value) for value in event["stack"].split(",")}
                rows.append({
                    "run": "WTL", "event_id": event["event"],
                    "parent_call": event["parent"], "parent_stack": event["stack"],
                    "side": event["side"], "operation": event["operation"],
                    "declaration_or_projection": event["declaration"],
                    "field": event["field"], "phase": phase,
                    "name": entry["name"], "head_path": entry["head_path"],
                    "application_path": entry["application_path"],
                    "first_seen_event": event["event"],
                    "last_named_event": event["event"],
                    "first_direct_disappearance": event["event"] if vanished else None,
                    "immediate_replacement": {"archive": "dcc-origin-events.txt.zst",
                                              "event_id": event["event"], "block": "AFTER",
                                              "sha256": meta[(event["event"], "AFTER")]["sha256"]}
                    if vanished and (event["event"], "AFTER") in meta else None,
                    "full_expression": {"archive": "dcc-origin-events.txt.zst",
                                        "event_id": event["event"], "block": phase,
                                        "sha256": block_meta["sha256"]},
                    "before_type": {"archive": "dcc-origin-events.txt.zst",
                                    "event_id": event["event"], "block": "BEFORE_TYPE"},
                    "after_type": {"archive": "dcc-origin-events.txt.zst",
                                   "event_id": event["event"], "block": "AFTER_TYPE"},
                    "comparison_ancestry_comp_589679": 589679 in stack,
                    "comparison_ancestry_map_589656": 589656 in stack,
                    "concrete_implementation_reached": "unresolved",
                    "entered_CategoryStruct_comp": "unresolved",
                    "entered_Functor_mk_map": "unresolved",
                    "reached_Quot_lift": "unresolved",
                    "provenance_confidence": (
                        "direct local reduction; later result origin unresolved" if vanished else
                        "direct event occurrence; cross-event identity unresolved"),
                })


for line in reader.stdout:
    if line.startswith("ORIGIN "):
        emit(current, parsed)
        current = dict(piece.split("=", 1) for piece in line.split()[1:] if "=" in piece)
        parsed = {}
        block = None
        continue
    if current is None:
        continue
    if line.endswith("_BEGIN\n"):
        block = line[:-7]
        parts = []
    elif block and line == block + "_END\n":
        key = (current["event"], block)
        if key in wanted:
            parsed[block] = inspect("".join(parts))
        block = None
        parts = []
    elif block and (current["event"], block) in wanted:
        parts.append(line)
emit(current, parsed)
if reader.wait() != 0:
    raise RuntimeError("origin stream failed")
destination = round_dir / "selected-origin-whiskers.jsonl"
with destination.open("w") as stream:
    for row in rows:
        stream.write(json.dumps(row, separators=(",", ":")) + "\n")
print(len(rows), "named occurrence-phase rows across",
      len({row["event_id"] for row in rows}), "events")
