#!/usr/bin/env python3
"""Copy only named DCC forward events and index each named occurrence."""

import json
import subprocess
from pathlib import Path

home = Path.home()
source_index = home / "kt/repo/KernelTimeouts/Historical/DerivedCompletionCone/fwtr/dcc-forward-ledger.jsonl"
source_archive = home / "fwtr-archive/dcc-forward-origin-events.txt.zst"
round_dir = home / "wtl"
archive = home / "wtl-archive"
rows = [json.loads(line) for line in source_index.open()]
named = [row for row in rows if any(row[f"whisker{side}_occurrence_paths"][phase]
         for side in ("Right", "Left") for phase in ("before", "after"))]
selected = {row["event_id"] for row in named} | {"1766346.29", "1766459.3"}

with (round_dir / "whisker-occurrences.jsonl").open("w") as stream:
    for row in named:
        for side in ("Right", "Left"):
            paths = row[f"whisker{side}_occurrence_paths"]
            before = paths["before"]
            after = paths["after"]
            for phase, entries in (("before", before), ("after", after)):
                for entry in entries:
                    event_id = row["event_id"]
                    event = {
                        "event_id": event_id, "phase": phase,
                        "name": entry["name"],
                        "head_path": entry["head_path"],
                        "application_path": entry["application_path"],
                        "parent_stack": row["parent_stack"],
                        "operation": row["operation"],
                        "declaration_or_projection": row["declaration_or_projection"],
                        "field": row["field"],
                        "first_disappearance": event_id if phase == "before" and
                        not any(x["name"] == entry["name"] and
                                x["application_path"] == entry["application_path"]
                                for x in after) else None,
                        "immediate_replacement_block": "AFTER" if phase == "before" and
                        not any(x["name"] == entry["name"] and
                                x["application_path"] == entry["application_path"]
                                for x in after) else None,
                        "complete_before_after_archive": "named-forward-events.txt.zst",
                        "selected_operand": "factor.right route context",
                        "replacement_to_comp": "unresolved",
                        "replacement_to_map": "unresolved",
                        "replacement_to_lift": "unresolved",
                    }
                    stream.write(json.dumps(event, separators=(",", ":")) + "\n")

reader = subprocess.Popen(["zstdcat", str(source_archive)], stdout=subprocess.PIPE)
destination = archive / "named-forward-events.txt.zst"
writer = subprocess.Popen(["zstd", "-q", "-T1", "-3", "-f", "-o", str(destination)],
                          stdin=subprocess.PIPE)
copying = False
for line in reader.stdout:
    if line.startswith(b"ORIGIN "):
        event_id = line.split()[1].split(b"=", 1)[1].decode()
        copying = event_id in selected
    if copying:
        writer.stdin.write(line)
writer.stdin.close()
if reader.wait() != 0 or writer.wait() != 0:
    raise RuntimeError("forward event extraction failed")
print(len(named), "named events", len(selected), "copied events", destination.stat().st_size)
