#!/usr/bin/env python3
"""Add explicit branch and origin-edge status to each whisker occurrence."""

import json
from pathlib import Path

path = Path.home() / "wtl/whisker-occurrences.jsonl"
rows = [json.loads(line) for line in path.open()]
for row in rows:
    stack = {int(value) for value in row["parent_stack"].split(",")}
    direct = row["first_disappearance"] is not None
    row["occurrence_id"] = (f"{row['event_id']}/{row['phase']}/"
                            f"{row['name']}/{row['application_path']}")
    row["first_seen_event"] = row["event_id"]
    row["last_named_event"] = row["event_id"]
    row["type_before_block"] = {"archive": "named-forward-events.txt.zst",
                                "event_id": row["event_id"], "block": "BEFORE_TYPE"}
    row["type_after_block"] = {"archive": "named-forward-events.txt.zst",
                               "event_id": row["event_id"], "block": "AFTER_TYPE"}
    row["comparison_ancestry_comp_589679"] = 589679 in stack
    row["comparison_ancestry_map_589656"] = 589656 in stack
    row["concrete_implementation_reached"] = (
        "unresolved: applied lambda still projects a structure field"
        if direct and row["operation"] == "delta" else "unresolved")
    row["entered_CategoryStruct_comp"] = "unresolved"
    row["entered_Functor_mk_map"] = "unresolved"
    row["reached_Quot_lift"] = "unresolved"
    row["provenance_confidence"] = (
        "direct local before-to-after reduction; later origin unresolved" if direct else
        "direct occurrence in event; cross-event identity unresolved")
    if row["event_id"] == "1766459.2" and direct:
        row["next_recorded_event"] = "1766459.3 NatTrans.app delta"
        row["next_event_replacement_origin"] = "unresolved"
    elif row["event_id"] == "1766346.28" and "whiskerLeft" in row["name"]:
        row["next_recorded_event"] = "1766346.29 NatTrans field-0 projection"
        row["next_event_replacement_origin"] = "unresolved"
with path.open("w") as stream:
    for row in rows:
        stream.write(json.dumps(row, separators=(",", ":")) + "\n")
print(len(rows), "occurrence-phase rows")
