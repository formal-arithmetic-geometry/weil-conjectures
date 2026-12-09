#!/usr/bin/env python3
"""Extract selected DefEq frames, direct children, and local reductions."""
import json
import sys

targets = {41, 194, 56065, 56066, 56069, 168024, 168025, 224323,
           224335, 224336, 224449, 224450, 224451, 224469, 224470,
           1119305, 1399037}
stack = []
for line in sys.stdin:
    event = json.loads(line)
    kind = event.get("event")
    if kind == "enter":
        stack.append({
            "call": event["call"], "parent": event["parent"],
            "head": event["left"], "right": event["right"],
            "hashes": [event["left_hash"], event["right_hash"]],
            "kind": event["child_kind"], "index": event["child_index"],
            "context": event["context"], "calls": 1,
            "cmp_ns": 0, "red_ns": 0, "children": [], "reductions": [],
        })
    elif kind == "reduction" and event["call"] in targets:
        stack[-1]["reductions"].append({k: event.get(k) for k in (
            "phase", "before_left", "after_left", "before_right",
            "after_right", "before_left_hash", "after_left_hash",
            "before_right_hash", "after_right_hash", "reduced_side", "exposed")})
    elif kind == "exit":
        frame = stack.pop()
        assert frame["call"] == event["call"]
        frame["cmp_ns"] += event["exclusive_ns"]
        frame["red_ns"] += event["reduction_ns"]
        frame["end"] = frame["call"] + frame["calls"] - 1
        frame["branch"] = event["initiating_branch"]
        frame["result"] = event["result"]
        if frame["call"] in targets:
            print(json.dumps(frame, separators=(",", ":")))
        if stack:
            parent = stack[-1]
            parent["calls"] += frame["calls"]
            parent["cmp_ns"] += frame["cmp_ns"]
            parent["red_ns"] += frame["red_ns"]
            if parent["call"] in targets:
                parent["children"].append({k: frame[k] for k in (
                    "call", "parent", "head", "right", "hashes", "kind",
                    "index", "calls", "cmp_ns", "red_ns", "end", "branch",
                    "result")})
