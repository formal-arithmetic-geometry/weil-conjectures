#!/usr/bin/env python3
"""Summarize large DefEq frames from a complete event stream."""
import json
import sys

stack = []
large = []
for line in sys.stdin:
    event = json.loads(line)
    if event.get("event") == "enter":
        stack.append({
            "call": event["call"], "parent": event["parent"],
            "head": event["left"], "right": event["right"],
            "hashes": [event["left_hash"], event["right_hash"]],
            "kind": event["child_kind"], "index": event["child_index"],
            "calls": 1, "cmp": 0, "red": 0, "children": [],
        })
    elif event.get("event") == "exit":
        frame = stack.pop()
        assert frame["call"] == event["call"]
        frame["cmp"] += event["exclusive_ns"]
        frame["red"] += event["reduction_ns"]
        frame["end"] = frame["call"] + frame["calls"] - 1
        if frame["calls"] >= 100000:
            large.append(frame)
        if stack:
            parent = stack[-1]
            parent["calls"] += frame["calls"]
            parent["cmp"] += frame["cmp"]
            parent["red"] += frame["red"]
            if frame["calls"] >= 100000 or parent["call"] in (1, 2):
                parent["children"].append({k: frame[k] for k in (
                    "call", "parent", "head", "right", "kind", "index",
                    "calls", "cmp", "red", "end", "hashes")})

for frame in sorted(large, key=lambda x: x["calls"], reverse=True):
    frame["cmp"] = round(frame["cmp"] / 1e6, 3)
    frame["red"] = round(frame["red"] / 1e6, 3)
    for child in frame["children"]:
        child["cmp"] = round(child["cmp"] / 1e6, 3)
        child["red"] = round(child["red"] / 1e6, 3)
    print(json.dumps(frame, separators=(",", ":")))
