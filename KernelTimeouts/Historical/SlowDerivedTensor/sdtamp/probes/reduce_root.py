#!/usr/bin/env python3
"""Reduce a root-filtered JSONL observer stream without retaining the call tree."""

import heapq
import json
import sys


def classify(event):
    left, right = event["left"], event["right"]
    if left == right == "DerivedCategory.monoidalCategoryOfMonoidalClosedBraidedCategory":
        return "P2-provider"
    if left.endswith("realInlineCone._proof_12") and right == "DerivedCategory.hasDerivedMonoidalCategory":
        return "P3-proof"
    if left.endswith("realInlineCone._proof_1") and right.endswith("hasSheafify_of_essentiallySmall"):
        return "P1-proof"
    return None


def main():
    stack = []
    top = []
    matches = []
    exclusive = {}
    counts = {}
    event_counts = {}
    coverage = None
    root = None
    broken = 0
    for line in sys.stdin.buffer:
        event = json.loads(line)
        kind = event.get("event")
        event_counts[kind] = event_counts.get(kind, 0) + 1
        if kind == "coverage":
            coverage = event
            continue
        if kind == "enter":
            group = classify(event)
            frame = {
                "call": event["call"], "parent": event["parent"],
                "depth": event["depth"], "left": event["left"], "right": event["right"],
                "left_hash": event["left_hash"], "right_hash": event["right_hash"],
                "context": event["context"], "child_kind": event["child_kind"],
                "child_index": event["child_index"], "group": group,
                "owner": group or (stack[-1]["owner"] if stack else "residual"),
                "calls": 1, "ns": 0,
            }
            stack.append(frame)
            continue
        if kind != "exit":
            continue
        if not stack or stack[-1]["call"] != event["call"]:
            broken += 1
            continue
        frame = stack.pop()
        own_ns = event["exclusive_ns"] + event["reduction_ns"]
        frame["ns"] += own_ns
        owner = frame["owner"]
        exclusive[owner] = exclusive.get(owner, 0) + own_ns
        counts[owner] = counts.get(owner, 0) + 1
        if frame["group"]:
            matches.append({key: frame[key] for key in (
                "call", "parent", "depth", "left", "right", "left_hash",
                "right_hash", "context", "child_kind", "child_index", "group", "calls", "ns")})
        item = (frame["ns"], frame["call"], id(frame), {key: frame[key] for key in (
            "call", "parent", "depth", "left", "right", "left_hash", "right_hash",
            "context", "child_kind", "child_index", "calls", "ns")})
        if len(top) < 100:
            heapq.heappush(top, item)
        elif item[:2] > top[0][:2]:
            heapq.heapreplace(top, item)
        if stack:
            stack[-1]["calls"] += frame["calls"]
            stack[-1]["ns"] += frame["ns"]
        else:
            root = frame
    result = {
        "coverage": coverage,
        "event_counts": event_counts,
        "unclosed_frames": len(stack),
        "non_lifo_exits": broken,
        "root": {key: root[key] for key in ("call", "calls", "ns", "left_hash", "right_hash")}
        if root else None,
        "exclusive_regions": {group: {"calls": counts[group], "ns": value}
                              for group, value in exclusive.items()},
        "matched_entries": matches,
        "top_inclusive_calls": [item[3] for item in sorted(top, reverse=True)],
    }
    json.dump(result, sys.stdout, indent=2)
    sys.stdout.write("\n")


if __name__ == "__main__":
    main()
