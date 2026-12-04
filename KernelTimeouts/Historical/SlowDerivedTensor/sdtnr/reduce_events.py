#!/usr/bin/env python3
"""Reduce a complete root JSONL stream using event IDs and parent IDs."""

import argparse
import heapq
import json
import sys


def scan():
    stack = []
    candidates = []
    eqs = []
    coverage = None
    exits = 0
    broken = 0
    for line in sys.stdin:
        e = json.loads(line)
        kind = e.get("event")
        if kind == "coverage":
            coverage = e
        elif kind == "enter":
            under_prop_eq = bool(stack and (stack[-1]["rhs_eq_ancestor"] or
                (stack[-1]["head"] == "Eq" and stack[-1]["kind"] == "proposition-type")))
            stack.append({
                "call": e["call"], "parent": e["parent"], "depth": e["depth"],
                "head": e["left"], "right": e["right"],
                "left_hash": e["left_hash"], "right_hash": e["right_hash"],
                "kind": e["child_kind"], "index": e["child_index"],
                "category": e["category"], "calls": 1, "cmp_ns": 0,
                "red_ns": 0, "children": [],
                "rhs_eq_ancestor": under_prop_eq,
            })
        elif kind == "exit":
            exits += 1
            if not stack or stack[-1]["call"] != e["call"]:
                broken += 1
                continue
            f = stack.pop()
            f["cmp_ns"] += e["exclusive_ns"]
            f["red_ns"] += e["reduction_ns"]
            f["end"] = f["call"] + f["calls"] - 1
            summary = {k: f[k] for k in ("call", "parent", "end", "depth", "head", "right",
                         "left_hash", "right_hash", "kind", "index", "category", "calls",
                         "cmp_ns", "red_ns")}
            if f["head"] == "Eq" and f["right"] == "Eq" and f["calls"] > 100000:
                eqs.append({**summary, "children": f["children"]})
            if f["rhs_eq_ancestor"] and f["head"] == "CategoryTheory.CategoryStruct.comp" \
                    and f["right"] == f["head"] and f["calls"] > 10000:
                heapq.heappush(candidates, (f["calls"], f["call"], summary))
                if len(candidates) > 200:
                    heapq.heappop(candidates)
            if stack:
                parent = stack[-1]
                parent["calls"] += f["calls"]
                parent["cmp_ns"] += f["cmp_ns"]
                parent["red_ns"] += f["red_ns"]
                if parent["head"] == "Eq" and parent["right"] == "Eq":
                    parent["children"].append(summary)
    print(json.dumps({"coverage": coverage, "exits": exits, "broken": broken,
                      "open": len(stack), "eqs": eqs,
                      "comp_candidates": [x[2] for x in sorted(candidates, reverse=True)]},
                     indent=2))


def partition(eq, carrier, lhs, rhs, first, second):
    rows = {k: {"calls": 0, "cmp_ns": 0, "red_ns": 0} for k in
            ("map_g", "map_f", "remaining_rhs", "lhs", "target_carrier",
             "eq_surrounding", "root_surrounding")}
    for line in sys.stdin:
        e = json.loads(line)
        if e.get("event") != "exit":
            continue
        call = e["call"]
        # Intervals are supplied as start:end pairs after the scan pass.
        def inside(bounds):
            lo, hi = bounds
            return lo <= call <= hi
        if inside(first):
            group = "map_g"
        elif inside(second):
            group = "map_f"
        elif inside(rhs):
            group = "remaining_rhs"
        elif inside(lhs):
            group = "lhs"
        elif inside(carrier):
            group = "target_carrier"
        elif inside(eq):
            group = "eq_surrounding"
        else:
            group = "root_surrounding"
        row = rows[group]
        row["calls"] += 1
        row["cmp_ns"] += e["exclusive_ns"]
        row["red_ns"] += e["reduction_ns"]
    print("group\tcalls\tcomparison_exclusive_ms\treduction_exclusive_ms")
    for group, row in rows.items():
        print(f"{group}\t{row['calls']}\t{row['cmp_ns']/1e6:.3f}\t{row['red_ns']/1e6:.3f}")


def bounds(s):
    lo, hi = s.split(":")
    return int(lo), int(hi)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("mode", choices=("scan", "partition"))
    parser.add_argument("--rhs", type=bounds)
    parser.add_argument("--eq", type=bounds)
    parser.add_argument("--carrier", type=bounds)
    parser.add_argument("--lhs", type=bounds)
    parser.add_argument("--first", type=bounds)
    parser.add_argument("--second", type=bounds)
    args = parser.parse_args()
    if args.mode == "scan":
        scan()
    else:
        partition(args.eq, args.carrier, args.lhs, args.rhs, args.first, args.second)
