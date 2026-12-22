#!/usr/bin/env python3
"""Reconcile all DCC map homGroup parent/child costs from frozen ledgers."""

import csv
import json
from collections import Counter, defaultdict
from pathlib import Path

home = Path.home()


def rows(path):
    with path.open(newline="") as stream:
        yield from csv.DictReader(stream, delimiter="\t")


events = {int(row["call"]): row for row in rows(home / "hgeq/events.tsv")}
kinds = {int(row["call"]): row["category"] for row in rows(home / "hgeq/event-kinds.tsv")}
ledger = {
    int(row["call"]): row
    for row in rows(home / "hgpf/dcc-parent-ledger.tsv")
    if row["root"] == "1843" and int(row["call"]) in events
}
children = defaultdict(list)
for row in rows(home / "qlhg/dcc-nested-edges.tsv"):
    if row["root"] == "1843":
        parent, child = int(row["parentCall"]), int(row["childCall"])
        if parent in events and child in events:
            children[parent].append(child)

outer = [call for call in events if kinds[call] == "outer Sheaf"]
functor = [call for call in events if kinds[call] == "functor"]
base = [call for call in events if kinds[call] == "base ModuleCat"]
assert (len(outer), len(functor), len(base)) == (272, 272, 816)
functor_counts = Counter(sum(kinds[c] == "functor" for c in children[p]) for p in outer)
assert functor_counts == {1: 272}, functor_counts


def hb(call, field):
    return int(ledger[call][field])


outer_only = sum(hb(c, "disjointHB") for c in outer)
functor_inclusive = sum(hb(c, "inclusiveHB") for c in functor)
functor_only = sum(hb(c, "disjointHB") for c in functor)
base_total = sum(hb(c, "disjointHB") for c in base)
outer_inclusive = sum(hb(c, "inclusiveHB") for c in outer)
all_disjoint = sum(hb(c, "disjointHB") for c in events)
assert outer_inclusive == outer_only + functor_inclusive == all_disjoint
assert functor_inclusive == functor_only + base_total
assert all(hb(p, "inclusiveHB") == hb(p, "disjointHB") +
           sum(hb(c, "inclusiveHB") for c in children[p]) for p in outer)
assert all(sum(kinds[c] == "base ModuleCat" for c in children[p]) == 3 for p in functor)

sample = (1766769, 1784688, 1789986)
result = {
    "events": len(events), "outer": len(outer), "functor": len(functor), "base": len(base),
    "outer_with_exactly_one_functor": functor_counts[1],
    "outer_inclusive_hb": outer_inclusive, "outer_only_hb": outer_only,
    "nested_functor_inclusive_hb": functor_inclusive,
    "functor_only_hb": functor_only, "nested_base_hb": base_total,
    "nested_functor_share_percent": 100 * functor_inclusive / outer_inclusive,
    "outer_only_share_percent": 100 * outer_only / outer_inclusive,
    "sample_outer": {"call": sample[0], "inclusiveHB": hb(sample[0], "inclusiveHB"),
                     "disjointHB": hb(sample[0], "disjointHB"), "children": children[sample[0]]},
    "sample_functor": {"call": sample[1], "inclusiveHB": hb(sample[1], "inclusiveHB"),
                       "disjointHB": hb(sample[1], "disjointHB"), "children": children[sample[1]]},
    "sample_base": {"call": sample[2], "inclusiveHB": hb(sample[2], "inclusiveHB"),
                    "disjointHB": hb(sample[2], "disjointHB")},
}
print(json.dumps(result, indent=2))
