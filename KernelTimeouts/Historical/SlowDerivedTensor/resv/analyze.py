#!/usr/bin/env python3
"""Reduce fresh root and homGroup captures without summing nested inclusive intervals."""

import csv
import json
import re
import subprocess
import sys
from collections import defaultdict
from pathlib import Path

archive = Path(sys.argv[1])
out = Path(sys.argv[2])
run = sys.argv[3] if len(sys.argv) > 3 else "1"
out.mkdir(parents=True, exist_ok=True)
targets = tuple(sys.argv[4].split(",")) if len(sys.argv) > 4 else ("sdt", "dcc")
root_re = re.compile(r"RESV_ROOT root=(\d+) leftHash=(\d+) rightHash=(\d+) hb=(\d+) calls=(\d+) wallNs=(\d+) startNs=(\d+) endNs=(\d+) maxDepth=(\d+) result=(\w+)")


def read_zstd(path):
    process = subprocess.Popen(["zstd", "-dc", str(path)], stdout=subprocess.PIPE, text=True)
    return process


def percentile(values, p):
    if not values:
        return None
    values = sorted(values)
    x = (len(values) - 1) * p
    lo = int(x)
    hi = min(lo + 1, len(values) - 1)
    return values[lo] + (values[hi] - values[lo]) * (x - lo)


def distribution(rows, field):
    values = [int(r[field]) for r in rows]
    return {"min": min(values), "p25": percentile(values, .25),
            "median": percentile(values, .5), "p75": percentile(values, .75),
            "p90": percentile(values, .9), "p95": percentile(values, .95),
            "p99": percentile(values, .99), "max": max(values)} if values else {}


def write_tsv(path, rows, fields):
    with path.open("w", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=fields, delimiter="\t", extrasaction="ignore")
        writer.writeheader()
        writer.writerows(rows)


def union_ns(intervals):
    result = 0
    end = 0
    for start, stop in sorted(intervals):
        if start >= end:
            result += stop - start
            end = stop
        elif stop > end:
            result += stop - end
            end = stop
    return result


def site(row):
    ancestors = []
    for part in row["parentPath"].split("/"):
        if ":" in part:
            call, head = part.split(":", 1)
            ancestors.append((call, head))
    lifts = [(call, head) for call, head in ancestors if "Quot.lift" in head or "Quotient.lift" in head]
    if lifts:
        call, head = lifts[0]
        return f"lift:{call}:{head}"
    maps = [(call, head) for call, head in ancestors if "Functor.map" in head or "NatTrans.app" in head]
    if maps:
        call, head = maps[0]
        return f"map:{call}:{head}"
    return "outside-map"


def family(row):
    args = row["argPairs"].split(",")
    return "/".join(args[:3]) if len(args) >= 3 else "unparsed"


all_summary = {}
for target in targets:
    roots = {}
    for line in (archive / f"{target}-cost-{run}.err").read_text().splitlines():
        match = root_re.search(line)
        if match:
            root, left, right, hb, calls, wall, start, end, depth, result = match.groups()
            if root in roots:
                raise ValueError(f"duplicate root {target}/{root}")
            roots[root] = dict(target=target, root=root, leftHash=left, rightHash=right,
                               rootHB=int(hb), rootCalls=int(calls), rootWallNs=int(wall),
                               startNs=int(start), endNs=int(end),
                               maxDepth=int(depth), result=result)
    if not roots:
        raise ValueError(f"no root records for {target}")

    proc = read_zstd(archive / f"{target}-cost-{run}-hom.tsv.zst")
    reader = csv.DictReader(proc.stdout, delimiter="\t")
    rows = []
    keys = set()
    for row in reader:
        key = (row["root"], row["call"])
        if key in keys:
            raise ValueError(f"duplicate hom event {target}/{key}")
        keys.add(key)
        row["target"] = target
        row["relativeMaxDepth"] = str(int(row["maxDepth"]) - int(row["depth"]))
        row["mapSite"] = site(row)
        row["family"] = family(row)
        rows.append(row)
    if proc.wait() != 0:
        raise ValueError(f"truncated hom stream for {target}")

    by_root = defaultdict(list)
    by_site = defaultdict(list)
    by_family = defaultdict(list)
    for row in rows:
        by_root[row["root"]].append(row)
        by_site[(row["root"], row["mapSite"])].append(row)
        by_family[(row["root"], row["family"])].append(row)

    hom_roots = len(by_root)
    root_rows = []
    for root, info in roots.items():
        group = by_root[root]
        hb = sum(int(r["disjointHB"]) for r in group)
        calls = sum(int(r["disjointCalls"]) for r in group)
        wall = sum(int(r["disjointNs"]) for r in group)
        root_rows.append(dict(**info, homOccurrences=len(group), homDisjointHB=hb,
                              otherRootHB=info["rootHB"] - hb, homDisjointCalls=calls,
                              otherRootCalls=info["rootCalls"] - calls,
                              homDisjointNs=wall, otherRootNs=info["rootWallNs"] - wall))
    root_rows.sort(key=lambda r: -r["rootHB"])

    def aggregates(grouping, kind):
        result = []
        for key, group in grouping.items():
            root, label = key
            result.append(dict(target=target, root=root, group=kind, label=label,
                               occurrences=len(group),
                               disjointHB=sum(int(r["disjointHB"]) for r in group),
                               disjointCalls=sum(int(r["disjointCalls"]) for r in group),
                               disjointNs=sum(int(r["disjointNs"]) for r in group),
                               hbDistribution=json.dumps(distribution(group, "disjointHB"), separators=(",", ":")),
                               wallDistributionNs=json.dumps(distribution(group, "disjointNs"), separators=(",", ":"))))
        return sorted(result, key=lambda r: -r["disjointHB"])

    aggregate_rows = aggregates(by_site, "site") + aggregates(by_family, "family")
    outliers = sorted(rows, key=lambda r: int(r["disjointHB"]), reverse=True)[:50]
    write_tsv(out / f"{target}-roots.tsv", root_rows, list(root_rows[0]))
    if rows:
        write_tsv(out / f"{target}-hom-all.tsv", rows, list(rows[0]))
        write_tsv(out / f"{target}-outliers.tsv", outliers, list(outliers[0]))
    if aggregate_rows:
        write_tsv(out / f"{target}-aggregates.tsv", aggregate_rows, list(aggregate_rows[0]))
    all_summary[target] = dict(roots=len(roots), homOccurrences=len(rows),
                               homRoots=hom_roots, rootRows=root_rows,
                               rootSumNs=sum(r["rootWallNs"] for r in root_rows),
                               rootUnionNs=union_ns((r["startNs"], r["startNs"] + r["rootWallNs"]) for r in root_rows),
                               disjointHBDistribution=distribution(rows, "disjointHB"),
                               disjointWallNsDistribution=distribution(rows, "disjointNs"),
                               topSites=aggregates(by_site, "site")[:20],
                               topFamilies=aggregates(by_family, "family")[:20])
    (out / f"{target}-summary.json").write_text(json.dumps(all_summary[target], indent=2) + "\n")

(out / "summary.json").write_text(json.dumps(all_summary, indent=2) + "\n")
print(json.dumps({target: {"roots": x["roots"], "homOccurrences": x["homOccurrences"],
                           "homRoots": x["homRoots"]} for target, x in all_summary.items()}, indent=2))
