#!/usr/bin/env python3
"""Reduce bounded DCC observer logs into reviewable tabular evidence."""

import argparse
import csv
import hashlib
import io
import json
import re
import subprocess
from pathlib import Path


CELLS = (
    "inline-mismatched",
    "inline-aligned",
    "abbrev-mismatched",
    "abbrev-aligned",
    "def-mismatched",
    "def-aligned",
    "reducible-mismatched",
    "reducible-aligned",
    "one-sided-def-mismatched",
)


def fields(line):
    return dict(re.findall(r"([A-Za-z][A-Za-z0-9]*)=([^\s]+)", line))


def tsv(path, headings, rows):
    with path.open("w") as out:
        out.write("\t".join(headings) + "\n")
        for row in rows:
            out.write("\t".join(str(row.get(key, "")) for key in headings) + "\n")


def digest(path):
    sha = hashlib.sha256()
    with path.open("rb") as source:
        for chunk in iter(lambda: source.read(1024 * 1024), b""):
            sha.update(chunk)
    return sha.hexdigest()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("capture", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)

    summary = []
    decisions = []
    regions = []
    paths = []
    for cell in ("production-decision", "production-identity", "replay-baseline", *CELLS):
        log = args.capture / f"{cell}.err"
        if not log.exists():
            continue
        root = {}
        time = {}
        for line in log.read_text(errors="replace").splitlines():
            if line.startswith("DCC_NS_REPLAY_ROOT "):
                root = fields(line)
            elif line.startswith("DCC_NS_DELTA "):
                decisions.append({"cell": cell, "event": line.removeprefix("DCC_NS_DELTA ")})
            elif line.startswith("DCC_PT_REGION "):
                event = fields(line)
                if event.get("kind") in {"functor", "map", "map_comp", "comp"}:
                    event["cell"] = cell
                    regions.append(event)
            elif "Elapsed (wall clock) time" in line:
                time["wall"] = line.rsplit(": ", 1)[-1]
            elif "Maximum resident set size" in line:
                time["peakRSSkB"] = line.rsplit(": ", 1)[-1]
            elif "Exit status" in line:
                time["exitStatus"] = line.rsplit(": ", 1)[-1]

        events = args.capture / f"{cell}-checkpoints.jsonl"
        task = {}
        if events.exists():
            for line in events.open():
                try:
                    record = json.loads(line)
                except json.JSONDecodeError:
                    continue
                if "ns_replay_entry" in line or "ns_replay_exit" in line or "target_exit" in line:
                    task = record
        summary.append({"cell": cell, **root, **time,
                        "taskEvent": task.get("event", ""),
                        "taskId": task.get("task", "")})

        path_prefix = "production" if cell == "production-decision" else cell
        compressed_path = args.capture.parent / "dcc-ns-archive" / f"{path_prefix}-path.tsv.zst"
        if compressed_path.exists() and compressed_path.stat().st_size:
            capture = subprocess.run(["zstd", "-dc", str(compressed_path)],
                                     check=True, capture_output=True, text=True)
            for row in csv.DictReader(io.StringIO(capture.stdout), delimiter="\t"):
                paths.append({"cell": cell, **row})

    tsv(args.output / "heartbeat-summary.tsv",
        ("cell", "leftHash", "rightHash", "start", "end", "heartbeats", "maximum",
         "calls", "result", "branch", "wall", "peakRSSkB", "exitStatus", "taskEvent", "taskId"),
        summary)
    tsv(args.output / "lazy-delta-decisions.tsv", ("cell", "event"), decisions)
    tsv(args.output / "selected-regions.tsv",
        ("cell", "kind", "call", "parent", "left", "right", "leftHash", "rightHash",
         "childKind", "childIndex", "start", "end", "heartbeats"), regions)
    tsv(args.output / "comparison-paths.tsv",
        ("cell", "call", "parent", "depth", "leftHead", "rightHead", "leftHash",
         "rightHash", "childKind", "childIndex", "reducedSide", "exposed", "context"), paths)

    cells = {}
    instance_rows = []
    validation = args.capture / "replay-validation.out"
    if validation.exists():
        pending_cell = None
        for line in validation.open(errors="replace"):
            if line.startswith("CELL cell="):
                pending_cell = line
            elif line.startswith("VALID cell="):
                if pending_cell is not None:
                    record = fields(pending_cell)
                    cells[record["cell"]] = record
                    pending_cell = None
                record = fields(line)
                cells.setdefault(record["cell"], {}).update(record)
            elif pending_cell is not None:
                pending_cell += line
            elif line.startswith(("PRODUCTION_M_ARG ", "PRODUCTION_OWN_M_ARG ",
                                  "REPLAY_INSTANCE ", "PRODUCTION_ACTUAL ")):
                instance_rows.append({"event": line.split(" ", 1)[0], **fields(line)})
    tsv(args.output / "matrix-validation.tsv",
        ("cell", "leftHash", "rightHash", "structural", "leftOneStep", "rightOneStep",
         "leftIndex", "rightIndex", "leftRoot", "rightRoot"), cells.values())
    tsv(args.output / "one-step-wrapper-expansion.tsv",
        ("cell", "leftOneStep", "rightOneStep", "inlineLeftHash", "inlineRightHash"),
        cells.values())
    tsv(args.output / "instance-pairs.tsv",
        ("event", "index", "inferredHash", "declaredHash", "fixedHash",
         "alignedInContextHash", "ownInferredHash", "fixedActualHash", "originalEqual",
         "equalsInferredM", "equalsDeclaredM", "fixedEqualsInferred",
         "fixedEqualsDeclared", "equal", "fixedEqualsOwnInferred",
         "ownInferredEqualsBaselineInferred", "ownInferredEqualsBaselineDeclared"),
        instance_rows)

    phase_events = {}
    checkpoint = args.capture / "production-identity-checkpoints.jsonl"
    if not checkpoint.exists():
        checkpoint = args.capture / "production-decision-checkpoints.jsonl"
    if checkpoint.exists():
        for line in checkpoint.open():
            record = json.loads(line)
            if record.get("event") in {"target_entry", "type_start", "type_end",
                                       "value_start", "value_end", "final_defeq_start",
                                       "final_defeq_end", "target_exit"}:
                phase_events[record["event"]] = record
    phases = []
    for phase, start, end in (("type", "type_start", "type_end"),
                              ("value", "value_start", "value_end"),
                              ("final_defeq", "final_defeq_start", "final_defeq_end"),
                              ("target", "target_entry", "target_exit")):
        if start in phase_events and end in phase_events:
            left, right = phase_events[start], phase_events[end]
            phases.append({"phase": phase, "start": left["counter"],
                           "end": right["counter"],
                           "heartbeats": right["counter"] - left["counter"],
                           "maximum": left["maximum"], "task": left["task"],
                           "status": right.get("detail") or "complete"})
    tsv(args.output / "declaration-phases.tsv",
        ("phase", "start", "end", "heartbeats", "maximum", "task", "status"), phases)

    captures = []
    for scope, directory in (("archive", args.capture.parent / "dcc-ns-archive"),
                             ("published", args.output)):
        for path in sorted(directory.iterdir()):
            if path.is_file() and path.name != "CAPTURE-SHA256.tsv":
                captures.append({"scope": scope, "file": path.name,
                                 "bytes": path.stat().st_size, "sha256": digest(path)})
    tsv(args.output / "CAPTURE-SHA256.tsv", ("scope", "file", "bytes", "sha256"), captures)


if __name__ == "__main__":
    main()
