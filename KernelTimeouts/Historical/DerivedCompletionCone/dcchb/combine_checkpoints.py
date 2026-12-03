#!/usr/bin/env python3
"""Collect run-labelled Kernel checkpoint records without rewriting counters."""

import json
import sys
from pathlib import Path

root = Path(sys.argv[1])
output = Path(sys.argv[2])
runs = ["calibration", "baseline2", "budget-two", "budget-four", "timeout", "completed"]
runs += [f"matrix-{name}" for name in (
    "baseline", "all", "align_1", "align_2", "align_3", "align_6", "align_12",
    "only_1", "only_2", "only_3", "only_6", "only_12", "restored")]
runs += ["pairwise-align_1_3", "targeted"]
with output.open("w") as sink:
    for run in runs:
        source = root / "captures" / f"{run}-checkpoints.jsonl"
        if not source.exists():
            continue
        with source.open() as stream:
            for line in stream:
                event = json.loads(line)
                event["run"] = run
                sink.write(json.dumps(event, separators=(",", ":")) + "\n")
