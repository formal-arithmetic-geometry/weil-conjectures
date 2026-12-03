#!/usr/bin/env python3
"""Join stage substitution identities to separate Kernel domain checks."""
import csv
import re
import sys
from pathlib import Path

stage, probe, output = map(Path, sys.argv[1:4])
stage_re = re.compile(r"DCC_FU_DOMAIN stage=post index=(\d+) equal=(\w+) valueHash=(\d+) typeHash=(\d+)")
probe_re = re.compile(r"DCC_PT_PROVIDER_DOMAIN index=(\d+) valueHash=(\d+) declaredHash=(\d+) structural=(\w+) kernelDefEq=([\w-]+) valueArgHash=(\d+) declaredArgHash=(\d+)")
stage_rows = {int(m[1]): m.groups() for line in stage.open() if (m := stage_re.search(line))}
probe_rows = {int(m[1]): m.groups() for line in probe.open() if (m := probe_re.search(line))}
if set(stage_rows) != set(range(10)) or set(probe_rows) != set(range(10)):
    raise ValueError(f"missing provider domain: stage={sorted(stage_rows)} probe={sorted(probe_rows)}")

with output.open("w", newline="") as f:
    writer = csv.writer(f, delimiter="\t", lineterminator="\n")
    writer.writerow(["argument", "stage_structural_equal", "stage_value_hash",
                     "stage_declared_hash", "probe_structural_equal", "kernel_defeq",
                     "probe_value_hash", "probe_declared_hash", "value_argument_hash",
                     "declared_argument_hash"])
    for i in range(10):
        _, stage_equal, stage_left, stage_right = stage_rows[i]
        _, probe_left, probe_right, probe_equal, defeq, value_arg, declared_arg = probe_rows[i]
        writer.writerow([i, stage_equal, stage_left, stage_right, probe_equal,
                         defeq, probe_left, probe_right, value_arg, declared_arg])
