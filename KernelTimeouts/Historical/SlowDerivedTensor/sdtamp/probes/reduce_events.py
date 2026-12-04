#!/usr/bin/env python3
"""Reduce observer anatomy lines to a path-neutral TSV summary.

The reducer is intentionally observational: it parses already captured
`ANATOMY` records and never changes the kernel or rewrites expressions.
"""

from __future__ import annotations

import argparse
import re
from pathlib import Path

ROOT = re.compile(r"^ANATOMY root=(\d+) mode=(\w+) .*?calls=(\d+).*?comparison_exclusive_ms=([0-9.]+) reduction_exclusive_ms=([0-9.]+)")
BRANCH = re.compile(r"^ANATOMY branch=([^ ]+) calls=(\d+) comparison_exclusive_ms=([0-9.]+) reduction_exclusive_ms=([0-9.]+)")
TRANS = re.compile(r"^ANATOMY transition=([^ ]+) calls=(\d+) exclusive_ms=([0-9.]+) reduction_ms=([0-9.]+)")


def reduce_file(source: Path, output: Path) -> None:
    rows = ["kind\tname\tcalls\tcomparison_ms\treduction_ms"]
    for line in source.read_text(errors="replace").splitlines():
        match = ROOT.match(line)
        if match:
            rows.append("\t".join(("root", match.group(2), match.group(3), match.group(4), match.group(5))))
            continue
        match = BRANCH.match(line)
        if match:
            rows.append("\t".join(("branch", match.group(1), match.group(2), match.group(3), match.group(4))))
            continue
        match = TRANS.match(line)
        if match:
            rows.append("\t".join(("transition", match.group(1), match.group(2), match.group(3), match.group(4))))
    output.write_text("\n".join(rows) + "\n")


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("source", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    reduce_file(args.source, args.output)


if __name__ == "__main__":
    main()
