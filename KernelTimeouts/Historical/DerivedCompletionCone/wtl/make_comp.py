#!/usr/bin/env python3
"""Publish complete untruncated compact renders of both composition factors."""

import subprocess
from pathlib import Path

home = Path.home()
round_dir = home / "wtl"
archive = home / "wtl-archive"
for side in ("left", "right"):
    parts = [f"# DCC composition 589679: comparison {side} side\n\n"
             "These are complete compact renderings without a depth cutoff. "
             "The raw Lean.Expr trees, including universe levels, are in the "
             "checksummed compressed comparison capture.\n\n"]
    for index, description in ((5, "factor.right = (curriedTensor.map f1).app X2"),
                               (6, "factor.left = (curriedTensor.obj Y1).map f2")):
        base = f"comparison-589679-arg_{side}-{index}"
        rendered = subprocess.check_output(
            ["zstdcat", str(archive / f"{base}.rendered.zst")]).decode()
        parts.append(f"## Argument {index}: {description}\n\n```text\n{rendered.rstrip()}\n```\n\n")
    destination = round_dir / f"COMP-589679-{side.upper()}.md"
    destination.write_text("".join(parts))
    print(destination.name, destination.stat().st_size)
