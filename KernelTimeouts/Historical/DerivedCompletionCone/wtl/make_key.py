#!/usr/bin/env python3
"""Publish the last named whisker transition with raw and compact expressions."""

import subprocess
from pathlib import Path

home = Path.home()
round_dir = home / "wtl"
archive = home / "wtl-archive"
for phase in ("before", "after"):
    base = f"origin-1766459.2-{phase}"
    raw = subprocess.check_output(["zstdcat", str(archive / f"{base}.expr.zst")]).decode()
    rendered = subprocess.check_output(["zstdcat", str(archive / f"{base}.rendered.zst")]).decode()
    result = (
        f"# DCC event 1766459.2: {phase.upper()}\n\n"
        "This is the complete saved expression at the selected local delta event. "
        "The compact rendering has no depth cutoff; the raw form retains levels, "
        "applications, projections, and local variable identifiers.\n\n"
        f"## Raw Lean.Expr\n\n```text\n{raw.rstrip()}\n```\n\n"
        f"## Compact rendering\n\n```text\n{rendered.rstrip()}\n```\n"
    )
    destination = round_dir / f"KEY-1766459.2-{phase.upper()}.md"
    destination.write_text(result)
    print(destination.name, destination.stat().st_size)
