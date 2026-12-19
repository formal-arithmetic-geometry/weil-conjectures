#!/usr/bin/env python3
"""Insert complete DCC boundary terms and last-whisker renderings into the report."""

import subprocess
from pathlib import Path

home = Path.home()
round_dir = home / "wtl"
archive = home / "wtl-archive"


def block(base, suffix):
    return subprocess.check_output(["zstdcat", str(archive / f"{base}.{suffix}.zst")]).decode().rstrip()


sections = []
for title, base in (
    ("Inferred `tensorLeft` term, call 35 LEFT", "comparison-35-left"),
    ("Declared `tensorLeft` term, call 35 RIGHT", "comparison-35-right"),
    ("Inferred provider, argument 2", "comparison-35-arg_left-2"),
    ("Declared provider, argument 2", "comparison-35-arg_right-2"),
):
    sections.append(
        f"### {title}\n\nRaw:\n\n```text\n{block(base, 'expr')}\n```\n\n"
        f"Rendered:\n\n```text\n{block(base, 'rendered')}\n```\n"
    )

last = []
for phase in ("before", "after"):
    base = f"origin-1766459.2-{phase}"
    last.append(f"### 1766459.2 {phase.upper()}\n\n"
                f"```text\n{block(base, 'rendered')}\n```\n")

unfold = []
for identity in ("35.1", "35.5"):
    base = f"origin-{identity}-after"
    unfold.append(f"### WTL {identity} AFTER, `curriedTensor` delta\n\n"
                  f"Raw:\n\n```text\n{block(base, 'expr')}\n```\n\n"
                  f"Rendered:\n\n```text\n{block(base, 'rendered')}\n```\n")
for side in ("left", "right"):
    base = f"reduction-35-after_{side}-projection_whnf"
    unfold.append(f"### Call 35 {side.upper()}, after projection WHNF\n\n"
                  f"```text\n{block(base, 'rendered')}\n```\n")

template = (round_dir / "report.template.md").read_text()
report = template.replace("<!-- BOUNDARY_EXPRESSIONS -->", "\n".join(sections))
report = report.replace("<!-- UNFOLD_EXPRESSIONS -->", "\n".join(unfold))
report = report.replace("<!-- LAST_WHISKER_RENDERINGS -->", "\n".join(last))
destination = round_dir / "EXPERIMENTS-DCC-WHISKER-TO-TENSORLEFT-TRACE.md"
destination.write_text(report)
print(destination.name, destination.stat().st_size)
if destination.stat().st_size >= 5_000_000:
    raise RuntimeError("report exceeds five megabytes")
