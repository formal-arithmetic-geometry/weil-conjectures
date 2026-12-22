#!/usr/bin/env python3
"""Measure each generated cell in fresh stock Lean processes."""

import csv
import os
from pathlib import Path
import re
import statistics
import subprocess
import time

ROOT = Path(__file__).resolve().parent
CAL = ROOT / "calibration"
LEAN = [str(Path.home() / ".elan/bin/elan"), "run", "leanprover/lean4:v4.33.1", "lean"]
ENV = {**os.environ, "LEAN_NUM_THREADS": "1", "LEAN_PATH": "..:."}
PAT = re.compile(r"ZeroDiagram.pilot(Slow|Fast) (H|aligned) structural=(\w+) HB=(\d+) ns=(\d+) aux=(\d+)")


def run(cmd):
    t = time.monotonic_ns()
    p = subprocess.run(["timeout", "3600", *cmd], cwd=CAL, env=ENV,
                       text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if p.returncode:
        raise RuntimeError(f"{cmd}: {p.returncode}\n{p.stdout}")
    return p.stdout, time.monotonic_ns() - t


def main():
    rows = []
    cases = sorted(CAL.glob("Pilot*.lean"))
    for path in cases:
        tag = path.stem
        match = re.fullmatch(r"Pilot(Rich|Four)(Repeated|Source|Target|Both)(1|2|4|8)", tag)
        if not match:
            continue
        base, layout, n = match.groups()
        # The first probe process is discarded. Every retained probe is fresh.
        run([*LEAN, f"../harness/Probe{tag}.lean"]) if path.with_suffix(".olean").exists() else None
        compile_ns = []
        probes = []
        for _ in range(3):
            _, dt = run([*LEAN, "-o", f"{tag}.olean", f"{tag}.lean"])
            compile_ns.append(dt)
            output, _ = run([*LEAN, f"../harness/Probe{tag}.lean"])
            data = {(a, b): (int(h), int(t), s, int(aux))
                    for a, b, s, h, t, aux in PAT.findall(output)}
            if len(data) != 4:
                raise RuntimeError(output)
            probes.append(data)
        row = {"base": base, "layout": layout.lower(), "n": int(n),
               "compile_ms": round(statistics.median(compile_ns) / 1e6, 3)}
        for kind in ("Slow", "Fast"):
            for label in ("H", "aligned"):
                values = [p[(kind, label)] for p in probes]
                row[f"{kind.lower()}_{label.lower()}_hb"] = int(statistics.median(v[0] for v in values))
                row[f"{kind.lower()}_{label.lower()}_ns"] = int(statistics.median(v[1] for v in values))
                if any(v[2] != ("true" if label == "aligned" else "false") for v in values):
                    raise RuntimeError(f"Unexpected structural equality in {tag} {kind} {label}")
        row["aux"] = probes[-1][("Slow", "H")][3]
        rows.append(row)
        print(row, flush=True)
    with (ROOT / "stock.csv").open("w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0]))
        w.writeheader()
        w.writerows(rows)


if __name__ == "__main__":
    main()
