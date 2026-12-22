#!/usr/bin/env python3
"""Count constructor visits in the instrumented kernel, separately from stock HB."""

import csv
import os
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent
CAL = ROOT / "calibration"
OBS = Path.home() / "hsf/observer-stage1"


def main():
    rows = []
    for source in sorted(CAL.glob("Pilot*.lean")):
        tag = source.stem
        if not re.fullmatch(r"Pilot(Rich|Four)(Repeated|Source|Target|Both)(1|2|4|8)", tag):
            continue
        frames = ROOT / "harness" / f"{tag}.frames.zst"
        env = {**os.environ, "LEAN_NUM_THREADS": "1", "LEAN_SYSROOT": str(OBS),
               "LEAN_PATH": f"..:.:{OBS}/lib/lean",
               "LD_LIBRARY_PATH": f"{OBS}/lib/lean:{OBS}/lib",
               "LEAN_DEFEQ_ANATOMY": "trace", "DCC_NS_TARGET": "ZeroDiagram.pilotSlow",
               "DCC_HB_FRAME_PATH": str(frames)}
        proc = subprocess.run(["timeout", "3600", str(OBS / "bin/lean"), source.name],
                              cwd=CAL, env=env, text=True, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT)
        if proc.returncode:
            raise RuntimeError(f"{tag}: {proc.returncode}\n{proc.stdout}")
        trace = subprocess.run(["zstd", "-dc", str(frames)], text=True,
                               stdout=subprocess.PIPE, check=True).stdout
        visits = [r for r in csv.DictReader(trace.splitlines(), delimiter="\t")
                  if r["operation"] == "defeq" and
                  r["leftHead"] == "ZeroDiagram.G.mk" and
                  r["rightHead"] == "ZeroDiagram.G.mk"]
        expensive = [r for r in visits if int(r["inclusive"]) >= 1000 and
                     r["leftHash"] != r["rightHash"]]
        self_pairs = [r for r in visits if r["leftHash"] == r["rightHash"]]
        roots = [tuple(map(int, m)) for m in re.findall(
            r"^ANATOMY root=\d+ mode=trace .*?calls=(\d+).*?cache_success=(\d+)",
            proc.stdout, re.M)]
        row = {"tag": tag, "g_visits": len(visits),
               "distinct_g_pairs": len(set((r["leftHash"], r["rightHash"])
                                           for r in visits)),
               "expensive": len(expensive), "self_pairs": len(self_pairs),
               "cache_success_root": max(roots)[1] if roots else -1,
               "expensive_observer_hb": sum(int(r["inclusive"]) for r in expensive)}
        rows.append(row)
        print(row, flush=True)
    with (ROOT / "observer.csv").open("w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0]))
        w.writeheader()
        w.writerows(rows)


if __name__ == "__main__":
    main()
