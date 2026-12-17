#!/usr/bin/env python3
"""Index fresh baseline timings and recorded machine load."""

import csv
import re
import sys
from pathlib import Path

archive, destination = Path(sys.argv[1]), Path(sys.argv[2])
rows = []
for time_file in sorted(archive.glob("*-baseline-*.time")):
    match = re.fullmatch(r"(m0|sdt|dcc)-baseline-(\d+)\.time", time_file.name)
    if not match:
        continue
    target, run = match.group(1), int(match.group(2))
    times = dict(re.findall(r"(\w+)=([\d.]+)", time_file.read_text()))
    load_file = archive / f"{target}-baseline-{run}.load"
    load_text = load_file.read_text() if load_file.exists() else ""
    loads = re.search(r"load average: ([\d.]+), ([\d.]+), ([\d.]+)", load_text)
    processes = re.search(r"lean_processes=(\d+)", load_text)
    note = ""
    if (target, run) == ("m0", 3):
        note = "excluded: wrapper overwritten and exited 127"
    elif (target, run) in (("sdt", 1), ("dcc", 1)):
        note = "observer build overlapped"
    elif target == "sdt" and run in (2, 3):
        note = "high system time; repeated"
    rows.append(dict(target=target, run=run, status="excluded" if (target, run) == ("m0", 3) else "clean_exit",
                     elapsedS=times.get("elapsed_s", ""), userS=times.get("user_s", ""),
                     systemS=times.get("system_s", ""), maxrssKB=times.get("maxrss_kb", ""),
                     load1=loads.group(1) if loads else "", load5=loads.group(2) if loads else "",
                     load15=loads.group(3) if loads else "", leanProcesses=processes.group(1) if processes else "",
                     note=note))

with destination.open("w", newline="") as f:
    writer = csv.DictWriter(f, fieldnames=list(rows[0]), delimiter="\t")
    writer.writeheader()
    writer.writerows(rows)
print(f"indexed {len(rows)} baseline processes")
