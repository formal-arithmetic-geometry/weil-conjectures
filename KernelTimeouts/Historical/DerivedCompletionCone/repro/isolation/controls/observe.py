"""Capture and count declaration frames with the observer kernel."""
from pathlib import Path
import collections
import csv
import json
import os
import subprocess
import sys

work = Path(sys.argv[1]).expanduser()
obs = Path.home() / "hsf/observer-stage1"
env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_SYSROOT=str(obs),
           LEAN_PATH=str(obs / "lib/lean"),
           LD_LIBRARY_PATH=f"{obs}/lib/lean:{obs}/lib",
           LEAN_DEFEQ_ANATOMY="trace", DCC_NS_TARGET="canonicalSections")
for stem in sys.argv[2:]:
    source = work / f"{stem}.lean"
    trace = work / f"{stem}.zst"
    log = work / f"{stem}.observer.log"
    env["DCC_HB_FRAME_PATH"] = str(trace)
    with log.open("w") as f:
        rc = subprocess.run([str(obs / "bin/lean"), str(source)], cwd=work,
                            env=env, stdout=f, stderr=f).returncode
    if rc:
        print(json.dumps(dict(stem=stem, error=rc, log=str(log))), flush=True)
        continue
    log.unlink()
    p = subprocess.Popen(["zstd", "-dcq", str(trace)], stdout=subprocess.PIPE, text=True)
    count = collections.Counter()
    group_costs = []
    roots = []
    for r in csv.DictReader(p.stdout, delimiter="\t"):
        if r["operation"] != "defeq":
            continue
        if r["leftHead"] == "ZeroDiagram.ZM.zero":
            count["zero_requests"] += 1
        if r["leftHead"] == r["rightHead"] == "ZeroDiagram.RawPA.homGroup":
            count["group_pairs"] += 1
            if int(r["inclusive"]) >= 1000:
                group_costs.append(int(r["inclusive"]))
        if r["parent"] == "0":
            roots.append((int(r["inclusive"]), int(r["frame"])))
    p.wait()
    print(json.dumps(dict(stem=stem, **count, costly_pairs=len(group_costs),
                          costly_inclusive=group_costs,
                          largest_root=max(roots) if roots else None,
                          trace_bytes=trace.stat().st_size)), flush=True)
