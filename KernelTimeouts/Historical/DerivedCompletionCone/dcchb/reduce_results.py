#!/usr/bin/env python3
"""Reduce the small heartbeat checkpoint and counter logs after all replays."""

import csv
import json
import re
import sys
from pathlib import Path

root = Path(sys.argv[1])
captures = root / "captures"
out = root / "reduced"
out.mkdir(exist_ok=True)

regions = {
    "Quiver.Hom": (4193529003, 153009073),
    "Quotient.lift proof": (1278249463, 88440472),
    "binder 6": (3463894679, 1207182482),
}
region_re = re.compile(r"DCC_HB_REGION (.*)")
child_re = re.compile(r"DCC_HB_CHILD_REGION (.*)")
root_re = re.compile(r"DCC_HB_ROOT (.*)")
anatomy_re = re.compile(r"ANATOMY root=(\d+) mode=\w+ wall_ms=([\d.]+) calls=(\d+)")
elapsed_re = re.compile(r"Elapsed \(wall clock\) time \(h:mm:ss or m:ss\): (.+)")
rss_re = re.compile(r"Maximum resident set size \(kbytes\): (\d+)")
option_re = re.compile(r"DCC_HB_OPTION maxHeartbeats=(\d+) maxRecDepth=(\d+)")


def fields(text):
    return dict(part.split("=", 1) for part in text.split() if "=" in part)


def read_run(run):
    cp = captures / f"{run}-checkpoints.jsonl"
    err = captures / f"{run}.err"
    stdout = captures / f"{run}.out"
    if not cp.exists():
        return None
    events = [json.loads(line) for line in cp.read_text().splitlines()]
    target = next((i for i, e in enumerate(events) if e["event"] == "target_entry"), None)
    if target is None:
        return {"run": run, "status": "target_missing"}
    exit_i = next((i for i in range(target, len(events)) if events[i]["event"] == "target_exit"), None)
    entry = events[target]
    last = events[exit_i] if exit_i is not None else events[-1]
    active = events[target:exit_i + 1] if exit_i is not None else events[target:]
    same_thread_resets = [e for e in active if e["event"].startswith("counter_reset") and e.get("thread") == entry["thread"]]
    summary = next((e for e in active if e["event"] == "check_system_totals"), None)
    timeout = next((e for e in active if e["event"] == "heartbeat_throw"), None)
    phase = {}
    for name, label in (("type", "Declared Type"), ("value", "Value"), ("final_defeq", "Final DefEq")):
        a = next((e for e in active if e["event"] == f"{name}_start"), None)
        b = next((e for e in active if e["event"] == f"{name}_end"), None)
        phase[label] = {
            "start": a["counter"] if a else None,
            "end": b["counter"] if b else None,
            "delta": b["counter"] - a["counter"] if a and b and not same_thread_resets else None,
            "wall_ms": (b["steadyNs"] - a["steadyNs"]) / 1e6 if a and b and "steadyNs" in a and "steadyNs" in b else None,
            "status": b.get("detail", "") if b else "missing",
        }
    err_text = err.read_text() if err.exists() else ""
    out_text = stdout.read_text() if stdout.exists() else ""
    candidates = []
    children = []
    roots = []
    anatomy = []
    for line in err_text.splitlines():
        if m := region_re.match(line):
            candidates.append(fields(m.group(1)))
        if m := child_re.match(line):
            children.append(fields(m.group(1)))
        if m := root_re.match(line):
            roots.append(fields(m.group(1)))
        if m := anatomy_re.search(line):
            anatomy.append({"root": int(m[1]), "wall_ms": float(m[2]), "calls": int(m[3])})
    selected = {}
    for label, (lh, rh) in regions.items():
        matches = [c for c in candidates if int(c["leftHash"]) == lh and int(c["rightHash"]) == rh]
        selected[label] = max(matches, key=lambda c: int(c["delta"])) if matches else None
    final_start = phase["Final DefEq"]["start"]
    final_roots = [r for r in roots if final_start is not None and int(r["counter"]) >= final_start]
    final_root = final_roots[0] if final_roots else None
    main_anatomy = max(anatomy, key=lambda r: r["calls"]) if anatomy else None
    option_match = option_re.search(out_text)
    elapsed_match = elapsed_re.search(err_text)
    rss_match = rss_re.search(err_text)
    if timeout:
        status = "heartbeat_timeout"
    elif phase["Final DefEq"]["status"] == "complete" and "error:" not in out_text:
        status = "completed"
    else:
        status = "other_error"
    return {
        "run": run, "entry": entry, "exit": last, "timeout": timeout,
        "phase": phase, "summary": summary, "resets": same_thread_resets,
        "regions": selected, "children": children, "root": final_root,
        "anatomy": main_anatomy,
        "option": int(option_match[1]) if option_match else None,
        "max_rec_option": int(option_match[2]) if option_match else None,
        "elapsed": elapsed_match[1] if elapsed_match else "",
        "rss_kb": int(rss_match[1]) if rss_match else None,
        "status": status,
        "target_delta": last["counter"] - entry["counter"] if not same_thread_resets else None,
    }


def tsv(name, columns, rows):
    with (out / name).open("w", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=columns, delimiter="\t", extrasaction="ignore")
        writer.writeheader()
        writer.writerows(rows)


runs = ["baseline2", "budget-two", "budget-four", "budget-eight", "completed", "timeout"]
runs += [f"matrix-{name}" for name in (
    "baseline", "all", "align_1", "align_2", "align_3", "align_6", "align_12",
    "only_1", "only_2", "only_3", "only_6", "only_12", "restored")]
runs += ["pairwise-align_1_3", "targeted"]
data = [r for run in runs if (r := read_run(run))]
phase_rows = []
combined = []
for r in data:
    if "phase" not in r:
        continue
    for phase, value in r["phase"].items():
        phase_rows.append({"run": r["run"], "phase": phase, **value, "same_thread_resets": len(r["resets"])})
    phase_rows.append({"run": r["run"], "phase": "Entire target", "start": r["entry"]["counter"],
                       "end": r["exit"]["counter"], "delta": r["target_delta"],
                       "wall_ms": (r["exit"]["steadyNs"] - r["entry"]["steadyNs"]) / 1e6 if "steadyNs" in r["entry"] and "steadyNs" in r["exit"] else None,
                       "status": r["status"], "same_thread_resets": len(r["resets"])})
    costs = {label: int(row["delta"]) if row else None for label, row in r["regions"].items()}
    observed = sum(cost for cost in costs.values() if cost is not None)
    regions_complete = all(cost is not None for cost in costs.values())
    combined.append({
        "run": r["run"], "status": r["status"], "target_heartbeats": r["target_delta"],
        "final_defeq_heartbeats": r["phase"]["Final DefEq"]["delta"],
        "quiver_hom": costs["Quiver.Hom"], "quotient_proof": costs["Quotient.lift proof"],
        "binder_6": costs["binder 6"],
        "other": r["target_delta"] - observed if r["target_delta"] is not None and regions_complete else None,
        "root_call": r["anatomy"]["calls"] if r["anatomy"] else None,
        "root_hash_left": r["root"].get("leftHash") if r["root"] else None,
        "root_hash_right": r["root"].get("rightHash") if r["root"] else None,
        "peak_rss_kb": r["rss_kb"], "elapsed": r["elapsed"],
    })

tsv("heartbeat-phase-ledger.tsv", ["run", "phase", "start", "end", "delta", "wall_ms", "status", "same_thread_resets"], phase_rows)
columns = ["run", "status", "target_heartbeats", "final_defeq_heartbeats", "quiver_hom", "quotient_proof", "binder_6", "other", "root_call", "root_hash_left", "root_hash_right", "peak_rss_kb", "elapsed"]
tsv("heartbeat-combined.tsv", columns, combined)
budget = [r for r in data if r["run"].startswith("budget-") or r["run"] == "baseline2"]
budget_rows = []
for r in budget:
    budget_rows.append({"run": r["run"], "option": r["option"] or {"baseline2": 200000, "budget-two": 400000, "budget-four": 800000, "budget-eight": 1600000}[r["run"]],
                        "maximum": r["entry"]["maximum"], "entry_counter": r["entry"]["counter"],
                        "target_heartbeats": r["target_delta"], "defeq_calls": r["anatomy"]["calls"] if r["anatomy"] else None,
                        "wall_ms": r["anatomy"]["wall_ms"] if r["anatomy"] else None,
                        "peak_rss_kb": r["rss_kb"], "status": r["status"], "watchdog": "not_fired" if r["status"] in ("completed", "heartbeat_timeout") else "unknown"})
tsv("heartbeat-budget-runs.tsv", ["run", "option", "maximum", "entry_counter", "target_heartbeats", "defeq_calls", "wall_ms", "peak_rss_kb", "status", "watchdog"], budget_rows)
matrix = [row for row in combined if row["run"].startswith(("matrix-", "pairwise-"))]
tsv("proof-family-controls.tsv", columns, matrix)
if completed := next((r for r in data if r["run"] == "completed"), None):
    child_rows = []
    total = 0
    for row in sorted(completed["children"], key=lambda c: int(c["delta"]), reverse=True):
        cost = int(row["delta"])
        total += cost
        child_rows.append({"rank": len(child_rows) + 1, "call": row["call"], "parent": row["parent"],
                           "left_head": row["left"], "right_head": row["right"],
                           "left_hash": row["leftHash"], "right_hash": row["rightHash"],
                           "start": row["start"], "end": row["end"], "heartbeats": cost,
                           "defeq_calls": row["recursiveCalls"], "wall_ms": row.get("wallMs", ""),
                           "scope": "disjoint_child_subtree"})
    child_rows.append({"rank": "residual", "heartbeats": completed["target_delta"] - total,
                       "scope": "target_outside_listed_children"})
    tsv("heartbeat-cost-regions.tsv", ["rank", "call", "parent", "left_head", "right_head", "left_hash", "right_hash", "start", "end", "heartbeats", "defeq_calls", "wall_ms", "scope"], child_rows)
(out / "run-summary.json").write_text(json.dumps(data, indent=2))
