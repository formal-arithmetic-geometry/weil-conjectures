#!/usr/bin/env python3
"""Reduce the frozen M0 event tree and exact child-replay logs."""

import csv
import json
import pathlib
import re
import subprocess
import sys


scratch = pathlib.Path(sys.argv[1])
archive = pathlib.Path(sys.argv[2])
out = pathlib.Path(sys.argv[3])
out.mkdir(parents=True, exist_ok=True)


def table(name, header, rows):
    with (out / name).open("w", newline="") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(header)
        writer.writerows(rows)


events = {record["call"]: record for line in (scratch / "selected-events.jsonl").open()
          if (record := json.loads(line))}
outcomes = {}
for source in (scratch / "selected-outcomes.log", scratch / "small-strategies.err"):
    for line in source.read_text().splitlines():
        match = re.search(r"SDT_SM_OUTCOME call=(\d+) .* branch=([a-z_]+) result=(\w+)", line)
        if match:
            outcomes[int(match.group(1))] = (match.group(2), match.group(3))
q = events[224451]
roles = ["carrier", "relation", "codomain Hom", "lift lambda", "compatibility proof", "quotient input"]
replay_names = ["P0", "P1", "P2", "224451_3", "224451_4", "P5"]


def replay(label):
    content = (scratch / f"{label}.err").read_text()
    match = re.search(r"^ANATOMY root=558 mode=counters (.+)$", content, re.M)
    if not match:
        raise ValueError(f"missing replay root: {label}")
    fields = dict(re.findall(r"([a-z_]+)=([^\s]+)", match.group(1)))
    end = re.search(r"^SDT_QL_REPLAY_END call=(\d+) index=(\d+) result=(\w+)$", content, re.M)
    if not end:
        raise ValueError(f"missing successful replay: {label}")
    return fields, end.group(3)


captures = {}
capture_files = [(archive / "ql-selected-pairs.txt.zst", "ql-selected-pairs.txt.zst"),
                 (archive / "A-exact-pair.txt.zst", "A-exact-pair.txt.zst")]
for path, label in capture_files:
    proc = subprocess.Popen(["zstdcat", str(path)], stdout=subprocess.PIPE, text=True)
    current = None
    section = None
    for line in proc.stdout:
        if line.startswith("SDT_QL_PAIR "):
            fields = dict(re.findall(r"([A-Za-z]+)=([^\s]+)", line))
            key = (int(fields["call"]), int(fields["index"]))
            current = captures[key] = {**fields, "archive": label,
                                       "left_size": 0, "right_size": 0,
                                       "left_fvars": set(), "right_fvars": set()}
        elif line.startswith("SDT_QL_TYPES "):
            fields = dict(re.findall(r"([A-Za-z]+)=([^\s]+)", line))
            current["left_type_hash"] = fields["leftHash"]
            current["right_type_hash"] = fields["rightHash"]
        elif line.startswith("LEFT_BEGIN"):
            section = "left"
        elif line.startswith("RIGHT_BEGIN"):
            section = "right"
        elif line.startswith(("LEFT_END", "RIGHT_END")):
            section = None
        elif line.startswith(("TYPE_LEFT_BEGIN", "TYPE_RIGHT_BEGIN")):
            section = None
        elif section in ("left", "right") and current is not None:
            current[f"{section}_size"] += line.count("Lean.Expr.")
            current[f"{section}_fvars"].update(
                re.findall(r"Lean\.Name\.mkNum `_kernel_fresh (\d+)", line))
    if proc.wait() != 0:
        raise RuntimeError(f"decompression failed: {label}")

strategies = {}
for line in (scratch / "strategies.err").read_text().splitlines():
    if line.startswith("SDT_QL_STRATEGY "):
        fields = dict(re.findall(r"([A-Za-z]+)=([^\s]+)", line))
        strategies.setdefault(fields["target"], []).append(fields)


def replay_strategy(target):
    records = strategies[target]
    root = next(row for row in records if row["id"] == "1")
    children = ",".join(f"{row['id']}:{row['kind']}:{row['branch']}:{row['calls']}"
                        for row in records if row["parent"] == "1")
    return root["branch"], children


def ms(ns):
    return f"{ns / 1_000_000:.3f}"


pair_rows = []
partition_rows = []
replay_rows = []
strategy_rows = []
for i, child in enumerate(q["children"][1:]):
    assert child["kind"] == "argument" and child["index"] == i
    cap = captures[(224451, i)]
    pair_rows.append([i, roles[i], cap["leftHash"], cap["rightHash"],
                      cap["left_type_hash"], cap["right_type_hash"],
                      cap["pointerEqual"], cap["structuralEqual"],
                      cap["left_size"], cap["right_size"],
                      ",".join(sorted(cap["left_fvars"], key=int)),
                      ",".join(sorted(cap["right_fvars"], key=int)),
                      cap["archive"], f"call=224451,index={i}",
                      "Direct root evidence; full Expr and type in archive"])
    partition_rows.append([i, roles[i], child["call"], child["calls"],
                           ms(child["cmp_ns"]), ms(child["red_ns"]),
                           "same-root exclusive", "Direct root evidence"])
    metrics, result = replay(replay_names[i])
    replay_rows.append([i, replay_names[i], result, metrics["calls"],
                        metrics["comparison_exclusive_ms"],
                        metrics["reduction_exclusive_ms"], metrics["max_depth"],
                        "independent child replay", "Direct child replay",
                        "same Expr hashes and saved local declaration order; fresh checker/cache"])
    event = events.get(child["call"])
    descendants = ",".join(f"{c['call']}:{c['kind']}:{c['calls']}"
                           for c in event.get("children", [])) if event else "not selected"
    replay_branch, replay_children = replay_strategy(f"224451:{i}")
    strategy_rows.append([i, child["call"], outcomes[child["call"]][0],
                          child.get("branch", "unknown"), descendants, replay_branch, replay_children,
                          "same-root event and sequential replay diagnostic",
                          "Direct root evidence + Direct child replay"])

framework = [q["calls"] - sum(c["calls"] for c in q["children"][1:]),
             q["cmp_ns"] - sum(c["cmp_ns"] for c in q["children"][1:]),
             q["red_ns"] - sum(c["red_ns"] for c in q["children"][1:])]
assert framework[0] == 2
partition_rows.append(["framework", "Quot.lift frame + function head", "224451,224452",
                       framework[0], ms(framework[1]), ms(framework[2]),
                       "same-root exclusive", "Direct root evidence"])
partition_rows.append(["total", "Quot.lift subtree", 224451, q["calls"],
                       ms(q["cmp_ns"]), ms(q["red_ns"]), "same-root exclusive",
                       "Direct root evidence"])

table("quotlift-argument-pairs.tsv",
      ["expr_index", "role", "left_hash", "right_hash", "left_type_hash", "right_type_hash",
       "pointer_equal", "structural_equal", "left_printed_expr_nodes", "right_printed_expr_nodes",
       "left_fvars", "right_fvars", "full_capture", "section_key", "evidence"], pair_rows)
table("quotlift-root-argument-partition.tsv",
      ["expr_index", "role", "event_id", "calls", "comparison_ms", "reduction_ms",
       "metric", "evidence"], partition_rows)
table("quotlift-child-replays.tsv",
      ["expr_index", "process_log", "defeq_result", "calls", "comparison_ms", "reduction_ms",
       "max_depth", "metric", "evidence", "identity_note"], replay_rows)
table("quotlift-argument-strategies.tsv",
      ["expr_index", "root_event_id", "root_selected_exit_outcome", "trace_event_branch",
       "immediate_descendants_id_kind_calls",
       "replay_outcome", "replay_immediate_descendants_id_kind_outcome_calls",
       "metric", "evidence"], strategy_rows)

abc = [("A", 224449, "224449_0", "K", "NatTrans.app of whiskerRight", "A-exact-pair.txt.zst"),
       ("B", 224336, "224336_0", "D", "Qh.map / toDerivedMonoidal.map", "ql-selected-pairs.txt.zst"),
       ("C", 56065, "56065_0", "D functor map", "Functor.mk.map field", "ql-selected-pairs.txt.zst")]
abc_rows = []
for name, call, label, category, role, capture in abc:
    cap = captures[(call, 0)]
    root = events[call]
    metrics, result = replay(label)
    replay_branch, replay_children = replay_strategy(f"{call}:0")
    row = [name, category, role, call, cap["leftHash"], cap["rightHash"],
           cap["left_type_hash"], cap["right_type_hash"], result,
           root["calls"], ms(root["cmp_ns"]), ms(root["red_ns"]),
           metrics["calls"], metrics["comparison_exclusive_ms"],
           metrics["reduction_exclusive_ms"], metrics["max_depth"],
           outcomes[call][0], root["branch"], replay_branch, replay_children,
           capture, f"call={call},index=0",
           "Direct root evidence + Direct child replay", "original obligation preserved"]
    abc_rows.append(row)
    filename = {"A": "A-K-whiskerRight.tsv", "B": "B-D-Qh-map-whiskerRight.tsv",
                "C": "C-original-uncurry-map.tsv"}[name]
    table(filename, ["task", "category", "expr_role", "root_event_id", "left_hash", "right_hash",
                     "left_type_hash", "right_type_hash", "replay_result", "root_calls",
                     "root_comparison_ms", "root_reduction_ms", "replay_calls",
                     "replay_comparison_ms", "replay_reduction_ms", "replay_max_depth",
                     "root_selected_exit_outcome", "trace_event_branch", "replay_strategy",
                     "replay_immediate_descendants",
                     "full_capture", "section_key", "evidence", "obligation"], [row])
table("ABC-comparison-matrix.tsv",
      ["task", "category", "expr_role", "root_event_id", "left_hash", "right_hash",
       "left_type_hash", "right_type_hash", "replay_result", "root_calls",
       "root_comparison_ms", "root_reduction_ms", "replay_calls",
       "replay_comparison_ms", "replay_reduction_ms", "replay_max_depth",
       "root_selected_exit_outcome", "trace_event_branch", "replay_strategy",
       "replay_immediate_descendants",
       "full_capture", "section_key", "evidence", "obligation"], abc_rows)

fvar_rows = []
for label in replay_names + [item[2] for item in abc]:
    for line in (scratch / f"{label}.err").read_text().splitlines():
        if not line.startswith("SDT_QL_FVAR "):
            continue
        fields = dict(re.findall(r"([A-Za-z]+)=([^\s]+)", line))
        fvar_rows.append([label, fields["call"], fields["index"], fields["name"],
                          fields["userName"], fields["typeHash"], "Direct child replay"])
table("replay-fvar-map.tsv",
      ["process_log", "source_call", "local_index", "fvar_id", "user_name", "type_hash", "evidence"],
      fvar_rows)

table("root-identity.tsv",
      ["evidence", "lean", "lean_commit", "mathlib_commit", "consumer_commit", "root", "result",
       "calls", "left_hash", "right_hash", "instrumentation", "timing_class"],
      [["Direct root evidence", "4.33.1", "819816b2e0a3bf405af45ae5c7af2491d8f5bee6",
        "0df444a360eaa60ab8c11cda51a86af692955474",
        "bdab171985a5e6c6e44fc3920386b89fc5627ca3", 557, "true", 6239533,
        707426742, 65806873, "fresh counters with exact-pair observer", "observer-inclusive root run"],
       ["Direct root evidence", "4.33.1", "819816b2e0a3bf405af45ae5c7af2491d8f5bee6",
        "0df444a360eaa60ab8c11cda51a86af692955474",
        "bdab171985a5e6c6e44fc3920386b89fc5627ca3", 557, "true", 6239533,
        707426742, 65806873, "prior unselected complete trace", "same-root exclusive event ledger"]])

table("hypotheses.tsv", ["claim", "status", "evidence", "limit"], [
    ["Six arguments partition the selected Quot.lift subtree", "established", "Direct root evidence",
     "root 557 only"],
    ["K-side whiskerRight pair is expensive before Qh", "established", "Direct child replay",
     "exact A pair is already a nested child of original root"],
    ["Qh transport retains the K-side Quot.lift path", "established", "Direct root evidence",
     "B includes A ancestry; no causal Qh-only estimate"],
    ["C corresponds to the integrated map field", "established", "Direct child replay",
     "47 extra replay calls reflect fresh context/cache"],
    ["B minus A is a numeric Qh cost", "unsupported", "Inference",
     "different categories, dependent types, cache state"],
    ["Kernel defect", "unknown", "Unknown", "no defect claim from these observations"],
])

assert sum(int(row[3]) for row in partition_rows[:7]) == q["calls"]
print(f"wrote ledgers; partition calls={q['calls']}; framework={framework[0]}")
