#!/usr/bin/env python3
"""Validate the actual pre-pass proof-retention controls from staged captures."""

import csv
import json
import re
import subprocess
import sys
from pathlib import Path

root = Path(sys.argv[1])
archive = root.parent / "dcc-hb-archive"
reduced = root / "reduced"
matrix = {}
with (reduced / "heartbeat-combined.tsv").open() as f:
    for row in csv.DictReader(f, delimiter="\t"):
        matrix[row["run"].removeprefix("matrix-")] = row

runs = [
    ("baseline", 0), ("all", 31),
    ("align_1", 1), ("align_2", 2), ("align_3", 4), ("align_6", 8), ("align_12", 16),
    ("only_1", 30), ("only_2", 29), ("only_3", 27), ("only_6", 23), ("only_12", 15),
    ("restored", 0), ("pairwise-align_1_3", 5),
]
family_args = {0: {2, 4}, 1: {3, 4}, 2: {5, 6, 8}, 3: {7}, 4: {9}}
family_names = ["_proof_1", "_proof_2", "_proof_3", "_proof_6", "_proof_12"]
line_re = re.compile(r"^DCC_FU_(\w+) (.*)")


def fields(text):
    return dict(re.findall(r"(\w+)=([^ \n]+)", text))


def load(run):
    capture_name = {"baseline": "compact_baseline", "all": "compact_all"}.get(run, run)
    proc = subprocess.Popen(["zstd", "-dc", str(archive / f"stage-{capture_name}.out.zst")], stdout=subprocess.PIPE, text=True)
    result = {"args": {}, "domains": {}, "occurrences": []}
    for line in proc.stdout:
        if line.startswith("DCC_HB_OCCURRENCE "):
            result["occurrences"].append(fields(line))
            continue
        match = line_re.match(line)
        if not match:
            continue
        kind, text = match.groups()
        values = fields(text)
        if kind == "PRE_BEGIN":
            result["pre"] = values
        elif kind == "POST_BEGIN":
            result["post"] = values
        elif kind == "FINAL_BEGIN":
            result["final"] = values
        elif kind == "ALIGN_BEGIN" and values.get("stage") == "post":
            result["binders"] = values
        elif kind == "ALIGN_ARG" and values.get("stage") == "post":
            result["args"][int(values["index"])] = values
        elif kind == "DOMAIN" and values.get("stage") == "post":
            result["domains"][int(values["index"])] = values
        elif kind == "RESULT_TYPE" and values.get("stage") == "post":
            result["result"] = values
    if proc.wait() != 0:
        raise RuntimeError(f"zstd failed: {run}")
    return result


data = {run: load(run) for run, _ in runs}
baseline = data["baseline"]
rows = []
summary = []
for run, mask in runs:
    item = data[run]
    allowed_args = set().union(*(family_args[i] for i in range(5) if mask & (1 << i))) if mask else set()
    expected_names = {family_names[i] for i in range(5) if mask & (1 << i)}
    retained = {occ["aux"].split(".")[-1] for occ in item["occurrences"] if occ["retained"] == "true"}
    changed_args = {i for i in range(10) if item["args"][i]["valueHash"] != baseline["args"][i]["valueHash"]}
    changed_domains = {i for i in range(10) if item["domains"][i]["valueHash"] != baseline["domains"][i]["valueHash"]}
    changed_result = item["result"]["valueHash"] != baseline["result"]["valueHash"]
    same_declared_type = all(item[k]["typeHash"] == baseline[k]["typeHash"] for k in ("pre", "post", "final"))
    ten_args = len(item["args"]) == 10 and len(item["domains"]) == 10
    telescope = item["binders"].get("valueBinders") == "8" and item["binders"].get("typeBinders") == "8"
    occurrences = len(item["occurrences"]) == 13
    root = matrix.get(run, {})
    root_right_same = root.get("root_hash_right") == matrix.get("baseline", {}).get("root_hash_right") if root.get("root_hash_right") else False
    unexpected = changed_args - allowed_args
    stage_valid = ten_args and telescope and occurrences and same_declared_type and retained == expected_names and not unexpected
    if not stage_valid:
        classification = "invalid_stage_control"
    elif root.get("status") != "completed":
        classification = "staged_only_kernel_timeout"
    elif not root_right_same:
        classification = "invalid_root_declared_type"
    elif changed_domains or changed_result:
        classification = "dependent_interaction_control"
    else:
        classification = "validated_clean_control"
    summary.append({
        "run": run, "mask": mask, "retained_families": ",".join(sorted(retained)),
        "expected_families": ",".join(sorted(expected_names)),
        "occurrences": len(item["occurrences"]), "telescope": telescope,
        "declared_type_same": same_declared_type, "ten_args_domains": ten_args,
        "changed_args": ",".join(map(str, sorted(changed_args))),
        "unexpected_args": ",".join(map(str, sorted(unexpected))),
        "changed_domains": ",".join(map(str, sorted(changed_domains))),
        "changed_result_type": changed_result,
        "root_left_hash": root.get("root_hash_left", ""),
        "root_right_hash": root.get("root_hash_right", ""),
        "kernel_status": root.get("status", "missing"), "classification": classification,
    })
    for i in range(10):
        for kind in ("args", "domains"):
            value = item[kind].get(i, {})
            rows.append({"run": run, "component": kind, "index": i,
                         "value_hash": value.get("valueHash", ""), "declared_hash": value.get("typeHash", ""),
                         "equal": value.get("equal", ""),
                         "baseline_value_hash": baseline[kind].get(i, {}).get("valueHash", ""),
                         "changed_from_baseline": value.get("valueHash") != baseline[kind].get(i, {}).get("valueHash"),
                         "classification": classification})
    rows.append({"run": run, "component": "provider_result_type", "index": "",
                 "value_hash": item["result"]["valueHash"], "declared_hash": item["result"]["typeHash"],
                 "equal": item["result"]["equal"],
                 "baseline_value_hash": baseline["result"]["valueHash"],
                 "changed_from_baseline": changed_result, "classification": classification})
    rows.append({"run": run, "component": "declared_type", "index": "",
                 "value_hash": item["final"]["typeHash"], "declared_hash": baseline["final"]["typeHash"],
                 "equal": same_declared_type, "baseline_value_hash": baseline["final"]["typeHash"],
                 "changed_from_baseline": not same_declared_type, "classification": classification})
    rows.append({"run": run, "component": "final_root", "index": "",
                 "value_hash": root.get("root_hash_left", ""), "declared_hash": root.get("root_hash_right", ""),
                 "equal": root.get("root_hash_left") == root.get("root_hash_right"),
                 "baseline_value_hash": matrix.get("baseline", {}).get("root_hash_left", ""),
                 "changed_from_baseline": root.get("root_hash_left") != matrix.get("baseline", {}).get("root_hash_left"),
                 "classification": classification})

with (reduced / "control-validation.tsv").open("w", newline="") as f:
    writer = csv.DictWriter(f, fieldnames=list(rows[0]), delimiter="\t")
    writer.writeheader()
    writer.writerows(rows)
with (reduced / "control-summary.tsv").open("w", newline="") as f:
    writer = csv.DictWriter(f, fieldnames=list(summary[0]), delimiter="\t")
    writer.writeheader()
    writer.writerows(summary)
(reduced / "control-summary.json").write_text(json.dumps(summary, indent=2))
