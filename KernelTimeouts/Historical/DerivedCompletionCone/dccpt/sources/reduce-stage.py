#!/usr/bin/env python3
"""Reduce the bounded stage-only Type capture into proof and provider ledgers."""
import csv
import re
import sys
from pathlib import Path

out = Path(sys.argv[1])
lines = sys.stdin.read().splitlines(keepends=True)
out.mkdir(parents=True, exist_ok=True)
(out / "proof-generated-declarations").mkdir(exist_ok=True)
(out / "provider-pre-post-exprs").mkdir(exist_ok=True)

family = None
records = []
aux = {}
markers = []
for i, line in enumerate(lines):
    if line.startswith("DCC_PT_ORIGINAL "):
        family = "_proof_1" if "hasSheafify" in line else "_proof_3"
    elif line.startswith("DCC_PT_TYPE "):
        match = re.search(r"stage=(\w+) hash=(\d+) expr=", line)
        if match:
            j = i + 1
            while j < len(lines) and not lines[j].startswith("DCC_"):
                j += 1
            expr = line.split("expr=", 1)[1] + "".join(lines[i + 1:j])
            records.append((family, match.group(1), match.group(2), expr, i, j))
    elif line.startswith("DCC_PT_AUX_STORED "):
        j = i + 1
        while j < len(lines) and not lines[j].startswith("DCC_"):
            j += 1
        aux[family] = "".join(lines[i:j])
    elif line.startswith("DCC_HB_OCCURRENCE "):
        markers.append(i)

by_family = {}
for row in records:
    by_family.setdefault(row[0], {})[row[1]] = row

with (out / "proof-type-ledger.tsv").open("w", newline="") as f:
    writer = csv.writer(f, delimiter="\t")
    writer.writerow(["family", "stage", "hash", "structural_equal_to_inferred",
                     "nested_replacements_during_type_visit", "expression_file"])
    for name in ("_proof_1", "_proof_3"):
        inferred = by_family[name]["inferred"][3]
        zeta = by_family[name]["zeta"]
        visited = by_family[name]["visited"]
        nested = sum(zeta[5] <= k < visited[4] for k in markers)
        for stage in ("inferred", "beta", "zeta", "visited"):
            _, _, expr_hash, expr, _, _ = by_family[name][stage]
            path = f"proof-generated-declarations/{name}-{stage}-type.txt"
            (out / path).write_text(expr)
            writer.writerow([name, stage, expr_hash, str(expr == inferred).lower(),
                             nested if stage == "visited" else "", path])
        (out / "proof-generated-declarations" / f"{name}-aux-declaration.txt").write_text(aux[name])

with (out / "nested-type-abstraction-events.tsv").open("w", newline="") as f:
    writer = csv.writer(f, delimiter="\t")
    writer.writerow(["family", "event", "replacement", "source_stage"])

with (out / "provider-occurrence-ledger.tsv").open("w", newline="") as f:
    writer = csv.writer(f, delimiter="\t")
    writer.writerow(["provider_argument", "family", "containing_head", "occurrence_path",
                     "first_difference_path", "pre_hash", "post_hash", "kind"])
    for line in lines:
        if not line.startswith("DCC_FU_ALIGN_ARG stage=post "):
            continue
        match = re.search(r"index=(\d+) equal=(\w+) valueHash=(\d+) typeHash=(\d+) valueHead=(\S+) .*?first=(\S+)", line)
        if not match or int(match.group(1)) not in (2, 4, 5, 6, 8):
            continue
        index, _, post_hash, pre_hash, head, first = match.groups()
        family_name = "_proof_1" if int(index) in (2, 4) else "_proof_3"
        suffix = "/fn" * (6 if family_name == "_proof_1" else 2)
        if not first.endswith(suffix):
            raise SystemExit(f"unexpected difference path for argument {index}: {first}")
        writer.writerow([index, family_name, head, first[:-len(suffix)], first,
                         pre_hash, post_hash, "nested in data-valued argument"])

(out / "provider-pre-post-exprs" / "stage-capture.txt").write_text("".join(lines))
