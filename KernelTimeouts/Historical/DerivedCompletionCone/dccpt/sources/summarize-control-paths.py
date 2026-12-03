#!/usr/bin/env python3
"""Compare C7 root ancestry and direct field costs by run-local identities."""
import csv
import sys
from collections import defaultdict
from pathlib import Path

reduced = Path(sys.argv[1])


def read(name):
    with (reduced / name).open(newline="") as f:
        return list(csv.DictReader(f, delimiter="\t"))


paths = defaultdict(list)
for row in read("root-to-functormk-path.tsv"):
    paths[row["run"]].append(row)
fields = defaultdict(dict)
for row in read("functor-field-control-regions.tsv"):
    fields[row["run"]][int(row["argument"])] = row
summary = {r["run"]: r for r in read("heartbeat-control-summary.tsv")}
base = paths["baseline"]
signature = lambda chain: [(r["left_head"], r["right_head"], r["child_kind"],
                            r["child_index"]) for r in chain]
masks = {"baseline": 0, "all": 31, "align_1_3": 5, "align_1": 1,
         "align_3": 4, "only_1": 30, "only_3": 27}
rows = []
for run in ("baseline", "align_1", "align_3", "only_1", "only_3", "align_1_3", "all"):
    if run not in summary:
        continue
    chain = paths[run]
    item = summary[run]
    paired = fields[run]
    first_arg = min((i for i, f in paired.items() if f["structural_equal"] == "false"),
                    default="")
    first_explicit = min((i for i, f in paired.items() if i >= 4 and
                          f["structural_equal"] == "false"), default="")
    same_shape = signature(chain) == signature(base)
    route_change = "none" if same_shape else "root stops before Cone" if len(chain) == 1 \
        else "see root-to-functormk-path.tsv"
    rows.append([run, masks[run], item["root_left_hash"], item["root_right_hash"],
                 "Cone argument 4" if len(chain) > 1 else "root structurally equal",
                 chain[-1]["left_hash"] if len(chain) > 1 else "",
                 chain[-1]["right_hash"] if len(chain) > 1 else "",
                 str(same_shape).lower(), "root" if run != "baseline" else "same run",
                 route_change, first_arg, first_explicit,
                 paired.get(5, {}).get("heartbeats", ""),
                 paired.get(7, {}).get("heartbeats", ""),
                 item["target_heartbeats"], item["final_defeq_heartbeats"]])

with (reduced / "control-paths.tsv").open("w", newline="") as f:
    writer = csv.writer(f, delimiter="\t", lineterminator="\n")
    writer.writerow(["run", "mask", "root_left_hash", "root_right_hash",
                     "first_forcing_ancestor", "functor_left_hash", "functor_right_hash",
                     "same_chain_shape_as_baseline", "first_operand_change_vs_baseline",
                     "first_route_change_vs_baseline", "first_different_argument",
                     "first_different_explicit_field", "map_heartbeats",
                     "map_comp_heartbeats", "target_heartbeats", "final_defeq_heartbeats"])
    writer.writerows(rows)
