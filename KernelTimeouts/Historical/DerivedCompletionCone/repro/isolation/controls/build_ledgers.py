"""Build publication ledgers from successful runs and captured frame traces."""
from pathlib import Path
import collections
import csv
import json
import subprocess
import sys

work = Path(sys.argv[1]).expanduser()
out = Path(sys.argv[2]).expanduser()
out.mkdir(parents=True, exist_ok=True)

run_files = ["results.jsonl", "fixed_order_results.jsonl", "single_result.jsonl",
             "layout_fixed_results.jsonl", "shared1_results.jsonl",
             "forward_results.jsonl", "mapadd_results.jsonl"]
observer_files = ["layout_observer.jsonl", "control_observer.jsonl",
                  "control_observer16.jsonl", "extra_observer.jsonl",
                  "slope_observer.jsonl"]
observer = {}
for file in observer_files:
    for line in (work / file).read_text().splitlines():
        x = json.loads(line)
        if "largest_root" in x:
            observer[x["stem"]] = x

runs = {}
for file in run_files:
    for line in (work / file).read_text().splitlines():
        x = json.loads(line)
        if "H" in x:
            runs[x["run"]] = x

with (out / "runs.tsv").open("w", newline="") as f:
    w = csv.writer(f, delimiter="\t")
    w.writerow(["run", "source_sha256", "size", "layout", "hints",
                "check_result", "stock_HB", "aligned_HB", "conversion_ms",
                "observer_root_units", "costly_group_pairs", "axioms"])
    for run, x in sorted(runs.items()):
        stem = "M" + x["v"] + str(x["n"])
        o = observer.get(stem, {})
        w.writerow([run, x["sha256"], x["n"], x["variant"], x["keyword"],
                    "accepted", x["H"], x["al"], x["ms"],
                    (o.get("largest_root") or [""])[0], o.get("costly_pairs", ""),
                    ",".join(x["ax"])])

traces = ["base1", "Mbase_Abbrev16", "Mfixed_shared1_Abbrev1",
          "Mfixed_shared_Abbrev16", "Mfixed_mixed_Abbrev16",
          "Mforward_Abbrev1", "Mforward_Abbrev16"]
with (out / "costs.tsv").open("w", newline="") as f:
    w = csv.writer(f, delimiter="\t")
    w.writerow(["run", "region", "parent", "unit", "inclusive_cost",
                "exclusive_cost", "visits", "distinct_operands", "scope"])
    for stem in traces:
        path = work / f"{stem}.zst"
        p = subprocess.Popen(["zstd", "-dcq", str(path)], stdout=subprocess.PIPE,
                             text=True)
        rows = {int(r["frame"]): r for r in csv.DictReader(p.stdout, delimiter="\t")}
        children = collections.defaultdict(list)
        for k, r in rows.items():
            children[int(r["parent"])].append(k)
        roots = [k for k, r in rows.items() if r["parent"] == "0"
                 and r["operation"] == "defeq"]
        root = max(roots, key=lambda k: int(rows[k]["inclusive"]))
        total = collections.Counter()
        pairs = collections.defaultdict(set)
        visits = collections.Counter()
        pending = [(root, "outer")]
        while pending:
            k, scope = pending.pop()
            r = rows[k]
            h = r["leftHead"]
            if h == r["rightHead"] == "ZeroDiagram.TwoStep.mk" and scope == "outer":
                scope = "diagram_outside_zero"
            if h == r["rightHead"] == "ZeroDiagram.ZM.zero" and scope != "algebra_group":
                scope = "zero_outside_group"
            if h == r["rightHead"] == "ZeroDiagram.RawPA.homGroup":
                scope = "algebra_group"
                visits[scope] += 1
                pairs[scope].add((r["leftHash"], r["rightHash"]))
            total[scope] += int(r["exclusive"])
            pending.extend((c, scope) for c in children[k])
        inc = int(rows[root]["inclusive"])
        assert sum(total.values()) == inc
        w.writerow([stem, "final_root_partition", "-", "observer", inc, 0, 1, 1,
                    "disjoint_exclusive_partition"])
        for label in ("outer", "diagram_outside_zero", "zero_outside_group",
                      "algebra_group"):
            w.writerow([stem, label, "final_root_partition", "observer",
                        total[label], total[label], visits[label] or "",
                        len(pairs[label]) if pairs[label] else "",
                        "disjoint_exclusive_partition"])
        if stem != "base1":
            continue
        group = next(k for k, r in rows.items()
                     if r["operation"] == "defeq" and
                     r["leftHead"] == "ZeroDiagram.RawPA.homGroup" and
                     int(r["inclusive"]) > 1000)
        gmk = next(c for c in children[group]
                   if rows[c]["leftHead"] == "ZeroDiagram.G.mk")
        for label, k, parent in (("first_RawPA.homGroup", group, "ZM.zero"),
                                  ("first_G.mk", gmk, "first_RawPA.homGroup")):
            r = rows[k]
            w.writerow([stem, label, parent, "observer", r["inclusive"],
                        r["exclusive"], 1, 1, "nested_frame_do_not_sum_with_partition"])
        field_children = sorted(children[gmk], key=lambda c: int(rows[c]["start"]))
        for label, chosen in (("G_data_type_children", field_children[7:11]),
                              ("G_law_children", field_children[11:]),
                              ("G_setup_children", field_children[:7])):
            amount = sum(int(rows[c]["inclusive"]) for c in chosen)
            distinct = len({(rows[c]["leftHash"], rows[c]["rightHash"])
                            for c in chosen})
            w.writerow([stem, label, "first_G.mk", "observer", amount, amount,
                        len(chosen), distinct, "disjoint_immediate_children"])
        interchange = field_children[-1]
        prop = next(c for c in children[interchange]
                    if rows[c]["operation"] == "defeq" and int(rows[c]["inclusive"]) > 1000)
        eq = next(c for c in children[prop]
                  if rows[c]["leftHead"] == "Eq" and int(rows[c]["inclusive"]) > 1000)
        homs = [c for c in children[eq] if rows[c]["leftHead"] == "ZeroDiagram.Hom.mk"]
        for label, k, parent in (("interchange_proof", interchange, "G_law_children"),
                                  ("interchange_proposition", eq, "interchange_proof"),
                                  ("interchange_left_Hom", homs[0], "interchange_proposition"),
                                  ("interchange_right_Hom", homs[1], "interchange_proposition")):
            r = rows[k]
            w.writerow([stem, label, parent, "observer", r["inclusive"],
                        r["exclusive"], 1, 1, "nested_frame_do_not_sum_with_partition"])
        for side, hom in zip(("left", "right"), homs):
            map_add = [c for c in children[hom]
                       if rows[c]["leftHead"].startswith("ZeroDiagram.paEval._proof_")][1]
            r = rows[map_add]
            w.writerow([stem, f"interchange_{side}_map_add_proof_type", 
                        f"interchange_{side}_Hom", "observer", r["inclusive"],
                        r["exclusive"], 1, 1,
                        "nested_frame_do_not_sum_with_partition"])
