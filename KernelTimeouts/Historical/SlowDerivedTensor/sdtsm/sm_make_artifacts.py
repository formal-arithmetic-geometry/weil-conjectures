#!/usr/bin/env python3
"""Build compact, path-neutral ledgers from selected M0 events."""
import csv
import json
import pathlib
import re
import sys

scratch = pathlib.Path(sys.argv[1])
out = pathlib.Path(sys.argv[2])
out.mkdir(parents=True, exist_ok=True)
event_file = scratch / "selected-events-old.jsonl"
if not event_file.exists():
    event_file = scratch / "selected-events.jsonl"
frames = {f["call"]: f for line in event_file.open()
          if (f := json.loads(line))}
outcome_file = scratch / "outcomes.err"
if not outcome_file.exists():
    outcome_file = scratch / "selected-outcomes.log"
outcomes = outcome_file.read_text()
summary = (scratch / "selected-summary.tsv").read_text().splitlines()


def write(name, header, rows):
    with (out / name).open("w", newline="") as stream:
        table = csv.writer(stream, delimiter="\t", lineterminator="\n")
        table.writerow(header)
        table.writerows(rows)


def ms(ns):
    return f"{ns / 1_000_000:.3f}"


write("root-identity.tsv",
      ["run", "Lean", "Mathlib", "consumer", "root", "result", "calls", "depth",
       "left_hash", "right_hash", "comparison_exclusive_ms", "reduction_exclusive_ms",
       "coverage", "timing_class"],
      [["fresh counters", "4.33.1/819816b2e0a3", "0df444a360ea", "bdab171985a",
        557, "true", 6239533, 95, 707426742, 65806873, 54533.575, 33804.028,
        "not traced", "counter-run exclusive; loaded machine"],
       ["fresh selected trace", "4.33.1/819816b2e0a3", "0df444a360ea", "bdab171985a",
        557, "true", 6239533, 95, 707426742, 65806873, 345324.096, 42436.822,
        "6239533/6239533; 16938205 events", "selected Expr printer included; no cost attribution"],
       ["unselected complete trace", "4.33.1/819816b2e0a3", "0df444a360ea", "bdab171985a",
        557, "true", 6239533, 95, 707426742, 65806873, 76159.001, 26947.472,
        "6239533/6239533; 16938205 events", "same-root exclusive attribution"]])

path_rows = [
    ("Functor.mk constructor", 41, "Functor.mk", "2603545634/908382620", 6239439, "constructor argument 5 is map field"),
    ("Functor.mk.map field", 56065, "lambda X", "2694535869/1421886623", 1902386, "three opened FVars X=6854 Y=6855 f=6856; 12 to 15 locals"),
    ("field opened body", 56066, "CategoryStruct.comp", "112683291/328646880", 1902385, "dependent-body child 3"),
    ("composition head/dependent source", 56070, "Equiv.proj", "", 111954, "function-head child of 56069"),
    ("inner map", 168026, "DFunLike.coe", "", 56294, "argument 7 of localization comp"),
    ("outer component wrapper", 224320, "DFunLike.coe", "3843764350/3216947545", 1734125, "argument 6 of localization comp"),
    ("outer NatTrans.app", 224335, "NatTrans.app", "671397566/2410510874", 1734110, "F.map f.1; object X.2"),
]
write("map-field-paths.tsv",
      ["path", "call", "head", "hashes", "calls", "context_and_event", "type_status", "evidence"],
      [[*r, ("inferred forall 3320619743/556090245; separate type probe"
              if r[1] == 56065 else
              "exact local types in compressed selected capture; inferred pair type not replayed"),
        "Direct root evidence"] for r in path_rows])

write("map-field-partition.tsv",
      ["region", "first_call", "last_call", "calls", "comparison_exclusive_ms",
       "reduction_exclusive_ms", "timing_class", "notes"],
      [["field type", "", "", 0, "0.000", "0.000", "same-root exclusive",
        "no separate type child under Functor.mk argument 5"],
       ["lambda/binder setup", 56065, 56065, 1, "0.051", "0.000", "same-root exclusive",
        "three FVars opened; binder domains have no recursive child event"],
       ["CategoryStruct.comp head and dependent source", 56070, 168023, 111954,
        "1233.482", "361.531", "same-root exclusive", "function comparison"],
       ["outer NatTrans.app value", 224335, 1958444, 1734110,
        "22258.326", "7253.223", "same-root exclusive", "includes underlying F.map and nested app"],
       ["inner Functor.map value", 168026, 224319, 56294,
        "638.743", "179.828", "same-root exclusive", "localization argument 7"],
       ["composition outside arguments", "disjoint", "disjoint", 27,
        "0.530", "0.340", "same-root exclusive", "remaining wrappers and six cheap arguments"],
       ["TOTAL map field", 56065, 1958450, 1902386,
        "24131.132", "7794.922", "same-root exclusive", "rows disjoint; unselected trace"]])

app_path = [
    ("outer app", 224335, "NatTrans.app", "671397566/2410510874", "arg6 F.map; arg7 Prod.snd"),
    ("underlying F.map", 224336, "Functor.map", "3731516042/3627424818", "arg7 nested app"),
    ("nested app", 224449, "NatTrans.app", "1235635793/1550037998", "arg6 F.map; arg7 Prod.snd"),
    ("nested app function", 224450, "NatTrans.proj.0", "2098151194/2027986070", "sources F.map hashes 1554928452/2227190857"),
    ("projection source after delta", 224451, "Quot.lift", "2063066496/358973348", "six arguments; source comparison"),
]
write("nattrans-app-paths.tsv",
      ["path", "call", "kind_head", "hashes", "exact_argument_or_source", "type_status", "evidence"],
      [[*r, ({224335: "inferred Quiver.Hom 1977821644/2583710189; separate type probe",
               224449: "inferred Quiver.Hom 1333171404/3913795597; separate type probe",
               224451: "inferred Quiver.Hom 4192850232/1577699198; separate type probe"}
              .get(r[1], "type from source construction; exact inferred pair type not captured")),
        "Direct root evidence + fresh full Expr capture"] for r in app_path] +
      [["outer app inferred Hom", "independent replay", "Quiver.Hom", "", "112002 calls, about 0.8 s",
        "prior direct child replay; overlaps value", "Direct child replay"]])

cost_rows = []
for parent in (224335, 224336, 224449, 224450, 224451):
    f = frames[parent]
    for c in f["children"]:
        cost_rows.append([parent, c["call"], c["kind"], c["index"], c["head"],
                          "/".join(c["hashes"]), c["calls"], ms(c["cmp_ns"]),
                          ms(c["red_ns"]), "same-root exclusive; unselected trace"])
write("nattrans-app-child-costs.tsv",
      ["parent", "child", "child_kind", "child_index", "head", "hashes", "calls",
       "comparison_exclusive_ms", "reduction_exclusive_ms", "timing_class"], cost_rows)

tree_rows = []
for call in (56065, 224335, 224336, 224449, 224450, 224451, 224469,
             224470, 1119305, 1399037):
    f = frames[call]
    tree_rows.append([f["parent"], call, f["head"], "/".join(f["hashes"]),
                      f["calls"], ms(f["cmp_ns"]), ms(f["red_ns"]),
                      "same-root exclusive; unselected trace"])
write("nattrans-app-recursive-tree.tsv",
      ["parent", "call", "head", "hashes", "calls", "comparison_exclusive_ms",
       "reduction_exclusive_ms", "timing_class"], tree_rows)

write("underlying-functor-map.tsv",
      ["path", "call", "head", "hashes", "calls", "relationship", "evidence"],
      [["outer app.arg6", 224335, "Functor.map", "334610774/3679580205", 1734109,
        "mapped natural transformation before WHNF", "Direct root evidence"],
       ["reduced underlying map", 224336, "Functor.map", "3731516042/3627424818", 1734109,
        "unfolds to Quot.lift application; arg5 is nested NatTrans.app", "Direct root evidence"],
       ["nested app.arg6", 224449, "Functor.map", "3385828358/1797128261", 1733994,
        "projection source before delta", "Direct root evidence"],
       ["nested app function source", 224450, "Functor.map", "1554928452/2227190857", 1733993,
        "paired NatTrans.proj.0 source; delta reaches Quot.lift", "Direct root evidence"],
       ["Quot.lift argument 3", 1119305, "lambda f", "2138485525/3184413570", 279732,
        "body enters Functor.map then whiskerRight", "Direct root evidence"]])

write("whiskerRight-aux5.tsv",
      ["path", "call", "head", "hashes", "calls", "comparison_exclusive_ms",
       "reduction_exclusive_ms", "parameters_and_role", "evidence"],
      [["curriedTensor.map projection", 194, "MonoidalCategoryStruct.whiskerRight",
        "2685485674/1447973046", 21, "0.237", "0.012",
        "projection exposes Sheaf.monoidalCategory._aux_5; not dominant", "Direct root evidence"],
       ["projected field", 195, "Sheaf.monoidalCategory._aux_5",
        "2767524639/4059679355", 20, "0.209", "0.012",
        "12 args: site/category/topology; 3 providers; 2 proofs; 4 whisker args; lazy delta exit",
        "Direct root evidence + fresh frame log"],
       ["declaration", "", "Sheaf.monoidalCategory._aux_5", "type=1833256203;value=3622113999",
        "", "", "", "regular:13; value=(tensorBifunctor ...).map f at Y",
        "Direct declaration probe"]])

frame_rows = []
outcome_re = re.compile(r"SDT_SM_OUTCOME call=(\d+).*?branch=(\S+) result=(\S+) children=(\d+)")
outcome_map = {int(m.group(1)): (m.group(2), m.group(3), m.group(4))
               for m in outcome_re.finditer(outcomes)}
delta_map = {}
argument_map = {}
projection_map = {}
active_delta = None
for line in outcomes.splitlines():
    if match := re.search(r"DCC_NS_DELTA call=(\d+)", line):
        active_delta = int(match.group(1))
        delta_map.setdefault(active_delta, []).append(line)
    elif line.startswith("DCC_NS_DELTA ") and active_delta is not None:
        delta_map[active_delta].append(line)
    elif match := re.search(r"SDT_SM_ARGUMENT call=(\d+)", line):
        argument_map.setdefault(int(match.group(1)), []).append(line)
    elif match := re.search(r"SDT_SM_PROJECTION call=(\d+)", line):
        projection_map[int(match.group(1))] = line
for call in (194, 56065, 224335, 224336, 224449, 224450, 224451,
             224469, 224470, 1119305, 1399037):
    f = frames[call]
    branch, result, children = outcome_map.get(call, ("unknown", "unknown", "unknown"))
    reductions = ";".join(f"{r['phase']}:{r['before_left']}/{r['before_right']}->{r['after_left']}/{r['after_right']}"
                          for r in f["reductions"])
    frame_rows.append([call, f["parent"], f["head"], "/".join(f["hashes"]),
                       branch, result, children, reductions, f["calls"],
                       ms(f["cmp_ns"]), ms(f["red_ns"]),
                       " | ".join(delta_map.get(call, [])),
                       projection_map.get(call, ""),
                       " | ".join(argument_map.get(call, [])),
                       "cost=unselected root trace; exit=fresh counter frame"])
write("kernel-strategy-frames.tsv",
      ["call", "parent", "head", "hashes", "exit_branch", "result", "direct_children",
       "WHNF_before_after", "calls", "comparison_exclusive_ms", "reduction_exclusive_ms",
       "lazy_delta_attempts_hints_actions", "projection_sources", "application_arguments",
       "evidence"], frame_rows)

write("mapcomp-validation.tsv",
      ["occurrence", "call", "FVar", "local_decls", "root_calls", "root_comparison_ms",
       "root_reduction_ms", "replay_calls", "cache_success_hits", "cache_success_misses",
       "interpretation"],
      [["standalone map field", 56065, "X=6854 Y=6855 f=6856", 15, 1902386,
        "24131.132", "7794.922", 1902433, "", "", "one generated map field"],
       ["map_comp RHS map g", 3944975, "g=249637", 17, 1398945,
        "17043.883", "6735.416", 1902432, 320909, 1405086,
        "same pattern; different opposite partner and root cache state"],
       ["map_comp RHS map f", 5343920, "f=249636", 17, 895554,
        "9445.535", "3322.104", 1902432, 205450, 899351,
        "same pattern; exact causal split of root-charge difference unknown"],
       ["map_comp LHS map composite", 2154581, "f and g", 17, 1790391,
        "22541.887", "8079.244", "", "", "", "validation only"]])

write("hypotheses.tsv", ["hypothesis", "verdict", "evidence_class", "limitation"],
      [["one map field costs about 1.9 million recursive calls", "established",
        "Direct root evidence", "trace timing depends on observer"],
       ["nested NatTrans.app enters a paired NatTrans.proj source", "established",
        "Direct root evidence + Direct source/Kernel evidence", ""],
       ["Quot.lift source pair accounts for most app value work", "established",
        "Direct root evidence", "1,733,993/1,733,996 calls at nested app"],
       ["Quot.lift cost is one isolated proof or projection", "rejected",
        "Direct root evidence", "three major arguments split the cost"],
       ["Sheaf aux5 projection itself costs the map field", "rejected",
        "Direct root evidence", "downstream transmission link; exact occurrence in Quot.lift not established"],
       ["different RHS root charges follow from better cache reuse", "unknown",
        "Inference", "success-hit fractions are similar; opposite partners differ"]])

write("type-probes.tsv",
      ["selected_call", "operand_head", "inferred_type_head", "left_type_hash",
       "right_type_hash", "root_calls", "obligation", "evidence"],
      [[56065, "lambda", "forall", 3320619743, 556090245, 6239533,
        "unchanged; observational inference", "Direct selected-frame type probe"],
       [224335, "NatTrans.app", "Quiver.Hom", 1977821644, 2583710189, 6239533,
        "unchanged; observational inference", "Direct selected-frame type probe"],
       [224449, "NatTrans.app", "Quiver.Hom", 1333171404, 3913795597, 6239533,
        "unchanged; observational inference", "Direct selected-frame type probe"],
       [224451, "Quot.lift", "Quiver.Hom", 4192850232, 1577699198, 6239533,
        "unchanged; observational inference", "Direct selected-frame type probe"]])

write("expr-size-dag.tsv",
      ["expression", "left_tree_nodes", "right_tree_nodes", "left_structural_DAG_nodes",
       "right_structural_DAG_nodes", "pointer_equal", "evidence", "limitation"],
      [["uncurried map constructor field", 565629, 487437, 620, 501, "false",
        "prior direct child structural probe", "same constructor fields; not an allocated-byte count"],
       ["opened map_comp RHS map g", 560819, 482627, 604, 484, "false",
        "prior root-connected structural probe", "different opened FVar from standalone field"],
       ["opened map_comp RHS map f", 560819, 482627, 604, 484, "false",
        "prior root-connected structural probe", "different opened FVar from map g"]])

(out / "selected-summary.tsv").write_text("\n".join(summary) + "\n")
(out / "selected-contexts.txt").write_text((scratch / "selected-contexts.txt").read_text())
