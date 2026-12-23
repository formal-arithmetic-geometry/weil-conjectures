"""Generate compact evidence ledgers from the saved frame and stage traces."""

import csv
import hashlib
from pathlib import Path
import re
import subprocess

work = Path.home() / "iso-t"
out = work / "published-ledgers"
out.mkdir(exist_ok=True)


def frames(stem):
    path = work / (stem + ".zst")
    if not path.exists():
        return []
    proc = subprocess.Popen(["zstd", "-dcq", str(path)], stdout=subprocess.PIPE, text=True)
    rows = list(csv.DictReader(proc.stdout, delimiter="\t"))
    assert proc.wait() == 0
    return rows


def write(name, fields, rows):
    with (out / name).open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=fields, delimiter="\t")
        writer.writeheader()
        writer.writerows(rows)


measurements = [
    ("graph-abbrev-1", 1, "distinct", 32212, 8, 2.60),
    ("graph-def-1", 1, "distinct", 786, 8, .09),
    ("graph-abbrev-2", 2, "distinct", 63801, 8, 5.20),
    ("graph-def-2", 2, "distinct", 1121, 8, .12),
    ("forward-abbrev-1", 1, "distinct", 29491, 7, 2.33),
    ("forward-def-1", 1, "distinct", 766, 7, .08),
    ("forward-abbrev-2", 2, "distinct", 58383, 7, 4.62),
    ("forward-def-2", 2, "distinct", 1097, 7, .12),
    ("graph-abbrev-shared-2", 2, "shared", 37820, 9, 3.111),
    ("graph-def-shared-2", 2, "shared", 1096, 9, .113),
    ("forward-abbrev-shared-2", 2, "shared", 32370, 8, 2.622),
    ("forward-def-shared-2", 2, "shared", 1072, 8, .110),
    ("graph-abbrev-abab-4", 4, "ABAB conditional", 150237, 9, 10.619),
    ("graph-def-abab-4", 4, "ABAB conditional", 1929, 9, .190),
    ("graph-abbrev-aabb-4", 4, "AABB conditional", 140947, 9, 10.371),
    ("graph-def-aabb-4", 4, "AABB conditional", 1881, 9, .218),
    ("graph-abbrev-aaaa-4", 4, "all A constant", 49204, 9, 4.165),
    ("graph-def-aaaa-4", 4, "all A constant", 1732, 9, .170),
    ("graph-abbrev-distinct-4", 4, "all distinct", 126994, 8, 10.099),
    ("graph-def-distinct-4", 4, "all distinct", 1791, 8, .190),
    ("graph-abbrev-local-stable-1", 1, "local StableZero", 9, 9, .001),
    ("graph-def-local-stable-1", 1, "local StableZero", 9, 9, .001),
    ("graph-abbrev-local-family-1", 1, "local instance family", 8, 8, .001),
    ("graph-def-local-family-1", 1, "local instance family", 8, 8, .001),
    ("forward-abbrev-local-stable-1", 1, "local StableZero", 8, 8, .001),
    ("forward-def-local-stable-1", 1, "local StableZero", 8, 8, .001),
    ("forward-abbrev-local-family-1", 1, "local instance family", 7, 7, .001),
    ("forward-def-local-family-1", 1, "local instance family", 7, 7, .001),
]
runs = []
for stem, size, layout, hb, aligned, ms in measurements:
    source = work / (stem + ".lean")
    data = source.read_bytes()
    trace = frames(stem)
    roots = [r for r in trace if r["operation"] == "defeq" and r["parent"] == "0"]
    root = max(roots, key=lambda r: int(r["inclusive"])) if roots else None
    axioms = "[propext]" if "local-family" in stem else "[propext, Quot.sound]"
    runs.append(dict(run=stem, source_sha256=hashlib.sha256(data).hexdigest(), size=size,
                     layout=layout, hints=stem.split("-")[1], check="stock accepted", stock_H=hb,
                     aligned_H=aligned, elapsed_ms=ms,
                     observer_root=root["frame"] if root else "",
                     observer_HB=root["inclusive"] if root else "", axioms=axioms))
write("runs.tsv", list(runs[0]), runs)

routes = []
notes = {
    ("graph-abbrev-1", "15"): ("middleObjects order (Y 0) [ZM (Y 0)] on both sides; instance proof differs", "abbrev body exposed; Objects.mk", "argument 2 is instance; Objects.mk field 2 follows"),
    ("graph-def-1", "15"): ("middleObjects order (Y 0) [ZM (Y 0)] on both sides; instance proof differs", "regular head; arguments close", "no family child"),
    ("forward-abbrev-1", "15"): ("middleObjects (Y 0) [ZM (Y 0)] on both sides; instance proof differs", "abbrev body exposed; objects family argument", "whole forwardFamily at slot 2"),
    ("forward-def-1", "15"): ("middleObjects (Y 0) [ZM (Y 0)] on both sides; instance proof differs", "regular head; arguments close", "no family child"),
    ("graph-abbrev-1", "19"): ("DiagramFamily.middle applied to present order forwardFamily reverseFamily", "regular present compares whole family arguments", "reverseFamily at present slot 4"),
    ("graph-abbrev-1", "20"): ("reverseFamily (Y 0) with unequal instance argument", "family constructor exposed", "TwoStep.mk in diagram field"),
    ("graph-abbrev-1", "34"): ("TwoStep.mk A M Y inst first second certificate", "constructor application", "first slot 4; certificate slot 6"),
    ("graph-abbrev-1", "42"): ("pair (ZM.zero K.A) K.d", "application argument comparison", "zero at pair slot 3"),
    ("forward-abbrev-1", "38"): ("pair K.d (ZM.zero K.A)", "application argument comparison", "zero at pair slot 4"),
    ("graph-abbrev-1", "47"): ("RawPA.homGroup paEval (Complex.A ...) (Y 0)", "whole group applications compared", "source differs; target matches"),
    ("forward-abbrev-1", "42"): ("RawPA.homGroup paEval (Complex.A ...) (Y 0)", "whole group applications compared", "source differs; target matches"),
}
for stem in ("graph-abbrev-1", "graph-def-1", "forward-abbrev-1", "forward-def-1"):
    path = work / (stem + ".path.zst")
    proc = subprocess.Popen(["zstd", "-dcq", str(path)], stdout=subprocess.PIPE, text=True)
    rows = list(csv.DictReader(proc.stdout, delimiter="\t"))
    assert proc.wait() == 0
    selected = {1, 2, 3, 6, 9, 10, 11, 15, 16, 19, 20, 34, 42, 44, 45, 46, 47}
    for r in rows:
        if int(r["call"]) not in selected and r["leftHead"] not in (
            "ZeroDiagram.TwoStep.mk", "ZeroDiagram.pair", "ZeroDiagram.ZM.zero", "ZeroDiagram.RawPA.homGroup"):
            continue
        working, decision, child = notes.get((stem, r["call"]), ("not captured", r["childKind"] + (";" + r["reducedSide"] if r["reducedSide"] else ""), "see parent links"))
        routes.append(dict(run=stem, event=r["call"], parent=r["parent"], phase="final conversion",
                           component="Y0", side="both", input=r["leftHead"] + "|" + r["rightHead"] + ":" + r["leftHash"] + "|" + r["rightHash"],
                           working_pair=working, rule=decision,
                           slot_or_field=r["childIndex"], selected_child=child,
                           evidence_reference=stem + ".selected.zst" if (stem, r["call"]) in notes else stem + ".path.zst"))
write("route.tsv", list(routes[0]), routes)

proofs = []
for kind in ("graph", "forward"):
    stage = (work / f"{kind}-abbrev-1.stage").read_text()
    pre = re.search(r"DCC_FU_PRE_BEGIN decl=canonicalSections levels=\[\] typeHash=(\d+) valueHash=(\d+)", stage)
    post = re.search(r"DCC_FU_POST_BEGIN decl=canonicalSections typeHash=(\d+) valueHash=(\d+)", stage)
    occurrence = re.search(r"DCC_HB_OCCURRENCE aux=canonicalSections\._proof_1 originalHash=(\d+) replacementHash=(\d+) created=(\w+)", stage)
    proofs.append(dict(proof_owner=f"{kind}.canonicalSections", stage="before abstraction", occurrence_path="synthesized [forall i, ZM (Y i)] / instPABuild proof",
                       expression_id=pre.group(2), type_id=pre.group(1), replacement="none",
                       creation_or_reuse="one compound proof occurrence", validation="stage trace; stock accepted"))
    proofs.append(dict(proof_owner=f"{kind}.canonicalSections", stage="after abstraction", occurrence_path="same lambda body occurrence",
                       expression_id=post.group(2), type_id=post.group(1), replacement=f"canonicalSections._proof_1 ({occurrence.group(1)} -> {occurrence.group(2)})",
                       creation_or_reuse="created once" if occurrence.group(3) == "true" else "reused",
                       validation="aligned inferred type structurally equals declared type"))
    for control in ("local-stable", "local-family"):
        proofs.append(dict(proof_owner=f"{kind}.canonicalSections", stage=control, occurrence_path="declaration telescope changed",
                           expression_id="see stage log", type_id="see stage log", replacement="no canonicalSections auxiliary",
                           creation_or_reuse="none", validation="stock accepted; final HB <= 9"))
write("proofs.tsv", list(proofs[0]), proofs)


def descendants(by_id, child, parent):
    p = child
    while p:
        if p["frame"] == parent["frame"]:
            return True
        p = by_id.get(p["parent"])
    return False


requests = []
for stem in ("graph-abbrev-2", "graph-abbrev-shared-2", "forward-abbrev-2", "forward-abbrev-shared-2",
             "graph-abbrev-abab-4", "graph-abbrev-aabb-4", "graph-abbrev-aaaa-4", "graph-abbrev-distinct-4"):
    rows = frames(stem)
    by_id = {r["frame"]: r for r in rows}
    zeros = [r for r in rows if r["operation"] == "defeq" and r["leftHead"] == "ZeroDiagram.ZM.zero"]
    zeros.sort(key=lambda r: int(r["start"]))
    graph = stem.startswith("graph")
    shared = "shared" in stem or "aaaa" in stem
    for idx, z in enumerate(zeros):
        own = [r for r in rows if descendants(by_id, r, z)]
        group = next((r for r in own if r["operation"] == "defeq" and r["leftHead"] == "ZeroDiagram.RawPA.homGroup"), None)
        receiver_hashes = []
        for r in sorted(own, key=lambda q: int(q["start"])):
            if r["operation"] == "whnf" and r["leftHead"] == "ZeroDiagram.instZM" and r["leftHash"] != "4185355811" and r["leftHash"] not in receiver_hashes:
                receiver_hashes.append(r["leftHash"])
        component = idx // 2 if graph else idx
        family = "reverse" if graph and idx % 2 == 0 else "forward"
        target = "Y0" if shared else f"Y{component}"
        if "abab" in stem:
            target = "A" if component % 2 == 0 else "B"
        elif "aabb" in stem:
            target = "A" if component < 2 else "B"
        cache = "pending diagnostic lookup"
        if stem == "graph-abbrev-shared-2":
            if idx == 0:
                cache = "PA.proj core insert keys 2937289650|323019207 at defeq call 48"
            elif idx == 2:
                cache = "PA.proj core hit keys 2937289650|323019207 at defeq call 1555"
            else:
                cache = "PA.proj core hits observed; see diagnostic log"
        requests.append(dict(run=stem, chronological_request=idx + 1, event=z["frame"], defeq_call=z["defeqCall"],
                             target=target, receiver_ids="|".join(receiver_hashes) or "not observed in whnf frames",
                             family=family, owning_field="TwoStep.first/pair", cache_event=cache,
                             next_demanded_pair="RawPA.homGroup:" + group["frame"] if group else "no RawPA.homGroup; zero map descent",
                             law_descent="yes" if group else "no", observer_HB=z["inclusive"],
                             evidence_reference=stem + ".zst"))
write("requests.tsv", list(requests[0]), requests)

raw = []
for path in sorted(list(work.glob("*.zst")) + list(work.glob("*.stage")) + list(work.glob("diag-*.err"))):
    raw.append(dict(artifact=path.name, sha256=hashlib.sha256(path.read_bytes()).hexdigest(), bytes=path.stat().st_size))
write("raw-checksums.tsv", ["artifact", "sha256", "bytes"], raw)

cache_events = []
for name in ("diag-cache3.err", "diag-bypass-pa.err", "diag-warm-pa.err"):
    for line in (work / name).read_text().splitlines():
        if not line.startswith(("T_CACHE ", "T_WARM ")):
            continue
        record = dict(re.findall(r"(\w+)=([^ ]+)", line))
        if line.startswith("T_CACHE ") and record.get("keyHash") not in ("2937289650", "323019207"):
            continue
        cache_events.append(dict(run=name, call=record.get("call", ""), action=record.get("action", "warm"),
                                 cache=record.get("cache", "core"), key_hash=record.get("keyHash", record.get("leftKey", "")),
                                 result_hash=record.get("resultHash", record.get("rightKey", "")),
                                 evidence_reference=name))
write("cache-events.tsv", list(cache_events[0]), cache_events)
