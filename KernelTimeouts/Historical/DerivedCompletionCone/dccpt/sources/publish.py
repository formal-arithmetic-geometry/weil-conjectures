#!/usr/bin/env python3
"""Stage the bounded DCC proof-Type evidence and archive checksum index."""
import csv
import hashlib
import shutil
import sys
from pathlib import Path

work, archive, lean_source, published = map(Path, sys.argv[1:5])
published.mkdir(parents=True, exist_ok=True)
max_bytes = 5 * 1024 * 1024
files = []


def add(source, relative):
    if not source.is_file():
        raise FileNotFoundError(source)
    destination = published / relative
    destination.parent.mkdir(parents=True, exist_ok=True)
    shutil.copy2(source, destination)
    if destination.stat().st_size > max_bytes:
        raise ValueError(f"over 5 MiB: {relative}")
    files.append(relative)


for name in (
    "proof-type-ledger.tsv", "nested-type-abstraction-events.tsv",
    "proof-type-comparison.tsv", "provider-occurrence-ledger.tsv",
    "tensor-construction-ledger.tsv", "root-to-functormk-path.tsv",
    "functor-field-differences.tsv", "functor-field-proof-occurrences.tsv",
    "functor-field-proof-paths.tsv",
    "functor-field-control-regions.tsv", "heartbeat-control-summary.tsv",
    "control-paths.tsv", "functor-field-descendants.tsv", "binder-index-map.tsv",
    "provider-domain-comparison.tsv", "functor-field-types.tsv",
    "functor-comp-control-regions.tsv",
):
    add(work / "reduced" / name, name)
for name in ("proof-type-probe.out", "provider-domains-probe.out", "root-chain-events.jsonl"):
    add(work / name, name)
for source in sorted((work / "reduced/proof-generated-declarations").iterdir()):
    add(source, f"proof-generated-declarations/{source.name}")
for source in sorted((work / "reduced/provider-pre-post-exprs").iterdir()):
    add(source, f"provider-pre-post-exprs/{source.name}")
for source in sorted((archive / "baseline-chain-blocks").glob("*.zst")):
    number = int(source.name.split("-", 1)[0])
    if number <= 11:
        add(source, f"functor-mk-operands/chain/{source.name}")
for name in ("baseline-functor-local-context.txt.zst", "comp-b-local-context.txt.zst"):
    add(archive / name, f"functor-mk-operands/{name}")
for side in ("left", "right"):
    for source in sorted((archive / "baseline-functor-fields").glob(f"{side}-*.zst")):
        add(source, f"functor-mk-operands/fields/{source.name}")
    for source in sorted((archive / "align_1_3-functor-fields").glob(f"{side}-*.zst")):
        add(source, f"functor-mk-operands/control-align-1-3/{source.name}")
for run in ("baseline", "all", "align_1_3", "align_1", "align_3", "only_1", "only_3"):
    add(archive / f"{run}-path.tsv.zst", f"controls/{run}-path.tsv.zst")

sources = {
    "AbstractNestedProofs.observer.lean": lean_source / "src/Lean/Meta/AbstractNestedProofs.lean",
    "type_checker.observer.cpp": lean_source / "src/kernel/type_checker.cpp",
    "ProofTypeProbe.lean": work / "ProofTypeProbe.lean",
    "ProviderDomainsProbe.lean": work / "ProviderDomainsProbe.lean",
    "run-controls.sh": work / "run-controls.sh",
    "run-early.sh": work / "run-early.sh",
}
for source in sorted(work.glob("*.py")):
    if source.name == "verify.py":
        continue
    sources[source.name] = source
for name, source in sources.items():
    add(source, f"sources/{name}")
add(Path.home() / "kt/repo/KernelTimeouts/Historical/DerivedCompletionCone/dcchb/control-validation.tsv",
    "control-validation.tsv")

for directory, title in (
    ("functor-mk-operands", "Functor constructor operands"),
    ("provider-pre-post-exprs", "Provider and tensor expressions"),
    ("proof-generated-declarations", "Generated proof declarations"),
    ("sources", "Observer, probe, and reducer sources"),
    ("controls", "Bounded C7 path traces"),
):
    names = sorted(rel for rel in files if rel.startswith(directory + "/"))
    index = published / directory / "INDEX.md"
    index.write_text("# " + title + "\n\n" + "\n".join(
        f"- [{Path(rel).name}]({Path(rel).relative_to(directory).as_posix()})"
        for rel in names) + "\n")
    files.append(f"{directory}/INDEX.md")

archive_items = [archive / "stage-types.out.zst", archive / "baseline-chain-exprs.txt.zst",
                 archive / "baseline-chain-blocks/12-call-197548-root_chain.txt.zst",
                 archive / "late-eq-parent-exprs.txt.zst",
                 archive / "early-binder-exprs.txt.zst",
                 archive / "early-binder-blocks/02-call-589656-early_map_binder.txt.zst"]
for run in ("baseline", "all", "align_1_3", "align_1", "align_3", "only_1", "only_3"):
    for suffix in ("path.tsv.zst", "functor-exprs.txt.zst"):
        source = archive / f"{run}-{suffix}"
        if source.exists():
            archive_items.append(source)


def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as f:
        for block in iter(lambda: f.read(4 * 1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


with (published / "CAPTURE-SHA256.tsv").open("w", newline="") as f:
    writer = csv.writer(f, delimiter="\t", lineterminator="\n")
    writer.writerow(["location", "bytes", "sha256"])
    for rel in sorted(files):
        source = published / rel
        writer.writerow([rel, source.stat().st_size, digest(source)])
    for source in sorted(set(archive_items)):
        if source.is_file():
            writer.writerow(["archive/" + source.relative_to(archive).as_posix(),
                             source.stat().st_size, digest(source)])

total = sum((published / rel).stat().st_size for rel in files)
print(f"published_files={len(files)+1} published_bytes={total} max_file={max((published/rel).stat().st_size for rel in files)}")
