#!/usr/bin/env python3
"""Build a bounded-size inventory of every captured comparison."""

import csv
import gzip
import re
from pathlib import Path


ROOT = Path(__file__).resolve().parent
DATA = ROOT / "data"
TRACE = DATA / "meta-trace.out.gz"
HEADER = "| Run / event ID | Side | Semantic role | Pretty-printed pair (excerpt where marked) | Lossless raw capture |\n| --- | --- | --- | --- | --- |\n"


def read_capture(path):
    if path.suffix == ".gz":
        with gzip.open(path, "rt") as stream:
            return stream.read(2048)
    with path.open() as stream:
        return stream.read(2048)


def flat(value):
    return " ".join(value.split()).replace("|", "\\|").replace("`", "'")


def excerpt(value, limit=320):
    value = flat(value)
    return value if len(value) <= limit else value[:limit] + " ... [excerpt]"


def role(value):
    for needle, label in [
        ("curriedTensor_hasLeftDerivedFunctor₂", "generic derivedness field"),
        ("DerivedMonoidal.instMonoidalCategory", "MC-D' provider"),
        ("DerivedMonoidal.tensorObjAux", "D' tensor field"),
        ("DerivedCategory.instMonoidalCategory._aux_1", "specialized tensor auxiliary"),
        ("monoidalCategoryOfMonoidalClosedBraidedCategory", "MC-D provider"),
        ("MonoidalCategoryStruct.tensorObj", "tensorObj projection"),
        ("MonoidalCategoryStruct.whiskerLeft", "whiskerLeft projection"),
        ("MonoidalCategoryStruct.whiskerRight", "whiskerRight projection"),
        ("IsLeftDerivedFunctor₂", "derivedness Type"),
        ("curriedTensor", "curried tensor"),
        ("μNatTrans", "lax tensor comparison"),
    ]:
        if needle in value:
            return label
    return "Meta DefEq operand"


def row(event, side, semantic, left, right, raw):
    pair = f"L: `{excerpt(left)}`<br>R: `{excerpt(right)}`"
    return f"| {event} | {side} | {semantic} | {pair} | {raw} |\n"


rows = []
with gzip.open(TRACE, "rt") as stream:
    current = None
    for lineno, line in enumerate(stream, 1):
        if re.match(r"\s*\[Meta\.", line):
            if current:
                start, lines = current
                body = "".join(lines)
                if "=?=" in body:
                    left, right = body.split("=?=", 1)
                    left = re.sub(r"^.*?\[Meta\.isDefEq\]\s*", "", left, count=1, flags=re.S)
                    rows.append(row(f"M:L{start}", "left / right", role(body), left, right,
                                    f"[trace](data/meta-trace.out.gz) line {start}"))
            current = (lineno, [line]) if "[Meta.isDefEq]" in line else None
        elif current:
            current[1].append(line)
    if current:
        start, lines = current
        body = "".join(lines)
        if "=?=" in body:
            left, right = body.split("=?=", 1)
            left = re.sub(r"^.*?\[Meta\.isDefEq\]\s*", "", left, count=1, flags=re.S)
            rows.append(row(f"M:L{start}", "left / right", role(body), left, right,
                            f"[trace](data/meta-trace.out.gz) line {start}"))
meta_count = len(rows)

static_count = 0
for expected in sorted(DATA.glob("A-*-expected.raw.gz")):
    inferred = DATA / expected.name.replace("-expected.raw.gz", "-inferred.raw.gz")
    if not inferred.exists():
        continue
    key = expected.name.removesuffix("-expected.raw.gz")
    rows.append(row(f"A:{key}", "inferred / expected", key.replace("A-", "").replace("-", " "),
                    read_capture(inferred), read_capture(expected),
                    f"[L](data/{inferred.name}) / [R](data/{expected.name})"))
    static_count += 1
for inferred_name in ("A-meta-inferred.raw.gz", "A-kernel-inferred.raw.gz"):
    inferred = DATA / inferred_name
    expected = DATA / "A-expected.raw.gz"
    rows.append(row(f"A:{inferred.stem}", "inferred / expected", "complete declaration Type",
                    read_capture(inferred), read_capture(expected),
                    f"[L](data/{inferred.name}) / [R](data/{expected.name})"))
    static_count += 1

stm_count = 0
for left in sorted(DATA.glob("stm-*-left.raw.gz")):
    right = DATA / left.name.replace("-left.raw.gz", "-right.raw.gz")
    if not right.exists():
        continue
    key = left.name.removesuffix("-left.raw.gz")
    rows.append(row(f"STM:{key}", "left / right", key.replace("stm-", "").replace("-", " "),
                    read_capture(left), read_capture(right),
                    f"[L](data/{left.name}) / [R](data/{right.name})"))
    stm_count += 1

for event, semantic, left_name, right_name in (
    ("STM:outer", "outer equality Type", "stm-checked-type.raw.gz", "stm-stored-type.raw.gz"),
    ("STM:q-left-beta", "left transport wrapper / beta result", "stm-q-left.raw.gz", "stm-q-beta-left.raw.gz"),
    ("STM:q-right-beta", "right transport wrapper / beta result", "stm-q-right.raw.gz", "stm-q-beta-right.raw.gz"),
    ("C:aligned-left", "original compiled source / STM left", "C-specialized-source.raw.gz", "C-aligned-stm-left.raw.gz"),
    ("C:aligned-right", "original compiled source / STM right", "C-specialized-source.raw.gz", "C-aligned-stm-right.raw.gz"),
):
    left = DATA / left_name
    right = DATA / right_name
    rows.append(row(event, "left / right", semantic, read_capture(left), read_capture(right),
                    f"[L](data/{left_name}) / [R](data/{right_name})"))
    stm_count += 1

prior_count = 0
prior = ROOT.parent / "sdtbs" / "COMPARED-PAIRS.tsv"
if prior.exists():
    with prior.open(newline="") as stream:
        for item in csv.DictReader(stream, delimiter="\t"):
            links = []
            for label, key in (("L", "left_raw"), ("R", "right_raw")):
                if item[key]:
                    links.append(f"[{label}](../sdtbs/data/{item[key]})")
            rows.append(row(f"R33:{item['run_root_call']}:{item['stage']}", item["side"],
                            item["role"], item["left_excerpt"], item["right_excerpt"],
                            " / ".join(links)))
            prior_count += 1

max_bytes = 4_500_000
parts = []
current_rows = []
current_size = len(HEADER.encode())
for item in rows:
    size = len(item.encode())
    if current_rows and current_size + size > max_bytes:
        parts.append(current_rows)
        current_rows = []
        current_size = len(HEADER.encode())
    current_rows.append(item)
    current_size += size
if current_rows:
    parts.append(current_rows)

for index, entries in enumerate(parts, 1):
    destination = ROOT / f"COMPARED-PAIRS-{index:02d}.md"
    destination.write_text(f"# Compared Pairs {index}\n\n" + HEADER + "".join(entries))

summary = (
    "# Compared-pair inventory\n\n"
    f"Meta trace pairs: {meta_count}; direct raw pairs: {static_count}; "
    f"STM pairs: {stm_count}; prior Kernel pairs re-indexed: {prior_count}; "
    f"total listed: {len(rows)}.\n\n"
    "Every table row identifies the run/event, side, role, displayed operand pair, and "
    "lossless raw capture. Long displays are marked as excerpts; the linked capture is complete. "
    "Meta event IDs are physical line numbers in the compressed trace after decompression. "
    "The R33 rows retain their own root IDs and belong to the earlier observational replay.\n\n"
    + "\n".join(f"- [Part {i}](COMPARED-PAIRS-{i:02d}.md): {len(entries)} rows"
                for i, entries in enumerate(parts, 1)) + "\n"
)
(ROOT / "COMPARED-PAIRS.md").write_text(summary)
print(f"meta={meta_count} direct={static_count} stm={stm_count} prior={prior_count} total={len(rows)} parts={len(parts)}")
