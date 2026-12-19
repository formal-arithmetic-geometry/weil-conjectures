#!/usr/bin/env python3
"""Index complete DCC trace blocks without truncating their archived expressions."""

import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path

ROUND = Path.home() / "wtl"
ARCHIVE = Path.home() / "wtl-archive"
NAMES = ("CategoryTheory.MonoidalCategoryStruct.whiskerLeft",
         "CategoryTheory.MonoidalCategoryStruct.whiskerRight")
KEYS = {("comparison", "35", "LEFT", None),
        ("comparison", "35", "RIGHT", None),
        ("comparison", "35", "ARG_LEFT", "2"),
        ("comparison", "35", "ARG_RIGHT", "2"),
        ("comparison", "36", "LEFT", None),
        ("comparison", "36", "RIGHT", None),
        ("comparison", "589656", "LEFT", None),
        ("comparison", "589656", "RIGHT", None),
        ("comparison", "589679", "ARG_LEFT", "5"),
        ("comparison", "589679", "ARG_LEFT", "6"),
        ("comparison", "589679", "ARG_RIGHT", "5"),
        ("comparison", "589679", "ARG_RIGHT", "6"),
        ("comparison", "1766461", "LEFT", None),
        ("comparison", "1766461", "RIGHT", None),
        ("origin", "1766345.11", "BEFORE", None),
        ("origin", "1766345.11", "AFTER", None),
        ("origin", "1766346.14", "BEFORE", None),
        ("origin", "1766346.14", "AFTER", None),
        ("origin", "1766346.28", "AFTER", None),
        ("origin", "1766346.29", "BEFORE", None),
        ("origin", "35.1", "AFTER", None),
        ("origin", "35.5", "AFTER", None),
        ("origin", "1766459.2", "BEFORE", None),
        ("origin", "1766459.2", "AFTER", None),
        ("reduction", "35", "AFTER_LEFT", None),
        ("reduction", "35", "AFTER_RIGHT", None)}


def header(line):
    parts = line.strip().split()
    return {"record": parts[0].lower(), **dict(piece.split("=", 1)
            for piece in parts[1:] if "=" in piece)}


def scan(filename, output):
    reader = subprocess.Popen(["zstdcat", str(ARCHIVE / filename)], stdout=subprocess.PIPE)
    rows = []
    current = None
    block = None
    argument = None
    raw = None
    digest = None
    size = 0
    names = None
    for encoded in reader.stdout:
        line = encoded.decode()
        if line.startswith(("COMPARISON ", "REDUCTION ", "ORIGIN ")):
            current = header(line)
            argument = None
            continue
        if line.startswith("ARG index="):
            argument = line.split()[1].split("=", 1)[1]
            continue
        if current is None:
            continue
        if line.endswith("_BEGIN\n"):
            block = line[:-7]
            digest = hashlib.sha256()
            size = 0
            names = {name: 0 for name in NAMES}
            identity = current.get("event", current.get("call"))
            key = (current["record"], identity, block,
                   argument if block.startswith("ARG_") else None)
            raw = [] if key in KEYS else None
            continue
        if block and line == block + "_END\n":
            identity = current.get("event", current.get("call"))
            row = {"source": filename, "kind": current["record"],
                   "id": identity, "parent": current.get("parent"),
                   "stack": current.get("stack"), "side": current.get("side"),
                   "child_kind": current.get("childKind"),
                   "child_index": current.get("childIndex"),
                   "operation": current.get("operation",
                   current.get("kind")), "declaration": current.get("declaration"),
                   "field": current.get("field"), "argument": argument if block.startswith("ARG_") else None,
                   "block": block, "bytes": size, "sha256": digest.hexdigest(),
                   "named_whiskers": names}
            if raw is not None:
                payload = b"".join(raw)
                prefix = "fwtr-" if output.startswith("forward-") else ""
                label = f"{prefix}{current['record']}-{identity}-{block.lower()}"
                if current["record"] == "reduction":
                    label += "-" + current["kind"]
                if row["argument"] is not None:
                    label += "-" + row["argument"]
                destination = ARCHIVE / f"{label}.expr.zst"
                subprocess.run(["zstd", "-q", "-T1", "-3", "-f", "-o", str(destination)],
                               input=payload, check=True)
                rendered = subprocess.run(["python3", str(Path.home() / "expr-tools/exprpp.py"),
                                           "1000000"], input=payload, capture_output=True,
                                          check=True).stdout
                render_dest = ARCHIVE / f"{label}.rendered.zst"
                subprocess.run(["zstd", "-q", "-T1", "-3", "-f", "-o", str(render_dest)],
                               input=rendered, check=True)
                row["raw_capture"] = destination.name
                row["rendered_capture"] = render_dest.name
                row["rendered_bytes"] = len(rendered)
            rows.append(row)
            block = None
            raw = None
            continue
        if block:
            digest.update(encoded)
            size += len(encoded)
            if raw is not None:
                raw.append(encoded)
            if "`CategoryTheory.MonoidalCategoryStruct.whisker" in line:
                for name in NAMES:
                    names[name] += len(re.findall(r"`" + re.escape(name) + r"\b", line))
    if reader.wait() != 0:
        raise RuntimeError(f"failed to read {filename}")
    with (ROUND / output).open("w") as stream:
        for row in rows:
            stream.write(json.dumps(row, separators=(",", ":")) + "\n")
    print(filename, len(rows), "blocks", sum(row["bytes"] for row in rows), "raw bytes")


if __name__ == "__main__":
    scan(sys.argv[1], sys.argv[2])
