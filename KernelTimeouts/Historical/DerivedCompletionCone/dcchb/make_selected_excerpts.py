#!/usr/bin/env python3
"""Publish bounded views of full selected Kernel captures retained in archive."""

import csv
import subprocess
import sys
from collections import deque
from pathlib import Path

archive = Path(sys.argv[1])
dest = Path(sys.argv[2])
dest.mkdir(parents=True, exist_ok=True)
with (archive / "INDEX.tsv").open() as f:
    rows = list(csv.DictReader(f, delimiter="\t"))

for row in rows:
    source = archive / row["file"]
    if row["label"] == "root_entry":
        (dest / row["file"]).write_bytes(source.read_bytes())
        continue
    proc = subprocess.Popen(["zstd", "-dc", str(source)], stdout=subprocess.PIPE)
    first = bytearray()
    last = deque()
    tail_size = 0
    total = 0
    markers = []
    section = None
    sections = {name: bytearray() for name in ("LEFT", "RIGHT", "PARENT_LEFT", "PARENT_RIGHT")}
    locals_summary = []
    for line in proc.stdout:
        total += len(line)
        if len(first) < 131072:
            first.extend(line[:131072 - len(first)])
        if line.endswith(b"_BEGIN\n") or line.endswith(b"_END\n") or line.startswith(b"LOCAL_CONTEXT_COUNT="):
            markers.append((total - len(line), line.decode("utf-8", "replace").rstrip()))
        marker = line.decode("utf-8", "replace").strip() if len(line) < 128 else ""
        if marker.endswith("_BEGIN"):
            section = marker.removesuffix("_BEGIN")
        elif marker.endswith("_END"):
            section = None
        elif marker.startswith("LOCAL_DECL ") or marker.startswith("LOCAL_CONTEXT_COUNT="):
            locals_summary.append(marker)
        if section in sections and len(sections[section]) < 32768:
            sections[section].extend(line[:32768 - len(sections[section])])
        last.append(line)
        tail_size += len(line)
        while tail_size > 131072 and len(last) > 1:
            tail_size -= len(last.popleft())
    if proc.wait() != 0:
        raise RuntimeError(f"zstd failed: {source.name}")
    output = dest / source.name.replace(".txt.zst", ".excerpt.txt")
    with output.open("wb") as f:
        f.write(f"Full capture: {row['file']}\nUncompressed bytes: {total}\n"
                f"SHA-256: {row['sha256_uncompressed']}\n"
                "Section offsets:\n".encode())
        for offset, marker in markers:
            f.write(f"{offset}: {marker}\n".encode())
        f.write(b"\nLOCAL CONTEXT DECLARATIONS\n")
        for item in locals_summary:
            f.write((item + "\n").encode())
        for section_name, section_head in sections.items():
            f.write(f"\n{section_name} SECTION START (32768 BYTES MAX)\n".encode())
            f.write(section_head)
        f.write(b"\nFIRST 131072 BYTES\n")
        f.write(first)
        f.write(b"\n\nLAST 131072 BYTES\n")
        f.write(b"".join(last))
