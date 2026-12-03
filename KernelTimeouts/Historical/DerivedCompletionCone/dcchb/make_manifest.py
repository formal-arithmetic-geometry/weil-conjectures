#!/usr/bin/env python3
"""Hash published and retained capture files using relative paths only."""

import csv
import hashlib
import sys
from pathlib import Path

published = Path(sys.argv[1])
scratch = Path(sys.argv[2])
archive = Path(sys.argv[3])
rows = []
published_bytes = 0
for location, base, paths in (
    ("published", published, published.rglob("*")),
    ("scratch", scratch, (scratch / "captures").rglob("*")),
    ("archive", archive, archive.rglob("*")),
):
    for path in sorted(paths):
        if not path.is_file() or path.name == "CAPTURE-SHA256.tsv":
            continue
        size = path.stat().st_size
        if location == "published":
            if size > 5_000_000:
                raise RuntimeError(f"published file exceeds 5 MB: {path.relative_to(base)}")
            published_bytes += size
        digest = hashlib.sha256()
        with path.open("rb") as stream:
            while chunk := stream.read(4 * 1024 * 1024):
                digest.update(chunk)
        rows.append({"location": location, "relative_path": str(path.relative_to(base)),
                     "bytes": size, "sha256": digest.hexdigest()})
if published_bytes > 55_000_000:
    raise RuntimeError(f"published artifacts total {published_bytes} bytes")
with (published / "CAPTURE-SHA256.tsv").open("w", newline="") as f:
    writer = csv.DictWriter(f, fieldnames=["location", "relative_path", "bytes", "sha256"], delimiter="\t")
    writer.writeheader()
    writer.writerows(rows)
