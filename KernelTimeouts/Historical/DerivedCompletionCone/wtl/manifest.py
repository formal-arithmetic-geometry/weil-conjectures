#!/usr/bin/env python3
"""Record checksums and sizes for the full compressed DCC trace archive."""

import hashlib
from pathlib import Path

home = Path.home()
archive = home / "wtl-archive"
output = home / "wtl/CAPTURE-SHA256.tsv"
with output.open("w") as stream:
    stream.write("capture\tbytes\tsha256\n")
    for path in sorted(archive.glob("*.zst")):
        digest = hashlib.sha256()
        with path.open("rb") as source:
            while chunk := source.read(8 * 1024 * 1024):
                digest.update(chunk)
        stream.write(f"{path.name}\t{path.stat().st_size}\t{digest.hexdigest()}\n")
print(sum(1 for _ in output.open()) - 1, "captures", output.stat().st_size, "manifest bytes")
