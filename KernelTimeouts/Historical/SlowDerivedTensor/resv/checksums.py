#!/usr/bin/env python3
"""Write relative-path SHA256 inventory of the archive and published artifacts."""

import csv
import hashlib
import sys
from pathlib import Path

archive, publication = Path(sys.argv[1]), Path(sys.argv[2])
artifact = publication / "resv"
manifest = artifact / "CAPTURE-SHA256.tsv"


def checksum(path):
    digest = hashlib.sha256()
    with path.open("rb") as f:
        for block in iter(lambda: f.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()


rows = []
for scope, directory in (("archive", archive), ("resv", artifact)):
    for path in sorted(directory.iterdir()):
        if not path.is_file() or path.name == manifest.name:
            continue
        rows.append(dict(scope=scope, path=path.name, bytes=path.stat().st_size,
                         sha256=checksum(path)))
for scope, path in (("report", publication / "EXPERIMENTS-SDT-DCC-HOMGROUP-FULL-RESURVEY.md"),
                    ("pointer", publication.parent / "DerivedCompletionCone" /
                     "EXPERIMENTS-SDT-DCC-HOMGROUP-FULL-RESURVEY.md")):
    rows.append(dict(scope=scope, path=path.name, bytes=path.stat().st_size,
                     sha256=checksum(path)))

with manifest.open("w", newline="") as f:
    writer = csv.DictWriter(f, fieldnames=("scope", "path", "bytes", "sha256"), delimiter="\t")
    writer.writeheader()
    writer.writerows(rows)
print(f"{len(rows)} checksums -> {manifest.name}")
