#!/usr/bin/env python3
"""Split complete type probe output into independently compressed call blocks."""

import hashlib
import re
import subprocess
import sys
from pathlib import Path


source, dest = map(Path, sys.argv[1:3])
dest.mkdir(parents=True, exist_ok=True)
reader = subprocess.Popen(["zstd", "-dc", str(source)], stdout=subprocess.PIPE)
writer = None
file = None
name = None
digest = None
size = 0
rows = []


def close():
    global writer, file, name, digest, size
    if writer is None:
        return
    writer.stdin.close()
    assert writer.wait() == 0
    file.close()
    rows.append((name, size, digest.hexdigest(), (dest / name).stat().st_size))
    writer = file = name = digest = None
    size = 0


for line in reader.stdout:
    if line.startswith(b"TYPE_EVENT "):
        close()
        call = re.search(rb"call=(\d+)", line).group(1).decode()
        name = f"type-call-{call}.txt.zst"
        file = (dest / name).open("wb")
        writer = subprocess.Popen(["zstd", "-q", "-T1", "-c"], stdin=subprocess.PIPE,
                                  stdout=file)
        digest = hashlib.sha256()
    assert writer is not None
    writer.stdin.write(line)
    digest.update(line)
    size += len(line)
close()
assert reader.wait() == 0
with (dest / "INDEX.tsv").open("w") as f:
    f.write("file\tuncompressed_bytes\tsha256_uncompressed\tcompressed_bytes\n")
    for row in rows:
        f.write("\t".join(map(str, row)) + "\n")
print(*rows, sep="\n")
