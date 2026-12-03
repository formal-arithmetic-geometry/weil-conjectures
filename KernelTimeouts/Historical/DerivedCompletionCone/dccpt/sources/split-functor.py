#!/usr/bin/env python3
"""Stream the eight arguments of a captured Functor.mk Expr into zstd files."""
import csv
import hashlib
import subprocess
import sys
from pathlib import Path

source = Path(sys.argv[1])
dest = Path(sys.argv[2])
dest.mkdir(parents=True, exist_ok=True)
fields = ["source", "source_category", "target", "target_category",
          "obj", "map", "map_id", "map_comp"]
rows = []


class Extractor:
    def __init__(self, side):
        self.side = side
        self.depth = 0
        self.quoted = False
        self.escaped = False
        self.ctor_seen = False
        self.ctor_closed = False
        self.index = 0
        self.writer = None
        self.output = None
        self.digest = None
        self.length = 0

    def start(self):
        name = f"{self.side}-{self.index}-{fields[self.index]}.txt.zst"
        self.output = dest / name
        self.file = self.output.open("wb")
        self.writer = subprocess.Popen(["zstd", "-q", "-T1", "-c"],
                                       stdin=subprocess.PIPE, stdout=self.file)
        self.digest = hashlib.sha256()
        self.length = 0

    def write(self, data):
        encoded = data.encode()
        self.writer.stdin.write(encoded)
        self.digest.update(encoded)
        self.length += len(encoded)

    def close(self):
        self.writer.stdin.close()
        if self.writer.wait() != 0:
            raise RuntimeError(f"compression failed: {self.output}")
        self.file.close()
        rows.append((self.side, self.index, fields[self.index], str(self.output),
                     self.length, self.output.stat().st_size, self.digest.hexdigest()))
        self.writer = None
        self.index += 1

    def feed(self, line):
        if "`CategoryTheory.Functor.mk" in line and not self.ctor_seen:
            self.ctor_seen = True
        segment = 0 if self.writer else None
        for i, ch in enumerate(line):
            if self.quoted:
                if self.escaped:
                    self.escaped = False
                elif ch == "\\":
                    self.escaped = True
                elif ch == '"':
                    self.quoted = False
                continue
            if ch == '"':
                self.quoted = True
                continue
            if ch == "(":
                self.depth += 1
                if self.ctor_closed and self.writer is None and self.index < 8 and \
                        self.depth == 8 - self.index:
                    self.start()
                    segment = i
            elif ch == ")":
                self.depth -= 1
                if self.ctor_seen and not self.ctor_closed and self.depth == 7:
                    self.ctor_closed = True
                if self.writer and self.depth == 7 - self.index:
                    self.write(line[segment:i + 1])
                    segment = None
                    self.close()
        if self.writer and segment is not None:
            self.write(line[segment:])


reader = subprocess.Popen(["zstd", "-dc", str(source)], stdout=subprocess.PIPE,
                          text=True)
extractor = None
for line in reader.stdout:
    if line == "LEFT_BEGIN\n":
        extractor = Extractor("left")
    elif line == "RIGHT_BEGIN\n":
        extractor = Extractor("right")
    elif line in ("LEFT_END\n", "RIGHT_END\n"):
        if extractor and extractor.index != 8:
            raise RuntimeError(f"{extractor.side}: only {extractor.index} fields")
        extractor = None
    elif extractor:
        extractor.feed(line)
if reader.wait() != 0:
    raise RuntimeError("decompression failed")

with (dest / "INDEX.tsv").open("w", newline="") as f:
    writer = csv.writer(f, delimiter="\t")
    writer.writerow(["side", "argument", "field", "archive_file", "uncompressed_bytes",
                     "compressed_bytes", "sha256_uncompressed"])
    writer.writerows(rows)
