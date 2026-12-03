#!/usr/bin/env python3
"""Index constructor-field differences and literal proof occurrences."""
import csv
import re
import subprocess
import sys
from pathlib import Path

index = Path(sys.argv[1])
dest = Path(sys.argv[2])
dest.mkdir(parents=True, exist_ok=True)
with index.open() as f:
    rows = list(csv.DictReader(f, delimiter='\t'))
by_key = {(row['side'], int(row['argument'])): row for row in rows}

with (dest / 'functor-field-differences.tsv').open('w', newline='') as f:
    writer = csv.writer(f, delimiter='\t')
    writer.writerow(['argument', 'field', 'left_sha256', 'right_sha256',
                     'structural_equal', 'left_archive_file', 'right_archive_file'])
    for i in range(8):
        left, right = by_key['left', i], by_key['right', i]
        writer.writerow([i, left['field'], left['sha256_uncompressed'],
                         right['sha256_uncompressed'],
                         str(left['sha256_uncompressed'] == right['sha256_uncompressed']).lower(),
                         Path(left['archive_file']).name, Path(right['archive_file']).name])

patterns = [re.compile(rb'HistoricalR2\.realInlineCone\._proof_1(?![0-9])'),
            re.compile(rb'HistoricalR2\.realInlineCone\._proof_3(?![0-9])'),
            re.compile(rb'DerivedCategory\.monoidalCategoryOfMonoidalClosedBraidedCategory(?=\s)')]
with (dest / 'functor-field-proof-occurrences.tsv').open('w', newline='') as f:
    writer = csv.writer(f, delimiter='\t')
    writer.writerow(['side', 'argument', 'field', '_proof_1', '_proof_3', 'provider'])
    for row in rows:
        counts = [0] * len(patterns)
        proc = subprocess.Popen(['zstd', '-dc', row['archive_file']], stdout=subprocess.PIPE)
        for line in proc.stdout:
            for i, pattern in enumerate(patterns):
                counts[i] += len(pattern.findall(line))
        if proc.wait() != 0:
            raise RuntimeError(f"decompression failed: {row['archive_file']}")
        writer.writerow([row['side'], row['argument'], row['field'], *counts])
