#!/usr/bin/env python3
"""Select disjoint large comp descendants within measured Functor fields."""
import csv
import re
import sys
from collections import defaultdict
from pathlib import Path

work = Path(sys.argv[1])
reduced = work / 'reduced'
with (reduced / 'functor-field-control-regions.tsv').open() as f:
    field_rows = list(csv.DictReader(f, delimiter='\t'))
fields = defaultdict(list)
for row in field_rows:
    if row['field'] in ('map', 'map_comp'):
        fields[row['run']].append(row)
pattern = re.compile(r'(\w+)=([^ ]+)')
rows = []
for run in ('baseline', 'align_1', 'align_3', 'only_1', 'only_3', 'align_1_3', 'all'):
    err = work / ('early-binder.err' if run == 'baseline' and
                  (work / 'early-binder.err').exists() else f'{run}.err')
    if not err.exists():
        continue
    candidates = []
    for line in err.open(errors='replace'):
        if 'DCC_PT_REGION kind=comp ' not in line:
            continue
        row = dict(pattern.findall(line.split('DCC_PT_REGION ', 1)[1].strip()))
        start, end, cost = (int(row[k]) for k in ('start', 'end', 'heartbeats'))
        if cost < 100_000_000:
            continue
        for field in fields[run]:
            if int(field['start']) <= start and end <= int(field['end']):
                candidates.append((field, row, start, end, cost))
                break
    chosen = []
    for item in sorted(candidates, key=lambda x: -x[4]):
        field, _, start, end, _ = item
        if any(f['field'] == field['field'] and lo <= start and end <= hi
               for f, _, lo, hi, _ in chosen):
            continue
        chosen.append(item)
    for field, row, start, end, cost in sorted(chosen, key=lambda x: x[2]):
        rows.append([run, field['field'], field['call'], row['call'], row['parent'],
                     row['leftHash'], row['rightHash'], start, end, cost,
                     'maximal nonoverlapping region >=100M within direct field'])

with (reduced / 'functor-comp-control-regions.tsv').open('w', newline='') as f:
    writer = csv.writer(f, delimiter='\t', lineterminator='\n')
    writer.writerow(['run', 'field', 'field_call', 'comp_call', 'parent_call',
                     'left_hash', 'right_hash', 'start', 'end', 'heartbeats', 'selection'])
    writer.writerows(rows)
