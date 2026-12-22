#!/usr/bin/env python3
"""Render the pilot table and complete compact source into the report."""

import csv
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def read(name, key):
    with (ROOT / name).open(newline="") as f:
        return {key(r): r for r in csv.DictReader(f)}


def main():
    stock = read("stock.csv", lambda r: (r["base"], r["layout"], int(r["n"])))
    observer = read("observer.csv", lambda r: r["tag"])
    layouts = ("repeated", "source", "target", "both")
    table = [
        "| Base | Layout | N | G | Pairs | Exp | Self | Cache | Hslow | Hfast | Haligned | ns | file ms |",
        "| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |",
    ]
    for base in ("Rich", "Four"):
        for layout in layouts:
            for n in ((1, 2, 4, 8) if base == "Rich" else (1, 4, 8)):
                s = stock[(base, layout, n)]
                o = observer[f"Pilot{base}{layout.capitalize()}{n}"]
                cells = (base, layout, n, o["g_visits"], o["expensive"],
                         o["expensive"], o["self_pairs"], o["cache_success_root"],
                         s["slow_h_hb"], s["fast_h_hb"], s["slow_aligned_hb"],
                         s["slow_h_ns"], s["compile_ms"])
                table.append("| " + " | ".join(map(str, cells)) + " |")
    template = (ROOT / "REPORT.template.md").read_text()
    source = (ROOT / "Compact.lean").read_text().rstrip()
    report = template.replace("\nTABLE\n", "\n" + "\n".join(table) + "\n")
    report = report.replace("\nSOURCE\n", "\n" + source + "\n")
    (ROOT / "AMPLIFY-STEP2-PILOT.md").write_text(report)


if __name__ == "__main__":
    main()
