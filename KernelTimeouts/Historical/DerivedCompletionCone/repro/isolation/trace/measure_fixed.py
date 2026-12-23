"""Stock final-conversion probe for already generated Lean sources."""

import importlib.util
import json
from pathlib import Path
import re
import statistics
import sys

spec = importlib.util.spec_from_file_location("conversion", sys.argv[1])
conversion = importlib.util.module_from_spec(spec)
spec.loader.exec_module(conversion)

for source_name in sys.argv[2:]:
    source = Path(source_name)
    module = "T" + re.sub(r"[^A-Za-z0-9]", "", source.stem)
    Path(module + ".lean").write_bytes(source.read_bytes())
    rc, output, _ = conversion.lean(".", "-o", module + ".olean", module + ".lean")
    if rc:
        print(json.dumps({"source": source_name, "error": output[:1500]}), flush=True)
        continue
    Path("P" + module + ".lean").write_text(conversion.PROBE % module)
    samples = []
    for _ in range(3):
        rc, out, _ = conversion.lean(".", "P" + module + ".lean")
        if rc:
            print(json.dumps({"source": source_name, "probe_error": out[:1500]}), flush=True)
            break
        samples.append({k: (int(h), int(ns)) for k, h, ns in re.findall(r"(H|aligned) structural=\w+ HB=(\d+) ns=(\d+)", out)})
    if len(samples) == 3:
        print(json.dumps({"source": source_name, "H": statistics.median(s["H"][0] for s in samples),
                          "aligned": statistics.median(s["aligned"][0] for s in samples),
                          "ms": round(statistics.median(s["H"][1] for s in samples) / 1e6, 3),
                          "axioms": re.findall(r"axioms: (\[.*?\])", output)}), flush=True)
