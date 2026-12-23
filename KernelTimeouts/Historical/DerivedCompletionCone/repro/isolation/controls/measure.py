"""Run the stock conversion harness for generated Graph controls."""
from pathlib import Path
import hashlib
import importlib.util
import json
import sys

work = Path(sys.argv[1]).expanduser()
repro = Path(sys.argv[2]).expanduser()
spec = importlib.util.spec_from_file_location("conversion", repro / "visible-delay/harness/conversion.py")
conversion = importlib.util.module_from_spec(spec)
spec.loader.exec_module(conversion)

names = sys.argv[3:] or [
    "base", "sections_def", "present_abbrev", "present_fixed_forward",
    "present_fixed_reverse", "direct_forward", "direct_reverse", "select_projected",
    "no_certificate", "explicit_certificate", "zero_helper",
    "zero_helper_abbrev", "zero_helper_no_certificate",
    "zero_helper_explicit_certificate", "pair_abbrev", "pointwise_def",
    "pointwise_abbrev", "four_g_laws",
]
for name in names:
    for n in (1, 16):
        for tag in ("Abbrev", "Def"):
            source = work / "variants" / f"{name}_{tag}.lean"
            result = conversion.one(str(source), n, 1, str(work), f"{name}_{tag}")
            result.update(run=f"{name}_{tag}_{n}", variant=name, keyword=tag,
                          sha256=hashlib.sha256(source.read_bytes()).hexdigest())
            print(json.dumps(result), flush=True)
