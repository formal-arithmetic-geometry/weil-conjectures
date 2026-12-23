"""Measure fixed-size layout sources without the harness numeral rewrite."""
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
conversion.resize = lambda s, n: s
for item in sys.argv[3:]:
    name, _, size = item.partition(":")
    n = int(size) if size else 16
    for tag in ("Abbrev", "Def"):
        source = work / "variants" / f"{name}_{tag}.lean"
        result = conversion.one(str(source), n, 1, str(work), f"fixed_{name}_{tag}")
        result.update(run=f"fixed_{name}_{tag}_{n}", variant=name, keyword=tag,
                      sha256=hashlib.sha256(source.read_bytes()).hexdigest())
        print(json.dumps(result), flush=True)
