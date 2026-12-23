"""Create the reserved mixed and matching shared layouts."""
from pathlib import Path
import sys

root = Path(sys.argv[1]).expanduser()
out = Path(sys.argv[2]).expanduser()
old = "def canonicalSections (order : CoordinateOrder) (Y : Nat → SH) : Sections order Y 321 :=\n  zeroSections order Y 321"
for tag in ("Abbrev", "Def"):
    s = (root / "visible-delay" / f"TargetsGraph{tag}.lean").read_text()
    assert s.count(old) == 1
    for name, target in (
        ("mixed", "fun i => Y (i / 4)"),
        ("shared", "fun _ => Y 0"),
        ("shared1", "fun _ => Y 0"),
    ):
        size = 1 if name == "shared1" else 16
        new = (f"def canonicalSections (order : CoordinateOrder) (Y : Nat → SH) : "
               f"Sections order ({target}) {size} :=\n"
               f"  zeroSections order ({target}) {size}")
        (out / f"{name}_{tag}.lean").write_text(s.replace(old, new))
