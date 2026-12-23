from pathlib import Path
import re

work = Path.home() / "iso-t"
sources = {
    ("graph", "abbrev"): work / "graph-abbrev-1.lean",
    ("graph", "def"): work / "graph-def-1.lean",
    ("forward", "abbrev"): work / "forward-abbrev-1.lean",
    ("forward", "def"): work / "forward-def-1.lean",
}
layouts = {
    "abab": "fun i => Y (if i % 2 == 0 then 0 else 1)",
    "aabb": "fun i => Y (if i < 2 then 0 else 1)",
    "aaaa": "fun _ => Y 0",
    "distinct": "Y",
}

for (kind, keyword), path in sources.items():
    original = path.read_text()
    for label, target in layouts.items():
        if kind == "graph":
            decl = f"def canonicalSections (order : CoordinateOrder) (Y : Nat → SH) : Sections order ({target}) 4 :=\n  zeroSections order ({target}) 4"
        else:
            decl = f"def canonicalSections (Y : Nat → SH) : Sections ({target}) 4 :=\n  zeroSections ({target}) 4"
        result, count = re.subn(r"def canonicalSections[^\n]*\n  zeroSections[^\n]*", decl, original)
        assert count == 1
        (work / f"{kind}-{keyword}-{label}-4.lean").write_text(result)

    if keyword == "def":
        continue
    # These controls change the declaration telescope, including its proof arguments.
    if kind == "graph":
        old = "def canonicalSections (order : CoordinateOrder) (Y : Nat → SH) : Sections order Y 1 :=\n  zeroSections order Y 1"
        local_stable = "def canonicalSections (order : CoordinateOrder) (Y : Nat → SH) [StableZero (zerosOf paEval)] : Sections order Y 1 :=\n  zeroSections order Y 1"
        local_family = "def canonicalSections (order : CoordinateOrder) (Y : Nat → SH) [∀ i, ZM (Y i)] : Sections order Y 1 :=\n  zeroSections order Y 1"
    else:
        old = "def canonicalSections (Y : Nat → SH) : Sections Y 1 :=\n  zeroSections Y 1"
        local_stable = "def canonicalSections (Y : Nat → SH) [StableZero (zerosOf paEval)] : Sections Y 1 :=\n  zeroSections Y 1"
        local_family = "def canonicalSections (Y : Nat → SH) [∀ i, ZM (Y i)] : Sections Y 1 :=\n  zeroSections Y 1"
    assert original.count(old) == 1
    (work / f"{kind}-abbrev-local-stable-1.lean").write_text(original.replace(old, local_stable))
    (work / f"{kind}-abbrev-local-family-1.lean").write_text(original.replace(old, local_family))
