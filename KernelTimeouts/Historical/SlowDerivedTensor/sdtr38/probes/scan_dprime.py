#!/usr/bin/env python3
"""Find D' and MC-D' appearances in one declaration-check DAG."""

import array
import json
import sys

from scan_dag import decode_name


TARGETS = {
    "CategoryTheory.DerivedMonoidal": 1,
    "CategoryTheory.DerivedMonoidal.instMonoidalCategory": 2,
    "CategoryTheory.toDerivedMonoidal": 4,
}


def masks_from_nodes(path):
    masks = array.array("B", [0])
    constants = []
    with open(path, encoding="utf-8") as stream:
        for line in stream:
            parts = line.rstrip("\n").split("\t")
            if parts[0] != "N":
                continue
            kind = parts[3]
            if kind == "const":
                name = decode_name(parts[4])
                mask = TARGETS.get(name, 0)
                if mask:
                    constants.append({"node": int(parts[1]), "name": name})
            elif kind == "app":
                mask = masks[int(parts[4])] | masks[int(parts[5])]
            elif kind in ("lam", "pi"):
                mask = masks[int(parts[6])] | masks[int(parts[7])]
            elif kind == "let":
                mask = masks[int(parts[6])] | masks[int(parts[7])] | masks[int(parts[8])]
            elif kind == "mdata":
                mask = masks[int(parts[4])]
            elif kind == "proj":
                mask = masks[int(parts[6])]
            else:
                mask = 0
            masks.append(mask)
    return masks, constants


def scan(path, masks, root_filter):
    first = {}
    counts = {}
    with open(path, encoding="utf-8") as stream:
        for line in stream:
            parts = line.rstrip("\n").split("\t")
            tag = parts[0]
            if tag in ("E", "R", "I", "T"):
                if root_filter and int(parts[2]) != root_filter:
                    continue
                candidates = ({"E": (("left", 6), ("right", 7)),
                               "R": (("after-left", 6), ("after-right", 8)),
                               "I": (("after", 6),),
                               "T": (("type", 5),)})[tag]
            elif tag == "D":
                candidates = ((parts[3], 4),)
            else:
                continue
            for side, index in candidates:
                node = int(parts[index])
                mask = masks[node]
                for bit, name in ((1, "Dprime"), (2, "MC-Dprime"), (4, "toDerivedMonoidal")):
                    if mask & bit:
                        key = f"{tag}:{side}:{name}"
                        counts[key] = counts.get(key, 0) + 1
                        first.setdefault(key, {"event": int(parts[1]), "root": parts[2],
                                               "call": parts[3] if tag != "D" else None,
                                               "node": node})
    return {"counts": counts, "first": first}


def main():
    masks, constants = masks_from_nodes(sys.argv[1])
    result = scan(sys.argv[2], masks, int(sys.argv[3]))
    result["constant_nodes"] = constants[:30]
    result["constant_node_count"] = len(constants)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
