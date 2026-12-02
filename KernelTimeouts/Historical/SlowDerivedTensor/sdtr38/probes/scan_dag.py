#!/usr/bin/env python3
"""Scan an R35-format lossless DAG for cross-head DefEq operand entries."""

import array
import json
import sys


def decode_name(raw):
    def parse(index):
        if raw[index] == "A":
            return [], index + 1
        kind = raw[index]
        parts, index = parse(index + 2)
        assert raw[index] == ","
        end = raw.index(")", index + 1)
        value = raw[index + 1:end]
        parts.append(bytes.fromhex(value).decode("utf-8", "replace")
                     if kind == "S" else value)
        return parts, end + 1

    return ".".join(parse(0)[0])


def load_masks(path):
    masks = array.array("B", [0])
    source_masks = array.array("B", [0])
    heads = array.array("B", [0])
    arities = array.array("H", [0])
    first_args = array.array("I", [0])
    tensor_codes = array.array("B", [0])
    constants = {}
    with open(path, encoding="utf-8") as stream:
        for line in stream:
            parts = line.rstrip("\n").split("\t")
            if parts[0] != "N":
                continue
            node_id = int(parts[1])
            kind = parts[3]
            if kind == "const":
                name = decode_name(parts[4])
                code = (1 if name == "HomotopyCategory.MonoidalCategory.instMonoidalCategory"
                        else 2 if name == "instMonoidalCategoryHomotopyCategoryIntUp_weilConjectures"
                        else 3 if name == "CategoryTheory.MonoidalCategory.curriedTensor"
                        else 4 if name == "HomotopyCategory"
                        else 5 if name == "CategoryTheory.Functor.comp"
                        else 0)
                mask = code if code in (1, 2) else 0
                if mask:
                    constants[node_id] = name
                head = code
                arity = 0
                first_arg = 0
                source_mask = 0
                tensor_code = 0
            elif kind == "app":
                fn, arg = int(parts[4]), int(parts[5])
                mask = masks[fn] | masks[arg]
                head = heads[fn]
                arity = arities[fn] + 1
                first_arg = arg if arity == 1 else first_args[fn]
                source_mask = source_masks[fn] | source_masks[arg]
                tensor_code = 0
                if head == 3 and arity == 3 and heads[first_arg] == 4:
                    tensor_code = heads[arg] if heads[arg] in (1, 2) else 0
                    source_mask |= tensor_code
            elif kind in ("lam", "pi"):
                mask = masks[int(parts[6])] | masks[int(parts[7])]
                source_mask = source_masks[int(parts[6])] | source_masks[int(parts[7])]
            elif kind == "let":
                mask = masks[int(parts[6])] | masks[int(parts[7])] | masks[int(parts[8])]
                source_mask = (source_masks[int(parts[6])] | source_masks[int(parts[7])]
                               | source_masks[int(parts[8])])
            elif kind == "mdata":
                mask = masks[int(parts[4])]
                source_mask = source_masks[int(parts[4])]
            elif kind == "proj":
                mask = masks[int(parts[6])]
                source_mask = source_masks[int(parts[6])]
            else:
                mask = 0
                source_mask = 0
            if kind != "const" and kind != "app":
                head = arity = first_arg = 0
                tensor_code = 0
            if node_id != len(masks):
                raise ValueError(f"nonsequential node ID {node_id}, expected {len(masks)}")
            masks.append(mask)
            source_masks.append(source_mask)
            heads.append(head)
            arities.append(arity)
            first_args.append(first_arg)
            tensor_codes.append(tensor_code)
    return masks, source_masks, tensor_codes, constants


def scan_events(path, masks, source_masks, tensor_codes):
    entries = 0
    cross = 0
    first = []
    source_cross = 0
    first_source = []
    exact_source = 0
    first_exact = []
    cross_source_roots = {}
    source_roots = {}
    first_source_by_root = {}
    roots = set()
    with open(path, encoding="utf-8") as stream:
        for line in stream:
            parts = line.rstrip("\n").split("\t")
            if parts[0] != "E":
                continue
            entries += 1
            root, call, left, right = (int(parts[i]) for i in (2, 3, 6, 7))
            roots.add(root)
            lm, rm = masks[left], masks[right]
            if (lm & 1 and rm & 2) or (lm & 2 and rm & 1):
                cross += 1
                if len(first) < 5:
                    first.append({"event": int(parts[1]), "root": root,
                                  "call": call, "parent": int(parts[4]),
                                  "left": left, "right": right,
                                  "left_mask": lm, "right_mask": rm})
            slm, srm = source_masks[left], source_masks[right]
            if slm or srm:
                source_roots[root] = source_roots.get(root, 0) + 1
                first_source_by_root.setdefault(root, {"event": int(parts[1]),
                                                      "call": call, "left": left,
                                                      "right": right,
                                                      "left_source_mask": slm,
                                                      "right_source_mask": srm})
            if (slm & 1 and srm & 2) or (slm & 2 and srm & 1):
                source_cross += 1
                cross_source_roots[root] = cross_source_roots.get(root, 0) + 1
                if len(first_source) < 5:
                    first_source.append({"event": int(parts[1]), "root": root,
                                         "call": call, "parent": int(parts[4]),
                                         "left": left, "right": right,
                                         "left_source_mask": slm, "right_source_mask": srm})
            if ((tensor_codes[left] == 1 and tensor_codes[right] == 2)
                    or (tensor_codes[left] == 2 and tensor_codes[right] == 1)):
                exact_source += 1
                if len(first_exact) < 20:
                    first_exact.append({"event": int(parts[1]), "root": root,
                                        "call": call, "parent": int(parts[4]),
                                        "left": left, "right": right})
    return {"defeq_entries": entries, "cross_head_entries": cross,
            "first_cross_head_entries": first,
            "cross_source_entries": source_cross,
            "first_cross_source_entries": first_source,
            "cross_source_roots": cross_source_roots,
            "source_roots": source_roots,
            "first_source_by_root": first_source_by_root,
            "exact_source_pairs": exact_source, "first_exact_source_pairs": first_exact,
            "root_count": len(roots), "root_min": min(roots), "root_max": max(roots)}


def main():
    masks, source_masks, tensor_codes, constants = load_masks(sys.argv[1])
    result = scan_events(sys.argv[2], masks, source_masks, tensor_codes)
    result["nodes"] = len(masks) - 1
    result["instance_constant_nodes"] = constants
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
