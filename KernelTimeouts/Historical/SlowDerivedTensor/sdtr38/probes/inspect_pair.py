#!/usr/bin/env python3
"""Show paths to source curriedTensor K in selected R35 DAG operands."""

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


def children(parts):
    kind = parts[3]
    if kind == "app":
        return [("fn", int(parts[4])), ("arg", int(parts[5]))]
    if kind in ("pi", "lam"):
        return [("domain", int(parts[6])), ("body", int(parts[7]))]
    if kind == "let":
        return [("type", int(parts[6])), ("value", int(parts[7])),
                ("body", int(parts[8]))]
    if kind == "mdata":
        return [("body", int(parts[4]))]
    if kind == "proj":
        return [("body", int(parts[6]))]
    return []


def load_nodes(path, maximum):
    nodes = [None]
    with open(path, encoding="utf-8") as stream:
        for line in stream:
            parts = line.rstrip("\n").split("\t")
            if parts[0] != "N":
                continue
            ident = int(parts[1])
            if ident > maximum:
                break
            nodes.append(parts)
    return nodes


def spine(nodes, ident):
    args = []
    while nodes[ident][3] == "app":
        args.append(int(nodes[ident][5]))
        ident = int(nodes[ident][4])
    head = nodes[ident]
    return (decode_name(head[4]) if head[3] == "const" else head[3], args[::-1])


def source_kind(nodes, ident):
    head, args = spine(nodes, ident)
    if head != "CategoryTheory.MonoidalCategory.curriedTensor" or len(args) != 3:
        return None
    if spine(nodes, args[0])[0] != "HomotopyCategory":
        return None
    k = spine(nodes, args[2])[0]
    if k in ("HomotopyCategory.MonoidalCategory.instMonoidalCategory",
             "instMonoidalCategoryHomotopyCategoryIntUp_weilConjectures"):
        return k, args
    return None


def paths(nodes, root):
    todo = [(root, "root")]
    found = []
    while todo:
        ident, path = todo.pop()
        if hit := source_kind(nodes, ident):
            found.append((path, ident, hit[0], hit[1]))
        if nodes[ident][3] == "app":
            _, args = spine(nodes, ident)
            for index, child in enumerate(args):
                todo.append((child, path + f".arg{index}"))
        else:
            for edge, child in children(nodes[ident]):
                todo.append((child, path + "." + edge))
    return found


def at_path(nodes, root, path):
    ident = root
    for step in path.split(".")[1:]:
        if step.startswith("arg"):
            ident = spine(nodes, ident)[1][int(step[3:])]
        else:
            ident = dict(children(nodes[ident]))[step]
    return ident


def relevant_constants(nodes, root):
    wanted = ("DerivedMonoidal", "toDerivedMonoidal", "DerivedCategory.instMonoidalCategory",
              "DerivedCategory.monoidalCategoryOfMonoidalClosedBraidedCategory")
    todo = [(root, "root")]
    hits = {}
    while todo:
        ident, path = todo.pop()
        parts = nodes[ident]
        if parts[3] == "const":
            name = decode_name(parts[4])
            if any(x in name for x in wanted):
                entry = hits.setdefault(name, [0, []])
                entry[0] += 1
                if len(entry[1]) < 3:
                    entry[1].append(path)
        for edge, child in children(parts):
            todo.append((child, path + "." + edge))
    return hits


def main():
    roots = [int(x) for x in sys.argv[2:]]
    nodes = load_nodes(sys.argv[1], max(roots))
    for root in roots:
        head, args = spine(nodes, root)
        print(f"OPERAND {root} head={head}/{len(args)} kind={nodes[root][3]}")
        for index, arg in enumerate(args):
            arg_head, arg_args = spine(nodes, arg)
            print(f"  ARG {index} node={arg} head={arg_head}/{len(arg_args)}")
        for name, (count, locations) in relevant_constants(nodes, root).items():
            print(f"  CONST {name} count={count} first={locations}")
        for path, ident, k, tensor_args in paths(nodes, root):
            print(f"  SOURCE path={path} node={ident} K={k} "
                  f"K-node={tensor_args[2]} category-node={tensor_args[0]}")
            for depth in range(1, len(path.split("."))):
                prefix = ".".join(path.split(".")[:depth])
                context = at_path(nodes, root, prefix)
                context_head, context_args = spine(nodes, context)
                print(f"    CONTEXT {prefix} node={context} head={context_head}/{len(context_args)}")


if __name__ == "__main__":
    main()
