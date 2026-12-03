#!/usr/bin/env python3
"""Find complete application paths inside one serialized constructor field."""
import csv
import re
import subprocess
import sys
from dataclasses import dataclass
from pathlib import Path

source, output = map(Path, sys.argv[1:3])
sys.setrecursionlimit(100000)
raw = subprocess.check_output(["zstd", "-dc", str(source)], text=True)
tokens = re.findall(r'\(|\)|\[|\]|"(?:\\.|[^"\\])*"|[^\s()\[\]]+', raw)
targets = {
    '`HistoricalR2.realInlineCone._proof_1': (6, '_proof_1'),
    '`HistoricalR2.realInlineCone._proof_3': (2, '_proof_3'),
}


@dataclass
class Node:
    head: str
    children: list


position = 0


def parse():
    global position
    token = tokens[position]
    position += 1
    if token not in ('(', '['):
        return token
    close = ')' if token == '(' else ']'
    head = tokens[position] if token == '(' else '['
    if token == '(':
        position += 1
    children = []
    while tokens[position] != close:
        children.append(parse())
    position += 1
    return Node(head, children)


tree = parse()
if position != len(tokens):
    raise ValueError(f"unparsed tokens: {len(tokens)-position}")


def app_head_args(node):
    args = []
    while isinstance(node, Node) and node.head == 'Lean.Expr.app':
        args.append(node.children[1])
        node = node.children[0]
    return node, args[::-1]


found = {}


def visit(node, path):
    if not isinstance(node, Node) or len(found) == len(targets):
        return
    if node.head == 'Lean.Expr.app':
        head, args = app_head_args(node)
        if isinstance(head, Node) and head.head == 'Lean.Expr.const':
            target = targets.get(head.children[0])
            if target and len(args) == target[0] and target[1] not in found:
                found[target[1]] = ('/'.join(path), len(args))
        visit(node.children[0], path + ['fn'])
        visit(node.children[1], path + ['arg'])
    elif node.head in ('Lean.Expr.lam', 'Lean.Expr.forallE'):
        visit(node.children[1], path + ['domain'])
        visit(node.children[2], path + ['body'])
    else:
        for i, child in enumerate(node.children):
            visit(child, path + [f'child{i}'])


visit(tree, ['root'])
with output.open('w', newline='') as f:
    writer = csv.writer(f, delimiter='\t', lineterminator='\n')
    writer.writerow(['field', 'target', 'complete_application_path', 'argument_count'])
    for target in ('_proof_1', '_proof_3'):
        path, count = found.get(target, ('', ''))
        writer.writerow([source.name, target, path, count])
if len(found) != len(targets):
    raise ValueError(f"missing targets: {set(t[1] for t in targets.values()) - found.keys()}")
