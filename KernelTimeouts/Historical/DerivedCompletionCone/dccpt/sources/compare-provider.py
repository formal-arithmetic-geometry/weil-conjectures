#!/usr/bin/env python3
"""Compare complete provider Exprs across stage and Kernel binder contexts."""
import csv
import hashlib
import re
import subprocess
import sys
from dataclasses import dataclass
from pathlib import Path

stage_path, kernel_block, out_dir = map(Path, sys.argv[1:4])
sys.setrecursionlimit(100000)
out_dir.mkdir(parents=True, exist_ok=True)
stage = stage_path.read_text()
kernel = subprocess.check_output(["zstd", "-dc", str(kernel_block)], text=True)

token_re = re.compile(r'\(|\)|\[|\]|"(?:\\.|[^"\\])*"|[^\s()\[\]]+')
provider = '`DerivedCategory.monoidalCategoryOfMonoidalClosedBraidedCategory'


@dataclass
class Node:
    head: str
    children: list


def parse_expr(text):
    tokens = token_re.findall('(' + text + ')')
    at = 0

    def parse():
        nonlocal at
        token = tokens[at]
        at += 1
        if token not in ('(', '['):
            return token
        close = ')' if token == '(' else ']'
        head = tokens[at] if token == '(' else '['
        if token == '(':
            at += 1
        children = []
        while at < len(tokens) and tokens[at] != close:
            children.append(parse())
        if at >= len(tokens):
            raise ValueError('unclosed Expr representation')
        at += 1
        return Node(head, children)

    root = parse()
    if at != len(tokens):
        raise ValueError('extra tokens')
    return root


def app_head_args(node):
    args = []
    while isinstance(node, Node) and node.head == 'Lean.Expr.app':
        if len(node.children) != 2:
            raise ValueError('nonbinary Expr.app')
        args.append(node.children[1])
        node = node.children[0]
    return node, list(reversed(args))


def find_provider(node, found):
    if not isinstance(node, Node):
        return
    head, args = app_head_args(node)
    if isinstance(head, Node) and head.head == 'Lean.Expr.const' and \
            head.children and head.children[0] == provider and len(args) == 10:
        found.append(node)
    for child in node.children:
        find_provider(child, found)


def canonical(node, mapping):
    if not isinstance(node, Node):
        return node
    if node.head == 'Lean.Expr.fvar' and len(node.children) == 1:
        name = node.children[0]
        if isinstance(name, Node) and name.head == 'Lean.Name.mkNum' and \
                len(name.children) == 2:
            key = (name.children[0], name.children[1])
            if key in mapping:
                return '(fvar ' + mapping[key] + ')'
    return '(' + node.head + ' ' + ' '.join(canonical(c, mapping) for c in node.children) + ')'


def stage_piece(marker):
    start = stage.index(marker)
    value_start = stage.index('\nVALUE=', start) + len('\nVALUE=')
    type_start = stage.index('\nTYPE=', value_start)
    end = stage.find('\nDCC_', type_start + len('\nTYPE='))
    return (stage[value_start:type_start], stage[type_start + len('\nTYPE='):end])


post_value, post_type = stage_piece('DCC_FU_ALIGN_P2 stage=post')
pre_value, pre_type = stage_piece('DCC_FU_ALIGN_P2 stage=pre')
kernel_left = kernel.split('LEFT_BEGIN\n', 1)[1].split('\nLEFT_END', 1)[0]
kernel_right = kernel.split('RIGHT_BEGIN\n', 1)[1].split('\nRIGHT_END', 1)[0]

stage_map = {('`_uniq', str(3718 + i)): f'outer{i}' for i in range(8)}
pre_map = {('`_uniq', str(3607 + i)): f'outer{i}' for i in range(8)}
kernel_map = {('`_kernel_fresh', str(20079 + i)): f'outer{i}' for i in range(8)}
expressions = {
    'stage_post_value': (post_value, stage_map),
    'stage_pre_value': (pre_value, pre_map),
    'stage_post_declared': (post_type, stage_map),
    'kernel_tensor_left': (kernel_left, kernel_map),
    'kernel_tensor_right': (kernel_right, kernel_map),
}
rows = []
for label, (raw, mapping) in expressions.items():
    found = []
    find_provider(parse_expr(raw), found)
    for i, expression in enumerate(found):
        normalized = canonical(expression, mapping)
        digest = hashlib.sha256(normalized.encode()).hexdigest()
        raw_path = out_dir / f'{label}-provider-{i}.txt'
        raw_path.write_text(canonical(expression, {}) + '\n')
        rows.append((label, i, digest, len(normalized), raw_path.name))

with (out_dir / 'provider-match.tsv').open('w', newline='') as f:
    writer = csv.writer(f, delimiter='\t')
    writer.writerow(['capture', 'occurrence', 'canonical_sha256', 'canonical_length', 'expression_file'])
    writer.writerows(rows)

with (out_dir.parent / 'tensor-construction-ledger.tsv').open('w', newline='') as f:
    writer = csv.writer(f, delimiter='\t')
    writer.writerow(['side', 'construction', 'argument', 'provider_occurrences',
                     'canonical_sha256', 'canonical_length', 'expression_file'])
    for side, raw in (('left', kernel_left), ('right', kernel_right)):
        root = parse_expr(raw)
        head, args = app_head_args(root)
        if not isinstance(head, Node) or head.head != 'Lean.Expr.const' or \
                head.children[0] != '`CategoryTheory.MonoidalCategory.tensorLeft':
            raise ValueError(f'{side}: unexpected tensorLeft head')
        for i, arg in enumerate(args):
            occurrences = []
            find_provider(arg, occurrences)
            normalized = canonical(arg, kernel_map)
            name = f'{side}-tensorLeft-arg-{i}.txt'
            (out_dir / name).write_text(canonical(arg, {}) + '\n')
            writer.writerow([side, 'tensorLeft', i, len(occurrences),
                             hashlib.sha256(normalized.encode()).hexdigest(),
                             len(normalized), name])
        curried_head = Node('Lean.Expr.const',
                            ['`CategoryTheory.MonoidalCategory.curriedTensor', head.children[1]])
        curried = curried_head
        for arg in args[:-1]:
            curried = Node('Lean.Expr.app', [curried, arg])
        for construction, expression in (('tensorLeft', root), ('curriedTensor', curried)):
            normalized = canonical(expression, kernel_map)
            name = f'{side}-{construction}-complete.txt'
            (out_dir / name).write_text(canonical(expression, {}) + '\n')
            occurrences = []
            find_provider(expression, occurrences)
            writer.writerow([side, construction, 'complete', len(occurrences),
                             hashlib.sha256(normalized.encode()).hexdigest(),
                             len(normalized), name])
