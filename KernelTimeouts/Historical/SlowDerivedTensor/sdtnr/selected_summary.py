#!/usr/bin/env python3
"""Summarize only the selected operand blocks of a large Expr capture."""

import re
import sys

keys = (
    b"`_kernel_fresh 249636", b"`_kernel_fresh 249637",
    b"whiskerRight", b"whiskerLeft", b"NatTrans.app", b"Functor.map",
    b"CategoryStruct.comp", b"DerivedMonoidal",
)
print("call\tside\tbytes\t" + "\t".join(x.decode() for x in keys) + "\tprefix")
call = ""
side = None
counts = [0] * len(keys)
size = 0
prefix = b""

for line in sys.stdin.buffer:
    if line.startswith(b"DCC_HB_SELECTED"):
        match = re.search(rb"call=(\d+)", line)
        call = match.group(1).decode() if match else "?"
    elif line == b"LEFT_BEGIN\n" or line == b"RIGHT_BEGIN\n":
        side = "left" if line[0] == ord("L") else "right"
        counts = [0] * len(keys)
        size = 0
        prefix = b""
    elif line == b"LEFT_END\n" or line == b"RIGHT_END\n":
        if side:
            print(f"{call}\t{side}\t{size}\t" +
                  "\t".join(str(n) for n in counts) + "\t" +
                  prefix.decode("utf-8", "replace").replace("\t", " ").replace("\n", " "))
        side = None
    elif side:
        size += len(line)
        for i, key in enumerate(keys):
            counts[i] += line.count(key)
        if len(prefix) < 180:
            prefix += line[:180 - len(prefix)]
