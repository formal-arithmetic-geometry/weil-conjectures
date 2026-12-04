# Invocation record

All new runs used the pinned detached source revision and its matching
Mathlib package revision. Instrumented Lean came from the pinned Lean source
revision plus the linked observational C++ patches.

## Production real cone

`[DIRECT]` The original `WeilConjectures/CategoryTheory/DerivedCategory/Complete/Defs.lean`
source was checked with the complete linked [run-production.sh](run-production.sh).
It records the instrumented binary, source path, observer selectors,
environment, finite maximum, memory guard, one-hour watchdog and disk gate.

The target entry/exit events determine the declaration total. The final
identity-observer run also completed the entire source file with exit 0.
An earlier direct observer run was stopped after target exit; its target
totals matched the completed confirmation.

## Controlled replay

`[CONTROL]` The exact command, root hash selector, 80 GB virtual-memory guard,
archive selectors and per-process disk gate are in [run-cell.sh](run-cell.sh).
Each cell was passed as its sole argument to that script. The validation
pass used the same [Replay.lean](Replay.lean) with `DCC_NS_CELL=validate`; it
ran `Kernel.check` on both indices and both roots without a conversion
measurement. The selected replay root used a finite C runtime maximum
of 800,000,000 via `DCC_NS_REPLAY_LIMIT=1`, installed at its entry by the
instrumented type checker and verified in the checkpoint event.

The first inline and abbreviation replays were run before that budget
checkpoint was added. Both completed below 800,000,000 and reproduce the
baseline route. The finite-budget remeasurements are the published primary
figures for those cells; the earlier full captures remain archived and are
identified as preliminary.

## Historical source recovery

`[SOURCE]` The retained round-two sources and timing files are
`probes/round2/B-inline.lean`, `B-named.lean`,
`B-explicit-instance.lean`, `B-matrix.lean`, `B-phase-skip.lean`,
their `*-output.txt` and `*-time.txt` companions, and
`records/B00-round2.md`, `B10-round2.md`, `B01-round2.md`.
Commit `fe5f5d78f1cbf7fcd24dd98bc2bbf72e0ffb243b` records the
production named fix.

`[RECONSTRUCTION]` The exact original round-two shell command was not
retained. The following is a source-based reconstruction of its Lean
invocation shape, **not** a verbatim historical command:

```sh
lake env lean -Dbackward.isDefEq.respectTransparency=false \
  -DmaxSynthPendingDepth=3 probes/round2/B-named.lean
```

No heartbeat limit or timeout flag is inferred from that reconstruction.
The archived `B10-round2.md` records 2.27 s and `B01-round2.md` 2.35 s;
the `B00-round2.md` record reports a Kernel timeout after 118.66 s.
