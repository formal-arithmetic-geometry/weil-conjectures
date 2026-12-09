# Quot.lift boundary artifacts

The report is `EXPERIMENTS-SDT-QUOTLIFT-BOUNDARY-AND-ABC.md`.
All TSVs use zero-based Expr application-argument indices and label their
evidence and timing class. Root exclusive costs come from the frozen,
unselected root-557 event tree. Child replay costs come from separate fresh
Lean processes; the sequential strategy diagnostic records immediate replay
descendants without supplying the independent timing figures.

The full Expr text exceeds the 5 MB per-file publication limit. The external
`sdt-ql-archive` retains `selected-frames.txt.zst`,
`type-224451.txt.zst`, `type-224449.txt.zst`,
`type-56065.txt.zst`, `ql-selected-pairs.txt.zst`, and
`A-exact-pair.txt.zst`. Use the block keys in the TSVs and
`quotlift-pair-full-exprs.txt`; verify bytes with `CAPTURE-SHA256.tsv`.
`process-logs.tar.zst` contains the successful new runs and build log.
`preflight-logs.tar.zst` contains excluded stale-olean and initial replay
diagnostics. No preflight measurement is used in the report.
`selected-outcomes.log` and the small-argument selector log in the process
archive provide final selected-frame strategy outcomes. The reduced event
JSON also has a `branch` field, which is retained separately in the strategy
ledger because it is not always the final selected exit outcome.

`observer-ql.patch` is the observational change relative to the previous
round's instrumented Lean source. `exact-root.lean` is byte-identical to the
previous round's probe. The published package contains no machine-specific
paths or network addresses.
