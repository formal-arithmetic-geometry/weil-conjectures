# Single-map capture index

The report is `EXPERIMENTS-SDT-SINGLE-MAP-COST.md`. The numbered artifacts
requested by the experiment plan are the eleven TSVs in this directory:
`root-identity`, `map-field-paths`, `map-field-partition`,
`nattrans-app-paths`, `nattrans-app-child-costs`,
`nattrans-app-recursive-tree`, `underlying-functor-map`,
`whiskerRight-aux5`, `kernel-strategy-frames`, `mapcomp-validation`, and
`hypotheses`. `type-probes`, `expr-size-dag`, `selected-summary`, and
`selected-contexts` provide supporting evidence.

The exact unchanged obligation is in `exact-root.lean`; `aux5.lean` prints
the pinned declaration's type and value. `observer.patch` is the complete
observational Lean source change against the pinned Lean commit. The reducers
generate selected events and ledgers from a complete JSONL event stream.
`selected-events.jsonl` and `selected-outcomes.log` are compact inputs for
regenerating the TSVs.

`CAPTURE-SHA256.tsv` checks the external full archive. The archive has the
fresh complete M0 trace (`m0-events-sm.jsonl.zst`), the selected complete
Expr capture (`selected-frames.txt.zst`), and four type-only selected Expr
captures (`type-<call>.txt.zst`). Archive files are deliberately absent from
this publication because each exceeds the per-file publication limit.

Costs in the TSVs come from the earlier unselected complete M0 trace at the
same root identity. The fresh complete selected trace verifies the identity,
event coverage, and operands; full Expr printing changes its absolute timing.
No 4.35 or 4.36 root is included in these ledgers. The type-only runs added
observational inference without changing the theorem or recursive call count.
