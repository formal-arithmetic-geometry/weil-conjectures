# Measurement classes

- Original-root controls: root result, operand hashes, calls, HB; fresh consumer verification.
- Frozen per-occurrence path observer: inclusive and disjoint occurrence HB, wall ns, calls in 01-04.
- Original detailed trace: same-run disjoint wall reconciliation, selected field frames, inside-hom path edges in 03-04 and 08-09.
- Identity/type capture: full `Lean.Expr` DAGs, inferred types and local contexts; no costs added to the frozen ledger.
- Outside-hom path run: per-edge HB/calls and wall on root-to-hom ancestors; rows labeled separately in 04 and never summed with original-trace wall.
- Fresh checker probes: latest cold, warm, projection, WHNF-exposure, and identical-side measurements in 07; separate from original totals. The raw archive retains both repeated passes.
