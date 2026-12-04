# Capture and source index

The TSV files are compact reductions of new Lean 4.33.1 runs. The root event
stream and selected full Expr captures are archived outside the publication
tree under the filenames in `CAPTURE-SHA256.tsv`. The checksums cover the full
compressed captures, not these summaries. Root timings in the partition are
exclusive charges within one trace. Replay timings in the target and
NatTrans tables are independent runs and overlap structurally.

`probes/` contains the Lean sources. `observer.patch` is the complete diff
against Lean source revision `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`;
it includes inherited observational hooks plus this round's selected-frame,
cache-region, and lazy-delta additions. `reduce_events.py` checks event
coverage and partitions enter/exit call intervals. `selected_summary.py`
reduces only the selected full-Expr capture. No Kernel decision was modified.

For the exact M0 identity, run `probes/exact-root.lean` in the pinned consumer
and package revisions with `LEAN_DEFEQ_ANATOMY=counters` and the instrumented
shared library. A complete trace uses `LEAN_DEFEQ_ANATOMY=trace` and
`LEAN_DEFEQ_MPRWE_ROOT=557`; the trace must report full 6,239,533-call
coverage before event reductions are interpreted.
