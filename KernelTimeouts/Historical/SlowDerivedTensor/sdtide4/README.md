# Round 15 reduced evidence

Evidence labels are defined in the two parent reports, `EXPERIMENTS-SDT-IOM.md` and `EXPERIMENTS-SDT-KPU.md`. The primary root is current master `ac2b2d63e4a0c672f4492bc8d8ce5919ba0424f3` with a scratch-only `abbrev IsLeftDerivedFunctor₂` overlay, Lean v4.35.0, and the finished sorry-free provider. The historical fallback is the pinned READY4.2 replay. [A15,H14]

## Files

- `kernel.lean`, `kernel-standard.out`, `kernel-prebuilt-counter.out`, `kernel-prebuilt-trace.out`, `current-root-counters.txt`: original type checking and explicit Kernel DefEq, with distinct timing and equal 8,090,218-call counter/trace totals. [K15]
- `current-expected.raw.gz`, `current-meta.raw.gz`, `current-checked.raw.gz`, `current-value.raw.gz`, `current-raw-sha256.txt`, `args-current.out`: current raw Expr representations, hashes, and binder/application-spine audit. The uncompressed raw files remain in scratch; compression changes no Expr content. The argument probe saves/restores Meta state around each independent Meta DefEq comparison, and separately calls pure Kernel DefEq. [A15]
- `paths.lean`, `paths-current.out`, `aux-paths.lean`, `aux-paths.out`, `current-occurrence-index.tsv`, `field-app.lean`, `field-app.out`, `decls-current.out`: complete constructor paths with zero-based IDs, application arguments, universes, bridge-auxiliary paths, and declaration spine summaries. [A15,D15]
- `ocr-decl-*.raw`, `current-target-bridge*.raw`, `bridge-raw.lean`, `bridge-raw.out`: selected raw compiled provider types and values, including the generic field, K providers, specialized adapter, generic bridge, D' provider, target bridge, and target bridge auxiliaries. Every file is individually under 5 MB. [D15]
- `bridge-current-trace.out`, `class-current-trace.out`, `adapter-current-trace.out`, `consumer-current-trace.out`, and `trace-{bridge,class,adapter,consumer}.patch`: focused current source-site Meta synthesis traces and the trace-only edits to scratch source copies. [S15]
- `current-root-first150.jsonl`, `current-relevant-enter.jsonl`, `current-full-boundary.jsonl`, `current-full-coverage.txt`, `current-root-delta-summary.txt`: reduced observational Kernel event records and coverage/delta summaries. The full root had 21,939,316 event records and was below the 26,000,000-event cap; its temporary raw log exceeded 2 GB and was deleted after reduction. `current-relevant-enter.jsonl` contains all 695 matching direct provider/composition head pairs. [K15]
- `current-stage1-counter.out`, `current-stage1-counter.txt`, `current-stage1-target.out`, `current-stage1-target-counters.txt`, `current-stage1-prefix-focus.jsonl`, `current-target-exprs.raw`: fresh exact-source v4.35.0 stage-one counter and trace parity, selected parent/reduction records, and complete paired operands at calls 39 and 6,199,767. The target file also stores both sides' shortcut before/after expressions at call 1345 and each nested `Functor.uncurry/6` spine. The stage-one explicit root ID is 514; 150 belongs to the earlier prebuilt instrumented replay. The 13 MB raw prefix was reduced to the focused JSONL file, then removed. [K15]
- `paths-regular.out`, `field-app-regular.out`, `current-regular-trace.jsonl`, `current-regular-counters.txt`, `current-regular-trace.out`: the regular-definition raw occurrence inventory and complete 412-call control. The consumer path and full application-spine outputs match the abbreviation control. [G15]
- `abbrev-overlay.patch`: the only source change in the scratch Lean module overlay. `axioms.lean`/`axioms.out` show that the rebuilt consumer and finished class provider depend only on `propext`, `Classical.choice`, and `Quot.sound`. [A15]
- `instrumentation-v435.patch`: observational-only instrumentation against the exact v4.35.0 source revision `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. No conversion or typeclass result is changed. [K15]
- `ocr-*`, `uncurry-fields.txt`, `source-transport.txt`, `field-summaries.txt`: pinned historical/STM evidence retained for explicit fallback comparisons; event IDs in those files do not identify current-root events. [H14,S12]

## Replay

Set `WORKTREE` to a clean detached checkout of the commit above, `SCRATCH` to a scratch directory, and `BASE_PATH` to the output of `lake env printenv LEAN_PATH` in that worktree. The overlay contains rebuilt copies of `LeftDerivedTwo`, `HasMonoidalDerivedCategory`, and the consumer, with the historical `abbrev` restored only in the scratch copy of `LeftDerivedTwo`. The source patch and probes in this directory are sufficient to inspect the observational changes and Kernel entry point; the overlay module sources remain in scratch. [A15,K15]

```sh
cd "$WORKTREE"
BASE_PATH="$(lake env printenv LEAN_PATH)"
LEAN_PATH="$SCRATCH/overlay_lib:$BASE_PATH" lean -R "$SCRATCH" "$SCRATCH/kernel.lean"
LEAN_PATH="$BASE_PATH" lean -R "$SCRATCH" "$SCRATCH/kernel.lean"
```

For the instrumented replay, build exact Lean source revision `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` with `instrumentation-v435.patch` applied using a stage-one CMake build against same-revision stage zero. Use the same probe with `LEAN_DEFEQ_ANATOMY=counters` or `trace`. Set `LD_LIBRARY_PATH` with the stage-one `lib/lean` **first** when running under `lake env`; otherwise Lake's stock library is loaded. Use `LEAN_DEFEQ_MPRWE_ROOT=514` for the fresh stage-one observer, or 150 for the separate prebuilt instrumented binary. The targeted C++ observer is root-ID-specific and records calls 39, 1345, and 6,199,767; the full trace established those IDs before targeting. Build parallelism was two jobs, with each build/probe bounded by 3600 seconds; no more than three Lean/Lake build or probe processes ran concurrently. Raw logs larger than 2 GB were removed after reduction, and filesystem occupancy stayed at 89%. [K15]

The stock executable has no recursive-call counter. The instrumented counter and trace modes agree on 8,090,218 calls in the abbreviation root and on 412 calls in the regular root; stock and instrumented binaries agree on the true DefEq result. This is the measurable parity; a literal recursive-call count from an uninstrumented binary is unavailable. [K15,G15,U]
