# DCC local-boundary invocation record

All paths below are relative to the owned `dcc-lb/base` detached worktree or its parent `dcc-lb/`. `dcc-lb/base` is pinned to Weil `9ba4d01f55cd864882a84a5f566d52ef44c2d389`; its `.lake/packages` points to the identical Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. The owned Lean copy is pinned to `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. `lean-build` and the owned Weil build are symlinks into disposable tmpfs. Full captures live in the separate `dcc-lb-archive/` store. No earlier checkout was edited. Root disk checked at 89% before each build or trace. One expensive Lean process ran at a time.

The common comparison command, run from `dcc-lb/base`, was:

```sh
ulimit -v 83886080
LEAN_PATH="$(lake env printenv LEAN_PATH)" \
  DCC_LB_CELL="$CELL" DCC_LB_KERNEL_HASH="$RIGHT_HASH" \
  DCC_LB_KERNEL_LIMIT="$LIMIT" LAKE_JOBS=16 \
  /usr/bin/time -v timeout 3600 ../lean-build/stage1/bin/lean \
  -Dbackward.isDefEq.respectTransparency=false \
  -DmaxSynthPendingDepth=3 -DmaxHeartbeats=800000 \
  ../BoundaryReplay.lean
```

For selected B0/B2 traces, `DCC_LB_TRACE=1 DCC_NS_DECISION_LOG=1` were added; the older B0 selected-major trace captured complete projection-major Exprs. B0, B1 and B4 used `LIMIT=10000000` and stopped at the internal cap. B2 and B3 used `LIMIT=800000000` and completed. The right full-root hash was `2936456747` for B0/B2/B4 and each replacement's logged `rightRootHash` for B1/B3. The original root hashes were checked before replacement. `DCC_LB_CELL=validate` ran separately before the comparison runs. The independent C command used `DCC_LB_CELL=provider DCC_LB_ARG=$i` for each `i=0..9` in a fresh process, with `DCC_NS_REPLAY_HASH` set to the corresponding right argument hash in the capture and the same 800M limit. Original-root extraction used `DCC_LB_CELL=audit`; the saved overlay alone has `debug.skipKernelTC`, and every comparison operand was separately checked.

The real-source command used the same `LEAN_PATH`, `LAKE_JOBS`, `ulimit`, `timeout`, Lean flags, and `../SourceCone.lean`; its source-declaration final check completed. Declaration metadata came from `../DeclarationAudit.lean` under the same pinned imports.

The E commands, each in a fresh process from `dcc-lb/base`, were:

```sh
ulimit -v 83886080
LEAN_PATH="../lean-build/stage1/lib/lean:$(lake env printenv LEAN_PATH)" \
  DCC_LB_AUX_MODE="$MODE" DCC_AO_TRACE=1 \
  DCC_LB_KERNEL_HASH=1942381577 DCC_LB_KERNEL_LIMIT="$LIMIT" \
  LAKE_JOBS=16 /usr/bin/time -v timeout 3600 \
  ../lean-build/stage1/bin/lean \
  -Dbackward.isDefEq.respectTransparency=false \
  -DmaxSynthPendingDepth=3 -DmaxHeartbeats=800000 \
  ../ProductionPrefix.lean
```

`MODE` was empty/`whole`/`p1`/`p3`/`both`/empty for normal, whole-target, the three selective controls, and restoration. The normal and restoration limits were 800M; the bounded bypass limits were absolute 10M. The source prefix is byte-identical to the original module through the target definition, then closes the namespace. `DCC_NS_STAGE_TRACE` was off; `DCC_AO_TRACE` and direct `mkAuxLemma` logs were on. The normal source and its imported Lean libraries were verified to resolve through the owned Lean copy. `compile=false` in the target `addNonRecAux` call for all variants. Every cache variant reprocessed the prerequisite declarations before the target in the same order.

| Capture | Result | Final comparison entry/end | Wall time | Peak RSS KiB | Exit |
| --- | --- | --- | --- | ---: | ---: |
| B0-major | heartbeat cap | 5630 / 10000001 | 0:10.29 | 4089504 | 0 (probe reported `error`) |
| B1-valid | heartbeat cap | 5630 / 10000001 | 0:10.51 | 4102328 | 0 (probe reported `error`) |
| B2-final | `true`, 557 HB | 5630 / 6187 | 0:02.16 | 3599788 | 0 |
| B3 | `true`, 557 HB | 5630 / 6187 | 0:02.17 | 3594772 | 0 |
| B4 | heartbeat cap | 5630 / 10000001 | 0:10.44 | 4101012 | 0 (probe reported `error`) |
| D-source | checked, 535 HB | 3217845 / 3218380 | 0:05.79 | 3838236 | 0 |
| E-normal-good | checked, 118 HB | 2488 / 2606 | 1:14.39 | 2425644 | 0 |
| E-whole | heartbeat exception | 3217188 / 10000001 | 2:33.22 | 2719888 | 1 |
| E-p1 | heartbeat exception | 3212050 / 10000001 | 2:21.15 | 2803276 | 1 |
| E-p3 | heartbeat exception | 3215723 / 10000001 | 1:35.42 | 2657376 | 1 |
| E-both | heartbeat exception | 3217156 / 10000001 | 2:21.52 | 2746904 | 1 |
| E-restored | checked, 118 HB | 2488 / 2606 | 1:14.17 | 2431708 | 0 |
| E-whole-full | checked | counter log not enabled | 10:26.84 | 38669032 | 0 |
| E-whole-full-measured | checked, 718648040 HB | 3217188 / 721865228 | 11:19.37 | 38629828 | 0 |
| E-p1-full | checked, 718642378 HB | 3212050 / 721854428 | 11:12.45 | 38686632 | 0 |
| E-p3-full | checked, 718423443 HB | 3215723 / 721639166 | 10:46.55 | 38569456 | 0 |
| E-both-full | checked, 718648040 HB | 3217156 / 721865196 | 10:20.34 | 38685268 | 0 |

The ten fresh C argument comparisons have `(HB,calls)` 0 `(1,1)`, 1 `(1,1)`, 2 `(27,9)`, 3 `(52,14)`, 4 `(64,18)`, 5 `(31,13)`, 6 `(31,13)`, 7 `(65,17)`, 8 `(31,13)`, 9 `(492,160)`. Their entry/end counters and outcomes are in `provider-arguments.tsv` and the raw `C-arg-*.err` captures; full values and inferred Types are in compressed sidecars. The original 800M baseline cost comes from the prior published DCC rounds and was not rerun.

The disposable observer source is in `sources/type_checker.cpp`; the Lean source copies are in `sources/`. `CAPTURE-SHA256.tsv` associates the raw capture and reduced artifact hashes. The source-level instrumentation prints values/types and retains normal declaration insertion. The narrow B0 follow-up attempts with the modified library/source observer were intentionally stopped before the comparison and are excluded from the result table; no failure inference uses them.

## Whole-target 800M confirmation

The first full whole-target bypass used `MODE=whole`, `LIMIT=800000000`, the common E command and 80 GB virtual guard. It completed the final declaration check with exit 0, 10:26.84 wall time and 38,669,032 KiB peak RSS. It did not enable `DCC_HB_LOG`, so its final-comparison heartbeat counter is intentionally not inferred from runtime. The measured repeat added `DCC_NS_TARGET=DerivedCategory.derivedCompletionCone` and `DCC_HB_LOG` pointing to `E-whole-full-measured-checkpoints.jsonl`; it completed from 3,217,188 to 721,865,228, 718,648,040 final heartbeats at an 800M maximum. The ordinary target result was checked in both fresh processes.

The three full selective checks use the exact archived `E-full-runner.sh` script. It runs `MODE=p1`, `p3`, `both` sequentially, with a fresh Lean process, pre-run disk check, `DCC_NS_TARGET`, per-variant `DCC_HB_LOG`, 800M internal maximum, 3,600-second external timeout, and 80 GB virtual-memory guard for each. Their results are in `auxlemma-full-checks.tsv` and the corresponding raw captures.

After all comparison runs, the target-scoped type observer in `sources/AbstractNestedProofs.lean` was rebuilt with `cmake --build ../lean-build/stage1 -j16` (39.13 seconds, exit 0; root disk 89%). The earlier comparison source is retained as `sources/AbstractNestedProofs.before-type-trace.lean`. The exact archived `E-type-runner.sh` uses `DCC_LB_AUX_TYPE_TRACE=1`, `DCC_AO_TRACE=1`, the same production prefix, fresh processes, and the usual 80 GB and 3,600-second guards. Normal uses `-DmaxHeartbeats=800000`; whole/p1/p3/both use `-DmaxHeartbeats=10000`. Each finished capture is losslessly zstd-compressed in the full archive. `auxlemma-type-audit-runs.tsv` records wall time, peak RSS, exit and the 13 Type events per policy. The bypass type audits hit the 10M cap after Type capture, during abstraction in three cases and in the final Kernel check for p3; their counters are intentionally not substituted for the independent full-check counters.
