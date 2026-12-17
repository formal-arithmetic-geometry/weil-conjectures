# SDT and DCC: full homGroup resurvey

## Scope and method

This round uses Lean 4.33.1, Mathlib `0df444a360e`, the unchanged SDT consumer revision `bdab171985a`, and the unchanged DCC consumer revision `9ba4d01f55cd`. The SDT checks are (1) the exact M0 probe source, byte-identical to the historical `tensor-root.lean` (SHA256 `07080217f965e46ca6d241cc4c79c8eb662dc72baa7881ff2ef7bace794c3a22`), and (2) the original `Derived/Tensor.lean` declaration check (SHA256 `cbdf300855e5b3b12f2a3bc5f4acfc29c5240cb75b230358f542b7f568138de7`). DCC is the unchanged real-body `RealKernel.lean` check (SHA256 `d8eb0be16ff6f752219fe46ce3dd43e41ed8b845640a0bd4f05ea51d14c65bb8`). All imports were freshly built in detached worktrees. Each measurement used a fresh Lean process and a new `.olean`; no earlier timing enters the tables. No source declaration was changed.

**Measurement labels.** Baseline wall is from the standard Lean binary with no tracing. Traced wall, Kernel HB, and recursive DefEq calls are from a separate observational C++ kernel build. A third, separate identity run infers operand types and records identifiers; its extra HB is excluded from every cost table. Every process had a 3,600-second limit, at most two owned Lean processes ran concurrently, and `LAKE_JOBS=2`. The disk gate stayed below 89%, and scratch stayed below 12 GB. The 1-minute machine load at each recorded baseline start is in the capture ledger; the machine has 80 logical CPUs.

Every DefEq root has an independent interval. Every `CategoryTheory.Preadditive.homGroup` comparison within each root has an interval, inclusive HB/calls/wall, and disjoint HB/calls/wall obtained by subtracting all nested homGroup descendants. The per-event ledger includes root/call/parent IDs, full ancestor path and map-site ID, absolute and relative maximum depth, left/right expression hashes and five argument-hash pairs, left/right inferred-type hashes, an ordered list of every local declaration's readable name and type/value hashes, and a context digest. These are complete **identifiers**, not a lossless serialization of every Expr. A bounded fresh SDT pilot retains selected full expression/type/context text. Hash pairs are unique within each census; hash uniqueness is weaker than a proof of Expr inequality.

## Baseline and observer wall

| Check | Baseline wall, s (fresh runs) | Reference baseline wall, s | Cost traced wall, s | Traced / reference | Notes |
| --- | ---: | ---: | ---: | ---: | --- |
| Original SDT M0 | 47.63, 47.53, 47.43, 47.43 | 47.48 | 63.64 | 1.34 | Repeated runs agree; load records for later runs. |
| Full SDT Tensor source | 115.98, 155.20, 190.53; recorded-load 110.17, 110.47, 120.78 | 110.47 | 198.43; independent trace 208.74 | 1.80 for primary trace | The 155/191-s runs had 36/62 s system time; recorded-load median uses the final three. |
| DCC real-body check | 612.21, 513.05, 526.25; recorded-load 479.82, 468.12 | 473.97 | 665.75 | 1.40 | First run overlapped observer build; middle runs had 56/53 s system time, final two 8/6 s. |

The ratios measure observer-plus-machine differences, not a causal kernel speedup or slowdown. All cost shares below use the same traced run. The standard baseline cannot expose per-root timers without instrumentation.

The two full Tensor cost traces agree exactly on root hashes, 14,378,863 root calls, 192,955,121 root HB, and all 47,288 per-event expression hashes, disjoint HB, and disjoint call counts. Their observer-inclusive root wall is 181.447 versus 190.809 s, and their whole-process traced wall is 198.43 versus 208.74 s. The primary tables use the lower-summary 198.43-s trace. This 10.31-s spread is a measured trace-wall uncertainty, not a change in recursive work.

Relative to the reference baselines, primary traced wall is 34% higher for M0, 80% higher for Tensor, and 40% higher for DCC. Comparing user CPU time instead gives about 35%, 48%, and 40% higher respectively. These are measured observer-plus-run differences; the extra Tensor wall beyond its CPU increase tracks the 35.79 s system time in that trace. No traced wall is substituted for baseline wall in the unchanged-total claim.

M0 baseline run 3 produced an `.olean`, but its wrapper was overwritten during execution and exited 127; it is retained in the archive as an excluded run. The four listed M0 runs all exited cleanly. The early Tensor and DCC baseline runs were repeated because of high system time or overlapping build work, and their wall values are shown rather than discarded silently.

Recorded 1-minute load at the later baseline starts (80 logical CPUs) was M0 runs 4/5: 2.82/2.40; Tensor runs 4/5/6: 2.12/2.33/2.28; DCC runs 4/5: 3.36/1.67. The [baseline ledger](resv/baseline-runs.tsv) retains per-run elapsed, user and system time, peak RSS, all three load averages, and Lean process count. Earlier runs had no persisted load snapshot and are marked accordingly.

## Top-down reconciliation

All wall entries in the following table are **traced wall seconds**. HB entries are **traced Kernel heartbeat deltas**. Each row is a disjoint partition of the complete unchanged check; the last three wall columns sum to traced total, and the last three HB columns sum to total HB. Root wall intervals do not overlap. M0 total HB is the sum of pre-reset counters (the last reset was followed only by zero counters); the other totals are sums of per-declaration exit counters.

| Check | All roots | Total traced wall | Hom disjoint wall | Other root wall | Outside-root wall | Total HB | Hom disjoint HB | Other root HB | Outside-root HB |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| SDT M0 | 557 | 63.640 | 55.526 | 0.686 | 7.427 | 83,728,442 | 82,812,696 | 914,471 | 1,275 |
| Full SDT Tensor | 3,085 | 198.430 | 179.304 | 2.164 | 16.962 | 192,982,769 | 190,877,317 | 2,098,891 | 6,561 |
| DCC | 1,843 | 665.750 | 593.652 | 0.977 | 71.121 | 721,873,607 | 720,940,418 | 929,199 | 3,990 |

The outside-root wall includes elaboration, instance synthesis, command dispatch, observer reporting, garbage collection, and output/serialization. It is measured as a residual, so the table does not pretend to split those overlapping or untagged activities further. The HB residual captures kernel work outside recorded DefEq roots; it does not measure CPU time. The largest unexplained *phase identity* is the 66.271-s traced DCC target remainder after all its DefEq roots; this is observer-inclusive and cannot be assigned specifically to instance synthesis with the available hooks.

| Check/phase | Traced wall, s | HB | Kernel roots inside phase | Outside-root portion |
| --- | ---: | ---: | --- | --- |
| SDT M0 five declaration additions | 0.003 | 1,682 | 387 roots: 0.0004 s, 759 HB | 0.0024 s, 923 HB outside roots. |
| SDT M0 outside declaration additions, including `run_cmd` | 63.637 | 83,726,760 | 170 roots: 56.212 s, 83,726,408 HB; root 557 dominates | 7.425 s, 352 HB outside roots. The printed manual-comparison timer is 61.839 s within this phase. |
| Full Tensor target declaration | 196.415 | 192,960,653 | 561 roots: 181.453 s, 192,959,485 HB; dominant root 3085: 181.447 s, 192,955,121 HB | 14.962 s, 1,168 HB inside target outside roots. |
| Full Tensor other declarations | 0.034 | 22,116 | 2,524 roots: 0.015 s, 16,723 HB | 0.019 s, 5,393 HB outside roots. |
| Full Tensor process outside declaration additions | 1.981 | 0 | none | Imports, command dispatch, output and observer teardown. |
| DCC target declaration | 660.896 | 721,865,781 | 410 roots: 594.625 s, 721,864,943 HB; value/final roots 1842/1843 dominate | 66.271 s, 838 HB inside target outside roots. |
| DCC other declarations | 0.016 | 7,826 | 1,433 roots: 0.004 s, 4,674 HB | 0.011 s, 3,152 HB outside roots. |
| DCC process outside declaration additions | 4.838 | 0 | none | Imports, command dispatch, output and observer teardown. |

DCC's target checkpoint further separates 1,052 HB in type checking, 3,216,793 HB in value checking, and 718,647,936 HB in final DefEq. Within the value check, root 1842 owns 3,215,709 HB. The full Tensor target contains additional short roots totaling 4,364 HB beyond root 3085; other declarations contribute 22,116 HB. Full root and declaration ledgers are in `resv/*-roots.tsv`, `resv/*-declarations.tsv`, and the capture archive.

The declaration checkpoint stream has 16 additions in the Tensor source (the target plus 15 others), 13 in DCC (the target plus 12 others), and five additions before the M0 `run_cmd`. The residual wall in the phase table includes those other declarations and command overhead; it is not assigned to the target root. Instance synthesis occurs within elaboration or comparison, and the observer does not expose a separate, nonoverlapping synthesis timer. That subphase remains unallocated rather than being counted twice.

## Root census

| Check/root | Root operand hashes | Root calls | Root max depth | Root HB | Root traced wall, s | Hom events | Hom disjoint calls | Hom disjoint HB | Hom disjoint wall, s | Root remainder HB / s |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| M0 / 557 | 707426742 / 65806873 | 6,239,533 | 95 | 83,725,493 | 56.211 | 20,516 | 6,125,369 | 82,812,696 | 55.526 | 912,797 / 0.685 |
| Tensor / 3085 | 2307677411 / 2784945067 | 14,378,863 | 99 | 192,955,121 | 181.447 | 47,288 | 14,118,557 | 190,877,317 | 179.304 | 2,077,804 / 2.143 |
| DCC / 1842 | 1224087340 / 303521547 | 197,266 | 98 | 3,215,709 | 3.748 | 20 | 195,516 | 3,204,566 | 3.734 | 11,143 / 0.013 |
| DCC / 1843 | 1400702302 / 2936456747 | 43,909,377 | 116 | 718,647,936 | 590.875 | 4,480 | 43,794,692 | 717,735,852 | 589.918 | 912,084 / 0.958 |

All other roots have zero homGroup events: 556 M0 roots, 3,084 Tensor roots, and 1,841 DCC roots. Their costs remain in the full root ledger and in the reconciliation above. The homGroup fraction of its containing root is 98.91% HB for M0, 98.92% for full Tensor, 99.65% for DCC value, and 99.87% for DCC final. These fractions use **disjoint** homGroup charges.

## Families and sites

Family keys are the ordered pairs of hashes of the category Expr, category instance, and Preadditive instance arguments. The exact full three-pair keys and per-family quantiles are in `resv/*-aggregates.tsv`; family names below identify the ordered high, medium, and small-cost signatures within each root. DCC final-root signatures match Sheaf over `ModuleCat R`, functor category, and `ModuleCat R` respectively. The DCC value root has distinct hashes in its local context and is listed separately.

| Root | Family | Events | Disjoint HB | Traced disjoint wall, s | Median / max HB per event |
| --- | --- | ---: | ---: | ---: | ---: |
| M0 557 | F1, outer Sheaf | 892 | 54,723,588 | 36.716 | 61,349 / 61,629 |
| M0 557 | F2, nested functor | 892 | 27,730,524 | 18.647 | 31,088 / 31,116 |
| M0 557 | F3, base category `A` | 18,732 | 358,584 | 0.163 | 16 / 66 |
| Tensor 3085 | F1, outer Sheaf | 2,056 | 126,133,849 | 117.716 | 61,349 / 61,654 |
| Tensor 3085 | F2, nested functor | 2,056 | 63,916,956 | 61.166 | 31,088 / 31,116 |
| Tensor 3085 | F3, base category `A` | 43,176 | 826,512 | 0.423 | 16 / 66 |
| DCC 1842 | F1 / F2 / F3 | 4 / 4 / 12 | 2,045,194 / 1,158,640 / 732 | 3.010 / 0.724 / 0.000 | 511,201 / 289,660 / 61 |
| DCC 1843 | Sheaf / functor / ModuleCat | 896 / 896 / 2,688 | 458,036,524 / 259,535,360 / 163,968 | 379.166 / 210.638 / 0.114 | 511,201 / 289,660 / 54 |

The M0 and full Tensor HB shares are identical to three decimals: F1 66.081%, F2 33.486%, F3 0.433%. DCC's heavy Sheaf/functor pair owns 99.98% of the final-root homGroup HB; the small ModuleCat family accounts for three fifths of the event count but only 0.023% of those HB. The structural signatures, not merely the head constant, distinguish these families. A large F1 subtree contains F2 and smaller homGroup descendants; its inclusive 93,000-ish HB is never added to F2's disjoint charge.

As a direct double-counting check, naive sums of all **inclusive** homGroup HB would be 111,089,124 (M0), 256,052,545 (Tensor), and 981,963,818 (DCC), each larger than its whole-check HB. The disjoint sums in the reconciliation are 82,812,696, 190,877,317, and 720,940,418 HB instead.

| Check | `Quot.lift` sites: events / HB / traced s | Other map descendants: events / HB / traced s | Largest individual lift sites (call ID: events, HB) |
| --- | --- | --- | --- |
| M0 | 18,400 / 74,271,200 / 50.153 | 2,116 / 8,541,496 / 5.374 | 224451: 5,704, 23,024,072; 2210999: 5,704, 23,024,072; 4057361: 4,232, 17,082,376; 5400337: 2,760, 11,140,680. |
| Full Tensor | 42,504 / 171,566,472 / 161.782 | 4,784 / 19,310,845 / 17.523 | Five sites of 5,704 events and 23,024,072 HB each; further sites and IDs in the aggregate ledger. |
| DCC | 4,000 / 640,835,200 / 526.031 | 500 / 80,105,218 / 67.621 | 1766461 and 15683497: 1,240, 198,658,912 each; 28620133: 920, 147,392,096; 38028749: 600, 96,125,280. |

The site label uses the earliest `Quot.lift` ancestor in the complete parent path; remaining events are grouped by their earliest `Functor.map` or `NatTrans.app` ancestor. Every individual map-site row, including its quantiles, is in `resv/*-aggregates.tsv`.

## Distribution and outliers

| Check | Disjoint HB p25 / median / p75 / p95 / p99 / max | Traced disjoint wall p50 / p95 / p99 / max, ms | HB buckets |
| --- | --- | --- | --- |
| M0 | 16 / 16 / 16 / 31,088 / 61,349 / 61,629 | 0.007 / 20.125 / 40.284 / 706.345 | 18,732 at <=100 HB; 1,784 at 10,001-100,000. |
| Tensor | 16 / 16 / 16 / 31,088 / 61,349 / 61,654 | 0.008 / 24.383 / 48.569 / 2,774.821 | 43,176 at <=100 HB; 4,112 at 10,001-100,000. |
| DCC | 54 / 75 / 289,660 / 511,201 / 511,201 / 511,629 | 0.052 / 415.163 / 430.837 / 7,383.508 | 2,700 at <=100 HB; 1,800 above 100,000. |

The largest HB events are M0 root557/call389 (61,629 HB, relative depth 37), Tensor root3085/call430 (61,654 HB, relative depth 37), and DCC root1843/call557 (511,629 HB, relative depth 56). Their costs are only slightly above the respective family plateaus. Maximum wall events are different: M0 call4505071 (0.706 s), Tensor call9155264 (2.775 s), and DCC call28963213 (7.384 s). Their HB remains on the family plateau, so these are wall-time outliers consistent with scheduling or observer effects, not anomalous recursive work. The top 50 rows per target and the complete per-event distribution are archived and summarized in `resv/*-outliers.tsv` and the complete ledger.

## Answer to the discrepancy

The earlier 248-event Tensor-only root 558 had 1,734,062 calls and about 21 s of exclusive comparison time in those selected subtrees. It was a separate, narrower comparison, not the original M0 root 557 (6,239,533 calls) and not the full Tensor declaration check (root 3085, 14,378,863 calls). The fresh original M0 census now finds 20,516 homGroup events, including 1,784 expensive F1/F2 events, and 55.526 traced seconds of disjoint homGroup cost in its 56.211-s root. The full Tensor declaration has 47,288 events, including 4,112 expensive events, and 179.304 traced seconds of disjoint homGroup cost in its 181.447-s root. Its remaining 16.962 traced seconds are outside all DefEq roots, with 2.164 seconds in other portions of roots. The selected 248 were representative of the expensive *mechanism* but quantitatively biased as a denominator for the complete M0 or declaration check.

DCC's earlier four-map census had 4,240 occurrences; the fresh all-root census has 4,500, including 20 in value root 1842. The old family counts were 848/848/2,544, and the new combined counts are 900/900/2,700, preserving the 1:1:3 proportions exactly. The four principal lift sites contain 4,000 events and 640,835,200 disjoint HB, while 500 other map descendants contain 80,105,218 HB. The previous Sheaf/functor/ModuleCat family attribution is qualitatively representative, but the prior site gate missed 260 events versus the old 4,240 count and about 11.1% of the newly measured total homGroup HB lies outside the four principal lifts. No missing root HB remains after the explicit outside-root residual in the top-down table. The unresolved boundary is a finer attribution of that residual among elaboration, instance synthesis, observer cleanup, and serialization.

## Artifacts and audit

The [M0 ledger](resv/m0-cost-1-complete.tsv.zst) and [DCC ledger](resv/dcc-cost-1-complete.tsv.zst) are full joined per-event ledgers. The full Tensor ledger is one zstd stream split into numbered [part 00](resv/sdt-cost-3-complete.tsv.zst.part00) and [part 01](resv/sdt-cost-3-complete.tsv.zst.part01), each under 5 MB; concatenate parts in order before decompressing. `resv/*-roots.tsv`, `resv/*-declarations.tsv`, `resv/*-aggregates.tsv`, `resv/*-outliers.tsv`, and `resv/*-summary.json` provide root, declaration, site, family, quantile, and outlier indexes. Full raw process logs, fresh `.olean` files, identity streams, selected full text, reducer source, and the unsplit ledgers are retained in the external `resv-archive/`. [CAPTURE-SHA256.tsv](resv/CAPTURE-SHA256.tsv) lists checksums. A stopped pilot of full text serialization is retained but excluded from measurements because its projected size exceeded the scratch cap. No historical measurements were reused, and no change was committed or pushed.
