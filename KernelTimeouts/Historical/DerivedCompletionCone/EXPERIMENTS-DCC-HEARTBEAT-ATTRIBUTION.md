# Derived Completion Cone: Kernel heartbeat attribution

## Scope and evidence

[SOURCE] This measures the ordinary `realInlineCone` declaration with the original eight-binder telescope, declaration order, imports and cone body. The probe is [RealKernel.lean](dcchb/RealKernel.lean); [StageOnly.lean](dcchb/StageOnly.lean) and [Calibration.lean](dcchb/Calibration.lean) are the stage and counter-reset probes. Its body is `((tensorLeft K).mapCone (DerivedCategory.quotPowCone J I)).extend (ρ_ K).inv`; the declared Type is the inline diagram expression. The source revisions are Lean `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, and project `9ba4d01f55cd864882a84a5f566d52ef44c2d389`. Runs used `backward.isDefEq.respectTransparency=false` and `maxSynthPendingDepth=3`.

[SOURCE] The copied observer instruments the actual elaboration-to-Kernel declaration path, the three `environment::add_definition` phases, `check_system`, and nested DefEq, WHNF and infer frames. The [observer sources](dcchb/sources/kernel/type_checker.cpp) and [proof-retention source](dcchb/sources/Lean/Meta/AbstractNestedProofs.lean) are supplied. Baseline hooks record the original work and do not invoke Kernel operations to enrich records. `g_heartbeat` is the Kernel checkpoint counter; `IO.getNumHeartbeats` and recursive DefEq calls are separate quantities. The later Lean counter-reset change is not present at this pinned revision.

## A. Timeout boundary and phase accounting

[MEASURED] [heartbeat-config.txt](dcchb/heartbeat-config.txt) records effective option `maxHeartbeats=200000`, internal and active Kernel maximum `200,000,000`, target-entry counter `0`, and remaining target budget `200,000,000`. The target entered with `maxRecDepth=512`, `g_rec_depth=0`, and a recorded task/thread identity. The throw incremented `g_heartbeat` from `200,000,000` to `200,000,001` in `type checker: whnf`, with `g_rec_depth=87`, exception `heartbeat_exception`, and active WHNF frame ID `200000001`. Its [frame record](dcchb/heartbeat-timeout-active-frame.tsv) has expression head `AddHom.proj`, hash `3036551678`, parent WHNF frame `200000000` with the same head and hash `1450931007`. The external `timeout 3600` watchdog did not fire. The exact [checkpoint records](dcchb/heartbeat-checkpoints.jsonl) show no counter reset on the target thread during the check.

[MEASURED] A pinned-build calibration checked two sequential definitions on the same thread: counters `0..6` and `6..12`. The same definition on a fresh task used `0..6`. Thus this version does not reset `g_heartbeat` at each declaration; all variants used fresh processes. The option-to-internal-limit scaling is 1000 in the pinned Lean source.

| Baseline target phase | Start | End | Kernel heartbeats | Detailed-run wall time | Outcome |
| --- | ---: | ---: | ---: | ---: | --- |
| Declared-Type check | 0 | 1,052 | 1,052 | 4.179 ms | Complete |
| Value check and inferred-Type construction | 1,052 | 3,217,845 | 3,216,793 | 3,360.742 ms | Complete |
| Final inferred-Type / declared-Type DefEq | 3,217,845 | 200,000,001 | 196,782,156 | 357,383.650 ms | Kernel timeout prefix |
| Entire target declaration | 0 | 200,000,001 | 200,000,001 | 377,495.155 ms | Kernel timeout |

[MEASURED] The direct [phase ledger](dcchb/heartbeat-phase-ledger.tsv) also includes the completed 4x run and all family variants. The baseline's `12,024,329` recursive DefEq calls count a different operation and are never used as a heartbeat total. `maxSynthPendingDepth=3` and `maxRecDepth=512` are distinct limits; the exception was heartbeat exhaustion.

## B. Finite budget ladder

| Run | Option | Internal maximum | Target-entry counter | Target heartbeats | Recursive DefEq calls | Outcome |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| Baseline | 200,000 | 200,000,000 | 0 | 200,000,001 | 12,024,329 | Timeout prefix |
| 2x | 400,000 | 400,000,000 | 0 | 400,000,001 | 24,243,869 | Timeout prefix |
| 4x | 800,000 | 800,000,000 | 0 | 721,865,781 | 43,909,377 | Completed |
| 8x | 1,600,000 | 1,600,000,000 | - | - | - | Skipped after 4x completion |

[MEASURED] The [budget ledger](dcchb/heartbeat-budget-runs.tsv) gives wall times, peak RSS, exact outcomes and watchdog status. The completed 4x conversion used `718,647,936` heartbeats in the final DefEq, plus the same `3,217,845` before it. Its peak RSS was about 40 GB. A separate detailed completed replay reproduced the exact counter and recursive DefEq total. Wall times from low-overhead and detailed observer modes are not compared as causal effects.

## C. Comparison subtree accounting

[MEASURED] The [frame ledger](dcchb/heartbeat-frame-ledger.tsv) and [frame coverage](dcchb/heartbeat-frame-coverage.json) contain 721,865,781 observed frames, zero malformed rows, `sum(exclusive)=721,865,781`, and `sum(root inclusive)=721,865,781`. The independent `check_system` component totals are infer `92,034,547`, WHNF `585,723,969`, DefEq `44,107,265`; they sum to the same target total. Each atomic frame contains exactly one direct `check_system` checkpoint, so its **frame-exclusive** cost is one heartbeat. A useful subtree ranking therefore sums those exclusive checkpoints over disjoint descendant regions; it does not mistake an ancestor's inclusive cost for a disjoint contribution.

[MEASURED] The final DefEq root alone costs `718,647,936` heartbeats, with inferred/declared operand hashes `1400702302`/`2936456747`. The five rows below are pairwise disjoint intervals in that **completed** root; their region-exclusive totals sum to `667,294,166`, leaving `51,353,770` in all other final-DefEq work. The [cost-region ledger](dcchb/heartbeat-cost-regions.tsv) supplies frame IDs, call IDs, parent frames, hashes, intervals, atomic exclusives and recursive DefEq counts where captured.

| Rank | Comparison pair; run-local DefEq call | Region-exclusive Kernel heartbeats | Final-DefEq share | Recursive DefEq calls | Selected-run wall time |
| --- | --- | ---: | ---: | ---: | ---: |
| 1 | Later `CategoryStruct.comp` / `CategoryStruct.comp`; 27835600 | 263,071,705 | 36.61% | 16,073,312 | 584.945 s |
| 2 | Sibling `CategoryStruct.comp` / `CategoryStruct.comp`; 15290999 | 205,321,082 | 28.57% | 12,544,601 | 247.619 s |
| 3 | Earlier `Quiver.Hom` / `Quiver.Hom`; 1766479 | 102,657,939 | 14.28% | 6,271,926 | 63.081 s |
| 4 | Earlier `CategoryTheory.Quotient.lift._proof_1` pair; 9998477 | 64,162,225 | 8.93% | 3,920,086 | 39.053 s |
| 5 | Earlier numeric binder-6 pair; 8038405 | 32,081,215 | 4.46% | 1,960,072 | 19.338 s |
| Residual | All other final-DefEq work | 51,353,770 | 7.15% | - | - |

[MEASURED] The [subtree hierarchy](dcchb/heartbeat-subtree-hierarchy.tsv) places the two earlier/later binder-6 siblings under one `Functor.mk` field comparison: `218,155,978` and `481,226,499` heartbeats respectively. The later branch contains both `CategoryStruct.comp` leaders and a `12,833,712`-heartbeat residual. The earlier branch contains the old `Quot.lift` parent (`198,901,466`), inside which the three original candidate children sum to `198,901,379` with 87 heartbeat residual; the earlier binder-6 branch has a further `19,254,512` outside that parent. The enclosing `Functor.mk` field costs `715,427,451`; all final-DefEq work outside it costs `3,220,485`. The [region frame counts](dcchb/heartbeat-region-frame-counts.tsv) break the original three regions into recursive DefEq, WHNF and infer frames; each such frame contributes one exclusive heartbeat. The [frame groups](dcchb/heartbeat-frame-groups.tsv) aggregate all atomic frame exclusives by operation and expression heads.

[MEASURED] In the original 200M timeout prefix, those three old children cost `102,657,939`, `32,081,215`, and a **truncated** `33,154,703` heartbeats respectively. These prefix values are never used as completed-conversion shares. The completed 4x replay extends the Quotient proof region to `64,162,225`. The original three regions each have full paired operands, immediate parent operands and 12 local declarations in the archived selected captures. Their call/parent IDs and hashes are indexed in [selected-operands/INDEX.tsv](dcchb/selected-operands/INDEX.tsv). The late binder-6 pair and both `CategoryStruct.comp` pairs are indexed in [LATE-INDEX.tsv](dcchb/selected-operands/LATE-INDEX.tsv), with 9, 14 and 14 local declarations respectively. Published excerpts retain section offsets and full-capture checksums. The detailed trace and selected rendering add substantial wall overhead, so all cross-variant cost comparisons use direct heartbeat counters.

The bounded [root operand](dcchb/selected-operands/01-call-1-root_entry.txt.zst) and region excerpts are: [late binder 6](dcchb/selected-operands/02-call-14506855-targeted_entry.excerpt.txt), [late `CategoryStruct.comp` B](dcchb/selected-operands/03-call-15290999-targeted_entry.excerpt.txt), [late `CategoryStruct.comp` A](dcchb/selected-operands/04-call-27835600-targeted_entry.excerpt.txt), [earlier Quiver.Hom](dcchb/selected-operands/02-call-1766479-completed_large_child.excerpt.txt), [earlier binder 6](dcchb/selected-operands/03-call-8038405-completed_large_child.excerpt.txt), and [earlier Quotient proof](dcchb/selected-operands/04-call-9998477-completed_large_child.excerpt.txt). The indexes identify the full archived blocks for each excerpt.

## D. Proof-family isolation

[SOURCE] The five actual proof-replacement families are `_proof_1` (provider arguments 2,4), `_proof_2` (3,4), `_proof_3` (5,6,8), `_proof_6` (7), and `_proof_12` (9). [CONTROL] At the actual `abstractNestedProofs` visit, each selected family returns the already elaborated pre-pass proof application while its auxiliary declaration is still created. The stage captures record all 13 occurrences, the eight-binder telescope, the unchanged declared Type, provider arguments 0-9 and their expected domains, result Type and final root. Validation is in [control-validation.tsv](dcchb/control-validation.tsv) and [control-summary.tsv](dcchb/control-summary.tsv). Dependent-domain changes are classified explicitly, rather than treated as clean single-factor controls.

[CONTROL] The 12 first-pass variants use one fresh process each and an 800M internal maximum. The original baseline and all five align-only controls completed with nearly the full 721.9M-heartbeat workload; all aligned completed near 3.2M. The two directions show alternative sufficient triggers, not a uniquely necessary family:

| Family | Align only F: target heartbeats | Leave only F abstracted: target heartbeats | Control scope |
| --- | ---: | ---: | --- |
| `_proof_1` | 721,644,356 | 721,860,427 | Dependent-domain interaction |
| `_proof_2` | 721,865,758 | 3,262,339 | Dependent-domain interaction |
| `_proof_3` | 721,860,119 | 721,641,472 | Dependent-domain interaction |
| `_proof_6` | 721,865,889 | 3,289,426 | Dependent-domain interaction |
| `_proof_12` | 721,866,430 | 3,220,082 | Align-only clean; leave-only dependent interaction |

[CONTROL] All aligned costs `3,217,874` target heartbeats and only one heartbeat in the final DefEq; the baseline costs `721,865,781`, of which `718,647,936` is final DefEq. In the all-aligned control the inferred-Type hash equals the unchanged declared-Type hash `2936456747`. The individual controls have changed inferred-Type hashes while the declared-Type hash stays fixed. The restored baseline again costs exactly `721,865,781` with the original inferred/declared root hashes `1400702302`/`2936456747`.

[CONTROL] The interaction-motivated pairwise control aligns `_proof_1` and `_proof_3` together. It completes at `3,292,428` target heartbeats, `74,614` in final DefEq, a reduction of `718,573,353` target heartbeats from baseline. Its staged capture confirms the same 13 occurrences and eight binders, unchanged declared Type, and changed provider arguments limited to 2, 4, 5, 6 and 8. Several dependent domains and the provider result Type change, so this is a validated dependent-interaction control. It directly supports the joint alignment result, but cannot assign a context-independent percentage to either family.

[INFERENCE] `_proof_1` and `_proof_3` are alternative sufficient producer candidates in the all-aligned background: either alone retains more than 99.96% of the baseline target work. Neither is individually necessary in the baseline background, since aligning either alone leaves essentially the full cost. `_proof_2`, `_proof_6` and `_proof_12` alone do not retain the costly path in that background. The smallest supported producer set is therefore the `_proof_1` / `_proof_3` alternative group, under dependent provider-domain interactions; these results do not establish a clean, context-independent causal share for either family. The dominant cost *location* is the broader `Functor.mk` field comparison and its later `CategoryStruct.comp` descendants. No producer identity is inferred merely from those subtree names or their position under `tensorLeft`.

The [combined table](dcchb/heartbeat-combined.tsv) and [family-control ledger](dcchb/proof-family-controls.tsv) supply each variant's target and final-DefEq totals, three candidate-region contributions where the exact region hashes and observer scope were matched, other work where the region partition is complete, completion status, and root identity. Blank region cells mean unavailable, never zero. For timed-out rows, shares are only timeout-prefix shares. The low-overhead matrix uses a fresh Lean process, option `800000`, `LAKE_JOBS=16`, and an external one-hour watchdog per variant.

## Cost-analysis handoff

[DIRECT] Start with the completed-root `Functor.mk` field pair (DefEq call `197548`, hashes `3373465932`/`2485541132`, `715,427,451` heartbeats), then its later binder-6 child (call `14506855`, hashes `624744363`/`426730701`, `481,226,499`), then the two disjoint `CategoryStruct.comp` comparisons (calls `27835600` and `15290999`, hash pairs `450188818`/`368683228` and `3725675531`/`1202461263`, `263,071,705` and `205,321,082` heartbeats). A targeted archive capture supplies their full paired operands, immediate parent operands and local-context declarations, indexed in [LATE-INDEX.tsv](dcchb/selected-operands/LATE-INDEX.tsv). The older three candidate regions and their full operands remain indexed in [selected-operands](dcchb/selected-operands/INDEX.tsv). This handoff lists measured locations and provenance controls; it makes no claim about the internal reduction mechanism.

The full compressed frame stream, full selected expressions and local-context records, raw run captures, and staged control captures remain in the separate `dcc-hb-archive` and `dcc-hb` experiment directories. [CAPTURE-SHA256.tsv](dcchb/CAPTURE-SHA256.tsv) lists relative names, byte lengths and SHA-256 checksums for published and retained evidence. All published files are at most 5 MB. The [frame reducer](dcchb/reduce_frames.py), [selected-expression reducer](dcchb/reduce_selected.py), [excerpt reducer](dcchb/make_selected_excerpts.py), [cost partitioner](dcchb/make_cost_regions.py), [control validator](dcchb/reduce_controls.py), [run reducer](dcchb/reduce_results.py), [checkpoint collector](dcchb/combine_checkpoints.py), and [manifest generator](dcchb/make_manifest.py) document the reductions. No repository source was changed; the probe used a detached worktree and a copied instrumented Lean build. No work was committed or pushed.
