# Slow Derived Tensor: reduction versus structural comparison

## Identity and method

Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, and consumer `bdab171985a5e6c6e44fc3920386b89fc5627ca3` were pinned. A fresh consumer import build produced Tensor `.olean` files. Independent root verification returned `true`: M0 root 557 had 6,239,533 DefEq calls; literal Tensor root 558 had 1,734,062 calls and operand hashes 1235635793/1550037998. A prior attempt using stale imported objects failed the identity check and was excluded.

The six selected comparisons are original root-558 events, not independent child replays. C1/C2 are offline FVar-normalized templates; β/h/φ are ancestry origins. An observational Kernel observer recorded clocks and Kernel heartbeat deltas for each active operation. It paused the parent at nested calls, charged only the innermost active scope, and resumed the parent afterward. Every timing below is **same-root exclusive**. No nested inclusive total is added to another total. Heartbeat charges are operation-local; operations that do not call the heartbeat incrementer can have time but zero heartbeats.

The baseline and fine runs used the same private binary and fresh consumer objects. Baseline enabled only the selected whole-comparison timer; fine enabled per-operation scopes and counters. Both runs preserved the root result, 1,734,062 root calls, all selected 6,867-call subtrees, and 92,839 heartbeats per subtree. Differences in milliseconds include observer overhead and run noise; they are not treated as Kernel speed changes.

## Per-representative split

| event | cluster | origin | reduction_ms | structural_ms | reduction_pct | reduction_hb | structural_hb | reduction_calls | defeq_calls | max_defeq_depth | max_whnf_depth |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 608325 | C2 | beta | 33.36 | 33.403 | 49.97 | 72031 | 20808 | 150687 | 6867 | 36 | 21 |
| 615479 | C1 | beta | 33.327 | 34.058 | 49.46 | 72031 | 20808 | 150687 | 6867 | 36 | 21 |
| 895213 | C1 | phi | 36.398 | 35.016 | 50.97 | 72031 | 20808 | 150687 | 6867 | 36 | 21 |
| 902185 | C2 | phi | 36.392 | 34.195 | 51.56 | 72031 | 20808 | 150687 | 6867 | 36 | 21 |
| 1174938 | C1 | h | 35.002 | 34.941 | 50.04 | 72031 | 20808 | 150687 | 6867 | 36 | 21 |
| 1181910 | C2 | h | 35.379 | 35.144 | 50.17 | 72031 | 20808 | 150687 | 6867 | 36 | 21 |

All times in this table are same-root exclusive milliseconds from the fine run. `reduction_calls` sums entries to the seven listed reduction scopes and counts nested helper entries individually; `defeq_calls` is the recursive comparison count. DefEq depth is relative to the selected comparison. Full per-operation splits, including entry counts and zero-valued kinds, are in `sdtrs/per-representative-split.tsv`.

## Operation details

### 608325 (C2, beta)

| class | kind | exclusive_ms | exclusive_hb | entries |
| --- | --- | --- | --- | --- |
| reduction | whnf_core | 18.088541 | 72031 | 72031 |
| reduction | lazy_delta | 5.994039 | 0 | 27079 |
| reduction | projection | 4.307847 | 0 | 12943 |
| reduction | beta | 3.845523 | 0 | 10380 |
| reduction | zeta | 0.140154 | 0 | 234 |
| reduction | iota | 0.0 | 0 | 0 |
| reduction | literal_nat | 0.984051 | 0 | 28020 |
| structural | quick_structural | 4.764311 | 6867 | 17474 |
| structural | application_args | 4.109004 | 0 | 1519 |
| structural | binder_lambda | 0.894096 | 0 | 151 |
| structural | proof_irrelevance | 20.083912 | 13941 | 3204 |
| structural | cache | 3.55144 | 0 | 14064 |
| structural | eta_struct | 0.0 | 0 | 0 |

### 615479 (C1, beta)

| class | kind | exclusive_ms | exclusive_hb | entries |
| --- | --- | --- | --- | --- |
| reduction | whnf_core | 18.071015 | 72031 | 72031 |
| reduction | lazy_delta | 6.0204 | 0 | 27079 |
| reduction | projection | 4.316368 | 0 | 12943 |
| reduction | beta | 3.773375 | 0 | 10380 |
| reduction | zeta | 0.131868 | 0 | 234 |
| reduction | iota | 0.0 | 0 | 0 |
| reduction | literal_nat | 1.013687 | 0 | 28020 |
| structural | quick_structural | 4.799012 | 6867 | 17474 |
| structural | application_args | 4.094114 | 0 | 1519 |
| structural | binder_lambda | 0.896706 | 0 | 151 |
| structural | proof_irrelevance | 20.76349 | 13941 | 3204 |
| structural | cache | 3.504195 | 0 | 14064 |
| structural | eta_struct | 0.0 | 0 | 0 |

### 895213 (C1, phi)

| class | kind | exclusive_ms | exclusive_hb | entries |
| --- | --- | --- | --- | --- |
| reduction | whnf_core | 20.747681 | 72031 | 72031 |
| reduction | lazy_delta | 6.1013 | 0 | 27079 |
| reduction | projection | 4.633308 | 0 | 12943 |
| reduction | beta | 3.788298 | 0 | 10380 |
| reduction | zeta | 0.134689 | 0 | 234 |
| reduction | iota | 0.0 | 0 | 0 |
| reduction | literal_nat | 0.992424 | 0 | 28020 |
| structural | quick_structural | 4.781483 | 6867 | 17474 |
| structural | application_args | 4.092301 | 0 | 1519 |
| structural | binder_lambda | 0.889427 | 0 | 151 |
| structural | proof_irrelevance | 21.166609 | 13941 | 3204 |
| structural | cache | 4.086351 | 0 | 14064 |
| structural | eta_struct | 0.0 | 0 | 0 |

### 902185 (C2, phi)

| class | kind | exclusive_ms | exclusive_hb | entries |
| --- | --- | --- | --- | --- |
| reduction | whnf_core | 20.811987 | 72031 | 72031 |
| reduction | lazy_delta | 6.071566 | 0 | 27079 |
| reduction | projection | 4.634104 | 0 | 12943 |
| reduction | beta | 3.746402 | 0 | 10380 |
| reduction | zeta | 0.153689 | 0 | 234 |
| reduction | iota | 0.0 | 0 | 0 |
| reduction | literal_nat | 0.974614 | 0 | 28020 |
| structural | quick_structural | 4.832066 | 6867 | 17474 |
| structural | application_args | 4.05433 | 0 | 1519 |
| structural | binder_lambda | 0.863869 | 0 | 151 |
| structural | proof_irrelevance | 20.346843 | 13941 | 3204 |
| structural | cache | 4.09792 | 0 | 14064 |
| structural | eta_struct | 0.0 | 0 | 0 |

### 1174938 (C1, h)

| class | kind | exclusive_ms | exclusive_hb | entries |
| --- | --- | --- | --- | --- |
| reduction | whnf_core | 19.466194 | 72031 | 72031 |
| reduction | lazy_delta | 6.154109 | 0 | 27079 |
| reduction | projection | 4.452878 | 0 | 12943 |
| reduction | beta | 3.780409 | 0 | 10380 |
| reduction | zeta | 0.135743 | 0 | 234 |
| reduction | iota | 0.0 | 0 | 0 |
| reduction | literal_nat | 1.012259 | 0 | 28020 |
| structural | quick_structural | 4.804872 | 6867 | 17474 |
| structural | application_args | 4.047232 | 0 | 1519 |
| structural | binder_lambda | 1.604902 | 0 | 151 |
| structural | proof_irrelevance | 20.663765 | 13941 | 3204 |
| structural | cache | 3.820025 | 0 | 14064 |
| structural | eta_struct | 0.0 | 0 | 0 |

### 1181910 (C2, h)

| class | kind | exclusive_ms | exclusive_hb | entries |
| --- | --- | --- | --- | --- |
| reduction | whnf_core | 19.896179 | 72031 | 72031 |
| reduction | lazy_delta | 6.09578 | 0 | 27079 |
| reduction | projection | 4.455515 | 0 | 12943 |
| reduction | beta | 3.794556 | 0 | 10380 |
| reduction | zeta | 0.148054 | 0 | 234 |
| reduction | iota | 0.0 | 0 | 0 |
| reduction | literal_nat | 0.989251 | 0 | 28020 |
| structural | quick_structural | 4.75759 | 6867 | 17474 |
| structural | application_args | 4.089695 | 0 | 1519 |
| structural | binder_lambda | 0.943577 | 0 | 151 |
| structural | proof_irrelevance | 21.470826 | 13941 | 3204 |
| structural | cache | 3.882286 | 0 | 14064 |
| structural | eta_struct | 0.0 | 0 | 0 |

## Chains, overhead, and consistency

| event | cluster | origin | delta_steps | delta_unfolds | chains | max_chain | base_ms | fine_ms | fine_overhead_pct |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 608325 | C2 | beta | 7856 | 11781 | 4343 | 7 | 53.068 | 66.763 | 25.81 |
| 615479 | C1 | beta | 7856 | 11781 | 4343 | 7 | 53.69 | 67.384 | 25.51 |
| 895213 | C1 | phi | 7856 | 11781 | 4343 | 7 | 56.181 | 71.414 | 27.11 |
| 902185 | C2 | phi | 7856 | 11781 | 4343 | 7 | 55.301 | 70.587 | 27.64 |
| 1174938 | C1 | h | 7856 | 11781 | 4343 | 7 | 53.377 | 69.942 | 31.03 |
| 1181910 | C2 | h | 7856 | 11781 | 4343 | 7 | 54.243 | 70.523 | 30.01 |

Each event has the same chain histogram: 1,611 one-step, 2,569 two-to-three-step, and 163 four-to-seven-step chains; none exceed seven. The zero-step count is zero. The 7,856 lazy-delta step calls and 11,781 definition-unfold attempts per event represent numerous short reductions. `max_whnf_depth` records nested `whnf_core` calls and is 21, distinct from the lazy-delta chain length. Chain buckets are in `sdtrs/chain-lengths.tsv`.

The original frozen ledger independently reports the following same-root exclusive comparison/WHNF times (ms); these were captured under its earlier observer and are not added to the new split:

| event | same_root_ledger_comparison_ms | same_root_ledger_whnf_ms |
| --- | --- | --- |
| 608325 | 83.851983 | 22.360785 |
| 615479 | 83.781296 | 22.504324 |
| 895213 | 89.067545 | 24.725042 |
| 902185 | 89.485354 | 25.141131 |
| 1174938 | 82.427393 | 22.353454 |
| 1181910 | 82.251512 | 22.222175 |

The fine observer's extra scopes increase selected-event measured time relative to its baseline; exact overhead varies by run. Heartbeat totals and comparison counts are invariant, supporting observational behavior. The six representatives have identical operation counts, chain histograms, and heartbeat splits across both templates and all three origins. Reduction takes 49.46-51.56% of measured time, so neither side has a consistent time lead; reduction takes 72,031 of 92,839 heartbeats. Given the observer overhead, these measurements do not establish a decisive time-dominant side. The consistent finding is a near-even time split and a reduction-heavy heartbeat split.

## Structural follow-up

Each selected subtree exposes 6,867 comparisons, 3,513 distinct operand-hash pairs, 131 head-pair shapes, and 425 reduction-exposure records across 15 exposed-head labels. The event stream shows 3,721 argument children, 1,402 function-head children, 1,114 projection children, 151 dependent-body children, and 87 proposition-type children per event. Its exit branches include 4,633 application, 1,114 projection, 490 lazy-delta, 341 second-WHNF, and 87 proof-irrelevance outcomes. These are counts of overlapping call classifications, not additive time charges. Full head multiplicities are in `sdtrs/structural-multiplicity.tsv`.

The reduction side consists of many shallow delta chains, not a few deep chains. The structural side consists of repeated proof-irrelevance/type checks and application arguments over exposed expressions. The 131 head-pair shapes recur thousands of times even though each original Hom-group operand pair is unique. Both mechanisms warrant investigation because the measured time split is close and the heartbeat split points to reduction. These observations do not establish that changing the Kernel's cache or reduction order would improve performance.

## Capture and limits

Compressed run logs, the observational source, the frozen-data analysis script, and the fresh-build record are archived externally. `sdtrs/CAPTURE-SHA256.tsv` records their checksums. The fine split scopes deliberately report operation-local heartbeat deltas; most heartbeat increments occur in DefEq entry or `whnf_core`, so zero heartbeat cells do not mean zero CPU work. A scope's own timer bookkeeping is excluded from its charged interval where possible, but the instrumentation still changes wall time and allocation behavior. No Kernel decision was changed.
