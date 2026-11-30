# Round 14: Original consumer reduction and instance provenance

Evidence labels used throughout: **[O]** unchanged original consumer or its raw compiled declaration; **[H]** narrowly instrumented source-level replay of the original proof at `ensureHasType`; **[R]** direct child replay of extracted original operands; **[K]** instrumented Kernel replay; **[S]** source and compiled-declaration audit, including targeted instance-search traces; **[C]** type-correct counterfactual; **[I]** inference from the cited observations; **[U]** unresolved. All file references below are relative to this report; the reduced data are in [`sdtocr/`](sdtocr/README.md). [S]

## 11.1 Executive summary

- **Introduction:** The generic field type already contains `DerivedMonoidal` (D') and `toDerivedMonoidal`; the specialized target bridge auxiliary value contains D' and `MC-D'`. The unchanged consumer's raw expected and inferred types contain neither. D' first reaches the actual consumer comparison by unfolding the `IsLeftDerivedFunctor₂` proposition and its dependent functor arguments, then reducing the specialized `MC-D` bridge. [`ocr-paths.out`](sdtocr/ocr-paths.out), [`ocr-hook.out`](sdtocr/ocr-hook.out), [`ocr-kernel-first123.jsonl`](sdtocr/ocr-kernel-first123.jsonl). [S,H,K]
- **Actual conversion:** The focused source-level hook at `ensureHasType` sees D' and `toDerivedMonoidal` in the original proof's Meta DefEq trace. Its unchanged proof value is returned in 138 ms. The unchanged source separately compiles in 128.99 s, and the extracted original value passes Kernel checking. [`ocr-hook.out`](sdtocr/ocr-hook.out), [`ocr-source.err`](sdtocr/ocr-source.err), [`ocr-kernel-focus.out`](sdtocr/ocr-kernel-focus.out). [H,O,K]
- **K instance:** `MC-K-shortcut` is already present twice in each raw consumer type. A fresh source-site search in the specialized adapter/provider and in the consumer declaration selects that shortcut; the earlier imported generic bridge instead fixed the canonical instance. The abstract generic class field receives its local `[MonoidalCategory C]` parameter and does not perform a concrete K search. [`ocr-paths.out`](sdtocr/ocr-paths.out), [`ocr-trace-i.out`](sdtocr/ocr-trace-i.out), [`ocr-adapter-provider-trace.out`](sdtocr/ocr-adapter-provider-trace.out), [`ocr-bridge-trace.out`](sdtocr/ocr-bridge-trace.out). [O,S]
- **Side selection:** At the relevant original-root Kernel projection, checked and stored sides are reduced sequentially; both expose D'/`MC-D'`, and later both expose K canonical. There is no observed one-sided canonical-versus-shortcut lazy-delta contest. The first checked-only deltas are supporting instances, not the K monoidal pair. [`ocr-kernel-first123.jsonl`](sdtocr/ocr-kernel-first123.jsonl), [`ocr-kernel-focused-providers.jsonl`](sdtocr/ocr-kernel-focused-providers.jsonl). [K]
- **Scope:** The original root compares a proof's inferred and declared `IsLeftDerivedFunctor₂` types. The archived mixed `tensor_D K L = tensor_D' K L` equality inserts D and D' on opposite sides and is a different root; its Event 181-184 sequence is not attributed to this consumer. [O,S]

## 11.2 Exact operand inventory (Experiment A)

The unchanged pinned source compiles; the copied consumer source hash is `af6dd1f416a6c7a796384851bc40445e0aa0f6711461c68f4c20c2446e6b3a8a`. Fresh raw SHA-256 hashes of expected type, Kernel-inferred type, and value match the pinned round-13 snapshots; `Meta.inferType` and Kernel inference have identical raw hashes. All ten binder domains are structurally equal. [`SHA256-RAW.txt`](sdtocr/SHA256-RAW.txt), [`ocr-args.out`](sdtocr/ocr-args.out). [O,R]

The table gives the raw head on each side, inferred type head, and structural equality (`=`). All 42 operand expressions are preserved as `sdtocr/ocr-arg{0..20}-{expected,checked}.raw`; universe levels, first differing paths, independent Meta/Kernel results, and constant applications are indexed in [`ocr-args.out`](sdtocr/ocr-args.out). Every row is [R]. All 21 independent Meta and Kernel DefEq comparisons returned `true` in fresh comparison states. [R]

| Arg | Expected / checked head | Inferred type head | `=` | First difference |
|---:|---|---|:---:|---|
| 0 | K / K | `Sort` | no | K universe syntax |
| 1 | K / K | `Sort` | no | K universe syntax |
| 2 | D / D | `Sort` | yes | equal |
| 3 | D / D | `Sort` | yes | equal |
| 4 | D / D | `Sort` | yes | equal |
| 5 | `instCategoryHomotopyCategory` / same | `Category` | no | universe syntax |
| 6 | `instCategoryHomotopyCategory` / same | `Category` | no | universe syntax |
| 7 | `instCategoryDerivedCategory` / same | `Category` | no | universe syntax |
| 8 | `instCategoryDerivedCategory` / same | `Category` | no | universe syntax |
| 9 | `instCategoryDerivedCategory` / same | `Category` | no | universe syntax |
| 10 | `derivedTensor` / `curriedTensor D` | `Functor` | no | head constant |
| 11 | `Functor.obj` / same | `Functor` | no | universe syntax |
| 12 | `Qh` / `Qh` | `Functor` | no | universe syntax |
| 13 | `Qh` / `Qh` | `Functor` | no | universe syntax |
| 14 | `μNatTrans` / `μNatTrans` | `Quiver.Hom` | no | universe syntax |
| 15 | `quasiIso` / `quasiIso` | `MorphismProperty` | no | nested order instance |
| 16 | `quasiIso` / `quasiIso` | `MorphismProperty` | no | nested order instance |
| 17 | `IsLocalization` instance / same | `Functor.IsLocalization` | no | universe syntax |
| 18 | `IsLocalization` instance / same | `Functor.IsLocalization` | no | universe syntax |
| 19 | `toContainsIdentities` / same | `ContainsIdentities` | no | universe syntax |
| 20 | `toContainsIdentities` / same | `ContainsIdentities` | no | universe syntax |

Argument 0 is the earliest structural difference; its independent DefEq is immediate and does not unfold the tensor, derivedness abbreviation, µ transformation, target provider, D', or a monoidal projection. Arguments 15-16 additionally differ between `ConditionallyCompletePartialOrderSup.toPartialOrder` and `SemilatticeInf.toPartialOrder` under `quasiIso`. [`ocr-args.out`](sdtocr/ocr-args.out). [R]

Argument 10's expected expression is `derivedTensor` with ten local arguments; the checked expression is `curriedTensor D` with D, its category instance, and the complete `MC-D` provider. One manual unfolding of `derivedTensor` exposes `curriedTensor D` with that provider head, although universe and application details remain structurally different; this manual step establishes representation, not an original conversion event. [`ocr-arg10-expected.raw`](sdtocr/ocr-arg10-expected.raw), [`ocr-arg10-checked.raw`](sdtocr/ocr-arg10-checked.raw), [`ocr-arg10-expected-unfolded.raw`](sdtocr/ocr-arg10-expected-unfolded.raw). [R]

Argument 14 has `μNatTrans` on both sides, eight arguments each: K, K category, `MC-K-shortcut`, D, D category, `MC-D`, Qh, then respectively `Etale.laxMonoidal_Qh` and `DerivedCategory.laxMonoidalQh`. The corresponding pairs are DefEq, but universes and the last lax-monoidal proof are syntactically different. Both inferred types have `Quiver.Hom` head; one manual unfold of the expected µ yields `NatTrans.mk`, not structural identity with checked. Independent arg-14 DefEq is immediate, so its plausibility as a dependent-type entry point is not evidence that it causes D' exposure. [`ocr-arg14-expected.raw`](sdtocr/ocr-arg14-expected.raw), [`ocr-arg14-checked.raw`](sdtocr/ocr-arg14-checked.raw), [`ocr-args.out`](sdtocr/ocr-args.out). [R,I]

## 11.3 K-instance synthesis provenance (Experiment B)

The generic field `HasDerivedMonoidalCategory.curriedTensor_hasLeftDerivedFunctor₂` has ten binders: source C, target D, their two `Category` instances, `[MonoidalCategory C]` at binder 4, localization L, morphism property W, `[L.IsLocalization W]`, `[W.ContainsIdentities]`, and the `HasDerivedMonoidalCategory` self instance. Its compiled value is a projection from `self`; its monoidal argument is that local binder, not a global search result. Its proposition contains `Functor.comp` from `curriedTensor C` through the `toDerivedMonoidal L W` functor on D'. [`ocr-decls.out`](sdtocr/ocr-decls.out), [`ocr-decl-field-typeBody.raw`](sdtocr/ocr-decl-field-typeBody.raw). [S]

The imported generic bridge at `FromJoel/Algebra/Homology/DerivedCategory/Monoidal.lean:45-53` fixes a K tensor and uses `inferInstanceAs` for D'. Its fresh source trace records the K goal `MonoidalCategory (HomotopyCategory C (ComplexShape.up ℤ))`, candidate array `[canonical, local]`, attempted local failure followed by canonical success, and the canonical result Expr. The compiled bridge type contains canonical three times and shortcut zero times. This is a previously elaborated provider (case 3). [`ocr-bridge-trace.out`](sdtocr/ocr-bridge-trace.out), [`ocr-paths.out`](sdtocr/ocr-paths.out). [S]

The specialized target provider at `CategoryTheory/Monoidal/Instances/DerivedCategory.lean:35` and its adapter proof at line 39 are separate source sites. Their fresh K searches have candidate array `[canonical, shortcut, local]`, attempt local first and fail, then select `MC-K-shortcut` with an application to C. The provider compiled value carries one shortcut in a binder *domain*, which must not be mistaken for a concrete field-value argument. The consumer declaration at `SixFunctors/Etale/Derived/Tensor.lean:100-105` performs another fresh K search: its candidates include the semi-Cartesian conversion, canonical, shortcut, and local; local fails and shortcut is selected. Its separate `derivedTensor` elaboration synthesizes `MC-D` and records no concrete K search. [`ocr-adapter-provider-trace.out`](sdtocr/ocr-adapter-provider-trace.out), [`ocr-adapter-proof-trace.out`](sdtocr/ocr-adapter-proof-trace.out), [`ocr-trace-i.out`](sdtocr/ocr-trace-i.out), [`ocr-trace-d.out`](sdtocr/ocr-trace-d.out), [`ocr-paths.out`](sdtocr/ocr-paths.out). [S]

The adapter proof value is an `inferInstance` application of the imported generic bridge; `DerivedCategory.hasDerivedMonoidalCategory` is a ten-binder class provider whose compiled value is `sorryAx` in this pinned snapshot. Thus the compiled chain records an abstract field parameter, an earlier canonical generic bridge, later shortcut-bearing specialized declarations, and the consumer's shortcut search, but does not contain a direct proof-value application in which the consumer passes shortcut into that field. Shortcut unfolding later exposes canonical (case 4). These are distinct events, not one search. [`ocr-decls.out`](sdtocr/ocr-decls.out), [`ocr-paths.out`](sdtocr/ocr-paths.out), [`ocr-kernel-focused-providers.jsonl`](sdtocr/ocr-kernel-focused-providers.jsonl). [S,K]

## 11.4 DerivedMonoidal introduction and exposure (Experiment C)

Counts below are raw constant occurrences before reduction, not normalized dependencies; full first paths are in [`ocr-paths.out`](sdtocr/ocr-paths.out). [R,S]

| Expression | D' | `toD'` | `MC-D'` | `MC-D` | K shortcut | K canonical | µ |
|---|---:|---:|---:|---:|---:|---:|---:|
| Consumer expected type [O] | 0 | 0 | 0 | 1 | 2 | 0 | 1 |
| Consumer inferred type [O] | 0 | 0 | 0 | 2 | 2 | 0 | 1 |
| Consumer proof value [O] | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| Specialized provider value [S] | 0 | 0 | 0 | 0 | 1 | 0 | 0 |
| Target bridge auxiliary value [S] | 1 | 0 | 1 | 0 | 0 | 2 | 0 |
| Imported generic bridge type [S] | 0 | 0 | 0 | 0 | 0 | 3 | 1 |
| Generic field type [S] | 10 | 1 | 0 | 0 | 0 | 0 | 0 |

The generic field's first D' path is under its result proposition, and its `toD'` path is inside the source functor. The target bridge auxiliary's D' and `MC-D'` are in its compiled value, while the specialized provider's shortcut is in a binder domain. These are source/compiled-dependency introductions; neither inserts D' directly into the consumer's initial operands. [`ocr-paths.out`](sdtocr/ocr-paths.out). [S,O]

In the source hook's pre-conversion operands, D' and `toD'` are absent and K shortcut occurs twice per side; the first Meta delta display exposes `IsLeftDerivedFunctor₂`, followed by D' and `toD'`. The direct child replay confirms this order. A separate one-step audit shows `toDerivedMonoidal L W` reduces to its local L/Qh functor while its surrounding target remains D'; wrapper reduction alone does not convert D' to D. [`ocr-hook.out`](sdtocr/ocr-hook.out), [`ocr-ensure.out`](sdtocr/ocr-ensure.out), [`ocr-decls.out`](sdtocr/ocr-decls.out). [H,R,S]

## 11.5 Original conversion trace (Experiment D)

The source hook is scoped to the original declaration's proof and `ensureHasType` call. Its input is structurally unequal; the inferred side still has metavariables, and the hook returns the *same* proof Expr after a successful 138 ms call. Its focused Meta delta trace starts with `IsLeftDerivedFunctor₂`, then first displays D' and `toDerivedMonoidal` in the newly exposed dependent proposition. The direct extracted ten-binder `ensureHasType` replay returns the same proof in 132 ms; direct root DefEq is true in 132 ms. [`ocr-source-hook.lean`](sdtocr/ocr-source-hook.lean), [`ocr-hook.out`](sdtocr/ocr-hook.out), [`ocr-ensure.out`](sdtocr/ocr-ensure.out), [`ocr-root.out`](sdtocr/ocr-root.out). [H,R]

The unchanged consumer compilation is separate from that hook. Focused Kernel replay checks the original value in 3 ms, then an explicit DefEq of checked versus expected types succeeds in 144,373 ms. Kernel `check` and the explicit Kernel DefEq are distinct operations; the latter's long runtime must not be assigned to `check` or to source elaboration. [`ocr-source.err`](sdtocr/ocr-source.err), [`ocr-kernel-focus.out`](sdtocr/ocr-kernel-focus.out). [O,K]

The explicit Kernel DefEq root is event 511. Its parent chain is `511: forall` → `1: forall` → `2: IsLeftDerivedFunctor₂` after ten binders → `3: IsLeftDerivedFunctor` after abbreviation unfolding → `38: internal argument 6 Functor.obj` → `47: nested dependent Functor.obj` → `48: tensorObj projection WHNF` → `49: D'.bifunctor` → `52-56: generic field and D' comparison`. Event 103 exposes `toDerivedMonoidal` and Qh, and event 122 exposes canonical K under a nested `tensorObj` projection. The later shortcut-to-canonical exposure is recorded at event 6,238,761. [`ocr-kernel-first123.jsonl`](sdtocr/ocr-kernel-first123.jsonl), [`ocr-kernel-focused-providers.jsonl`](sdtocr/ocr-kernel-focused-providers.jsonl). [K]

The earliest measured D' exposure is in the Meta source hook, before the explicit Kernel replay. The source hook's Meta trace records before/after expressions and side but lacks stable recursive event IDs, parent IDs, complete inferred types, and caller projection for each nested delta; the Kernel JSON supplies these fields for its own phase. Consequently the exact Meta parent-child event chain is inferred from the direct child replay and Kernel chain, not observed with Kernel-style event IDs in the source hook. [`ocr-hook.out`](sdtocr/ocr-hook.out), [`ocr-kernel-first123.jsonl`](sdtocr/ocr-kernel-first123.jsonl). [H,K,U]

## 11.6 Asymmetric reduction explanation (Experiment E)

The consumer's raw expected and inferred types both start with K shortcut and `MC-D`, with no canonical K or D'. At Kernel events 48-56, a projection-reducing WHNF request on the nested `tensorObj` major premise exposes `MC-D`, the target bridge, and D' on the checked side and then the stored side. Event 122 likewise reaches canonical K on both sides under projection WHNF. This is sequential evaluation, not a single lazy-delta choice between canonical and shortcut. [`ocr-paths.out`](sdtocr/ocr-paths.out), [`ocr-kernel-first123.jsonl`](sdtocr/ocr-kernel-first123.jsonl). [O,K]

The first checked-only deltas are support instances `HasDerivedCategory.ofIsGrothendieckAbelian` and `ofHasKInjectiveResolutions` at event 104, Qh support at 107, and `instCategoryDerivedCategory` at 56,124. They occur inside nested WHNF; no matched stored-side candidate for the same constant is recorded at those decisions, so the trace does not justify a reducibility-hint contest explanation. The source `curriedTensor K` appears in the generic proposition; the target `curriedTensor D` uses `MC-D`; argument 14's µ expression is not the first expensive comparison. [`ocr-kernel-focused-providers.jsonl`](sdtocr/ocr-kernel-focused-providers.jsonl), [`ocr-g-controls.out`](sdtocr/ocr-g-controls.out). [K,R]

The round-12 diagnostic Event 181-184 is only a control showing that projection reduction can expose providers. Its mixed D/D' operands and event IDs are specific to that diagnostic equality; the original consumer has its own event-511 chain. [S,K]

## 11.7 Reducibility and causal controls (Experiments F and G)

**F, strict source intervention.** Changing only `abbrev IsLeftDerivedFunctor₂` to ordinary `def` makes the original source tree fail compilation: its existing instance return type ceases to be a class and later instance binders and proofs fail. Therefore a source-faithful ordinary-`def` consumer conversion and its runtime are **unknown**. [`ocr-leftderived-def.lean`](sdtocr/ocr-leftderived-def.lean), [`ocr-def-leftderived.out`](sdtocr/ocr-def-leftderived.out). [C,U]

**F, API-level comparison.** A separate regular definition with the identical body has hint `regular(7)` versus the original abbreviation hint. Reheading both extracted proposition bodies to that regular head preserves Kernel type checking and DefEq; Meta DefEq succeeds in 4 ms without a traced D'/uncurry delta, versus 132 ms for the original direct child root. This proves a congruence path for that API-level comparison, not for a rebuilt original consumer. The generic field still has a common regular `Functor.comp` source head, but the API comparison does not reach it. [`ocr-def-api.lean`](sdtocr/ocr-def-api.lean), [`ocr-def-api.out`](sdtocr/ocr-def-api.out), [`ocr-root.out`](sdtocr/ocr-root.out), [`ocr-decl-field-typeBody.raw`](sdtocr/ocr-decl-field-typeBody.raw). [C,R,S]

| F measurement | Original abbreviation [H,R,K] | Ordinary `def` source [C,U] | Regular API control [C] |
|---|---|---|---|
| Outer head / hint | same abbreviation / `abbrev` | same name / regular, source fails | same alternate regular head / `regular(7)` |
| First action, order | unfold to `IsLeftDerivedFunctor`, then internal arguments 6, 7, 9 | unavailable | same-head congruence; no traced internal unfolding |
| `derivedTensor`, D', K, `uncurry` | D' and K exposed under nested argument 6; isolated outer arg 10 is cheap | unavailable | none observed in Meta trace |
| Result / runtime | source hook true 138 ms; direct root true 132 ms; explicit Kernel DefEq true 144,373 ms | no valid replay | Meta true 4 ms; Kernel DefEq true |

**G1, source K alignment.** Replacing the checked µ argument's K instance with the exact expected shortcut application yields a Kernel-checked proposition, Meta DefEq true in 125 ms, and Kernel DefEq true. Both original arg-14 operands already had shortcut, so this removes only that local representation difference; D' still appears in the trace. It does not globally align every source-functor construction. [`ocr-g-controls.lean`](sdtocr/ocr-g-controls.lean), [`ocr-g-controls.out`](sdtocr/ocr-g-controls.out), [`ocr-gtrace.out`](sdtocr/ocr-gtrace.out). [C]

**G2, wrapper alignment.** Direct source replacement of `toDerivedMonoidal` by Qh fails elaboration because the required `Qh.IsLocalization` and `Qh.LaxMonoidal` instances are unavailable in that let context. At the generic-field API, replacing the exact wrapper application by local L passes Kernel type checking and both Meta/Kernel DefEq (2 ms), while the D' carrier remains. This does not establish a changed original-root path. [`ocr-wrapper-control.out`](sdtocr/ocr-wrapper-control.out), [`ocr-g2-before.raw`](sdtocr/ocr-g2-before.raw), [`ocr-g2-after.raw`](sdtocr/ocr-g2-after.raw), [`ocr-g2.out`](sdtocr/ocr-g2.out). [C,U]

**G3, target provider alignment.** Replacing only the checked outer `curriedTensor D` provider by the provider from the one-step-unfolded expected `derivedTensor` passes Kernel type checking and DefEq; Meta DefEq takes 73 ms. D' and the wrapper still unfold. This aligns the outer provider expression, not the internal bridge dependency; a one-factor source bridge with identical inner provider representation was not constructed. [`ocr-g-controls.out`](sdtocr/ocr-g-controls.out), [`ocr-gtrace.out`](sdtocr/ocr-gtrace.out). [C,U]

**G4, argument isolation.** Independent outer arguments 10 and 14 each take 0 ms, and outer argument 11 takes 2 ms. After `IsLeftDerivedFunctor₂` unfolds, internal `IsLeftDerivedFunctor` arguments 6, 7, and 9 independently take 72, 50, and 122 ms; 6 is the first expensive independent comparison and its trace reaches D'. These timings are separate-state measurements, not additive shares of the original root runtime. [`ocr-args.out`](sdtocr/ocr-args.out), [`ocr-g-controls.out`](sdtocr/ocr-g-controls.out), [`ocr-gtrace.out`](sdtocr/ocr-gtrace.out). [R]

## 11.8 Remaining unknowns and decision criteria

1. The exact source-level ordinary-`def` full-consumer path is unknown because the one-factor source change breaks existing typeclass declarations; the API congruence result does not prove that the original declaration would compile or take 4 ms. [C,U]
2. The source hook lacks per-recursion Meta event IDs, parent/caller, and full paired inferred types, so the exact Meta projection request that first materializes D' is bounded by the hook and child traces, not fully reconstructed at that phase. [H,R,U]
3. The complete source-site argument expression passed from the specialized provider through the `sorryAx` class provider into the generic field is not a compiled proof-value application in this snapshot. The observed generic field gets a local parameter; fresh shortcut searches are at the later specialized/consumer sites. [S,U]
4. A source-compiling one-factor replacement of the internal `MC-D` bridge provider was not obtained; G3 only aligns its outer expression. No claim is made that it removes D' from the compiled dependency. [C,U]

| Acceptance question | Outcome |
|---|---|
| 1. Source of K field argument | Generic field uses local binder; earlier bridge fixed canonical; specialized/consumer source searches select shortcut. No direct concrete field-value application from consumer is present. [S,U] |
| 2. Shortcut raw or later | Twice in each raw consumer type; canonical absent. [O] |
| 3. First D' demand | Internal `IsLeftDerivedFunctor` argument 6, nested `Functor.obj` and `tensorObj` projection; not independent outer 10/14. [R,K] |
| 4. Original conversion unfolds D' | Yes in focused source-level Meta hook; explicit Kernel DefEq also does. [H,K] |
| 5. Requesting comparison | Unfolded derivedness proposition, internal arg 6, nested `Functor.obj`, projection WHNF on `tensorObj` in Kernel; exact Meta nested caller remains unrecorded. [K,U] |
| 6. Why one side | Relevant D'/K providers are exposed on **both** sides sequentially; only supporting instances show checked-only deltas. [K] |
| 7. Ordinary `def` | API regular-head comparison avoids traced Meta internal reduction, but strict original consumer source fails to compile; full result unknown. [C,U] |
| 8. Diagnostic relation | Projection-driven provider exposure is reproduced with new original-root events; mixed D/D' operands and Event 181-184 are diagnostic-only. [K,S] |

## Reproducibility and limits

The run used pinned Lean 4.33.1 (READY4.2), Lean source revision `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, and Mathlib revision `0df444a360eaa60ab8c11cda51a86af692955474`; all compilation and tracing used disposable copies. No Kernel or typeclass-search semantics were changed. The original consumer archive has no Git metadata, so its source identity is established by the source SHA-256 and raw compiled-expression hashes, not a verified consumer commit. [`SHA256-RAW.txt`](sdtocr/SHA256-RAW.txt), [`ocr-source.err`](sdtocr/ocr-source.err). [O,S]

The focused Kernel trace is observational instrumentation. Its capped broad event sample records 14,378,617 recursive comparisons for the explicit root and preserves selected provider events; the complete raw logs and full >5 MB Expr dumps remain in disposable scratch, with their hashes in [`SHA256-RAW.txt`](sdtocr/SHA256-RAW.txt). The reduced bundle omits unselected trace events and cannot independently reconstruct every recursive call. [`ocr-kernel-first123.jsonl`](sdtocr/ocr-kernel-first123.jsonl), [`ocr-kernel-focused-providers.jsonl`](sdtocr/ocr-kernel-focused-providers.jsonl). [K,S]
