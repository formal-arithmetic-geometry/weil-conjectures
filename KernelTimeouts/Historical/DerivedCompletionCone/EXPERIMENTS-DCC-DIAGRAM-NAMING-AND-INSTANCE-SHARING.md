# DCC diagram naming and instance sharing

Pinned source `9ba4d01f55cd864882a84a5f566d52ef44c2d389`, Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`, Lean 4.33.1
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. Import:
`WeilConjectures.CategoryTheory.DerivedCategory.Complete.Defs`.
Options: `backward.isDefEq.respectTransparency=false`,
`maxSynthPendingDepth=3`, internal maximum 800,000,000. All primary long runs used
one fresh process, `LAKE_JOBS=16`, `timeout 3600`, and an 80 GB virtual-memory
guard. Values in the table below are Kernel checkpoint heartbeats, not recursive
DefEq calls or `IO.getNumHeartbeats`.

## Executive answer

[DIRECT] The real named cone presents **inline `Functor.comp` on the inferred
side and the production diagram `def` on the declared side**. The Kernel
unfolds the right side once and finds structurally equal `Functor.comp`
expressions. It closes that comparison at call 34, before `tensorLeft`.
The compiled diagram body fixes a complete concrete derived monoidal
application that equals the real cone's inferred application; it is distinct
from **both** applications in the old inline baseline at arguments 2--9.
Consequently the historical acceleration does not isolate naming from a
changed/fixed instance construction and expected-Type elaboration.

[CONTROL] The crossed operand experiment preserves the exact old mismatch as
explicit wrapper arguments. A matched ordinary `def` closes at same-head
argument comparison in 543 heartbeats; the matched `abbrev` unfolds both
bodies and repeats the expensive inline route. Aligning the complete concrete
instance also works without a name. These are sufficiency results for checked
operand pairs, not successful source-level real-cone declarations.

## Historical audit (A)

[SOURCE] The historical named-fix commit `fe5f5d78f1cbf7fcd24dd98bc2bbf72e0ffb243b`
introduced `DerivedCategory.derivedCompletionDiagram`, changed the cone's
declared index from `quotPowFunctor J I ⋙ tensorLeft K` to that diagram, and
restored the real cone term and adjacent API. It also removed a temporary
`HasFunctorialFlatResolution (ModuleCat R) := sorry` instance. Thus its source diff is not a
single-name substitution. At the pinned revision the diagram is
`noncomputable def ... := quotPowFunctor J I ⋙ tensorLeft K` and the real cone
uses `Cone (derivedCompletionDiagram J I K)` with the original eight outer
binders and a real value. Exact source syntax, full compiled Type/value and
dependent binder domains are in [declaration-audit](dccns/declaration-audit.txt.zst)
and [probe source](dccns/Audit.lean).

Historical recovery used the retained [case report](REPORT.md),
[anatomy](ANATOMY.md), [proof-type provenance](EXPERIMENTS-DCC-PROOF-TYPES-AND-FUNCTOR-MK-PROVENANCE.md),
[heartbeat attribution](EXPERIMENTS-DCC-HEARTBEAT-ATTRIBUTION.md),
and the archived [round-two B10 record](records/B10-round2.md) and
[probe](probes/round2/B-named.lean). The missing review attachment was
not treated as evidence.

[COMPILED] Production diagram: definition, universe `[u]`, Kernel hint
`regular:31`, Meta status `semireducible`. Its telescope has `{C}`, `[Category C]`,
`[EssentiallySmall C]`, `J`, `{R}`, `[CommRing R]`, `I`, `K`, in that order;
there is no `MonoidalCategory` binder. Its stored body has a fixed application
of `DerivedCategory.monoidalCategoryOfMonoidalClosedBraidedCategory` with ten
arguments. The upstream proof constants appearing in that body are
`quotPowFunctor._proof_1/2` and `quotPowCone._proof_1/3/12`; it has no own
`derivedCompletionDiagram._proof_*` occurrences. The cone is a regular
definition of height 32. The full generated-proof inventory and exact
Exprs are retained in the audit artifact.

[SOURCE] The archived fresh round-two B10 source is
`HistoricalR2.namedCone : Cone (DerivedCategory.derivedCompletionDiagram J I K) := sorry`.
Its 2.27 s record is a diagnostic compile of the **production ordinary `def`**,
not a completed real-body comparison. The separate historical matrix defines
`abbrevDiagram`, `defDiagram`, `reducibleDiagram`, and `sharedUnnamed` with
`:= sorry` consumers. Its exact source is re-audited in
[historical-matrix-audit](dccns/historical-matrix-audit.txt.zst) and
[historical probe](dccns/HistoricalMatrixAudit.lean).
The scratch `abbrevDiagram` has Kernel `.abbrev` and Meta reducible status;
its two `def` counterparts both have Kernel `regular:31`, with Meta
semireducible/reducible status respectively. The three regular-height-31
observations in the phase-skip source refer to different scratch definitions.
The original command line is not archived as a literal invocation; the
reconstruction from the retained source/records and options is labeled
`[RECONSTRUCTION]` in [invocations](dccns/invocations.md).

[DIRECT] Actual production cone final root hashes are `3973638939` /
`1942381577` (inferred/declared). The inferred index is inline `Functor.comp`;
the declared index is an eight-argument application of the diagram. All
hidden arguments and both complete indices appear in
[matrix validation](dccns/matrix-validation.txt.zst) and the
[selected production root](dccns/production-root.txt.zst). One substitution of the stored
body at those actual universe and term arguments is *structurally equal* to
the inferred inline index. The fixed ten-argument monoidal application equals
the inferred one at every argument. It differs from each old baseline
application at arguments 2--9; the relevant original `_proof_1` and
`_proof_3` replacements are therefore not two unequal actual arguments of
the production diagram application. [INFERENCE] The changed declared Type
and separately compiled body alter what value-side proof abstraction presents
to the final Kernel comparison. The precise pre-pass named value Expr was not
captured by the available stage hook; the post-pass value, final inferred
Type, declared Type, and body substitution were captured directly. The
missing pre-pass edge is recorded in the limits below and in the
[stage ledger](dccns/stage-abstraction-ledger.tsv).

## Controlled matrix and validation (B)

[CONTROL] The primary archived inline pair is the real-body overlay
`HistoricalR2.realInlineCone`, staged with `debug.skipKernelTC` **only to
extract its post-abstraction operands**. Its root hashes are
`1400702302` / `2936456747`; the genuine Kernel baseline is supplied by
the completed declaration check and by the direct replay. The successful
replay gate uses `Kernel.check` on each complete index and root, then genuine
`Kernel.isDefEq`, without casts, new instance synthesis, or `sorry`.
The staging declaration is not counted as a successful final gate.

The explicit wrapper has the same body and telescope in all named cells:
`{E}, sourceCat, cat, m : @MonoidalCategory E cat,
q : @Functor _ sourceCat E cat, K : E`, followed by explicit
`@Functor.comp ... q (@tensorLeft E cat m K)`. `m` is each side's exact
recorded complete application. The extra `E`, source/target category and
`q` parameters are a **coupled dependent-context generalization**: a
category-plus-instance-only wrapper failed to type-check because
`quotPowFunctor` fixes its target category. Both sides still have the
original eight outer cone binders. Alignment transports the declared
complete application through verified outer-binder substitution and changes
only the inferred side's `tensorLeft` instance slot. No abstract shared
instance binder is added to these eight cells.

[COMPILED] Generic wrapper hints are `.abbrev`, `regular:2`, and `regular:2`
for `abbrev`, ordinary `def`, and `@[reducible] def`. Their compiled Types
and bodies match under the names; Meta status is reducible,
semireducible, and reducible. The [hint index](dccns/diagram-hints.tsv)
keeps these distinct from the historical declarations. [CONTROL] All nine cells, including the
one-sided control, passed four Kernel type checks (two indices, two roots).
For every named side, **one** `instantiateLambda` substitution reconstructs
the corresponding original inline index structurally. Complete roots,
indices, instance pairs, hidden arguments, hashes and check results are in
[matrix validation](dccns/matrix-validation.txt.zst), indexed by
[cell checks](dccns/matrix-validation.tsv),
[one-step expansion](dccns/one-step-wrapper-expansion.tsv), and
[instance arguments](dccns/instance-pairs.tsv). The original pair's
replay reproduces the actual slow route and costs two more heartbeats than
the completed declaration's final comparison.
Selected complete timed operands are
[inline](dccns/inline-root.txt.zst),
[matched abbreviation](dccns/abbrev-root.txt.zst), and
[one-sided definition](dccns/one-sided-root.txt.zst); their paired path
records are indexed in the comparison-path table below.

[SOURCE] The separate shared-local-instance diagnostics add a ninth outer
`[MonoidalCategory D]` binder, and their consumers are `:= sorry`.
`sharedUnnamed` is inline; `namedExplicit` uses the production diagram,
whose body does not take that local binder as its monoidal argument.
The archived B01 diagnostic compiled in 2.35 s. This changes the telescope
and removes the concrete construction from the local obligation; it is not
the concrete-alignment cell above and gives no real-body final-DefEq total.
An attempted real-body pair with an actual local-instance-parameterized
diagram was rejected during elaboration: `(ρ_ K).inv` has type
`K ⟶ K ⊗ 𝟙_ D` but `mapCone(...).pt` is expected under the new local
structure. Both inline and named definitions hit that same dependent
point-type mismatch. This is the exact missing Tier-1 edge; no cast or
alternate proof term was inserted. The rejected source and diagnostic are
[shared-local attempt](dccns/SharedLocal.lean) and
[its result](dccns/shared-local-error.txt).

## Kernel decisions and paths (C, D)

[SOURCE] The pinned `quick_is_def_eq` checks structural identity or a
positive cache **before** lazy delta. At equal hints,
`lazy_delta_reduction_step` attempts same-constant argument comparison only
for regular definitions; if it succeeds, it returns `DefEqual` without body
unfolding. Equal-hint abbreviations instead unfold both bodies. The delta
observer records the actual branch and before/after heads; the selected
path records include parent, argument index, context hash and Expr hashes.
See [decisions](dccns/lazy-delta-decisions.tsv),
[paths](dccns/comparison-paths.tsv),
[selected inclusive regions](dccns/selected-regions.tsv), and
[observer source](dccns/TypeChecker.observer.cpp).

[DIRECT] Production call 34 compares `Functor.comp` against
`derivedCompletionDiagram` (`regular:1` versus `regular:31`); `right_delta`
produces two **structurally identical** `Functor.comp` expressions
(`postStructural=true`), and `quick_equal` returns through its identity
branch. There
is no child under call 34 in the selected path scope. The matched `abbrev`
cell at call 34 uses `both_delta`, continues into `Functor.comp`, then
`tensorLeft`, the outer D-to-D `Functor.mk`, and the nested uncurried
`Functor.mk` with its `map` and `map_comp` fields. The matched ordinary
and reducible definitions compare arguments, directly enter the complete
monoidal provider application at argument 3, and return equal. Their
`tensorLeft`/outer/nested functor comparisons are not reached.
Aligned inline and `abbrev` enter the outer functor but finish before the
nested uncurried functor. These statements use the bounded trace's verified
ancestor coverage, not the mere absence of an arbitrary event.

| Variant / evidence tier | Actual Cone index heads | Actual instance relation | Wrapper hint / delta decision | Direct provider comparison | Outer tensor functor | Nested uncurried `Functor.mk` | `map` HB | `map_comp` HB | Final DefEq HB | Result |
|---|---|---|---|---|---|---|---:|---:|---:|---|
| Real named cone [DIRECT] | comp / production diagram | fixed body = inferred; old pair changed | regular:31 / right delta, quick equal | no | no | no | -- | -- | 118 | target complete |
| Inline/mismatched [CONTROL] | comp / comp | exact old pair | inline | no direct entry | yes | yes | 218,155,978 | 481,226,499 | 718,647,938 | true |
| Inline/aligned [CONTROL] | comp / comp | same concrete M | inline | no direct entry | yes | no | -- | -- | 3,358 | true |
| Abbrev/mismatched [CONTROL] | abbrev / abbrev | exact old pair | abbrev / both delta | no direct entry | yes | yes | 218,155,978 | 481,226,499 | 718,647,946 | true |
| Abbrev/aligned [CONTROL] | abbrev / abbrev | same concrete M | abbrev / both delta | no direct entry | yes | no | -- | -- | 3,366 | true |
| Def/mismatched [CONTROL] | def / def | exact old pair | regular:2 / args equal | yes | no | no | -- | -- | 543 | true |
| Def/aligned [CONTROL] | def / def | same concrete M | regular:2 / args equal | yes | no | no | -- | -- | 120 | true |
| Reducible/mismatched [CONTROL] | reducible def / same | exact old pair | regular:2 / args equal | yes | no | no | -- | -- | 543 | true |
| Reducible/aligned [CONTROL] | reducible def / same | same concrete M | regular:2 / args equal | yes | no | no | -- | -- | 120 | true |
| One-sided explicit def/mismatched [CONTROL] | comp / def | exact old pair | regular:2 / right delta, continue | no direct entry | yes | yes | 218,155,978 | 481,226,499 | 718,647,942 | true |

`--` means not reached with selected-path coverage; it is not a zero
heartbeat measurement. `map` and `map_comp` are disjoint child regions of
the nested functor; the ancestor's inclusive cost is not added to them.
The baseline nested `Functor.mk` consumes 715,427,451 inclusive heartbeats;
its `map` and `map_comp` cost 218,155,978 and 481,226,499. The latter
reaches `Functor.uncurry._proof_3` and two large `CategoryStruct.comp`
descendants. The new study stops at the comparison decision that enters or
avoids that work.

## Measurements and interpretation

[MEASURED] The real named target completed at 2,606 total declaration
heartbeats: Type 353, value 2,135, final DefEq 118, 34 recursive DefEq
calls. Its target task entered at counter 0 with maximum 800,000,000;
the confirmation target checkpoint interval was about 31 ms. The entire
original source file completed successfully in 9.12 s wall time with
2,412,132 kB peak RSS. These process resources are not target-only
measurements. The earlier direct observer run was stopped after target
exit; its target totals matched. The [declaration phase ledger](dccns/declaration-phases.tsv)
contains the named target's exact start/end counters and task identity.
The completed inline baseline declaration from the prior
study used 721,865,781 total and 718,647,936 final heartbeats under the
same maximum. [CONTROL] The direct inline replay used 718,647,938,
43,909,377 recursive DefEq calls, 11:20.21 wall, and 39,895,452 kB
peak RSS; the same nested route verifies comparability. Per-cell entry
counters, task identities, final calls, wall and RSS appear in
[heartbeat summary](dccns/heartbeat-summary.tsv).
The first inline and abbreviation route-validation replays entered with
runtime maximum zero; both completed under 800 million. They were rerun
with an observed 800-million maximum, and only those finite-budget totals
are used in the matrix and conditional calculations.

At fixed mismatch, an ordinary-def name saves 718,647,395 replay
heartbeats relative to inline; the abbreviation saves none (eight more).
At fixed aligned concrete M, the ordinary-def name saves 3,238; the
abbreviation costs eight more. Concrete alignment saves 718,644,580
heartbeats in either inline or abbreviation form, and 423 under a regular
definition. The factorial interaction for the ordinary-def 2 x 2 is
718,644,157 heartbeats, interpreted only within this matched Tier-2
telescope. These conditional effects must not be added or transferred to
the historical B10 diagnostic or the actual named declaration.

This matches the §7 interpretation rows for slow matched `abbrev`, cheap
matched ordinary `def`, cheap inline/aligned, and a route that can persist
with cheap fields. The production cone additionally illustrates a
one-sided name whose body exposure already aligns. Its successful route
is fully explained by right delta followed by quick equality; this does
not establish that a name alone would have accelerated the original
inferred/declared instance pair.

## Limits and cost handoff

[UNKNOWN] The named cone's complete **pre**-`abstractNestedProofs` value
Expr and event ledger were not captured. The imported predefinition
module was not rebuilt into the instrumented binary, so its source-level
stage hook emitted no event. The post-pass final value/Type and exact
one-step body exposure establish the successful final comparison, but
cannot reconstruct every earlier named elaboration step. The archived
inline stage ledger is [prior provenance follow-up](EXPERIMENTS-DCC-PROVENANCE-FOLLOWUP.md)
and is not silently attributed to the named cone.

[UNKNOWN] The original B10 timing is a `sorry` diagnostic and cannot supply
a real-body final-DefEq path or isolate the claimed old `abbrev` timing.
The exact original round-two shell command was not retained; the report
uses source and timing files plus an explicitly reconstructed invocation.
The shared-local-instance historical controls are likewise diagnostics,
not clean eight-binder crossed operands. The direct real-body
shared-local attempt fails at the dependent `mapCone` point type as shown
above. A full Tier-1 source variant whose actual inferred side retains
an explicit parameterized name under the real cone body has not been
established; the successful Tier-2 gates support only the checked
operand-pair conclusions.

Full unabridged captures remain in the private archive; published
artifacts are bounded, each below 5 MB. Their checksums and archive
counterparts are indexed in [CAPTURE-SHA256.tsv](dccns/CAPTURE-SHA256.tsv).
Exact new sources are [Replay.lean](dccns/Replay.lean),
[run-cell.sh](dccns/run-cell.sh),
[run-production.sh](dccns/run-production.sh), [reducer](dccns/reduce.py),
[type-checker observer](dccns/TypeChecker.observer.cpp),
[declaration observer](dccns/Environment.observer.cpp),
[elaboration observer](dccns/ElabEnvironment.observer.cpp), and
[stage hook](dccns/PreDefinition.observer.lean).
The handoff for any later internal cost study is call 34: regular
same-head argument success prevents the old descent; equal-hint
abbreviation unfolding preserves it; the actual production right delta
exposes expressions already structurally equal.
