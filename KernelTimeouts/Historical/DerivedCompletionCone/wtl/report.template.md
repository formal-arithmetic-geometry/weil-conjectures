# DCC: whisker reduction in the `tensorLeft` comparison

## Scope and method

This is an observational DCC-only trace of the pinned consumer at revision `9ba4d01f55cd`. The ordinary replay used the production prefix options `backward.isDefEq.respectTransparency=false`, `maxSynthPendingDepth=3`, `warn.sorry=false`, and `maxHeartbeats=800000`, under `timeout 3600` and `LAKE_JOBS=1`. The selected root is 1843, with left/right hashes `1400702302/2936456747`; it completed with 43,909,377 comparison calls and result `true`. Only selected comparison calls and their complete expressions were captured. The full `Lean.Expr` records retain applications, projections, universe levels, and local variables. The compact renderings below have no depth cutoff, but omit universe annotations; the raw captures are authoritative.

The five questions are answered at the end. A comparison-parent edge identifies a route through the kernel; it does not by itself identify an occurrence-origin edge from a reduced subexpression into a later operand. Equal expression bytes at distinct events are kept as distinct events. Detailed reduction suffixes are capture-local: `WTL 1766459.1` has the same local before/after bytes as `FWTR 1766459.2`, while `WTL 1766459.2` is another delta with different full expressions. They are not merged.

## Comparison boundary

Call 35 is an argument-7 child of `Functor.comp` call 34 and compares the inferred and declared `tensorLeft` applications. Each complete term contains one exact `CategoryTheory.MonoidalCategory.tensorLeft` head and no exact `curriedTensor`, `Functor.mk`, `CategoryTheory.MonoidalCategoryStruct.whiskerLeft`, `CategoryTheory.MonoidalCategoryStruct.whiskerRight`, or `CategoryTheory.CategoryStruct.comp`. The two provider arguments are argument 2 of the respective applications. Both are headed by `DerivedCategory.monoidalCategoryOfMonoidalClosedBraidedCategory`; their complete expressions differ, including proof/provider arguments. The two full entry terms and both full provider terms are printed below, first as raw `Lean.Expr` and then as untruncated compact renderings.

<!-- BOUNDARY_EXPRESSIONS -->

The source abbreviation is `tensorLeft X := (curriedTensor C).obj X`. Its object functor's map is `fun g => X ◁ g`; separately, `curriedTensor.map f` has component `fun Y => f ▷ Y`. These are distinct object/map fields. At `WTL 35.1` and `35.5`, delta of `curriedTensor` exposes expressions containing three named `whiskerLeft` applications and one named `whiskerRight` application. The origin hook labels these reductions `side=single`, so they are not assigned to a particular provider side by guess. The call-35 reduction and subsequent call-36 `Functor.mk` exposure are indexed with complete before/after records in the capture ledger. The dynamic parent path below is the evidence for the selected comparison.

The complete expressions immediately after the two `curriedTensor` deltas, and the untruncated renderings after call-35 projection WHNF, are:

<!-- UNFOLD_EXPRESSIONS -->

## Selected comparison path

| Call | Parent | Observed object or field | Position and role |
| --- | ---: | --- | --- |
| 35 | 34 | `tensorLeft` pair | argument 7, entry terms `T` |
| 36 | 35 | outer `Functor.mk` | `curriedTensor.obj` projection-major exposure |
| 44 | 42 | `MonoidalCategoryStruct.tensorObj` | first monoidal field |
| 197548 | 197547 | nested `Functor.mk` | nested object functor exposed |
| 589656 | 197548 | nested `Functor.mk.map` | map-field body; full bilateral expression in the comparison capture |
| 589679 | 589656 | `CategoryStruct.comp` | composition in the map-field comparison |
| 1766345 | 1766333 | `NatTrans.app` | argument 5 of composition, exact bilateral hash match |
| 1766346 | 1766345 | `Functor.map` | selected right-factor continuation |
| 1766459 | 1766346 | `NatTrans.app` | contains the last named right-whisker delta `1766459.2` |
| 1766460 | 1766459 | `NatTrans.proj` | field projection |
| 1766461 | 1766460 | `Quot.lift` | first selected lift comparison |

The intervening parents `42, 45, 46, 47, 197547, 589680–589682, 1373785–1373786, 1766330–1766333` are listed with their parent IDs and child positions in the selected-route ledger. Each comparison above was captured on the operand that descends from call 35. The complete map-field body at 589656 and first lift pair at 1766461 are in the compressed comparison capture and indexed by SHA-256. Neither is identified as the definition of `curriedTensor.map` solely because it lies below `Functor.mk`.

## Composition operands

At call 589679, argument 5 is `factor.right = (F.map f₁).app X₂`, headed by `NatTrans.app`; argument 6 is `factor.left = (F.obj Y₁).map f₂`, headed by `Functor.map`. The pinned source definitions identify the first as a possible `curriedTensor.map` component and the second as the map of an object functor. The observed parent is the nested map-field comparison, so this composition can belong to the surrounding binary-functor or derived-functor map. The separate complete renderings for both comparison sides are [left-side operands](wtl/COMP-589679-LEFT.md) and [right-side operands](wtl/COMP-589679-RIGHT.md); their raw `Lean.Expr` blocks and inferred Types are in the checksummed composition capture and comparison index.

The selected `NatTrans.app` call 1766345 has the exact bilateral hashes of argument 5 and is a direct comparison descendant of 589679. No corresponding origin path carries argument 6 to the selected lift. Neither composition factor contains an exact named monoidal whisker at the boundary; occurrences of `Functor.whiskeringRight` elsewhere are different constants.

## Whisker occurrences and disappearance

The new per-occurrence ledger is `wtl/selected-origin-whiskers.jsonl` (58 event-phase rows across 20 events); `wtl/whisker-occurrences.jsonl` retains 28 event-phase rows from the earlier forward capture for the distinct `Functor.whiskerRight` occurrence and cross-checks. Each row records the complete parent stack, application and head paths, operation, field index, side, before/after and Type-block references, and whether a direct constant-removing reduction was observed. The full archives retain every listed expression. Rows are event-local; repeated paths or hashes do not establish cross-event identity.

| Constant and occurrence family | First/last named event | First directly observed disappearance | Immediate replacement | Comp/map/lift result edge |
| --- | --- | --- | --- | --- |
| `CategoryTheory.Functor.whiskerRight` | `FWTR 1766345.9`, `.10`, `.11`, `.16` | `FWTR .11`, delta at root; other contexts unresolved | applied lambda, complete local pair in archive | unresolved / unresolved / unresolved |
| `CategoryTheory.MonoidalCategoryStruct.whiskerRight` | first new context `WTL 35.1/AFTER`; last named `WTL 1766459.2/BEFORE` | `WTL 1766346.5`, `.12`, `1766459.1`, `.2`, each delta | applied lambda whose body projects `MonoidalCategoryStruct.2`; concrete field body unresolved | unresolved / unresolved / unresolved |
| `CategoryTheory.MonoidalCategoryStruct.whiskerLeft` | first new context `WTL 35.1/AFTER` (three applications); last `WTL 1766346.9/AFTER` (two); `FWTR 1766346.28/AFTER` is a separately indexed context | no constant-removing before/after event; later absence has no occurrence-origin edge | unresolved | unresolved / unresolved / unresolved |

The full raw and rendered expressions at the last named `WTL` event are [before](wtl/KEY-1766459.2-BEFORE.md) and [after](wtl/KEY-1766459.2-AFTER.md). The complete rendered expressions are repeated here so the local replacement is visible in this report:

<!-- LAST_WHISKER_RENDERINGS -->

`WTL 1766346.5` and `1766459.1` have identical complete local before/after bytes but different comparison parents; the same holds for `WTL 1766346.12` and `1766459.2`. The older `FWTR 1766459.3` follows the first local delta in that capture and does not retain its marked field-2 projection. It is not a continuation record for the new second delta. After `WTL 1766459.2`, the selected comparison-parent route continues to `NatTrans.proj` call 1766460, but no occurrence-origin edge carries this replacement there. The last new left-whisker context at `WTL 1766346.9/AFTER` retains two applications; the next captured local projection has no named left whisker, without an occurrence-specific replacement edge.

## Map, lift, and control

The first selected map-field comparison is 589656, an argument-5 child of nested `Functor.mk` 197548. The full bilateral map body is indexed in `wtl/comparison-block-index.jsonl`; the archive preserves the complete `Lean.Expr` tree and Types. The selected structural route continues through `Functor.map` 1766346, `NatTrans.app` 1766459, `NatTrans.proj` 1766460, and first `Quot.lift` 1766461. The complete six-argument lift comparison is in the same archive. This is a call-parent path from the composition's right factor, not an occurrence-origin path from a particular whisker replacement.

The ordinary replay and the bilateral regular-wrapper B2 control used the same pinned import and ordinary options. B2 changes only the `tensorLeft` head to a regular definition with the identical type and body. Validation reports both old argument lists, both provider arguments, and both unfolded bodies unchanged; the two new roots and their tensor/index terms pass kernel checks. In the traced B2 comparison, call 35 closes by `lazy_delta` after comparing its arguments, in 436 heartbeats; the root returns `true` after 190 calls. There is no descendant map-field, composition, named-whisker disappearance, or lift event on that control route. This route change is observational and gives no cost or divergence cause.

## Answers and outcome

1. The call-35 entry terms have no named whisker. Unfolding `curriedTensor` at `WTL 35.1` and `.5` exposes named left and right whiskers in the compared functor structure. The later selected right-factor comparison contains named `whiskerRight`; no left-factor origin edge is established for contextual `whiskerLeft`.
2. The last named monoidal right whisker disappears at `WTL 1766459.2` by delta. The three earlier new right-whisker deltas are recorded separately; no direct left-whisker disappearance is established.
3. Its immediate replacement is the complete applied lambda printed above, projecting `MonoidalCategoryStruct.2`. A later concrete map body is unresolved.
4. The replacement is not shown to become argument 5 or 6 of composition 589679. That composition is an ancestor of the local reduction, and its two operands have independent provenance.
5. The comparison-parent route enters map field 589656 and reaches lift 1766461. The particular whisker replacement has no proven origin edge to the next event, map operand, or lift operand.

**Outcome B (missing result edge).** The named whisker reduction is locally observed under the selected comparison, but its replacement-to-final-operand edge is missing. The comparison event is on the selected structural route; this classification does not claim that the local reduction itself is a sibling call, that its replacement was erased, or that the whisker caused the comparison, divergence, or cost.

> The `tensorLeft` comparison receives the two call-35 terms `T`. The last named whisker occurrence `E = WTL 1766459.2/BEFORE` is reduced by `R = delta(CategoryTheory.MonoidalCategoryStruct.whiskerRight)` to `T′ = WTL 1766459.2/AFTER`, the applied field-2 projection. The statement stops at `T′`.

Unresolved edges: `T′ →` call 1766460 or any lift operand as an occurrence-origin edge; `T′ →` either operand of composition 589679; contextual `WTL whiskerLeft 1766346.9/AFTER →` the next left-free projection and to factor.left; `FWTR Functor.whiskerRight .11 →` any later monoidal whisker occurrence; and each individual whisker replacement `→` a map-field or `Quot.lift` operand. Structural comparison-parent edges do not fill these gaps.

## Capture index

`wtl/comparison-block-index.jsonl`, `wtl/reduction-block-index.jsonl`, `wtl/origin-block-index.jsonl`, and `wtl/forward-block-index.jsonl` give capture-local event IDs, parent calls, child kind/index or application argument where available, full-expression block names, bytes, SHA-256 digests, reduction kind, declaration or field, and Types where captured. `wtl/selected-origin-whiskers.jsonl` and `wtl/whisker-occurrences.jsonl` give application paths and branch classification in their respective runs. `wtl/VALIDATION.tsv` records replay identity and capture completeness checks; `wtl/CAPTURE-SHA256.tsv` lists every compressed archive file. Full data is in `wtl-archive/`; published files are each below 5 MB. No source declaration was changed, and no commit or push was made.
