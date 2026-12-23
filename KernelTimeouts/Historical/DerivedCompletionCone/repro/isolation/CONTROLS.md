# Controls and costs for the ZeroDiagram layer isolation

> **Later addition.** The alignment and fixed-operand head tests listed here as missing were done afterwards. Results are in [ISOLATION.md](ISOLATION.md), scripts in [alignment](alignment/).

The published Graph sources match the plan's SHA-256 values (`cc7f80d8...` and
`ba521ed1...`). All accepted variants use `import Init`, stock Lean 4.33.1,
`LEAN_NUM_THREADS=1`, default options, and no `sorry` or custom axioms.
`canonicalSections` reports only `[propext, Quot.sound]`. Stock H below is the
median of three fresh conversion probes, each preceded by a throwaway comparison.
Observer counts and units come from a separate instrumented kernel. Source hashes,
aligned H, times and observer roots are in [runs.tsv](controls/runs.tsv); every
passing source is in [sources](controls/sources/).

## Decision controls

| Variant | n=1 stock H abbrev / def | n=16 stock H abbrev / def | Costly group pairs at n=16 | Finding |
| --- | ---: | ---: | ---: | --- |
| Graph reference | 32,212 / 786 | 506,065 / 5,811 | 16 | Baseline. |
| `Sections` regular | 84 / 84 | 84 / 84 | 0 | Outer head closes before components. |
| One `Section`, no product | 31,348 / 79 | - | 1 at n=1 | Recursion is unnecessary for one expensive comparison. |
| `present` abbreviation | 32,395 / 786 | 508,448 / 5,811 | 16 | Its regular hint is unnecessary. |
| Fixed forward / reverse through `present` | 32,208 / 782 | 506,031 / 5,777 | 16 | A neutral order argument is unnecessary. |
| Direct forward projection | 1,035 / 786 | 9,722 / 5,811 | 0 | Projection avoids the whole-family comparison. |
| Direct reverse projection | 1,033 / 786 | 9,690 / 5,811 | 0 | Same result for the other family. |
| Select already projected functions | 1,384 / 786 | 14,875 / 5,811 | 0 | Passing functions avoids the record comparison. |
| Forward-only `DiagramFamily.objects` | 29,491 / 766 | 462,855 / 5,731 | 16 | One regular whole-family argument suffices. |

The published `Fin 16` function control costs 32,113 / 91 stock HB and reaches
one costly pair. It is a symbolic-index control, not a replacement for the
product's 16 concrete component requests. The n=1 Graph declaration trace
visits `reverseFamily` first. At the actual `middleObjects` call (path-log
call 15, `Section` path argument index 2), both source runs have operand hashes
`1932699847 / 3622642104`. With regular hints the lazy-delta action is
`argument_compare: equal`; with abbreviation hints it is `both_delta`, exposing
`Objects.mk` and then `DiagramFamily.middle`. At the `present` application the
regular-head argument comparison visits `reverseFamily` at path argument index 4.
The fixed-order variants specialize the `Sections` call; the exact
working order term at the first selector reduction has not been captured.
The fixed-operand helper-head replay also awaits the two captured applications.

## Arrow and algebra controls

| Variant | n=1 stock H abbrev / def | n=16 stock H abbrev / def | Costly pairs at n=16 | Result |
| --- | ---: | ---: | ---: | --- |
| Remove only `TwoStep.zero_composite` | 31,750 / 786 | 498,718 / 5,811 | 16 | First arrow data still requests zero. |
| Explicit `Eq.refl (ZM.zero K.A)` certificate | 31,892 / 786 | 500,975 / 5,811 | 16 | Certificate representation does not remove that request. |
| Regular zero-coordinate helper | 5,254 / 786 | 75,648 / 5,811 | 0 | First-arrow costly pair is suppressed; residual work remains. |
| Abbreviation zero helper | 32,256 / 786 | 506,769 / 5,811 | 16 | Abbreviation restores it. |
| Regular helper, no certificate | 4,791 / 786 | 68,285 / 5,811 | 0 | Both first-arrow and certificate route are cheap. |
| Regular helper, explicit zero certificate | 33,750 / 786 | 530,571 / 5,811 | 16 | The costly pair reappears under the certificate proof. |
| `pair` abbreviation | 8,739 / 786 | 131,301 / 5,811 | 0 | Its regular head controls first-arrow descent. |
| Named regular `pointwise` | 5,579 / 786 | 80,593 / 5,811 | 0 | Group pair remains, but closes before constructor fields. |
| Named abbreviation `pointwise` | 32,242 / 786 | 506,515 / 5,811 | 16 | Expensive constructor comparison returns. |
| Four `G` laws, rich maps unchanged | 23,074 / 786 | 359,938 / 5,811 | 16 | Law count changes cost, not the route. |
| Four laws, named regular or abbrev `MapAdd` | 23,074 / 786 | 359,938 / 5,811 | 16 | Naming this closure proposition alone has no measured effect. |

The first Graph trace follows `TwoStep.mk -> pair -> ZM.zero`: `pair` is at
path argument index 4 of `TwoStep.mk` (`first`), and in the reverse family zero
is at path index 3 of `pair` (its first explicit arrow argument). Full-spine
indices still need operand capture. In the regular-helper plus explicit-certificate
trace, the new costly path is `TwoStep.mk -> forwardFamily._proof_4 -> Eq ->
ZM.zero -> RawPA.homGroup` (12,079 observer units). Its witness has the source
type `ZM.zero K.A = ZM.zero K.A`, while `TwoStep.zero_composite` expects
`compose first second = ZM.zero K.A`; stock compilation checks their conversion.
The applied abstracted-proof type and its exact occurrence remain for operand
capture. Removing the certificate alone is therefore a checked negative control.

## One algebra comparison

The first live `RawPA.homGroup` comparison costs **12,104 observer units**.
Its `G.mk` child costs 12,074. Disjoint immediate children of `G.mk` account
for 10,816 units in eight law statements (89.6%), 1,245 in the carrier/data
children (10.3%), and 12 in setup; its own exclusive cost is 1. These are
observer units, not stock HB. The eight law child costs in source order are
680, 655, 1,976, 1,185, 2,004, 778, 771, and 2,767.

The last law, `interchange`, compares the inferred equality proposition for
its proof: its 2,767-unit proof child contains a 2,746-unit `Eq` comparison.
The two sides of that equality each expose `Hom.mk` (1,416 and 1,316 units).
Their `map_add` proof-field children cost 587 units each, or 1,174 / 2,767
(42.4%) of this law region. The source type of each `map_add` field is the
pointwise-additivity equation for a sum of maps; `SH.interchange` proves it.
The frame trace shows proof-type inference and equality-proposition comparison,
with no deep proof-body reduction in those children. The exact projection
metadata and full proposition operands are still needed to certify each
internal occurrence path; the field assignment here follows constructor order.
See [costs.tsv](controls/costs.tsv) for the nested regions and disjoint costs.

## Slope and repeated targets

| Layout | Published D(16) / D(321) stock HB | Incremental stock gap per target | Observer root at n=16 | Observer algebra at n=16 |
| --- | ---: | ---: | ---: | ---: |
| Graph, distinct targets | 500,254 / 10,032,902 | 31,254.6 | 224,750 | 193,379 (16 pairs) |
| Forward-only, distinct | 457,124 / 9,167,813 | 28,559.6 | 209,902 | 193,379 (16 pairs) |
| Graph, shared target | 109,931 / 1,731,048 | 5,315.1 | 44,420 | 12,104 (1 pair) |
| Published broad four-law variant | 231,574 / 4,643,151 | 14,464.2 | - | - |

The broad four-law row changes more than `G` law count, so its slope is not
used as the clean law-count intervention above.

For the matched n=1 to n=16 observer traces, each additional distinct Graph
component adds 12,085 algebra, 1,421 diagram outside zero, 251 zero outside
algebra, and 282 outer units: 14,039 total. Forward adds the same 12,085
algebra plus 704 diagram, 120 zero, and 202 outer: 13,111 total. The extra
Graph branch and selector work account for the non-algebra difference in this
observer contrast. In the shared layout, each additional component adds **zero**
algebra units and 1,449 diagram, 296 zero, and 270 outer units: 2,015 total.
Thus the remaining roughly 5,315 stock HB per shared component corresponds
mainly to diagram comparison (72% of the separate observer increment), with
direct zero-map/projection work and outer dependent work still present. The
observer and stock scales are intentionally not combined.

Elapsed conversion time per stock heartbeat also changes with size. From the
published 16- and 321-target medians it rises from about 80 to 103 ns for
Graph, 79 to 101 ns for Forward, and 86 to 94 ns for shared targets. Thus a
constant time-per-HB extrapolation would overstate timing precision even where
the HB slope is stable.

Before measuring the reserved 16-component layout `Y (i / 4)`, the recorded
[prediction](controls/PREDICTION.md) was four costly pairs and a 187,996-HB
gap, conditional on reductions sharing receiver keys. **Result:** 16 costly
pairs, 16 distinct group operand-hash pairs, 32 zero requests, and stock H
524,420 / 5,909, a gap of 518,511 HB. The gap prediction misses by 330,515
HB. Repeated mathematical values did not create repeated kernel operands in
this layout; the exact unreduced receiver term and cache lookup remain to be
captured. The earlier numeral-resizing harness result for this layout was
discarded; this result uses a fixed-size runner.

## Missing observations and reproduction

The first unequal `ZM.zero` application and first costly algebra pair have
frame hashes but no complete operands/local context in this control trace.
Consequently receiver/source/target occurrence partitions, sham rebuilds,
selective alignment replays, and the claim that endpoint difference alone
sustains the cost are **unresolved**. A fixed-operand helper-head replay needs
the same capture. These are the smallest missing observations; source-level
contrasts do not license an argument-level conclusion. No new large trace was
run. The shared-target cache kind is also unresolved here.

From this directory, the published sources can be checked with
`LEAN_NUM_THREADS=1 lean controls/sources/base_Abbrev.lean`. To rerun the
conversion ledger, copy `controls/sources/*.lean` into `work/variants/`, then
run `python3 controls/measure.py work .. base sections_def` and
`python3 controls/measure_fixed.py work .. shared mixed`; the latter preserves
the numeral inside the target expression. `python3 controls/observe.py work
Mbase_Abbrev16` captures the declaration frames in `work/`. The raw traces
remain outside publication. Their SHA-256 values include:

| Work trace | SHA-256 |
| --- | --- |
| `base1.zst` | `76fb0a9a42164016a24b99deae6ec84fb993477d47679ac3738176eac5c8ec01` |
| `Mbase_Abbrev16.zst` | `df22fef82e1a310db9c1a0f68f1969070cee4cbfa7efd6b40cd763dcbeaa3c02` |
| `Mfixed_shared_Abbrev16.zst` | `8e7a09987bb3cab7041dbe4b523f4d3f6be2bf2985703a0aa2136b8c4cad377f` |
| `Mfixed_mixed_Abbrev16.zst` | `ea2d5f2ffe4c5fc50d1a8a91cb3892ec2e89f2e7c937a9744bcaed195926363f` |
| `Mforward_Abbrev16.zst` | `fa606300044d2a9de9a4cceefae089ccb11a5d858a2c1aeec463242074f0a787` |
| `Mzero_helper_explicit_certificate_Abbrev1.zst` | `69c3144452e77e63a775bbca51d85283a9b2070b5dec8291ecd6bfb2b98c0c8e` |
| `base1-path.zst` | `ab190f72bad960ea146dee677d5e703653fc6ffd18ae92134ebfe078b1e51f17` |
| `def1-path.zst` | `5d6d9876a6806429c522bdd29240e80ad6e0bcd169e617b71f0c087557fd6c14` |

Claims about route and costs above are **observed in the declaration**;
source-variant effects are **supported by checked interventions**; the slope
interpretation is **inferred from a contrast**; the missing operand and cache
claims are **unresolved**. No source was committed or pushed.
