# Feedback A: first declaration frames

> First-pass notes. Later results are in [TRACE.md](TRACE.md) and [ISOLATION.md](ISOLATION.md).

Status: initial frame-level feedback, 2026-12-23. Units below are observer kernel heartbeats, not stock probe heartbeats. The published Graph source hashes match the plan. All eight n=1/n=2 sources compile under the observer kernel; the printed axioms are `[propext, Quot.sound]`.

| n=1 pair | Abbrev live parent stack from final root to first costly group pair | Def control |
| --- | --- | --- |
| Graph | `90 final defeq -> 91 Sections -> 149 Sections._f -> 265 Section -> 313 middleObjects -> 337 DiagramFamily.middle -> 358 reverseFamily -> 424 TwoStep.mk -> 481 pair -> 507 ZM.zero -> 558 G.zero -> 588 PA.proj -> 627 RawPA.homGroup` (12,104 inclusive) | Same root shape through `313 middleObjects`, which closes at 12 inclusive; no family, zero, or group pair. |
| Forward | `82 final defeq -> 83 Sections -> 141 Sections._f -> 257 Section -> 305 middleObjects -> 322 forwardFamily -> 389 TwoStep.mk -> 446 pair -> 455 ZM.zero -> 506 G.zero -> 536 PA.proj -> 575 RawPA.homGroup` (12,104 inclusive) | Same root shape through `305 middleObjects`, which closes at 11 inclusive; no family, zero, or group pair. |

The first different observed route is at `middleObjects` (Graph call 15, Forward call 15). The regular head compares its three Graph arguments or two Forward arguments and closes. The abbreviation opens to `Objects.mk` in Graph and to the `forwardFamily` argument of `DiagramFamily.objects` in Forward. The captured Graph `DiagramFamily.middle` projection has internal index 0 and a `present` major that remains stuck on both sides; no constructor argument is selected. The kernel compares the selector's family arguments instead, reverse before forward. The exact lazy-delta branch label remains unlogged. A parent edge in the frame TSV establishes a live comparison stack; it does not itself establish the intervening reduction expression. The earlier proof mismatch is the same on both sides of the keyword comparison: call 11 compares `canonicalSections._proof_1` to `instStableZeroOfPointwiseZero` in the instance argument, and proof irrelevance closes it. For Graph, `present` has no comparison frame. For Forward, the body uses regular `DiagramFamily.objects` on the whole `forwardFamily` argument; the frame stack moves from `middleObjects` to `forwardFamily`, with no `DiagramFamily.objects` comparison frame.

One observed projection-to-argument transition is `Sections._f` (Graph call 3, a projection comparison), whose selected product component is compared as `Section` at call 6, then `Section` argument slot 2 is compared as `middleObjects` at call 15. Graph abbrev call 15 reduces to `Objects.mk`; its field comparison is `DiagramFamily.middle` at call 19, whose slot 4 compares `reverseFamily` at call 20. These indices are the observer's path indices; full-spine zero-based slots await operand capture.

The `TwoStep.mk -> pair -> ZM.zero` transition identifies the first field as `first`, not `zero_composite`: the source constructor's first field is `pair (ZM.zero K.A) K.d` in the Graph reverse family and `pair K.d (ZM.zero K.A)` in the Forward family. The graph forward family's later zero request costs 131 and reaches no group pair. Full field-slot and projection-to-argument operands remain unresolved until targeted capture.

## n=2 chronological requests

| Pair | Event sequence in final root, in start order | Costly group pairs |
| --- | --- | --- |
| Graph abbrev, distinct `Y 0`, `Y 1` | `584` reverse/Y0 (12,224); `13547` forward/Y0 (131); `14565` reverse/Y1 (12,205); `27509` forward/Y1 (131) | `704` for Y0 and `14685` for Y1 |
| Forward abbrev, distinct | `532` forward/Y0 (12,224); `13585` forward/Y1 (12,205) | `652` for Y0 and `13705` for Y1 |
| Graph abbrev, shared `fun _ => Y 0` | `637` reverse/Y0 (12,225); `13629` forward/Y0 (132); `14636` reverse/Y0 (164); `15567` forward/Y0 (132) | `758` only |
| Forward abbrev, shared | `585` forward/Y0 (12,225); `13655` forward/Y0 (164) | `706` only |

These are `ZM.zero` defeq frames ordered by their start heartbeat. Individual cache lookups are pending. The n=2 shared source is a use-site constant target family and is stock-kernel checked; it does not alter the builders. Raw frame files and hashes will be listed in TRACE.md.
