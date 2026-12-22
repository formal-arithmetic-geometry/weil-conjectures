# A visible compilation delay from one keyword

Two self-contained files, [TargetsGraphAbbrev.lean](visible-delay/TargetsGraphAbbrev.lean) and [TargetsGraphDef.lean](visible-delay/TargetsGraphDef.lean), differ in one word: `middleObjects` is an `abbrev` in the first and a `def` in the second. At 321 targets the first takes 1.55 s to compile and the second 0.52 s. The final conversion costs 10.14M raw heartbeats against 0.11M. Both compile with default options.

`import Init`, stock Lean 4.33.1, one thread, AMD EPYC 9K84. No `sorry`; axioms are `propext` and `Quot.sound`. This shows that the mechanism can occur. It makes no claim about any other declaration.

```sh
LEAN_NUM_THREADS=1 lean TargetsGraphAbbrev.lean
LEAN_NUM_THREADS=1 lean TargetsGraphDef.lean
```

## Measurements

Only the numeral in `canonicalSections` changes between rows. HB and conversion times are for one comparison of the inferred type with the declared type, medians of three fresh processes after a warm-up. File times are medians of five fresh runs, alternating the two versions; single runs are in `file-times.csv`. `Aligned` replaces the automatically created proof constant by its value in the harness, which makes the two types identical. `Costly pairs` counts comparisons of two group structures that go through the laws; for 1, 16, 160, 321 and 1,600 targets it comes from the observer build, and all are distinct on both sides.

| Targets | Costly pairs | `abbrev` HB | `def` HB | Aligned HB | `abbrev` conversion ms | `def` conversion ms | `abbrev` file ms | `def` file ms | Paired difference ms |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 1 | 32,212 | 786 | 8 | 2.6 | 0.1 | 507 | 504 | 6 |
| 16 | 16 | 506,065 | 5,811 | 8 | 41.2 | 0.5 | 547 | 508 | 39 |
| 32 | not traced | 1,011,473 | 11,171 | 8 | 84.7 | 0.9 | 587 | 504 | 85 |
| 64 | not traced | 2,022,322 | 21,891 | 8 | 175.4 | 1.8 | 683 | 509 | 173 |
| 128 | not traced | 4,044,090 | 43,331 | 8 | 377.1 | 3.4 | 880 | 515 | 365 |
| 160 | 160 | 5,054,973 | 54,051 | 8 | 493.0 | 4.2 | 989 | 513 | 474 |
| 256 | not traced | 8,087,555 | 86,211 | 8 | 821.5 | 6.6 | 1,325 | 518 | 808 |
| 321 | 321 | 10,140,888 | 107,986 | 8 | 1,044.6 | 8.2 | 1,547 | 522 | 1,029 |
| 512 | not traced | 16,174,398 | 171,971 | 8 | 1,753.4 | 13.2 | 2,257 | 534 | 1,725 |
| 1,024 | not traced | 32,348,414 | 343,491 | 8 | 3,755.4 | 26.8 | 4,246 | 563 | 3,688 |
| 1,600 | 1,600 | 50,544,360 | 536,451 | 8 | 6,071.9 | 41.9 | 6,462 | 598 | 5,863 |

The gap between the versions grows by 31,255 HB per target from 16 to 321, and by 31,255 from 321 to 1,600. The number of costly pairs grows by exactly one per target. The time per heartbeat rises by about half from 16 to 1,600 targets.

Linear recursion needed no fallback: no depth, memory or heartbeat limit was reached up to 1,600.

## Where the two versions first differ

Both reach the pair `middleObjects order (Y i)` on the two sides, whose instance arguments contain the two forms of the same proof.
- **`def`:** the kernel compares the arguments, finds them equal by proof irrelevance, and stops. It never opens a diagram.
- **`abbrev`:** the kernel unfolds both sides. It then compares the arguments of `present`, which are whole families of diagrams: middle objects, arrows, the zero map, and the group structure behind the zero map with its eight laws.

## Mathematical edits

Each edit was made alone in both files and measured at 1 and 16 targets. None removes a costly comparison.

| Edit | 1 target, `abbrev` / `def` HB | 16 targets, `abbrev` / `def` HB |
| --- | ---: | ---: |
| Original (`A × Y`, first arrow `a ↦ (a, 0)`) | 31,805 / 786 | 499,594 / 5,811 |
| Theorem: precomposing the first arrow keeps the composite zero | 31,805 / 786 | 499,594 / 5,811 |
| **Graph version (`B × Y`, first arrow `a ↦ (d a, 0)`)** | 32,212 / 786 | 506,065 / 5,811 |
| Graph version with its two theorems | 32,212 / 786 | 506,065 / 5,811 |
| `CoordinateOrder` instead of `Bool` | 31,805 / 786 | 499,594 / 5,811 |
| Evaluation example for two targets | 31,805 / 786 | 499,594 / 5,811 |
| All together (the recommended files) | 32,212 / 786 | 506,065 / 5,811 |

In every case the proof constant belongs to the final declaration (`canonicalSections._proof_1`). The zero composite of the graph version still checks by `rfl`. The two theorems hold for an abstract `[ZM Y]`: composing `d` with the graph `b ↦ (b, e b)` gives the new first arrow, by `K.zero_composite`; and the second projection of the graph is `e`. The route to the group comparison is the same as before. The compared terms differ only in the middle object, now built from `K.B`, and in the first argument of `pair`, now `K.d` instead of `identity K.A`. This costs 407 HB more at one target. The graph version is recommended.

## Controls

| Control | Size | `abbrev` / `def` HB | Costly pairs (`abbrev`) | Reading |
| --- | ---: | ---: | ---: | --- |
| Same target in every component | 16 | 115,428 / 5,497 | 1 | One group comparison, then 31 early zero maps |
| Same target in every component | 321 | 1,832,620 / 101,572 | 1 | One group comparison, then 641 early zero maps |
| Four laws | 16 | 237,385 / 5,811 | 16 | About 14,464 HB per target |
| Four laws | 160 | 2,368,480 / 54,051 | 160 | Same route |
| Four laws | 321 | 4,751,137 / 107,986 | not traced | Same slope |
| Fixed order, still chosen through `present` | 16 | 506,065 / 5,811 | 16 | Nothing is lost |
| No choice: `middle` of the forward family directly | 16 | 9,722 / 5,811 | 0 | The projection picks the middle object at once |
| Function on `Fin 16` instead of the product | 16 | 32,113 / 91 | 1 | One symbolic component |

**Same target.** The components are not shared as a whole: all 642 zero-map requests at 321 targets still occur. After the first, each instance reduces to its cached form and the zero maps are compared directly. That costs about 5,315 HB per component instead of 31,255. So most of the cost in the main example, though not all of it, comes from meeting a new instance each time.

**Order.** The variable order is not what keeps the families whole. `present` is an ordinary definition, and the kernel compares its arguments before unfolding it. What matters is that the choice acts on whole families before `middle` is taken.

The recorded data do not identify individual cache entries. The statement about reuse of the instance's reduction rests on the Step 2 trace and on this control.

## Recommendation

Use the graph version at **321 targets**: about 10M heartbeats, and roughly three times the compile time of the control. At 160 targets the difference is already repeatable (0.99 s against 0.51 s). At 1,600 it is most striking (6.46 s against 0.60 s) with the same source and default options.

## Files

`measure_targets.py` gives the paired file times. `harness/conversion.py` measures the final conversion, and `harness/observer.py` counts comparisons with the instrumented build given by `OBS`. `variants/` holds the original version and the controls; they are written for 160 targets, and the scripts substitute other sizes.
