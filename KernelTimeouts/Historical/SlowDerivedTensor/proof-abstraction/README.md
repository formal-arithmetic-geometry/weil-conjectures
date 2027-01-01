# SlowDerivedTensor: is `abstractNestedProofs` the cause?

**No.** In DCC the slow comparison disappears when the abstracted proofs are put back. Here it stays.

The comparison is the one behind SlowDerivedTensor, stated over a general site ([SdtInline.lean](SdtInline.lean)), on [`DccStandaloneNoSorry.lean`](../../DerivedCompletionCone/standalone/DccStandaloneNoSorry.lean).

| Auxiliary proofs put back | Steps | Comparisons |
| --- | ---: | ---: |
| none | 718,653,702 | 43,909,554 |
| those of the instance for `HomotopyCategory A (.up ℤ)` | 718,653,698 | 43,909,555 |
| those of this instance and of the one on `DerivedCategory` | 715,514,507 | 43,729,695 |
| **all** (`_proof_` anywhere, also in Mathlib) | **705,776,001** | 43,446,027 |

"Put back" means: whenever the kernel unfolds a definition, each application of such a theorem in its value is replaced by the proof itself. The same is done in the two terms at the start.

## Where the two sides differ

The first comparison with two different names is between two instances:

```
HomotopyCategory.MonoidalCategory.instMonoidalCategory =?= instMonoidalCategoryHomotopyCategoryIntUp
```

The right one is a shortcut that applies the left one. Instance search filled in its proof arguments separately, in another context. In the last row of the table, two pairs of proofs still have different heads:

| Left | Right |
| --- | --- |
| `PreservesColimitsOfShape.preservesColimit` | `preservesColimit_of_braided_and_preservesColimit_tensor_left` |
| `fun … => …` | `inferInstance` |

The first pair shows that the two instances use different proofs of the same statement, not one proof in two forms. Both pairs are cheap to compare (at most 54 steps). They matter because the terms containing them are not literally the same.

An earlier test gives the other half: when both sides use the same monoidal instance, the comparison drops from 51.7 s to 4 ms ([EXPERIMENTS-SDT-PROV.md](../EXPERIMENTS-SDT-PROV.md), section 11; on the original file).

## How to repeat it

Build Lean 4.33.1 with [`defeq-trace.patch`](../../../DefeqTrace/defeq-trace.patch) and then [`inline-proofs.patch`](inline-proofs.patch). Set up `LEAN_PATH` as for [`run.sh`](../../DerivedCompletionCone/standalone/diagnostics/run.sh) and run

```
DEFEQ_TRACE=out/all DEFEQ_INLINE=_proof_ lean -DmaxHeartbeats=0 SdtInline.lean
```

`DEFEQ_INLINE` takes parts of names, separated by commas. Table 3 of `defeq_report.py` shows the proofs that still differ. A run takes 15 to 20 minutes.
