# `whiskerLeft` and `whiskerRight` in the DCC trace

The `map` field of the uncurried tensor functor on the homotopy category `K` is, before `Qh`,

```
(B.map f₁).app X₂ ≫ (B.obj Y₁).map f₂        whiskerRight ≫ whiskerLeft
```

| | Comparisons | Steps | Trace |
| --- | --- | ---: | --- |
| `whiskerLeft` | 1765830 to 1766329, complete | 2,676 | [whiskerLeft.tree.tsv](whiskerLeft.tree.tsv) |
| `whiskerRight` | 1766345 and below; only the part down to the arguments of `Quot.lift` is in the file | 198,902,496 | [whiskerRight.tree.tsv](whiskerRight.tree.tsv) |

The 6.4 million steps given elsewhere for the `whiskerLeft` factor are almost all for the type of the map (comparison 1373792), not for the map.

[whisker-names.tsv](whisker-names.tsv) lists every time the kernel unfolds or compares a whiskering in these two factors, with the heads of its arguments. The first argument is the category. Inside the first `Quot.lift` of `whiskerRight` (1766461 to 13918570):

| Whiskering | Category | Unfolded | Compared |
| --- | --- | ---: | ---: |
| `MonoidalCategory.whiskerLeft` | sheaves | 588 | 232 |
| `MonoidalCategory.whiskerRight` | sheaves | 588 | 258 |
| `Functor.whiskerRight` | complexes | 0 | 1 |
| any, on `K` | | 0 | 0 |

Values that the kernel takes from its cache are not listed.

To repeat the `whiskerLeft` trace, build Lean with [`defeq-trace.patch`](../../../../DefeqTrace/defeq-trace.patch) and run [`Steps.lean`](../diagnostics/Steps.lean) as in [`run.sh`](../diagnostics/run.sh), with `DEFEQ_MIN=1 DEFEQ_STOP=29000000`. This takes less than two minutes. The list of names needs an extra print statement, which is not in the published patch.

## The 34 objects in the `map` field

[map-field-objects.tsv](map-field-objects.tsv) lists every place in the `map` field where the four proofs of a double complex are compared. An object `X ⊗ Z` has two halves, which the kernel can compare separately:

- **double complex**: the double complex itself;
- **coproducts**: the instance which says that the coproducts for the total complex exist. Its statement contains the double complex again.

Each half contains 4 `homGroup` comparisons and costs 3.2 million steps. There are 68 halves, so 34 objects. `Z1`, `Z2`, ... are the variables that the kernel introduced, numbered in order of appearance.
