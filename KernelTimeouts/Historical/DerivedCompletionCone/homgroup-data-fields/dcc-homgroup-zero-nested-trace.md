# From the outer `zero` field to the nested `homGroup`

Pair: the Sheaf-level `Preadditive.homGroup` comparison at call 1766769, in a fresh checker (801,905 kernel steps).
Steps are inclusive, so each line contains the lines below it.

| Depth | Compared terms (same head on both sides) | Inclusive steps |
| ---: | --- | ---: |
| 0 | `Preadditive.homGroup` (sheaves) | 801,905 |
| 1 | `AddCommGroup.mk` | 801,821 |
| 2 | `AddGroup.mk` | 775,730 |
| 3 | `SubNegMonoid.mk` | 760,238 |
| 4 | `AddMonoid.mk` | 656,954 |
| 5 | `Zero.mk` | 290,006 |
| 6 | `ObjectProperty.homMk` | 289,991 |
| 7 | `OfNat.ofNat` (the numeral `0`) | 289,978 |
| 8 | `NegZeroClass.toZero` | 289,959 |
| 9 | `AddMonoid.toZero` | 289,933 |
| 10 | projection `SubNegMonoid` of `SubNegZeroMonoid.toSubNegMonoid` | 289,905 |
| 11 | projection `SubNegZeroMonoid` of `SubtractionMonoid.toSubNegZeroMonoid` | 289,879 |
| 12 | `SubtractionCommMonoid.toSubtractionMonoid` | 289,863 |
| 13 | `Preadditive.homGroup` (functors) | 289,843 |

## Answers

1. **Type of the zero map?** No. Comparing only the types of the two zero maps costs 512 steps and opens no `homGroup`.
2. **Implementation of the zero map?** Yes. The field is `homMk 0`, and the instance that gives this `0` contains the Functor-level `homGroup`. If both zero maps are first unfolded to `fun x => 0`, the comparison costs 6,776 steps and opens no `homGroup`.
3. **First projection that opens it.** `AddMonoid.toZero`. The chain of projections in lines 9 to 12 then ends at `Preadditive.homGroup`.
4. **`P1` and `P3`.** They occur in the source and in the target of the nested `homGroup`, under the same path as outside:
   - `P1`: `HomologicalComplex.X → preadditiveHasZeroMorphisms → Abelian.toPreadditive → sheafIsAbelian → _proof_1`
   - `P3`: `GradedObject.mapBifunctor → curriedTensor → monoidalCategory_sheaf_of_essentiallySmall → _proof_3`
5. **Fields that account for the cost.** Table below.
6. **Same structure?** The fields are the same. The outer comparison goes through its laws twice, the nested one once (see the conclusion).
7. **Alignment.** Aligning the nested source and target removes the whole nested comparison: the `zero` field falls from 291,457 to 806 steps. Aligning only the source leaves 223,907, only the target 228,919.

## Nested comparison, run alone (291,266 steps)

| Region | Steps | Share |
| --- | ---: | ---: |
| operation proofs inside law statements | 213,141 | 73.2% |
| law statements themselves | 37,846 | 13.0% |
| proofs carried inside operations | 33,506 | 11.5% |
| direct operation unfolding | 5,907 | 2.0% |
| other | 866 | 0.3% |

Below the nested comparison there are three further `homGroup` comparisons for `ModuleCat`. Together they cost 183 steps.
