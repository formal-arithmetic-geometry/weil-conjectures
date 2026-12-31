# Where `P1` and `P3` come from, and which proofs are expensive to compare

Answer to two questions about `HistoricalR2.realInlineCone` (DCC) and its SDT companion.
All numbers are kernel steps, the counter limited by `maxHeartbeats`, on Lean 4.33.1.
They are not the allocation heartbeats used in some earlier reports.
"Skipped" means that a modified kernel accepts two proofs without comparing their statements.
This is a diagnostic. It is not a change to the Lean source.

## 1. `_proof_1` and `_proof_3`

| Proof | Statement | Written in the declared type as |
| --- | --- | --- |
| `realInlineCone._proof_1` (`P1`) | `HasSheafify J (ModuleCat R)` | `GrothendieckTopology.hasSheafify_of_essentiallySmall (ModuleCat R) J` |
| `realInlineCone._proof_3` (`P3`) | `IsGrothendieckAbelian (ModuleCat R)` | `instIsGrothendieckAbelianModuleCat R` |

Only `P1` is a `HasSheafify` proof.
`P3` is about the coefficient category `ModuleCat R` and does not mention the topology `J`.

- `P1` enters through `sheafIsAbelian`.
- `P3` enters through `GrothendieckTopology.monoidalCategory_sheaf_of_essentiallySmall`.

The mechanism is the same for both.
When Lean adds the definition, it replaces proofs inside the value by auxiliary lemmas `_proof_n`, and leaves the declared type as written.
The value then has `_proof_n` where the type has the original proof.

Lean did this for 12 proofs in `realInlineCone`.
Their statements and values are in `realInlineCone-proofs.txt`.
Only `P1` and `P3` reach the operands of the Sheaf-level `homGroup` comparisons.
`_proof_6` (`MonoidalPreadditive (Sheaf J (ModuleCat R))`) also occurs in the `β`, `f` and `h` arguments of `Quot.lift`.

`P1` and `P3` have to be aligned together. Aligning one of them leaves the cost of a `homGroup` comparison almost unchanged (801,905 steps against 801,749 and 801,763). Aligning both makes the two sides identical.

## 2. Measured effect of skipping one family of proofs

DCC, whole comparison, one run per row:

| Proofs skipped | Steps | Speed-up | Sheaf-level `homGroup` requests |
| --- | ---: | ---: | ---: |
| none | 718,647,938 | 1 | 896 |
| the four proofs that something is `0` in the double complex of `K ⊗ L`, `mapBifunctorHomologicalComplexObj._proof_1..4` | 272,948 | 2,633 | 0 |
| these four and the commutation proof `_proof_5` | 143,543 | 5,006 | 0 |
| only the two `d = 0` proofs, `_proof_1`, `_proof_2` | 359,515,601 | 2.0 | 448 |
| only the two `d ≫ d = 0` proofs, `_proof_3`, `_proof_4` | 359,405,790 | 2.0 | 448 |
| only `_proof_1` | 539,076,969 | 1.3 | 672 |
| only the commutation proof `_proof_5` | 718,518,435 | 1.0 | 896 |
| all functor laws in `Functor.uncurry`, `Functor.map₂HomologicalComplex`, `Quotient.lift₂` | 73,812,376 | 9.7 | 92 |
| group laws | 96,053,370 | 7.5 | 896 |
| naturality and linearity proofs inside the group operations | 124,400,130 | 5.8 | 896 |
| `map_comp` of the uncurried functor, `Functor.uncurry._proof_3` | 237,421,700 | 3.0 | 296 |
| existence of the total complex, `HomologicalComplex.instHasTensorOfHasTensorX` | 301,661,150 | 2.4 | 376 |
| the functor respects homotopy, `Quotient.lift._proof_1` | 461,996,014 | 1.6 | 576 |
| category laws after shrinking Hom, `ShrinkHoms.instCategory._proof_1` | 718,647,377 | 1.0 | 896 |
| every proof | 13,503 | 53,221 | 0 |

All runs return `true`.
SDT gives the same picture: 3.0 for `map_comp`, 9.7 for the functor laws, 7.5 for the group laws and 4,807 for the five proofs of the double complex.

An earlier version of this table gave 143,543 steps for the four proofs. In that run the fifth proof was skipped too. The 4,807 of SDT most likely has the same problem; we did not run it again.
The existence row was not obtained for SDT, because there the proof on the compared side is a `fun`, which the name filter does not recognize.

The measured factor for `map_comp` is 3.0, not 4.

## 3. The families are nested

The following table gives the share of the unmodified DCC run spent below each proof.
The shares overlap and must not be added.

| Proof | Comparisons | Share |
| --- | ---: | ---: |
| the four proofs of the double complex together | 4 × 224 | 99.9% |
| `Functor.uncurry._proof_3` | 1 | 67.0% |
| `HomologicalComplex.instHasTensorOfHasTensorX` | 130 | 58.0% |
| `Functor.map₂HomologicalComplex._proof_7` | 12 | 42.9% |
| `Quotient.lift._proof_1` | 4 | 35.7% |
| `Functor.map₂HomologicalComplex._proof_5` | 5 | 13.4% |
| `ShrinkHoms.instCategory._proof_1` | 8 | 8.9% |
| `Quotient.lift₂._proof_2` | 5 | 8.9% |

```text
functor laws, existence of the total complex, compatibility with homotopy
  → their statements contain total complexes
  → each is built from a double complex, which carries four proofs of a statement `… = 0`
  → the right side is the zero morphism, whose instance comes from the group of morphisms of sheaves
  → Preadditive.homGroup
  → group laws, and proofs inside the group operations
```

The outer families decide how often a total complex is compared.
These four proofs are the only way from a total complex to a Sheaf-level `homGroup`: when they are skipped, no such request remains.
The group laws and the proofs inside the operations decide what one `homGroup` costs.

A share is not a saving.
`ShrinkHoms.instCategory._proof_1` has a share of 8.9%, but skipping it saves 561 steps, because the same comparisons are then made elsewhere.

## 4. The four proofs of the double complex

The tensor product `K ⊗ L` of two complexes is the total complex of a double complex, `Functor.mapBifunctorHomologicalComplexObj`.
That double complex is built from its objects, its two differentials and five proofs:

| Proof | Statement | Contains `0` | Comparisons in DCC | Sheaf-level `homGroup` requests |
| --- | --- | --- | ---: | ---: |
| `_proof_1` | the first differential is `0` between non-adjacent degrees | yes | 224 | 224 |
| `_proof_2` | the second differential is `0` between non-adjacent degrees | yes | 224 | 224 |
| `_proof_3` | `d ≫ d = 0` for the first differential | yes | 224 | 224 |
| `_proof_4` | `d ≫ d = 0` for the second differential | yes | 224 | 224 |
| `_proof_5` | the two differentials commute | no | not counted | 0 |

Skipping `_proof_5` alone saves 129,503 steps, 0.02% of the check.
Every comparison of one of the first four proofs makes exactly one Sheaf-level `homGroup` request, and there are no other requests.
The request comes from the `0` on the right side of the statement:

```text
_proof_1                                              801,643
→ its statement `… = 0`                               801,632
→ the numeral `0`                                     801,204
→ Limits.HasZeroMorphisms.zero
→ AddMonoid.toZero
→ Preadditive.homGroup                                801,044
```

These are inclusive steps for the first comparison of `_proof_1`. The other parts of the statement, including the differentials, cost less than 1,000 steps.

An earlier version of this report called all four proofs `d ≫ d = 0`. Only two of them are.

## Files

- `proof-family-skips.tsv`: all skip runs, DCC and SDT.
- `proof-family-shares.tsv`: shares inside the runs with one family skipped, and in SDT.
- `realInlineCone-proofs.txt`: the 12 proofs abstracted from `realInlineCone`.
- `repro/`: probe and kernel patch. The shares of the unmodified DCC run come from `../homgroup-provenance/ancestor-frames.tsv.zst`.
