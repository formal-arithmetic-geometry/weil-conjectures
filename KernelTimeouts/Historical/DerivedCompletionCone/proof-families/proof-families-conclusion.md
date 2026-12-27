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
| four `d ≫ d = 0` proofs of the total complex, `mapBifunctorHomologicalComplexObj._proof_1..4` | 143,543 | 5,006 | 0 |
| all functor laws in `Functor.uncurry`, `Functor.map₂HomologicalComplex`, `Quotient.lift₂` | 73,812,376 | 9.7 | 92 |
| group laws | 96,053,370 | 7.5 | 896 |
| naturality and linearity proofs inside the group operations | 124,400,130 | 5.8 | 896 |
| `map_comp` of the uncurried functor, `Functor.uncurry._proof_3` | 237,421,700 | 3.0 | 296 |
| existence of the total complex, `HomologicalComplex.instHasTensorOfHasTensorX` | 301,661,150 | 2.4 | 376 |
| the functor respects homotopy, `Quotient.lift._proof_1` | 461,996,014 | 1.6 | 576 |
| category laws after shrinking Hom, `ShrinkHoms.instCategory._proof_1` | 718,647,377 | 1.0 | 896 |
| every proof | 13,503 | 53,221 | 0 |

All runs return `true`.
SDT gives the same picture: 3.0 for `map_comp`, 9.7 for the functor laws, 7.5 for the group laws and 4,807 for `d ≫ d = 0`.
The existence row was not obtained for SDT, because there the proof on the compared side is a `fun`, which the name filter does not recognize.

The measured factor for `map_comp` is 3.0, not 4.

## 3. The families are nested

The following table gives the share of the unmodified DCC run spent below each proof.
The shares overlap and must not be added.

| Proof | Comparisons | Share |
| --- | ---: | ---: |
| the four `d ≫ d = 0` proofs together | 4 × 224 | 99.9% |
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
  → each total complex carries four proofs of d ≫ d = 0
  → each statement contains an addition of morphisms of sheaves
  → Preadditive.homGroup
  → group laws, and proofs inside the group operations
```

The outer families decide how often a total complex is compared.
The four `d ≫ d = 0` proofs are the only way from a total complex to a Sheaf-level `homGroup`: when they are skipped, no such request remains.
The group laws and the proofs inside the operations decide what one `homGroup` costs.

A share is not a saving.
`ShrinkHoms.instCategory._proof_1` has a share of 8.9%, but skipping it saves 561 steps, because the same comparisons are then made elsewhere.

## Files

- `proof-family-skips.tsv`: all skip runs, DCC and SDT.
- `proof-family-shares.tsv`: shares inside the runs with one family skipped, and in SDT.
- `realInlineCone-proofs.txt`: the 12 proofs abstracted from `realInlineCone`.
- `repro/`: probe and kernel patch. The shares of the unmodified DCC run come from `../homgroup-provenance/ancestor-frames.tsv.zst`.
