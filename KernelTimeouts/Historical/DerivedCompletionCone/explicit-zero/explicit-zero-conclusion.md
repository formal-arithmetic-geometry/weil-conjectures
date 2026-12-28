# The explicit `zero` in `Preadditive.fullSubcategory`

Same pair as before: the Sheaf-level `Preadditive.homGroup` comparison at call 1766769 of `HistoricalR2.realInlineCone` (DCC), with the original `P1` and `P3` difference.
All numbers are kernel steps on Lean 4.33.1, one fresh checker per comparison.

## 1. Why Mathlib writes `zero` separately

It was added on purpose, in Mathlib PR [#36480](https://github.com/leanprover-community/mathlib4/pull/36480) (March 2026).
Before that PR the instance was inherited with `inferInstanceAs`.

The PR gives every full subcategory its own zero morphisms. There are then two ways to obtain them:

```text
Preadditive C → Preadditive Z.FullSubcategory → HasZeroMorphisms Z.FullSubcategory
Preadditive C → HasZeroMorphisms C            → HasZeroMorphisms Z.FullSubcategory
```

The two results were equal by definition, but not at the low transparency at which Lean checks instances.
With `zero := Z.homMk 0` in both, they are. The PR thus avoids setting `backward.isDefEq.respectTransparency`.

I checked this on our Mathlib version:

| Definition of the group | The two zero structures agree by `with_reducible_and_instances rfl` |
| --- | --- |
| Mathlib, `zero := Z.homMk 0` | yes |
| inherited group, nothing replaced | no |
| inherited group, `zero` replaced by its own zero | no |
| all operations written with `homMk` | yes |

Removing the line would therefore lose this property.

## 2. The zero field alone

| Compared | Steps | Reaches the nested `homGroup` |
| --- | ---: | --- |
| types of the two zero maps | 512 | no |
| `Z.homMk 0` as written | 291,457 | yes |
| both unfolded to `fun x => 0` | 6,776 | no |
| the same unfolded term on both sides | 1 | no |

First projections below `Z.homMk 0`:

```text
ObjectProperty.homMk                       291,457
→ OfNat.ofNat (the numeral 0)              291,399
→ NegZeroClass.toZero                      291,379
→ AddMonoid.toZero                         291,352
→ projections of SubNegZeroMonoid          291,324
→ SubtractionCommMonoid.toSubtractionMonoid 291,282
→ Preadditive.homGroup (functors)          291,262
```

The cost is not in the type and not in the map `fun x => 0`. It is in the instance that gives meaning to the numeral `0` inside `homMk 0`.

## 3. The whole group: structure and implementation separated

Four definitions of the same group. All are equal to Mathlib's by `rfl`.
The kernel unfolds `Preadditive.fullSubcategory` to the chosen definition; everything else is unchanged.

| Definition | One `homGroup` | Whole DCC check | Speed-up |
| --- | ---: | ---: | ---: |
| Mathlib: inherited, `zero := Z.homMk 0` | 801,905 | 718,647,938 | 1 |
| inherited, `zero` replaced by its own zero | 512,031 | 458,920,834 | 1.6 |
| all operations written with `homMk`, nothing inherited | 605,918 | 543,060,591 | 1.3 |
| inherited, nothing replaced | 317,881 | 284,996,452 | 2.5 |

This separates the two effects:

| Effect | Steps for one `homGroup` |
| --- | ---: |
| inherited group | 317,881 |
| replacing a field at all, even by the same zero: the laws are compared a second time | +194,150 |
| the replacement is `Z.homMk 0`: the nested `homGroup` is opened | +289,874 |
| Mathlib's definition | 801,905 |

Replacing both zeros by `fun x => 0` inside Mathlib's group confirms the second effect: 517,426 steps, and no Functor-level `homGroup` below.

## 4. Why the inherited zero is cheap

Compared alone, the inherited zero is as expensive as `Z.homMk 0` (291,663 steps).
Inside the inherited group it costs 215 steps. There the two zeros are `homEquiv.invFun 0`, and the checker settles them by comparing arguments, without opening the instance of the inner `0`.
So the inherited group helps because of how its fields are reached, not because its zero is simpler.

## 5. Conclusion

The extra cost does not come from the type of the zero map. It has two sources of similar size:

1. **The implementation `Z.homMk 0`**, 60% of the extra cost.
2. **The surrounding structure**, 40%: replacing one field makes the kernel compare the inherited laws again.

Writing all operations with `homMk` keeps the property wanted by the PR and removes the second source, but not the first.
None of these definitions removes the main cause, the 896 requests that come from the difference between `P1` and `P3`.

These are measurements in a diagnostic kernel. Mathlib was not rebuilt with a different definition, so nothing is known about other files.

## 6. Can the group of `C` be used directly?

Not in current Mathlib: the two `Hom`s are no longer the same type. A morphism of a full subcategory is a structure with one field `hom`.
`(X ⟶ Y) = (X.obj ⟶ Y.obj)` fails by `rfl`, and `Preadditive.homGroup X.obj Y.obj` is rejected with a type mismatch.

Before Mathlib PR [#26446](https://github.com/leanprover-community/mathlib4/pull/26446) (December 2025) they were the same type, and Mathlib used the direct definition:

```lean
homGroup P Q := @Preadditive.homGroup C _ _ P.obj Q.obj
```

The PR made morphisms a structure to prevent "certain defeq abuse". The direct definition is still accepted for a category whose `Hom` is literally that of `C`.

| Definition | One `homGroup` | Whole DCC check | Possible now |
| --- | ---: | ---: | --- |
| Mathlib now | 801,905 | 718,647,938 | yes |
| all operations written with `homMk` | 605,918 | 543,060,591 | yes |
| inherited, nothing replaced | 317,881 | 284,996,452 | yes |
| direct, the group of `C` itself | about 291,000 | about 261 million (estimate) | no |

The last row is not a run. 291,266 is the measured cost of the group of `C` for this pair, and 261 million is 896 times that.
`repro/FullSubcategoryHom.lean` checks the statements of this section.

## Files

- `explicit-zero.tsv`: all comparisons, for the four definitions.
- `repro/`: `Zero.lean` (one pair), `FamV.lean` (whole check), `Diamond.lean` (section 1), `observer.patch`. The definitions are in the namespace `Alt`.
