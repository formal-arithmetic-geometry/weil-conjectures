# One integrated class for the derived tensor product: SDT and DCC

Question: put all conditions for the derived tensor product into one class, and obtain `MonoidalCategory (DerivedCategory _)` only from that class. Does this repair SlowDerivedTensor (SDT) or DCC?

Lean 4.33.1. The numbers are kernel steps for the final comparison, the counter that `maxHeartbeats` limits. The SDT comparison is the known core pair, `tensorObj K L` on `DerivedCategory` against `tensorObj K L` on `DerivedMonoidal Qh _`, over a general site.

## Result

| Version | SDT | DCC |
| --- | ---: | ---: |
| original instances | 718,653,820 | 718,647,938 |
| class for the derived category only | 718,653,850 | not run |
| class for the derived category **and** for the homotopy category | **37,327** | 715,429,772 |

1. **It repairs SDT, if the homotopy category is included.** About 19,000 times fewer steps.
2. **A class for the derived category alone does nothing.**
3. **It does not repair DCC** (0.4% less).

The number of sheaf-level `homGroup` comparisons shows the same: 896 with the class for the derived category only, 0 for SDT with both classes, and still 892 for DCC.

## The design that works

```lean
/-- Everything that is needed to tensor complexes. -/
class HasComplexTensor : Prop where
  [hasTensor : ∀ (X₁ X₂ : GradedObject ℤ A), X₁.HasTensor X₂]
  ...  -- PreservesColimit (twice), HasTensor₄ObjExt, HasGoodTensor₁₂Tensor, HasGoodTensorTensor₂₃

/-- The only instance on the homotopy category. -/
instance monoidalK [HasComplexTensor A] : MonoidalCategory (HomotopyCategory A (.up ℤ))

/-- Everything that is needed for the derived tensor product. -/
class HasDerivedTensor [HasDerivedCategory A] : Prop extends HasComplexTensor A where
  derived : Qh.HasDerivedMonoidalCategory (HomotopyCategory.quasiIso A (.up ℤ))

/-- The only instance on the derived category. -/
instance monoidalD [HasDerivedCategory A] [HasDerivedTensor A] : MonoidalCategory (DerivedCategory A)
```

Four old instances are switched off: the general one and the shortcut, each on the homotopy category and on the derived category. The full code is in [`repro/IntegratedClass.lean`](repro/IntegratedClass.lean).

## Why it works for SDT

**The difference in SDT comes from two paths to one structure.** Both sides need `MonoidalCategory (HomotopyCategory …)`:

- On `DerivedCategory`, the instance unfolds to the general construction, with one set of proofs of `HasTensor` and the other conditions.
- On `DerivedMonoidal Qh _`, instance search finds the shortcut for the homotopy category. Its body calls the general construction with other proofs of the same conditions.

The kernel has to unfold both. It then meets different proofs deep inside the construction and compares the statements around them, down to the groups.

**With the class there is one path.** Both sides reach `monoidalK (Sheaf …) h`. They can differ only in `h`, one proof of `HasComplexTensor (Sheaf …)`. The kernel compares its statement, which is the same term on both sides, and stops. All conditions are hidden behind this one short statement.

**Why the derived category alone is not enough.** The two paths separate one level lower. With a class only on top, the left side still unfolds to the general construction on the homotopy category, and the right side still finds the shortcut.

## Why it does not work for DCC

**DCC has only one path.** Both sides use the same instances from the start. The difference is made afterwards, when Lean replaces proofs in the value and not in the declared type. The two proofs that matter are arguments of other instances, below the new class:

- `HasSheafify`, in `sheafIsAbelian`, which gives `Abelian (Sheaf J _)`;
- `IsGrothendieckAbelian (ModuleCat R)`, in the monoidal structure on sheaves.

Both are in the category `A = Sheaf J (ModuleCat R)` with its structure, to which the class is applied. So the statement `HasDerivedTensor A` itself has two forms, and `monoidalD A` still gets different arguments. The class can hide the conditions *on* `A`, but not proofs *inside* `A`.

For DCC we know no instance design that removes the difference without a second form of the same instance (see [instance-design](../instance-design/instance-design-conclusion.md)). What helps there is to stop the comparison above the instances, with `@[reducible] def` for `tensorLeft`, or to change Lean.

## Comparison with a shortcut

A shortcut adds a second path. The class replaces all paths by one, so a general lemma applied to `Sheaf J (ModuleCat R)` gives the same form as a direct statement. It carries only proofs, no data.

## Limits

- The instances were replaced in the test file with `attribute [-instance]`. The project sources were not changed. A real change also has to move the instances for `LaxMonoidal Qh`, `LaxMonoidal Q` and the derived functor to the new class.
- For SDT the core pair was tested, not the full statement `isLeftDerivedFunctor₂_derivedTensor`.
- In the DCC run the unit map `εSingleFunctorZero` is replaced by a `sorry`, because it is stated for the old instances. `HasDerivedMonoidalCategory` is a `sorry`, as in the source at that commit.
