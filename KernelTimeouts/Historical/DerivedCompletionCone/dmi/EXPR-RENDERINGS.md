# Paired abbreviated expressions

These are readable renderings of the captured entry terms. They omit implicit
category parameters and universe annotations. The compressed `Lean.Expr`
records in `chain/` and the archive retain all such data. Legends are
side-specific because the captured instance and proof terms differ.

## Left legend

| Symbol | Captured left-side meaning |
| --- | --- |
| `Aₗ` | `Sheaf J (ModuleCat R)` with left category/provider arguments |
| `Hₗ` | `HomotopyCategory Aₗ (ComplexShape.up ℤ)` |
| `Dₗ` | `DerivedCategory Aₗ` |
| `Lₗ` | `DerivedCategory.Qh : Hₗ ⥤ Dₗ` with left captured implicit arguments |
| `Wₗ` | `HomotopyCategory.quasiIso Aₗ (ComplexShape.up ℤ)` |
| `D′ₗ` | `DerivedMonoidal Lₗ Wₗ`, definitionally `Dₗ` |
| `Fₗ` | `curriedTensor Hₗ ⋙ (whiskeringRight Hₗ Hₗ D′ₗ).obj (toDerivedMonoidal Lₗ Wₗ)` |
| `Uₗ` | `Functor.uncurry.obj Fₗ : Hₗ × Hₗ ⥤ D′ₗ` |
| `Tₗ` | `Uₗ.totalLeftDerived ((toDerivedMonoidal Lₗ Wₗ).prod (toDerivedMonoidal Lₗ Wₗ)) (Wₗ.prod Wₗ)` |
| `Mₗ` | Original call-35 provider argument 2, including `_proof_1`, `_proof_3`, and other captured auxiliary proofs |

## Right legend

| Symbol | Captured right-side meaning |
| --- | --- |
| `Aᵣ` | `Sheaf J (ModuleCat R)` with right category/provider arguments |
| `Hᵣ` | `HomotopyCategory Aᵣ (ComplexShape.up ℤ)` |
| `Dᵣ` | `DerivedCategory Aᵣ` |
| `Lᵣ` | `DerivedCategory.Qh : Hᵣ ⥤ Dᵣ` with right captured implicit arguments |
| `Wᵣ` | `HomotopyCategory.quasiIso Aᵣ (ComplexShape.up ℤ)` |
| `D′ᵣ` | `DerivedMonoidal Lᵣ Wᵣ`, definitionally `Dᵣ` |
| `Fᵣ` | `curriedTensor Hᵣ ⋙ (whiskeringRight Hᵣ Hᵣ D′ᵣ).obj (toDerivedMonoidal Lᵣ Wᵣ)` |
| `Uᵣ` | `Functor.uncurry.obj Fᵣ : Hᵣ × Hᵣ ⥤ D′ᵣ` |
| `Tᵣ` | `Uᵣ.totalLeftDerived ((toDerivedMonoidal Lᵣ Wᵣ).prod (toDerivedMonoidal Lᵣ Wᵣ)) (Wᵣ.prod Wᵣ)` |
| `Mᵣ` | Original call-35 provider argument 2 with the declared-side proof applications |

## Expression sequence

| Call | Left | Right | Status |
| ---: | --- | --- | --- |
| 44 | `MonoidalCategoryStruct.tensorObj (toMonoidalCategoryStruct Mₗ) K Y` | `MonoidalCategoryStruct.tensorObj (toMonoidalCategoryStruct Mᵣ) K Y` | Live entry; receiver reduction at 44.23 |
| 45 | `Functor.obj ((B_Dₗ).obj K) Y` | `Functor.obj ((B_Dᵣ).obj K) Y` | Live entry after field 0 |
| 46 | `Functor.obj Tₗ (K,Y)` | `Functor.obj Tᵣ (K,Y)` | Live entry after currying/object reduction |
| 47 | `Functor.obj` projection major `Tₗ` | `Functor.obj` projection major `Tᵣ` | Live entry |
| 47 working | `Functor.totalLeftDerived Hₗ×Hₗ (D′ₗ×D′ₗ) D′ₗ ... Uₗ ...` | `Functor.totalLeftDerived Hᵣ×Hᵣ (D′ᵣ×D′ᵣ) D′ᵣ ... Uᵣ ...` | New live handoff |
| 197547 | `Functor.uncurry.obj Fₗ` | `Functor.uncurry.obj Fᵣ` | Live argument 6 |
| 197548 | `Functor.mk (Hₗ×Hₗ) D′ₗ obj map map_id map_comp` | `Functor.mk (Hᵣ×Hᵣ) D′ᵣ obj map map_id map_comp` | Live entry only |

`B_Dₗ` and `B_Dᵣ` mean the captured side-specific
`DerivedMonoidal.bifunctor L W` applications. The table abbreviates
the exact complete operands; it does not assert structural equality between
left and right category or proof arguments.
