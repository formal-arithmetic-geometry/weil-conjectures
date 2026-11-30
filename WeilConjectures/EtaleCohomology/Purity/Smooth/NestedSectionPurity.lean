/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.Purity.Smooth.ThomClassCupAdjoint
public import WeilConjectures.SixFunctors.Etale.Derived.LowerShriekProjectionMonoidal

/-!
# Nested purity for sections: the adjoint of a cup product as a class tensor map

Towards the nested purity of sections (the hypothesis `hcl` of
`AlgebraicGeometry.Etale.sectionInvariantTwistShiftIsoOfSection_comp`), this file rewrites the
adjoint `Λ_Z ⟶ Ri^! (M ⊗ᴸ N)` of a cup product of classes with supports
(`AlgebraicGeometry.Etale.supportedClassMap_cupWithSupports`) in terms of the tensor map
`Ri₁^! M ⊗ᴸ Li₁^* N ⟶ Ri₁^! (M ⊗ᴸ N)` (`AlgebraicGeometry.Etale.rightDerivedUpperShriekTensorMap`)
applied to the adjoint `Λ_{Z₁} ⟶ Ri₁^! M` of the first class: this is the shape
`λ⁻¹ ≫ (c ▷ -) ≫ τ` of `CategoryTheory.classTensorMap`.

All objects of the form `M ⊗ᴸ N` are kept in the form `((derivedTensor _ _).obj M).obj N`
throughout the proofs: the identification with `M ⊗ N` is a definitional equality which is cheap
on abstract objects, but closing goals that differ only by it (e.g. by `rfl`) on objects such as
`Ri^! M` exceeds the recursion depth.

## Main statements

- `AlgebraicGeometry.Etale.leftDerivedUpperStar_map_supportedTensorRight_comp_counit`: the
  supported product with coefficients, pulled back to the support, is the class tensor map.
- `AlgebraicGeometry.Etale.supportedClassMap_cupWithSupports_eq_tensorMap`: the adjoint of a cup
  product of classes with supports through the class tensor map of the first class.

-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ]

section Bridge

variable {U Z : Scheme.{u}}

/-- For a closed immersion `i : Z ⟶ U` and a class `α : Λ_U ⟶ Ri_! Ri^! M`, the map
`Li^* N ⟶ Li^*(Λ_U ⊗ᴸ N) ⟶ Li^*(Ri_! Ri^! M ⊗ᴸ N) ⟶ Li^* Ri_! Ri^!(M ⊗ᴸ N) ⟶ Ri^!(M ⊗ᴸ N)`
(through the supported product `AlgebraicGeometry.Etale.supportedTensorRight`, `Ri_! ≅ Ri_*` and
the counit) is `λ⁻¹ ≫ (cl ▷ Li^* N) ≫ τ`, for the adjoint `cl : Λ_Z ⟶ Ri^! M` of `α`
(`AlgebraicGeometry.Etale.supportedClassMap`) and the tensor map `τ`. -/
theorem leftDerivedUpperStar_map_supportedTensorRight_comp_counit (i : Z ⟶ U)
    [IsClosedImmersion i] {M : DerivedCategory (Sheaf U.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (α : constantComplex Λ U ⟶ (R(i)_![ModuleCat.{u + 1} Λ]).obj ((R(i)^![Λ]).obj M))
    (N : DerivedCategory (Sheaf U.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (L((i)^*[ModuleCat.{u + 1} Λ])).map
        ((derivedTensorLeftUnitor (ModuleCat.{u + 1} Λ) U N).inv ≫
          derivedTensorHom (ModuleCat.{u + 1} Λ) α (𝟙 N) ≫ supportedTensorRight Λ i M N) ≫
      (L((i)^*[ModuleCat.{u + 1} Λ])).map
        ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) i).hom.app
          ((R(i)^![Λ]).obj (((derivedTensor (ModuleCat.{u + 1} Λ) U).obj M).obj N))) ≫
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) i).counit.app
        ((R(i)^![Λ]).obj (((derivedTensor (ModuleCat.{u + 1} Λ) U).obj M).obj N)) =
    (λ_ _).inv ≫ supportedClassMap Λ i α ▷ _ ≫ rightDerivedUpperShriekTensorMap i M N := by
  let τ : ((derivedTensor (ModuleCat.{u + 1} Λ) Z).obj ((R(i)^![Λ]).obj M)).obj
      ((L((i)^*[ModuleCat.{u + 1} Λ])).obj N) ⟶
      (R(i)^![Λ]).obj (((derivedTensor (ModuleCat.{u + 1} Λ) U).obj M).obj N) :=
    rightDerivedUpperShriekTensorMap i M N
  have hP : supportedTensorRight Λ i M N =
      ((projectionMap (ModuleCat.{u + 1} Λ) i).app ((R(i)^![Λ]).obj M)).app N ≫
        (R(i)_![ModuleCat.{u + 1} Λ]).map τ :=
    (projectionMap_app_app_comp_map_rightDerivedUpperShriekTensorMap Λ i M N).symm
  have e1 := (L((i)^*[ModuleCat.{u + 1} Λ])).congr_map
    ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) i).hom.naturality τ)
  have e2 := (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) i).counit_naturality τ
  have e3 := (L((i)^*[ModuleCat.{u + 1} Λ])).congr_map
    (projectionMap_app_app_comp_rightDerivedLowerShriekIsoRightDerivedLowerStar Λ i
      ((R(i)^![Λ]).obj M) N)
  have e4 := map_rightDerivedLowerStarProjectionMap_comp_counit (ModuleCat.{u + 1} Λ) i
    ((R(i)^![Λ]).obj M) N
  have e5 := leftDerivedUpperStar_map_comp_counit_eq_supportedClassMap Λ i α
  have e8 : (leftDerivedUpperStarConstantComplexIso Λ i).hom =
      (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) i).hom :=
    leftDerivedUpperStarOplaxMonoidal_η (ModuleCat.{u + 1} Λ) i
  dsimp only [Functor.comp_map, Functor.id_map, Functor.comp_obj, Functor.id_obj,
    Functor.whiskeringLeft₂_obj_obj_obj_obj_obj] at e4
  simp only [Functor.map_comp] at e1 e3
  rw [hP]
  simp only [Functor.map_comp, Category.assoc]
  have tail : (L((i)^*[ModuleCat.{u + 1} Λ])).map ((R(i)_![ModuleCat.{u + 1} Λ]).map τ) ≫
      (L((i)^*[ModuleCat.{u + 1} Λ])).map
        ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) i).hom.app
          ((R(i)^![Λ]).obj (((derivedTensor (ModuleCat.{u + 1} Λ) U).obj M).obj N))) ≫
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) i).counit.app
        ((R(i)^![Λ]).obj (((derivedTensor (ModuleCat.{u + 1} Λ) U).obj M).obj N)) =
      (L((i)^*[ModuleCat.{u + 1} Λ])).map
        ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) i).hom.app
          (((derivedTensor (ModuleCat.{u + 1} Λ) Z).obj ((R(i)^![Λ]).obj M)).obj
            ((L((i)^*[ModuleCat.{u + 1} Λ])).obj N))) ≫
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) i).counit.app
        (((derivedTensor (ModuleCat.{u + 1} Λ) Z).obj ((R(i)^![Λ]).obj M)).obj
            ((L((i)^*[ModuleCat.{u + 1} Λ])).obj N)) ≫ τ := by
    rw [reassoc_of% e1, e2]
  rw [tail, reassoc_of% e3, reassoc_of% e4]
  have e6' : (L((i)^*[ModuleCat.{u + 1} Λ])).map (α ▷ N) ≫
      (L((i)^*[ModuleCat.{u + 1} Λ])).map
        ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) i).hom.app
          ((R(i)^![Λ]).obj M) ▷ N) ≫
      ((leftDerivedUpperStarTensorComparison (ModuleCat.{u + 1} Λ) i).app
        ((R((i)_*[ModuleCat.{u + 1} Λ])).obj ((R(i)^![Λ]).obj M))).app N ≫
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) i).counit.app
        ((R(i)^![Λ]).obj M) ▷ (L((i)^*[ModuleCat.{u + 1} Λ])).obj N =
      ((leftDerivedUpperStarTensorComparison (ModuleCat.{u + 1} Λ) i).app
        (constantComplex Λ U)).app N ≫
      ((leftDerivedUpperStarConstantComplexIso Λ i).hom ≫ supportedClassMap Λ i α) ▷
        (L((i)^*[ModuleCat.{u + 1} Λ])).obj N := by
    rw [← e5, ← Functor.map_comp_assoc, ← comp_whiskerRight]
    have := NatTrans.congr_app
      ((leftDerivedUpperStarTensorComparison (ModuleCat.{u + 1} Λ) i).naturality
        (α ≫ (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) i).hom.app
          ((R(i)^![Λ]).obj M))) N
    simp only [NatTrans.comp_app] at this
    conv_rhs => rw [← Functor.map_comp_assoc, comp_whiskerRight]
    exact (reassoc_of% this) _
  have e7' : (L((i)^*[ModuleCat.{u + 1} Λ])).map
        (derivedTensorLeftUnitor (ModuleCat.{u + 1} Λ) U N).inv ≫
      ((leftDerivedUpperStarTensorComparison (ModuleCat.{u + 1} Λ) i).app
        (constantComplex Λ U)).app N ≫
      (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) i).hom ▷
        (L((i)^*[ModuleCat.{u + 1} Λ])).obj N = (λ_ _).inv :=
    leftDerivedUpperStarTensorComparison_leftUnitor_inv (ModuleCat.{u + 1} Λ) i N
  rw [derivedTensorHom_eq_tensorHom, tensorHom_id, derivedTensor_map_app, reassoc_of% e6', e8,
    comp_whiskerRight_assoc, reassoc_of% e7']

/-- **The adjoint of a cup product through the class tensor map.** The adjoint of `α ∪ β`
(`AlgebraicGeometry.Etale.supportedClassMap_cupWithSupports`) is the adjoint of the restriction
of `β` to `Z₁` followed by `Rj^!` of `λ⁻¹ ≫ (cl_α ▷ -) ≫ τ`, `cl_α` the adjoint of `α`. -/
theorem supportedClassMap_cupWithSupports_eq_tensorMap {Z₁ Z₂ Z' : Scheme.{u}}
    (i₁ : Z₁ ⟶ U) (i₂ : Z₂ ⟶ U) (i : Z' ⟶ U) (j : Z' ⟶ Z₁) (g : Z' ⟶ Z₂)
    [IsClosedImmersion i₁] [IsClosedImmersion i₂] [IsClosedImmersion i] [IsClosedImmersion j]
    (hg : IsPullback g j i₂ i₁) (hi : j ≫ i₁ = i)
    (h : Set.range i.base = Set.range i₁.base ∩ Set.range i₂.base)
    {M N : DerivedCategory (Sheaf U.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (L' : DerivedCategory (Sheaf Z₁.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (τ : (L((i₁)^*[ModuleCat.{u + 1} Λ])).obj N ≅ L')
    (Δ : constantComplex Λ U ⟶
      ((derivedTensor (ModuleCat.{u + 1} Λ) U).obj (constantComplex Λ U)).obj
        (constantComplex Λ U))
    (hΔ : Δ ≫ (derivedTensorLeftUnitor (ModuleCat.{u + 1} Λ) U _).hom = 𝟙 _)
    (α : constantComplex Λ U ⟶
      (R(i₁)_![ModuleCat.{u + 1} Λ]).obj ((R(i₁)^![Λ]).obj M))
    (β : constantComplex Λ U ⟶
      (R(i₂)_![ModuleCat.{u + 1} Λ]).obj ((R(i₂)^![Λ]).obj N)) :
    supportedClassMap Λ i (cupWithSupports Λ i₁ i₂ i h Δ α β) =
      supportedClassMap Λ j (restrictSupportedClass Λ i₁ i₂ j g hg
          (leftDerivedUpperStarConstantComplexIso Λ i₁).inv τ β) ≫
        (R(j)^![Λ]).map (τ.inv ≫ (λ_ _).inv ≫ supportedClassMap Λ i₁ α ▷ _ ≫
          rightDerivedUpperShriekTensorMap i₁ M N) ≫
        (rightDerivedUpperShriekCompIsoOfEq Λ i₁ j i hi).hom.app
          (((derivedTensor (ModuleCat.{u + 1} Λ) U).obj M).obj N) := by
  rw [supportedClassMap_cupWithSupports Λ i₁ i₂ i j g hg hi h L' τ Δ hΔ α β,
    ← leftDerivedUpperStar_map_supportedTensorRight_comp_counit, Category.assoc]

end Bridge

end AlgebraicGeometry.Etale
