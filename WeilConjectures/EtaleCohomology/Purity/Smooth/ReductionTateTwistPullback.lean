/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.Purity.Smooth.ExtendScalarsCohomologyPullback
public import WeilConjectures.EtaleCohomology.Purity.Smooth.ReductionTateTwist
public import WeilConjectures.EtaleCohomology.TateTwist.RootsOfUnityPullback
public import WeilConjectures.SixFunctors.Etale.Derived.UpperStarMonoidal.CompUnit
public import WeilConjectures.SixFunctors.Etale.ScalarExtension.Monoidal

/-!
# The extension of scalars of the Tate twists and the pullbacks

Let `ρ : Λ →+* Λ'` be a morphism of commutative rings of positive characteristics `n` and `n'`.
For a morphism `g : X ⟶ Y` of schemes on which `n` is invertible, this file shows that the
identifications of étale sheaves `Λ' ⊗_Λ Λ_X(d) ≅ Λ'_X(d)`, `d ∈ ℕ`
(`AlgebraicGeometry.Etale.sheafExtendScalarsTateTwistSheafIso`), are compatible with the
pullbacks along `g`
(`AlgebraicGeometry.Etale.sheafExtendScalarsTateTwistSheafIso_hom_pullback`). Each ingredient of
these identifications is:

* the power maps `μ_c ⟶ μ_a` (`AlgebraicGeometry.Scheme.upperStar_map_rootsOfUnityPow_comp`);
* the transitivity `Λ' ⊗_Λ (Λ ⊗ F) ≅ Λ' ⊗ F` of the extension of scalars
  (`AlgebraicGeometry.Etale.extendScalarsCompSheafExtendScalarsIso_hom_app_pullback`);
* hence `Λ' ⊗_Λ Λ_X(1) ≅ Λ'_X(1)`
  (`AlgebraicGeometry.Etale.sheafExtendScalarsTateSheafIso_hom_pullback`) and its version for the
  Tate sheaves pulled back from `Spec ℤ[1/n]`
  (`AlgebraicGeometry.Etale.sheafExtendScalarsUpperStarTateSheafIso_hom_pullback`);
* the tensor powers then follow from the monoidality of the commutations of the pullbacks with
  each other and with the extension of scalars
  (`CategoryTheory.MonoidalCategory.TensorInverse.app_comp_tensorPowNatMapIso_hom`).
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry

namespace Scheme

variable {X Y : Scheme.{u}}

/-- The power maps `μ_c ⟶ μ_a` are compatible with the pullbacks of the sheaves of roots of
unity. -/
@[reassoc]
lemma upperStar_map_rootsOfUnityPow_comp (g : X ⟶ Y) (a b c : ℕ) (h : c = a * b) :
    (Etale.upperStar AddCommGrpCat.{u + 1} g).map (rootsOfUnityPow a b c h) ≫
        upperStarRootsOfUnitySheafToRootsOfUnitySheaf a g =
      upperStarRootsOfUnitySheafToRootsOfUnitySheaf c g ≫ rootsOfUnityPow a b c h := by
  have h₁ := upperStarRootsOfUnitySheafToRootsOfUnitySheaf_ι a g
  have h₂ := upperStarRootsOfUnitySheafToRootsOfUnitySheaf_ι c g
  rw [← cancel_mono (X.rootsOfUnityι a)]
  simp only [Category.assoc, rootsOfUnityPow_ι]
  erw [h₁, reassoc_of% h₂]
  rw [← Functor.map_comp_assoc]
  erw [rootsOfUnityPow_ι]
  rw [Functor.map_comp, Functor.map_nsmul, CategoryTheory.Functor.map_id, Category.assoc,
    Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp]
  simp only [Preadditive.comp_nsmul, Category.comp_id]
  rfl

/-- The power maps `μ_m = μ_c ⟶ μ_a` are compatible with the pullbacks of the sheaves of
roots of unity. -/
lemma upperStar_map_eqToHom_comp_rootsOfUnityPow (g : X ⟶ Y) (m a b c : ℕ) (hm : m = c)
    (h : c = a * b) :
    (Etale.upperStar AddCommGrpCat.{u + 1} g).map
        (eqToHom (congrArg Y.rootsOfUnitySheaf hm) ≫ rootsOfUnityPow a b c h) ≫
        upperStarRootsOfUnitySheafToRootsOfUnitySheaf a g =
      upperStarRootsOfUnitySheafToRootsOfUnitySheaf m g ≫
        eqToHom (congrArg X.rootsOfUnitySheaf hm) ≫ rootsOfUnityPow a b c h := by
  subst hm
  simpa using upperStar_map_rootsOfUnityPow_comp g a b m h

end Scheme

namespace Etale

variable {Λ Λ' : Type (u + 1)} [CommRing Λ] [CommRing Λ'] (ρ : Λ →+* Λ')

/-- The transpose of `Λ' ⊗_Λ (Λ ⊗ F) ≅ Λ' ⊗ F`
(`AlgebraicGeometry.Etale.extendScalarsCompSheafExtendScalarsIso`) is the unit of `Λ' ⊗ -`. -/
lemma unit_app_extendScalarsCompSheafExtendScalarsIso_hom_app (X : Scheme.{u})
    (M : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) :
    (extendScalarsAdjunction Λ X).unit.app M ≫
      (sheafCompose _ (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})).map
        ((sheafExtendScalarsAdjunction ρ X).unit.app _ ≫
          (sheafCompose _ (ModuleCat.restrictScalars.{u + 1} ρ)).map
            ((extendScalarsCompSheafExtendScalarsIso ρ X).hom.app M)) =
    (extendScalarsAdjunction Λ' X).unit.app M := by
  have := Adjunction.homEquiv_leftAdjointUniq_hom_app
    ((extendScalarsAdjunction Λ X).comp (Sheaf.extendScalarsAdjunction _ ρ))
    ((extendScalarsAdjunction Λ' X).ofNatIsoRight
      (NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl))) M
  rw [Adjunction.homEquiv_unit, ofNatIsoRight_unit_app''] at this
  simp only [Adjunction.comp_unit_app, Category.assoc, NatIso.ofComponents_hom_app,
    Iso.refl_hom] at this
  exact this

/-- The transpose of `g^*(Λ' ⊗_Λ F) ≅ Λ' ⊗_Λ g^* F`
(`AlgebraicGeometry.Etale.sheafExtendScalarsCompUpperStarIso`). -/
lemma unit_app_sheafExtendScalarsCompUpperStarIso_hom_app {X Y : Scheme.{u}} (g : X ⟶ Y)
    (N : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)) :
    (sheafExtendScalarsAdjunction ρ Y).unit.app N ≫
      (sheafCompose _ (ModuleCat.restrictScalars.{u + 1} ρ)).map
        ((upperStarLowerStarAdjunction _ g).unit.app ((sheafExtendScalars ρ Y).obj N) ≫
          (g)_*[ModuleCat.{u + 1} Λ'].map ((sheafExtendScalarsCompUpperStarIso ρ g).hom.app N)) =
    (upperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) g).unit.app N ≫
      (g)_*[ModuleCat.{u + 1} Λ].map
        ((sheafExtendScalarsAdjunction ρ X).unit.app ((g)^*[ModuleCat.{u + 1} Λ].obj N)) := by
  have := Adjunction.homEquiv_leftAdjointUniq_hom_app
    ((sheafExtendScalarsAdjunction ρ Y).comp (upperStarLowerStarAdjunction _ g))
    (((upperStarLowerStarAdjunction _ g).comp (sheafExtendScalarsAdjunction ρ X)).ofNatIsoRight
      (NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl))) N
  rw [Adjunction.homEquiv_unit, ofNatIsoRight_unit_app''] at this
  simp only [Adjunction.comp_unit_app, Category.assoc, NatIso.ofComponents_hom_app,
    Iso.refl_hom] at this
  exact this

/-- The identifications `Λ' ⊗_Λ (Λ ⊗ F) ≅ Λ' ⊗ F` are compatible with the pullbacks. -/
lemma extendScalarsCompSheafExtendScalarsIso_hom_app_pullback {X Y : Scheme.{u}} (g : X ⟶ Y)
    (M : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}) :
    (sheafExtendScalarsCompUpperStarIso ρ g).hom.app ((extendScalars Λ Y).obj M) ≫
        (Sheaf.extendScalars X.smallEtaleTopology ρ).map
          ((upperStarExtendScalarsIso Λ g).hom.app M) ≫
        (extendScalarsCompSheafExtendScalarsIso ρ X).hom.app ((g)^*[AddCommGrpCat.{u + 1}].obj M) =
      (g)^*[ModuleCat.{u + 1} Λ'].map ((extendScalarsCompSheafExtendScalarsIso ρ Y).hom.app M) ≫
        (upperStarExtendScalarsIso Λ' g).hom.app M := by
  let A := ((extendScalarsAdjunction Λ Y).comp (sheafExtendScalarsAdjunction ρ Y)).comp
    (upperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ') g)
  apply (A.homEquiv _ _).injective
  rw [A.homEquiv_unit, A.homEquiv_unit]
  change _ ≫ ((g)_*[ModuleCat.{u + 1} Λ'] ⋙
    sheafCompose _ (ModuleCat.restrictScalars.{u + 1} ρ) ⋙
    sheafCompose _ (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})).map
      ((sheafExtendScalarsCompUpperStarIso ρ g).hom.app ((extendScalars Λ Y).obj M) ≫
        (sheafExtendScalars ρ X).map ((upperStarExtendScalarsIso Λ g).hom.app M) ≫
        (extendScalarsCompSheafExtendScalarsIso ρ X).hom.app
          ((g)^*[AddCommGrpCat.{u + 1}].obj M)) =
      _
  have hR := unit_app_upperStarExtendScalarsIso_aux Λ' g M
  have hL := unit_app_upperStarExtendScalarsIso_aux Λ g M
  have hY := unit_app_extendScalarsCompSheafExtendScalarsIso_hom_app ρ Y M
  have hX := unit_app_extendScalarsCompSheafExtendScalarsIso_hom_app ρ X
    ((g)^*[AddCommGrpCat.{u + 1}].obj M)
  have hc := unit_app_sheafExtendScalarsCompUpperStarIso_hom_app ρ g ((extendScalars Λ Y).obj M)
  have n₁ := (upperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ') g).unit.naturality
    ((extendScalarsCompSheafExtendScalarsIso ρ Y).hom.app M)
  have n₂ := (sheafExtendScalarsAdjunction ρ X).unit.naturality
    ((upperStarExtendScalarsIso Λ g).hom.app M)
  have n₁ : (extendScalarsCompSheafExtendScalarsIso ρ Y).hom.app M ≫
      (upperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ') g).unit.app
        ((extendScalars Λ' Y).obj M) =
      (upperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ') g).unit.app
        ((sheafExtendScalars ρ Y).obj ((extendScalars Λ Y).obj M)) ≫
      (g)_*[ModuleCat.{u + 1} Λ'].map
        ((g)^*[ModuleCat.{u + 1} Λ'].map
          ((extendScalarsCompSheafExtendScalarsIso ρ Y).hom.app M)) :=
    (upperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ') g).unit.naturality _
  have n₂ : (upperStarExtendScalarsIso Λ g).hom.app M ≫
      (sheafExtendScalarsAdjunction ρ X).unit.app
        ((extendScalars Λ X).obj ((g)^*[AddCommGrpCat.{u + 1}].obj M)) =
      (sheafExtendScalarsAdjunction ρ X).unit.app
        ((g)^*[ModuleCat.{u + 1} Λ].obj ((extendScalars Λ Y).obj M)) ≫
      (sheafCompose X.smallEtaleTopology (ModuleCat.restrictScalars.{u + 1} ρ)).map
        ((sheafExtendScalars ρ X).map ((upperStarExtendScalarsIso Λ g).hom.app M)) :=
    (sheafExtendScalarsAdjunction ρ X).unit.naturality _
  have hc' := congrArg (sheafCompose Y.smallEtaleTopology
    (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})).map hc
  have n₁' := congrArg (fun f ↦ (sheafCompose Y.smallEtaleTopology
    (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})).map
      ((sheafCompose Y.smallEtaleTopology (ModuleCat.restrictScalars.{u + 1} ρ)).map f)) n₁
  have n₂' := congrArg (fun f ↦ (sheafCompose Y.smallEtaleTopology
    (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})).map
      ((g)_*[ModuleCat.{u + 1} Λ].map f)) n₂
  simp only [Functor.map_comp] at hc' n₁' n₂'
  simp only [A, Adjunction.comp_unit_app, Functor.comp_map, Functor.map_comp, Category.assoc]
  have hX' := congrArg (g)_*[AddCommGrpCat.{u + 1}].map hX
  simp only [Functor.map_comp] at hX'
  set FΛ := sheafCompose Y.smallEtaleTopology
    (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})
  set rY := sheafCompose Y.smallEtaleTopology (ModuleCat.restrictScalars.{u + 1} ρ)
  have m₂ : FΛ.map ((g)_*[ModuleCat.{u + 1} Λ].map
      ((upperStarExtendScalarsIso Λ g).hom.app M)) ≫
      FΛ.map ((g)_*[ModuleCat.{u + 1} Λ].map ((sheafExtendScalarsAdjunction ρ X).unit.app
        ((extendScalars Λ X).obj ((g)^*[AddCommGrpCat.{u + 1}].obj M)))) =
      FΛ.map ((g)_*[ModuleCat.{u + 1} Λ].map ((sheafExtendScalarsAdjunction ρ X).unit.app
        ((g)^*[ModuleCat.{u + 1} Λ].obj ((extendScalars Λ Y).obj M)))) ≫
      FΛ.map (rY.map ((g)_*[ModuleCat.{u + 1} Λ'].map
        ((sheafExtendScalars ρ X).map ((upperStarExtendScalarsIso Λ g).hom.app M)))) := n₂'
  have m₁ : FΛ.map (rY.map ((extendScalarsCompSheafExtendScalarsIso ρ Y).hom.app M)) ≫
      FΛ.map (rY.map ((upperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ') g).unit.app
        ((extendScalars Λ' Y).obj M))) =
      FΛ.map (rY.map ((upperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ') g).unit.app
        ((extendScalars Λ Y ⋙ sheafExtendScalars ρ Y).obj M))) ≫
      FΛ.map (rY.map ((g)_*[ModuleCat.{u + 1} Λ'].map
        ((g)^*[ModuleCat.{u + 1} Λ'].map
          ((extendScalarsCompSheafExtendScalarsIso ρ Y).hom.app M)))) :=
    n₁'
  erw [reassoc_of% hc']
  have mL : (extendScalarsAdjunction Λ Y).unit.app M ≫
      FΛ.map ((upperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) g).unit.app
        ((extendScalars Λ Y).obj M)) ≫
      FΛ.map ((g)_*[ModuleCat.{u + 1} Λ].map ((upperStarExtendScalarsIso Λ g).hom.app M)) =
      (upperStarLowerStarAdjunction AddCommGrpCat.{u + 1} g).unit.app M ≫
      (g)_*[AddCommGrpCat.{u + 1}].map
        ((extendScalarsAdjunction Λ X).unit.app ((g)^*[AddCommGrpCat.{u + 1}].obj M)) := by
    rw [← Functor.map_comp]
    exact hL
  have mX : (g)_*[AddCommGrpCat.{u + 1}].map
        ((extendScalarsAdjunction Λ X).unit.app ((g)^*[AddCommGrpCat.{u + 1}].obj M)) ≫
      FΛ.map ((g)_*[ModuleCat.{u + 1} Λ].map ((sheafExtendScalarsAdjunction ρ X).unit.app
        ((extendScalars Λ X).obj ((g)^*[AddCommGrpCat.{u + 1}].obj M)))) ≫
      FΛ.map (rY.map ((g)_*[ModuleCat.{u + 1} Λ'].map
        ((extendScalarsCompSheafExtendScalarsIso ρ X).hom.app
          ((g)^*[AddCommGrpCat.{u + 1}].obj M)))) =
      (g)_*[AddCommGrpCat.{u + 1}].map
        ((extendScalarsAdjunction Λ' X).unit.app ((g)^*[AddCommGrpCat.{u + 1}].obj M)) :=
    hX'
  have mY : (extendScalarsAdjunction Λ Y).unit.app M ≫
      FΛ.map ((sheafExtendScalarsAdjunction ρ Y).unit.app ((extendScalars Λ Y).obj M)) ≫
      FΛ.map (rY.map ((extendScalarsCompSheafExtendScalarsIso ρ Y).hom.app M)) =
      (extendScalarsAdjunction Λ' Y).unit.app M := by
    rw [← Functor.map_comp]
    exact hY
  have mR : (extendScalarsAdjunction Λ' Y).unit.app M ≫
      FΛ.map (rY.map ((upperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ') g).unit.app
        ((extendScalars Λ' Y).obj M))) ≫
      FΛ.map (rY.map ((g)_*[ModuleCat.{u + 1} Λ'].map
        ((upperStarExtendScalarsIso Λ' g).hom.app M))) =
      (upperStarLowerStarAdjunction AddCommGrpCat.{u + 1} g).unit.app M ≫
      (g)_*[AddCommGrpCat.{u + 1}].map
        ((extendScalarsAdjunction Λ' X).unit.app ((g)^*[AddCommGrpCat.{u + 1}].obj M)) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact hR
  rw [← reassoc_of% m₂, reassoc_of% mL, mX]
  erw [← reassoc_of% m₁]
  rw [reassoc_of% mY, mR]

variable (Λ) in
/-- The comparisons `g^* Λ_Y(1) ⟶ Λ_X(1)` of the Tate sheaves are compatible with
composition. -/
lemma upperStarTateSheafToTateSheaf_comp {X Y Z : Scheme.{u}}
    (a : X ⟶ Y) (b : Y ⟶ Z) (ab : X ⟶ Z) (h : ab = a ≫ b) :
    (upperStarComp _ a b ab h).hom.app (tateSheaf Λ Z) ≫
        (a)^*[ModuleCat.{u + 1} Λ].map (upperStarTateSheafToTateSheaf Λ b) ≫
        upperStarTateSheafToTateSheaf Λ a =
      upperStarTateSheafToTateSheaf Λ ab := by
  have hc : (upperStarComp _ a b ab h).hom.app (Z.rootsOfUnitySheaf (ringChar Λ)) ≫
      (a)^*[AddCommGrpCat.{u + 1}].map
        (Scheme.upperStarRootsOfUnitySheafToRootsOfUnitySheaf (ringChar Λ) b) ≫
      Scheme.upperStarRootsOfUnitySheafToRootsOfUnitySheaf (ringChar Λ) a =
      Scheme.upperStarRootsOfUnitySheafToRootsOfUnitySheaf (ringChar Λ) ab := by
    subst h
    exact Scheme.upperStarRootsOfUnitySheafToRootsOfUnitySheaf_comp _ a b
  have := upperStarComp_hom_app_comp_upperStar_map_extendScalars Λ a b ab h _ _ _ hc
    (𝟙 (tateSheaf Λ Z))
  simpa [upperStarTateSheafToTateSheaf] using this

variable [NeZero (ringChar Λ')]

/-- The identifications `Λ' ⊗_Λ Λ_X(1) ≅ Λ'_X(1)` are compatible with the pullbacks. -/
lemma sheafExtendScalarsTateSheafIso_hom_pullback {X Y : Scheme.{u}} (g : X ⟶ Y)
    [HasInvertibleExponent Λ X] [HasInvertibleExponent Λ' X] [HasInvertibleExponent Λ Y]
    [HasInvertibleExponent Λ' Y] :
    (sheafExtendScalarsCompUpperStarIso ρ g).hom.app (tateSheaf Λ Y) ≫
        (Sheaf.extendScalars X.smallEtaleTopology ρ).map (upperStarTateSheafToTateSheaf Λ g) ≫
        (sheafExtendScalarsTateSheafIso ρ X).hom =
      (g)^*[ModuleCat.{u + 1} Λ'].map (sheafExtendScalarsTateSheafIso ρ Y).hom ≫
        upperStarTateSheafToTateSheaf Λ' g := by
  simp only [sheafExtendScalarsTateSheafIso, extendScalarsRootsOfUnityIsoTateTwistSheaf,
    upperStarTateSheafToTateSheaf, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, asIso_hom,
    Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id, Functor.map_comp]
  have hm : ringChar Λ = ringChar Λ' * (ringChar Λ / ringChar Λ') :=
    (Nat.mul_div_cancel' ((ringChar.spec Λ' _).1
      (by rw [← map_natCast ρ, ringChar.Nat.cast_ringChar, map_zero]))).symm
  have hN1 : (Sheaf.extendScalars X.smallEtaleTopology ρ).map ((extendScalars Λ X).map
      (Scheme.upperStarRootsOfUnitySheafToRootsOfUnitySheaf (ringChar Λ) g)) ≫
      (extendScalarsCompSheafExtendScalarsIso ρ X).hom.app (X.rootsOfUnitySheaf (ringChar Λ)) =
      (extendScalarsCompSheafExtendScalarsIso ρ X).hom.app _ ≫ (extendScalars Λ' X).map
        (Scheme.upperStarRootsOfUnitySheafToRootsOfUnitySheaf (ringChar Λ) g) :=
    (extendScalarsCompSheafExtendScalarsIso ρ X).hom.naturality _
  have hN2 := (upperStarExtendScalarsIso Λ' g).hom.naturality
    (eqToHom (congrArg Y.rootsOfUnitySheaf hm) ≫
      Scheme.rootsOfUnityPow (ringChar Λ') (ringChar Λ / ringChar Λ') _ rfl)
  have hi := extendScalarsCompSheafExtendScalarsIso_hom_app_pullback ρ g
    (Y.rootsOfUnitySheaf (ringChar Λ))
  have hk := congrArg (extendScalars Λ' X).map
    (Scheme.upperStar_map_eqToHom_comp_rootsOfUnityPow g _ _ _ _ hm rfl)
  simp only [Functor.comp_map, Functor.map_comp, Category.assoc] at hN2 hk
  simp only [eqToIso.hom]
  have hN1' := hN1 =≫ ((extendScalars Λ' X).map (eqToHom (congrArg X.rootsOfUnitySheaf hm)) ≫
    (extendScalars Λ' X).map
      (Scheme.rootsOfUnityPow (ringChar Λ') (ringChar Λ / ringChar Λ') _ rfl))
  simp only [Category.assoc] at hN1'
  have hi' := hi =≫ ((extendScalars Λ' X).map
      (Scheme.upperStarRootsOfUnitySheafToRootsOfUnitySheaf (ringChar Λ) g) ≫
    (extendScalars Λ' X).map (eqToHom (congrArg X.rootsOfUnitySheaf hm)) ≫
    (extendScalars Λ' X).map
      (Scheme.rootsOfUnityPow (ringChar Λ') (ringChar Λ / ringChar Λ') _ rfl))
  simp only [Category.assoc] at hi'
  rw [hN1']
  erw [hi']
  rw [reassoc_of% hN2, hk]


variable [NeZero (ringChar Λ)]

/-- The identifications `Λ' ⊗_Λ π^* Λ_S(1) ≅ π'^* Λ'_{S'}(1)` of the pulled back Tate
sheaves are compatible with the pullbacks. -/
lemma sheafExtendScalarsUpperStarTateSheafIso_hom_pullback {X Y : Scheme.{u}} (g : X ⟶ Y)
    [HasInvertibleExponent Λ X] [HasInvertibleExponent Λ' X] [HasInvertibleExponent Λ Y]
    [HasInvertibleExponent Λ' Y] :
    (sheafExtendScalarsCompUpperStarIso ρ g).hom.app
        ((toInvertibleExponentBase (Λ := Λ) Y)^*[ModuleCat.{u + 1} Λ].obj
          (tateSheaf Λ (invertibleExponentBase.{u} Λ))) ≫
      (Sheaf.extendScalars X.smallEtaleTopology ρ).map
        ((upperStarComp _ g _ _ (comp_toInvertibleExponentBase g).symm).inv.app
          (tateSheaf Λ (invertibleExponentBase.{u} Λ))) ≫
      (sheafExtendScalarsUpperStarTateSheafIso ρ X).hom =
    (g)^*[ModuleCat.{u + 1} Λ'].map (sheafExtendScalarsUpperStarTateSheafIso ρ Y).hom ≫
      (upperStarComp _ g _ _ (comp_toInvertibleExponentBase g).symm).inv.app
        (tateSheaf Λ' (invertibleExponentBase.{u} Λ')) := by
  have c₂ := upperStarTateSheafToTateSheaf_comp Λ g (toInvertibleExponentBase (Λ := Λ) Y)
    _ (comp_toInvertibleExponentBase g).symm
  have c₂' := upperStarTateSheafToTateSheaf_comp Λ' g (toInvertibleExponentBase (Λ := Λ') Y)
    _ (comp_toInvertibleExponentBase g).symm
  have hn := (sheafExtendScalarsCompUpperStarIso ρ g).hom.naturality
    (upperStarTateSheafToTateSheaf Λ (toInvertibleExponentBase (Λ := Λ) Y))
  have c₀ := sheafExtendScalarsTateSheafIso_hom_pullback ρ g
  simp only [sheafExtendScalarsUpperStarTateSheafIso, upperStarTateSheafIso, Iso.trans_hom,
    Functor.mapIso_hom, asIso_hom, Iso.symm_hom, asIso_inv, Functor.map_comp, Category.assoc]
  have d₂ : (upperStarComp _ g _ _ (comp_toInvertibleExponentBase g).symm).inv.app
      (tateSheaf Λ (invertibleExponentBase.{u} Λ)) ≫
      upperStarTateSheafToTateSheaf Λ (toInvertibleExponentBase (Λ := Λ) X) =
      (g)^*[ModuleCat.{u + 1} Λ].map
        (upperStarTateSheafToTateSheaf Λ (toInvertibleExponentBase (Λ := Λ) Y)) ≫
      upperStarTateSheafToTateSheaf Λ g := by
    rw [← c₂, Iso.inv_hom_id_app_assoc]
  have := isIso_upperStarTateSheafToTateSheaf_of_isUnit Λ'
    (toInvertibleExponentBase (Λ := Λ') Y) (isUnit_ringChar_invertibleExponentBase Λ')
  have := isIso_upperStarTateSheafToTateSheaf_of_isUnit Λ'
    (toInvertibleExponentBase (Λ := Λ') X) (isUnit_ringChar_invertibleExponentBase Λ')
  have d₂' : (g)^*[ModuleCat.{u + 1} Λ'].map
      (inv (upperStarTateSheafToTateSheaf Λ' (toInvertibleExponentBase (Λ := Λ') Y))) ≫
      (upperStarComp _ g _ _ (comp_toInvertibleExponentBase g).symm).inv.app
        (tateSheaf Λ' (invertibleExponentBase.{u} Λ')) =
      upperStarTateSheafToTateSheaf Λ' g ≫
        inv (upperStarTateSheafToTateSheaf Λ' (toInvertibleExponentBase (Λ := Λ') X)) := by
    rw [← cancel_epi ((g)^*[ModuleCat.{u + 1} Λ'].map
      (upperStarTateSheafToTateSheaf Λ' (toInvertibleExponentBase (Λ := Λ') Y))),
      ← Functor.map_comp_assoc, IsIso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp,
      ← Category.assoc, IsIso.eq_comp_inv, ← c₂', Iso.inv_hom_id_app_assoc]
  have hn' : (sheafExtendScalarsCompUpperStarIso ρ g).hom.app
      ((toInvertibleExponentBase (Λ := Λ) Y)^*[ModuleCat.{u + 1} Λ].obj
        (tateSheaf Λ (invertibleExponentBase.{u} Λ))) ≫
      (Sheaf.extendScalars X.smallEtaleTopology ρ).map ((g)^*[ModuleCat.{u + 1} Λ].map
        (upperStarTateSheafToTateSheaf Λ (toInvertibleExponentBase (Λ := Λ) Y))) =
      (g)^*[ModuleCat.{u + 1} Λ'].map ((Sheaf.extendScalars Y.smallEtaleTopology ρ).map
        (upperStarTateSheafToTateSheaf Λ (toInvertibleExponentBase (Λ := Λ) Y))) ≫
      (sheafExtendScalarsCompUpperStarIso ρ g).hom.app (tateSheaf Λ Y) := hn.symm
  have c₀' := c₀ =≫
    inv (upperStarTateSheafToTateSheaf Λ' (toInvertibleExponentBase (Λ := Λ') X))
  simp only [Category.assoc] at c₀'
  rw [← Functor.map_comp_assoc, d₂, Functor.map_comp_assoc, ← Category.assoc, hn',
    Category.assoc, c₀', d₂']

/-- **The identifications `Λ' ⊗_Λ Λ_X(d) ≅ Λ'_X(d)` are compatible with the pullbacks.** -/
lemma sheafExtendScalarsTateTwistSheafIso_hom_pullback {X Y : Scheme.{u}} (g : X ⟶ Y)
    [HasInvertibleExponent Λ X] [HasInvertibleExponent Λ' X] [HasInvertibleExponent Λ Y]
    [HasInvertibleExponent Λ' Y] (d : ℕ) :
    (sheafExtendScalarsCompUpperStarIso ρ g).hom.app (tateTwistSheaf Λ Y d) ≫
      (Sheaf.extendScalars X.smallEtaleTopology ρ).map
        ((upperStarComp _ g _ _ (comp_toInvertibleExponentBase g).symm).inv.app
          ((tateSheafTensorInverse Λ).zpow d)) ≫
      (sheafExtendScalarsTateTwistSheafIso ρ X d).hom =
    (g)^*[ModuleCat.{u + 1} Λ'].map (sheafExtendScalarsTateTwistSheafIso ρ Y d).hom ≫
      (upperStarComp _ g _ _ (comp_toInvertibleExponentBase g).symm).inv.app
        ((tateSheafTensorInverse Λ').zpow d) := by
  let β : ((toInvertibleExponentBase (Λ := Λ) Y)^*[ModuleCat.{u + 1} Λ] ⋙
      Sheaf.extendScalars Y.smallEtaleTopology ρ) ⋙ (g)^*[ModuleCat.{u + 1} Λ'] ⟶
      (toInvertibleExponentBase (Λ := Λ) X)^*[ModuleCat.{u + 1} Λ] ⋙
        Sheaf.extendScalars X.smallEtaleTopology ρ :=
    (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft _ (sheafExtendScalarsCompUpperStarIso ρ g).hom ≫
      (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight (upperStarComp _ g _ _ (comp_toInvertibleExponentBase g).symm).inv _
  have hπ := (comp_toInvertibleExponentBase (Λ := Λ) g).symm
  -- the instance search does not find the monoidality of the composite at once
  have h₁ : NatTrans.IsMonoidal ((Functor.associator
    (toInvertibleExponentBase (Λ := Λ) Y)^*[ModuleCat.{u + 1} Λ]
    (g)^*[ModuleCat.{u + 1} Λ] (sheafExtendScalars ρ X)).inv ≫ Functor.whiskerRight
    (upperStarComp (ModuleCat.{u + 1} Λ) g _ _ hπ).inv
    (sheafExtendScalars ρ X)) := inferInstance
  have h₂ : NatTrans.IsMonoidal (Functor.whiskerLeft
    (toInvertibleExponentBase (Λ := Λ) Y)^*[ModuleCat.{u + 1} Λ]
    (sheafExtendScalarsCompUpperStarIso ρ g).hom ≫ (Functor.associator
    (toInvertibleExponentBase (Λ := Λ) Y)^*[ModuleCat.{u + 1} Λ]
    (g)^*[ModuleCat.{u + 1} Λ] (sheafExtendScalars ρ X)).inv ≫ Functor.whiskerRight
    (upperStarComp (ModuleCat.{u + 1} Λ) g _ _ hπ).inv
    (sheafExtendScalars ρ X)) := NatTrans.IsMonoidal.comp _ _
  have hβ : NatTrans.IsMonoidal ((Functor.associator
    (toInvertibleExponentBase (Λ := Λ) Y)^*[ModuleCat.{u + 1} Λ]
    (sheafExtendScalars ρ Y) (g)^*[ModuleCat.{u + 1} Λ']).hom ≫ Functor.whiskerLeft
    (toInvertibleExponentBase (Λ := Λ) Y)^*[ModuleCat.{u + 1} Λ]
    (sheafExtendScalarsCompUpperStarIso ρ g).hom ≫ (Functor.associator
    (toInvertibleExponentBase (Λ := Λ) Y)^*[ModuleCat.{u + 1} Λ]
    (g)^*[ModuleCat.{u + 1} Λ] (sheafExtendScalars ρ X)).inv ≫ Functor.whiskerRight
    (upperStarComp (ModuleCat.{u + 1} Λ) g _ _ hπ).inv
    (sheafExtendScalars ρ X)) := NatTrans.IsMonoidal.comp _ _
  have hk : β.app (tateSheaf Λ (invertibleExponentBase.{u} Λ)) ≫
      (sheafExtendScalarsUpperStarTateSheafIso ρ X).hom =
      (g)^*[ModuleCat.{u + 1} Λ'].map (sheafExtendScalarsUpperStarTateSheafIso ρ Y).hom ≫
      ((upperStarComp _ g _ _ (comp_toInvertibleExponentBase g).symm).symm.app _).hom := by
    simp only [β, NatTrans.comp_app, Functor.associator_hom_app, Functor.associator_inv_app,
      Functor.whiskerLeft_app, Functor.whiskerRight_app, Category.id_comp, Category.assoc,
      Iso.symm_hom, Iso.app_hom]
    exact sheafExtendScalarsUpperStarTateSheafIso_hom_pullback ρ g
  have G := TensorInverse.app_comp_tensorPowNatMapIso_hom _ _ _ β (hβ := hβ)
    (sheafExtendScalarsUpperStarTateSheafIso ρ Y) (sheafExtendScalarsUpperStarTateSheafIso ρ X)
    _ hk d
  have G' := TensorInverse.app_comp_tensorPowNatMapIso_hom
    (toInvertibleExponentBase (Λ := Λ') Y)^*[ModuleCat.{u + 1} Λ'] (g)^*[ModuleCat.{u + 1} Λ']
    (toInvertibleExponentBase (Λ := Λ') X)^*[ModuleCat.{u + 1} Λ']
    (upperStarComp _ g _ _ (comp_toInvertibleExponentBase g).symm).inv
    (L := tateSheaf Λ' (invertibleExponentBase.{u} Λ')) (Iso.refl _) (Iso.refl _)
    ((upperStarComp _ g _ _ (comp_toInvertibleExponentBase g).symm).symm.app _) (by simp) d
  simp only [β, NatTrans.comp_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Category.id_comp, Category.assoc] at G
  have G'' : (TensorInverse.tensorPowNatMapIso (g)^*[ModuleCat.{u + 1} Λ']
      ((upperStarComp _ g _ _ (comp_toInvertibleExponentBase g).symm).symm.app
        (tateSheaf Λ' (invertibleExponentBase.{u} Λ'))) d).hom ≫
      (TensorInverse.tensorPowNatMapIso
          (toInvertibleExponentBase (Λ := Λ') X)^*[ModuleCat.{u + 1} Λ']
        (Iso.refl ((toInvertibleExponentBase (Λ := Λ') X)^*[ModuleCat.{u + 1} Λ'].obj
          (tateSheaf Λ' (invertibleExponentBase.{u} Λ')))) d).inv =
      (g)^*[ModuleCat.{u + 1} Λ'].map
        (TensorInverse.tensorPowNatMapIso
          (toInvertibleExponentBase (Λ := Λ') Y)^*[ModuleCat.{u + 1} Λ']
          (Iso.refl ((toInvertibleExponentBase (Λ := Λ') Y)^*[ModuleCat.{u + 1} Λ'].obj
            (tateSheaf Λ' (invertibleExponentBase.{u} Λ')))) d).inv ≫
      (upperStarComp _ g _ _ (comp_toInvertibleExponentBase g).symm).inv.app _ := by
    rw [← cancel_epi ((g)^*[ModuleCat.{u + 1} Λ'].map
      (TensorInverse.tensorPowNatMapIso
          (toInvertibleExponentBase (Λ := Λ') Y)^*[ModuleCat.{u + 1} Λ']
        (Iso.refl _) d).hom), ← reassoc_of% G']
    simp [← Functor.map_comp_assoc]
  change _ ≫ _ ≫ ((TensorInverse.tensorPowNatMapIso _
      (sheafExtendScalarsUpperStarTateSheafIso ρ X) d).hom ≫
      (TensorInverse.tensorPowNatMapIso _ (Iso.refl _) d).inv) =
    (g)^*[ModuleCat.{u + 1} Λ'].map ((TensorInverse.tensorPowNatMapIso _
      (sheafExtendScalarsUpperStarTateSheafIso ρ Y) d).hom ≫
      (TensorInverse.tensorPowNatMapIso _ (Iso.refl _) d).inv) ≫ _
  have G₂ := G =≫ (TensorInverse.tensorPowNatMapIso
    (toInvertibleExponentBase (Λ := Λ') X)^*[ModuleCat.{u + 1} Λ']
    (Iso.refl ((toInvertibleExponentBase (Λ := Λ') X)^*[ModuleCat.{u + 1} Λ'].obj
      (tateSheaf Λ' (invertibleExponentBase.{u} Λ')))) d).inv
  simp only [Category.assoc] at G₂
  erw [G₂, G'', Functor.map_comp_assoc]
  rfl

end Etale

end AlgebraicGeometry
