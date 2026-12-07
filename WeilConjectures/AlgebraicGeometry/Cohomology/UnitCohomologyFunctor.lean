/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.Cohomology.UnitCohomologyPullbackLinear
import WeilConjectures.AlgebraicGeometry.Cohomology.StructuralUnitCoefficientComposition
public import WeilConjectures.AlgebraicGeometry.Cohomology.InverseImageCoefficientComposition
import WeilConjectures.AlgebraicGeometry.Cohomology.InverseImageCohomologyComposition

/-!
# The cohomology of the structure sheaf as a functor on schemes

The Zariski cohomology `Hᵠ(X, 𝒪_X)` of the structure sheaf (the `Ext`-group from the constant
sheaf `ℤ` to the underlying abelian sheaf of `𝒪_X`) is contravariantly functorial in `X`: a
morphism `t : Y ⟶ X` induces the pullback `t^* : Hᵠ(X, 𝒪_X) ⟶ Hᵠ(Y, 𝒪_Y)`, the map induced by
the exact inverse image `t⁻¹` followed by the coefficient map `t⁻¹ 𝒪_X ⟶ 𝒪_Y`.

## Main definitions

- `AlgebraicGeometry.Scheme.Modules.unitCohomologyPullback`: the pullback `t^*`.
- `AlgebraicGeometry.Scheme.Modules.unitCohomologyFunctor`: `X ↦ Hᵠ(X, 𝒪_X)` as a functor
  `Schemeᵒᵖ ⥤ AddCommGrpCat`.

## Main statements

- `AlgebraicGeometry.Scheme.Modules.unitCohomologyPullback_comp`: `(g ≫ f)^* = g^* ∘ f^*`.
- `AlgebraicGeometry.Scheme.Modules.unitCohomologyPullback_id`: `(𝟙 X)^* = id`.

## Implementation details

The composition law reduces to `structuralUnitCoefficient_comp` and
`inverseImageCohomology_comp`. The identity law follows from the composition law: `(𝟙 X)^*` is
idempotent, and it is bijective by `unitCohomologyPullbackLinear_bijective`.

## References

* Stacks Project, Section 01F7
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules

attribute [local instance] cohomologyHasSheafify cohomologyHasExt

/-- The **pullback on the cohomology of the structure sheaf** along a morphism of schemes
`t : Y ⟶ X`: the map `Hᵠ(X, 𝒪_X) ⟶ Hᵠ(Y, 𝒪_Y)` induced by the exact inverse image `t⁻¹`
followed by the coefficient map `t⁻¹ 𝒪_X ⟶ 𝒪_Y`. -/
noncomputable def unitCohomologyPullback {X Y : Scheme.{u}} (t : Y ⟶ X) (q : ℕ) :
    H (X := X) (SheafOfModules.unit X.ringCatSheaf) q →+
      H (X := Y) (SheafOfModules.unit Y.ringCatSheaf) q :=
  (Sheaf.H.map (coeff t (SheafOfModules.unitToPushforwardObjUnit t.toRingCatSheafHom)) q).comp
    (Sheaf.H.mapFunctor (invImage t) (constIso t).symm _ q)

lemma unitCohomologyPullback_apply {X Y : Scheme.{u}} (t : Y ⟶ X) (q : ℕ)
    (x : H (X := X) (SheafOfModules.unit X.ringCatSheaf) q) :
    unitCohomologyPullback t q x =
      Sheaf.H.map (coeff t (SheafOfModules.unitToPushforwardObjUnit t.toRingCatSheafHom)) q
        (Sheaf.H.mapFunctor (invImage t) (constIso t).symm _ q x) :=
  rfl

/-- The coefficient maps `t⁻¹ 𝒪_X ⟶ 𝒪_Y` compose under the inverse-image composition
comparison. -/
lemma coeff_unitToPushforwardObjUnit_comp {X Y Z : Scheme.{u}} (g : Z ⟶ Y) (f : Y ⟶ X) :
    (invImage g).map (coeff f (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom)) ≫
        coeff g (SheafOfModules.unitToPushforwardObjUnit g.toRingCatSheafHom) =
      (invImageComp g f).hom.app
          ((SheafOfModules.toSheaf X.ringCatSheaf).obj (SheafOfModules.unit X.ringCatSheaf)) ≫
        coeff (g ≫ f) (SheafOfModules.unitToPushforwardObjUnit (g ≫ f).toRingCatSheafHom) := by
  have hu : (pullbackPushforwardAdjunction f).unit.app (SheafOfModules.unit X.ringCatSheaf) ≫
      (pushforward f).map (pullbackObjUnitIso f).hom =
        SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom := by
    exact (Adjunction.homEquiv_unit (pullbackPushforwardAdjunction f) _ _
      (pullbackObjUnitIso f).hom).symm.trans
      (SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit _)
  have h₁ : coeff f (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom) =
      coefficientUnit f (SheafOfModules.unit X.ringCatSheaf) ≫
        (SheafOfModules.toSheaf Y.ringCatSheaf).map (pullbackObjUnitIso f).hom := by
    have h := coeff_naturality f
      ((pullbackPushforwardAdjunction f).unit.app (SheafOfModules.unit X.ringCatSheaf))
      (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom) (𝟙 _) (pullbackObjUnitIso f).hom
      (by rw [Category.id_comp, hu])
    erw [CategoryTheory.Functor.map_id, Category.id_comp] at h
    exact h
  have h₂ : (invImage g).map ((SheafOfModules.toSheaf Y.ringCatSheaf).map
      (pullbackObjUnitIso f).hom) ≫
        coeff g (SheafOfModules.unitToPushforwardObjUnit g.toRingCatSheafHom) =
      coeff g ((pullbackObjUnitIso f).hom ≫
        SheafOfModules.unitToPushforwardObjUnit g.toRingCatSheafHom) := by
    have h := coeff_naturality g ((pullbackObjUnitIso f).hom ≫
      SheafOfModules.unitToPushforwardObjUnit g.toRingCatSheafHom)
      (SheafOfModules.unitToPushforwardObjUnit g.toRingCatSheafHom) (pullbackObjUnitIso f).hom
      (𝟙 _) (by
      rw [CategoryTheory.Functor.map_id, Category.comp_id])
    erw [CategoryTheory.Functor.map_id, Category.comp_id] at h
    exact h
  rw [h₁, Functor.map_comp, Category.assoc, h₂]
  exact structuralUnitCoefficient_comp g f

/-- The pullback on the cohomology of the structure sheaf is compatible with composition:
`(g ≫ f)^* = g^* ∘ f^*`. -/
theorem unitCohomologyPullback_comp {X Y Z : Scheme.{u}} (g : Z ⟶ Y) (f : Y ⟶ X) (q : ℕ)
    (x : H (X := X) (SheafOfModules.unit X.ringCatSheaf) q) :
    unitCohomologyPullback (g ≫ f) q x =
      unitCohomologyPullback g q (unitCohomologyPullback f q x) := by
  let F := (SheafOfModules.toSheaf X.ringCatSheaf).obj (SheafOfModules.unit X.ringCatSheaf)
  let y := Sheaf.H.mapFunctor (invImage f) (constIso f).symm F q x
  rw [unitCohomologyPullback_apply, unitCohomologyPullback_apply, unitCohomologyPullback_apply,
    ← inverseImageCohomology_comp g f F q x, Sheaf.H.mapFunctor_map,
    ← Sheaf.H.map_comp_apply, ← Sheaf.H.map_comp_apply, coeff_unitToPushforwardObjUnit_comp]
  rfl

/-- The pullback along the identity is the identity. -/
theorem unitCohomologyPullback_id (X : Scheme.{u}) (q : ℕ)
    (x : H (X := X) (SheafOfModules.unit X.ringCatSheaf) q) :
    unitCohomologyPullback (𝟙 X) q x = x := by
  have hbij : Function.Bijective (unitCohomologyPullback (𝟙 X) q) := by
    have h := unitCohomologyPullbackLinear_bijective X.toSpecΓ X.toSpecΓ (𝟙 X)
      (Category.id_comp _) (SheafOfModules.unit X.ringCatSheaf) (Iso.refl _) q
    rwa [Iso.refl_hom, Category.id_comp] at h
  apply hbij.1
  rw [← unitCohomologyPullback_comp, Category.comp_id]

/-- The **cohomology of the structure sheaf** `X ↦ Hᵠ(X, 𝒪_X)`, as a functor
`Schemeᵒᵖ ⥤ AddCommGrpCat` with the pullback maps `unitCohomologyPullback`. -/
noncomputable def unitCohomologyFunctor (q : ℕ) : Scheme.{u}ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj X := AddCommGrpCat.of (H (X := X.unop) (SheafOfModules.unit X.unop.ringCatSheaf) q)
  map t := AddCommGrpCat.ofHom (unitCohomologyPullback t.unop q)
  map_id X := by
    ext x
    exact unitCohomologyPullback_id X.unop q x
  map_comp f g := by
    ext x
    exact unitCohomologyPullback_comp g.unop f.unop q x

end AlgebraicGeometry.Scheme.Modules
