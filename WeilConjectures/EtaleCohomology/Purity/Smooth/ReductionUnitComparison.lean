/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.Purity.Smooth.ReductionKummerClassIso
public import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.MonoidalIso

/-!
# The unit comparison of the reduction of coefficients

Let `ρ : Λ →+* Λ'` be a surjective morphism of commutative rings with principal kernel and
`Ψ = - ⊗ᴸ_Λ Λ'` the derived extension of scalars, the left derived functor of the strong monoidal
extension of scalars `F` of étale sheaves. The unit comparison `Ψ Λ_X ≅ Λ'_X` of the monoidal
functor `Ψ` (`AlgebraicGeometry.Etale.derivedExtendScalarsConstantComplexEtaIso`) is computed by
`F` on the unit sheaf placed in degree zero
(`AlgebraicGeometry.Etale.derivedExtendScalarsConstantComplexEtaIso_hom_eq`).
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Functor


namespace AlgebraicGeometry.Etale

open Scheme Functor.OplaxMonoidal Functor.LaxMonoidal

section Unit

variable {A : Type*} [Category.{u + 1} A] [Abelian A] [IsGrothendieckAbelian.{u + 1} A]
  [MonoidalCategory A] [MonoidalPreadditive A] [SymmetricCategory A] [MonoidalClosed A]
  [Abelian.HasFunctorialFlatResolution A] {X : Scheme.{u}}

/-- The inverse of the identification `𝟙[0] ≅ 𝟙` of the unit of `D(X_ét)`. -/
lemma singleFunctorObjUnitIso_inv_eq :
    (singleFunctorObjUnitIso A X).inv =
      ε DerivedCategory.Qh ≫ (singleFunctorObjIsoQh (𝟙_ (Sheaf X.smallEtaleTopology A))).inv := by
  have h : ε (HomotopyCategory.quotient (Sheaf X.smallEtaleTopology A) (.up ℤ)) = 𝟙 _ := rfl
  simp [singleFunctorObjUnitIso, h]

/-- The identification `𝟙[0] ≅ 𝟙` of the unit of `D(X_ét)`, followed by `𝟙 ≅ Qh 𝟙`. -/
lemma singleFunctorObjUnitIso_hom_comp_ε :
    (singleFunctorObjUnitIso A X).hom ≫ ε DerivedCategory.Qh =
      (singleFunctorObjIsoQh (𝟙_ (Sheaf X.smallEtaleTopology A))).hom := by
  rw [← cancel_epi (singleFunctorObjUnitIso A X).inv, Iso.inv_hom_id_assoc,
    singleFunctorObjUnitIso_inv_eq, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end Unit

variable {Λ Λ' : Type (u + 1)} [CommRing Λ] [CommRing Λ'] {ρ : Λ →+* Λ'} {a : Λ}
  (hρ : Function.Surjective ρ) (ha : RingHom.ker ρ = Ideal.span {a}) (X : Scheme.{u})

/-- The unit sheaf of `X_ét` is flat. -/
lemma flat_unit_sheaf (Γ : Type (u + 1)) [CommRing Γ] :
    ObjectProperty.flat (𝟙_ (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Γ))) :=
  ObjectProperty.flat_of_tensorIso (λ_ _)

/-- Two naturality squares, in an arbitrary situation `Q ≅ q ⋙ Qh` and `sing ≅ singCx ⋙ Q`. -/
private lemma map_comp_hom_app_comp_map_comp_inv_app_aux {S Cx K D : Type*} [Category* S]
    [Category* Cx] [Category* K] [Category* D] (q : Cx ⥤ K) (Qh : K ⥤ D) (Q : Cx ⥤ D)
    (e : q ⋙ Qh ≅ Q) (sing : S ⥤ D) (singCx : S ⥤ Cx) (s : sing ≅ singCx ⋙ Q) {A : K}
    {M : Cx} {P P' : S} (g : A ⟶ q.obj M) (f : M ⟶ singCx.obj P) (t : P ⟶ P') :
    Qh.map g ≫ e.hom.app M ≫ Q.map f ≫ s.inv.app P ≫ sing.map t ≫ s.hom.app P' ≫
        e.inv.app (singCx.obj P') =
      Qh.map (g ≫ q.map (f ≫ singCx.map t)) := by
  simp

/-- **The unit comparison of `Ψ` is computed in degree zero**: through the identifications of the
units with the unit sheaves placed in degree zero, the unit comparison `Ψ Λ_X ≅ Λ'_X` is
`Ψ(𝟙[0]) ≅ (F 𝟙)[0]` followed by the unit comparison `F 𝟙 ≅ 𝟙` of the extension of scalars of
sheaves. -/
theorem derivedExtendScalarsConstantComplexEtaIso_hom_eq :
    haveI := preservesKFlatQuasiIso_extendScalars hρ ha X
    (derivedExtendScalarsConstantComplexEtaIso hρ ha X).hom =
      (derivedExtendScalars hρ ha X).map (singleFunctorObjUnitIso (ModuleCat.{u + 1} Λ) X).inv ≫
        ((Sheaf.extendScalars X.smallEtaleTopology ρ).leftDerivedFunctorSingleFunctorIsoOfFlat
          (flat_unit_sheaf X Λ)).hom ≫
        (DerivedCategory.singleFunctor _ 0).map (η (Sheaf.extendScalars X.smallEtaleTopology ρ)) ≫
        (singleFunctorObjUnitIso (ModuleCat.{u + 1} Λ') X).hom := by
  have := preservesKFlatQuasiIso_extendScalars hρ ha X
  have := DerivedCategory.isIso_ε_Qh (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ'))
  have hη := (Sheaf.extendScalars X.smallEtaleTopology ρ).leftDerivedFunctorMonoidal_η
  rw [← cancel_mono (ε DerivedCategory.Qh)]
  set L := (Sheaf.extendScalars X.smallEtaleTopology ρ).leftDerivedFunctor
  have e3 : ((Sheaf.extendScalars X.smallEtaleTopology ρ).leftDerivedFunctorSingleFunctorIsoOfFlat
      (flat_unit_sheaf X Λ)).hom =
      L.map (singleFunctorObjIsoQh _).hom ≫
        (Sheaf.extendScalars X.smallEtaleTopology ρ).leftDerivedFunctorCounit.app _ ≫
        DerivedCategory.Qh.map
          (((Sheaf.extendScalars X.smallEtaleTopology ρ).mapHomotopyCategoryFactors (.up ℤ)).hom.app
            _) ≫
        (DerivedCategory.quotientCompQhIso _).hom.app _ ≫
        DerivedCategory.Q.map ((HomologicalComplex.singleMapHomologicalComplex
          (Sheaf.extendScalars X.smallEtaleTopology ρ) (.up ℤ) 0).hom.app _) ≫
        (DerivedCategory.singleFunctorIsoCompQ (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ'))
          0).inv.app ((Sheaf.extendScalars X.smallEtaleTopology ρ).obj (𝟙_ _)) := by
    simp [Functor.leftDerivedFunctorSingleFunctorIsoOfFlat, singleFunctorObjIsoQh, L]
  erw [hη]
  rw [Category.assoc, Category.assoc, Category.assoc, singleFunctorObjUnitIso_hom_comp_ε,
    singleFunctorObjUnitIso_inv_eq, e3]
  change _ = L.map _ ≫ _
  simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id_map_assoc]
  congr 1
  have key : DerivedCategory.Qh.map
      (η ((Sheaf.extendScalars X.smallEtaleTopology ρ).mapHomotopyCategory (.up ℤ))) =
      DerivedCategory.Qh.map
          (((Sheaf.extendScalars X.smallEtaleTopology ρ).mapHomotopyCategoryFactors
            (.up ℤ)).hom.app _) ≫
        (DerivedCategory.quotientCompQhIso _).hom.app _ ≫
        DerivedCategory.Q.map ((HomologicalComplex.singleMapHomologicalComplex
          (Sheaf.extendScalars X.smallEtaleTopology ρ) (.up ℤ) 0).hom.app _) ≫
        (DerivedCategory.singleFunctorIsoCompQ (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ'))
          0).inv.app ((Sheaf.extendScalars X.smallEtaleTopology ρ).obj (𝟙_ _)) ≫
        (DerivedCategory.singleFunctor _ 0).map (η (Sheaf.extendScalars X.smallEtaleTopology ρ)) ≫
        (singleFunctorObjIsoQh (𝟙_ (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ')))).hom := by
    simp only [singleFunctorObjIsoQh, Iso.trans_hom, Iso.app_hom, Iso.symm_hom]
    rw [map_comp_hom_app_comp_map_comp_inv_app_aux
      (e := DerivedCategory.quotientCompQhIso (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ')))
      (s := DerivedCategory.singleFunctorIsoCompQ
        (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ')) 0)]
    rw [Functor.mapHomotopyCategoryFactors_hom_app, Category.id_comp]
    congr 1
  exact congrArg (_ ≫ ·) key

end AlgebraicGeometry.Etale
