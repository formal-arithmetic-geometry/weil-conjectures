/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.Purity.Smooth.ReductionKummerClassIso
public import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.MonoidalIso
public import WeilConjectures.CategoryTheory.Sites.MonoidalUnit
public import WeilConjectures.CategoryTheory.Sites.SheafComposeMonoidalPresheaf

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

namespace CategoryTheory

open Functor.LaxMonoidal

variable {C : Type*} [Category C] (J : GrothendieckTopology C)
  {A : Type*} [Category A] [MonoidalCategory A]
  {B : Type*} [Category B] [MonoidalCategory B]
  [(J.W (A := A)).IsMonoidal] [HasWeakSheafify J A]
  [(J.W (A := B)).IsMonoidal] [HasWeakSheafify J B]
  (G : A ⥤ B) [J.HasSheafCompose G] [G.LaxMonoidal]

attribute [local instance] Sheaf.monoidalCategory

/-- The adjoint under the constant sheaf adjunction of the unit `ε : 𝟙 ⟶ G_* 𝟙` of the
postcomposition of sheaves with a lax monoidal functor `G` is `ε G : 𝟙 ⟶ G 𝟙` followed by `G` of
the unit `𝟙 ⟶ Γ(𝟙)` of the constant sheaf adjunction. -/
lemma constantSheafAdj_homEquiv_ε_sheafCompose {T : C} (hT : IsTerminal T) :
    (constantSheafAdj J B hT).homEquiv (𝟙_ B) ((sheafCompose J G).obj (𝟙_ (Sheaf J A)))
        (ε (sheafCompose J G)) =
      ε G ≫ G.map ((constantSheafAdj J A hT).unit.app (𝟙_ A)) := by
  rw [Adjunction.homEquiv_unit, constantSheafAdj, Adjunction.comp_unit_app]
  erw [Adjunction.comp_unit_app]
  have h := congr_app (Sheaf.ε_sheafToPresheaf_comp_map_ε_sheafCompose J G) (Opposite.op T)
  simp only [NatTrans.comp_app] at h
  rw [ε_sheafToPresheaf_eq_toSheafify, ε_sheafToPresheaf_eq_toSheafify] at h
  simp only [sheafificationAdjunction_unit_app, constantPresheafAdj,
    Functor.constCompEvaluationObj, evaluation_obj_map, NatIso.ofComponents_hom_app,
    Iso.refl_hom]
  erw [Category.id_comp, Category.id_comp]
  exact h

end CategoryTheory

namespace ModuleCat

variable {Λ : Type (u + 1)} [CommRing Λ]

/-- The identification `Λ ⊗ ℤ/n ≅ Λ` sends `1 ⊗ 1` to `1`: its adjoint `ℤ/n ⟶ Λ` sends `1`
to `1`. -/
lemma extendScalarsAddCommGrpZModIso_hom_homEquiv {n : ℕ} (hn : (n : Λ) = 0) :
    ((extendScalarsAddCommGrpAdj Λ).homEquiv _ _ (extendScalarsAddCommGrpZModIso hn).hom).hom
      (ULift.up 1) = (1 : Λ) := by
  unfold extendScalarsAddCommGrpZModIso
  simp only [Iso.symm_hom, Iso.unop_inv, Functor.FullyFaithful.preimageIso_inv,
    Coyoneda.fullyFaithful_preimage, NatIso.ofComponents_inv_app, Equiv.toIso_inv_hom_apply,
    Quiver.Hom.unop_op, Equiv.symm_trans_apply, Equiv.apply_symm_apply]
  exact (AddCommGrpCat.zmodHomEquiv _ fun a : Λ ↦
    (Nat.cast_smul_eq_nsmul Λ n a).symm.trans (by rw [hn, zero_smul])).apply_symm_apply _

end ModuleCat


namespace AlgebraicGeometry.Etale

open Scheme Functor.OplaxMonoidal Functor.LaxMonoidal

section Constant

variable {Λ Λ' : Type (u + 1)} [CommRing Λ] [CommRing Λ'] (ρ : Λ →+* Λ') (X : Scheme.{u})

/-- The unit map `𝟙 ⟶ Res 𝟙` of the extension of scalars of sheaves of modules, the adjoint of its
unit comparison, is the unit of the lax monoidal restriction of scalars. -/
lemma sheafExtendScalarsAdjunction_homEquiv_η :
    (Sheaf.extendScalarsAdjunction X.smallEtaleTopology ρ).homEquiv _ _
        (η (Sheaf.extendScalars X.smallEtaleTopology ρ)) =
      ε (Sheaf.restrictScalars X.smallEtaleTopology ρ) :=
  Equiv.apply_symm_apply _ _

/-- The unit map `Λ_X ⟶ Res Λ'_X` of the extension of scalars along `ρ`, read on global sections
through the constant sheaf adjunction, is `ρ` followed by the unit `Λ' ⟶ Γ(X, Λ'_X)`. -/
lemma constantSheafAdj_homEquiv_sheafExtendScalarsAdjunction_homEquiv_η :
    (constantSheafAdj X.smallEtaleTopology (ModuleCat.{u + 1} Λ) terminalIsTerminal).homEquiv _ _
        ((Sheaf.extendScalarsAdjunction X.smallEtaleTopology ρ).homEquiv (𝟙_ _) (𝟙_ _)
          (η (Sheaf.extendScalars X.smallEtaleTopology ρ))) =
      ε (ModuleCat.restrictScalars.{u + 1} ρ) ≫ (ModuleCat.restrictScalars ρ).map
        ((constantSheafAdj X.smallEtaleTopology (ModuleCat.{u + 1} Λ')
          terminalIsTerminal).unit.app (𝟙_ _)) := by
  rw [sheafExtendScalarsAdjunction_homEquiv_η]
  exact constantSheafAdj_homEquiv_ε_sheafCompose _ _ _

variable {X} in
/-- The adjoint `ℤ/n ⟶ Γ(X, M)` of a morphism `Λ ⊗ ℤ/n ⟶ M` read through
`Λ ⊗ ℤ/n ≅ Λ_X` is obtained from the adjoint `Λ ⟶ Γ(X, M)` through `Λ ⊗ ℤ/n ≅ Λ`. -/
lemma homEquiv_extendScalarsConstantZModIso_hom_comp {n : ℕ} (hn : (n : Λ) = 0)
    {M : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)}
    (g : (constantSheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)).obj (ModuleCat.of Λ Λ) ⟶ M) :
    ((constantSheafAdj X.smallEtaleTopology AddCommGrpCat.{u + 1} terminalIsTerminal).comp
        (extendScalarsAdjunction Λ X)).homEquiv _ _
        ((extendScalarsConstantZModIso X hn).hom ≫ g) =
      (ModuleCat.extendScalarsAddCommGrpAdj Λ).homEquiv _ _
        ((ModuleCat.extendScalarsAddCommGrpZModIso hn).hom ≫
          (constantSheafAdj X.smallEtaleTopology (ModuleCat.{u + 1} Λ)
            terminalIsTerminal).homEquiv _ _ g) := by
  rw [extendScalarsConstantZModIso, Iso.trans_hom, Iso.app_hom, Category.assoc,
    constantSheafCompExtendScalarsIso, Adjunction.homEquiv_naturality_right,
    Adjunction.homEquiv_leftAdjointUniq_hom_app, ← Adjunction.homEquiv_unit,
    Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.comp_homEquiv]
  simp only [Functor.mapIso_hom, NatIso.ofComponents_hom_app, Iso.refl_hom]
  erw [Category.comp_id]
  exact congrArg ((ModuleCat.extendScalarsAddCommGrpAdj Λ).homEquiv _ _)
    ((constantSheafAdj X.smallEtaleTopology (ModuleCat.{u + 1} Λ)
      terminalIsTerminal).homEquiv_naturality_left _ _)

variable {X} in
/-- The adjoint `F ⟶ Res(Λ' ⊗ F)` of the change of coefficients `Λ ⊗ F ⟶ Res(Λ' ⊗ F)`, followed
by `Res g`, is the adjoint of `g`. -/
lemma extendScalarsAdjunction_homEquiv_extendScalarsToRestrictScalars_app_comp
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})
    {M : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ')}
    (g : (extendScalars Λ' X).obj F ⟶ M) :
    (extendScalarsAdjunction Λ X).homEquiv _ _ ((extendScalarsToRestrictScalars ρ X).app F ≫
        (Sheaf.restrictScalars X.smallEtaleTopology ρ).map g) =
      (extendScalarsAdjunction Λ' X).homEquiv _ _ g := by
  have e : (extendScalarsToRestrictScalars ρ X).app F ≫
      (Sheaf.restrictScalars X.smallEtaleTopology ρ).map g =
      (Sheaf.extendScalarsAdjunction _ ρ).homEquiv _ _
        ((extendScalarsCompSheafExtendScalarsIso ρ X).hom.app F ≫ g) := by
    rw [Adjunction.homEquiv_unit]
    simp [extendScalarsToRestrictScalars]
  rw [e]
  change ((extendScalarsAdjunction Λ X).comp (Sheaf.extendScalarsAdjunction _ ρ)).homEquiv _ _
    ((extendScalarsCompSheafExtendScalarsIso ρ X).hom.app F ≫ g) = _
  rw [Adjunction.homEquiv_naturality_right, extendScalarsCompSheafExtendScalarsIso,
    Adjunction.homEquiv_leftAdjointUniq_hom_app, ← Adjunction.homEquiv_unit,
    Adjunction.homEquiv_ofNatIsoRight_apply]
  simp


/-- **The change of coefficients of `ℤ` is the unit map**: through `Λ ⊗ ℤ ≅ Λ_X` and
`Λ' ⊗ ℤ ≅ Λ'_X`, the change of coefficients `Λ ⊗ ℤ ⟶ Res(Λ' ⊗ ℤ)` is the unit map
`Λ_X ⟶ Res Λ'_X`, the adjoint of the unit comparison of the extension of scalars along `ρ`. -/
lemma extendScalarsConstantZModIso_inv_comp_extendScalarsToRestrictScalars_app_comp :
    (extendScalarsConstantZModIso (Λ := Λ) X (n := 0) (by simp)).inv ≫
        (extendScalarsToRestrictScalars ρ X).app X.constantSheafInt ≫
        (Sheaf.restrictScalars X.smallEtaleTopology ρ).map
          (extendScalarsConstantZModIso (Λ := Λ') X (n := 0) (by simp)).hom =
      (Sheaf.extendScalarsAdjunction X.smallEtaleTopology ρ).homEquiv (𝟙_ _) (𝟙_ _)
        (η (Sheaf.extendScalars X.smallEtaleTopology ρ)) := by
  rw [Iso.inv_comp_eq]
  apply ((constantSheafAdj X.smallEtaleTopology AddCommGrpCat.{u + 1} terminalIsTerminal).comp
    (extendScalarsAdjunction Λ X)).homEquiv _ _ |>.injective
  rw [homEquiv_extendScalarsConstantZModIso_hom_comp]
  erw [constantSheafAdj_homEquiv_sheafExtendScalarsAdjunction_homEquiv_η]
  simp only [Adjunction.comp_homEquiv]
  refine (congrArg ((constantSheafAdj X.smallEtaleTopology AddCommGrpCat.{u + 1}
    terminalIsTerminal).homEquiv _ _)
      (extendScalarsAdjunction_homEquiv_extendScalarsToRestrictScalars_app_comp ρ _ _)).trans ?_
  have h := homEquiv_extendScalarsConstantZModIso_hom_comp (Λ := Λ') (X := X) (n := 0) (by simp)
    (𝟙 _)
  simp only [Category.comp_id, Adjunction.comp_homEquiv] at h
  refine h.trans ?_
  rw [Adjunction.homEquiv_id, Adjunction.homEquiv_naturality_right,
    Adjunction.homEquiv_naturality_right]
  apply (AddCommGrpCat.zmodHomEquiv _ fun a ↦ zero_nsmul a).injective
  simp only [AddCommGrpCat.zmodHomEquiv, Equiv.coe_fn_mk, AddCommGrpCat.hom_comp,
    AddMonoidHom.coe_comp, Function.comp_apply]
  erw [ModuleCat.extendScalarsAddCommGrpZModIso_hom_homEquiv,
    ModuleCat.extendScalarsAddCommGrpZModIso_hom_homEquiv]
  simp only [ModuleCat.forget₂_map, AddCommGrpCat.hom_ofHom, ModuleCat.hom_comp]
  exact (congrArg (fun x ↦ ((ModuleCat.restrictScalars ρ).map
    ((constantSheafAdj X.smallEtaleTopology (ModuleCat.{u + 1} Λ') terminalIsTerminal).unit.app
      (𝟙_ _))).hom x) ((ModuleCat.restrictScalars_η ρ 1).trans (map_one ρ))).symm

/-- **The unit comparison of the extension of scalars of sheaves**: through `Λ ⊗ ℤ ≅ Λ_X` and
`Λ' ⊗ ℤ ≅ Λ'_X`, the unit comparison `Λ' ⊗_Λ Λ_X ≅ Λ'_X` is the transitivity
`Λ' ⊗_Λ (Λ ⊗ ℤ) ≅ Λ' ⊗ ℤ`. -/
lemma sheafExtendScalars_map_extendScalarsConstantZModIso_inv_comp :
    (Sheaf.extendScalars X.smallEtaleTopology ρ).map
        (extendScalarsConstantZModIso (Λ := Λ) X (n := 0) (by simp)).inv ≫
        (extendScalarsCompSheafExtendScalarsIso ρ X).hom.app X.constantSheafInt ≫
        (extendScalarsConstantZModIso (Λ := Λ') X (n := 0) (by simp)).hom =
      η (Sheaf.extendScalars X.smallEtaleTopology ρ) := by
  apply (Sheaf.extendScalarsAdjunction X.smallEtaleTopology ρ).homEquiv _ _ |>.injective
  refine Eq.trans ?_
    (extendScalarsConstantZModIso_inv_comp_extendScalarsToRestrictScalars_app_comp ρ X)
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_unit]
  simp [extendScalarsToRestrictScalars]
end Constant


section Kummer

variable {Λ Λ' : Type (u + 1)} [CommRing Λ] [CommRing Λ'] {ρ : Λ →+* Λ'} {a : Λ}
  (hρ : Function.Surjective ρ) (ha : RingHom.ker ρ = Ideal.span {a}) (X : Scheme.{u})
  [HasInvertibleExponent Λ X]
  [HasInvertibleExponent Λ' X]

/-- **The morphism `Ψ Λ_X ⟶ Λ'_X` of the Kummer classes is the unit comparison of `Ψ`**, as soon
as the identifications `Λ_X ≅ (Λ ⊗ ℤ)[0]` and `Λ'_X ≅ (Λ' ⊗ ℤ)[0]` of the Kummer classes, pulled
back from `Spec ℤ[1/n]`, are the direct ones
(`AlgebraicGeometry.Etale.constantComplexIsoSingleFunctorExtendScalarsIntOfUnit`). -/
theorem derivedExtendScalarsConstantComplexKummerMap_eq_of_eq
    (h : constantComplexIsoSingleFunctorExtendScalarsInt X Λ =
      constantComplexIsoSingleFunctorExtendScalarsIntOfUnit X Λ)
    (h' : constantComplexIsoSingleFunctorExtendScalarsInt X Λ' =
      constantComplexIsoSingleFunctorExtendScalarsIntOfUnit X Λ') :
    derivedExtendScalarsConstantComplexKummerMap hρ ha X =
      (derivedExtendScalarsConstantComplexEtaIso hρ ha X).hom := by
  have := preservesKFlatQuasiIso_extendScalars hρ ha X
  have hP : ObjectProperty.flat ((extendScalars Λ X).obj X.constantSheafInt) :=
    ObjectProperty.prop_of_iso _ (extendScalarsConstantZModIso (Λ := Λ) X (n := 0) (by simp)).symm
      (flat_unit_sheaf X Λ)
  have hτ : ((Sheaf.extendScalarsAdjunction X.smallEtaleTopology ρ).homEquiv _ _).symm
      ((extendScalarsToRestrictScalars ρ X).app X.constantSheafInt) =
      (extendScalarsCompSheafExtendScalarsIso ρ X).hom.app X.constantSheafInt := by
    rw [Equiv.symm_apply_eq, Adjunction.homEquiv_unit]
    simp [extendScalarsToRestrictScalars]
  have hn := Functor.leftDerivedFunctorSingleFunctorIsoOfFlat_naturality
    (Sheaf.extendScalars X.smallEtaleTopology ρ) (flat_unit_sheaf X Λ) hP
    (extendScalarsConstantZModIso (Λ := Λ) X (n := 0) (by simp)).inv
  rw [derivedExtendScalarsConstantComplexKummerMap, h, h', derivedExtendScalarsAdjunction_eq,
    Adjunction.singleTranspose_derivedAdjunctionMapDerivedCategory _ hP, hτ,
    derivedExtendScalarsConstantComplexEtaIso_hom_eq]
  simp only [constantComplexIsoSingleFunctorExtendScalarsIntOfUnit, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, Functor.mapIso_hom, Functor.mapIso_inv, Category.assoc,
    (derivedExtendScalars hρ ha X).map_comp]
  erw [reassoc_of% hn]
  rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Category.assoc]
  exact congrArg (fun t ↦ _ ≫ _ ≫ (DerivedCategory.singleFunctor _ 0).map t ≫ _)
    (sheafExtendScalars_map_extendScalarsConstantZModIso_inv_comp ρ X)

end Kummer

end AlgebraicGeometry.Etale
