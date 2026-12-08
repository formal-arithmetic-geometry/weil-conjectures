/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.KInjective
public import WeilConjectures.SixFunctors.Etale.Derived.FrobeniusCorrespondenceOperator
public import WeilConjectures.SixFunctors.Etale.Derived.GlobalSections
public import WeilConjectures.SixFunctors.Etale.UpperLowerStar.GlobalSections
import WeilConjectures.AlgebraicGeometry.DerivedLerayComp
import WeilConjectures.SixFunctors.Etale.Derived.LowerShriekCompIsoUnit
import WeilConjectures.SixFunctors.Etale.Derived.UpperLowerStarAdjunctionCompat

/-!
# Operators of correspondences on K-injective complexes over a proper base

Let `a : X ⟶ s` be proper, `h : X ⟶ X` a proper endomorphism over `s` and `ψ : Lh^* K ⟶ K` a
cohomological correspondence with finite coefficients `Λ`. If `K = Q(I)` for a K-injective
complex `I` and the adjoint `K ⟶ Rh_* K` of `ψ` is given by a chain map `φ : I ⟶ h_* I`, then the
operator `T(ψ) = RΓ_c(X, ψ) ∘ h^♯` on `RΓ_c(X, K)` is the chain map
```
Γ(X, I) --Γ(φ)--> Γ(X, h_* I) = Γ(X, I),
```
through an isomorphism `RΓ_c(X, K) ≅ Q(Γ(X, I))`.

## Main statements

- `AlgebraicGeometry.Etale.exists_correspondenceOperator_comp_eq_of_isKInjective`

## Implementation details

Write `h^♯` as `Ra_!` of the unit of `Lh^* ⊣ Rh_*` followed by `Ra_! Rh_* ≅ Ra_! Rh_! ≅ Ra_!`.
For proper `a`, forgetting supports `Ra_! ≅ Ra_*` is compatible with the composition
isomorphisms (`AlgebraicGeometry.Etale.rightDerivedLowerShriekCompIso_hom_app_comp_isoRightDerivedLowerStar`),
so that `T(ψ)` becomes the composite `RΓ(s, Ra_* K) → RΓ(s, Ra_* Rh_* K) ≅ RΓ(s, Ra_* K)`;
through the Leray isomorphism `RΓ(s, Ra_* -) ≅ RΓ(X, -)` and the computation of right derived
functors on K-injective complexes it is `Γ(φ)` followed by `Γ(X, h_* -) ≅ Γ(X, -)`.
-/

@[expose] public section

namespace CategoryTheory.Functor

variable {C D E : Type*} [Category C] [Category D] [Category E] [Abelian C] [Abelian D]
  [Abelian E] [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory E]
  [Abelian.HasKInjectiveResolutions C] [Abelian.HasKInjectiveResolutions D]

/-- The isomorphisms `R(F)(Q I) ≅ Q (F I)` for K-injective complexes `I` are natural in `I`. -/
@[reassoc]
lemma rightDerivedFunctorObjQIso_hom_naturality (F : C ⥤ D) [F.Additive]
    {I J : CochainComplex C ℤ} [I.IsKInjective] [J.IsKInjective] (f : I ⟶ J) :
    F.rightDerivedFunctor.map (DerivedCategory.Q.map f) ≫ (F.rightDerivedFunctorObjQIso J).hom =
      (F.rightDerivedFunctorObjQIso I).hom ≫
        DerivedCategory.Q.map ((F.mapHomologicalComplex _).map f) := by
  have h1 := (DerivedCategory.quotientCompQhIso C).inv.naturality f
  have h2 := F.rightDerivedFunctorUnit.naturality ((HomotopyCategory.quotient C _).map f)
  have h3 : F.rightDerivedFunctor.map (DerivedCategory.Qh.map
      ((HomotopyCategory.quotient C _).map f)) ≫
        CategoryTheory.inv (F.rightDerivedFunctorUnit.app ((HomotopyCategory.quotient C _).obj J)) =
      CategoryTheory.inv (F.rightDerivedFunctorUnit.app ((HomotopyCategory.quotient C _).obj I)) ≫
        DerivedCategory.Qh.map ((HomotopyCategory.quotient D _).map
          ((F.mapHomologicalComplex _).map f)) := by
    rw [IsIso.eq_inv_comp]
    erw [← reassoc_of% h2]
    rw [IsIso.hom_inv_id, Category.comp_id]
    rfl
  simp only [rightDerivedFunctorObjQIso, Iso.trans_hom, Iso.symm_hom, mapIso_hom, asIso_inv,
    Iso.app_hom, Iso.app_inv, Category.assoc]
  erw [← Functor.map_comp_assoc, h1, Functor.map_comp_assoc, reassoc_of% h3,
    DerivedCategory.quotientCompQhIso_hom_naturality]
  rfl

/-- The composition isomorphism `Functor.rightDerivedFunctorCompIso'` attached to
`e : F ⋙ G ≅ H` is compatible with the units of the right derived functors. -/
@[reassoc]
private lemma rightDerivedFunctorUnit_comp_rightDerivedFunctorCompIso'_hom_app' (F : C ⥤ D)
    (G : D ⥤ E) {H : C ⥤ E} [F.Additive] [G.Additive] [H.Additive]
    [F.PreservesKInjectiveComplexes] (e : F ⋙ G ≅ H) (K : HomotopyCategory C (.up ℤ)) :
    G.rightDerivedFunctorUnit.app ((F.mapHomotopyCategory (.up ℤ)).obj K) ≫
        G.rightDerivedFunctor.map (F.rightDerivedFunctorUnit.app K) ≫
          (rightDerivedFunctorCompIso' F G e).hom.app (DerivedCategory.Qh.obj K) =
      DerivedCategory.Qh.map ((NatTrans.mapHomotopyCategory e.hom (.up ℤ)).app K) ≫
        H.rightDerivedFunctorUnit.app K := by
  have hcomp : (F ⋙ G).rightDerivedFunctorUnit ≫
      Functor.whiskerLeft DerivedCategory.Qh (rightDerivedFunctorCompIso F G).hom =
      rightDerivedFunctorCompUnit F G := by
    simp [rightDerivedFunctorCompIso]
  have hunit : (rightDerivedFunctorCompUnit F G).app K =
      G.rightDerivedFunctorUnit.app ((F.mapHomotopyCategory (.up ℤ)).obj K) ≫
        G.rightDerivedFunctor.map (F.rightDerivedFunctorUnit.app K) := by
    have h := (mapHomotopyCategoryCompIso (Iso.refl (F ⋙ G)) (.up ℤ)).hom_inv_id_app K
    rw [mapHomotopyCategoryCompIso_refl_hom_app, Category.id_comp] at h
    simp only [rightDerivedFunctorCompUnit, NatTrans.comp_app, Functor.whiskerRight_app,
      Functor.associator_hom_app, Functor.associator_inv_app, Functor.whiskerLeft_app,
      Category.id_comp, Category.comp_id]
    erw [h, Functor.map_id, Category.id_comp]
  have hfac : rightDerivedFunctorCompUnit F G ≫ Functor.whiskerLeft DerivedCategory.Qh
      (rightDerivedFunctorCompIso' F G e).hom =
      Functor.whiskerRight (NatTrans.mapHomotopyCategory e.hom (.up ℤ)) DerivedCategory.Qh ≫
        H.rightDerivedFunctorUnit := by
    rw [← hcomp, Category.assoc, ← Functor.whiskerLeft_comp]
    simp only [rightDerivedFunctorCompIso', Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc]
    exact rightDerivedNatTrans_fac _ _ _ _ (HomotopyCategory.quasiIso C (.up ℤ)) _
  have := NatTrans.congr_app hfac K
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app, hunit,
    Category.assoc] at this
  exact this

/-- On a K-injective complex `I`, the composition isomorphism `RG ∘ RF ≅ RH` of
`Functor.rightDerivedFunctorCompIso'` attached to `e : F ⋙ G ≅ H` is, through the isomorphisms
`R(-)(Q I) ≅ Q(- I)`, the image under `Q` of `e` at `I`. -/
lemma rightDerivedFunctorCompIso'_hom_app_rightDerivedFunctorObjQIso (F : C ⥤ D)
    (G : D ⥤ E) {H : C ⥤ E} [F.Additive] [G.Additive] [H.Additive]
    [F.PreservesKInjectiveComplexes] (e : F ⋙ G ≅ H) (I : CochainComplex C ℤ)
    [I.IsKInjective] :
    G.rightDerivedFunctor.map (F.rightDerivedFunctorObjQIso I).inv ≫
        (rightDerivedFunctorCompIso' F G e).hom.app (DerivedCategory.Q.obj I) ≫
          (H.rightDerivedFunctorObjQIso I).hom =
      (G.rightDerivedFunctorObjQIso ((F.mapHomologicalComplex _).obj I)).hom ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex e.hom _).app I) := by
  have hu := rightDerivedFunctorUnit_comp_rightDerivedFunctorCompIso'_hom_app' F G e
    ((HomotopyCategory.quotient C _).obj I)
  have hn := (rightDerivedFunctorCompIso' F G e).hom.naturality
    ((DerivedCategory.quotientCompQhIso C).hom.app I)
  have key : G.rightDerivedFunctor.map
      (F.rightDerivedFunctorUnit.app ((HomotopyCategory.quotient C _).obj I)) ≫
        (rightDerivedFunctorCompIso' F G e).hom.app
          (DerivedCategory.Qh.obj ((HomotopyCategory.quotient C _).obj I)) ≫
        CategoryTheory.inv (H.rightDerivedFunctorUnit.app ((HomotopyCategory.quotient C _).obj I)) =
      CategoryTheory.inv (G.rightDerivedFunctorUnit.app
          ((HomotopyCategory.quotient D _).obj ((F.mapHomologicalComplex _).obj I))) ≫
        DerivedCategory.Qh.map ((NatTrans.mapHomotopyCategory e.hom (.up ℤ)).app
          ((HomotopyCategory.quotient C _).obj I)) := by
    rw [IsIso.eq_inv_comp]
    erw [reassoc_of% hu]
    rw [IsIso.hom_inv_id, Category.comp_id]
  simp only [rightDerivedFunctorObjQIso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, mapIso_hom, mapIso_inv, asIso_inv, asIso_hom, Iso.app_hom, Iso.app_inv,
    Functor.map_comp, Category.assoc]
  erw [reassoc_of% hn]
  rw [← H.rightDerivedFunctor.map_comp_assoc, Iso.hom_inv_id_app]
  erw [CategoryTheory.Functor.map_id, Category.id_comp]
  erw [reassoc_of% key]
  erw [DerivedCategory.quotientCompQhIso_hom_naturality]
  rfl

end CategoryTheory.Functor

universe u

open CategoryTheory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ] {X s : Scheme.{u}} {a : X ⟶ s}
  [IsProper a] [QuasiCompact a] [HasCompactification a]

omit [Finite Λ] in
/-- The Leray isomorphisms `RΓ(S, Rf_* -) ≅ RΓ(X, -)` are compatible with the composition
isomorphism `Rf_* Rp_* ≅ Rc_*` for `p ≫ f = c`. -/
lemma rightDerivedGlobalSections_map_rightDerivedLowerStarCompIsoOfComp_hom_app
    {W Y S : Scheme.{u}} (p : W ⟶ Y) (f : Y ⟶ S) (c : W ⟶ S) (hp : p ≫ f = c)
    (M : DerivedCategory (Sheaf W.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (rightDerivedGlobalSections (ModuleCat.{u + 1} Λ) S).map
        ((rightDerivedLowerStarCompIsoOfComp _ p f c hp).hom.app M) ≫
      (rightDerivedLowerStarCompRightDerivedGlobalSectionsIso _ c).hom.app M =
    (rightDerivedLowerStarCompRightDerivedGlobalSectionsIso _ f).hom.app
        ((R((p)_*[ModuleCat.{u + 1} Λ])).obj M) ≫
      (rightDerivedLowerStarCompRightDerivedGlobalSectionsIso _ p).hom.app M := by
  subst hp
  have hc : (rightDerivedLowerStarCompIsoOfComp (ModuleCat.{u + 1} Λ) p f (p ≫ f) rfl).hom =
      (rightDerivedLowerStarComp (ModuleCat.{u + 1} Λ) p f).hom := by
    rw [rightDerivedLowerStarCompIsoOfComp, conjugateIsoEquiv_apply_hom,
      conjugateEquiv_leftDerivedUpperStarComp_hom]
    rfl
  rw [hc]
  exact derivedLeray_comp f p M

/-- For a proper `a`, the composite `Ra_! K ⟶ Ra_! Lh^* K ⟶ Ra_! K` of the pullback `h^♯` and
`Ra_!` of a correspondence `ψ : Lh^* K ⟶ K` is, through `Ra_! ≅ Ra_*`, the composite
`Ra_* K ⟶ Ra_* Rh_* K ≅ Ra_* K` of `Ra_*` of the adjoint of `ψ` and the composition
isomorphism. -/
set_option maxHeartbeats 1000000 in
lemma lowerShriekPullback_app_comp_map_comp_hom_app (h : X ⟶ X) [IsProper h] (ha : h ≫ a = a)
    {K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (ψ : L((h)^*[ModuleCat.{u + 1} Λ]).obj K ⟶ K) :
    (lowerShriekPullback Λ h ha).app K ≫ (R(a)_![ModuleCat.{u + 1} Λ]).map ψ ≫
        (rightDerivedLowerShriekIsoRightDerivedLowerStar _ a).hom.app K =
      (rightDerivedLowerShriekIsoRightDerivedLowerStar _ a).hom.app K ≫
        (R((a)_*[ModuleCat.{u + 1} Λ])).map
          ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) h).unit.app K ≫
            (R((h)_*[ModuleCat.{u + 1} Λ])).map ψ) ≫
        (rightDerivedLowerStarCompIsoOfComp _ h a a ha).hom.app K := by
  have : HasCompactification (h ≫ a) := by rw [ha]; infer_instance
  have : QuasiCompact (h ≫ a) := by rw [ha]; infer_instance
  have : IsProper (h ≫ a) := by rw [ha]; infer_instance
  have hL := rightDerivedLowerShriekCompIso_hom_app_comp_isoRightDerivedLowerStar_of_eq Λ h a a ha
    (L((h)^*[ModuleCat.{u + 1} Λ]).obj K)
  have hε : (rightDerivedLowerShriekCompIso Λ h a).inv.app (L((h)^*[ModuleCat.{u + 1} Λ]).obj K) ≫
      (rightDerivedLowerShriekCongrIso Λ ha).hom.app (L((h)^*[ModuleCat.{u + 1} Λ]).obj K) ≫
        (rightDerivedLowerShriekIsoRightDerivedLowerStar _ a).hom.app (L((h)^*[ModuleCat.{u + 1} Λ]).obj K) =
      (rightDerivedLowerShriekIsoRightDerivedLowerStar _ a).hom.app
          ((R(h)_![ModuleCat.{u + 1} Λ]).obj (L((h)^*[ModuleCat.{u + 1} Λ]).obj K)) ≫
        (R((a)_*[ModuleCat.{u + 1} Λ])).map
          ((rightDerivedLowerShriekIsoRightDerivedLowerStar _ h).hom.app (L((h)^*[ModuleCat.{u + 1} Λ]).obj K)) ≫
        (rightDerivedLowerStarCompIsoOfComp _ h a a ha).hom.app (L((h)^*[ModuleCat.{u + 1} Λ]).obj K) := by
    rw [← cancel_epi ((rightDerivedLowerShriekCongrIso Λ ha).inv.app (L((h)^*[ModuleCat.{u + 1} Λ]).obj K) ≫
      (rightDerivedLowerShriekCompIso Λ h a).hom.app (L((h)^*[ModuleCat.{u + 1} Λ]).obj K))]
    simp only [Category.assoc, Iso.hom_inv_id_app_assoc, Iso.inv_hom_id_app_assoc]
    rw [reassoc_of% hL, Iso.inv_hom_id_app, Category.comp_id]
  have hη := (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) a).hom.naturality
    ψ
  have hη' := (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) a).hom.naturality
    ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) h).inv.app (L((h)^*[ModuleCat.{u + 1} Λ]).obj K))
  have hη'' := (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) a).hom.naturality
    ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) h).unit.app K)
  have hc := (rightDerivedLowerStarCompIsoOfComp (ModuleCat.{u + 1} Λ) h a a ha).hom.naturality ψ
  simp only [Functor.comp_map] at hη hη' hη'' hc
  simp only [lowerShriekPullback, NatTrans.comp_app, Functor.leftUnitor_inv_app,
    Functor.whiskerRight_app, Functor.associator_hom_app, Functor.whiskerLeft_app,
    Category.id_comp, Category.assoc]
  sorry


/-- **The operator of a correspondence on a K-injective complex**, over a proper base: for a
proper endomorphism `h` of `X` over `s`, a K-injective complex `I` and a correspondence
`ψ : Lh^* Q(I) ⟶ Q(I)` whose adjoint `Q(I) ⟶ Rh_* Q(I) ≅ Q(h_* I)` is the image of a chain map
`φ : I ⟶ h_* I`, the operator `T(ψ)` on `RΓ_c(X, Q(I))` is, through an isomorphism
`RΓ_c(X, Q(I)) ≅ Q(Γ(X, I))`, the chain map `Γ(φ)` followed by `Γ(X, h_* I) ≅ Γ(X, I)`. -/
theorem exists_correspondenceOperator_comp_eq_of_isKInjective (h : X ⟶ X) [IsProper h]
    (ha : h ≫ a = a)
    (I : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)) ℤ) [I.IsKInjective]
    (φ : I ⟶ (((h)_*[ModuleCat.{u + 1} Λ]).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)
    (ψ : L((h)^*[ModuleCat.{u + 1} Λ]).obj (DerivedCategory.Q.obj I) ⟶ DerivedCategory.Q.obj I)
    (hψ : (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) h).unit.app
        (DerivedCategory.Q.obj I) ≫ ((h)_*[ModuleCat.{u + 1} Λ]).rightDerivedFunctor.map ψ =
      DerivedCategory.Q.map φ ≫
        (((h)_*[ModuleCat.{u + 1} Λ]).rightDerivedFunctorObjQIso I).inv) :
    ∃ e : (compactlySupportedGlobalSections (ModuleCat.{u + 1} Λ) a).obj
        (DerivedCategory.Q.obj I) ≅
        DerivedCategory.Q.obj (((Sheaf.Γ X.smallEtaleTopology (ModuleCat.{u + 1} Λ)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj I),
      correspondenceOperator Λ h ha ψ ≫ e.hom =
        e.hom ≫ DerivedCategory.Q.map
          (((Sheaf.Γ X.smallEtaleTopology (ModuleCat.{u + 1} Λ)).mapHomologicalComplex
              (ComplexShape.up ℤ)).map φ ≫
            (NatTrans.mapHomologicalComplex
              (lowerStarCompGlobalSectionsIso (ModuleCat.{u + 1} Λ) h).hom
              (ComplexShape.up ℤ)).app I) := by
  sorry

end AlgebraicGeometry.Etale
