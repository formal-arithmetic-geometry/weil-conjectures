/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.Etale.Derived.Kunneth.ExternalProductMap
public import WeilConjectures.SixFunctors.Etale.Derived.Kunneth.KunnethVerdier
public import WeilConjectures.SixFunctors.Etale.Derived.UpperShriekCanonicalMapsCoherence

/-!
# Naturality of the exceptional Künneth isomorphism

The one-sided exceptional Künneth isomorphism
`Rh^!(Lq^* N ⊗ᴸ Lr^* M) ≅ Lq'^* Rg^! N ⊗ᴸ L(h ≫ r)^* M`
(`AlgebraicGeometry.Etale.rightDerivedUpperShriekDerivedTensorIso`) is natural in `M`
(`AlgebraicGeometry.Etale.rightDerivedUpperShriekDerivedTensorIso_hom_naturality_right`), and so
is the exceptional Künneth isomorphism `α : Rp_X^! M ≅ M ⊠ ω_Y`
(`AlgebraicGeometry.Etale.rightDerivedUpperShriekPullbackFstIso_hom_naturality`).
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry

open Scheme

namespace Etale

open _root_.AlgebraicGeometry.Etale.DerivedCategory

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ] {k : Type u} [Field k]
  [HasInvertibleExponent Λ (Spec (.of k))]

/-- The one-sided exceptional Künneth isomorphism
`Rh^!(Lq^* N ⊗ᴸ Lr^* M) ≅ Lq'^* Rg^! N ⊗ᴸ L(h ≫ r)^* M` is natural in `M`. -/
@[reassoc]
lemma rightDerivedUpperShriekDerivedTensorIso_hom_naturality_right {T S W P Q : Scheme.{u}}
    (b : S ⟶ Spec (.of k)) (c : W ⟶ Spec (.of k)) [LocallyOfFiniteType b] [QuasiCompact b]
    [LocallyOfFiniteType c] [QuasiCompact c] {q : P ⟶ S} {r : P ⟶ W} (sqP : IsPullback q r b c)
    (g : T ⟶ S) [HasCompactification g] [QuasiCompact g] {q' : Q ⟶ T} {h : Q ⟶ P}
    (sq : IsPullback q' h g q) [HasCompactification h] [QuasiCompact h]
    (N : _root_.DerivedCategory (Sheaf S.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    {M M' : _root_.DerivedCategory (Sheaf W.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (m : M ⟶ M') :
    (R(h)^![Λ]).map (((derivedTensor (ModuleCat.{u + 1} Λ) P).obj
        ((L((q)^*[ModuleCat.{u + 1} Λ])).obj N)).map ((L((r)^*[ModuleCat.{u + 1} Λ])).map m)) ≫
      (rightDerivedUpperShriekDerivedTensorIso Λ b c sqP g sq N M').hom =
    (rightDerivedUpperShriekDerivedTensorIso Λ b c sqP g sq N M).hom ≫
      ((derivedTensor (ModuleCat.{u + 1} Λ) Q).obj ((L((q')^*[ModuleCat.{u + 1} Λ])).obj
        ((R(g)^![Λ]).obj N))).map ((L((h ≫ r)^*[ModuleCat.{u + 1} Λ])).map m) := by
  have hπ (A : _root_.DerivedCategory (Sheaf Q.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
      (B : _root_.DerivedCategory (Sheaf P.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
      IsIso (((projectionMap (ModuleCat.{u + 1} Λ) h).app A).app B) := inferInstance
  have hτ : ((derivedTensor (ModuleCat.{u + 1} Λ) Q).obj
        ((R(h)^![Λ]).obj ((L((q)^*[ModuleCat.{u + 1} Λ])).obj N))).map
          ((L((h)^*[ModuleCat.{u + 1} Λ])).map ((L((r)^*[ModuleCat.{u + 1} Λ])).map m)) ≫
      lowerShriekRightAdjointTensorMapOfDerivedTensor (rightDerivedUpperShriekAdjunction Λ h)
        ((L((q)^*[ModuleCat.{u + 1} Λ])).obj N) ((L((r)^*[ModuleCat.{u + 1} Λ])).obj M') =
      lowerShriekRightAdjointTensorMapOfDerivedTensor (rightDerivedUpperShriekAdjunction Λ h)
        ((L((q)^*[ModuleCat.{u + 1} Λ])).obj N) ((L((r)^*[ModuleCat.{u + 1} Λ])).obj M) ≫
      (R(h)^![Λ]).map (((derivedTensor (ModuleCat.{u + 1} Λ) P).obj
        ((L((q)^*[ModuleCat.{u + 1} Λ])).obj N)).map ((L((r)^*[ModuleCat.{u + 1} Λ])).map m)) :=
    @Adjunction.projectionTensorMap_naturality_right _ _ _ _ _ _ _ _ _
      (rightDerivedUpperShriekAdjunction Λ h)
      (fun M N ↦ ((projectionMap (ModuleCat.{u + 1} Λ) h).app M).app N) hπ
      (fun M _ _ φ ↦ projectionMap_app_app_naturality_right (f := h) M φ)
      ((L((q)^*[ModuleCat.{u + 1} Λ])).obj N) _ _ ((L((r)^*[ModuleCat.{u + 1} Λ])).map m)
  simp only [rightDerivedUpperShriekDerivedTensorIso, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, Iso.app_hom, Iso.app_inv, Category.assoc, Functor.comp_obj]
  rw [Iso.eq_inv_comp, asIso_hom, ← reassoc_of% hτ, asIso_inv, IsIso.hom_inv_id_assoc,
    NatTrans.naturality_assoc, ← Functor.map_comp, ← Functor.map_comp,
    ← (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) h r).inv.naturality m]
  rfl

/-- A composite `R e ≫ T ≫ E` of three maps, each natural with respect to the next, is natural. -/
private lemma map_comp_comp_naturality_aux {C D : Type*} [Category C]
    [Category D] (R : C ⥤ D) {M M' Z Z' : C} {A A' B B' : D} (f : M ⟶ M') (e : M ⟶ Z)
    (e' : M' ⟶ Z') (φ : Z ⟶ Z') (T : R.obj Z ⟶ A) (T' : R.obj Z' ⟶ A') (ψ : A ⟶ A')
    (E : A ⟶ B) (E' : A' ⟶ B') (χ : B ⟶ B') (hE : f ≫ e' = e ≫ φ)
    (hT : R.map φ ≫ T' = T ≫ ψ) (hE' : ψ ≫ E' = E ≫ χ) :
    R.map f ≫ R.map e' ≫ T' ≫ E' = (R.map e ≫ T ≫ E) ≫ χ := by
  rw [← R.map_comp_assoc, hE, R.map_comp_assoc, reassoc_of% hT, hE', Category.assoc,
    Category.assoc]

omit [Finite Λ] in
/-- The comparison `L(p)^* M ⊗ W ≅ W ⊗ L(p')^* M` along `p = p'` and the braiding is natural
in `M`. -/
lemma derivedTensor_map_eqToHom_braiding_naturality {Z X : Scheme.{u}}
    (W : _root_.DerivedCategory (Sheaf Z.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    {p p' : Z ⟶ X} (hp : p = p')
    {M M' : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (f : M ⟶ M')
    (h : (L((p)^*[ModuleCat.{u + 1} Λ])).obj M = (L((p')^*[ModuleCat.{u + 1} Λ])).obj M)
    (h' : (L((p)^*[ModuleCat.{u + 1} Λ])).obj M' =
      (L((p')^*[ModuleCat.{u + 1} Λ])).obj M') :
    ((derivedTensor (ModuleCat.{u + 1} Λ) Z).obj W).map ((L((p)^*[ModuleCat.{u + 1} Λ])).map f) ≫
      ((derivedTensor (ModuleCat.{u + 1} Λ) Z).obj W).map (eqToHom h') ≫
      (((derivedTensorBraiding (ModuleCat.{u + 1} Λ) Z).app W).app
        ((L((p')^*[ModuleCat.{u + 1} Λ])).obj M')).hom =
    (((derivedTensor (ModuleCat.{u + 1} Λ) Z).obj W).map (eqToHom h) ≫
      (((derivedTensorBraiding (ModuleCat.{u + 1} Λ) Z).app W).app
        ((L((p')^*[ModuleCat.{u + 1} Λ])).obj M)).hom) ≫
      ((derivedTensor (ModuleCat.{u + 1} Λ) Z).map ((L((p')^*[ModuleCat.{u + 1} Λ])).map f)).app
        W := by
  subst hp
  simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp]
  exact ((derivedTensorBraiding (ModuleCat.{u + 1} Λ) Z).hom.app W).naturality
    ((L((p)^*[ModuleCat.{u + 1} Λ])).map f)

/-- The exceptional Künneth isomorphism `α : Rp_X^! M ≅ M ⊠ ω_Y` as an explicit composite. -/
lemma rightDerivedUpperShriekPullbackFstIso_hom_eq {X Y : Scheme.{u}}
    (a : X ⟶ Spec (.of k)) (b : Y ⟶ Spec (.of k)) [LocallyOfFiniteType a] [QuasiCompact a]
    [HasCompactification b] [QuasiCompact b] [HasCompactification (pullback.fst a b)]
    (M : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (rightDerivedUpperShriekPullbackFstIso Λ a b M).hom =
      (R(pullback.fst a b)^![Λ]).map
        (((leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) X).inv.app M : M ⟶ _) ≫
          (derivedTensorLeftUnitor (ModuleCat.{u + 1} Λ) X
            ((L((𝟙 X)^*[ModuleCat.{u + 1} Λ])).obj M)).inv ≫
          ((derivedTensor (ModuleCat.{u + 1} Λ) X).map
            (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) a).inv).app
              ((L((𝟙 X)^*[ModuleCat.{u + 1} Λ])).obj M)) ≫
      (rightDerivedUpperShriekDerivedTensorIso Λ (𝟙 (Spec (.of k))) a
        (IsPullback.id_vert a) b (IsPullback.of_hasPullback a b).flip (𝟙_ _) M).hom ≫
      ((derivedTensor (ModuleCat.{u + 1} Λ) (pullback a b)).obj
        ((L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])).obj ((R(b)^![Λ]).obj (𝟙_ _)))).map
          (eqToHom (by rw [Category.comp_id])) ≫
      (((derivedTensorBraiding (ModuleCat.{u + 1} Λ) (pullback a b)).app
        ((L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])).obj ((R(b)^![Λ]).obj (𝟙_ _)))).app
          ((L((pullback.fst a b)^*[ModuleCat.{u + 1} Λ])).obj M)).hom := by
  simp only [rightDerivedUpperShriekPullbackFstIso, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, Iso.app_inv, Iso.trans_inv, Category.assoc]
  congr 1

/-- The exceptional Künneth isomorphism `α : Rp_X^! M ≅ M ⊠ ω_Y` is natural in `M`. -/
lemma rightDerivedUpperShriekPullbackFstIso_hom_naturality {X Y : Scheme.{u}}
    (a : X ⟶ Spec (.of k)) (b : Y ⟶ Spec (.of k)) [LocallyOfFiniteType a] [QuasiCompact a]
    [HasCompactification b] [QuasiCompact b] [HasCompactification (pullback.fst a b)]
    {M M' : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (f : M ⟶ M') :
    (R(pullback.fst a b)^![Λ]).map f ≫ (rightDerivedUpperShriekPullbackFstIso Λ a b M').hom =
      (rightDerivedUpperShriekPullbackFstIso Λ a b M).hom ≫
        externalProductMap (ModuleCat.{u + 1} Λ) a b f (𝟙 (dualizingComplex Λ b)) := by
  have hE : f ≫ ((leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) X).inv.app M' : M' ⟶ _) ≫
      (derivedTensorLeftUnitor (ModuleCat.{u + 1} Λ) X
        ((L((𝟙 X)^*[ModuleCat.{u + 1} Λ])).obj M')).inv ≫
      ((derivedTensor (ModuleCat.{u + 1} Λ) X).map
        (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) a).inv).app
          ((L((𝟙 X)^*[ModuleCat.{u + 1} Λ])).obj M') =
      (((leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) X).inv.app M : M ⟶ _) ≫
      (derivedTensorLeftUnitor (ModuleCat.{u + 1} Λ) X
        ((L((𝟙 X)^*[ModuleCat.{u + 1} Λ])).obj M)).inv ≫
      ((derivedTensor (ModuleCat.{u + 1} Λ) X).map
        (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) a).inv).app
          ((L((𝟙 X)^*[ModuleCat.{u + 1} Λ])).obj M)) ≫
      ((derivedTensor (ModuleCat.{u + 1} Λ) X).obj
        ((L((a)^*[ModuleCat.{u + 1} Λ])).obj (𝟙_ _))).map
          ((L((𝟙 X)^*[ModuleCat.{u + 1} Λ])).map f) := by
    have h₁ : f ≫ (leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) X).inv.app M' =
        (leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) X).inv.app M ≫
          (L((𝟙 X)^*[ModuleCat.{u + 1} Λ])).map f :=
      (leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) X).inv.naturality f
    have h₃ : 𝟙_ _ ◁ (L((𝟙 X)^*[ModuleCat.{u + 1} Λ])).map f ≫
        ((derivedTensor (ModuleCat.{u + 1} Λ) X).map
          (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) a).inv).app
            ((L((𝟙 X)^*[ModuleCat.{u + 1} Λ])).obj M') =
        ((derivedTensor (ModuleCat.{u + 1} Λ) X).map
          (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) a).inv).app
            ((L((𝟙 X)^*[ModuleCat.{u + 1} Λ])).obj M) ≫
        ((derivedTensor (ModuleCat.{u + 1} Λ) X).obj
          ((L((a)^*[ModuleCat.{u + 1} Λ])).obj (𝟙_ _))).map
            ((L((𝟙 X)^*[ModuleCat.{u + 1} Λ])).map f) :=
      ((derivedTensor (ModuleCat.{u + 1} Λ) X).map
        (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) a).inv).naturality
          ((L((𝟙 X)^*[ModuleCat.{u + 1} Λ])).map f)
    rw [reassoc_of% h₁, derivedTensorLeftUnitor, derivedTensorLeftUnitor,
      leftUnitor_inv_naturality_assoc, h₃, Category.assoc, Category.assoc]
  rw [rightDerivedUpperShriekPullbackFstIso_hom_eq, rightDerivedUpperShriekPullbackFstIso_hom_eq,
    externalProductMap_id_right]
  exact map_comp_comp_naturality_aux _ f _ _ _ _ _ _ _ _ _ hE
    (rightDerivedUpperShriekDerivedTensorIso_hom_naturality_right Λ _ _ _ _ _ _ f)
    (derivedTensor_map_eqToHom_braiding_naturality Λ _ (Category.comp_id _) f _ _)

/-- The exceptional Künneth isomorphism `α : Rp_X^! M ≅ M ⊠ ω_Y` is natural in `M`, in terms of its
inverse. -/
@[reassoc]
lemma externalProductMap_comp_rightDerivedUpperShriekPullbackFstIso_inv {X Y : Scheme.{u}}
    (a : X ⟶ Spec (.of k)) (b : Y ⟶ Spec (.of k)) [LocallyOfFiniteType a] [QuasiCompact a]
    [HasCompactification b] [QuasiCompact b] [HasCompactification (pullback.fst a b)]
    {M M' : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (f : M ⟶ M') :
    externalProductMap (ModuleCat.{u + 1} Λ) a b f (𝟙 (dualizingComplex Λ b)) ≫
        (rightDerivedUpperShriekPullbackFstIso Λ a b M').inv =
      (rightDerivedUpperShriekPullbackFstIso Λ a b M).inv ≫ (R(pullback.fst a b)^![Λ]).map f := by
  rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq,
    rightDerivedUpperShriekPullbackFstIso_hom_naturality]

end Etale

end AlgebraicGeometry
