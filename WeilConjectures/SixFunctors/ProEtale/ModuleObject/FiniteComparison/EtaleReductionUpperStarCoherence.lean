/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Colimit.IntegralReductionBaseChange
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.EtaleReadingUpperStarCoherence
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.EtaleReductionUpperStarReading
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.IntegralReductionUpperShriek

/-!
# The pullback comparisons of the étale reduction: composition and identity

Write `red_X : Dᵇc(X)⟦𝒪_E⟧ ⥤ D(X_ét, 𝒪_E ⧸ ℓⁿ)` for the reduction modulo `ℓⁿ` read on the étale
site (`ProEtale.CondensedRing.etaleReduction`) and `Lf^* ⋙ red_Z ≅ red_Y ⋙ Lf^*_{ét}` for its
pullback comparison (`ProEtale.CondensedRing.etaleReductionUpperStarIso`). This file proves that
these comparisons are compatible with the composition isomorphisms
`L(p ≫ q)^* ≅ Lq^* ⋙ Lp^*` (`ProEtale.CondensedRing.etaleReductionUpperStarIso_hom_app_comp`) and
with the identity isomorphisms `L(𝟙)^* ≅ 𝟭`
(`ProEtale.CondensedRing.etaleReductionUpperStarIso_hom_app_id`).

## Implementation details

The comparison of `red = R ⋙ ρ` is the condensed comparison of the reduction `R` followed by the
comparison of the étale reading `ρ` (`ProEtale.CondensedRing.etaleReductionUpperStarIso_eq`).
The composition law is checked on each layer: for `R` it is the coherence
`ProEtale.CondensedRing.derivedUpperStarExtendScalarsIsoCompCoherence` of the ambient comparisons,
for `ρ` it is `ProEtale.CondensedRing.finiteEtaleReadingUpperStarIso_inv_app_comp`. The identity
law follows from the composition law for `𝟙 ≫ 𝟙 = 𝟙` and the unit laws of the two pseudofunctors
of derived pullbacks, since the comparisons are invertible.
-/

@[expose] public section

universe u

open CategoryTheory Limits

open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] (E : Type) [Field E] [Algebra E (PadicAlgCl ℓ)] [Algebra ℚ_[ℓ] E]
  [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)] [FiniteDimensional ℚ_[ℓ] E] (n : ℕ)
  {X Y Z : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
  [IsSeparated X.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
  [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]

/-- **The condensed reduction comparisons are compatible with composition**: for `p : X ⟶ Y` and
`q : Y ⟶ Z`, the comparison `L(p ≫ q)^* ⋙ R ≅ R ⋙ L(p ≫ q)^*` of the reduction modulo `ℓⁿ` is the
composite of the comparisons for `q` and `p`, through the composition isomorphisms. -/
theorem boundedConstructibleUpperStarIntegersModPowReductionIso_hom_app_comp (p : X ⟶ Y)
    (q : Y ⟶ Z) (K : Dᵇc(Z.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    (boundedConstructibleUpperStarIntegersModPowReductionIso ℓ E n (p ≫ q)).hom.app K ≫
        (boundedConstructibleUpperStarComp (Profinite.integersModPowRingObj ℓ E n) ℓ p q).hom.app
          ((boundedConstructibleIntegersModPowReduction Z.left ℓ E n).obj K) =
      (boundedConstructibleIntegersModPowReduction X.left ℓ E n).map
          ((boundedConstructibleUpperStarComp (Profinite.padicIntegersRingObj ℓ E) ℓ p q).hom.app
            K) ≫
        (boundedConstructibleUpperStarIntegersModPowReductionIso ℓ E n p).hom.app
          ((boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ q).obj K) ≫
        (boundedConstructibleUpperStar (Profinite.integersModPowRingObj ℓ E n) ℓ p).map
          ((boundedConstructibleUpperStarIntegersModPowReductionIso ℓ E n q).hom.app K) := by
  have H := derivedUpperStarExtendScalarsIsoCompCoherence
    (Profinite.padicIntegersRingObjToIntegersModPow ℓ E n) p.left q.left K.obj
  ext
  simp only [ObjectProperty.FullSubcategory.comp_hom, boundedConstructibleUpperStar_map_hom,
    boundedConstructibleUpperStarIntegersModPowReductionIso_hom_app_hom]
  simp only [boundedConstructibleIntegersModPowReduction, ObjectProperty.lift_map,
    Functor.comp_map, ObjectProperty.ι_map, boundedConstructibleUpperStarComp_hom_app_hom,
    ObjectProperty.homMk_hom, ObjectProperty.lift_obj_obj, Functor.comp_obj, ObjectProperty.ι_obj,
    boundedConstructibleUpperStar_obj_obj]
  unfold integersModPowReductionUpperStarIso
  have e : derivedUpperStarExtendScalarsIso (Profinite.padicIntegersRingObjToIntegersModPow ℓ E n)
      (p ≫ q).left = derivedUpperStarExtendScalarsIso
        (Profinite.padicIntegersRingObjToIntegersModPow ℓ E n) (p.left ≫ q.left) := rfl
  exact (congrArg (fun I ↦ NatTrans.app I.hom K.obj ≫
    (leftDerivedUpperStarComp (Profinite.integersModPowRingObj ℓ E n) p.left q.left).hom.app _)
      e).trans H

/-- The inverse of the pullback comparison of the étale reduction is the inverse comparison of the
étale reading followed by the étale reading of the inverse condensed comparison. -/
lemma etaleReductionUpperStarIso_inv_app (f : X ⟶ Y)
    (K : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    (etaleReductionUpperStarIso ℓ E n f).inv.app K =
      (finiteEtaleReadingUpperStarIso ℓ E n f).inv.app
          ((boundedConstructibleIntegersModPowReduction Y.left ℓ E n).obj K) ≫
        (finiteEtaleReading ℓ E n X).map
          ((boundedConstructibleUpperStarIntegersModPowReductionIso ℓ E n f).inv.app K) := by
  rw [etaleReductionUpperStarIso_eq]
  rfl

/-- **The pullback comparisons of the étale reduction are compatible with composition**, for the
inverse comparisons `red ⋙ Lf^* ⟶ Lf^* ⋙ red`. -/
theorem etaleReductionUpperStarIso_inv_app_comp (p : X ⟶ Y) (q : Y ⟶ Z)
    (K : Dᵇc(Z.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    (etaleReductionUpperStarIso ℓ E n (p ≫ q)).inv.app K ≫
        (etaleReduction ℓ E n X).map
          ((boundedConstructibleUpperStarComp (Profinite.padicIntegersRingObj ℓ E) ℓ p q).hom.app
            K) =
      (Etale.leftDerivedUpperStarComp (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) p.left
          q.left).hom.app ((etaleReduction ℓ E n Z).obj K) ≫
        L(Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) p.left).map
          ((etaleReductionUpperStarIso ℓ E n q).inv.app K) ≫
        (etaleReductionUpperStarIso ℓ E n p).inv.app
          ((boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ q).obj K) := by
  have hγ (M : Dᵇc(Z.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
      (boundedConstructibleUpperStarIntegersModPowReductionIso ℓ E n (p ≫ q)).inv.app M ≫
          (boundedConstructibleIntegersModPowReduction X.left ℓ E n).map
            ((boundedConstructibleUpperStarComp (Profinite.padicIntegersRingObj ℓ E) ℓ p q).hom.app
              M) =
        (boundedConstructibleUpperStarComp (Profinite.integersModPowRingObj ℓ E n) ℓ p q).hom.app
            ((boundedConstructibleIntegersModPowReduction Z.left ℓ E n).obj M) ≫
          (boundedConstructibleUpperStar (Profinite.integersModPowRingObj ℓ E n) ℓ p).map
            ((boundedConstructibleUpperStarIntegersModPowReductionIso ℓ E n q).inv.app M) ≫
          (boundedConstructibleUpperStarIntegersModPowReductionIso ℓ E n p).inv.app
            ((boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ q).obj M) := by
    rw [← Iso.app_inv, Iso.inv_comp_eq, Iso.app_hom,
      reassoc_of%
        (boundedConstructibleUpperStarIntegersModPowReductionIso_hom_app_comp ℓ E n p q M)]
    simp
  have H := app_comp_map_comp_of_compCoherence
    (boundedConstructibleUpperStarComp (Profinite.padicIntegersRingObj ℓ E) ℓ p q)
    (boundedConstructibleUpperStarComp (Profinite.integersModPowRingObj ℓ E n) ℓ p q)
    (Etale.leftDerivedUpperStarComp (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) p.left
      q.left)
    (boundedConstructibleUpperStarIntegersModPowReductionIso ℓ E n p).inv
    (boundedConstructibleUpperStarIntegersModPowReductionIso ℓ E n q).inv
    (boundedConstructibleUpperStarIntegersModPowReductionIso ℓ E n (p ≫ q)).inv
    (finiteEtaleReadingUpperStarIso ℓ E n p).inv (finiteEtaleReadingUpperStarIso ℓ E n q).inv
    (finiteEtaleReadingUpperStarIso ℓ E n (p ≫ q)).inv hγ
    (finiteEtaleReadingUpperStarIso_inv_app_comp ℓ E n p q) K
  rw [etaleReductionUpperStarIso_inv_app, etaleReductionUpperStarIso_inv_app,
    etaleReductionUpperStarIso_inv_app]
  exact H

/-- **The pullback comparisons of the étale reduction are compatible with composition**: for
`p : X ⟶ Y` and `q : Y ⟶ Z`, the comparison `L(p ≫ q)^* ⋙ red ≅ red ⋙ L(p ≫ q)^*` is the
composite of the comparisons for `q` and `p`, through the composition isomorphisms. -/
theorem etaleReductionUpperStarIso_hom_app_comp (p : X ⟶ Y) (q : Y ⟶ Z)
    (K : Dᵇc(Z.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    (etaleReductionUpperStarIso ℓ E n (p ≫ q)).hom.app K ≫
        (Etale.leftDerivedUpperStarComp (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) p.left
          q.left).hom.app ((etaleReduction ℓ E n Z).obj K) =
      (etaleReduction ℓ E n X).map
          ((boundedConstructibleUpperStarComp (Profinite.padicIntegersRingObj ℓ E) ℓ p q).hom.app
            K) ≫
        (etaleReductionUpperStarIso ℓ E n p).hom.app
          ((boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ q).obj K) ≫
        L(Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) p.left).map
          ((etaleReductionUpperStarIso ℓ E n q).hom.app K) := by
  rw [← Iso.app_hom, ← Iso.eq_inv_comp, Iso.app_inv,
    reassoc_of% (etaleReductionUpperStarIso_inv_app_comp ℓ E n p q K)]
  simp [← CategoryTheory.Functor.map_comp]
/-- The composition isomorphisms of derived pullbacks are compatible with rewriting the
morphisms along equalities. -/
lemma _root_.AlgebraicGeometry.Etale.eqToHom_comp_leftDerivedUpperStarComp_hom_app
    {Λ : Type (u + 1)} [CommRing Λ] {T S R : Scheme.{u}} (g₁ : T ⟶ S)
    {g₂ g₂' : S ⟶ R} {g₁₂ g₁₂' : T ⟶ R} (e₂ : g₂ = g₂') (e₁₂ : g₁₂ = g₁₂')
    (h : g₁₂ = g₁ ≫ g₂) (h' : g₁₂' = g₁ ≫ g₂')
    (K : DerivedCategory (Sheaf R.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    eqToHom (by rw [e₁₂]) ≫ (Etale.leftDerivedUpperStarComp _ g₁ g₂ g₁₂ h).hom.app K ≫
        L(Etale.upperStar (ModuleCat.{u + 1} Λ) g₁).map (eqToHom (by rw [e₂])) =
      (Etale.leftDerivedUpperStarComp _ g₁ g₂' g₁₂' h').hom.app K := by
  subst e₂ e₁₂
  simp

/-- The pullback comparisons of the étale reduction along equal morphisms `f = f'` agree, up to
the transports along `f = f'`. -/
lemma etaleReductionUpperStarIso_hom_app_eqToHom {f f' : X ⟶ Y} (e : f = f')
    (K : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    (etaleReduction ℓ E n X).map (eqToHom (by rw [e])) ≫
        (etaleReductionUpperStarIso ℓ E n f').hom.app K =
      (etaleReductionUpperStarIso ℓ E n f).hom.app K ≫ eqToHom (by rw [e]) := by
  subst e
  simp

/-- The pullback comparisons of the étale reduction along equal morphisms `f = f'` agree, up to
the transports along `f = f'`. -/
lemma etaleReductionUpperStarIso_inv_app_eqToHom {f f' : X ⟶ Y} (e : f = f')
    (K : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    (etaleReductionUpperStarIso ℓ E n f).inv.app K ≫
        (etaleReduction ℓ E n X).map (eqToHom (by rw [e])) =
      eqToHom (by rw [e]) ≫ (etaleReductionUpperStarIso ℓ E n f').inv.app K := by
  subst e
  simp

/-- The composition isomorphism `L(𝟙 ≫ 𝟙)^* ≅ L(𝟙)^* ⋙ L(𝟙)^*` of derived étale pullbacks is
`L(𝟙)^*` applied to the inverse of the identity isomorphism `L(𝟙)^* ≅ 𝟭`. -/
lemma _root_.AlgebraicGeometry.Etale.leftDerivedUpperStarComp_id_id_hom_app
    (A : Type*) [Category.{u + 1} A] [Abelian A] [IsGrothendieckAbelian.{u + 1} A]
    [MonoidalCategory A] [MonoidalPreadditive A] [SymmetricCategory A] [MonoidalClosed A]
    [Abelian.HasFunctorialFlatResolution A] {T : Scheme.{u}}
    (K : DerivedCategory (Sheaf T.smallEtaleTopology A)) :
    (Etale.leftDerivedUpperStarComp A (𝟙 T) (𝟙 T)).hom.app K =
      eqToHom (by rw [Category.comp_id]; rfl) ≫
        L(Etale.upperStar A (𝟙 T)).map ((Etale.leftDerivedUpperStarId A T).inv.app K) := by
  have hE := Etale.leftDerivedUpperStarComp_id_right_hom_app A (𝟙 T) K
  have hEq := Etale.leftDerivedUpperStarComp_inv_app_of_eq A (𝟙 T) (𝟙 T) (𝟙 T)
    (Category.comp_id _).symm K
  rw [← cancel_mono
      (L(Etale.upperStar A (𝟙 T)).map ((Etale.leftDerivedUpperStarId A T).hom.app K)),
    Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id_app,
    CategoryTheory.Functor.map_id, Category.comp_id (eqToHom _),
    ← cancel_epi ((Etale.leftDerivedUpperStarComp A (𝟙 T) (𝟙 T)).inv.app K),
    Iso.inv_hom_id_app_assoc, ← hEq,
    ← cancel_epi ((Etale.leftDerivedUpperStarComp A (𝟙 T) (𝟙 T) (𝟙 T)
      (Category.comp_id _).symm).hom.app K),
    hE, Iso.hom_inv_id_app]

/-- The composition law of the pullback comparisons of the étale reduction for `𝟙 ≫ 𝟙`, with the
right unit law of the integral pullbacks. -/
private lemma eqToHom_comp_upperStar_map_etaleReduction_map_upperStarId_inv_app
    (K : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    eqToHom (by simp) ≫
        L(Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) (𝟙 Y.left)).map
          ((etaleReduction ℓ E n Y).map
            ((boundedConstructibleUpperStarId (Profinite.padicIntegersRingObj ℓ E) ℓ Y).inv.app
              K)) =
      (Etale.leftDerivedUpperStarComp (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n))
          (𝟙 Y.left) (𝟙 Y.left)).hom.app ((etaleReduction ℓ E n Y).obj K) ≫
        L(Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) (𝟙 Y.left)).map
          ((etaleReductionUpperStarIso ℓ E n (𝟙 Y)).inv.app K) := by
  have hc := etaleReductionUpperStarIso_inv_app_comp ℓ E n (𝟙 Y) (𝟙 Y) K
  have hC := boundedConstructibleUpperStarComp_id_right_app (Profinite.padicIntegersRingObj ℓ E) ℓ
    (𝟙 Y) K
  have hC' : (boundedConstructibleUpperStarComp (Profinite.padicIntegersRingObj ℓ E) ℓ (𝟙 Y)
      (𝟙 Y)).hom.app K = eqToHom (by rw [Category.comp_id]; rfl) ≫
        (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ (𝟙 Y)).map
          ((boundedConstructibleUpperStarId (Profinite.padicIntegersRingObj ℓ E) ℓ Y).inv.app
            K) := by
    rw [← reassoc_of% hC, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id_app,
      CategoryTheory.Functor.map_id]
    exact (Category.comp_id _).symm
  have hn := (etaleReductionUpperStarIso ℓ E n (𝟙 Y)).inv.naturality
    ((boundedConstructibleUpperStarId (Profinite.padicIntegersRingObj ℓ E) ℓ Y).inv.app K)
  dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at hn
  rw [hC', CategoryTheory.Functor.map_comp, ← Category.assoc,
    etaleReductionUpperStarIso_inv_app_eqToHom ℓ E n (Category.comp_id (𝟙 Y)), Category.assoc,
    ← hn, ← Category.assoc, ← Category.assoc, cancel_mono] at hc
  dsimp only [Over.id_left] at hc
  convert hc using 2

/-- The identity law of the pullback comparisons of the étale reduction, after `L(𝟙)^*`. -/
private lemma upperStar_map_etaleReduction_map_upperStarId_inv_app
    (K : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    L(Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) (𝟙 Y.left)).map
        ((etaleReduction ℓ E n Y).map
          ((boundedConstructibleUpperStarId (Profinite.padicIntegersRingObj ℓ E) ℓ Y).inv.app K)) =
      L(Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) (𝟙 Y.left)).map
        ((Etale.leftDerivedUpperStarId (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n))
          Y.left).inv.app ((etaleReduction ℓ E n Y).obj K) ≫
          (etaleReductionUpperStarIso ℓ E n (𝟙 Y)).inv.app K) := by
  have hc := eqToHom_comp_upperStar_map_etaleReduction_map_upperStarId_inv_app ℓ E n K
  have hE2 := Etale.leftDerivedUpperStarComp_id_id_hom_app
    (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) ((etaleReduction ℓ E n Y).obj K)
  rw [hE2, Category.assoc, ← CategoryTheory.Functor.map_comp, eqToHom_comp_iff,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at hc
  exact hc

/-- **The pullback comparison of the étale reduction along the identity** is compatible with the
identity isomorphisms `L(𝟙)^* ≅ 𝟭`. -/
theorem etaleReductionUpperStarIso_hom_app_id
    (K : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    (etaleReductionUpperStarIso ℓ E n (𝟙 Y)).hom.app K ≫
        (Etale.leftDerivedUpperStarId (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n))
          Y.left).hom.app ((etaleReduction ℓ E n Y).obj K) =
      (etaleReduction ℓ E n Y).map
        ((boundedConstructibleUpperStarId (Profinite.padicIntegersRingObj ℓ E) ℓ Y).hom.app K) := by
  have : (L(Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n))
      (𝟙 Y.left))).Faithful :=
    Functor.Faithful.of_iso (Etale.leftDerivedUpperStarId
      (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) Y.left).symm
  have h₁ := (L(Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n))
    (𝟙 Y.left))).map_injective (upperStar_map_etaleReduction_map_upperStarId_inv_app ℓ E n K)
  rw [← cancel_mono ((etaleReduction ℓ E n Y).map
    ((boundedConstructibleUpperStarId (Profinite.padicIntegersRingObj ℓ E) ℓ Y).inv.app K)),
    ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, h₁]
  simp

end AlgebraicGeometry.ProEtale.CondensedRing
