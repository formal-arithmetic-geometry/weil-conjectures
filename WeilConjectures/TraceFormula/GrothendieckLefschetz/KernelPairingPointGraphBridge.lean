/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.GrothendieckLefschetz.KernelPairing
public import WeilConjectures.SixFunctors.Etale.Derived.Kunneth.PullbackFstTranspose
public import WeilConjectures.SixFunctors.Etale.Derived.LowerShriekProjectionExchange
public import WeilConjectures.SixFunctors.Etale.Derived.LowerShriekCompositionCoherence
public import WeilConjectures.SixFunctors.Etale.Derived.ProjectionFormula.Unit
public import WeilConjectures.SixFunctors.Etale.Derived.DerivedTensorBraidingSymmetry
public import WeilConjectures.SixFunctors.Etale.Derived.UpperStarMonoidal.Braided
public import WeilConjectures.SixFunctors.Etale.Derived.Kunneth.KunnethVerdierUnit
import WeilConjectures.Tactic.ExactModProofs

import WeilConjectures.Tactic.TransportExact
@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

attribute [local instance] _root_.DerivedCategory.braidedCategory' leftDerivedUpperStarMonoidal

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ]

omit [Finite Λ] in
lemma leftDerivedUpperStarUnitIso_hom_eq_η'' {Z Y : Scheme.{u}} (g : Z ⟶ Y) :
    (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) g).hom =
      η (L((g)^*[ModuleCat.{u + 1} Λ])) := by
  rw [← cancel_mono (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) g).inv, Iso.hom_inv_id,
    leftDerivedUpperStarUnitIso_inv_eq_ε, Functor.Monoidal.η_ε]

section

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [HasCompactification f]

lemma projectionIsoApp_hom_whiskerRight
    {A A' : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (g : A ⟶ A') (N : _root_.DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (R(f)_![ModuleCat.{u + 1} Λ]).map g ▷ N ≫ (projectionIsoApp Λ f A' N).hom =
      (projectionIsoApp Λ f A N).hom ≫
        (R(f)_![ModuleCat.{u + 1} Λ]).map (g ▷ (L((f)^*[ModuleCat.{u + 1} Λ])).obj N) := by
  transport_exact projectionIsoApp_hom_naturality_left Λ f g N

lemma projectionIsoApp_hom_whiskerLeft
    (A : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    {N N' : _root_.DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (g : N ⟶ N') :
    (R(f)_![ModuleCat.{u + 1} Λ]).obj A ◁ g ≫ (projectionIsoApp Λ f A N').hom =
      (projectionIsoApp Λ f A N).hom ≫
        (R(f)_![ModuleCat.{u + 1} Λ]).map (A ◁ (L((f)^*[ModuleCat.{u + 1} Λ])).map g) := by
  transport_exact projectionIsoApp_hom_naturality_right Λ f A g

lemma projectionIsoApp_associativity
    (A : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (N N' : _root_.DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (projectionIsoApp Λ f A N).hom ▷ N' ≫
        (projectionIsoApp Λ f (A ⊗ (L((f)^*[ModuleCat.{u + 1} Λ])).obj N) N').hom ≫
        (R(f)_![ModuleCat.{u + 1} Λ]).map (α_ A _ _).hom =
      (α_ _ N N').hom ≫ (projectionIsoApp Λ f A (N ⊗ N')).hom ≫
        (R(f)_![ModuleCat.{u + 1} Λ]).map (A ◁ δ (L((f)^*[ModuleCat.{u + 1} Λ])) N N') := by
  have h : ((projectionMap (ModuleCat.{u + 1} Λ) f).app A).app N ▷ N' ≫
        ((projectionMap (ModuleCat.{u + 1} Λ) f).app
          (A ⊗ (L((f)^*[ModuleCat.{u + 1} Λ])).obj N)).app N' ≫
        (R(f)_![ModuleCat.{u + 1} Λ]).map (α_ A _ _).hom =
      (α_ _ N N').hom ≫ ((projectionMap (ModuleCat.{u + 1} Λ) f).app A).app (N ⊗ N') ≫
        (R(f)_![ModuleCat.{u + 1} Λ]).map
          (A ◁ (leftDerivedUpperStarTensorIso (ModuleCat.{u + 1} Λ) f N N').hom) := by
    transport_exact (projectionMapAssociativity Λ f).assoc A N N'
  exact h

lemma projectionIsoApp_rightUnitality
    (A : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (projectionIsoApp Λ f A (𝟙_ _)).hom ≫
        (R(f)_![ModuleCat.{u + 1} Λ]).map (A ◁ η (L((f)^*[ModuleCat.{u + 1} Λ])) ≫ (ρ_ A).hom) =
      (ρ_ _).hom := by
  rw [← leftDerivedUpperStarUnitIso_hom_eq_η'', projectionIsoApp_hom]
  transport_exact projectionMap_rightUnitality (ModuleCat.{u + 1} Λ) f A

end

section Square

variable {Ω : Type u} [Field Ω] {X : Scheme.{u}} (a : X ⟶ Spec (.of Ω)) [IsProper a]

lemma projectionIsoApp_baseChange
    (Z : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (B : _root_.DerivedCategory (Sheaf (Spec (.of Ω)).smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (L((a)^*[ModuleCat.{u + 1} Λ])).map (projectionIsoApp Λ a Z B).hom ≫
        (rightDerivedLowerShriekBaseChangeIso Λ (IsPullback.of_hasPullback a a).flip _).hom ≫
        (R(pullback.fst a a)_![ModuleCat.{u + 1} Λ]).map
          (δ (L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])) Z
            ((L((a)^*[ModuleCat.{u + 1} Λ])).obj B)) ≫
        (R(pullback.fst a a)_![ModuleCat.{u + 1} Λ]).map
          ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj Z ◁
            ((derivedSquareUpperStarIso (ModuleCat.{u + 1} Λ)
              (IsPullback.of_hasPullback a a).flip.toCommSq).app B).inv) =
      δ (L((a)^*[ModuleCat.{u + 1} Λ])) ((R(a)_![ModuleCat.{u + 1} Λ]).obj Z) B ≫
        (rightDerivedLowerShriekBaseChangeIso Λ (IsPullback.of_hasPullback a a).flip Z).hom ▷
          (L((a)^*[ModuleCat.{u + 1} Λ])).obj B ≫
        (projectionIsoApp Λ (pullback.fst a a)
          ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj Z)
          ((L((a)^*[ModuleCat.{u + 1} Λ])).obj B)).hom := by
  have h : L((a)^*[ModuleCat.{u + 1} Λ]).map
        (((projectionMap (ModuleCat.{u + 1} Λ) a).app Z).app B) ≫
      (rightDerivedLowerShriekBaseChangeMap Λ (IsPullback.of_hasPullback a a).flip).app
        (((-⊗ᴸ-(X)[ModuleCat.{u + 1} Λ]).obj Z).obj (L((a)^*[ModuleCat.{u + 1} Λ]).obj B)) ≫
      (R(pullback.fst a a)_![ModuleCat.{u + 1} Λ]).map
        (((leftDerivedUpperStarTensorComparison _ (pullback.snd a a)).app Z).app
          (L((a)^*[ModuleCat.{u + 1} Λ]).obj B)) ≫
      (R(pullback.fst a a)_![ModuleCat.{u + 1} Λ]).map
        (((-⊗ᴸ-(pullback a a)[ModuleCat.{u + 1} Λ]).obj
          (L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ]).obj Z)).map
          (derivedSquareUpperStarIsoInvApp _ (IsPullback.of_hasPullback a a).flip.toCommSq B)) =
    ((leftDerivedUpperStarTensorComparison _ a).app
        ((R(a)_![ModuleCat.{u + 1} Λ]).obj Z)).app B ≫
      ((-⊗ᴸ-(X)[ModuleCat.{u + 1} Λ]).map
        ((rightDerivedLowerShriekBaseChangeMap Λ (IsPullback.of_hasPullback a a).flip).app Z)).app
          (L((a)^*[ModuleCat.{u + 1} Λ]).obj B) ≫
      ((projectionMap _ (pullback.fst a a)).app
          (L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ]).obj Z)).app
        (L((a)^*[ModuleCat.{u + 1} Λ]).obj B) := by
    transport_exact projectionMap_rightDerivedLowerShriekBaseChangeMap Λ
      (IsPullback.of_hasPullback a a).flip Z B
  exact h

variable [HasInvertibleExponent Λ (Spec (.of Ω))]

lemma homEquiv_symm_pullbackFstIso_inv
    (M : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    ((rightDerivedUpperShriekAdjunction Λ (pullback.fst a a)).homEquiv _ _).symm
        (rightDerivedUpperShriekPullbackFstIso Λ a a M).inv =
      (R(pullback.fst a a)_![ModuleCat.{u + 1} Λ]).map
          (β_ ((L((pullback.fst a a)^*[ModuleCat.{u + 1} Λ])).obj M)
            ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj
              ((R(a)^![Λ]).obj (𝟙_ _)))).hom ≫
        (projectionIsoApp Λ (pullback.fst a a) _ M).inv ≫
        ((rightDerivedLowerShriekBaseChangeIso Λ (IsPullback.of_hasPullback a a).flip
            ((R(a)^![Λ]).obj (𝟙_ _))).inv ≫
          (L((a)^*[ModuleCat.{u + 1} Λ])).map
            ((rightDerivedUpperShriekAdjunction Λ a).counit.app (𝟙_ _)) ≫
          η (L((a)^*[ModuleCat.{u + 1} Λ]))) ▷ M ≫ (λ_ M).hom := by
  have h : ((rightDerivedUpperShriekAdjunction Λ (pullback.fst a a)).homEquiv _ _).symm
        (rightDerivedUpperShriekPullbackFstIso Λ a a M).inv =
      (R(pullback.fst a a)_![ModuleCat.{u + 1} Λ]).map
          (((derivedTensorBraiding (ModuleCat.{u + 1} Λ) (pullback a a)).inv.app
            ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ a))).app
            ((L((pullback.fst a a)^*[ModuleCat.{u + 1} Λ])).obj M)) ≫
        (projectionIsoApp Λ (pullback.fst a a) _ M).inv ≫
        ((-⊗ᴸ-(X)[ModuleCat.{u + 1} Λ]).map
          ((rightDerivedLowerShriekBaseChangeIso Λ (IsPullback.of_hasPullback a a).flip
            (dualizingComplex Λ a)).inv ≫
          (L((a)^*[ModuleCat.{u + 1} Λ])).map
            ((rightDerivedUpperShriekAdjunction Λ a).counit.app (𝟙_ _)) ≫
          (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) a).hom)).app M ≫
        (derivedTensorLeftUnitor (ModuleCat.{u + 1} Λ) X M).hom := by
    transport_exact homEquiv_symm_rightDerivedUpperShriekPullbackFstIso_inv a a M
  have hβ : ((derivedTensorBraiding (ModuleCat.{u + 1} Λ) (pullback a a)).inv.app
        ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ a))).app
        ((L((pullback.fst a a)^*[ModuleCat.{u + 1} Λ])).obj M) =
      (β_ ((L((pullback.fst a a)^*[ModuleCat.{u + 1} Λ])).obj M)
        ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ a))).hom := by
    transport_exact derivedTensorBraiding_inv_app_app (pullback a a)
      ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ a))
      ((L((pullback.fst a a)^*[ModuleCat.{u + 1} Λ])).obj M)
  rw [hβ, leftDerivedUpperStarUnitIso_hom_eq_η''] at h
  exact h

end Square

/-- The pullback `Lg^*` is braided. -/
lemma leftDerivedUpperStar_μ_braiding {Z Y : Scheme.{u}} (g : Z ⟶ Y)
    (K M : _root_.DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    μ L((g)^*[ModuleCat.{u + 1} Λ]) K M ≫ L((g)^*[ModuleCat.{u + 1} Λ]).map (β_ K M).hom =
      (β_ (L((g)^*[ModuleCat.{u + 1} Λ]).obj K) (L((g)^*[ModuleCat.{u + 1} Λ]).obj M)).hom ≫
        μ L((g)^*[ModuleCat.{u + 1} Λ]) M K := by
  transport_exact leftDerivedUpperStar_μ_map_braiding_hom (ModuleCat.{u + 1} Λ) g K M

end AlgebraicGeometry.Etale
