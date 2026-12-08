/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Adjunction.AmbiTransfer
public import WeilConjectures.SixFunctors.Etale.Derived.EtaleLowerShriekCompactification
public import WeilConjectures.SixFunctors.ProEtale.BaseChange.WeaklyEtaleDerived
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ComparisonUpperStarSectionCoherence
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.LowerShriekBaseChange
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.OpenLowerShriekBaseChangeMate
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.LowerShriek.Proper

/-!
# The compactly supported direct image along an étale morphism, pro-étale version

This is the pro-étale counterpart, with finite coefficients, of
`WeilConjectures.SixFunctors.Etale.Derived.EtaleLowerShriekCompactification`.

Let `e : X ⟶ Y` be étale and let `c = (X ⟶[j] Z ⟶[p] Y)` be a compactification of `e`. Write
`W = Z ×_Y X`, with projections `q_Z : W ⟶ Z` (étale) and `q : W ⟶ X` (proper), and let
`σ : X ⟶ W` be the graph of `j`, an open and closed immersion
(`AlgebraicGeometry.Compactification.selfGraph`).

* For an open and closed immersion `σ`, the extension by zero `Dσ_!` is right adjoint to `Lσ^*`
  (`AlgebraicGeometry.ProEtale.clopenUpperStarLowerShriekAdjunction`), with counit the inverse of
  the unit of `Dσ_! ⊣ Lσ^*`.
* "Restrict to the graph and extend by zero" gives the map `Lq^* ⟶ Dj_! ⋙ Lq_Z^*`
  (`AlgebraicGeometry.ProEtale.compactificationEtaleGraphMap`), an instance of
  `CategoryTheory.Adjunction.ambiTransfer`.
* Since pro-étale proper base change only holds for complexes bounded below of étale origin
  (`AlgebraicGeometry.ProEtale.isIso_derivedBaseChangeMap_app_of_isProper`), the candidate unit
  `K ⟶ Le^* Rf_!(c) K` (`AlgebraicGeometry.ProEtale.compactificationEtaleUnit`) and its
  transpose `e_! K ⟶ Rf_!(c) K` (`AlgebraicGeometry.ProEtale.compactificationEtaleComparison`)
  are defined on such complexes `K`.

## Main definitions

- `AlgebraicGeometry.ProEtale.clopenUpperStarLowerShriekAdjunction`
- `AlgebraicGeometry.ProEtale.derivedWeaklyEtaleLowerShriekAdjunction`
- `AlgebraicGeometry.ProEtale.compactificationEtaleGraphMap`
- `AlgebraicGeometry.ProEtale.compactificationEtaleUnit`
- `AlgebraicGeometry.ProEtale.compactificationEtaleComparison`
-/

@[expose] public section

universe u

open CategoryTheory Limits

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry

open Scheme

namespace Etale

/-- The étale `clopenTransfer` is an instance of `CategoryTheory.Adjunction.ambiTransfer`. -/
lemma clopenTransfer_eq_ambiTransfer (Λ : Type (u + 1)) [CommRing Λ] {X W : Scheme.{u}}
    {σ : X ⟶ W} [IsOpenImmersion σ] [IsClosedImmersion σ]
    {T₁ T₂ : _root_.DerivedCategory (Sheaf W.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (ψ : L((σ)^*[ModuleCat.{u + 1} Λ]).obj T₁ ⟶ L((σ)^*[ModuleCat.{u + 1} Λ]).obj T₂) :
    Etale.clopenTransfer Λ ψ =
      Adjunction.ambiTransfer (Etale.clopenUpperStarLowerShriekAdjunction Λ σ)
        (Etale.derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction Λ σ) ψ :=
  rfl

end Etale

namespace ProEtale

variable (Λ : Type (u + 1)) [CommRing Λ]

section Clopen

variable {X W : Scheme.{u}} (σ : X ⟶ W) [IsOpenImmersion σ] [IsClosedImmersion σ]

/-- For an open and closed immersion `σ`, the pullback `σ^*` of pro-étale sheaves is left
adjoint to the extension by zero `σ_!`: the adjunction `σ^* ⊣ σ_*` transported along the
isomorphism `σ_! ≅ σ_*`
(`AlgebraicGeometry.ProEtale.isIso_openImmersionLowerShriekToLowerStar_of_isClosed_range`). -/
noncomputable def clopenUpperStarOpenLowerShriekAdjunction :
    (σ)^*[ModuleCat.{u + 1} Λ] ⊣ (σ)_!open[ModuleCat.{u + 1} Λ] :=
  have := isIso_openImmersionLowerShriekToLowerStar_of_isClosed_range
    (ModuleCat.{u + 1} Λ) σ (IsClosedImmersion.isClosedEmbedding σ).isClosed_range
  (upperStarLowerStarAdjunction _ σ).ofNatIsoRight
    (asIso (openImmersionLowerShriekToLowerStar _ σ)).symm

instance isIso_derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction_unit
    {U Z : Scheme.{u}} (j : U ⟶ Z) [IsOpenImmersion j] :
    IsIso (derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction
      (ModuleCat.{u + 1} Λ) j).unit := by
  have : IsIso (openImmersionLowerShriekUpperStarAdjunction (ModuleCat.{u + 1} Λ) j).unit :=
    (openImmersionLowerShriekUpperStarAdjunction _ j).unit_isIso_of_L_fully_faithful
  have : IsIso (derivedOpenImmersionLowerShriekUpperStarAdjunction
      (ModuleCat.{u + 1} Λ) j).unit :=
    Adjunction.isIso_mapDerivedCategoryAdjunction_unit _
  simp only [derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction,
    Adjunction.ofNatIsoRight_unit]
  infer_instance

/-- For an open and closed immersion `σ`, the extension by zero `Dσ_!` is right adjoint to the
derived pullback `Lσ^*` on the unbounded pro-étale derived categories. Its counit is the inverse
of the unit of `Dσ_! ⊣ Lσ^*`
(`AlgebraicGeometry.ProEtale.clopenUpperStarLowerShriekAdjunction_counit_app`). -/
noncomputable def clopenUpperStarLowerShriekAdjunction :
    L((σ)^*[ModuleCat.{u + 1} Λ]) ⊣ D((σ)_!open[ModuleCat.{u + 1} Λ]) :=
  Adjunction.ambiAdjunction
    (adj₂ := derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction _ σ)
    ((clopenUpperStarOpenLowerShriekAdjunction Λ σ).mapDerivedCategoryAdjunction.ofNatIsoLeft
      (leftDerivedUpperStarIsoMapDerivedCategory _ σ).symm)

/-- The counit of `Lσ^* ⊣ Dσ_!` is the inverse of the unit of `Dσ_! ⊣ Lσ^*`. -/
lemma clopenUpperStarLowerShriekAdjunction_counit_app
    (S : _root_.DerivedCategory (Sheaf (ProEt.topology X) (ModuleCat.{u + 1} Λ))) :
    (clopenUpperStarLowerShriekAdjunction Λ σ).counit.app S =
      inv ((derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction _ σ).unit.app S) :=
  Adjunction.ambiAdjunction_counit_app _ S

/-- The counit of `Lσ^* ⊣ Dσ_!` is a left inverse of the unit of `Dσ_! ⊣ Lσ^*`. -/
@[reassoc]
lemma clopenUpperStarLowerShriekAdjunction_counit_app_comp_unit_app
    (S : _root_.DerivedCategory (Sheaf (ProEt.topology X) (ModuleCat.{u + 1} Λ))) :
    (clopenUpperStarLowerShriekAdjunction Λ σ).counit.app S ≫
      (derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction _ σ).unit.app S = 𝟙 _ :=
  Adjunction.ambiAdjunction_counit_app_comp_unit_app _ S

end Clopen

section WeaklyEtale

variable {X Y : Scheme.{u}} (e : X ⟶ Y) [WeaklyEtale e]

/-- The derived adjunction `De_! ⊣ Le^*` of the extension by zero along a weakly étale morphism
`e`: the levelwise adjunction of the exact functors `e_! ⊣ e^*`, transported along
`Le^* ≅ De^*`. -/
noncomputable def derivedWeaklyEtaleLowerShriekAdjunction :
    D(weaklyEtaleLowerShriek (ModuleCat.{u + 1} Λ) e) ⊣ L((e)^*[ModuleCat.{u + 1} Λ]) :=
  (weaklyEtaleLowerShriekAdjunction _ e).mapDerivedCategoryAdjunction.ofNatIsoRight
    (leftDerivedUpperStarIsoMapDerivedCategory _ e).symm

end WeaklyEtale

section Construction

variable {X Y : Scheme.{u}} (e : X ⟶ Y) [Etale e] (c : Compactification e)

/-- The isomorphism `Lq^* ⋙ Lσ^* ≅ Dj_! ⋙ Lq_Z^* ⋙ Lσ^*`: both sides are identified with the
identity, through `σ ≫ q = 𝟙` and `σ ≫ q_Z = j`, and the unit of `Dj_! ⊣ Lj^*`. -/
noncomputable def compactificationEtaleGraphIso :
    L((pullback.snd c.g e)^*[ModuleCat.{u + 1} Λ]) ⋙ L((c.selfGraph)^*[ModuleCat.{u + 1} Λ]) ≅
      (D((c.i)_!open[ModuleCat.{u + 1} Λ]) ⋙ L((pullback.fst c.g e)^*[ModuleCat.{u + 1} Λ])) ⋙
        L((c.selfGraph)^*[ModuleCat.{u + 1} Λ]) :=
  have : IsOpenImmersion c.i := c.isOpenImmersion
  leftDerivedUpperStarCompSectionIso _ c.selfGraph (pullback.snd c.g e) c.selfGraph_snd ≪≫
    asIso (derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction _ c.i).unit ≪≫
    Functor.isoWhiskerLeft _ (leftDerivedUpperStarCongr _ c.selfGraph_fst.symm ≪≫
      leftDerivedUpperStarComp _ c.selfGraph (pullback.fst c.g e)) ≪≫
    (Functor.associator _ _ _).symm

/-- The map `Lq^* ⟶ Dj_! ⋙ Lq_Z^*` "restricting to the graph and extending by zero"
(`CategoryTheory.Adjunction.ambiTransfer` of
`AlgebraicGeometry.ProEtale.compactificationEtaleGraphIso`):
`Lq^* K ⟶ Dσ_! Lσ^* Lq^* K ≅ Dσ_! Lσ^* Lq_Z^* Dj_! K ⟶ Lq_Z^* Dj_! K`. -/
noncomputable def compactificationEtaleGraphMap :
    L((pullback.snd c.g e)^*[ModuleCat.{u + 1} Λ]) ⟶
      D((c.i)_!open[ModuleCat.{u + 1} Λ]) ⋙ L((pullback.fst c.g e)^*[ModuleCat.{u + 1} Λ]) where
  app N := Adjunction.ambiTransfer (clopenUpperStarLowerShriekAdjunction Λ c.selfGraph)
    (derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction _ c.selfGraph)
    ((compactificationEtaleGraphIso Λ e c).hom.app N)
  naturality N N' f := by
    have hn := (compactificationEtaleGraphIso Λ e c).hom.naturality f
    rw [← Adjunction.ambiTransfer_comp_left, ← Adjunction.ambiTransfer_comp_right]
    exact congrArg _ hn

variable [Finite Λ]

/-- Pro-étale proper base change along `p`, at the extensions by zero `Dj_! K` of complexes `K`
bounded below of étale origin. -/
instance isIso_whiskerLeft_derivedBaseChangeMap_compactification :
    IsIso (Functor.whiskerLeft
      ((DerivedCategory.plusEtaleOrigin (ModuleCat.{u + 1} Λ) X).ι ⋙
        D((c.i)_!open[ModuleCat.{u + 1} Λ]))
      (derivedBaseChangeMap (ModuleCat.{u + 1} Λ) (IsPullback.of_hasPullback c.g e).toCommSq)) := by
  have : IsProper c.g := c.isProper
  have : IsOpenImmersion c.i := c.isOpenImmersion
  rw [NatTrans.isIso_iff_isIso_app]
  intro K
  exact isIso_derivedBaseChangeMap_app_of_isProper Λ (IsPullback.of_hasPullback c.g e) _
    (plusEtaleOrigin_mapDerivedCategory_openImmersionLowerShriek c.i K.property)

/-- The candidate unit `𝟭 ⟶ Rf_!(c) ⋙ Le^*` of an adjunction `Rf_!(c) ⊣ Le^*`, on complexes `K`
bounded below of étale origin:
`K ⟶ Rq_* Lq^* K ⟶ Rq_* Lq_Z^* Dj_! K ≅ Le^* Rp_* Dj_! K`, the last isomorphism being pro-étale
proper base change. -/
noncomputable def compactificationEtaleUnit :
    (DerivedCategory.plusEtaleOrigin (ModuleCat.{u + 1} Λ) X).ι ⟶
      (DerivedCategory.plusEtaleOrigin (ModuleCat.{u + 1} Λ) X).ι ⋙
        rightDerivedLowerShriekOfCompactification (ModuleCat.{u + 1} Λ) c ⋙
          L((e)^*[ModuleCat.{u + 1} Λ]) :=
  (Functor.rightUnitor _).inv ≫
    Functor.whiskerLeft (DerivedCategory.plusEtaleOrigin (ModuleCat.{u + 1} Λ) X).ι
      ((derivedUpperStarLowerStarAdjunction _ (pullback.snd c.g e)).unit ≫
        Functor.whiskerRight (compactificationEtaleGraphMap Λ e c) _ ≫
        (Functor.associator _ _ _).hom) ≫
    (Functor.associator _ _ _).inv ≫
    inv (Functor.whiskerLeft
      ((DerivedCategory.plusEtaleOrigin (ModuleCat.{u + 1} Λ) X).ι ⋙
        D((c.i)_!open[ModuleCat.{u + 1} Λ]))
      (derivedBaseChangeMap (ModuleCat.{u + 1} Λ) (IsPullback.of_hasPullback c.g e).toCommSq)) ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft _ (Functor.associator _ _ _).inv

/-- The comparison `De_! ⟶ Rf_!(c)` on complexes bounded below of étale origin: the transpose of
`AlgebraicGeometry.ProEtale.compactificationEtaleUnit` under `De_! ⊣ Le^*`. -/
noncomputable def compactificationEtaleComparison :
    (DerivedCategory.plusEtaleOrigin (ModuleCat.{u + 1} Λ) X).ι ⋙
        D(weaklyEtaleLowerShriek (ModuleCat.{u + 1} Λ) e) ⟶
      (DerivedCategory.plusEtaleOrigin (ModuleCat.{u + 1} Λ) X).ι ⋙
        rightDerivedLowerShriekOfCompactification (ModuleCat.{u + 1} Λ) c :=
  Functor.whiskerRight (compactificationEtaleUnit Λ e c) _ ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft _ (Functor.associator _ _ _).hom ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerLeft _ (derivedWeaklyEtaleLowerShriekAdjunction Λ e).counit ≫
    (Functor.rightUnitor _).hom

end Construction

end ProEtale

end AlgebraicGeometry
