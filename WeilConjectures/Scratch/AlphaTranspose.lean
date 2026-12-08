module

public import WeilConjectures.SixFunctors.Etale.Derived.Kunneth.KunnethVerdier
public import WeilConjectures.SixFunctors.Etale.Derived.WeilOperations

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry

open Scheme

namespace Etale

open _root_.AlgebraicGeometry.Etale.DerivedCategory

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ] {k : Type u} [Field k]

set_option maxHeartbeats 400000 in
example [HasInvertibleExponent Λ (Spec (.of k))] {X Y : Scheme.{u}} (a : X ⟶ Spec (.of k))
    (b : Y ⟶ Spec (.of k)) [LocallyOfFiniteType a] [QuasiCompact a]
    [HasCompactification b] [QuasiCompact b] [HasCompactification (pullback.fst a b)]
    (M : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (Z : (R(pullback.fst a b)_![ModuleCat.{u + 1} Λ]).obj
      (externalProduct (ModuleCat.{u + 1} Λ) a b M (dualizingComplex Λ b)) ⟶ M) :
    (R(pullback.fst a b)_![ModuleCat.{u + 1} Λ]).map
        (rightDerivedUpperShriekPullbackFstIso Λ a b M).inv ≫
      (rightDerivedUpperShriekAdjunction Λ (pullback.fst a b)).counit.app M = Z := by
  rw [rightDerivedUpperShriekPullbackFstIso, rightDerivedUpperShriekDerivedTensorIso]
  simp only [Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, Iso.app_inv, Iso.app_hom,
    asIso_hom, Category.assoc, Functor.map_comp, Functor.mapIso_hom, Iso.symm_hom]
  simp only [Adjunction.counit_naturality]
  sorry
