module

public import WeilConjectures.TraceFormula.GrothendieckLefschetz.KunnethAdjointPushforward
import WeilConjectures.Tactic.ExactModProofs

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

attribute [local instance] _root_.DerivedCategory.braidedCategory' leftDerivedUpperStarMonoidal

attribute [local instance high] SymmetricCategory.toBraidedCategory

attribute [local instance 10000]
  CategoryTheory.Abelian.hasKInjectiveResolutions_of_isGrothendieckAbelian
  AlgebraicGeometry.Etale.lowerStar_additive CategoryTheory.Sheaf.instHasColimitsOfShape
  CategoryTheory.Limits.hasExactColimitsOfShape_int AlgebraicGeometry.Etale.additive_upperStar
  AlgebraicGeometry.Etale.hasFunctorialFlatResolution_sheaf

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {Ω : Type u} [Field Ω]
  {X : Scheme.{u}} {a : X ⟶ Spec (.of Ω)}

set_option profiler true

theorem hβ' {Y : Scheme.{u}} (g : Y ⟶ pullback a a)
    (A B : DerivedCategory (Sheaf (pullback a a).smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (L((g)^*[ModuleCat.{u + 1} Λ])).map (β_ A B).hom ≫ δ (L((g)^*[ModuleCat.{u + 1} Λ])) B A =
      δ (L((g)^*[ModuleCat.{u + 1} Λ])) A B ≫ (β_ _ _).hom :=
  leftDerivedUpperStar_map_braiding_hom_δ _ _ A B

end AlgebraicGeometry.Etale
