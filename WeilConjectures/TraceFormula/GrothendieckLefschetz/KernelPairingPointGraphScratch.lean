module

public import WeilConjectures.TraceFormula.GrothendieckLefschetz.KernelPairing
public import WeilConjectures.SixFunctors.Etale.Derived.DerivedTensorBraidingSymmetry

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

attribute [local instance] _root_.DerivedCategory.braidedCategory' leftDerivedUpperStarMonoidal

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {Ω : Type u} [Field Ω]
variable {X : Scheme.{u}} (a : X ⟶ Spec (.of Ω))

example (Y Z : _root_.DerivedCategory (Sheaf (pullback a a).smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    ((derivedTensorBraiding (ModuleCat.{u + 1} Λ) (pullback a a)).inv.app Y).app Z = (β_ Z Y).hom :=
  derivedTensorBraiding_inv_app_app _ Y Z

end AlgebraicGeometry.Etale
