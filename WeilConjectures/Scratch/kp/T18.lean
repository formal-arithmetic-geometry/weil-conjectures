/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.GrothendieckLefschetz.KernelPairing
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.KernelPoint
public import WeilConjectures.SixFunctors.Etale.Derived.UpperShriekDerivedHomIsoOfIso
public import WeilConjectures.SixFunctors.Etale.Derived.LowerShriekBaseChangeProperMate
public import WeilConjectures.SixFunctors.Etale.Derived.LowerShriekCompIsoAssoc
public import WeilConjectures.CategoryTheory.Monoidal.KernelAdjunctionUnit
public import WeilConjectures.SixFunctors.Etale.Derived.Kunneth.KunnethVerdierUnit
import WeilConjectures.CategoryTheory.NatIso.HomApp
import WeilConjectures.Tactic.ExactModProofs
import WeilConjectures.Tactic.ExactByKernel

/-!
# The kernel point read through the Künneth–Verdier pairing

TODO
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory
attribute [local instance] _root_.DerivedCategory.braidedCategory' leftDerivedUpperStarMonoidal
variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {S P : Scheme.{u}} (g : S ⟶ P)
def tgtOf {C : Type*} [Category C] {X Y : C} (_ : X ≅ Y) : C := Y
theorem testU : (𝟙_ (_root_.DerivedCategory (Sheaf S.smallEtaleTopology (ModuleCat.{u + 1} Λ)))) =
    tgtOf (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) g) := rfl
end AlgebraicGeometry.Etale
