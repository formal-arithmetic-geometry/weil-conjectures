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
set_option pp.explicit true
set_option pp.proofs false
set_option pp.maxSteps 100000000
set_option pp.deepTerms true
#print derivedHomRightDerivedUpperShriekExternalProductIso
variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {X C : Scheme.{u}} (c : C ⟶ X) (d : X ⟶ X)
#check leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) c d
end AlgebraicGeometry.Etale
