/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.Derived

/-!
# The derived comparison of the two finite-coefficient models commutes with the shifts

The equivalence `ProEtale.finiteCoefficientDerivedEquivalence` is `D(Φ)` for the exact
equivalence `Φ = finiteCoefficientModEquivalence`, so its functor and its inverse commute with the
shifts and are triangulated, and it is an equivalence compatible with the shifts
(`ProEtale.commShift_finiteCoefficientDerivedEquivalence`).
-/

@[expose] public section

universe u

open CategoryTheory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale

variable (X : Scheme.{u}) (T : Type) [TopologicalSpace T] [CommRing T] [IsTopologicalRing T]
  [DiscreteTopology T] [Finite T]

/-- The derived finite-coefficient comparison commutes with the shifts, being `D(Φ)` for the
exact equivalence `Φ = finiteCoefficientModEquivalence`. -/
noncomputable instance commShift_finiteCoefficientDerivedEquivalence_functor :
    (finiteCoefficientDerivedEquivalence X T).functor.CommShift ℤ :=
  inferInstanceAs (D((finiteCoefficientModEquivalence X T).functor).CommShift ℤ)

/-- The derived finite-coefficient comparison is triangulated, being `D(Φ)` for the exact
equivalence `Φ = finiteCoefficientModEquivalence`. -/
instance isTriangulated_finiteCoefficientDerivedEquivalence_functor :
    (finiteCoefficientDerivedEquivalence X T).functor.IsTriangulated :=
  inferInstanceAs (D((finiteCoefficientModEquivalence X T).functor).IsTriangulated)

/-- The inverse of the derived finite-coefficient comparison commutes with the shifts, being
`D(Φ⁻¹)` for the exact equivalence `Φ = finiteCoefficientModEquivalence`. -/
noncomputable instance commShift_finiteCoefficientDerivedEquivalence_inverse :
    (finiteCoefficientDerivedEquivalence X T).inverse.CommShift ℤ :=
  inferInstanceAs (D((finiteCoefficientModEquivalence X T).inverse).CommShift ℤ)

/-- The inverse of the derived finite-coefficient comparison is triangulated, being `D(Φ⁻¹)` for
the exact equivalence `Φ = finiteCoefficientModEquivalence`. -/
instance isTriangulated_finiteCoefficientDerivedEquivalence_inverse :
    (finiteCoefficientDerivedEquivalence X T).inverse.IsTriangulated :=
  inferInstanceAs (D((finiteCoefficientModEquivalence X T).inverse).IsTriangulated)

/-- The derived finite-coefficient comparison is an equivalence compatible with the shifts. -/
instance commShift_finiteCoefficientDerivedEquivalence :
    (finiteCoefficientDerivedEquivalence X T).CommShift ℤ :=
  Equivalence.CommShift.mk' _ ℤ
    (Equivalence.mapDerivedCategory_unit_commShift (finiteCoefficientModEquivalence X T))

end AlgebraicGeometry.ProEtale
