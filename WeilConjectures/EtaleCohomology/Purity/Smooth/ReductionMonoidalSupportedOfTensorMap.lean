/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.Purity.Smooth.DiagonalOrientationCoefficientsTensor
public import WeilConjectures.EtaleCohomology.Purity.Smooth.ReductionMonoidalSupported
public import WeilConjectures.SixFunctors.Etale.Derived.UpperShriekCanonicalMapsCoherence

/-!
# The reduction of coefficients as a monoidal change of coefficients, given the tensor maps

Let `Ψ = - ⊗ᴸ_Λ Λ'` be the derived extension of scalars along a surjection `ρ : Λ →+* Λ'` of
finite rings with principal kernel. All fields of
`AlgebraicGeometry.Etale.MonoidalSupportedCoefficientChange` for the reduction
`AlgebraicGeometry.Etale.reductionSupportedCoefficientChange` but the last one are proved in
`WeilConjectures.EtaleCohomology.Purity.Smooth.ReductionMonoidalSupported`. The last one is the
compatibility of `Ψ` with the tensor maps `Ri^! M ⊗ᴸ Li^* N ⟶ Ri^!(M ⊗ᴸ N)` of closed immersions
(`AlgebraicGeometry.Etale.DerivedExtendScalarsPreservesUpperShriekTensorMap`). Given it, this
file builds the monoidal change of coefficients
(`AlgebraicGeometry.Etale.reductionMonoidalSupportedCoefficientChangeOfTensorMap`), which
preserves the section invariant construction
(`Etale.preservesSectionInvariantIso_reductionSupportedCoefficientChange_of_tensorMap`).
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped CategoryTheory.Functor

-- The braiding of `ModuleCat` through its symmetric structure and the braiding
-- `Etale.sheafBraidedCategory` of étale sheaves, as in `ReductionMonoidal`.
attribute [local instance high] SymmetricCategory.toBraidedCategory
attribute [local instance 20000] AlgebraicGeometry.Etale.sheafBraidedCategory

namespace AlgebraicGeometry

open Scheme

namespace Etale

set_option hygiene false in
/-- The derived category `D(X_ét, Λ)` of étale sheaves of `Λ`-modules on `X`. -/
local notation "𝐃(" X ", " Λ ")" =>
  _root_.DerivedCategory (Sheaf (Scheme.smallEtaleTopology X) (ModuleCat.{u + 1} Λ))

variable {Λ Λ' : Type (u + 1)} [CommRing Λ] [CommRing Λ'] {ρ : Λ →+* Λ'} {a : Λ}
  (hρ : Function.Surjective ρ) (ha : RingHom.ker ρ = Ideal.span {a})

variable [Finite Λ] [Finite Λ']

/-- **The reduction of coefficients commutes with the tensor maps of closed immersions**: for
every closed immersion `i`, `Ψ = - ⊗ᴸ_Λ Λ'` carries the tensor map
`Ri^! M ⊗ᴸ Li^* N ⟶ Ri^!(M ⊗ᴸ N)` to the tensor map at `(Ψ M, Ψ N)`, through
`Ψ Ri^! ⟶ Ri^! Ψ`, `Ψ(M ⊗ᴸ N) ≅ Ψ M ⊗ᴸ Ψ N` and `Ψ Li^* ≅ Li^* Ψ`. This is the last field of
`AlgebraicGeometry.Etale.MonoidalSupportedCoefficientChange` for the reduction. -/
structure DerivedExtendScalarsPreservesUpperShriekTensorMap : Prop where
  /-- The compatibility with the tensor map of a closed immersion `i`. -/
  map_rightDerivedUpperShriekTensorMap {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    (M N : 𝐃(X, Λ)) :
    (derivedExtendScalars hρ ha Z).map (rightDerivedUpperShriekTensorMap i M N) ≫
        (derivedExtendScalarsUpperShriekMap hρ ha i).app
          (((derivedTensor (ModuleCat.{u + 1} Λ) X).obj M).obj N) ≫
          (R(i)^![Λ']).map (derivedExtendScalarsDerivedTensorIso hρ ha X M N).hom =
      (derivedExtendScalarsDerivedTensorIso hρ ha Z ((R(i)^![Λ]).obj M)
          ((L((i)^*[ModuleCat.{u + 1} Λ])).obj N)).hom ≫
        ((derivedTensor (ModuleCat.{u + 1} Λ') Z).map
          ((derivedExtendScalarsUpperShriekMap hρ ha i).app M)).app _ ≫
          ((derivedTensor (ModuleCat.{u + 1} Λ') Z).obj _).map
            ((derivedExtendScalarsPullbackIso hρ ha i).hom.app N) ≫
            rightDerivedUpperShriekTensorMap i _ _

variable [HasTateTwist Λ] [HasTateTwist Λ']

/-- **The reduction of coefficients as a monoidal change of coefficients**, given that it
commutes with the tensor maps of closed immersions
(`AlgebraicGeometry.Etale.DerivedExtendScalarsPreservesUpperShriekTensorMap`): the change of
coefficients with supports `AlgebraicGeometry.Etale.reductionSupportedCoefficientChange` together
with `Ψ(M ⊗ᴸ N) ≅ Ψ M ⊗ᴸ Ψ N` (`AlgebraicGeometry.Etale.derivedExtendScalarsDerivedTensorIso`). -/
noncomputable def reductionMonoidalSupportedCoefficientChangeOfTensorMap
    (τ : DerivedExtendScalarsTateShiftData Λ Λ' hρ ha)
    (hT : DerivedExtendScalarsPreservesUpperShriekTensorMap hρ ha) :
    MonoidalSupportedCoefficientChange Λ Λ' where
  toSupportedCoefficientChange := reductionSupportedCoefficientChange hρ ha τ
  tensorIso X M N := derivedExtendScalarsDerivedTensorIso hρ ha X M N
  tensorIso_hom_naturality_left X _ _ φ N :=
    derivedExtendScalarsDerivedTensorIso_hom_naturality_left hρ ha X φ N
  tensorIso_hom_naturality_right X M _ _ ψ :=
    derivedExtendScalarsDerivedTensorIso_hom_naturality_right hρ ha X M ψ
  map_derivedTensorLeftUnitor X M :=
    map_derivedTensorLeftUnitor_hom_derivedExtendScalarsConstantComplexIso hρ ha X M
  map_derivedTensorBraidingIso X M N :=
    derivedExtendScalars_map_derivedTensorBraidingIso_hom hρ ha X M N
  map_rightDerivedUpperShriekTensorMap i _ M N := hT.map_rightDerivedUpperShriekTensorMap i M N

/-- **The reduction of coefficients preserves the section invariant construction** at every
closed immersion
(`AlgebraicGeometry.Etale.SupportedCoefficientChange.PreservesSectionInvariantIso`), as soon as
it commutes with the tensor maps of closed immersions. -/
theorem preservesSectionInvariantIso_reductionSupportedCoefficientChange_of_tensorMap
    (τ : DerivedExtendScalarsTateShiftData Λ Λ' hρ ha)
    (hT : DerivedExtendScalarsPreservesUpperShriekTensorMap hρ ha) {V B : Scheme.{u}}
    (s : B ⟶ V) [IsClosedImmersion s] :
    (reductionSupportedCoefficientChange hρ ha τ).PreservesSectionInvariantIso s :=
  (reductionMonoidalSupportedCoefficientChangeOfTensorMap hρ ha τ hT).preservesSectionInvariantIso s

end Etale

end AlgebraicGeometry
