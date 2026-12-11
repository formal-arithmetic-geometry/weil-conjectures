/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.SpTowerClasses.Class.TowerClassDiagonalSourceLevels
public import WeilConjectures.AlgebraicGeometry.SpTowerClasses.PowerSystemOrdinaryCokernel
public import WeilConjectures.AlgebraicGeometry.SpTowerClasses.TowerReductionMateInvertible
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.UpperLowerStar.Finite

/-!
# The levels of the diagonal source map in a basis

Let `θ : Δ_* ℤ ⟶ Δ_* O_E` be the map of towers given by the supported quotient maps and let
`a : ord(Δ_* ℤ) ⟶ Δ_* O_E` be its ordinary adjunct. For a basis `b` of `O_E/ℓ^{n+1}` over
`ℤ/ℓ^{n+1}`, the map `ord(Δ_* ℤ)_n^ι ⟶ Δ_* (O_E/ℓ^{n+1})`, `y ↦ ∑ i, b i • a(y i)`, is an
isomorphism: both sides are cokernels of `ℓ^{n+1}` on `(Δ_* ℤ)^ι`.

## Main definitions

* `AlgebraicGeometry.ProEtale.SpTowerClasses.diagonalSourceBasisMap`: the map
  `y ↦ ∑ i, b i • a(y i)`.

## Main statements

* `AlgebraicGeometry.ProEtale.SpTowerClasses.isIso_diagonalSourceBasisMap`: it is an
  isomorphism.
-/

@[expose] public noncomputable section
set_option autoImplicit false

attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall

universe u

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme WeilConjectures

namespace AlgebraicGeometry.ProEtale.SpTowerClasses

variable {l : ℕ} [Fact l.Prime] {E : Type u} [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]
  {b : SpTowerShriek.Base l E} {S : Scheme.{u}}

/-- The ordinary map `ord(Δ_* ℤ) ⟶ Δ_* O_E` adjoint to the diagonal source tower. -/
abbrev diagonalSourceAdjunct (c : Chern l E (diagonalSurface S))
    {g : SpTowerShriek.Geometry l E b (diagonalImmersion S)}
    (p : CoefficientPullback l E b (diagonalImmersion S) g) :
    diagonalReducedSource c ⟶ (SemilinearSections.res.{u + 1, u, u + 1}
      (coefficientSystemMap l E (diagonalSurface S))).obj
        (g.push.obj (coefficient (ProjectiveLine S) (Arings l E (ProjectiveLine S)))) :=
  (c.reduction.model.adjunction.homEquiv _ _).symm (diagonalSourceTower c p)

theorem unit_comp_diagonalSourceAdjunct (c : Chern l E (diagonalSurface S))
    {g : SpTowerShriek.Geometry l E b (diagonalImmersion S)}
    (p : CoefficientPullback l E b (diagonalImmersion S) g) (n : ℕ) :
    (c.reduction.model.adjunction.unit.app
        ((constant (diagonalSurface S)).obj (diagonalIntegralSource S))).app (op n) ≫
      (c.reduction.forget.F.map (diagonalSourceAdjunct c p)).app (op n) =
        diagonalSourceLevel c g n := by
  have h := (c.reduction.model.adjunction.homEquiv_unit _ _
    (diagonalSourceAdjunct c p)).symm.trans
      ((c.reduction.model.adjunction.homEquiv _ _).apply_symm_apply (diagonalSourceTower c p))
  exact (NatTrans.comp_app _ _ _).symm.trans (congrArg (fun φ ↦ φ.app (op n)) h)

/-- The map `ord(Δ_* ℤ)_n^ι ⟶ Δ_* (O_E/ℓ^{n+1})`, `y ↦ ∑ i, b i • a(y i)`. -/
def diagonalSourceBasisMap (c : Chern l E (diagonalSurface S))
    {g : SpTowerShriek.Geometry l E b (diagonalImmersion S)}
    (p : CoefficientPullback l E b (diagonalImmersion S) g) (n : ℕ) {ι : Type (u + 1)}
    [Fintype ι] (β : ι → ULift.{u + 1} (SpTowerShriek.R l E n)) :
    Sheaf.addPi ((c.reduction.forget.F.obj (diagonalReducedSource c)).obj (op n)) ι ⟶
      (lowerStar AddCommGrpCat.{u + 1} (diagonalImmersion S)).obj
        ((levelAb l E (ProjectiveLine S) n).obj ((SpTowerShriek.ev l E (ProjectiveLine S) n).obj
          (coefficient (ProjectiveLine S) (Arings l E (ProjectiveLine S))))) :=
  ∑ i, Sheaf.addPiProj _ i ≫ (c.reduction.forget.F.map (diagonalSourceAdjunct c p)).app (op n) ≫
    (diagonalPushLevelIso c g n).hom ≫
      (lowerStar AddCommGrpCat.{u + 1} (diagonalImmersion S)).map
        (coefficientMul l E (ProjectiveLine S) n (β i))

theorem addPiMap_unit_comp_diagonalSourceBasisMap (c : Chern l E (diagonalSurface S))
    {g : SpTowerShriek.Geometry l E b (diagonalImmersion S)}
    (p : CoefficientPullback l E b (diagonalImmersion S) g) (n : ℕ) {ι : Type (u + 1)}
    [Fintype ι] (β : ι → ULift.{u + 1} (SpTowerShriek.R l E n)) :
    Sheaf.addPiMap ((c.reduction.model.adjunction.unit.app
        ((constant (diagonalSurface S)).obj (diagonalIntegralSource S))).app (op n)) ι ≫
      diagonalSourceBasisMap c p n β =
        (lowerStar AddCommGrpCat.{u + 1} (diagonalImmersion S)).map
          (basisQuotient (ProjectiveLine S) n β) := by
  rw [diagonalSourceBasisMap, Preadditive.comp_sum, basisQuotient, Functor.map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Category.assoc, Sheaf.addPiMap_comp_addPiProj, Category.assoc,
    reassoc_of% unit_comp_diagonalSourceAdjunct c p n, diagonalSourceLevel, Category.assoc,
    Iso.inv_hom_id_assoc, Functor.map_comp, Functor.map_comp]
  rfl

/-- The map `y ↦ ∑ i, b i • a(y i)` is an isomorphism for a basis `b` of `O_E/ℓ^{n+1}` over
`ℤ/ℓ^{n+1}`. -/
theorem isIso_diagonalSourceBasisMap (c : Chern l E (diagonalSurface S))
    {g : SpTowerShriek.Geometry l E b (diagonalImmersion S)}
    (p : CoefficientPullback l E b (diagonalImmersion S) g) (n : ℕ) {ι : Type (u + 1)}
    [Fintype ι] [DecidableEq ι] (β : ι → ULift.{u + 1} (SpTowerShriek.R l E n))
    (hβ : Function.Bijective fun t : ι → ULift.{u + 1} (ZMod (l ^ (n + 1))) ↦
      ∑ i, coefficientRingHom l E n (t i) * β i) :
    IsIso (diagonalSourceBasisMap c p n β) := by
  let Δ := lowerStar AddCommGrpCat.{u + 1} (diagonalImmersion S)
  let X := (constant (diagonalSurface S)).obj (diagonalIntegralSource S)
  have := SmoothOfRelativeDimension.smooth 1 (ProjectiveLine S ↘ S)
  have : LocallyOfFinitePresentation (ProjectiveLine S ↘ S) := inferInstance
  have : LocallyOfFinitePresentation (diagonalImmersion S) :=
    (inferInstance : LocallyOfFinitePresentation (pullback.diagonal (ProjectiveLine S ↘ S)))
  have := preservesFiniteColimits_lowerStar_of_isFinite_ab (diagonalImmersion S)
  obtain ⟨hz, ⟨hc⟩⟩ := powerSystem_ordinary_cokernel l (diagonalSurface S) c.reduction X
  let ev := (evaluation ℕᵒᵖ (DiagonalAb (diagonalSurface S))).obj (op n)
  have hX := Sheaf.isColimitAddPiCokernelCofork (isColimitCoforkMapOfIsColimit' ev hz hc) ι
  have hP := isColimitCoforkMapOfIsColimit' Δ _
    (isColimitBasisQuotient (ProjectiveLine S) n β hβ)
  refine cokernel_comparison_isIso hX hP ?_ _
    (addPiMap_unit_comp_diagonalSourceBasisMap c p n β)
  change Sheaf.addPiMap ((l ^ (n + 1)) • 𝟙 _) ι =
    Sheaf.addPiMap (Δ.map ((l ^ (n + 1)) • 𝟙 _)) ι
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]

end AlgebraicGeometry.ProEtale.SpTowerClasses
