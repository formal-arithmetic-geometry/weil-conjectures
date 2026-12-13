/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.SpTowerClasses.Class.TowerClassDiagonalChern
public import WeilConjectures.AlgebraicGeometry.SpTowerClasses.Class.TowerClassFiniteDiagonal
public import WeilConjectures.CategoryTheory.DerivedCategory.SingleCounitComparison
import WeilConjectures.AlgebraicGeometry.SpTowerClasses.TowerReductionMateInvertible
import WeilConjectures.AlgebraicGeometry.SpTowerClasses.Chern.TowerChernScalarUnit
import WeilConjectures.AlgebraicGeometry.ExactDerivedAdjunctionSingleCounit

/-!
# The supported source of the diagonal class

Let `Δ : P ⟶ W = P ×_S P` be the diagonal of the projective line, and let `c` be normalized Chern
data on `W`. The supported source of the diagonal class is the scalar extension of the integral
reduction of the constant tower `Δ_* ℤ`, and the diagonal class needs an identification of it with
the direct image `Δ_* O_E` of the coefficient unit, compatible with the units. We reduce this
identification to two statements about ordinary systems: the derived scalar extension is computed
by the ordinary one on the reduction `ord(Δ_* ℤ)` of `Δ_* ℤ`, and the map
`E(ord(Δ_* ℤ)) ⟶ Δ_* O_E` adjoint to a map of towers `θ : Δ_* ℤ ⟶ Δ_* O_E` which sends the
supported unit to the unit is invertible.

## Main definitions

* `AlgebraicGeometry.ProEtale.SpTowerClasses.Diagonal.ofSupportedSource`: the diagonal construction
  from these two statements.

## Main statements

* `AlgebraicGeometry.ProEtale.SpTowerClasses.isIso_reduction_epsilon_single_constant`: the integral
  reduction of a constant tower of `ℓ`-torsion free sheaves is computed by the ordinary reduction.
* `SpTowerClasses.unitArrow_comp_singleFunctorCompRightDerivedFunctorIso`: the unit of the
  diagonal geometry on the coefficient unit is the ordinary unit.

## Implementation details

The integral reduction and the scalar extension are left derived functors, with counits `ε` on
complexes. On a single complex these counits give maps `T (X[0]) ⟶ (F X)[0]`
(`DerivedCategory.singleCounit`), and the normalizations of `c` say that on the units these maps
are the ordinary units followed by the integer and scalar generators. Everything then reduces to
an equation of ordinary systems, which is the adjoint of the normalization of `θ`.
-/

@[expose] public noncomputable section
set_option autoImplicit false

attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall

universe u

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme WeilConjectures

namespace AlgebraicGeometry.ProEtale.SpTowerClasses

private theorem mono_nsmul_id_of_iso {C : Type*} [Category C] [Preadditive C] {X Y : C}
    (e : X ≅ Y) (k : ℕ) [Mono (k • 𝟙 Y)] : Mono (k • 𝟙 X) := by
  have : k • 𝟙 X = e.hom ≫ (k • 𝟙 Y) ≫ e.inv := by
    simp only [Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp,
      Iso.hom_inv_id]
  rw [this]
  infer_instance

/-- Multiplication by a nonzero integer on the constant sheaf `ℤ` is a monomorphism. -/
theorem mono_nsmul_constantInteger (T : Scheme.{u}) (k : ℕ) (hk : k ≠ 0) :
    Mono (k • 𝟙 ((constantSheaf (Scheme.ProEt.topology T) AddCommGrpCat.{u + 1}).obj
      (AddCommGrpCat.of (ULift.{u + 1} ℤ)))) := by
  have hm : Mono (k • 𝟙 (AddCommGrpCat.of (ULift.{u + 1} ℤ))) := by
    rw [AddCommGrpCat.mono_iff_injective]
    intro x y h
    have h' := congrArg ULift.down h
    change k • x.down = k • y.down at h'
    exact ULift.ext (smul_right_injective ℤ (by exact_mod_cast hk) h')
  have h := (constantSheaf (Scheme.ProEt.topology T) AddCommGrpCat.{u + 1}).map_mono
    (k • 𝟙 (AddCommGrpCat.of (ULift.{u + 1} ℤ)))
  rwa [Functor.map_nsmul, CategoryTheory.Functor.map_id] at h

/-- Multiplication by a nonzero integer on the supported integers `Δ_* ℤ` is a
monomorphism. -/
theorem mono_nsmul_diagonalIntegralSource (S : Scheme.{u}) (k : ℕ) (hk : k ≠ 0) :
    Mono (k • 𝟙 (diagonalIntegralSource S)) := by
  have := mono_nsmul_constantInteger (ProjectiveLine S) k hk
  have h := (lowerStar AddCommGrpCat.{u + 1} (diagonalImmersion S)).map_mono
    (k • 𝟙 ((constantSheaf (Scheme.ProEt.topology (ProjectiveLine S))
      AddCommGrpCat.{u + 1}).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ))))
  rwa [Functor.map_nsmul, CategoryTheory.Functor.map_id] at h

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]

/-- The integral reduction of a constant tower of `ℓ`-torsion free sheaves is computed by the
ordinary reduction. -/
theorem isIso_reduction_epsilon_single_constant {T : Scheme.{u}} (r : Reduction T (Rrings l T))
    (X : DiagonalAb T) (hX : ∀ k : ℕ, k ≠ 0 → Mono (k • 𝟙 X)) :
    IsIso (r.model.epsilon.app
      ((HomologicalComplex.single (Ab T) (.up ℤ) 0).obj ((constant T).obj X))) := by
  apply reduction_epsilon_isIso_of_regular l T r
  intro i n
  by_cases hi : i = 0
  · subst hi
    have : Mono (l ^ (n + 1) • 𝟙 (((evaluation ℕᵒᵖ (DiagonalAb T)).obj (op n)).obj
        ((constant T).obj X))) := hX (l ^ (n + 1)) (pow_ne_zero _ (Fact.out : l.Prime).ne_zero)
    exact mono_nsmul_id_of_iso ((evaluation ℕᵒᵖ (DiagonalAb T)).obj (op n) |>.mapIso
      (HomologicalComplex.singleObjXSelf (.up ℤ) 0 ((constant T).obj X))) _
  · have hz := (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0
      ((constant T).obj X) i hi).obj (op n)
    exact ⟨fun _ _ _ ↦ hz.eq_of_tgt _ _⟩

section Normalization

variable {T : Scheme.{u}} (c : Chern l E T)

/-- The ordinary adjunct `ord(ℤ) ⟶ O` of the integer generator. -/
def integerCounit : c.reduction.ordinary.obj (integers T) ⟶ coefficient T (Rrings l T) :=
  (c.reduction.model.adjunction.homEquiv _ _).symm
    (integerGenerator T (Rrings l T) c.reduction.forget)

/-- The ordinary adjunct `E(O) ⟶ O_E` of the scalar generator. -/
def scalarCounit : c.scalar.model.E.obj (coefficient T (Rrings l T)) ⟶
    coefficient T (Arings l E T) :=
  (c.scalar.ordinaryAdjunction.homEquiv _ _).symm (scalarGenerator l E T)

include c in
/-- The integral reduction of the integers is computed by the ordinary reduction. -/
theorem isIso_reduction_epsilon_integers :
    IsIso (c.reduction.model.epsilon.app
      ((HomologicalComplex.single (Ab T) (.up ℤ) 0).obj (integers T))) :=
  isIso_reduction_epsilon_single_constant l c.reduction _
    (fun k hk ↦ mono_nsmul_constantInteger T k hk)

/-- For normalized Chern data, the integral reduction of the integers is the ordinary
reduction followed by the integer generator. -/
theorem singleCounit_comp_integerCounit (hc : c.Normalized l E) :
    DerivedCategory.singleCounit c.reduction.model.epsilon (integers T) ≫
      (DerivedCategory.singleFunctor _ 0).map (integerCounit l E c) = c.unitIso.hom := by
  apply (c.reduction.derivedAdjunction.homEquiv _ _).injective
  apply (cancel_mono ((c.reduction.forget.F.mapDerivedCategorySingleFunctor 0).hom.app
    (coefficient T (Rrings l T)))).1
  rw [DerivedCategory.homEquiv_singleCounit_comp c.reduction.model.epsilon
    c.reduction.model.adjunction c.reduction.derivedAdjunction _
    (c.reduction.model.transpose _ _ _)]
  rw [integerCounit, Equiv.apply_symm_apply]
  exact hc.1.symm

/-- For normalized Chern data, the derived scalar extension of the coefficient unit is the
ordinary one followed by the scalar generator. -/
theorem singleCounit_comp_scalarCounit (hc : c.Normalized l E) :
    DerivedCategory.singleCounit c.scalar.model.ε (coefficient T (Rrings l T)) ≫
      (DerivedCategory.singleFunctor _ 0).map (scalarCounit l E c) = c.scalarUnit.hom := by
  apply (c.scalar.adjunction.homEquiv _ _).injective
  apply (cancel_mono (((SemilinearSections.res.{u + 1, u, u + 1}
    (coefficientSystemMap l E T)).mapDerivedCategorySingleFunctor 0).hom.app
      (coefficient T (Arings l E T)))).1
  rw [DerivedCategory.homEquiv_singleCounit_comp c.scalar.model.ε
    c.scalar.ordinaryAdjunction c.scalar.adjunction _
    (c.scalar.transpose_model _ _ (coefficient_isKFlat T (Rrings l T)) _)]
  rw [scalarCounit, Equiv.apply_symm_apply]
  exact hc.2.2.symm

include c in
/-- The derived scalar extension of the coefficient unit is computed by the ordinary one. -/
theorem isIso_scalar_epsilon_coefficient :
    IsIso (c.scalar.model.ε.app
      ((HomologicalComplex.single (Systems T (Rrings l T)) (.up ℤ) 0).obj
        (coefficient T (Rrings l T)))) :=
  c.scalar.model.computes _ (coefficient_isKFlat T (Rrings l T))

/-- For a normalized Chern datum, the ordinary adjunct `ord(ℤ) ⟶ O` is an isomorphism. -/
theorem isIso_integerCounit (hc : c.Normalized l E) : IsIso (integerCounit l E c) := by
  have := isIso_reduction_epsilon_integers l E c
  have := DerivedCategory.isIso_singleCounit c.reduction.model.epsilon (integers T)
  have : IsIso ((DerivedCategory.singleFunctor _ 0).map (integerCounit l E c)) := by
    have h := singleCounit_comp_integerCounit l E c hc
    rw [← IsIso.eq_inv_comp] at h
    rw [h]
    infer_instance
  exact isIso_of_fully_faithful (DerivedCategory.singleFunctor _ 0) _

/-- For a normalized Chern datum, the ordinary adjunct `E(O) ⟶ O_E` is an isomorphism. -/
theorem isIso_scalarCounit (hc : c.Normalized l E) : IsIso (scalarCounit l E c) := by
  have := isIso_scalar_epsilon_coefficient l E c
  have := DerivedCategory.isIso_singleCounit c.scalar.model.ε (coefficient T (Rrings l T))
  have : IsIso ((DerivedCategory.singleFunctor _ 0).map (scalarCounit l E c)) := by
    have h := singleCounit_comp_scalarCounit l E c hc
    rw [← IsIso.eq_inv_comp] at h
    rw [h]
    infer_instance
  exact isIso_of_fully_faithful (DerivedCategory.singleFunctor _ 0) _

end Normalization

/-- The unit of the derived geometric adjunction of the diagonal on the coefficient unit is the
ordinary unit, after the identification of the derived direct image of a single object. -/
theorem unitArrow_comp_singleFunctorCompRightDerivedFunctorIso {b : SpTowerShriek.Base l E}
    {S : Scheme.{u}} {g : SpTowerShriek.Geometry l E b (diagonalImmersion S)}
    (p : CoefficientPullback l E b (diagonalImmersion S) g) :
    unitArrow l E p ≫ g.push.singleFunctorCompRightDerivedFunctorIso.hom.app
        (coefficient (ProjectiveLine S) (Arings l E (ProjectiveLine S))) =
      (DerivedCategory.singleFunctor _ 0).map (g.ordinaryAdjunction.homEquiv _ _ p.iso.hom) := by
  have h : unitArrow l E p = ((SpTowerShriek.adjunction l E b g).homEquiv _ _)
      ((g.pull.mapDerivedCategorySingleFunctor 0).hom.app
          (coefficient (diagonalSurface S) (Arings l E (diagonalSurface S))) ≫
        (DerivedCategory.singleFunctor _ 0).map p.iso.hom) := by
    rw [Adjunction.homEquiv_unit]
    rfl
  rw [h]
  exact g.ordinaryAdjunction.exact_derivedAdjunction_single_homEquiv _ _ p.iso.hom

section Source

variable {l E} {b : SpTowerShriek.Base l E} {S : Scheme.{u}}

/-- The ordinary reduction `ord(Δ_* ℤ)` of the constant tower of supported integers. -/
abbrev diagonalReducedSource (c : Chern l E (diagonalSurface S)) :
    Systems (diagonalSurface S) (Rrings l (diagonalSurface S)) :=
  c.reduction.ordinary.obj ((constant (diagonalSurface S)).obj (diagonalIntegralSource S))

/-- The ordinary map `E(ord(Δ_* ℤ)) ⟶ Δ_* O_E` adjoint to a map of towers
`Δ_* ℤ ⟶ Δ_* O_E`. -/
def diagonalSourceMap (c : Chern l E (diagonalSurface S))
    (g : SpTowerShriek.Geometry l E b (diagonalImmersion S))
    (θ : (constant (diagonalSurface S)).obj (diagonalIntegralSource S) ⟶
      c.reduction.forget.F.obj ((SemilinearSections.res.{u + 1, u, u + 1}
        (coefficientSystemMap l E (diagonalSurface S))).obj
          (g.push.obj (coefficient (ProjectiveLine S) (Arings l E (ProjectiveLine S)))))) :
    c.scalar.model.E.obj (diagonalReducedSource c) ⟶
      g.push.obj (coefficient (ProjectiveLine S) (Arings l E (ProjectiveLine S))) :=
  (c.scalar.ordinaryAdjunction.homEquiv _ _).symm
    ((c.reduction.model.adjunction.homEquiv _ _).symm θ)

/-- The identification of the supported source with `Δ_* O_E`, from an invertible ordinary
source map and the computation of the derived scalar extension on `ord(Δ_* ℤ)`. -/
def diagonalSourceIso (c : Chern l E (diagonalSurface S))
    (g : SpTowerShriek.Geometry l E b (diagonalImmersion S))
    (hε : IsIso (c.scalar.model.ε.app ((HomologicalComplex.single _ (.up ℤ) 0).obj
      (diagonalReducedSource c))))
    (a : c.scalar.model.E.obj (diagonalReducedSource c) ≅
      g.push.obj (coefficient (ProjectiveLine S) (Arings l E (ProjectiveLine S)))) :
    diagonalExtendedSource l E c ≅
      (SpTowerShriek.push l E b g).obj
        (unit (ProjectiveLine S) (Arings l E (ProjectiveLine S))) :=
  have := isIso_reduction_epsilon_single_constant l c.reduction (diagonalIntegralSource S)
    (fun k hk ↦ mono_nsmul_diagonalIntegralSource S k hk)
  have := DerivedCategory.isIso_singleCounit c.reduction.model.epsilon
    ((constant (diagonalSurface S)).obj (diagonalIntegralSource S))
  have := DerivedCategory.isIso_singleCounit c.scalar.model.ε (diagonalReducedSource c)
  c.scalar.T.mapIso (asIso (DerivedCategory.singleCounit c.reduction.model.epsilon
      ((constant (diagonalSurface S)).obj (diagonalIntegralSource S)))) ≪≫
    asIso (DerivedCategory.singleCounit c.scalar.model.ε (diagonalReducedSource c)) ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso a ≪≫
    (g.push.singleFunctorCompRightDerivedFunctorIso.app
      (coefficient (ProjectiveLine S) (Arings l E (ProjectiveLine S)))).symm

/-- The supported coefficient generator followed by the identification of the supported source
with `Δ_* O_E` is the coefficient unit of the derived geometric adjunction. -/
theorem diagonalExtendedUnit_comp_diagonalSourceIso (c : Chern l E (diagonalSurface S))
    (hc : c.Normalized l E)
    (g : SpTowerShriek.Geometry l E b (diagonalImmersion S))
    (p : CoefficientPullback l E b (diagonalImmersion S) g)
    (hε : IsIso (c.scalar.model.ε.app ((HomologicalComplex.single _ (.up ℤ) 0).obj
      (diagonalReducedSource c))))
    (a : c.scalar.model.E.obj (diagonalReducedSource c) ≅
      g.push.obj (coefficient (ProjectiveLine S) (Arings l E (ProjectiveLine S))))
    (ha : c.scalar.model.E.map (c.reduction.ordinary.map
        ((constant (diagonalSurface S)).map (supportedIntegralUnit S))) ≫ a.hom =
      c.scalar.model.E.map (integerCounit l E c) ≫ scalarCounit l E c ≫
        g.ordinaryAdjunction.homEquiv _ _ p.iso.hom) :
    diagonalExtendedUnit l E c ≫ (diagonalSourceIso c g hε a).hom = unitArrow l E p := by
  let σ := (constant (diagonalSurface S)).map (supportedIntegralUnit S)
  let κ := integerCounit l E c
  let e₀ := scalarCounit l E c
  have := isIso_integerCounit l E c hc
  have := isIso_scalarCounit l E c hc
  have h₁ := DerivedCategory.singleCounit_naturality c.reduction.model.epsilon σ
  have h₂ : c.unitIso.inv ≫ DerivedCategory.singleCounit c.reduction.model.epsilon
      (integers (diagonalSurface S)) = (DerivedCategory.singleFunctor _ 0).map (inv κ) := by
    rw [Functor.map_inv, ← cancel_mono ((DerivedCategory.singleFunctor _ 0).map κ),
      Category.assoc, singleCounit_comp_integerCounit l E c hc, IsIso.inv_hom_id,
      Iso.inv_hom_id]
  have h₃ := DerivedCategory.singleCounit_naturality c.scalar.model.ε
    (inv κ ≫ c.reduction.ordinary.map σ)
  have h₄ : c.scalarUnit.inv ≫ DerivedCategory.singleCounit c.scalar.model.ε
      (coefficient (diagonalSurface S) (Rrings l (diagonalSurface S))) =
        (DerivedCategory.singleFunctor _ 0).map (inv e₀) := by
    rw [Functor.map_inv, ← cancel_mono ((DerivedCategory.singleFunctor _ 0).map e₀),
      Category.assoc, singleCounit_comp_scalarCounit l E c hc, IsIso.inv_hom_id,
      Iso.inv_hom_id]
  have h₅ : inv e₀ ≫ c.scalar.model.E.map (inv κ ≫ c.reduction.ordinary.map σ) ≫ a.hom =
      g.ordinaryAdjunction.homEquiv _ _ p.iso.hom := by
    rw [Functor.map_comp, Category.assoc, ha, Functor.map_inv, IsIso.inv_hom_id_assoc,
      IsIso.inv_hom_id_assoc]
  rw [← cancel_mono (g.push.singleFunctorCompRightDerivedFunctorIso.hom.app
    (coefficient (ProjectiveLine S) (Arings l E (ProjectiveLine S)))),
    unitArrow_comp_singleFunctorCompRightDerivedFunctorIso, ← h₅]
  have hin : (c.unitIso.inv ≫ c.reduction.derived.map
      ((DerivedCategory.singleFunctor _ 0).map σ)) ≫
      DerivedCategory.singleCounit c.reduction.model.epsilon
        ((constant (diagonalSurface S)).obj (diagonalIntegralSource S)) =
      (DerivedCategory.singleFunctor _ 0).map (inv κ ≫ c.reduction.ordinary.map σ) := by
    rw [Category.assoc, h₁, reassoc_of% h₂, Functor.map_comp]
  simp only [diagonalExtendedUnit, diagonalSourceIso, Iso.trans_hom, Functor.mapIso_hom,
    asIso_hom, Iso.symm_hom, Iso.app_inv, Category.assoc, Iso.inv_hom_id_app]
  erw [Category.comp_id]
  rw [← Functor.map_comp_assoc, hin, reassoc_of% h₃, reassoc_of% h₄]
  erw [← Functor.map_comp, ← Functor.map_comp]
  rfl

/-- The diagonal construction from the computation of the derived scalar extension on
`ord(Δ_* ℤ)` and an identification `E(ord(Δ_* ℤ)) ≅ Δ_* O_E` normalized on the units. -/
def Diagonal.ofSupportedSource (c : Chern l E (diagonalSurface S)) (hc : c.Normalized l E)
    (g : SpTowerShriek.Geometry l E b (diagonalImmersion S))
    (p : CoefficientPullback l E b (diagonalImmersion S) g)
    (hε : IsIso (c.scalar.model.ε.app ((HomologicalComplex.single _ (.up ℤ) 0).obj
      (diagonalReducedSource c))))
    (a : c.scalar.model.E.obj (diagonalReducedSource c) ≅
      g.push.obj (coefficient (ProjectiveLine S) (Arings l E (ProjectiveLine S))))
    (ha : c.scalar.model.E.map (c.reduction.ordinary.map
        ((constant (diagonalSurface S)).map (supportedIntegralUnit S))) ≫ a.hom =
      c.scalar.model.E.map (integerCounit l E c) ≫ scalarCounit l E c ≫
        g.ordinaryAdjunction.homEquiv _ _ p.iso.hom) :
    Diagonal l E b S c :=
  Diagonal.ofSourceIso l E c g p (diagonalSourceIso c g hε a)
    (diagonalExtendedUnit_comp_diagonalSourceIso c hc g p hε a ha)

end Source

end AlgebraicGeometry.ProEtale.SpTowerClasses

attribute [instance high] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall
