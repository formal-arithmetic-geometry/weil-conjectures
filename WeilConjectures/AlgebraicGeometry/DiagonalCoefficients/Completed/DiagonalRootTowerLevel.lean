/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Completed.DiagonalFiniteCartierPullback
public import WeilConjectures.AlgebraicGeometry.DiagonalTrace.ClassLimitPresentation.DiagonalClassLimitPresentation
public import WeilConjectures.AlgebraicGeometry.DiagonalTrace.DiagonalRlimPullbackEndpoints
import WeilConjectures.AlgebraicGeometry.DiagonalTrace.DiagonalFiniteCartierEndomorphismDetection
import all WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Cyclic.DiagonalCyclicQuotientNormalizedSourceEndpointLemmas

/-! # Levelwise comparisons of normalized root towers

On a fixed level `n`, the reduced integral sources and the root towers of the limit
presentations of the diagonal on `W` and `W'` are identified with the supported finite
constants and the finite Tate lines, normalized by the integral generator and by the roots of
unity (`DiagonalSourceNormalization`, `FiniteRootNormalization`). This file shows:

* on every level, the tower class of a limit presentation is the finite Cartier class in
  normalized identifications (`ClassLimitPresentation.finiteLevel`);
* a termwise map of reduced integral sources normalized by the integral source pullback is the
  comparison `diagonalFiniteSourcePullback` in these identifications
  (`diagonalSourceTower_level`);
* the comparison `diagonalFiniteLinePullback`, in these identifications, is the inverse image of
  the roots of unity (`diagonalRootTower_level`);
* postcomposition with the finite Cartier class detects endomorphisms of the finite Tate line
  (`finiteCartierClass_comp_mk₀_injective`).
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
set_option synthInstance.maxSize 4096
universe u
attribute [local instance 20000] AlgebraicGeometry.ProEtale.DiagonalTraceLocalizations.ab
  AlgebraicGeometry.ProEtale.DiagonalTraceLocalizations.mod
  AlgebraicGeometry.ProEtale.DiagonalTraceLocalizations.systems

attribute [-instance] CategoryTheory.ConstantScalarRestriction.ringPreadditive
  CategoryTheory.ConstantScalarRestriction.fixedPreadditive
  CategoryTheory.ConstantScalarRestriction.ringZeroMorphisms
  CategoryTheory.ConstantScalarRestriction.fixedZeroMorphisms

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite
namespace AlgebraicGeometry.ProEtale.DiagonalCoefficients

open DiagonalTrace

variable (l : ℕ) [Fact l.Prime]

/-- The `Ext` structure on towers over the diagonal surface, with its category written as a
functor category. -/
abbrev diagonalSurfaceTowerHasExt (Y : Scheme.{u})
    [DiagonalTraceLocalizations l (diagonalSurface Y)] :
    HasExt.{u + 1} (ℕᵒᵖ ⥤ DiagonalMod l (diagonalSurface Y)) :=
  diagonalSurfaceSystemsHasExt l Y

attribute [local instance 20000] diagonalSurfaceTowerHasExt

variable {l} in
/-- The tower class of a limit presentation of the diagonal, for the `Ext` structure
`diagonalSurfaceTowerHasExt`. -/
def _root_.AlgebraicGeometry.ProEtale.DiagonalTrace.ClassLimitPresentation.extClass
    {Y : Scheme.{u}} [DiagonalTraceLocalizations l (diagonalSurface Y)]
    {hY : IsUnit (l : Γ(Y, ⊤))}
    {D : DiagonalDerivedReduction l (diagonalScalarExtension l (diagonalSurface Y))}
    (d : ClassLimitPresentation l Y hY D) :
    @Ext (ℕᵒᵖ ⥤ DiagonalMod l (diagonalSurface Y)) _ _ (diagonalSurfaceTowerHasExt l Y)
      (D.ordinary.E.obj (diagonalIntegralSource Y)) d.H 2 :=
  d.c

variable {l} in
/-- The tower class of a limit presentation of the diagonal is the derived image of the Kummer
boundary of the diagonal. -/
theorem _root_.AlgebraicGeometry.ProEtale.DiagonalTrace.ClassLimitPresentation.extClass_hom
    {Y : Scheme.{u}} [DiagonalTraceLocalizations l (diagonalSurface Y)]
    {hY : IsUnit (l : Γ(Y, ⊤))}
    {D : DiagonalDerivedReduction l (diagonalScalarExtension l (diagonalSurface Y))}
    (d : ClassLimitPresentation l Y hY D) :
    d.extClass.hom = d.a.inv ≫ D.T.map (diagonalIntegralBoundary Y).hom ≫ d.b.hom :=
  d.boundary_normalization

/-- Postcomposition with the finite Cartier class of the diagonal, as an `Ext` class, detects
endomorphisms of the finite Tate line. -/
theorem finiteCartierClass_comp_mk₀_injective (Y : Scheme.{u})
    [DiagonalTraceLocalizations l (diagonalSurface Y)] (hY : IsUnit (l : Γ(Y, ⊤))) (n : ℕ) :
    Function.Injective (fun f : (diagonalFiniteToPadic l n (diagonalSurface Y)).obj
        (geoCartierLine (diagonalResidue.{u} l n) (l ^ (n + 1))
          (cartierResidue_cast l (n + 1)) (diagonalSurface Y)) ⟶
        (diagonalFiniteToPadic l n (diagonalSurface Y)).obj
          (geoCartierLine (diagonalResidue.{u} l n) (l ^ (n + 1))
            (cartierResidue_cast l (n + 1)) (diagonalSurface Y)) ↦
      (finiteCartierClass l Y hY n).comp (Ext.mk₀ f) (add_zero 2)) := by
  intro f k h
  apply finiteCartierClass_endomorphism_injective l Y hY n
  have h' := congrArg Ext.hom h
  simp only [Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.comp_mk₀] at h'
  exact h'

variable {l} in
/-- The level `n` of the tower class of a limit presentation of the diagonal, as an `Ext` class
of sheaves of `ℤ_ℓ`-modules. -/
def _root_.AlgebraicGeometry.ProEtale.DiagonalTrace.ClassLimitPresentation.levelClass
    {Y : Scheme.{u}} [DiagonalTraceLocalizations l (diagonalSurface Y)]
    {hY : IsUnit (l : Γ(Y, ⊤))}
    {D : DiagonalDerivedReduction l (diagonalScalarExtension l (diagonalSurface Y))}
    (d : ClassLimitPresentation l Y hY D) (n : ℕ) :
    Ext ((D.ordinary.E.obj (diagonalIntegralSource Y)).obj (op n)) (d.H.obj (op n)) 2 :=
  d.extClass.mapExactFunctor ((evaluation ℕᵒᵖ (DiagonalMod l (diagonalSurface Y))).obj (op n))

variable {l} in
/-- On every level, the tower class of a limit presentation of the diagonal is the finite
Cartier class, in identifications of the level with the supported finite constant and the finite
Tate line normalized by the integral generator and by the roots of unity. -/
theorem _root_.AlgebraicGeometry.ProEtale.DiagonalTrace.ClassLimitPresentation.finiteLevel
    {Y : Scheme.{u}} [DiagonalTraceLocalizations l (diagonalSurface Y)]
    {hY : IsUnit (l : Γ(Y, ⊤))}
    {D : DiagonalDerivedReduction l (diagonalScalarExtension l (diagonalSurface Y))}
    (d : ClassLimitPresentation l Y hY D) (n : ℕ) :
    ∃ (s : (D.ordinary.E.obj (diagonalIntegralSource Y)).obj (op n) ≅
        (diagonalFiniteToPadic l n (diagonalSurface Y)).obj
          ((lowerStar (ModuleCat.{u + 1} (diagonalResidue.{u} l n)) (diagonalImmersion Y)).obj
            (geoCartierConstant (diagonalResidue.{u} l n) (ProjectiveLine Y))))
      (t : d.H.obj (op n) ≅ (diagonalFiniteToPadic l n (diagonalSurface Y)).obj
        (geoCartierLine (diagonalResidue.{u} l n) (l ^ (n + 1))
          (cartierResidue_cast l (n + 1)) (diagonalSurface Y))),
      DiagonalSourceNormalization l Y D.ordinary n s ∧
        FiniteRootNormalization l Y hY d.H d.roots n t ∧
        (Ext.mk₀ s.inv).comp
          ((d.levelClass n).comp (Ext.mk₀ t.hom) (add_zero 2)) (zero_add 2) =
          finiteCartierClass l Y hY n := by
  have h := d.finite_normalization
  unfold FiniteCartierNormalization diagonalFiniteCycleNormalization at h
  exact h n

/-- The integral generator of the supported finite constant of the diagonal is an epimorphism. -/
theorem cartierProIntegralGenerator_diagonal_epi (Y : Scheme.{u}) (n : ℕ) :
    Epi (cartierProIntegralGenerator (diagonalResidue.{u} l n) (diagonalImmersion Y)) :=
  cyclic_generator_epi l Y n

/-- A termwise map `σ` of reduced integral sources, normalized by the integral source pullback,
is on level `n` the comparison of the supported finite constants, in all normalized
identifications of the levels with the supported finite constants. -/
theorem diagonalSourceTower_level {Y Y' : Scheme.{u}} (g : Y' ⟶ Y)
    [DiagonalTraceLocalizations l (diagonalSurface Y)]
    [DiagonalTraceLocalizations l (diagonalSurface Y')]
    (geometry : BaseSquares g)
    (E : DiagonalReductionPresentation l (diagonalScalarExtension l (diagonalSurface Y)))
    (E' : DiagonalReductionPresentation l (diagonalScalarExtension l (diagonalSurface Y')))
    (σ : ((Functor.whiskeringRight ℕᵒᵖ _ _).obj
          (diagonalRlimPull l (baseW g))).obj
        (E.E.obj (diagonalIntegralSource Y)) ⟶ E'.E.obj (diagonalIntegralSource Y'))
    (n : ℕ)
    (hσ : (diagonalScalarAdjunction l (diagonalSurface Y)).unit.app (diagonalIntegralSource Y) ≫
        (diagonalForget l (diagonalSurface Y)).map
          ((E.π n).app (diagonalIntegralSource Y) ≫
          ((upperStarLowerStarAdjunction (ModuleCat.{u + 1} (ULift.{u + 1} ℤ_[l]))
            (baseW g)).homEquiv _ _) (σ.app (op n))) =
      ((upperStarLowerStarAdjunction Ab.{u + 1} (baseW g)).homEquiv _ _)
          (diagonalBoundarySource (baseW g) (baseP g) ⟨geometry.diagonal_square.symm⟩) ≫
        (lowerStar Ab.{u + 1} (baseW g)).map
          ((diagonalScalarAdjunction l (diagonalSurface Y')).unit.app
              (diagonalIntegralSource Y') ≫
            (diagonalForget l (diagonalSurface Y')).map
              ((E'.π n).app (diagonalIntegralSource Y'))))
    (s : (E.E.obj (diagonalIntegralSource Y)).obj (op n) ≅
      (diagonalFiniteToPadic l n (diagonalSurface Y)).obj
        ((lowerStar (ModuleCat.{u + 1} (diagonalResidue.{u} l n)) (diagonalImmersion Y)).obj
          (geoCartierConstant (diagonalResidue.{u} l n) (ProjectiveLine Y))))
    (s' : (E'.E.obj (diagonalIntegralSource Y')).obj (op n) ≅
      (diagonalFiniteToPadic l n (diagonalSurface Y')).obj
        ((lowerStar (ModuleCat.{u + 1} (diagonalResidue.{u} l n)) (diagonalImmersion Y')).obj
          (geoCartierConstant (diagonalResidue.{u} l n) (ProjectiveLine Y'))))
    (hs : DiagonalSourceNormalization l Y E n s)
    (hs' : DiagonalSourceNormalization l Y' E' n s') :
    (diagonalRlimPull l (baseW g)).map s.inv ≫ σ.app (op n) ≫
        s'.hom = diagonalFiniteSourcePullback l g geometry n := by
  unfold DiagonalSourceNormalization at hs hs'
  have h₁ := eq_of_heq hs
  have h₂ := eq_of_heq hs'
  have : (diagonalForget l (diagonalSurface Y)).Faithful := by
    unfold diagonalForget
    infer_instance
  have := cartierProIntegralGenerator_diagonal_epi l Y n
  apply ((upperStarLowerStarAdjunction (ModuleCat.{u + 1} (ULift.{u + 1} ℤ_[l]))
    (baseW g)).homEquiv _ _).injective
  apply (diagonalForget l (diagonalSurface Y)).map_injective
  apply (cancel_epi (cartierProIntegralGenerator (diagonalResidue.{u} l n)
    (diagonalImmersion Y))).1
  have hU : (diagonalForget l (diagonalSurface Y)).map
      ((lowerStar (ModuleCat.{u + 1} (ULift.{u + 1} ℤ_[l])) (baseW g)).map s'.hom) =
      (lowerStar Ab.{u + 1} (baseW g)).map ((diagonalForget l (diagonalSurface Y')).map s'.hom) :=
    rfl
  have hσ' := hσ
  simp only [Functor.map_comp, Functor.comp_obj, evaluation_obj_obj] at hσ'
  rw [diagonalFiniteSourcePullback_generator, ← h₁, Adjunction.homEquiv_naturality_left,
    Adjunction.homEquiv_naturality_right]
  simp only [Functor.map_comp, Category.assoc]
  rw [← Functor.map_comp_assoc (diagonalForget l (diagonalSurface Y)) s.hom, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.id_comp, reassoc_of% hσ', hU, ← h₂]
  simp only [Functor.map_comp]

/-- In identifications of the levels of two root towers with the finite Tate lines normalized
by the roots of unity, the comparison of the finite Tate lines is the inverse image of the roots
of unity. -/
theorem diagonalRootTower_level {Y Y' : Scheme.{u}} (g : Y' ⟶ Y)
    [DiagonalTraceLocalizations l (diagonalSurface Y)]
    [DiagonalTraceLocalizations l (diagonalSurface Y')]
    (hY : IsUnit (l : Γ(Y, ⊤))) (hY' : IsUnit (l : Γ(Y', ⊤)))
    (H : DiagonalSystems l (diagonalSurface Y))
    (roots : H ⋙ diagonalForget l (diagonalSurface Y) ≅
      Scheme.proEtaleRootsOfUnityTower (diagonalSurface Y) l (Fact.out : l.Prime))
    (H' : DiagonalSystems l (diagonalSurface Y'))
    (roots' : H' ⋙ diagonalForget l (diagonalSurface Y') ≅
      Scheme.proEtaleRootsOfUnityTower (diagonalSurface Y') l (Fact.out : l.Prime))
    (n : ℕ) (τ : Etale.OrdinaryFiniteTwistTransport (diagonalResidue.{u} l n) (l ^ (n + 1))
      (cartierResidue_cast l (n + 1)))
    (t : H.obj (op n) ≅ (diagonalFiniteToPadic l n (diagonalSurface Y)).obj
        (geoCartierLine (diagonalResidue.{u} l n) (l ^ (n + 1))
          (cartierResidue_cast l (n + 1)) (diagonalSurface Y)))
    (t' : H'.obj (op n) ≅ (diagonalFiniteToPadic l n (diagonalSurface Y')).obj
        (geoCartierLine (diagonalResidue.{u} l n) (l ^ (n + 1))
          (cartierResidue_cast l (n + 1)) (diagonalSurface Y')))
    (ht : FiniteRootNormalization l Y hY H roots n t)
    (ht' : FiniteRootNormalization l Y' hY' H' roots' n t') :
    (diagonalForget l (diagonalSurface Y)).map
      (((upperStarLowerStarAdjunction (ModuleCat.{u + 1} (ULift.{u + 1} ℤ_[l]))
        (baseW g)).homEquiv _ _)
          ((diagonalRlimPull l (baseW g)).map t.hom ≫
            (diagonalFiniteLinePullback l g hY n τ).hom ≫ t'.inv)) =
    roots.hom.app (op n) ≫
      Scheme.proEtaleRootsOfUnityDirectImageMap (baseW g) (l ^ (n + 1)) ≫
      (lowerStar Ab.{u + 1} (baseW g)).map (roots'.inv.app (op n)) := by
  unfold FiniteRootNormalization at ht ht'
  have h₁ := eq_of_heq ht
  have h₂ := eq_of_heq ht'
  have hU : (diagonalForget l (diagonalSurface Y)).map
      ((lowerStar (ModuleCat.{u + 1} (ULift.{u + 1} ℤ_[l])) (baseW g)).map t'.inv) =
      (lowerStar Ab.{u + 1} (baseW g)).map ((diagonalForget l (diagonalSurface Y')).map t'.inv) :=
    rfl
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
    Functor.map_comp, Functor.map_comp, h₁, Category.assoc,
    reassoc_of% (diagonalFiniteLinePullback_root l g hY hY' n τ), hU, ← Functor.map_comp]
  congr 3
  rw [← cancel_epi (roots'.hom.app (op n)), ← Category.assoc, ← h₂, ← Functor.map_comp,
    Iso.hom_inv_id, CategoryTheory.Functor.map_id, Iso.hom_inv_id_app]
  rfl

end AlgebraicGeometry.ProEtale.DiagonalCoefficients
