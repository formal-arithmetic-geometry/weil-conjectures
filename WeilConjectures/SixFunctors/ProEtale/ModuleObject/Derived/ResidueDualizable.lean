/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.InternalDerivedScalarComparisons
public import WeilConjectures.CategoryTheory.Sites.ConstantRingSheafMonObj
public import
  WeilConjectures.CategoryTheory.ProEtaleCoefficients.InternalModuleSectionwiseShortExact
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.PushResidueInputs
public import
  WeilConjectures.CategoryTheory.DerivedCategory.Monoidal.DualizableShortExactIndependent

/-! # Dualizability of the residue coefficient over the integral coefficient -/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory MonObj

namespace AlgebraicGeometry.ProEtale.CondensedRing

open PadicAlgCl Scheme

variable (ℓ : ℕ) [Fact ℓ.Prime] (E : Type) [Field E] [Algebra E (PadicAlgCl ℓ)]
  [Algebra ℚ_[ℓ] E] [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)]
  [FiniteDimensional ℚ_[ℓ] E]

/-- The integral coefficient as a monoid object. -/
@[instance_reducible]
noncomputable local instance residueIntegralMonObj :
    MonObj (Profinite.padicIntegersRingObj.{u} ℓ E) :=
  Sheaf.monObj_sheafCompose_obj _ (Profinite.padicIntegersCondensedRing ℓ E)

/-- The residue coefficient as a monoid object. -/
@[instance_reducible]
noncomputable local instance residueMonObj :
    MonObj (Profinite.continuousMapRingObj.{u} (integersResidueField ℓ E)) :=
  Sheaf.monObj_sheafCompose_obj _
    (Profinite.continuousMapRingSheaf (integersResidueField ℓ E))

/-- The integral coefficient is commutative. -/
noncomputable local instance integralComm :
    IsCommMonObj (Profinite.padicIntegersRingObj.{u} ℓ E) :=
  Profinite.isCommMonObj_padicIntegersRingObj ℓ E

/-- The residue coefficient is commutative. -/
noncomputable local instance residueComm :
    IsCommMonObj (Profinite.continuousMapRingObj.{u} (integersResidueField ℓ E)) :=
  Profinite.isCommMonObj_continuousMapRingObj _

/-- Point pullback preserves the braiding of coefficient objects. -/
noncomputable local instance residueLaxBraidedF (T : Scheme.{u}) :
    (upperStarFromPoint T).LaxBraided := laxBraided_upperStarFromPoint T

/-- Point pullback is lax monoidal. -/
noncomputable local instance residueMonoidalF (T : Scheme.{u}) :
    (upperStarFromPoint T).LaxMonoidal :=
  (laxBraided_upperStarFromPoint T).toLaxMonoidal

/-- The integral coefficient on a scheme is a monoid object. -/
noncomputable local instance siteIntegralMonObj (T : Scheme.{u}) :
    MonObj (condensedRingObj (Profinite.padicIntegersRingObj.{u} ℓ E) T) :=
  (upperStarFromPoint T).monObjObj (Profinite.padicIntegersRingObj ℓ E)

/-- The residue coefficient on a scheme is a monoid object. -/
noncomputable local instance siteResidueMonObj (T : Scheme.{u}) :
    MonObj (condensedRingObj
      (Profinite.continuousMapRingObj.{u} (integersResidueField ℓ E)) T) :=
  (upperStarFromPoint T).monObjObj
    (Profinite.continuousMapRingObj (integersResidueField ℓ E))

/-- The residue map on a scheme preserves multiplication. -/
noncomputable local instance siteResidueMapMonHom (T : Scheme.{u}) :
    IsMonHom (coefficientMap (Profinite.padicIntegersRingObjToResidueField ℓ E) T) :=
  Functor.isMonHom_map_of_monObj (upperStarFromPoint T)
    (residueIntegralMonObj ℓ E) (residueMonObj ℓ E)
    _ (inferInstance : IsMonHom (Profinite.padicIntegersRingObjToResidueField ℓ E))

/-- The residue field is dualizable as a derived integral module. -/
theorem isDualizable_residueReduction (T : Scheme.{u}) :
    IsDualizable (QuotientChange.B
      (Profinite.padicIntegersRingObjToResidueField ℓ E) T) := by
  obtain ⟨ϖ, hϖ⟩ := PadicAlgCl.isPrincipal_maximalIdeal_integers ℓ E
  rw [Ideal.submodule_span_eq] at hϖ
  let R := Profinite.padicIntegersRingObj.{u} ℓ E
  let A := Profinite.continuousMapRingObj.{u} (integersResidueField ℓ E)
  let φ := Profinite.padicIntegersRingObjToResidueField.{u} ℓ E
  let g : Mod.regular (condensedRingObj R T) ⟶
      (Mod.comap (coefficientMap φ T)).obj
        (Mod.regular (condensedRingObj A T)) :=
    Mod.homMk (coefficientMap φ T) (by
      change μ[condensedRingObj R T] ≫ coefficientMap φ T =
        (condensedRingObj R T) ◁ coefficientMap φ T ≫
          (coefficientMap φ T ▷ _) ≫ μ[_]
      rw [IsMonHom.mul_hom, tensorHom_def']
      exact Category.assoc _ _ _)
  have w : (padicIntegersRegularEndOfAlgebra T ℓ E ϖ) ≫ g = 0 := by
    apply (Mod.forget (condensedRingObj R T)).map_injective
    exact padicIntegersRegularEnd_hom_comp_residueField T ℓ E ϖ
      (hϖ ▸ Ideal.mem_span_singleton_self ϖ)
  let S := ShortComplex.mk (padicIntegersRegularEndOfAlgebra T ℓ E ϖ) g w
  have hs : S.ShortExact := by
    apply ShortExact.reflects_shortExact_of_faithful
      (Mod.forget (condensedRingObj R T))
    exact shortExact_padicIntegersRegularEnd T ℓ E ϖ hϖ
  have h := DerivedCategory.isDualizable_singleFunctor_obj_of_shortExact_independent hs
    (show IsDualizable (𝟙_ (QuotientChange.Modules
      (Profinite.padicIntegersRingObj ℓ E) T)) from ⟨inferInstance⟩)
    (show IsDualizable (𝟙_ (QuotientChange.Modules
      (Profinite.padicIntegersRingObj ℓ E) T)) from ⟨inferInstance⟩)
  exact h.of_iso ((DerivedCategory.singleFunctorIsoCompQ _ 0).app _).symm

end AlgebraicGeometry.ProEtale.CondensedRing
