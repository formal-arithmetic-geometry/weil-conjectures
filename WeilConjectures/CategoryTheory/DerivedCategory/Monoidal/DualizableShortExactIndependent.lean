/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.CategoryTheory.DerivedCategory.Monoidal.DualizableShortExact
public import WeilConjectures.CategoryTheory.DerivedCategory.Bounded.BoundedDualizableIndependent

/-! # Short exact sequences and dualizability in any localization universe -/

@[expose] public section

universe v u w

open CategoryTheory Limits MonoidalCategory

namespace DerivedCategory

variable {A : Type u} [Category.{v} A] [Abelian A] [IsGrothendieckAbelian.{v} A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalClosed A] [BraidedCategory A]
  [HasDerivedCategory.{w} A] [Abelian.HasFunctorialFlatResolution A]

/-- The degree-zero cokernel of a short exact sequence of dualizable objects is
dualizable for any chosen derived localization. -/
theorem isDualizable_singleFunctor_obj_of_shortExact_independent
    {S : ShortComplex A} (hS : S.ShortExact)
    (h₁ : IsDualizable S.X₁) (h₂ : IsDualizable S.X₂) :
    IsDualizable ((singleFunctor A 0).obj S.X₃) := by
  let S' := S.map (HomologicalComplex.single A (.up ℤ) 0)
  have hS' : S'.ShortExact := hS.map_of_exact _
  have := CochainComplex.mappingCone.quasiIso_descShortComplex hS'
  have : (CochainComplex.mappingCone S'.f).IsStrictlyGE (-1) := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro i hi
    rw [CochainComplex.mappingCone.isZero_X_iff]
    exact ⟨HomologicalComplex.isZero_single_obj_X _ _ _ _ (by lia),
      HomologicalComplex.isZero_single_obj_X _ _ _ _ (by lia)⟩
  have : (CochainComplex.mappingCone S'.f).IsStrictlyLE 0 := by
    rw [CochainComplex.isStrictlyLE_iff]
    intro i hi
    rw [CochainComplex.mappingCone.isZero_X_iff]
    exact ⟨HomologicalComplex.isZero_single_obj_X _ _ _ _ (by lia),
      HomologicalComplex.isZero_single_obj_X _ _ _ _ (by lia)⟩
  exact (isDualizable_Q_obj_independent _
    (-1) 0 (isDualizable_mappingCone_single_X h₁ h₂ S'.f)).of_iso
    (asIso (Q.map (CochainComplex.mappingCone.descShortComplex S')) ≪≫
      ((singleFunctorIsoCompQ A 0).app S.X₃).symm)

end DerivedCategory
