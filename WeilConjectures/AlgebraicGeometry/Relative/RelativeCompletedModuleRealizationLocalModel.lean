/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.Relative.RelativeCompletedModuleRealizationExact
import WeilConjectures.Algebra.Category.ModuleCat.Sheaf.RestrictScalarsUnit
import WeilConjectures.CategoryTheory.Sites.ConstantSheafLocallySurjective
import all WeilConjectures.AlgebraicGeometry.Relative.RelativeCompletedModuleRealizationExact
import all WeilConjectures.AlgebraicGeometry.Adic.AdicLisseRelativeRestriction
import all WeilConjectures.AlgebraicGeometry.Pbc.PbcFinitePullbackConstructibility
import all WeilConjectures.AlgebraicGeometry.Completed.Constant.CompletedConstantRankOneComparison
import WeilConjectures.AlgebraicGeometry.AdicCoefficientDatumCompleted
import WeilConjectures.AlgebraicGeometry.Adic.AdicCoefficientDatumCompletedSupplement
import WeilConjectures.AlgebraicGeometry.ProfiniteCoefficientInverseImage
import WeilConjectures.AlgebraicGeometry.StrictTowerOperations

/-! # Local models of the relative completed module realization

## References

* Stacks Project, Tags 03EK, 093J--093M and 09BT (clause (3))
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option synthInstance.maxSize 1024

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry.Scheme

/-- The inverse image of a constant quotient map of rings is locally surjective. -/
theorem isLocallySurjective_inverseImage_constantSheaf_map_mk {X Y : Scheme.{u}} (h : Y ⟶ X)
    {A : Type (u + 1)} [CommRing A] (I : Ideal A) (n : ℕ) :
    Presheaf.IsLocallySurjective (ProEt.topology Y)
      ((adicLisseForget Y).map ((adicTowerInverseImage h).map
        ((constantSheaf (ProEt.topology X) CommRingCat.{u + 1}).map
          (CommRingCat.ofHom (Ideal.Quotient.mk (I ^ (n + 1))))))).hom := by
  let F := adicTowerInverseImage h
  let cY := constantSheaf (ProEt.topology Y) CommRingCat.{u + 1}
  let g := CommRingCat.ofHom (Ideal.Quotient.mk (I ^ (n + 1)))
  let κ := proEtaleConstantComparison h
  have := exchangeConstantComparison_isIso h A
  have := exchangeConstantComparison_isIso h (A ⧸ I ^ (n + 1))
  have hfac : F.map ((constantSheaf (ProEt.topology X) CommRingCat.{u + 1}).map g) =
      κ.app _ ≫ cY.map g ≫ inv (κ.app _) := by
    rw [← κ.naturality_assoc g, IsIso.hom_inv_id, Category.comp_id]
    rfl
  have hs : Presheaf.IsLocallySurjective (ProEt.topology Y)
      ((adicLisseForget Y).map (cY.map g)).hom := by
    let : EssentiallySmall.{u + 1} Y.ProEt := essentiallySmallSelf.{0, u, u + 1} _
    let : (ProEt.topology Y).WEqualsLocallyBijective CommRingCat.{u + 1} :=
      GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall _
    have := constantSheaf_map_isLocallySurjective (ProEt.topology Y) g
      Ideal.Quotient.mk_surjective
    rw [Presheaf.isLocallySurjective_iff_whisker_forget] at this ⊢
    exact this
  have : Sheaf.IsLocallySurjective ((adicLisseForget Y).map (cY.map g)) := hs
  rw [hfac, Functor.map_comp, Functor.map_comp]
  exact inferInstanceAs (Sheaf.IsLocallySurjective _)


private theorem constantCoefficients_hom {X Y : Scheme.{u}} (h : Y ⟶ X)
    (A : Type (u + 1)) [CommRing A] :
    (constantCoefficients h A).hom =
      proEtaleConstantInverseImageMap h CommRingCat.{u + 1} (CommRingCat.of A) := by
  rw [constantCoefficients]
  rfl

/-- The exact relative realization of completion modules: its value on the free module of
rank one is the unit, and finite modules are relatively adic-lisse local models at every
pro-etale object. -/
theorem exists_relativeCompletedModuleRealization_localModel (X Y : Scheme.{u}) (h : Y ⟶ X)
    {A : Type (u + 1)} [CommRing A] (d : AdicCoefficientDatum A) :
    ∃ c : ModuleCat.{u + 1} (AdicCompletion d.ideal A) ⥤
        pbcModules Y ((adicTowerInverseImage h).obj (pbcAdicCompletion X d)),
      ∃ _ : c.Additive, PreservesFiniteLimits c ∧ PreservesFiniteColimits c ∧
      Nonempty (c.obj (ModuleCat.of _ (AdicCompletion d.ideal A)) ≅ SheafOfModules.unit _) ∧
      ∀ (N : ModuleCat.{u + 1} (AdicCompletion d.ideal A)),
        Module.Finite (AdicCompletion d.ideal A) N → ∀ V : Y.ProEt,
        IsAdicLisseLocalModel Y
          ((adicLisseForget Y).obj ((adicTowerInverseImage h).obj (adicLisseConstantRing X A)))
          ((adicLisseForget Y).obj
            ((adicTowerInverseImage h).obj (adicLisseCompletedRing X d.ideal)))
          (fun n ↦ (adicLisseForget Y).obj ((adicTowerInverseImage h).obj
            ((adicLisseRingSystem X d.ideal).obj (op n))))
          (fun n ↦ (adicLisseForget Y).map ((adicTowerInverseImage h).map
            ((constantSheaf (ProEt.topology X) CommRingCat.{u + 1}).map
              (CommRingCat.ofHom (Ideal.Quotient.mk (d.ideal ^ (n + 1)))))))
          (fun n ↦ (adicLisseForget Y).map ((adicTowerInverseImage h).map
            (limit.π (adicLisseRingSystem X d.ideal) (op n))))
          (adicLisseModuleSystem X d.ideal (completedConstantUnderlyingModule d.ideal N) ⋙
            proEtaleModuleInverseImage h (adicLisseConstantRing X A))
          ((pbcRestrict ((adicTowerInverseImage h).map (pbcCompletedComparison X d).hom)).obj
            (c.obj N)) V := by
  let := d.noetherian
  obtain ⟨φ, hφ⟩ := completedConstant_scalar_exists Y d.ideal
  obtain ⟨β, hβiso, hβ⟩ := completedConstant_pullback_iso Y X h d.ideal d.quotientFinite
  obtain ⟨m, hm⟩ := completed_constant_module_model Y d.ideal φ hφ
  subst φ
  let := m.additive
  let a := (adicTowerInverseImage h).map (pbcCompletedComparison X d).inv
  let b := (adicTowerInverseImage h).map (pbcCompletedComparison X d).hom
  have hba : b ≫ a = 𝟙 _ := by
    rw [← (adicTowerInverseImage h).map_comp, Iso.hom_inv_id]
    exact (adicTowerInverseImage h).map_id _
  refine ⟨completedConstantRealization Y d.ideal m.scalar ⋙ pbcRestrict β ⋙ pbcRestrict a,
    inferInstance, ?_, ?_, ?_, ?_⟩
  · have := (completedRealization_exact Y d.ideal m.scalar hφ).1
    exact comp_preservesFiniteLimits _ _
  · have := (completedRealization_exact Y d.ideal m.scalar hφ).2
    exact comp_preservesFiniteColimits _ _
  · have := CompletedConstantRankOne.constantUnit_isIso Y (AdicCompletion d.ideal A)
    let adj := adicDatumOrdinaryAdjunction Y m.scalar
    let e₁ := (completedConstantExtension Y m.scalar).mapIso
        (asIso (CompletedConstantRankOne.constantUnit Y (AdicCompletion d.ideal A))) ≪≫
      @asIso _ _ _ _ (SheafOfModules.unitToUnitOfAdjunction _ adj)
        (SheafOfModules.isIso_unitToUnitOfAdjunction _ adj)
    let e₂ := (pbcRestrict β).mapIso e₁ ≪≫
      SheafOfModules.restrictScalarsUnitIso ((adicLisseForget Y).mapIso (asIso β))
    exact ⟨(pbcRestrict a).mapIso e₂ ≪≫ SheafOfModules.restrictScalarsUnitIso
      ((adicLisseForget Y).mapIso ((adicTowerInverseImage h).mapIso
        (pbcCompletedComparison X d).symm))⟩
  · intro N hN V
    let F := (completedConstantRealization Y d.ideal m.scalar).obj N
    have hl : IsAdicLisseLocalModel Y (adicLisseRing Y A)
        ((adicLisseForget Y).obj (adicLisseCompletedRing Y d.ideal))
        (fun n ↦ (adicLisseForget Y).obj ((adicLisseRingSystem Y d.ideal).obj (op n)))
        (fun n ↦ (adicLisseForget Y).map
          ((constantSheaf (ProEt.topology Y) CommRingCat.{u + 1}).map
            (CommRingCat.ofHom (Ideal.Quotient.mk (d.ideal ^ (n + 1))))))
        (fun n ↦ (adicLisseForget Y).map (limit.π (adicLisseRingSystem Y d.ideal) (op n)))
        (adicLisseModuleSystem Y d.ideal (completedConstantUnderlyingModule d.ideal N)) F V :=
      ⟨((ProEt.topology Y).overPullback AddCommGrpCat.{u + 1} V).mapIso
        ((SheafOfModules.toSheaf (adicLisseRing Y A)).mapIso (m.realization N hN)),
        fun n W r a x ha ↦ m.linearity N hN n (op W.unop.left) r a x ha⟩
    let e := (pbcRestrictComp b a (𝟙 _) hba).app ((pbcRestrict β).obj F) ≪≫
      (restrictScalars_idIso Y _).app ((pbcRestrict β).obj F)
    refine lisseLocalModel_of_iso Y _ _ _ _ _ _ e V ?_
    apply localModel_restrict Y _ _ _ _
      ((adicLisseForget Y).map (constantCoefficients h A).hom)
      ((adicLisseForget Y).map β)
      (fun n ↦ (adicLisseForget Y).map
        (proEtaleConstantInverseImageMap h CommRingCat.{u + 1}
          (CommRingCat.of (A ⧸ d.ideal ^ (n + 1)))))
      _ _ _ _ (concreteModuleSystemComparison h d.ideal
        (completedConstantUnderlyingModule d.ideal N)) F V hl
    · intro n
      have H : (adicTowerInverseImage h).map
            ((constantSheaf (ProEt.topology X) CommRingCat.{u + 1}).map
              (CommRingCat.ofHom (Ideal.Quotient.mk (d.ideal ^ (n + 1))))) ≫
          proEtaleConstantInverseImageMap h CommRingCat.{u + 1}
            (CommRingCat.of (A ⧸ d.ideal ^ (n + 1))) =
        (constantCoefficients h A).hom ≫
          (constantSheaf (ProEt.topology Y) CommRingCat.{u + 1}).map
            (CommRingCat.ofHom (Ideal.Quotient.mk (d.ideal ^ (n + 1)))) := by
        rw [constantCoefficients_hom]
        exact proEtaleConstantInverseImageMap_naturality h _
      exact ((adicLisseForget Y).map_comp _ _).symm.trans
        ((congrArg (adicLisseForget Y).map H).trans ((adicLisseForget Y).map_comp _ _))
    · intro n
      exact ((adicLisseForget Y).map_comp _ _).symm.trans
        ((congrArg (adicLisseForget Y).map (hβ n).symm).trans
          ((adicLisseForget Y).map_comp _ _))

end AlgebraicGeometry.Scheme
