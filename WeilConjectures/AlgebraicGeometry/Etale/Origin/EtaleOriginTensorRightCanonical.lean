/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelRealizationTensor
public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelPullbackRealization
public import WeilConjectures.AlgebraicGeometry.Comparison.ComparisonPureSections
public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityTowerTwistShiftLevels
public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelTensorSection
public import WeilConjectures.Algebra.Category.ModuleCat.Sheaf.SectionComposites
public import WeilConjectures.CategoryTheory.Sites.PushforwardMonoidal

/-!
# The canonical comparison of the étale to pro-étale comparison with tensor products

Let `A` be a finite ring, `Φ = ν^* ⋙ F` the comparison from étale sheaves of `A`-modules on `T` to
pro-étale sheaves of modules over the constant ring (`finiteCoefficientIntrinsicComparison`), `L` an
étale sheaf and `e : Φ L ≅ M`. We construct a comparison
`finiteCoefficientIntrinsicComparisonTensorRightCanonicalIso : (- ⊗ L) ⋙ Φ ≅ Φ ⋙ (- ⊗ M)` from the
monoidal structure of `ν^*`, the pure-tensor normalized tensor comparison of the realization `F`
and `e`, and compute it on pure tensors: it sends `x ⊗ y` to `x ⊗ e(y)`
(`finiteCoefficientIntrinsicComparisonTensorRightCanonicalIso_hom_app_tmul`). Maps out of
`Φ (M ⊗ N)` are determined by their values on pure tensors
(`finiteCoefficientIntrinsicComparison_tensor_hom_ext`).
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite

namespace AlgebraicGeometry.ProEtale

open Scheme

variable (T : Scheme.{u}) (A : Type u) [CommRing A] [Finite A]

/-- Two maps out of the tensor product of sheaves of modules agree if they agree on the pure tensors
`x ⊗ y` of sections. -/
theorem _root_.CategoryTheory.Sheaf.tensor_hom_ext_of_tmul {C : Type*} [Category* C]
    (J : GrothendieckTopology C) (R : Type (u + 1)) [CommRing R]
    [(J.W (A := ModuleCat.{u + 1} R)).IsMonoidal] [HasWeakSheafify J (ModuleCat.{u + 1} R)]
    {M N Z : Sheaf J (ModuleCat.{u + 1} R)} {f g : (Sheaf.monoidalCategory J _).tensorObj M N ⟶ Z}
    (h : ∀ (U : Cᵒᵖ) (x : M.obj.obj U) (y : N.obj.obj U),
      f.hom.app U ((Functor.LaxMonoidal.μ (sheafToPresheaf J _) M N).app U (x ⊗ₜ y)) =
        g.hom.app U ((Functor.LaxMonoidal.μ (sheafToPresheaf J _) M N).app U (x ⊗ₜ y))) :
    f = g := by
  refine Sheaf.hom_ext_of_μ_comp ?_
  ext U : 2
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro x y
  exact h U x y

/-- The pure-tensor normalized tensor comparison `F(M ⊗ N) ≅ F M ⊗ F N` of the realization
`F = finiteCoefficientIntrinsicRealization T A`
(`exists_finiteCoefficientIntrinsicRealization_tensorIso_pure`). -/
def finiteCoefficientIntrinsicRealizationTensorIso :
    letI := SheafOfModules.isMonoidal_W_independentCoefficients (proEtaleConstantRing T A)
    letI := SheafOfModules.monoidalCategory (proEtaleConstantRing T A)
    tensor _ ⋙ finiteCoefficientIntrinsicRealization T A ≅
      (finiteCoefficientIntrinsicRealization T A).prod
        (finiteCoefficientIntrinsicRealization T A) ⋙ tensor _ :=
  (exists_finiteCoefficientIntrinsicRealization_tensorIso_pure T A).choose

/-- `finiteCoefficientIntrinsicRealizationTensorIso` sends the realization of a pure tensor to
the pure tensor of the realizations. -/
theorem finiteCoefficientIntrinsicRealizationTensorIso_hom_app_tmul
    (M N : Sheaf (Scheme.ProEt.topology T) (ModuleCat.{u + 1} (ULift.{u + 1, u} A)))
    (U : T.ProEtᵒᵖ) (x : M.obj.obj U) (y : N.obj.obj U) :
    letI := SheafOfModules.isMonoidal_W_independentCoefficients (proEtaleConstantRing T A)
    ((finiteCoefficientIntrinsicRealizationTensorIso T A).hom.app (M, N)).val.app U
        (Scheme.sfIntrinsicRealizationUnit T A (M ⊗ N) U
          ((Functor.LaxMonoidal.μ (sheafToPresheaf _ _) M N).app U (x ⊗ₜ y))) =
      WeilConjectures.SemilinearSections.tensorSection.{u + 1, u, u + 1}
        (Scheme.ProEt.topology T) (Scheme.proEtaleConstantRing T A)
        ((finiteCoefficientIntrinsicRealization T A).obj M)
        ((finiteCoefficientIntrinsicRealization T A).obj N) U
        (Scheme.sfIntrinsicRealizationUnit T A M U x)
        (Scheme.sfIntrinsicRealizationUnit T A N U y) :=
  (exists_finiteCoefficientIntrinsicRealization_tensorIso_pure T A).choose_spec M N U x y

/-- Tensoring with a fixed sheaf `N` commutes with the realization:
`F(- ⊗ N) ≅ F(-) ⊗ F N`, the components of `finiteCoefficientIntrinsicRealizationTensorIso`. -/
def finiteCoefficientIntrinsicRealizationTensorRightIso
    (N : Sheaf (Scheme.ProEt.topology T) (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) :
    letI := SheafOfModules.isMonoidal_W_independentCoefficients (proEtaleConstantRing T A)
    letI := SheafOfModules.monoidalCategory (proEtaleConstantRing T A)
    tensorRight N ⋙ finiteCoefficientIntrinsicRealization T A ≅
      finiteCoefficientIntrinsicRealization T A ⋙
        tensorRight ((finiteCoefficientIntrinsicRealization T A).obj N) :=
  NatIso.ofComponents (fun M ↦ (finiteCoefficientIntrinsicRealizationTensorIso T A).app (M, N))
    (by
      intro M M' f
      have h := (finiteCoefficientIntrinsicRealizationTensorIso T A).hom.naturality
        (Prod.mkHom f (𝟙 N))
      dsimp at h ⊢
      rw [← MonoidalCategory.tensorHom_id, ← MonoidalCategory.tensorHom_id,
        ← CategoryTheory.Functor.map_id]
      exact h)

/-- The canonical comparison `(- ⊗ L) ⋙ Φ ≅ Φ ⋙ (- ⊗ M)` of the comparison `Φ` from étale to
pro-étale sheaves with tensor products, given `e : Φ L ≅ M`: the monoidal structure of `ν^*`, the
pure-tensor normalized tensor comparison of the realization and `e`. -/
def finiteCoefficientIntrinsicComparisonTensorRightCanonicalIso
    (L : Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} (ULift.{u + 1, u} A)))
    (M : proEtaleRingModules T (proEtaleConstantRing T A))
    (e : (finiteCoefficientIntrinsicComparison T A).obj L ≅ M) :
    tensorRight L ⋙ finiteCoefficientIntrinsicComparison T A ≅
      finiteCoefficientIntrinsicComparison T A ⋙
        SheafOfModules.siteSheafTensorRight.{u, u + 1, u + 1, u + 1}
          (A := proEtaleConstantRing T A) M :=
  letI := SheafOfModules.isMonoidal_W_independentCoefficients (proEtaleConstantRing T A)
  letI := SheafOfModules.monoidalCategory (proEtaleConstantRing T A)
  Functor.isoWhiskerRight
      (Functor.Monoidal.commTensorRight (comparisonUpperStar
        (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) T) L).symm
      (finiteCoefficientIntrinsicRealization T A) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (finiteCoefficientIntrinsicRealizationTensorRightIso T A _) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerLeft _ ((curriedTensor _).flip.mapIso e ≪≫
      (SheafOfModules.siteSheafTensorRightIso _ M).symm)

/-- The components of `finiteCoefficientIntrinsicComparisonTensorRightCanonicalIso`. -/
theorem finiteCoefficientIntrinsicComparisonTensorRightCanonicalIso_hom_app
    (L : Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} (ULift.{u + 1, u} A)))
    (M : proEtaleRingModules T (proEtaleConstantRing T A))
    (e : (finiteCoefficientIntrinsicComparison T A).obj L ≅ M)
    (N : Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) :
    letI := SheafOfModules.isMonoidal_W_independentCoefficients (proEtaleConstantRing T A)
    letI := SheafOfModules.monoidalCategory (proEtaleConstantRing T A)
    (finiteCoefficientIntrinsicComparisonTensorRightCanonicalIso T A L M e).hom.app N =
      (finiteCoefficientIntrinsicRealization T A).map (Functor.OplaxMonoidal.δ
          (comparisonUpperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) T) N L) ≫
        (finiteCoefficientIntrinsicRealizationTensorIso T A).hom.app
          ((comparisonUpperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) T).obj N,
            (comparisonUpperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) T).obj L) ≫
        ((finiteCoefficientIntrinsicComparison T A).obj N ◁ e.hom) ≫
        (SheafOfModules.siteSheafTensorRightIso _ M).inv.app
          ((finiteCoefficientIntrinsicComparison T A).obj N) := by
  simp [finiteCoefficientIntrinsicComparisonTensorRightCanonicalIso,
    finiteCoefficientIntrinsicRealizationTensorRightIso]
  rfl

/-- The image of a section `s` over an étale `U` in the comparison `Φ N`: its image under the unit
of `ν^* ⊣ ν_*`, realized. -/
abbrev comparisonUnitSection
    (N : Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} (ULift.{u + 1, u} A)))
    (U : T.Etale) (s : N.obj.obj (op U)) :
    ((finiteCoefficientIntrinsicComparison T A).obj N).val.obj (op ((toProEt T).obj U)) :=
  sfIntrinsicRealizationUnit T A _ (op ((toProEt T).obj U))
    (((comparisonAdjunction (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) T).unit.app N).hom.app
      (op U) s)

/-- **The canonical comparison on pure tensors.**
`finiteCoefficientIntrinsicComparisonTensorRightCanonicalIso` sends the comparison of a pure
tensor `x ⊗ y` to the pure tensor of the comparison of `x` and of the image under `e` of the
comparison of `y`. -/
theorem finiteCoefficientIntrinsicComparisonTensorRightCanonicalIso_hom_app_tmul
    (L : Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} (ULift.{u + 1, u} A)))
    (M : proEtaleRingModules T (proEtaleConstantRing T A))
    (e : (finiteCoefficientIntrinsicComparison T A).obj L ≅ M)
    (N : Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} (ULift.{u + 1, u} A)))
    (U : T.Etale) (x : N.obj.obj (op U)) (y : L.obj.obj (op U)) :
    ((finiteCoefficientIntrinsicComparisonTensorRightCanonicalIso T A L M e).hom.app N).val.app
        (op ((toProEt T).obj U))
        (comparisonUnitSection T A (N ⊗ L) U
          ((Functor.LaxMonoidal.μ (sheafToPresheaf T.smallEtaleTopology _) N L).app (op U)
            (x ⊗ₜ y))) =
      SheafOfModules.siteSheafTensorTmul _ M (op ((toProEt T).obj U))
        (comparisonUnitSection T A N U x)
        (e.hom.val.app (op ((toProEt T).obj U)) (comparisonUnitSection T A L U y)) := by
  let := SheafOfModules.isMonoidal_W_independentCoefficients (proEtaleConstantRing T A)
  let := SheafOfModules.monoidalCategory (proEtaleConstantRing T A)
  let ν := comparisonUpperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) T
  let η := (comparisonAdjunction (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) T).unit
  let V : T.ProEtᵒᵖ := op ((toProEt T).obj U)
  have hδ := (comparison_pure_sections (ULift.{u + 1, u} A) T).1 N L (op U) V (𝟙 _) x y
  simp only [op_id] at hδ
  erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id] at hδ
  have hδ' : (Functor.OplaxMonoidal.δ ν N L).hom.app V ((η.app (N ⊗ L)).hom.app (op U)
      ((Functor.LaxMonoidal.μ (sheafToPresheaf T.smallEtaleTopology _) N L).app (op U)
        (x ⊗ₜ y))) =
      (Functor.LaxMonoidal.μ (sheafToPresheaf (ProEt.topology T) _) (ν.obj N) (ν.obj L)).app V
        ((η.app N).hom.app (op U) x ⊗ₜ (η.app L).hom.app (op U) y) := hδ
  rw [finiteCoefficientIntrinsicComparisonTensorRightCanonicalIso_hom_app]
  refine SheafOfModules.comp₄_val_app
    (s₁ := sfIntrinsicRealizationUnit T A (ν.obj N ⊗ ν.obj L) V
      ((Functor.LaxMonoidal.μ (sheafToPresheaf (ProEt.topology T) _) (ν.obj N) (ν.obj L)).app V
        ((η.app N).hom.app (op U) x ⊗ₜ (η.app L).hom.app (op U) y)))
    (s₂ := WeilConjectures.SemilinearSections.tensorSection.{u + 1, u, u + 1}
      (Scheme.ProEt.topology T) (Scheme.proEtaleConstantRing T A) _ _ V
      (comparisonUnitSection T A N U x) (comparisonUnitSection T A L U y))
    (s₃ := WeilConjectures.SemilinearSections.tensorSection.{u + 1, u, u + 1}
      (Scheme.ProEt.topology T) (Scheme.proEtaleConstantRing T A) _ M V
      (comparisonUnitSection T A N U x) (e.hom.val.app V (comparisonUnitSection T A L U y)))
    _ _ _ _ ?_ ?_ ?_ ?_
  · exact (sfIntrinsicRealizationUnit_naturality A T _ V _).trans (congrArg _ hδ')
  · exact finiteCoefficientIntrinsicRealizationTensorIso_hom_app_tmul T A _ _ V _ _
  · rw [← MonoidalCategory.id_tensorHom]
    exact SpTowerProjection.ordinaryTensorHom_tensorSection _ _ (𝟙 _) e.hom V _ _
  · exact WeilConjectures.siteSheafTensorRightIso_inv_tensorSection.{u, u + 1, u} _ _ _ _ _ _ _

/-- The realization unit is injective. -/
theorem sfIntrinsicRealizationUnit_injective
    (M : Sheaf (Scheme.ProEt.topology T) (ModuleCat.{u + 1} (ULift.{u + 1, u} A)))
    (U : T.ProEtᵒᵖ) : Function.Injective (sfIntrinsicRealizationUnit T A M U) := by
  have h : IsIso ((PresheafOfModules.sheafificationAdjunction.{u + 1, u, u + 1, u + 1}
      (ProEtale.finiteCoefficientIntrinsicScalarMap T A)).unit.app
        ((ProEtale.finiteCoefficientModulePresheaf T.ProEt (ULift.{u + 1, u} A)).obj M.obj)) := by
    rw [← isIso_iff_of_reflects_iso _ (PresheafOfModules.toPresheaf _)]
    simp only [PresheafOfModules.toPresheaf_map_sheafificationAdjunction_unit_app]
    apply isIso_toSheafify
    exact ((sheafCompose (ProEt.topology T)
      (forget₂ (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) AddCommGrpCat.{u + 1})).obj M).property
  have := Functor.map_isIso (PresheafOfModules.evaluation _ U)
    ((PresheafOfModules.sheafificationAdjunction.{u + 1, u, u + 1, u + 1}
      (ProEtale.finiteCoefficientIntrinsicScalarMap T A)).unit.app
        ((ProEtale.finiteCoefficientModulePresheaf T.ProEt (ULift.{u + 1, u} A)).obj M.obj))
  exact (ConcreteCategory.bijective_of_isIso ((PresheafOfModules.evaluation _ U).map
    ((PresheafOfModules.sheafificationAdjunction.{u + 1, u, u + 1, u + 1}
      (ProEtale.finiteCoefficientIntrinsicScalarMap T A)).unit.app
        ((ProEtale.finiteCoefficientModulePresheaf T.ProEt (ULift.{u + 1, u} A)).obj M.obj)))).1

/-- A map out of the realization `F P` is determined, through the realization equivalence, by its
values on realization units. -/
theorem counit_app_sfIntrinsicRealizationUnit_homEquiv
    {P : Sheaf (Scheme.ProEt.topology T) (ModuleCat.{u + 1} (ULift.{u + 1, u} A))}
    {Y : proEtaleRingModules T (proEtaleConstantRing T A)}
    (φ : (sfIntrinsicModuleEquivalence T A).functor.obj P ⟶ Y) (V : T.ProEtᵒᵖ)
    (z : P.obj.obj V) :
    ((sfIntrinsicModuleEquivalence T A).counit.app Y).val.app V
        (sfIntrinsicRealizationUnit T A _ V
          (((sfIntrinsicModuleEquivalence T A).toAdjunction.homEquiv _ _ φ).hom.app V z)) =
      φ.val.app V (sfIntrinsicRealizationUnit T A P V z) := by
  have h := (sfIntrinsicModuleEquivalence T A).toAdjunction.homEquiv_counit
    (g := (sfIntrinsicModuleEquivalence T A).toAdjunction.homEquiv _ _ φ)
  rw [Equiv.symm_apply_apply] at h
  refine Eq.trans ?_ (congrArg (fun ψ ↦ ψ.val.app V (sfIntrinsicRealizationUnit T A P V z)) h).symm
  rw [SheafOfModules.comp_val, PresheafOfModules.comp_app, ConcreteCategory.comp_apply,
    sfIntrinsicRealizationUnit_naturality]
  rfl

/-- The components of the counit of the realization equivalence are injective on sections. -/
theorem sfIntrinsicModuleEquivalence_counit_app_injective
    (Y : proEtaleRingModules T (proEtaleConstantRing T A)) (V : T.ProEtᵒᵖ) :
    Function.Injective (((sfIntrinsicModuleEquivalence T A).counit.app Y).val.app V) :=
  fun s t hst ↦
    (congrArg (fun k ↦ k.val.app V s)
      ((sfIntrinsicModuleEquivalence T A).counitIso.hom_inv_id_app Y)).symm.trans
      ((congrArg (((sfIntrinsicModuleEquivalence T A).counitInv.app Y).val.app V) hst).trans
        (congrArg (fun k ↦ k.val.app V t)
          ((sfIntrinsicModuleEquivalence T A).counitIso.hom_inv_id_app Y)))

/-- **Maps out of the comparison of a tensor product.** Two maps out of `Φ (N ⊗ L)` agree if they
agree on the comparisons of the pure tensors `x ⊗ y` of sections over étale objects. -/
theorem finiteCoefficientIntrinsicComparison_tensor_hom_ext
    (N L : Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} (ULift.{u + 1, u} A)))
    {Y : proEtaleRingModules T (proEtaleConstantRing T A)}
    {f g : (finiteCoefficientIntrinsicComparison T A).obj (N ⊗ L) ⟶ Y}
    (h : ∀ (U : T.Etale) (x : N.obj.obj (op U)) (y : L.obj.obj (op U)),
      f.val.app (op ((toProEt T).obj U)) (comparisonUnitSection T A (N ⊗ L) U
          ((Functor.LaxMonoidal.μ (sheafToPresheaf T.smallEtaleTopology _) N L).app (op U)
            (x ⊗ₜ y))) =
        g.val.app (op ((toProEt T).obj U)) (comparisonUnitSection T A (N ⊗ L) U
          ((Functor.LaxMonoidal.μ (sheafToPresheaf T.smallEtaleTopology _) N L).app (op U)
            (x ⊗ₜ y)))) :
    f = g := by
  apply ((sfIntrinsicModuleEquivalence T A).toAdjunction.homEquiv _ _).injective
  apply ((comparisonAdjunction (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) T).homEquiv _ _).injective
  refine Sheaf.tensor_hom_ext_of_tmul _ _ (fun U x y ↦ ?_)
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  apply sfIntrinsicRealizationUnit_injective T A _ (op ((toProEt T).obj U.unop))
  apply sfIntrinsicModuleEquivalence_counit_app_injective T A Y (op ((toProEt T).obj U.unop))
  exact (counit_app_sfIntrinsicRealizationUnit_homEquiv T A f _ _).trans
    ((h U.unop x y).trans (counit_app_sfIntrinsicRealizationUnit_homEquiv T A g _ _).symm)

/-- `comparisonUnitSection` is natural. -/
theorem map_comparisonUnitSection
    {N N' : Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} (ULift.{u + 1, u} A))} (φ : N ⟶ N')
    (U : T.Etale) (s : N.obj.obj (op U)) :
    ((finiteCoefficientIntrinsicComparison T A).map φ).val.app (op ((toProEt T).obj U))
        (comparisonUnitSection T A N U s) =
      comparisonUnitSection T A N' U (φ.hom.app (op U) s) :=
  (sfIntrinsicRealizationUnit_naturality A T _ _ _).trans
    (congrArg (sfIntrinsicRealizationUnit T A _ _) (ConcreteCategory.congr_hom
      (congrArg (fun k ↦ k.hom.app (op U))
        ((comparisonAdjunction (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) T).unit.naturality φ))
      s).symm)

end AlgebraicGeometry.ProEtale
