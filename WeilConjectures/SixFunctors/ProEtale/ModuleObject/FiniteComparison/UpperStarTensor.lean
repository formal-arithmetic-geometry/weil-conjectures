/-
Copyright (c) 2026 The Weil Conjectures contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeilConjectures.AlgebraicGeometry.CanonicalFiniteCoefficientPullTensor
public import WeilConjectures.CategoryTheory.Sites.SheafComposeMonoidalPresheaf
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.ResidueFieldModuleSheafMonoidal
import all WeilConjectures.CategoryTheory.Constant.ConstantScalarRestrictionTensorSupplement

/-!
# The finite-coefficient comparison commutes with pullback and tensor products
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale

attribute [local instance 20000] sheafBraidedCategory

variable (T : Type) [TopologicalSpace T] [CommRing T] [IsTopologicalRing T] [DiscreteTopology T]
  [Finite T] (X : Scheme.{u})

/-- The tensor isomorphism `finiteCoefficientModEquivalenceTensorIso` sends the pure tensor of
two local sections to their pure tensor. -/
lemma finiteCoefficientModEquivalenceTensorIso_hom_comparison_internalTmul
    (M N : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.continuousMapRingObj T) X))
    (V : X.ProEtᵒᵖ) (x : M.X.obj.obj V) (y : N.X.obj.obj V) :
    ((((finiteCoefficientModEquivalenceTensorIso X T).hom.app M).app N).hom.app V)
        (InternalAbelianSheafModule.comparison_internalTmul (Scheme.ProEt.topology X)
          (condensedRingObj (Profinite.continuousMapRingObj T) X) M N V x y) =
      ConstantScalarRestriction.fixedPure (Scheme.ProEt.topology X) (ULift.{u + 1} T)
        ((finiteCoefficientModEquivalence X T).functor.obj M)
        ((finiteCoefficientModEquivalence X T).functor.obj N) V x y := by
  have h₁ := tensorObjπ_comp_map_finiteCoefficientModEquivalenceTensorIso_hom X T M N
  have h₂ := Sheaf.μ_sheafToPresheaf_comp_map_μ_sheafCompose (Scheme.ProEt.topology X)
    (forget₂ (ModuleCat.{u + 1} (ULift.{u + 1} T)) Ab.{u + 1})
    ((finiteCoefficientModEquivalence X T).functor.obj M)
    ((finiteCoefficientModEquivalence X T).functor.obj N)
  have e₁ := congrArg (fun φ ↦ (φ.hom.app V).hom
    (((Functor.LaxMonoidal.μ (sheafToPresheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      M.X N.X).app V).hom
      (x ⊗ₜ[ℤ] y))) h₁
  have e₂ := congrArg (fun φ ↦ (φ.app V).hom (x ⊗ₜ[ℤ] y)) h₂
  exact e₁.trans (e₂.trans rfl)

/-- The section-normalized monoidal structure of the finite-coefficient comparison has the tensor
isomorphisms `finiteCoefficientModEquivalenceTensorIso`. -/
lemma μ_eq_finiteCoefficientModEquivalenceTensorIso_inv
    (m : (finiteCoefficientModEquivalence X T).functor.Monoidal)
    (hm : CanonicalFiniteTensorNormalized T X m)
    (M N : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.continuousMapRingObj T) X)) :
    m.toLaxMonoidal.μ M N = ((finiteCoefficientModEquivalenceTensorIso X T).inv.app M).app N := by
  apply ConstantScalarRestriction.fixedTensor_ext (Scheme.ProEt.topology X) (ULift.{u + 1} T)
  intro V x y
  rw [hm, ← finiteCoefficientModEquivalenceTensorIso_hom_comparison_internalTmul]
  change _ = ((((finiteCoefficientModEquivalenceTensorIso X T).hom.app M).app N ≫
    ((finiteCoefficientModEquivalenceTensorIso X T).inv.app M).app N).hom.app V) _
  rw [← NatTrans.comp_app, ← NatTrans.comp_app, Iso.hom_inv_id]
  rfl

attribute [local instance 30000] CondensedRing.monoidal_upperStar in
/-- **The finite-coefficient comparison commutes with pullback compatibly with the tensor
products**: through the tensor isomorphisms `finiteCoefficientModEquivalenceTensorIso`, the
commutation `Φ_X ∘ f^* ≅ f^* ∘ Φ_Y` (`upperStarFiniteCoefficientModEquivalenceIso`) is compatible
with the comparison maps `δ` of the monoidal pullbacks. -/
theorem upperStarFiniteCoefficientModEquivalenceIso_hom_app_tensor {Y : Scheme.{u}} (f : X ⟶ Y)
    (M N : Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1})
      (condensedRingObj (Profinite.continuousMapRingObj T) Y)) :
    (finiteCoefficientModEquivalence X T).functor.map
        (Functor.OplaxMonoidal.δ (CondensedRing.upperStar (Profinite.continuousMapRingObj T) f)
          M N) ≫
      ((finiteCoefficientModEquivalenceTensorIso X T).hom.app _).app _ ≫
      ((upperStarFiniteCoefficientModEquivalenceIso f T).hom.app M ⊗ₘ
        (upperStarFiniteCoefficientModEquivalenceIso f T).hom.app N) =
    (upperStarFiniteCoefficientModEquivalenceIso f T).hom.app (M ⊗ N) ≫
      (ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} T)) f).map
        (((finiteCoefficientModEquivalenceTensorIso Y T).hom.app M).app N) ≫
      Functor.OplaxMonoidal.δ (ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} T)) f) _ _ := by
  obtain ⟨mX, hX, -⟩ := canonicalFiniteCoefficientTensor T X
  obtain ⟨mY, hY, -⟩ := canonicalFiniteCoefficientTensor T Y
  have h := canonicalFiniteCoefficientPullTensor T f mX mY hX hY
  let := mX
  let := mY
  have ht := NatTrans.IsMonoidal.tensor (τ := (upperStarFiniteCoefficientModEquivalenceIso f T).hom)
    M N
  rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ,
    μ_eq_finiteCoefficientModEquivalenceTensorIso_inv T X mX hX,
    μ_eq_finiteCoefficientModEquivalenceTensorIso_inv T Y mY hY] at ht
  have hX₁ : ((finiteCoefficientModEquivalenceTensorIso X T).hom.app
      ((CondensedRing.upperStar (Profinite.continuousMapRingObj T) f).obj M)).app
        ((CondensedRing.upperStar (Profinite.continuousMapRingObj T) f).obj N) ≫
      ((finiteCoefficientModEquivalenceTensorIso X T).inv.app
        ((CondensedRing.upperStar (Profinite.continuousMapRingObj T) f).obj M)).app
        ((CondensedRing.upperStar (Profinite.continuousMapRingObj T) f).obj N) = 𝟙 _ := by
    rw [← NatTrans.comp_app, Iso.hom_inv_id_app]
    rfl
  have hY₁ : ((finiteCoefficientModEquivalenceTensorIso Y T).inv.app M).app N ≫
      ((finiteCoefficientModEquivalenceTensorIso Y T).hom.app M).app N = 𝟙 _ := by
    rw [← NatTrans.comp_app, Iso.inv_hom_id_app]
    rfl
  have ht' := ((finiteCoefficientModEquivalence X T).functor.map
      (Functor.OplaxMonoidal.δ (CondensedRing.upperStar (Profinite.continuousMapRingObj T) f)
        M N) ≫ ((finiteCoefficientModEquivalenceTensorIso X T).hom.app _).app _) ≫=
    ht =≫ ((ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} T)) f).map
        (((finiteCoefficientModEquivalenceTensorIso Y T).hom.app M).app N) ≫
      Functor.OplaxMonoidal.δ (ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} T)) f) _ _)
  simp only [Category.assoc, reassoc_of% hX₁, Category.id_comp, ← Functor.map_comp_assoc,
    Functor.Monoidal.δ_μ, CategoryTheory.Functor.map_id, hY₁] at ht'
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Functor.Monoidal.μ_δ,
    Category.comp_id] at ht'
  exact ht'.symm

end AlgebraicGeometry.ProEtale
