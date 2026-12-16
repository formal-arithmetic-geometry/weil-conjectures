/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.TateTwist.KummerLevelIndependence
public import WeilConjectures.TateTwist.FiniteRootsOfUnity

/-!
# The comparison `ν^* μ_N ≅ μ_N` and the power maps

The comparison `ν^* μ_N^{ét} ≅ μ_N^{proét}` of the étale and pro-étale sheaves of roots of unity
(`ProEtale.comparisonUpperStarRootsOfUnityIso`) is compatible with the power maps
`μ_{mN} ⟶ μ_N`, `ζ ↦ ζᵐ` (`ProEtale.comparisonUpperStar_map_rootsOfUnityPow_comp`): both
are restrictions of the `m`-th power map of `𝔾ₘ`.
-/

@[expose] public section

universe u

open CategoryTheory Limits Opposite

open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale

open Scheme

variable (X : Scheme.{u})

/-- The `m`-th power map of the pro-étale sheaves `U ↦ μ_N(Γ(U, 𝒪_U))`, read in the kernel of
`N` on `𝔾ₘ`, is the restriction of the `m`-th power map of `𝔾ₘ`. -/
@[reassoc]
lemma rootsOfUnitySheafPow_comp_rootsOfUnitySheafIsoKernel_hom_comp_ι (N m : ℕ) :
    rootsOfUnitySheafPow X N m ≫ (rootsOfUnitySheafIsoKernel X N).hom ≫
        kernel.ι (N • 𝟙 (Scheme.ProEt.gmSheaf X)) =
      (rootsOfUnitySheafIsoKernel X (m * N)).hom ≫
        kernel.ι ((m * N) • 𝟙 (Scheme.ProEt.gmSheaf X)) ≫ (m • 𝟙 (Scheme.ProEt.gmSheaf X)) := by
  simp only [rootsOfUnitySheafIsoKernel, Iso.trans_hom, Category.assoc]
  rw [rootsOfUnitySheafPow_comp_rootsOfUnitySheafIso_hom_assoc]
  congr 1
  ext U x
  have key : ∀ (M : ℕ) (y : (rootsOfUnityPresheaf X M).obj U),
      (Additive.toMul ((kernel.ι (M • 𝟙 (Scheme.ProEt.gmSheaf X))).hom.app U
        ((rootsOfUnityPresheafIsoKernel X M).hom.app U y)).down : Γ(U.unop.left, ⊤)ˣ) =
        ((Additive.toMul y.down : rootsOfUnity M Γ(U.unop.left, ⊤)) : Γ(U.unop.left, ⊤)ˣ) := by
    intro M y
    refine (Scheme.ProEt.rootsOfUnitySheafSectionsEquiv_apply X M U.unop _).symm.trans ?_
    change ((Additive.toMul ((Scheme.ProEt.rootsOfUnitySheafSectionsEquiv X M U.unop)
      ((Scheme.ProEt.rootsOfUnitySheafSectionsEquiv X M U.unop).symm y.down)) :
        rootsOfUnity M Γ(U.unop.left, ⊤)) : Γ(U.unop.left, ⊤)ˣ) = _
    rw [AddEquiv.apply_symm_apply]
  apply ULift.ext
  apply Additive.toMul.injective
  change (Additive.toMul ((kernel.ι (N • 𝟙 (Scheme.ProEt.gmSheaf X))).hom.app U
      ((rootsOfUnityPresheafIsoKernel X N).hom.app U
        ((rootsOfUnityPresheafPow X N m).app U x))).down : Γ(U.unop.left, ⊤)ˣ) =
    Additive.toMul (m • (kernel.ι ((m * N) • 𝟙 (Scheme.ProEt.gmSheaf X))).hom.app U
      ((rootsOfUnityPresheafIsoKernel X (m * N)).hom.app U x)).down
  rw [key]
  change _ = (Additive.toMul ((kernel.ι ((m * N) • 𝟙 (Scheme.ProEt.gmSheaf X))).hom.app U
      ((rootsOfUnityPresheafIsoKernel X (m * N)).hom.app U x)).down : Γ(U.unop.left, ⊤)ˣ) ^ m
  rw [key]
  rfl

/-- **The comparison `ν^* μ_N ≅ μ_N` is compatible with the power maps**: `ν^*` of the power map
`μ_{mN} ⟶ μ_N`, `ζ ↦ ζᵐ`, of étale sheaves is the power map of pro-étale sheaves. -/
lemma comparisonUpperStar_map_rootsOfUnityPow_comp (N m : ℕ) (hmN : 0 < m * N)
    (hXmN : IsUnit ((m * N : ℕ) : Γ(X, ⊤))) (hN : 0 < N) (hXN : IsUnit (N : Γ(X, ⊤))) :
    ν^*(X)[Ab.{u + 1}].map (X.rootsOfUnityPow N m (m * N) (Nat.mul_comm m N)) ≫
        (comparisonUpperStarRootsOfUnityIso X N hN hXN).hom =
      (comparisonUpperStarRootsOfUnityIso X (m * N) hmN hXmN).hom ≫
        rootsOfUnitySheafPow X N m := by
  simp only [comparisonUpperStarRootsOfUnityIso, Iso.trans_hom, Iso.symm_hom]
  rw [← cancel_mono ((rootsOfUnitySheafIsoKernel X N).hom ≫
    kernel.ι (N • 𝟙 (Scheme.ProEt.gmSheaf X)))]
  simp only [Category.assoc, Iso.inv_hom_id_assoc,
    rootsOfUnitySheafPow_comp_rootsOfUnitySheafIsoKernel_hom_comp_ι]
  have hc : ∀ (M : ℕ) (hM : 0 < M) (hXM : IsUnit (M : Γ(X, ⊤))),
      (cartierRootsIso X M hM hXM).hom ≫ kernel.ι (M • 𝟙 (Scheme.ProEt.gmSheaf X)) =
        ν^*(X)[Ab.{u + 1}].map (X.rootsOfUnityι M) ≫ cartierUnitsComparison X :=
    fun M _ _ ↦ kernel.lift_ι _ _ _
  rw [hc, reassoc_of% hc, ← Functor.map_comp_assoc, rootsOfUnityPow_ι, Functor.map_comp,
    Category.assoc, Functor.map_nsmul, CategoryTheory.Functor.map_id, Preadditive.nsmul_comp,
    Category.id_comp]
  simp only [Preadditive.comp_nsmul, Category.comp_id]

/-- `comparisonUpperStar_map_rootsOfUnityPow_comp` with the levels given up to equality: the
pro-étale power map `μ_c ⟶ μ_a`, read through `ν^* μ ≅ μ`, is `ν^*` of the étale power map
`μ_{c'} ⟶ μ_{a'}` for `a = a'`, `c = c'`. -/
lemma rootsOfUnitySheafPow_comp_comparisonUpperStarRootsOfUnityIso_inv (a a' c c' m : ℕ)
    (ha : a = a') (hc : c = c') (h : c' = a' * m) (hc' : c = m * a) (hpa : 0 < a)
    (hua : IsUnit (a : Γ(X, ⊤))) (hpc : 0 < c) (huc : IsUnit (c : Γ(X, ⊤))) :
    eqToHom (congrArg (rootsOfUnitySheaf X) hc') ≫ rootsOfUnitySheafPow X a m ≫
        (comparisonUpperStarRootsOfUnityIso X a hpa hua).inv ≫
        ν^*(X)[Ab.{u + 1}].map (eqToHom (congrArg X.rootsOfUnitySheaf ha)) =
      (comparisonUpperStarRootsOfUnityIso X c hpc huc).inv ≫
        ν^*(X)[Ab.{u + 1}].map (eqToHom (congrArg X.rootsOfUnitySheaf hc)) ≫
        ν^*(X)[Ab.{u + 1}].map (X.rootsOfUnityPow a' m c' h) := by
  subst ha hc hc'
  have e := comparisonUpperStar_map_rootsOfUnityPow_comp X a m hpc huc hpa hua
  simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  rw [Iso.eq_inv_comp, ← Category.assoc, ← e, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end AlgebraicGeometry.ProEtale
