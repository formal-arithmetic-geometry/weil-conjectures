/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.Sites.GaZariskiComparisonDefs

/-!
# Bijectivity and linearity of the comparison `Hᵠ(T_Zar, 𝒪) ⟶ Hᵠ(T_ét, 𝔾ₐ)`

We show that the comparison `AlgebraicGeometry.Scheme.gaComparison` is bijective
(`AlgebraicGeometry.Scheme.gaComparison_bijective`, Stacks, Tag 03DW) and compatible with
multiplication by global functions (`AlgebraicGeometry.Scheme.gaComparison_map_smulHom`).

The comparison is the composite of
- the universe lift `Extᵠ(ℤ, 𝒪_T) ⟶ Extᵠ(ℤ, L 𝒪_T)`, bijective by dimension shifting since `L`
  is exact and fully faithful, and sends injective sheaves to flasque sheaves, which are acyclic;
- the map `Extᵠ(ℤ, ε_* 𝔾ₐ) ⟶ Extᵠ(ε⁻¹ ℤ, 𝔾ₐ)` induced by `ε⁻¹ ⊣ ε_*`, bijective by dimension
  shifting since `Rᵠε_* 𝔾ₐ = 0` for `q > 0`: the étale cohomology of `𝔾ₐ` vanishes on affine
  schemes.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite TopologicalSpace Sheaf Abelian

namespace AlgebraicGeometry.Scheme

variable (T : Scheme.{u})

/-- The universe lift induces bijections `Extᵠ(ℤ, F) ⟶ Extᵠ(ℤ, L F)`. -/
lemma bijective_zariskiULift_comparison (F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u})
    (q : ℕ) :
    Function.Bijective (Ext.mapExactFunctorComparison (zariskiULift T)
      (Functor.leftUnitor (zariskiULift T)).hom (zariskiULiftConstIso T).hom F q) := by
  refine Ext.mapExactFunctorComparison_bijective (zariskiULift T) _ _ (fun _ ↦ True) ?_ ?_ q F
    trivial
  · intro X _
    have key (f : zariskiConstInt T ⟶ X) :
        Ext.mapExactFunctorComparison (zariskiULift T) (Functor.leftUnitor (zariskiULift T)).hom
          (zariskiULiftConstIso T).hom X 0 (Ext.mk₀ f) =
            Ext.mk₀ ((zariskiULiftConstIso T).hom ≫ (zariskiULift T).map f) := by
      rw [Ext.mapExactFunctorComparison_apply, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀,
        Ext.mk₀_comp_mk₀]
      rfl
    refine ⟨fun x y h ↦ ?_, fun z ↦ ?_⟩
    · obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
      obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
      rw [key, key] at h
      rw [(zariskiULift T).map_injective ((cancel_epi _).1 ((Ext.mk₀_bijective _ _).1 h))]
    · obtain ⟨h, rfl⟩ := (Ext.mk₀_bijective _ _).2 z
      refine ⟨Ext.mk₀ ((zariskiULift T).preimage ((zariskiULiftConstIso T).inv ≫ h)), ?_⟩
      rw [key, Functor.map_preimage, Iso.hom_inv_id_assoc]
  · intro X _
    let S := ShortComplex.mk (Injective.ι X) (cokernel.π (Injective.ι X)) (cokernel.condition _)
    have hS : S.ShortExact :=
      ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel _) inferInstance inferInstance
    have : TopCat.Presheaf.IsFlasque S.X₂.obj := TopCat.Sheaf.isFlasque_of_injective
    have : TopCat.Presheaf.IsFlasque ((zariskiULift T).obj S.X₂).obj :=
      isFlasque_zariskiULift_obj S.X₂
    refine ⟨S, Iso.refl _, hS.map_of_exact _, hS.map_of_exact _, trivial, trivial,
      fun n x ↦ Ext.eq_zero_of_injective x, fun n y ↦ ?_⟩
    have := TopCat.Sheaf.IsFlasque.subsingleton_H n ((zariskiULift T).obj S.X₂)
    exact Subsingleton.elim (α := Sheaf.H ((zariskiULift T).obj S.X₂) (n + 1)) y 0

/-- The higher direct images of `𝔾ₐ` under `ε_*` vanish: `Rᵠε_* 𝔾ₐ = 0` for `q > 0`. -/
lemma isZero_rightDerived_etaleToZariski_gaSheaf (q : ℕ) :
    IsZero (((etaleToZariski T).rightDerived (q + 1)).obj T.gaSheaf) := by
  refine isZero_rightDerived_etaleToZariski_of_subsingleton_H T.gaSheaf (q + 1) fun U hU ↦ ?_
  have : IsAffine U := hU
  have := subsingleton_sheafH_gaSheaf_of_isAffine U q
  have := isIso_upperStarGaSheafToGaSheaf U.ι
  exact (Sheaf.H.bijective_map_of_isIso (upperStarGaSheafToGaSheaf U.ι)
    (q + 1)).injective.subsingleton

/-- The adjunction `ε⁻¹ ⊣ ε_*` induces bijections `Extᵠ(A, ε_* G) ⟶ Extᵠ(ε⁻¹ A, G)` for every
étale sheaf `G` with `Rᵠε_* G = 0` for `q > 0`. -/
lemma bijective_zariskiToEtale_comparison
    (A : Sheaf (Opens.grothendieckTopology T.zariskiSpace) AddCommGrpCat.{u + 1})
    (G : Sheaf T.smallEtaleTopology AddCommGrpCat.{u + 1})
    (hG : ∀ q : ℕ, IsZero (((etaleToZariski T).rightDerived (q + 1)).obj G)) (q : ℕ) :
    Function.Bijective (Ext.mapExactFunctorComparison (zariskiToEtale T)
      (zariskiToEtaleAdjunction T).counit (𝟙 ((zariskiToEtale T).obj A)) G q) := by
  refine Ext.mapExactFunctorComparison_bijective (zariskiToEtale T) _ _
    (fun G ↦ ∀ q : ℕ, IsZero (((etaleToZariski T).rightDerived (q + 1)).obj G)) ?_ ?_ q G hG
  · intro X _
    have key (f : A ⟶ (etaleToZariski T).obj X) :
        Ext.mapExactFunctorComparison (zariskiToEtale T) (zariskiToEtaleAdjunction T).counit
          (𝟙 ((zariskiToEtale T).obj A)) X 0 (Ext.mk₀ f) =
            Ext.mk₀ (((zariskiToEtaleAdjunction T).homEquiv _ _).symm f) := by
      rw [Ext.mapExactFunctorComparison_apply, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀,
        Ext.mk₀_comp_mk₀, Category.id_comp, Adjunction.homEquiv_counit]
    refine ⟨fun x y h ↦ ?_, fun z ↦ ?_⟩
    · obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
      obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
      rw [key, key] at h
      rw [((zariskiToEtaleAdjunction T).homEquiv _ _).symm.injective
        ((Ext.mk₀_bijective _ _).1 h)]
    · obtain ⟨h, rfl⟩ := (Ext.mk₀_bijective _ _).2 z
      refine ⟨Ext.mk₀ ((zariskiToEtaleAdjunction T).homEquiv _ _ h), ?_⟩
      rw [key, Equiv.symm_apply_apply]
  · intro X hX
    let S := ShortComplex.mk (Injective.ι X) (cokernel.π (Injective.ι X)) (cokernel.condition _)
    have hS : S.ShortExact :=
      ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel _) inferInstance inferInstance
    have h₂ (q : ℕ) : IsZero (((etaleToZariski T).rightDerived (q + 1)).obj S.X₂) :=
      (etaleToZariski T).isZero_rightDerived_obj_injective_succ q _
    have : Injective ((etaleToZariski T).obj S.X₂) :=
      (zariskiToEtaleAdjunction T).map_injective _ inferInstance
    refine ⟨S, Iso.refl _, hS.map_of_isZero_rightDerived_one _ (hX 0), hS.map_of_exact _, h₂,
      fun q ↦ hS.isZero_rightDerived_X₃ _ (q + 1) (h₂ q) (hX (q + 1)),
      fun n x ↦ Ext.eq_zero_of_injective x, fun n y ↦ Ext.eq_zero_of_injective y⟩

/-- **The comparison `Hᵠ(T_Zar, 𝒪) ⟶ Hᵠ(T_ét, 𝔾ₐ)` is bijective** (Stacks, Tag 03DW). -/
theorem gaComparison_bijective (q : ℕ) : Function.Bijective (gaComparison T q) := by
  have e : ⇑(gaComparison T q) =
      (Ext.precompAddEquiv ((zariskiToEtaleConstIso T).app _).symm _ q) ∘
        (Ext.mapExactFunctorComparison (zariskiToEtale T) (zariskiToEtaleAdjunction T).counit
          (𝟙 _) T.gaSheaf q) ∘ (Ext.postcompAddEquiv _ (unitAbSheafULiftIso T) q) ∘
        (Ext.mapExactFunctorComparison (zariskiULift T) (Functor.leftUnitor _).hom
          (zariskiULiftConstIso T).hom (unitAbSheaf T) q) := by
    ext x
    simp only [Function.comp_apply, Ext.precompAddEquiv_apply, Ext.postcompAddEquiv_apply,
      Ext.mapExactFunctorComparison_apply, gaComparison_apply, Ext.comp_mapExactFunctor,
      gaComparisonCoeff, Adjunction.homEquiv_counit, gaComparisonConstIso, Iso.trans_hom,
      Iso.symm_hom, Iso.app_inv, Functor.mapIso_hom, Ext.mapExactFunctor_comp,
      Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_second_deg_zero,
      Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀_assoc,
      Functor.map_comp, Category.id_comp, Functor.leftUnitor_hom_app, Iso.app_hom]
    erw [CategoryTheory.Functor.map_id, Category.id_comp]
  rw [e]
  exact (Ext.precompAddEquiv _ _ q).bijective.comp
    ((bijective_zariskiToEtale_comparison T _ _ (isZero_rightDerived_etaleToZariski_gaSheaf T)
      q).comp ((Ext.postcompAddEquiv _ _ q).bijective.comp
        (bijective_zariskiULift_comparison T _ q)))

/-- The coefficient map `Φ_T(𝒪_T) ⟶ 𝔾ₐ` intertwines multiplication by a global function. -/
lemma gaComparisonFunctor_map_smulHom_comp_gaComparisonCoeff (a : Γ(T, ⊤)) :
    (gaComparisonFunctor T).map ((SheafOfModules.toSheaf T.ringCatSheaf).map
        (Modules.smulHom (X := T) (SheafOfModules.unit T.ringCatSheaf) a)) ≫ gaComparisonCoeff T =
      gaComparisonCoeff T ≫ gaMul a := by
  rw [gaComparisonCoeff, Functor.comp_map, ← Adjunction.homEquiv_naturality_left_symm,
    ← Adjunction.homEquiv_naturality_right_symm]
  congr 1
  ext V x
  apply ULift.ext
  change (zariskiSpaceOpens V.unop).topIso.inv
      (T.presheaf.map (homOfLE (le_top (a := zariskiSpaceOpens V.unop))).op a *
        ULift.down (α := Γ(T, zariskiSpaceOpens V.unop)) x) =
    (zariskiSpaceOpens V.unop).ι.appTop a * (zariskiSpaceOpens V.unop).topIso.inv
      (ULift.down (α := Γ(T, zariskiSpaceOpens V.unop)) x)
  rw [map_mul]
  congr 1
  rw [← CommRingCat.comp_apply, Scheme.Opens.ι_appTop, Scheme.Opens.topIso_inv,
    ← Functor.map_comp]
  rfl

/-- The comparison `Hᵠ(T_Zar, 𝒪) ⟶ Hᵠ(T_ét, 𝔾ₐ)` intertwines multiplication by a global
function `a` on Zariski cohomology with the map induced by `gaMul a` on étale cohomology. -/
theorem gaComparison_map_smulHom (a : Γ(T, ⊤)) (q : ℕ) (x : Sheaf.H.{u} (unitAbSheaf T) q) :
    gaComparison T q (Sheaf.H.map ((SheafOfModules.toSheaf T.ringCatSheaf).map
        (Modules.smulHom (X := T) (SheafOfModules.unit T.ringCatSheaf) a)) q x) =
      Sheaf.H.map (gaMul a) q (gaComparison T q x) := by
  rw [gaComparison_apply, gaComparison_apply, Sheaf.H.map_apply, Sheaf.H.map_apply,
    Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
  simp only [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]
  rw [gaComparisonFunctor_map_smulHom_comp_gaComparisonCoeff]

end AlgebraicGeometry.Scheme
