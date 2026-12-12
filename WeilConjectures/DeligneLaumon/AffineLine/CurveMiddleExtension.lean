/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.DeligneLaumon.AffineLine.PerversePunctual
public import WeilConjectures.DeligneLaumon.AffineLine.CurvePunctualPart

/-!
# Middle extensions on a smooth curve have no punctual subobjects or quotients

Let `X` be a smooth curve over `k₀`, `j : U ↪ X` a dense quasi-compact open immersion and `N` a
lisse Weil sheaf on `U`. The middle extension `(j_*N)[1]` is curve perverse
(`AlgebraicGeometry.WeilComplex.isCurvePerverse_shift_toComplex_lowerStar`), and it has neither a
nonzero punctual subobject
(`AlgebraicGeometry.WeilComplex.isZero_of_mono_shift_toComplex_lowerStar`) nor a nonzero punctual
quotient (`AlgebraicGeometry.WeilComplex.isZero_of_epi_shift_toComplex_lowerStar`) in the curve
perverse heart.

## Implementation details

A quotient `(j_*N)[1] ⟶ G[0]` vanishes for degree reasons. A subobject `G[0] ⟶ (j_*N)[1]` with
cone `R` gives an exact sequence `0 ⟶ j_*N ⟶ 𝓗⁻¹R ⟶ G ⟶ 0` of Weil sheaves in which `𝓗⁻¹R` has
no nonzero punctual subsheaf. On a dense open `k : V ↪ U` avoiding the support of `G`, the map
`θ : 𝓗⁻¹R ⟶ j_* k_* (𝓗⁻¹R|_V)` is injective and its composite with `j_*N ⟶ 𝓗⁻¹R` is an
isomorphism, `N` being lisse (`AlgebraicGeometry.WeilSheaf.isIso_of_mono_of_exact`). Hence
`j_*N ≅ 𝓗⁻¹R` and `G = 0`.
-/

@[expose] public section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

/-- On a scheme smooth of relative dimension one over a field, the complement of a set of points
with finite residue fields is dense: it contains every generic point. -/
theorem Scheme.dense_compl_biUnion_finitePoints {K : Type u} [Field K] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 f] {S : Set X.finitePoints} :
    Dense (⋃ x ∈ S, {x.val} : Set X)ᶜ := by
  refine dense_iff_closure_eq.2 (Set.eq_univ_iff_forall.2 fun y ↦ ?_)
  have hC := irreducibleComponent_mem_irreducibleComponents y
  have hg := hC.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents _ hC)
  have hη : hC.1.genericPoint ∈ genericPoints X := by
    change closure {_} ∈ irreducibleComponents _
    rw [hg.def]
    exact hC
  have hηS : hC.1.genericPoint ∈ (⋃ x ∈ S, {x.val} : Set X)ᶜ := by
    intro h
    obtain ⟨x, -, hx⟩ := Set.mem_iUnion₂.1 h
    rw [Set.mem_singleton_iff] at hx
    exact not_isClosed_singleton_of_mem_genericPoints f hη
      (hx ▸ X.isClosed_singleton_of_mem_finitePoints x.property)
  exact closure_mono (Set.singleton_subset_iff.2 hηS)
    (specializes_iff_mem_closure.1 (hg.specializes mem_irreducibleComponent))

namespace WeilSheaf

attribute [local instance 1000] IsSeparated.isSeparated_of_mono

variable {k₀ : Type u} [Field k₀] [Finite k₀] {l : ℕ} [Fact l.Prime] [Fact (ringChar k₀ ≠ l)]
  {X U : Scheme.{u}} [X.Over (Spec (CommRingCat.of k₀))] [U.Over (Spec (CommRingCat.of k₀))]
  [LocallyOfFiniteType (X ↘ Spec (CommRingCat.of k₀))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (CommRingCat.of k₀))]
  [QuasiCompact (X ↘ Spec (CommRingCat.of k₀))]
  (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j] [j.IsOver (Spec (CommRingCat.of k₀))]
  [IsDominant j]

/-- **Extensions of a middle extension by punctual sheaves are trivial.** Let `M ↪ B ↠ C` be an
exact sequence of Weil sheaves on a smooth curve with `M ≅ j_*N` for a lisse `N` on a dense open
`j : U ↪ X`, `C` punctual and `B` without nonzero punctual subsheaf. Then `M ⟶ B` is an
isomorphism, so that `C = 0`. -/
theorem isIso_of_mono_of_exact {N : WeilSheaf k₀ l U} (hN : N.IsLisse) {M B C : WeilSheaf k₀ l X}
    (eM : M ≅ (lowerStar j).obj N) (s : M ⟶ B) (t : B ⟶ C) [Mono s] [Epi t] (hst : s ≫ t = 0)
    (h : (ShortComplex.mk s t hst).Exact) (hC : C.support.Finite)
    (hB : ∀ (G : WeilSheaf k₀ l X) (i : G ⟶ B), Mono i → G.support.Finite → IsZero G) :
    IsIso s := by
  classical
  have : LocallyOfFiniteType (U ↘ Spec (CommRingCat.of k₀)) := by
    rw [← comp_over j]
    infer_instance
  have : QuasiCompact (U ↘ Spec (CommRingCat.of k₀)) := by
    rw [← comp_over j]
    infer_instance
  have : SmoothOfRelativeDimension 1 (U ↘ Spec (CommRingCat.of k₀)) := by
    rw [← comp_over j]
    exact inferInstanceAs (SmoothOfRelativeDimension (0 + 1) _)
  have : IsNoetherian U := isNoetherian_of_locallyOfFiniteType (U ↘ Spec (.of k₀))
  -- the dense open `V ⊆ U` of the points lying off the support of `C`
  let V₀ : X.Opens := ⟨(⋃ x ∈ C.support, {x.val})ᶜ,
    (hC.isClosed_biUnion fun x _ ↦ X.isClosed_singleton_of_mem_finitePoints
        x.property).isOpen_compl⟩
  have hV₀ : Dense (V₀ : Set X) :=
    Scheme.dense_compl_biUnion_finitePoints (X ↘ Spec (CommRingCat.of k₀))
  let V : U.Opens := j ⁻¹ᵁ V₀
  have hV : Dense (V : Set U) := hV₀.preimage j.isOpenEmbedding.isOpenMap
  have : IsDominant V.ι := ⟨by rwa [DenseRange, Scheme.Opens.range_ι]⟩
  have hVj : Dense (Set.range (V.ι ≫ j).base) := by
    have h := j.denseRange.comp (show DenseRange V.ι.base by
      rw [DenseRange, Scheme.Opens.range_ι]; exact hV) j.base.hom.continuous
    exact h.mono (by rintro _ ⟨x, rfl⟩; exact ⟨x, by simp⟩)
  -- the restriction `ρ = k^* j^*` to `V`
  let ρ := upperStar (k₀ := k₀) (l := l) j ⋙ upperStar V.ι
  -- a sheaf vanishing on `V` is punctual
  have hpunct (G : WeilSheaf k₀ l X) (h : IsZero (ρ.obj G)) : G.support.Finite :=
    support_finite_of_isZero_upperStar_of_dense (V.ι ≫ j) hVj G
      (h.of_iso ((upperStarCompIso V.ι j).app G))
  have : LocallyOfFiniteType ((V : Scheme) ↘ Spec (CommRingCat.of k₀)) := by
    rw [← comp_over V.ι]
    infer_instance
  have hC0 : IsZero (ρ.obj C) := by
    refine isZero_upperStar_of_forall_notMem_support V.ι ((upperStar j).obj C) fun y hy ↦ ?_
    rw [mem_support_upperStar_iff] at hy
    exact y.val.property (Set.mem_biUnion hy rfl)
  -- `ρ.map s` is an isomorphism, the cokernel `C` of `s` vanishing on `V`
  have eC : cokernel s ≅ C := (cokernelIsCokernel s).coconePointUniqueUpToIso h.gIsCokernel
  have : Epi (ρ.map s) := Preadditive.epi_of_isZero_cokernel _
    ((hC0.of_iso (ρ.mapIso eC)).of_iso (PreservesCokernel.iso ρ s).symm)
  have : Mono (ρ.map s) := ρ.map_mono s
  have hρs : IsIso (ρ.map s) := isIso_of_mono_of_epi _
  rw [Functor.comp_map] at hρs
  set adj := upperStarLowerStarAdjunction (k₀ := k₀) (l := l) j
  set adjV := upperStarLowerStarAdjunction (k₀ := k₀) (l := l) V.ι
  -- `θ : B ⟶ j_* k_* (B|_V)`, adjoint to the identity of `B|_V`
  obtain ⟨u, hu⟩ : ∃ u, u = adjV.homEquiv _ _ (𝟙 ((upperStar V.ι).obj ((upperStar j).obj B))) :=
    ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = adj.homEquiv _ _ u := ⟨_, rfl⟩
  -- `θ` is an isomorphism on `V`
  have hVu : IsIso ((upperStar V.ι).map u) := by
    have h := adjV.homEquiv_counit (g := u)
    rw [hu, Equiv.symm_apply_apply, ← hu] at h
    have : IsIso ((upperStar V.ι).map u ≫ adjV.counit.app _) := by
      rw [← h]
      infer_instance
    exact IsIso.of_isIso_comp_right _ (adjV.counit.app _)
  have hρθ : IsIso (ρ.map θ) := by
    have h := adj.homEquiv_counit (g := θ)
    rw [hθ, Equiv.symm_apply_apply, ← hθ] at h
    have h2 := h ▸ hVu
    rw [Functor.map_comp] at h2
    rw [Functor.comp_map]
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ inferInstance h2
  -- `θ` is injective: its kernel vanishes on `V`
  have : Mono θ := by
    refine Preadditive.mono_of_isZero_kernel _ (hB _ (kernel.ι _) inferInstance (hpunct _ ?_))
    have := @IsIso.mono_of_iso _ _ _ _ _ hρθ
    exact (isZero_kernel_of_mono _).of_iso (PreservesKernel.iso ρ θ)
  -- `s ≫ θ` is an isomorphism
  have : IsIso (adj.unit.app M) := (adj.isIso_unit_app_iff_of_iso_obj eM).2
    (Adjunction.isIso_unit_app_obj_of_isIso_counit_app adj N)
  have : IsIso (adjV.unit.app ((upperStar j).obj M)) :=
    (hN.of_iso ((upperStar j).mapIso eM ≪≫ upperStarDirectImageIso j N).symm
      ).isIso_upperStarLowerStarAdjunction_unit_app V.ι (by rwa [Scheme.Opens.range_ι])
  have : IsIso (s ≫ θ) := by
    rw [hθ, hu, ← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_left,
      Category.comp_id, Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
    infer_instance
  have : Epi θ := epi_of_epi s θ
  have : IsIso θ := isIso_of_mono_of_epi θ
  exact IsIso.of_isIso_comp_right s θ

end WeilSheaf

namespace WeilComplex

variable {k₀ : Type u} [Field k₀] [Finite k₀] {l : ℕ} [Fact l.Prime] [Fact (ringChar k₀ ≠ l)]
  {X U : Scheme.{u}} [X.Over (Spec (CommRingCat.of k₀))] [U.Over (Spec (CommRingCat.of k₀))]
  [LocallyOfFiniteType (X ↘ Spec (CommRingCat.of k₀))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (CommRingCat.of k₀))]
  (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j] [j.IsOver (Spec (CommRingCat.of k₀))]

/-- The middle extension `(j_*N)[1]` of a lisse Weil sheaf `N` on an open `j : U ↪ X` of a smooth
curve is curve perverse. -/
theorem isCurvePerverse_shift_toComplex_lowerStar {N : WeilSheaf k₀ l U} (hN : N.IsLisse) :
    ((WeilSheaf.toComplex.obj ((WeilSheaf.lowerStar j).obj N))⟦(1 : ℤ)⟧).IsCurvePerverse :=
  isCurvePerverse_shift_one_toComplex _ fun _ i _ hG ↦
    IsZero.of_mono_eq_zero i (WeilSheaf.eq_zero_of_support_finite_of_isLisse j hN hG i)

/-- **Middle extensions have no punctual quotient**: on a smooth curve, a quotient of the middle
extension `(j_*N)[1]` of a lisse Weil sheaf `N` by a punctual Weil sheaf `G[0]` in the curve
perverse heart vanishes. -/
theorem isZero_of_epi_shift_toComplex_lowerStar {N : WeilSheaf k₀ l U} (hN : N.IsLisse)
    (G : WeilSheaf k₀ l X) (hG : G.support.Finite)
    (f : (⟨_, isCurvePerverse_shift_toComplex_lowerStar j hN⟩ :
      ObjectProperty.FullSubcategory (IsCurvePerverse : ObjectProperty (WeilComplex k₀ l X))) ⟶
        punctualObj G hG) [Epi f] :
    IsZero G := by
  have hP := isCurvePerverse_shift_toComplex_lowerStar j hN
  have hP0 : IsZero ((homologySheaf (0 : ℤ)).obj
      ((WeilSheaf.toComplex.obj ((WeilSheaf.lowerStar j).obj N))⟦(1 : ℤ)⟧)) :=
    isZero_homologySheaf_shift_one_toComplex _ (by norm_num)
  have h0 : f.hom = 0 := (homologySheaf_map_bijective 0 hP.1.1
    fun a ha ↦ isZero_homologySheaf_singleComplex ha.ne G).1 (hP0.eq_of_src _ _)
  exact isZero_of_isZero_punctualObj
    (IsZero.of_epi_eq_zero f (ObjectProperty.hom_ext _ (h0.trans rfl)))

/-- **Middle extensions have no punctual subobject**: on a smooth curve `X`, a subobject `G[0]` of
the middle extension `(j_*N)[1]` of a lisse Weil sheaf `N` on a dense open `j : U ↪ X` in the
curve perverse heart, with `G` punctual, vanishes. -/
theorem isZero_of_mono_shift_toComplex_lowerStar [QuasiCompact (X ↘ Spec (CommRingCat.of k₀))]
    [IsDominant j] {N : WeilSheaf k₀ l U} (hN : N.IsLisse) (G : WeilSheaf k₀ l X)
    (hG : G.support.Finite)
    (f : punctualObj G hG ⟶ ⟨_, isCurvePerverse_shift_toComplex_lowerStar j hN⟩) [Mono f] :
    IsZero G := by
  obtain ⟨R, g, h, hT⟩ := Pretriangulated.distinguished_cocone_triangle f.hom
  have hR := isCurvePerverse_of_mono f g h hT
  set T := Pretriangulated.Triangle.mk f.hom g h
  set M := (WeilSheaf.lowerStar j).obj N
  -- the exact sequence `0 ⟶ j_*N ⟶ 𝓗⁻¹R ⟶ G ⟶ 0`
  have : Mono ((homologySheaf (-1 : ℤ)).map T.mor₂) :=
    (homologySheaf_exact₂ T (-1) hT).mono_g
      ((isZero_homologySheaf_singleComplex (by norm_num) G).eq_of_src _ _)
  have : Epi (homologySheafδ T (-1) 0 (by norm_num)) :=
    (homologySheaf_exact₁ T (-1) 0 hT (by norm_num)).epi_f
      ((isZero_homologySheaf_shift_one_toComplex M (by norm_num)).eq_of_tgt _ _)
  let e : (homologySheaf (0 : ℤ)).obj (WeilSheaf.toComplex.obj G) ≅ G :=
    WeilSheaf.toComplexCompHomologySheafIso.app G
  have hC : ((homologySheaf (0 : ℤ)).obj (WeilSheaf.toComplex.obj G)).support.Finite := by
    rw [WeilSheaf.support_congr e]
    exact hG
  have := WeilSheaf.isIso_of_mono_of_exact j hN
    (homologySheafShiftToComplexIso M 1 (-1) (add_neg_cancel 1)) _ _ _
    (homologySheaf_exact₃ T (-1) 0 hT (neg_add_cancel 1)) hC hR.2.2
  have hδ : homologySheafδ T (-1) 0 (by norm_num) = 0 :=
    (cancel_epi ((homologySheaf (-1 : ℤ)).map T.mor₂)).1
      (by rw [homologySheaf_map_mor₂_comp_δ T (-1) 0 hT, comp_zero])
  exact (IsZero.of_epi_eq_zero _ hδ).of_iso e.symm

end WeilComplex

end AlgebraicGeometry
