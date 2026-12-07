/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.Proper.Smooth.UnitCohomologyEtaleGluing

/-!
# The global comparison of `Hᵠ(V ×_S X, 𝒪)` with `Γ(V, V^*Rᵠf_* 𝒪_X)`

Gluing the local comparisons over the étale sheaf `V ↦ Γ(V, V^*M)` gives, for every étale
`S`-scheme `U`, a map `Hᵠ(U ×_S X, 𝒪) ⟶ Γ(U, U^*M)` which is additive, natural in `U` and
linear over `Γ(U, 𝒪)`.

## Main definitions

- `AlgebraicGeometry.Etale.etaleComparison`: the glued comparison.

## References

* Stacks Project, Tags 01XJ, 02KH and 03DR
-/

@[expose] public section

universe u

open CategoryTheory Limits Opposite TensorProduct

namespace AlgebraicGeometry

namespace Etale

open Scheme

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] Modules.enoughInjectives
attribute [local irreducible] Modules.tensorPullback Modules.tensorPullbackObj
  Modules.etaleTensorSectionsRestriction

variable {X S : Scheme.{u}} (f : X ⟶ S) (q : ℕ)

/-- The presieve of morphisms from affine étale `S`-schemes admitting an affine chart. -/
def smallArrows (U : S.Etale) : Presieve U :=
  fun V _ ↦ IsAffine V.left ∧ Nonempty (AffineChart V)

lemma generate_smallArrows_mem (U : S.Etale) :
    Sieve.generate (smallArrows U) ∈ S.smallEtaleTopology U := by
  refine generate_mem_smallEtaleTopology U _ (IsSmallAffineOpen U) (fun z ↦ ?_) ?_
  · obtain ⟨O, hz, -, hO, W, hW, -, hOW⟩ :=
      exists_isSmallAffineOpen U z ⊤ trivial ⊤ trivial
    exact ⟨O, ⟨hO, W, hW, hOW⟩, hz⟩
  · rintro O ⟨hO, W, hW, hOW⟩
    exact ⟨hO, ⟨openChart U O W hW hOW⟩⟩

variable [QuasiCompact f] [QuasiSeparated f] [(unitHigherDirectImage f q).IsQuasicoherent]

omit [QuasiCompact f] [QuasiSeparated f] in
/-- Sections agreeing after restriction to all affine étale schemes with affine charts are
equal. -/
lemma comparison_ext {U : S.Etale}
    {s t : Γ((Modules.tensorPullback U.hom).obj (unitHigherDirectImage f q), ⊤)}
    (h : ∀ (V : S.Etale) [IsAffine V.left] (g : V ⟶ U), AffineChart V →
      sealedRestriction (unitHigherDirectImage f q) g s =
        sealedRestriction (unitHigherDirectImage f q) g t) : s = t :=
  sealedRestriction_ext (unitHigherDirectImage f q) (smallArrows U) (generate_smallArrows_mem U)
    fun V g hg ↦ by
      have := hg.1
      exact h V g hg.2.some

/-- The family of local comparisons on the small affine arrows to `U`. -/
def comparisonFamily (U : S.Etale)
    (z : Modules.H (X := Limits.pullback U.hom f) (SheafOfModules.unit _) q) :
    Presieve.FamilyOfElements
      ((Modules.etaleTensorSectionsSheaf (unitHigherDirectImage f q)).obj ⋙
        forget AddCommGrpCat.{u}) (smallArrows U) :=
  fun _ g hg ↦
    letI := hg.1
    localComparison f q hg.2.some (Modules.unitCohomologyPullback (etalePullbackMap f g) q z)

lemma comparisonFamily_apply (U : S.Etale)
    (z : Modules.H (X := Limits.pullback U.hom f) (SheafOfModules.unit _) q) {V : S.Etale}
    [IsAffine V.left] (g : V ⟶ U) (hg : smallArrows U g) (c : AffineChart V) :
    comparisonFamily f q U z g hg =
      localComparison f q c (Modules.unitCohomologyPullback (etalePullbackMap f g) q z) :=
  DFunLike.congr_fun (localComparison_indep f q _ _) _

/-- The local comparison along a composite, in terms of any chart of the source. -/
lemma sealedRestriction_localComparison {V V' U : S.Etale} [IsAffine V.left] [IsAffine V'.left]
    (k : V' ⟶ V) (g : V ⟶ U) (c : AffineChart V) (d : AffineChart V')
    (z : Modules.H (X := Limits.pullback U.hom f) (SheafOfModules.unit _) q) :
    sealedRestriction (unitHigherDirectImage f q) k
        (localComparison f q c (Modules.unitCohomologyPullback (etalePullbackMap f g) q z)) =
      localComparison f q d (Modules.unitCohomologyPullback (etalePullbackMap f (k ≫ g)) q z) := by
  rw [← localComparison_naturality, unitCohomologyPullback_etalePullbackMap_comp]
  exact DFunLike.congr_fun (localComparison_indep f q _ _) _

lemma comparisonFamily_compatible (U : S.Etale)
    (z : Modules.H (X := Limits.pullback U.hom f) (SheafOfModules.unit _) q) :
    (comparisonFamily f q U z).Compatible := by
  intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ hcomm
  have := h₁.1
  have := h₂.1
  rw [etaleTensorSections_map_apply, etaleTensorSections_map_apply,
    comparisonFamily_apply f q U z f₁ h₁ h₁.2.some, comparisonFamily_apply f q U z f₂ h₂ h₂.2.some]
  refine sealedRestriction_ext (unitHigherDirectImage f q) (smallArrows Z)
    (generate_smallArrows_mem Z) fun V k hk ↦ ?_
  have := hk.1
  rw [sealedRestriction_comp_apply, sealedRestriction_comp_apply,
    sealedRestriction_localComparison f q _ _ _ hk.2.some,
    sealedRestriction_localComparison f q _ _ _ hk.2.some, Category.assoc, Category.assoc, hcomm]

omit [QuasiCompact f] [QuasiSeparated f] in
lemma isSheafFor_smallArrows (U : S.Etale) :
    Presieve.IsSheafFor ((Modules.etaleTensorSectionsSheaf (unitHigherDirectImage f q)).obj ⋙
      forget AddCommGrpCat.{u}) (smallArrows U) :=
  (Presieve.isSheafFor_iff_generate _).mpr
    (etaleTensorSections_isSheaf _ _ (generate_smallArrows_mem U))

/-- The **glued comparison** `Hᵠ(U ×_S X, 𝒪) ⟶ Γ(U, U^*Rᵠf_* 𝒪_X)`. -/
def etaleComparisonFun (U : S.Etale)
    (z : Modules.H (X := Limits.pullback U.hom f) (SheafOfModules.unit _) q) :
    Γ((Modules.tensorPullback U.hom).obj (unitHigherDirectImage f q), ⊤) :=
  (isSheafFor_smallArrows f q U).amalgamate (comparisonFamily f q U z)
    (comparisonFamily_compatible f q U z)

lemma etaleComparisonFun_valid_glue (U : S.Etale)
    (z : Modules.H (X := Limits.pullback U.hom f) (SheafOfModules.unit _) q) {V : S.Etale}
    (g : V ⟶ U) (hg : smallArrows U g) :
    ((Modules.etaleTensorSectionsSheaf (unitHigherDirectImage f q)).obj ⋙
        forget AddCommGrpCat.{u}).map g.op (etaleComparisonFun f q U z) =
      comparisonFamily f q U z g hg := by
  rw [etaleComparisonFun]
  exact (isSheafFor_smallArrows f q U).valid_glue (comparisonFamily_compatible f q U z) g hg

lemma sealedRestriction_etaleComparisonFun_eq_map (U : S.Etale)
    (z : Modules.H (X := Limits.pullback U.hom f) (SheafOfModules.unit _) q) {V : S.Etale}
    (g : V ⟶ U) :
    sealedRestriction (unitHigherDirectImage f q) g (etaleComparisonFun f q U z) =
      ((Modules.etaleTensorSectionsSheaf (unitHigherDirectImage f q)).obj ⋙
        forget AddCommGrpCat.{u}).map g.op (etaleComparisonFun f q U z) :=
  (etaleTensorSections_map_apply _ g _).symm

/-- The glued comparison restricts to the local comparisons. -/
lemma sealedRestriction_etaleComparisonFun (U : S.Etale)
    (z : Modules.H (X := Limits.pullback U.hom f) (SheafOfModules.unit _) q) {V : S.Etale}
    [IsAffine V.left] (g : V ⟶ U) (c : AffineChart V) :
    sealedRestriction (unitHigherDirectImage f q) g (etaleComparisonFun f q U z) =
      localComparison f q c (Modules.unitCohomologyPullback (etalePullbackMap f g) q z) := by
  have hg : smallArrows U g := ⟨inferInstance, ⟨c⟩⟩
  exact (sealedRestriction_etaleComparisonFun_eq_map f q U z g).trans
    ((etaleComparisonFun_valid_glue f q U z g hg).trans (comparisonFamily_apply f q U z g hg c))

/-- The glued comparison, as an additive map. -/
def etaleComparison (U : S.Etale) :
    Modules.H (X := Limits.pullback U.hom f) (SheafOfModules.unit _) q →+
      Γ((Modules.tensorPullback U.hom).obj (unitHigherDirectImage f q), ⊤) where
  toFun := etaleComparisonFun f q U
  map_zero' := comparison_ext f q fun V _ g c ↦ by
    rw [sealedRestriction_etaleComparisonFun f q U 0 g c, map_zero, map_zero, map_zero]
  map_add' z z' := comparison_ext f q fun V _ g c ↦ by
    rw [sealedRestriction_etaleComparisonFun f q U _ g c, map_add, map_add, map_add,
      sealedRestriction_etaleComparisonFun f q U z g c,
      sealedRestriction_etaleComparisonFun f q U z' g c]

lemma sealedRestriction_etaleComparison (U : S.Etale)
    (z : Modules.H (X := Limits.pullback U.hom f) (SheafOfModules.unit _) q) {V : S.Etale}
    [IsAffine V.left] (g : V ⟶ U) (c : AffineChart V) :
    sealedRestriction (unitHigherDirectImage f q) g (etaleComparison f q U z) =
      localComparison f q c (Modules.unitCohomologyPullback (etalePullbackMap f g) q z) :=
  sealedRestriction_etaleComparisonFun f q U z g c

/-- **Naturality** of the glued comparison. -/
lemma etaleComparison_naturality {U U' : S.Etale} (h : U' ⟶ U)
    (z : Modules.H (X := Limits.pullback U.hom f) (SheafOfModules.unit _) q) :
    sealedRestriction (unitHigherDirectImage f q) h (etaleComparison f q U z) =
      etaleComparison f q U' (Modules.unitCohomologyPullback (etalePullbackMap f h) q z) :=
  comparison_ext f q fun V _ g c ↦ by
    rw [sealedRestriction_comp_apply, sealedRestriction_etaleComparison f q U z (g ≫ h) c,
      sealedRestriction_etaleComparison f q U' _ g c,
      unitCohomologyPullback_etalePullbackMap_comp]


/-- The local comparison is linear over `Γ(V, 𝒪)`. -/
lemma localComparison_smul {V : S.Etale} [IsAffine V.left] (c : AffineChart V)
    (a : Γ(V.left, ⊤)) (z : Modules.H (X := Limits.pullback V.hom f) (SheafOfModules.unit _) q) :
    localComparison f q c ((Limits.pullback.fst V.hom f).appTop a • z) =
      a • localComparison f q c z := by
  induction z using chart_induction f q c with
  | hadd x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]
  | hgen b x =>
    rw [smul_smul, ← map_mul, localComparison_smul_pullback_sealed,
      localComparison_smul_pullback_sealed, mul_smul]

/-- The glued comparison is linear over `Γ(U, 𝒪)`. -/
lemma etaleComparison_smul (U : S.Etale) (a : Γ(U.left, ⊤))
    (z : Modules.H (X := Limits.pullback U.hom f) (SheafOfModules.unit _) q) :
    etaleComparison f q U ((Limits.pullback.fst U.hom f).appTop a • z) =
      a • etaleComparison f q U z :=
  comparison_ext f q fun V _ g c ↦ by
    rw [sealedRestriction_etaleComparison f q U _ g c, sealedRestriction_smul_apply,
      sealedRestriction_etaleComparison f q U z g c, unitCohomologyPullback_etalePullbackMap_smul,
      localComparison_smul]

/-! ### Bijectivity over affine étale schemes -/

/-- The inclusion of nested opens of an étale `S`-scheme. -/
def openHom (U : S.Etale) {O O' : U.left.Opens} (e : O' ≤ O) : openObj U O' ⟶ openObj U O :=
  MorphismProperty.Over.homMk (U.left.homOfLE e) (U.left.homOfLE_ι_assoc e U.hom)

omit [QuasiCompact f] [QuasiSeparated f] [(unitHigherDirectImage f q).IsQuasicoherent] in
lemma openHom_comp_openArrow (U : S.Etale) {O O' : U.left.Opens} (e : O' ≤ O) :
    openHom U e ≫ openArrow U O = openArrow U O' := by
  apply MorphismProperty.Over.Hom.ext
  exact Scheme.homOfLE_ι _ e

/-- The Leray map of `X_U ⟶ U` over an open `O` of `U`, on `Hᵠ(X_O, 𝒪)`. -/
def openLeray (U : S.Etale) (O : U.left.Opens) :
    Modules.H (X := Limits.pullback (openObj U O).hom f) (SheafOfModules.unit _) q →+
      Γ(unitHigherDirectImage (Limits.pullback.fst U.hom f) q, O) :=
  Modules.unitLerayMapOfIsPullback (O := O) (isPullback_etalePullbackMap f (openArrow U O)) q

omit [(unitHigherDirectImage f q).IsQuasicoherent] in
lemma openLeray_bijective (U : S.Etale) (O : U.left.Opens) (hO : IsAffineOpen O) :
    Function.Bijective (openLeray f q U O) :=
  Modules.unitLerayMapOfIsPullback_bijective _ q hO

omit [QuasiCompact f] [QuasiSeparated f] [(unitHigherDirectImage f q).IsQuasicoherent] in
lemma openLeray_restrict (U : S.Etale) {O O' : U.left.Opens} (e : O' ≤ O)
    (z : Modules.H (X := Limits.pullback (openObj U O).hom f) (SheafOfModules.unit _) q) :
    openLeray f q U O' (Modules.unitCohomologyPullback (etalePullbackMap f (openHom U e)) q z) =
      (unitHigherDirectImage (Limits.pullback.fst U.hom f) q).presheaf.map (homOfLE e).op
        (openLeray f q U O z) :=
  Modules.unitLerayMapOfIsPullback_restrict _ _ e _
    (by rw [← etalePullbackMap_comp, openHom_comp_openArrow]) q z

omit [QuasiCompact f] [QuasiSeparated f] [(unitHigherDirectImage f q).IsQuasicoherent] in
lemma unitCohomologyPullback_openArrow_bijective_top (U : S.Etale) :
    Function.Bijective (Modules.unitCohomologyPullback (etalePullbackMap f (openArrow U ⊤)) q) := by
  have : IsIso (openArrow U ⊤).left := by
    rw [openArrow_left, ← Scheme.topIso_hom]
    infer_instance
  have := (isPullback_etalePullbackMap f (openArrow U ⊤)).isIso_fst_of_isIso
  exact Modules.unitCohomologyPullback_bijective_of_isIso _ q

omit [QuasiCompact f] [QuasiSeparated f] [(unitHigherDirectImage f q).IsQuasicoherent] in
lemma unitCohomologyPullback_openArrow (U : S.Etale) (O : U.left.Opens)
    (z : Modules.H (X := Limits.pullback U.hom f) (SheafOfModules.unit _) q) :
    Modules.unitCohomologyPullback (etalePullbackMap f (openArrow U O)) q z =
      Modules.unitCohomologyPullback (etalePullbackMap f (openHom U (le_top : O ≤ ⊤))) q
        (Modules.unitCohomologyPullback (etalePullbackMap f (openArrow U ⊤)) q z) := by
  rw [unitCohomologyPullback_etalePullbackMap_comp, openHom_comp_openArrow]
end

end Etale

end AlgebraicGeometry
