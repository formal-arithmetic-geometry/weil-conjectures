/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.Proper.Smooth.UnitCohomologyEtaleGlobal

/-!
# Bijectivity of the glued comparison over affine étale schemes

For an affine étale `S`-scheme `U`, the glued comparison `Hᵠ(U ×_S X, 𝒪) ⟶ Γ(U, U^*Rᵠf_* 𝒪_X)`
is bijective: by the Leray isomorphism for the base change `U ×_S X ⟶ U` over the affine `U` and
its small affine opens, both sides are the global sections of sheaves on `U` which agree on a
basis of small affine opens.

## Main statements

- `AlgebraicGeometry.Etale.etaleComparison_bijective`

## References

* Stacks Project, Tags 01XJ and 02KH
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

/-- The higher direct image of `U ×_S X ⟶ U`, as a sheaf of abelian groups on `U`. -/
abbrev baseChangeSheaf (U : S.Etale) : TopCat.Sheaf AddCommGrpCat.{u} U.left :=
  ⟨(unitHigherDirectImage (Limits.pullback.fst U.hom f) q).presheaf, Modules.isSheaf _⟩

lemma le_iSup_isSmallAffineOpen (U : S.Etale) (N : U.left.Opens) :
    N ≤ iSup (fun O : {O // IsSmallAffineOpen U O ∧ O ≤ N} ↦ O.val) := by
  intro z hz
  obtain ⟨O, hzO, hON, hO, W, hW, -, hOW⟩ := exists_isSmallAffineOpen U z N hz ⊤ trivial
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨O, ⟨hO, W, hW, hOW⟩, hON⟩, hzO⟩

/-- The affine chart of a small affine open. -/
def IsSmallAffineOpen.chart {U : S.Etale} {O : U.left.Opens} (h : IsSmallAffineOpen U O) :
    AffineChart (openObj U O) :=
  openChart U O h.2.choose h.2.choose_spec.1 h.2.choose_spec.2

variable [QuasiCompact f] [QuasiSeparated f]

omit [QuasiCompact f] [QuasiSeparated f] in
lemma openLeray_restrict_apply (U : S.Etale) {O O' : U.left.Opens} (e : O' ≤ O)
    (z : Modules.H (X := Limits.pullback (openObj U O).hom f) (SheafOfModules.unit _) q) :
    openLeray f q U O' (Modules.unitCohomologyPullback (etalePullbackMap f (openHom U e)) q z) =
      (baseChangeSheaf f q U).obj.map (homOfLE e).op (openLeray f q U O z) :=
  openLeray_restrict f q U e z

/-- Rewrite both maps in `g (φ w)`, for a morphism `g` of abelian groups and an additive map `φ`.
With `hφ := rfl` and `hg := rfl`, the kernel compares the maps without applying them. -/
private lemma hom_apply_eq_of_eq {G : Type*} [AddCommGroup G] {A B : AddCommGrpCat.{u}}
    {φ φ' : G →+ A} {g g' : A ⟶ B} {w : G} {x : A} {y : B} (hw : φ' w = x)
    (h : ConcreteCategory.hom g' x = y) (hφ : φ = φ') (hg : g = g') :
    ConcreteCategory.hom g (φ w) = y := by
  subst hφ hg hw
  exact h

/-- A class on `U_⊤ ×_S X` vanishing on all small affine opens vanishes. -/
lemma eq_zero_of_forall_restrict (U : S.Etale) [IsAffine U.left]
    (w : Modules.H (X := Limits.pullback (openObj U ⊤).hom f) (SheafOfModules.unit _) q)
    (h : ∀ O (_ : IsSmallAffineOpen U O),
      Modules.unitCohomologyPullback (etalePullbackMap f (openHom U (le_top : O ≤ ⊤))) q w = 0) :
    w = 0 := by
  apply (openLeray_bijective f q U ⊤ (isAffineOpen_top _)).1
  rw [map_zero]
  refine TopCat.Sheaf.eq_of_locally_eq' (baseChangeSheaf f q U)
    (fun O : {O // IsSmallAffineOpen U O ∧ O ≤ ⊤} ↦ O.val) ⊤
    (fun O : {O // IsSmallAffineOpen U O ∧ O ≤ ⊤} ↦ homOfLE O.property.2)
    (le_iSup_isSmallAffineOpen U ⊤) _ _ fun O ↦ ?_
  rw [map_zero]
  exact hom_apply_eq_of_eq rfl ((openLeray_restrict f q U (le_top : O.val ≤ ⊤) w).symm.trans
    ((congrArg (openLeray f q U O.val) (h O.val O.property.1)).trans (map_zero _))) rfl rfl

variable [(unitHigherDirectImage f q).IsQuasicoherent]

/-- The glued comparison is injective over affine étale schemes. -/
theorem etaleComparison_injective (U : S.Etale) [IsAffine U.left] :
    Function.Injective (etaleComparison f q U) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  apply (unitCohomologyPullback_openArrow_bijective_top f q U).1
  rw [map_zero]
  refine eq_zero_of_forall_restrict f q U _ fun O hO ↦ ?_
  have : IsAffine (openObj U O).left := hO.1
  apply (localComparison f q hO.chart).injective
  rw [map_zero, ← unitCohomologyPullback_openArrow, ← sealedRestriction_etaleComparison f q U z
    (openArrow U O) hO.chart, hz, map_zero]


/-- The local preimage of a section on a small affine open. -/
def localPreimage (U : S.Etale) {O : U.left.Opens} (hO : IsSmallAffineOpen U O)
    (s : Γ((Modules.tensorPullback U.hom).obj (unitHigherDirectImage f q), ⊤)) :
    Modules.H (X := Limits.pullback (openObj U O).hom f) (SheafOfModules.unit _) q :=
  letI : IsAffine (openObj U O).left := hO.1
  (localComparison f q hO.chart).symm (sealedRestriction (unitHigherDirectImage f q)
    (openArrow U O) s)

lemma localComparison_localPreimage (U : S.Etale) {O : U.left.Opens} (hO : IsSmallAffineOpen U O)
    (s : Γ((Modules.tensorPullback U.hom).obj (unitHigherDirectImage f q), ⊤)) :
    letI : IsAffine (openObj U O).left := hO.1
    localComparison f q hO.chart (localPreimage f q U hO s) =
      sealedRestriction (unitHigherDirectImage f q) (openArrow U O) s :=
  AddEquiv.apply_symm_apply _ _

/-- The local preimages are compatible with restriction. -/
lemma unitCohomologyPullback_localPreimage (U : S.Etale) {O₁ O₃ : U.left.Opens}
    (h₁ : IsSmallAffineOpen U O₁) (h₃ : IsSmallAffineOpen U O₃) (e : O₃ ≤ O₁)
    (s : Γ((Modules.tensorPullback U.hom).obj (unitHigherDirectImage f q), ⊤)) :
    Modules.unitCohomologyPullback (etalePullbackMap f (openHom U e)) q
        (localPreimage f q U h₁ s) = localPreimage f q U h₃ s := by
  have : IsAffine (openObj U O₁).left := h₁.1
  have : IsAffine (openObj U O₃).left := h₃.1
  apply (localComparison f q h₃.chart).injective
  rw [localComparison_localPreimage, ← DFunLike.congr_fun (localComparison_indep f q
    (h₁.chart.comp (openHom U e)) h₃.chart), localComparison_naturality,
    localComparison_localPreimage, sealedRestriction_comp_apply, openHom_comp_openArrow]

/-- The glued comparison is surjective over affine étale schemes. -/
theorem etaleComparison_surjective (U : S.Etale) [IsAffine U.left] :
    Function.Surjective (etaleComparison f q U) := by
  intro s
  let ι := {O // IsSmallAffineOpen U O ∧ O ≤ ⊤}
  let F := baseChangeSheaf f q U
  let σ : (O : ι) → ToType (F.obj.obj (op O.val)) := fun O ↦
    openLeray f q U O.val (localPreimage f q U O.property.1 s)
  have hσ (O₁ O₃ : ι) (e : O₃.val ≤ O₁.val) : F.obj.map (homOfLE e).op (σ O₁) = σ O₃ := by
    rw [← openLeray_restrict_apply, unitCohomologyPullback_localPreimage f q U O₁.property.1
        O₃.property.1]
  have hcompat : TopCat.Presheaf.IsCompatible F.obj (fun O : ι ↦ O.val) σ := by
    intro O₁ O₂
    refine TopCat.Sheaf.eq_of_locally_eq' F
      (fun O : {O // IsSmallAffineOpen U O ∧ O ≤ O₁.val ⊓ O₂.val} ↦ O.val) (O₁.val ⊓ O₂.val)
      (fun O ↦ homOfLE O.property.2) (le_iSup_isSmallAffineOpen U _) _ _ fun O ↦ ?_
    rw [← ConcreteCategory.comp_apply, ← F.obj.map_comp, ← ConcreteCategory.comp_apply,
      ← F.obj.map_comp]
    have e₁ : (TopologicalSpace.Opens.infLELeft O₁.val O₂.val).op ≫ (homOfLE O.property.2).op =
        (homOfLE (O.property.2.trans inf_le_left)).op := Subsingleton.elim _ _
    have e₂ : (TopologicalSpace.Opens.infLERight O₁.val O₂.val).op ≫ (homOfLE O.property.2).op =
        (homOfLE (O.property.2.trans inf_le_right)).op := Subsingleton.elim _ _
    rw [e₁, e₂, hσ O₁ ⟨O.val, O.property.1, le_top⟩, hσ O₂ ⟨O.val, O.property.1, le_top⟩]
  obtain ⟨σ₀, hσ₀, -⟩ := TopCat.Sheaf.existsUnique_gluing' F (fun O : ι ↦ O.val) ⊤
    (fun O ↦ homOfLE O.property.2) (le_iSup_isSmallAffineOpen U ⊤) σ hcompat
  obtain ⟨w, hw⟩ := (openLeray_bijective f q U ⊤ (isAffineOpen_top _)).2 σ₀
  obtain ⟨z, hz⟩ := (unitCohomologyPullback_openArrow_bijective_top f q U).2 w
  refine ⟨z, sealedRestriction_ext (unitHigherDirectImage f q)
    (Presieve.ofArrows (fun O : ι ↦ openObj U O.val) (fun O ↦ openArrow U O.val))
    (generate_mem_smallEtaleTopology U _ (IsSmallAffineOpen U) (fun x ↦ ?_)
      (fun O hO ↦ Presieve.ofArrows.mk (⟨O, hO, le_top⟩ : ι))) ?_⟩
  · obtain ⟨O, hx, -, hO, W, hW, -, hOW⟩ := exists_isSmallAffineOpen U x ⊤ trivial ⊤ trivial
    exact ⟨O, ⟨hO, W, hW, hOW⟩, hx⟩
  · rintro _ _ ⟨O⟩
    have : IsAffine (openObj U O.val).left := O.property.1.1
    have hzO : Modules.unitCohomologyPullback (etalePullbackMap f (openArrow U O.val)) q z =
        localPreimage f q U O.property.1 s := by
      apply (openLeray_bijective f q U O.val O.property.1.1).1
      refine (congrArg _ (unitCohomologyPullback_openArrow f q U O.val z)).trans ?_
      refine (openLeray_restrict f q U _ _).trans ?_
      rw [hz]
      exact hom_apply_eq_of_eq hw (hσ₀ O) rfl rfl
    exact (sealedRestriction_etaleComparison f q U z (openArrow U O.val) O.property.1.chart).trans
      ((congrArg (localComparison f q O.property.1.chart) hzO).trans
        (localComparison_localPreimage f q U O.property.1 s))

/-- **Bijectivity** of the glued comparison over affine étale schemes. -/
theorem etaleComparison_bijective (U : S.Etale) [IsAffine U.left] :
    Function.Bijective (etaleComparison f q U) :=
  ⟨etaleComparison_injective f q U, etaleComparison_surjective f q U⟩
end

end Etale

end AlgebraicGeometry
