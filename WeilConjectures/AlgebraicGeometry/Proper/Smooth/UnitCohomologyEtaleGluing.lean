/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.Proper.Smooth.UnitCohomologyEtaleLocal
public import WeilConjectures.AlgebraicGeometry.EtaleTensorSectionsSheaf

/-!
# Gluing the local comparisons of `Hᵠ(V ×_S X, 𝒪)` with `Γ(V, V^*Rᵠf_* 𝒪_X)`

The local comparisons of `UnitCohomologyEtaleLocal` along affine charts are compatible with
étale restriction and independent of the chart. Since `V ↦ Γ(V, V^*M)` is an étale sheaf, they
glue to a comparison map for every étale `S`-scheme `V`, natural in `V`; it is bijective when
`V` is affine, by the Leray isomorphism for the base change `V ×_S X ⟶ V`.

## Main definitions

- `AlgebraicGeometry.Etale.sealedRestriction`: the restriction maps of tensor sections, sealed
  against kernel unfolding.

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

theorem exists_eq_sealedValue {α : Sort*} (a : α) : ∃ b : α, b = a :=
  ⟨a, rfl⟩

/-- A value equal to `a` which is opaque to kernel reduction. -/
def sealedValue {α : Sort*} (a : α) : α :=
  Classical.choose (exists_eq_sealedValue a)

theorem sealedValue_eq {α : Sort*} (a : α) : sealedValue a = a :=
  Classical.choose_spec (exists_eq_sealedValue a)

variable {S : Scheme.{u}}

/-- Elementwise form of the semilinearity of a map of global sections. -/
lemma hom_smul_of_comm {A B : Scheme.{u}} (G : A.Modules) (H : B.Modules)
    (r : Γ(G, ⊤) ⟶ Γ(H, ⊤)) (a : Γ(A, ⊤)) (b : Γ(B, ⊤))
    (hr : (G.smul a).asHom ≫ r = r ≫ (H.smul b).asHom) (m : Γ(G, ⊤)) : r (a • m) = b • r m :=
  congrArg (fun φ ↦ φ.hom m) hr

/-- The restriction of tensor sections along a morphism of étale `S`-schemes, sealed against
kernel unfolding. -/
def sealedRestriction (M : S.Modules) {U V : S.Etale} (g : V ⟶ U) :
    Γ((Modules.tensorPullback U.hom).obj M, ⊤) ⟶ Γ((Modules.tensorPullback V.hom).obj M, ⊤) :=
  sealedValue (Modules.etaleTensorSectionsRestriction M g)

lemma sealedRestriction_eq (M : S.Modules) {U V : S.Etale} (g : V ⟶ U) :
    sealedRestriction M g = Modules.etaleTensorSectionsRestriction M g :=
  sealedValue_eq _

lemma sealedRestriction_comp_apply (M : S.Modules) {U V W : S.Etale} (h : W ⟶ V) (g : V ⟶ U)
    (s : Γ((Modules.tensorPullback U.hom).obj M, ⊤)) :
    sealedRestriction M h (sealedRestriction M g s) = sealedRestriction M (h ≫ g) s := by
  rw [← ConcreteCategory.comp_apply, sealedRestriction_eq, sealedRestriction_eq,
    sealedRestriction_eq, ← Modules.etaleTensorSectionsRestriction_comp]

lemma sealedRestriction_smul_apply (M : S.Modules) {U V : S.Etale} (g : V ⟶ U)
    (a : Γ(U.left, ⊤)) (s : Γ((Modules.tensorPullback U.hom).obj M, ⊤)) :
    sealedRestriction M g (a • s) = g.left.appTop a • sealedRestriction M g s := by
  have h := Modules.etaleTensorSectionsRestriction_smul M g a
  rw [← sealedRestriction_eq] at h
  exact hom_smul_of_comm _ _ _ _ _ h s


/-! ### Small affine opens and the sheaf property -/

/-- The open subscheme `O` of an étale `S`-scheme `Z`, as an étale `S`-scheme. -/
abbrev openObj (Z : S.Etale) (O : Z.left.Opens) : S.Etale :=
  Scheme.Etale.mk (O.ι ≫ Z.hom)

/-- The inclusion of an open subscheme of an étale `S`-scheme. -/
def openArrow (Z : S.Etale) (O : Z.left.Opens) : openObj Z O ⟶ Z :=
  MorphismProperty.Over.homMk O.ι

@[simp]
lemma openArrow_left (Z : S.Etale) (O : Z.left.Opens) : (openArrow Z O).left = O.ι :=
  rfl

instance (Z : S.Etale) (O : Z.left.affineOpens) : IsAffine (openObj Z O.1).left :=
  O.2

/-- An open `O` of `Z` is *small affine* if it is affine and maps into an affine open of `S`. -/
def IsSmallAffineOpen (Z : S.Etale) (O : Z.left.Opens) : Prop :=
  IsAffineOpen O ∧ ∃ W : S.Opens, IsAffineOpen W ∧ O ≤ Z.hom ⁻¹ᵁ W

/-- The affine chart of an open subscheme mapping into an affine open of `S`. -/
def openChart (Z : S.Etale) (O : Z.left.Opens) (W : S.Opens) (hW : IsAffineOpen W)
    (h : O ≤ Z.hom ⁻¹ᵁ W) : AffineChart (openObj Z O) where
  W := W
  isAffineOpen := hW
  hom := MorphismProperty.Over.homMk
    (IsOpenImmersion.lift W.ι (O.ι ≫ Z.hom) (by
      rintro _ ⟨x, rfl⟩
      exact ⟨⟨_, h x.2⟩, rfl⟩))
    (IsOpenImmersion.lift_fac _ _ _)

/-- Every point of `Z` has small affine open neighbourhoods inside any given open neighbourhood,
mapping into any given open neighbourhood of its image in `S`. -/
lemma exists_isSmallAffineOpen (Z : S.Etale) (z : Z.left) (N : Z.left.Opens) (hz : z ∈ N)
    (W₀ : S.Opens) (hW₀ : Z.hom z ∈ W₀) :
    ∃ O : Z.left.Opens, z ∈ O ∧ O ≤ N ∧ IsAffineOpen O ∧
      ∃ W : S.Opens, IsAffineOpen W ∧ W ≤ W₀ ∧ O ≤ Z.hom ⁻¹ᵁ W := by
  obtain ⟨W, hW, hzW, hWW₀⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp S.isBasis_affineOpens hW₀
  obtain ⟨O, hO, hzO, hON⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp
    Z.left.isBasis_affineOpens (show z ∈ N ⊓ Z.hom ⁻¹ᵁ W from ⟨hz, hzW⟩)
  exact ⟨O, hzO, hON.trans inf_le_left, hO, W, hW, hWW₀, hON.trans inf_le_right⟩

/-- A presieve containing the inclusions of a family of opens covering `Z` generates a covering
sieve of the étale topology. -/
lemma generate_mem_smallEtaleTopology (Z : S.Etale) (R : Presieve Z)
    (P : Z.left.Opens → Prop) (hP : ∀ z : Z.left, ∃ O, P O ∧ z ∈ O)
    (hR : ∀ O, P O → R (openArrow Z O)) : Sieve.generate R ∈ S.smallEtaleTopology Z := by
  refine S.smallEtaleTopology.superset_covering ?_
    ((ofArrows_mem_smallEtaleTopology_iff (fun O : {O // P O} ↦ openArrow Z O.1)).mpr ?_)
  · rintro V g ⟨W, k, g', ⟨O⟩, rfl⟩
    exact ⟨_, k, _, hR O.1 O.2, rfl⟩
  · ext z
    obtain ⟨O, hO, hz⟩ := hP z
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    exact ⟨⟨O, hO⟩, ⟨z, hz⟩, rfl⟩

lemma comp_forget_map_apply {C : Type*} [Category C] (P : C ⥤ AddCommGrpCat.{u}) {A B : C}
    (g : A ⟶ B) (s : P.obj A) : (P ⋙ forget AddCommGrpCat.{u}).map g s = P.map g s :=
  rfl

variable (M : S.Modules) [M.IsQuasicoherent]

lemma etaleTensorSections_isSheaf :
    Presieve.IsSheaf S.smallEtaleTopology
      ((Modules.etaleTensorSectionsSheaf M).obj ⋙ forget AddCommGrpCat.{u}) :=
  (isSheaf_iff_isSheaf_of_type _ _).mp
    ((sheafCompose S.smallEtaleTopology (forget AddCommGrpCat.{u})).obj
      (Modules.etaleTensorSectionsSheaf M)).property

lemma etaleTensorSections_map_apply {U V : S.Etale} (g : V ⟶ U)
    (s : Γ((Modules.tensorPullback U.hom).obj M, ⊤)) :
    ((Modules.etaleTensorSectionsSheaf M).obj ⋙ forget AddCommGrpCat.{u}).map g.op s =
      sealedRestriction M g s := by
  rw [comp_forget_map_apply, sealedRestriction_eq]
  exact congrArg (fun φ ↦ φ s) (etaleTensorSectionsPresheaf_map' M g)

/-- Sections of `V ↦ Γ(V, V^*M)` agreeing on a covering presieve are equal. -/
lemma sealedRestriction_ext {Z : S.Etale} (R : Presieve Z)
    (hR : Sieve.generate R ∈ S.smallEtaleTopology Z)
    {s t : Γ((Modules.tensorPullback Z.hom).obj M, ⊤)}
    (h : ∀ ⦃V : S.Etale⦄ (g : V ⟶ Z), R g → sealedRestriction M g s = sealedRestriction M g t) :
    s = t := by
  have hs := (Presieve.isSheafFor_iff_generate R).mpr (etaleTensorSections_isSheaf M _ hR)
  refine hs.isSeparatedFor.ext fun V g hg ↦ ?_
  rw [etaleTensorSections_map_apply, etaleTensorSections_map_apply]
  exact h g hg
variable {X : Scheme.{u}} (f : X ⟶ S) (q : ℕ)

/-- Pullback along `V' ×_S X ⟶ V ×_S X` is semilinear over `Γ(V, 𝒪) ⟶ Γ(V', 𝒪)`. -/
lemma unitCohomologyPullback_etalePullbackMap_smul {V V' : S.Etale} (g : V' ⟶ V)
    (b : Γ(V.left, ⊤)) (z : Modules.H (X := Limits.pullback V.hom f) (SheafOfModules.unit _) q) :
    Modules.unitCohomologyPullback (etalePullbackMap f g) q
        ((Limits.pullback.fst V.hom f).appTop b • z) =
      (Limits.pullback.fst V'.hom f).appTop (g.left.appTop b) •
        Modules.unitCohomologyPullback (etalePullbackMap f g) q z := by
  have h := ConcreteCategory.congr_hom (congrArg Scheme.Hom.appTop (etalePullbackMap_fst f g)) b
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply] at h
  rw [Modules.unitCohomologyPullback_smul, h]
  rfl

lemma unitCohomologyPullback_etalePullbackMap_comp {U V W : S.Etale} (g' : W ⟶ V) (g : V ⟶ U)
    (z : Modules.H (X := Limits.pullback U.hom f) (SheafOfModules.unit _) q) :
    Modules.unitCohomologyPullback (etalePullbackMap f g') q
        (Modules.unitCohomologyPullback (etalePullbackMap f g) q z) =
      Modules.unitCohomologyPullback (etalePullbackMap f (g' ≫ g)) q z := by
  rw [etalePullbackMap_comp, Modules.unitCohomologyPullback_comp]

/-- Affine charts with the same open coincide. -/
lemma AffineChart.ext_W {V : S.Etale} {c₁ c₂ : AffineChart V} (h : c₁.W = c₂.W) : c₁ = c₂ := by
  obtain ⟨W₁, h₁, t₁⟩ := c₁
  obtain ⟨W₂, h₂, t₂⟩ := c₂
  obtain rfl : W₁ = W₂ := h
  obtain rfl : t₁ = t₂ := opensEtale_hom_ext t₁ t₂
  rfl

/-- The Leray map over opens of `S` commutes with sealed restriction. -/
lemma opensLerayMap_restrict_sealed {W W' : S.Opens} (e : W' ≤ W)
    (z : Modules.H (X := Limits.pullback ((opensEtale S).obj W).hom f) (SheafOfModules.unit _) q) :
    opensLerayMap f q W' (Modules.unitCohomologyPullback
        (etalePullbackMap f ((opensEtale S).map (homOfLE e))) q z) =
      sealedRestriction (unitHigherDirectImage f q) ((opensEtale S).map (homOfLE e))
        (opensLerayMap f q W z) := by
  rw [sealedRestriction_eq]
  exact opensLerayMap_restrict f q e z

variable [QuasiCompact f] [QuasiSeparated f] [(unitHigherDirectImage f q).IsQuasicoherent]

/-- The local comparison on generators, with sealed restriction. -/
lemma localComparison_smul_pullback_sealed {V : S.Etale} [IsAffine V.left] (c : AffineChart V)
    (b : Γ(V.left, ⊤)) (x : Modules.H (X := Limits.pullback c.W.ι f) (SheafOfModules.unit _) q) :
    localComparison f q c ((Limits.pullback.fst V.hom f).appTop b •
        Modules.unitCohomologyPullback (etalePullbackMap f c.hom) q x) =
      b • sealedRestriction (unitHigherDirectImage f q) c.hom (opensLerayMap f q c.W x) := by
  rw [sealedRestriction_eq]
  exact localComparison_smul_pullback f q c b x

/-- The local comparison is compatible with restriction along morphisms of affine étale
schemes. -/
lemma localComparison_naturality {V V' : S.Etale} [IsAffine V.left] [IsAffine V'.left]
    (g : V' ⟶ V) (c : AffineChart V)
    (z : Modules.H (X := Limits.pullback V.hom f) (SheafOfModules.unit _) q) :
    localComparison f q (c.comp g) (Modules.unitCohomologyPullback (etalePullbackMap f g) q z) =
      sealedRestriction (unitHigherDirectImage f q) g (localComparison f q c z) := by
  induction z using chart_induction f q c with
  | hadd x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | hgen b x =>
    rw [unitCohomologyPullback_etalePullbackMap_smul, unitCohomologyPullback_etalePullbackMap_comp,
      localComparison_smul_pullback_sealed f q c b x, sealedRestriction_smul_apply,
      sealedRestriction_comp_apply]
    exact localComparison_smul_pullback_sealed f q (c.comp g) (g.left.appTop b) x

/-- The local comparison does not change when the chart is shrunk to a smaller affine open. -/
lemma localComparison_shrink {V : S.Etale} [IsAffine V.left] (c c' : AffineChart V)
    (e : c'.W ≤ c.W) : localComparison f q c' = localComparison f q c := by
  have hc : c = ⟨c.W, c.isAffineOpen, c'.hom ≫ (opensEtale S).map (homOfLE e)⟩ :=
    AffineChart.ext_W rfl
  rw [hc]
  ext z
  induction z using chart_induction f q ⟨c.W, c.isAffineOpen,
    c'.hom ≫ (opensEtale S).map (homOfLE e)⟩ with
  | hadd x y hx hy => rw [map_add, map_add, hx, hy]
  | hgen b x =>
    calc localComparison f q c' ((Limits.pullback.fst V.hom f).appTop b •
          Modules.unitCohomologyPullback
            (etalePullbackMap f (c'.hom ≫ (opensEtale S).map (homOfLE e))) q x)
        = localComparison f q c' ((Limits.pullback.fst V.hom f).appTop b •
          Modules.unitCohomologyPullback (etalePullbackMap f c'.hom) q
            (Modules.unitCohomologyPullback
              (etalePullbackMap f ((opensEtale S).map (homOfLE e))) q x)) := by
          rw [unitCohomologyPullback_etalePullbackMap_comp]
      _ = b • sealedRestriction (unitHigherDirectImage f q) c'.hom
            (opensLerayMap f q c'.W (Modules.unitCohomologyPullback
              (etalePullbackMap f ((opensEtale S).map (homOfLE e))) q x)) :=
          localComparison_smul_pullback_sealed f q c' b _
      _ = b • sealedRestriction (unitHigherDirectImage f q) c'.hom
            (sealedRestriction (unitHigherDirectImage f q) ((opensEtale S).map (homOfLE e))
              (opensLerayMap f q c.W x)) := by
          rw [opensLerayMap_restrict_sealed]
      _ = b • sealedRestriction (unitHigherDirectImage f q)
            (c'.hom ≫ (opensEtale S).map (homOfLE e)) (opensLerayMap f q c.W x) := by
          rw [sealedRestriction_comp_apply]
      _ = _ := (localComparison_smul_pullback_sealed f q
          ⟨c.W, c.isAffineOpen, c'.hom ≫ (opensEtale S).map (homOfLE e)⟩ b x).symm

/-- The structure morphism of an étale `S`-scheme with an affine chart lands in the chart. -/
lemma AffineChart.hom_mem {V : S.Etale} (c : AffineChart V) (v : V.left) : V.hom v ∈ c.W := by
  rw [← MorphismProperty.Over.w c.hom, Scheme.Hom.comp_apply]
  exact (c.hom.left v).2

/-- **Independence of the chart.** -/
lemma localComparison_indep {V : S.Etale} [IsAffine V.left] (c₁ c₂ : AffineChart V) :
    localComparison f q c₁ = localComparison f q c₂ := by
  ext z
  let P : V.left.Opens → Prop := fun O ↦ IsAffineOpen O ∧
    ∃ W : S.Opens, IsAffineOpen W ∧ W ≤ c₁.W ⊓ c₂.W ∧ O ≤ V.hom ⁻¹ᵁ W
  refine sealedRestriction_ext (unitHigherDirectImage f q)
    (Presieve.ofArrows (fun O : {O // P O} ↦ openObj V O.1) (fun O ↦ openArrow V O.1))
    (generate_mem_smallEtaleTopology V _ P (fun v ↦ ?_)
      (fun O hO ↦ Presieve.ofArrows.mk (⟨O, hO⟩ : {O // P O}))) ?_
  · obtain ⟨O, hv, -, hO, W, hW, hWle, hOW⟩ := exists_isSmallAffineOpen V v ⊤ trivial
      (c₁.W ⊓ c₂.W) ⟨c₁.hom_mem v, c₂.hom_mem v⟩
    exact ⟨O, ⟨hO, W, hW, hWle, hOW⟩, hv⟩
  · rintro _ _ ⟨⟨O, hO, W, hW, hWle, hOW⟩⟩
    have : IsAffine (openObj V O).left := hO
    refine ((localComparison_naturality f q (openArrow V O) c₁ z).symm.trans ?_).trans
      (localComparison_naturality f q (openArrow V O) c₂ z)
    refine (DFunLike.congr_fun (localComparison_shrink f q (c₁.comp (openArrow V O))
      (openChart V O W hW hOW) (hWle.trans inf_le_left)) _).symm.trans ?_
    exact DFunLike.congr_fun (localComparison_shrink f q (c₂.comp (openArrow V O))
      (openChart V O W hW hOW) (hWle.trans inf_le_right)) _

end

end Etale

end AlgebraicGeometry
