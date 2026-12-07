/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.Cohomology.UnitCohomologyLerayPullback
public import WeilConjectures.AlgebraicGeometry.Cohomology.UnitCohomologyFlatBaseChange
public import WeilConjectures.AlgebraicGeometry.EtaleAffineTensorSectionsEquiv
public import WeilConjectures.AlgebraicGeometry.EtaleTensorOpenSectionsNaturality
public import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-!
# Local comparison of `Hᵠ(V ×_S X, 𝒪)` with sections of `Rᵠf_* 𝒪_X` on étale schemes

Let `f : X ⟶ S` be quasi-compact and quasi-separated and `M = Rᵠf_* 𝒪_X`. For an étale
`S`-scheme `V`, write `X_V = V ×_S X`. If `V` is affine and its structure morphism factors
through an affine open `W` of `S` (an *affine chart* of `V`), then
`Hᵠ(X_V, 𝒪) ≅ Γ(V) ⊗_{Γ(W)} Hᵠ(X_W, 𝒪) ≅ Γ(V) ⊗_{Γ(W)} Γ(W, M) ≅ Γ(V, V^*M)` by flat base
change, the Leray isomorphism over `W` and the base change of sections of quasi-coherent modules.
This file constructs this *local comparison* and proves that it is compatible with étale
restriction and independent of the chart.

## Main definitions

- `AlgebraicGeometry.Etale.etalePullbackMap`: the map `X_V ⟶ X_U` induced by `V ⟶ U`.
- `AlgebraicGeometry.Etale.opensEtale`: opens of `S` as étale `S`-schemes.
- `AlgebraicGeometry.Etale.AffineChart`: an affine open of `S` through which `V` maps.
- `AlgebraicGeometry.Etale.localComparison`: the local comparison.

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

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- The map `V ×_S X ⟶ U ×_S X` induced by a morphism `g : V ⟶ U` of étale `S`-schemes. -/
def etalePullbackMap {U V : S.Etale} (g : V ⟶ U) :
    Limits.pullback V.hom f ⟶ Limits.pullback U.hom f :=
  Limits.pullback.map _ _ _ _ g.left (𝟙 X) (𝟙 S)
    (by simp) (by simp)

@[reassoc (attr := simp)]
lemma etalePullbackMap_fst {U V : S.Etale} (g : V ⟶ U) :
    etalePullbackMap f g ≫ Limits.pullback.fst U.hom f = Limits.pullback.fst V.hom f ≫ g.left :=
  Limits.pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma etalePullbackMap_snd {U V : S.Etale} (g : V ⟶ U) :
    etalePullbackMap f g ≫ Limits.pullback.snd U.hom f = Limits.pullback.snd V.hom f := by
  simp [etalePullbackMap]

lemma etalePullbackMap_comp {U V W : S.Etale} (g' : W ⟶ V) (g : V ⟶ U) :
    etalePullbackMap f (g' ≫ g) = etalePullbackMap f g' ≫ etalePullbackMap f g :=
  Limits.pullback.hom_ext (by simp; rfl) (by simp)

/-- The square `V ×_S X ⟶ U ×_S X` over `V ⟶ U` is cartesian. -/
lemma isPullback_etalePullbackMap {U V : S.Etale} (g : V ⟶ U) :
    IsPullback (etalePullbackMap f g) (Limits.pullback.fst V.hom f)
      (Limits.pullback.fst U.hom f) g.left := by
  refine IsPullback.of_right (h₁₂ := Limits.pullback.snd U.hom f) (h₂₂ := U.hom) ?_
    (etalePullbackMap_fst f g) (IsPullback.of_hasPullback U.hom f).flip
  rw [etalePullbackMap_snd, MorphismProperty.Over.w]
  exact (IsPullback.of_hasPullback V.hom f).flip

/-- The opens of `S`, as étale `S`-schemes. -/
abbrev opensEtale (S : Scheme.{u}) : S.Opens ⥤ S.Etale :=
  MorphismProperty.Comma.lift (P := @Etale) (Q := ⊤) (W := ⊤)
    S.restrictFunctor (fun U ↦ (inferInstance : Etale U.ι)) (fun _ ↦ trivial)
    (fun _ ↦ trivial)

lemma opensEtale_comp_forget (S : Scheme.{u}) :
    opensEtale S ⋙ Scheme.Etale.forget S = S.restrictFunctor :=
  rfl

/-- An **affine chart** of an étale `S`-scheme `V`: an affine open `W` of `S` with a morphism
`V ⟶ W` of étale `S`-schemes. -/
structure AffineChart (V : S.Etale) where
  /-- The affine open of `S`. -/
  W : S.Opens
  isAffineOpen : IsAffineOpen W
  /-- The morphism to `W`. -/
  hom : V ⟶ (opensEtale S).obj W

/-- Morphisms to an open of `S` are unique. -/
lemma opensEtale_hom_ext {V : S.Etale} {W : S.Opens} (a b : V ⟶ (opensEtale S).obj W) :
    a = b := by
  apply MorphismProperty.Over.Hom.ext
  rw [← cancel_mono W.ι]
  exact (MorphismProperty.Over.w a).trans (MorphismProperty.Over.w b).symm

/-- The composite of a morphism with an affine chart. -/
def AffineChart.comp {V V' : S.Etale} (g : V' ⟶ V) (c : AffineChart V) : AffineChart V' :=
  ⟨c.W, c.isAffineOpen, g ≫ c.hom⟩


attribute [local instance] Modules.enoughInjectives

/-- The additive group structure on `HOver (g ≫ Z.toSpecΓ) M n`, stated so that instance
search finds it for every scheme `Z`. -/
abbrev hOverToSpecΓAddCommGroup {Y Z : Scheme.{u}} (g : Y ⟶ Z) (M : Y.Modules) (n : ℕ) :
    AddCommGroup (Modules.HOver (R := Γ(Z, ⊤)) (g ≫ Z.toSpecΓ) M n) :=
  Modules.HOver_addCommGroup _ _ _

/-- The module structure on `HOver (g ≫ Z.toSpecΓ) M n`. -/
abbrev hOverToSpecΓModule {Y Z : Scheme.{u}} (g : Y ⟶ Z) (M : Y.Modules) (n : ℕ) :
    Module Γ(Z, ⊤) (Modules.HOver (R := Γ(Z, ⊤)) (g ≫ Z.toSpecΓ) M n) :=
  Modules.HOver_module _ _ _

attribute [local instance] hOverToSpecΓAddCommGroup hOverToSpecΓModule

/-- Sections of the pullback of `M` to an open `W` are sections of `M` over `W`, semilinearly
for `Γ(W, ⊤) ≅ Γ(S, W)`. -/
lemma tensorOpenSectionIso_hom_smul (M : S.Modules) (W : S.Opens) (c : Γ(W.toScheme, ⊤))
    (s : Γ((Modules.tensorPullback W.ι).obj M, ⊤)) :
    (Modules.tensorOpenSectionIso S M W).hom (c • s) =
      W.topIso.hom c • (Modules.tensorOpenSectionIso S M W).hom s := by
  simp only [Modules.tensorOpenSectionIso, Iso.trans_hom, Functor.mapIso_hom,
    CategoryTheory.evaluation_obj_map, ConcreteCategory.comp_apply]
  erw [Modules.Hom.app_smul, Modules.map_smul]
  congr 1
  simp only [Scheme.Opens.ι_appIso, Iso.refl_inv]
  rfl

attribute [local irreducible] Modules.tensorPullback Modules.tensorPullbackObj

variable (q : ℕ)

/-- The higher direct image `Rᵠf_* 𝒪_X`. -/
abbrev unitHigherDirectImage : S.Modules :=
  (Modules.higherDirectImage f q).obj (SheafOfModules.unit X.ringCatSheaf)

lemma isPullback_opensEtale (W : S.Opens) :
    IsPullback (Limits.pullback.snd ((opensEtale S).obj W).hom f)
      (Limits.pullback.fst ((opensEtale S).obj W).hom f) f W.ι :=
  (IsPullback.of_hasPullback _ _).flip

/-- The Leray map over an open `W` of `S`, with values in the sections of the pullback of
`M = Rᵠf_* 𝒪_X` to `W`. -/
def opensLerayMap (W : S.Opens) :
    Modules.H (X := Limits.pullback ((opensEtale S).obj W).hom f)
        (SheafOfModules.unit _) q →+
      Γ((Modules.tensorPullback ((opensEtale S).obj W).hom).obj (unitHigherDirectImage f q), ⊤) :=
  (Modules.tensorOpenSectionIso S (unitHigherDirectImage f q) W).inv.hom.comp
    (Modules.unitLerayMapOfIsPullback (isPullback_opensEtale f W) q)

lemma opensLerayMap_apply (W : S.Opens)
    (z : Modules.H (X := Limits.pullback ((opensEtale S).obj W).hom f) (SheafOfModules.unit _) q) :
    opensLerayMap f q W z = (Modules.tensorOpenSectionIso S (unitHigherDirectImage f q) W).inv
      (Modules.unitLerayMapOfIsPullback (isPullback_opensEtale f W) q z) :=
  rfl

lemma opensLerayMap_bijective [QuasiCompact f] [QuasiSeparated f] (W : S.Opens)
    (hW : IsAffineOpen W) : Function.Bijective (opensLerayMap f q W) :=
  (ConcreteCategory.bijective_of_isIso
    (Modules.tensorOpenSectionIso S (unitHigherDirectImage f q) W).inv).comp
    (Modules.unitLerayMapOfIsPullback_bijective (isPullback_opensEtale f W) q hW)

lemma opensLerayMap_smul (W : S.Opens) (a : Γ(((opensEtale S).obj W).left, ⊤))
    (z : Modules.H (X := Limits.pullback ((opensEtale S).obj W).hom f) (SheafOfModules.unit _) q) :
    opensLerayMap f q W ((Limits.pullback.fst ((opensEtale S).obj W).hom f).appTop a • z) =
      a • opensLerayMap f q W z := by
  have h1 := Modules.unitLerayMapOfIsPullback_smul (isPullback_opensEtale f W) q (W.topIso.hom a) z
  rw [Iso.hom_inv_id_apply] at h1
  rw [opensLerayMap_apply, opensLerayMap_apply]
  erw [h1]
  apply (ConcreteCategory.bijective_of_isIso
    (Modules.tensorOpenSectionIso S (unitHigherDirectImage f q) W).hom).1
  rw [Iso.inv_hom_id_apply, tensorOpenSectionIso_hom_smul, Iso.inv_hom_id_apply]

/-- The sections of `M` over opens are compatible with restriction of tensor sections. -/
lemma tensorOpenSectionIso_restriction_comm (M : S.Modules) {W W' : S.Opens} (e : W' ≤ W) :
    ((opensEtale S).op ⋙ M.etaleTensorSectionsPresheaf).map (homOfLE e).op ≫
        (Modules.tensorOpenSectionIso S M W').hom =
      (Modules.tensorOpenSectionIso S M W).hom ≫
        (M.presheafModuleCat ⋙ forget₂ (ModuleCat Γ(S, ⊤)) AddCommGrpCat).map (homOfLE e).op := by
  have hk := Modules.etaleTensorOpenSectionIso_component_core S (opensEtale S)
    (opensEtale_comp_forget S) M (homOfLE e).op
  simp only [eqToIso_refl, Iso.refl_hom, Category.id_comp] at hk
  erw [Category.id_comp] at hk
  exact hk

lemma etaleTensorSectionsPresheaf_map' (M : S.Modules) {U V : S.Etale} (g : V ⟶ U) :
    M.etaleTensorSectionsPresheaf.map g.op = Modules.etaleTensorSectionsRestriction M g :=
  rfl

lemma presheafModuleCat_forget₂_map_apply (M : S.Modules) {W W' : S.Opens} (e : W' ≤ W)
    (x : Γ(M, W)) :
    (M.presheafModuleCat ⋙ forget₂ (ModuleCat Γ(S, ⊤)) AddCommGrpCat).map (homOfLE e).op x =
      M.presheaf.map (homOfLE e).op x :=
  rfl

lemma tensorOpenSectionIso_restriction_comm' (M : S.Modules) {W W' : S.Opens} (e : W' ≤ W) :
    Modules.etaleTensorSectionsRestriction M ((opensEtale S).map (homOfLE e)) ≫
        (Modules.tensorOpenSectionIso S M W').hom =
      (Modules.tensorOpenSectionIso S M W).hom ≫
        (M.presheafModuleCat ⋙ forget₂ (ModuleCat Γ(S, ⊤)) AddCommGrpCat).map (homOfLE e).op := by
  have hk := tensorOpenSectionIso_restriction_comm M e
  rw [Functor.comp_map, Functor.op_map, Quiver.Hom.unop_op, etaleTensorSectionsPresheaf_map']
    at hk
  exact hk

/-- The sections of `M` over opens are compatible with restriction of tensor sections. -/
lemma tensorOpenSectionIso_hom_restriction (M : S.Modules) {W W' : S.Opens} (e : W' ≤ W)
    (s : Γ((Modules.tensorPullback ((opensEtale S).obj W).hom).obj M, ⊤)) :
    (Modules.tensorOpenSectionIso S M W').hom
        (Modules.etaleTensorSectionsRestriction M ((opensEtale S).map (homOfLE e)) s) =
      M.presheaf.map (homOfLE e).op ((Modules.tensorOpenSectionIso S M W).hom s) := by
  exact (ConcreteCategory.congr_hom (tensorOpenSectionIso_restriction_comm' M e) s).trans
    (presheafModuleCat_forget₂_map_apply M e _)

lemma opensLerayMap_restrict {W W' : S.Opens} (e : W' ≤ W)
    (z : Modules.H (X := Limits.pullback ((opensEtale S).obj W).hom f) (SheafOfModules.unit _) q) :
    opensLerayMap f q W' (Modules.unitCohomologyPullback
        (etalePullbackMap f ((opensEtale S).map (homOfLE e))) q z) =
      Modules.etaleTensorSectionsRestriction (unitHigherDirectImage f q)
        ((opensEtale S).map (homOfLE e)) (opensLerayMap f q W z) := by
  apply (ConcreteCategory.bijective_of_isIso
    (Modules.tensorOpenSectionIso S (unitHigherDirectImage f q) W').hom).1
  rw [opensLerayMap_apply, Iso.inv_hom_id_apply, tensorOpenSectionIso_hom_restriction,
    opensLerayMap_apply, Iso.inv_hom_id_apply]
  exact Modules.unitLerayMapOfIsPullback_restrict _ _ e _ (etalePullbackMap_snd f _) q z

/-- The Leray map over an open `W` of `S`, as a `Γ(W, 𝒪)`-linear map. -/
def opensLerayLinearMap (W : S.Opens) :
    Modules.HOver (X := Limits.pullback W.ι f) (R := Γ(W.toScheme, ⊤))
        (Limits.pullback.fst W.ι f ≫ W.toScheme.toSpecΓ) (SheafOfModules.unit _) q
      →ₗ[Γ(W.toScheme, ⊤)]
      Γ((Modules.tensorPullback W.ι).obj (unitHigherDirectImage f q), ⊤) where
  toFun := opensLerayMap f q W
  map_add' := map_add _
  map_smul' a z := by
    rw [Modules.HOver_toSpecΓ_smul_eq]
    exact opensLerayMap_smul f q W a z

/-- The Leray isomorphism over an affine open `W` of `S`, as a `Γ(W, 𝒪)`-linear equivalence. -/
def opensLerayLinearEquiv [QuasiCompact f] [QuasiSeparated f] (W : S.Opens)
    (hW : IsAffineOpen W) :
    Modules.HOver (X := Limits.pullback W.ι f) (R := Γ(W.toScheme, ⊤))
        (Limits.pullback.fst W.ι f ≫ W.toScheme.toSpecΓ) (SheafOfModules.unit _) q
      ≃ₗ[Γ(W.toScheme, ⊤)]
      Γ((Modules.tensorPullback W.ι).obj (unitHigherDirectImage f q), ⊤) :=
  LinearEquiv.ofBijective (opensLerayLinearMap f q W) (opensLerayMap_bijective f q W hW)

lemma opensLerayLinearEquiv_apply [QuasiCompact f] [QuasiSeparated f] (W : S.Opens)
    (hW : IsAffineOpen W) (z : Modules.H (X := Limits.pullback W.ι f) (SheafOfModules.unit _) q) :
    opensLerayLinearEquiv f q W hW z = opensLerayMap f q W z :=
  rfl

/-- Assemble `H ≃ B ⊗_A P ≃ B ⊗_A Q₀ ≃ Q₀ ⊗_A B ≃ Q`. -/
def tensorTransport {A B P Q₀ H Q : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup P] [Module A P] [AddCommGroup Q₀] [Module A Q₀] [AddCommGroup H]
    [AddCommGroup Q] (eP : B ⊗[A] P ≃+ H) (ℓ : P ≃ₗ[A] Q₀) (eQ : Q₀ ⊗[A] B ≃+ Q) : H ≃+ Q :=
  ((eP.symm.trans (TensorProduct.congr (LinearEquiv.refl A B) ℓ).toAddEquiv).trans
    (TensorProduct.comm A B Q₀).toAddEquiv).trans eQ

lemma tensorTransport_tmul {A B P Q₀ H Q : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup P] [Module A P] [AddCommGroup Q₀] [Module A Q₀] [AddCommGroup H]
    [AddCommGroup Q] (eP : B ⊗[A] P ≃+ H) (ℓ : P ≃ₗ[A] Q₀) (eQ : Q₀ ⊗[A] B ≃+ Q) (b : B)
    (x : P) : tensorTransport eP ℓ eQ (eP (b ⊗ₜ x)) = eQ (ℓ x ⊗ₜ b) := by
  simp [tensorTransport]

variable [QuasiCompact f] [QuasiSeparated f]

/-- Flat base change along an affine chart. -/
lemma exists_chart_flatBaseChange {V : S.Etale} [IsAffine V.left] (c : AffineChart V) :
    letI : Algebra Γ(c.W.toScheme, ⊤) Γ(V.left, ⊤) := c.hom.left.appTop.hom.toAlgebra
    ∃ e : TensorProduct Γ(c.W.toScheme, ⊤) Γ(V.left, ⊤)
        (Modules.HOver (X := Limits.pullback c.W.ι f) (R := Γ(c.W.toScheme, ⊤))
          (Limits.pullback.fst c.W.ι f ≫ c.W.toScheme.toSpecΓ) (SheafOfModules.unit _) q) ≃+
        Modules.H (X := Limits.pullback V.hom f) (SheafOfModules.unit _) q,
      ∀ (b : Γ(V.left, ⊤)) (x : Modules.H (X := Limits.pullback c.W.ι f)
          (SheafOfModules.unit _) q),
        e (b ⊗ₜ x) = (Limits.pullback.fst V.hom f).appTop b •
          Modules.unitCohomologyPullback (etalePullbackMap f c.hom) q x := by
  have : IsAffine ((opensEtale S).obj c.W).left := c.isAffineOpen
  exact Modules.exists_unitCohomology_flatBaseChange c.hom.left _
    (isPullback_etalePullbackMap f c.hom) q

variable [(unitHigherDirectImage f q).IsQuasicoherent]

omit [QuasiCompact f] [QuasiSeparated f] in
/-- Base change of sections along an affine chart. -/
lemma exists_chart_tensorSections {V : S.Etale} [IsAffine V.left] (c : AffineChart V) :
    letI : Algebra Γ(c.W.toScheme, ⊤) Γ(V.left, ⊤) := c.hom.left.appTop.hom.toAlgebra
    ∃ e : (Γ((Modules.tensorPullback c.W.ι).obj (unitHigherDirectImage f q), ⊤)
        ⊗[Γ(c.W.toScheme, ⊤)] Γ(V.left, ⊤)) ≃+
        Γ((Modules.tensorPullback V.hom).obj (unitHigherDirectImage f q), ⊤),
      ∀ m (b : Γ(V.left, ⊤)), e (m ⊗ₜ b) =
        b • Modules.etaleTensorSectionsRestriction (unitHigherDirectImage f q) c.hom m := by
  have hW : IsAffine ((opensEtale S).obj c.W).left := c.isAffineOpen
  exact Scheme.exists_etaleAffineTensorSectionsEquiv S _ _ V c.hom hW inferInstance

/-- The **local comparison** `Hᵠ(V ×_S X, 𝒪) ≅ Γ(V, V^*Rᵠf_* 𝒪_X)` along an affine chart. -/
def localComparison {V : S.Etale} [IsAffine V.left] (c : AffineChart V) :
    Modules.H (X := Limits.pullback V.hom f) (SheafOfModules.unit _) q ≃+
      Γ((Modules.tensorPullback V.hom).obj (unitHigherDirectImage f q), ⊤) :=
  letI : Algebra Γ(c.W.toScheme, ⊤) Γ(V.left, ⊤) := c.hom.left.appTop.hom.toAlgebra
  tensorTransport (Classical.choose (exists_chart_flatBaseChange f q c))
    (opensLerayLinearEquiv f q c.W c.isAffineOpen)
    (Classical.choose (exists_chart_tensorSections f q c))

/-- The local comparison on generators. -/
lemma localComparison_smul_pullback {V : S.Etale} [IsAffine V.left] (c : AffineChart V)
    (b : Γ(V.left, ⊤)) (x : Modules.H (X := Limits.pullback c.W.ι f) (SheafOfModules.unit _) q) :
    localComparison f q c ((Limits.pullback.fst V.hom f).appTop b •
        Modules.unitCohomologyPullback (etalePullbackMap f c.hom) q x) =
      b • Modules.etaleTensorSectionsRestriction (unitHigherDirectImage f q) c.hom
        (opensLerayMap f q c.W x) := by
  let : Algebra Γ(c.W.toScheme, ⊤) Γ(V.left, ⊤) := c.hom.left.appTop.hom.toAlgebra
  rw [← (Classical.choose_spec (exists_chart_flatBaseChange f q c)) b x, localComparison,
    tensorTransport_tmul, opensLerayLinearEquiv_apply]
  exact (Classical.choose_spec (exists_chart_tensorSections f q c)) _ b

omit [(unitHigherDirectImage f q).IsQuasicoherent] in
/-- `Hᵠ(V ×_S X, 𝒪)` is additively generated by the classes `b • t^* x` for an affine chart. -/
lemma chart_induction {V : S.Etale} [IsAffine V.left] (c : AffineChart V)
    {p : Modules.H (X := Limits.pullback V.hom f) (SheafOfModules.unit _) q → Prop}
    (hadd : ∀ x y, p x → p y → p (x + y))
    (hgen : ∀ (b : Γ(V.left, ⊤))
      (x : Modules.H (X := Limits.pullback c.W.ι f) (SheafOfModules.unit _) q),
      p ((Limits.pullback.fst V.hom f).appTop b •
        Modules.unitCohomologyPullback (etalePullbackMap f c.hom) q x))
    (z : Modules.H (X := Limits.pullback V.hom f) (SheafOfModules.unit _) q) : p z := by
  let : Algebra Γ(c.W.toScheme, ⊤) Γ(V.left, ⊤) := c.hom.left.appTop.hom.toAlgebra
  obtain ⟨e, he⟩ := exists_chart_flatBaseChange f q c
  rw [← e.apply_symm_apply z]
  induction e.symm z using TensorProduct.inductionOn with
  | tmul b x => rw [he]; exact hgen b x
  | add x y hx hy => rw [map_add]; exact hadd _ _ hx hy


end

end Etale

end AlgebraicGeometry
