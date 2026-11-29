/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothTensorCompositionEquation
public import WeilConjectures.EtaleCohomology.Purity.Smooth.CanonicalPurityBaseChange
public import WeilConjectures.EtaleCohomology.Purity.Smooth.Trace
public import WeilConjectures.EtaleCohomology.Purity.Smooth.TraceDiagonal.Basic
public import WeilConjectures.EtaleCohomology.Purity.Smooth.TwistShiftObjIsoAdd

/-!
# Compatibility of the canonical purity map with composition

For `f : X ⟶ Y` and `g : Y ⟶ Z` smooth separated of pure relative dimensions `d` and `e`, the
canonical purity map of `f ≫ g` (`AlgebraicGeometry.Etale.canonicalSmoothPurityMap`) is the
composite

`L(f ≫ g)^* K(d + e)[2d + 2e] ≅ Lf^*(Lg^* K(e)[2e])(d)[2d] ⟶ Lf^*(Rg^! K)(d)[2d] ⟶ Rf^! Rg^! K`
`  ≅ R(f ≫ g)^! K`

of `Lf^*(γ_g(K))(d)[2d]` and `γ_f(Rg^! K)`, the sources being identified by
`AlgebraicGeometry.Etale.twistShiftCompIso` and the targets by the composition isomorphism of the
exceptional inverse images conjugate to the composition isomorphism of `R_!`
(`AlgebraicGeometry.Etale.rightDerivedLowerShriekCompIso`), for finite coefficients.

## Main statements

- `AlgebraicGeometry.Etale.dualizingComplexTwistShiftIso_comp`: the canonical orientations are
  compatible with composition.
- `AlgebraicGeometry.Etale.canonicalSmoothPurityMap_comp`: the canonical purity maps are
  compatible with composition.

## Implementation details

Writing `γ_h(K) = θ_{h,K} ∘ (Lh^* K ⊗ θ_h⁻¹)` through the twist reassociation and the symmetry,
`AlgebraicGeometry.Etale.canonicalSmoothPurityMap_comp` follows from the compatibility of the
orientations with composition, from the composition law of the canonical tensor maps
`θ_{h,K} : ω_h ⊗ᴸ Lh^* K ⟶ Rh^! K`
(`AlgebraicGeometry.ProEtale.dualizingComplexTensorMap_comp_rightDerivedLowerShriekCompIso`), and
from the coherence of the twist reassociation with the additivity of the twists
(`AlgebraicGeometry.Etale.twistShiftTwistShiftIso_hom_comp_twistShiftObjIso_hom`).

The compatibility of the orientations, `AlgebraicGeometry.Etale.dualizingComplexTwistShiftIso_comp`,
is still open: it should be proved by comparing both orientations on étale charts adapted to `f`
and `g`, where they are iterated integrations along affine lines.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Functor

-- The braiding of the derived categories of étale sheaves.
attribute [local instance high] SymmetricCategory.toBraidedCategory
attribute [local instance] DerivedCategory.braidedCategory'

namespace CategoryTheory.Adjunction

/-- The isomorphism `Rg ⋙ Rf ≅ Rh` of right adjoints conjugate to `e : Lh ≅ Lf ⋙ Lg` is the
inverse of the isomorphism `Rh ≅ Rg ⋙ Rf` induced by `e`. -/
private lemma conjugateIsoEquiv_comp_hom_eq_rightAdjointUniq_inv {C D E : Type*} [Category* C]
    [Category* D] [Category* E] {Lf : C ⥤ D} {Rf : D ⥤ C} (adjf : Lf ⊣ Rf) {Lg : D ⥤ E}
    {Rg : E ⥤ D} (adjg : Lg ⊣ Rg) {Lh : C ⥤ E} {Rh : E ⥤ C} (adjh : Lh ⊣ Rh)
    (e : Lh ≅ Lf ⋙ Lg) :
    (conjugateIsoEquiv (adjf.comp adjg) adjh e).hom =
      (rightAdjointUniq (adjh.ofNatIsoLeft e) (adjf.comp adjg)).inv := by
  ext K
  apply ext_of_comp_counit (adj := adjh)
  have h := rightAdjointUniq_ofNatIsoLeft_comp_counit adjf adjg adjh e K
  rw [conjugateIsoEquiv_apply_hom, conjugateEquiv_counit, Adjunction.comp_counit_app]
  rw [← cancel_epi (Lh.map ((rightAdjointUniq (adjh.ofNatIsoLeft e) (adjf.comp adjg)).hom.app K)),
    ← Lh.map_comp_assoc, ← NatTrans.comp_app, Iso.hom_inv_id, NatTrans.id_app, Lh.map_id,
    Category.id_comp]
  rw [← cancel_epi (e.inv.app _), ← h]
  erw [e.hom.naturality_assoc]
  simp

end CategoryTheory.Adjunction

namespace AlgebraicGeometry.Etale

section Generic

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]

/-- The composite `T V ⟶ V ⊗ U ⟶ V ⊗ ω ⟶ ω ⊗ V` is natural in `V`. -/
private lemma twistTensor_naturality {T : C ⥤ C} {U ω : C} (r : ∀ V, T.obj V ⟶ V ⊗ U)
    (hr : ∀ {V V'} (v : V ⟶ V'), T.map v ≫ r V' = r V ≫ v ▷ U) (ξ : U ⟶ ω)
    {V V' : C} (v : V ⟶ V') :
    T.map v ≫ r V' ≫ V' ◁ ξ ≫ (β_ V' ω).hom = (r V ≫ V ◁ ξ ≫ (β_ V ω).hom) ≫ ω ◁ v := by
  rw [reassoc_of% (hr v), ← whisker_exchange_assoc, BraidedCategory.braiding_naturality_left]
  simp only [Category.assoc]

/-- Postcomposing `T ⟶ V ⊗ U ⟶ V ⊗ ω ⟶ ω ⊗ V` with `ψ ▷ V` replaces `ξ` by `ξ ≫ ψ`. -/
private lemma twistTensor_comp {U ω ω' : C} {V T : C} (r : T ⟶ V ⊗ U) (ξ : U ⟶ ω) (ψ : ω ⟶ ω') :
    (r ≫ V ◁ ξ ≫ (β_ V ω).hom) ≫ ψ ▷ V = r ≫ V ◁ (ξ ≫ ψ) ≫ (β_ V ω').hom := by
  rw [Category.assoc, Category.assoc, ← BraidedCategory.braiding_naturality_right,
    whiskerLeft_comp_assoc]

end Generic

section PullbackTwist

variable (Λ : Type (u + 1)) [CommRing Λ] [HasKummerClass Λ]
  {X Y : Scheme.{u}} [HasInvertibleExponent Λ X] [HasInvertibleExponent Λ Y] (f : X ⟶ Y)

/-- The derived pullback of `N(m)[2m] ≅ N ⊗ Λ(m)[2m] ⟶ N ⊗ ω ≅ ω ⊗ N`. -/
private lemma leftDerivedUpperStar_map_twistTensor (m : ℤ)
    (N ω : _root_.DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (ξ : (twistShift Λ Y m).obj (constantComplex Λ Y) ⟶ ω) :
    (L((f)^*[ModuleCat.{u + 1} Λ])).map ((twistShiftObjIso Λ Y m N).hom ≫ N ◁ ξ ≫
        (β_ N ω).hom) ≫ (leftDerivedUpperStarTensorIso _ f ω N).hom =
      (leftDerivedUpperStarTwistShiftIso Λ f m N).hom ≫
        (twistShiftObjIso Λ X m ((L((f)^*[ModuleCat.{u + 1} Λ])).obj N)).hom ≫
        (L((f)^*[ModuleCat.{u + 1} Λ])).obj N ◁
          ((twistShiftConstantComplexBaseChangeIso Λ f m).inv ≫
          (L((f)^*[ModuleCat.{u + 1} Λ])).map ξ) ≫
        (β_ ((L((f)^*[ModuleCat.{u + 1} Λ])).obj N)
          ((L((f)^*[ModuleCat.{u + 1} Λ])).obj ω)).hom := by
  have hK := leftDerivedUpperStar_map_twistShiftObjIso_hom Λ f m N
  have hB := leftDerivedUpperStar_map_derivedTensorBraiding_comp_tensorComparison f N ω
  have hn := leftDerivedUpperStarTensorIso_hom_naturality_right f N ξ
  rw [← leftDerivedUpperStarTensorIso_hom, ← leftDerivedUpperStarTensorIso_hom] at hB
  have hK' : (L((f)^*[ModuleCat.{u + 1} Λ])).map (twistShiftObjIso Λ Y m N).hom ≫
      (leftDerivedUpperStarTensorIso _ f N _).hom =
      (leftDerivedUpperStarTwistShiftIso Λ f m N).hom ≫
        (twistShiftObjIso Λ X m ((L((f)^*[ModuleCat.{u + 1} Λ])).obj N)).hom ≫
        (L((f)^*[ModuleCat.{u + 1} Λ])).obj N ◁
          (twistShiftConstantComplexBaseChangeIso Λ f m).inv := by
    rw [← cancel_mono ((L((f)^*[ModuleCat.{u + 1} Λ])).obj N ◁
      (twistShiftConstantComplexBaseChangeIso Λ f m).hom)]
    simp only [Category.assoc, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id]
    erw [Category.comp_id]
    exact hK
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc]
  erw [hB]
  erw [reassoc_of% hn]
  rw [reassoc_of% hK']
  simp only [Category.assoc, whiskerLeft_comp]
  rfl

end PullbackTwist

section Braid

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]

/-- A form of the Yang--Baxter equation. -/
@[reassoc]
private lemma braid_aux (W A B : C) :
    (α_ W A B).inv ≫ (β_ W A).hom ▷ B ≫ (β_ (A ⊗ W) B).hom ≫ (α_ B A W).inv =
      W ◁ (β_ A B).hom ≫ (β_ W (B ⊗ A)).hom := by
  rw [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom]
  rw [← cancel_mono (α_ B A W).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact BraidedCategory.yang_baxter W A B

/-- The algebra behind `AlgebraicGeometry.Etale.twistShiftTwistShiftIso_inv_comp_twistTensor`:
pulling `W` out of two successive twists. -/
private lemma twistTensor_twistTensor_aux {Td : C ⥤ C} {Ud Ue Ude W ω' ωf S Te : C}
    (rD : ∀ V, Td.obj V ⟶ V ⊗ Ud) (hrD : ∀ {V V'} (v : V ⟶ V'), Td.map v ≫ rD V' = rD V ≫ v ▷ Ud)
    (σ : S ⟶ Td.obj Te) (rE : Te ⟶ W ⊗ Ue) (rDE : S ⟶ W ⊗ Ude) (ζ : Ude ⟶ Ue ⊗ Ud)
    (hTW : σ ≫ Td.map rE ≫ rD (W ⊗ Ue) = rDE ≫ W ◁ ζ ≫ (α_ W Ue Ud).inv)
    (χ : Ue ⟶ ω') (ξ : Ud ⟶ ωf) :
    σ ≫ Td.map (rE ≫ W ◁ χ ≫ (β_ W ω').hom) ≫ rD (ω' ⊗ W) ≫ (ω' ⊗ W) ◁ ξ ≫
        (β_ (ω' ⊗ W) ωf).hom ≫ (α_ ωf ω' W).inv =
      rDE ≫ W ◁ (ζ ≫ (β_ Ue Ud).hom ≫ (ξ ⊗ₘ χ)) ≫ (β_ W (ωf ⊗ ω')).hom := by
  rw [BraidedCategory.braiding_naturality_right, Td.map_comp, Td.map_comp]
  simp only [Category.assoc]
  rw [reassoc_of% (hrD (χ ▷ W)), ← whisker_exchange_assoc,
    BraidedCategory.braiding_naturality_left_assoc, associator_inv_naturality_middle,
    BraidedCategory.braiding_naturality_right_assoc, associator_inv_naturality_left_assoc,
    reassoc_of% (hrD (β_ W Ue).hom), reassoc_of% hTW, reassoc_of% (braid_aux W Ue Ud)]
  rw [← comp_whiskerRight, ← MonoidalCategory.tensorHom_def,
    ← BraidedCategory.braiding_naturality_right,
    whiskerLeft_comp, whiskerLeft_comp]
  simp only [Category.assoc]

end Braid

section Twist

variable (Λ : Type (u + 1)) [CommRing Λ] [HasTateTwist Λ] (X : Scheme.{u})
  [HasInvertibleExponent Λ X]

omit [HasInvertibleExponent Λ X] in
/-- The twist reassociation along an equality of twists. -/
private lemma eqToHom_comp_twistShiftObjIso_hom {m m' : ℤ} (h : m = m')
    (W : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (h₁ : (twistShift Λ X m).obj W = (twistShift Λ X m').obj W) :
    eqToHom h₁ ≫ (twistShiftObjIso Λ X m' W).hom =
      (twistShiftObjIso Λ X m W).hom ≫ W ◁ eqToHom (by rw [h]) := by
  subst h
  simp only [eqToHom_refl, Category.id_comp, whiskerLeft_id]
  erw [Category.comp_id]

/-- The twists by `e` and then `d`, each followed by a map out of the twisting object, compose to
the twist by `d + e` followed by the tensor product of the two maps. -/
private lemma twistShiftTwistShiftIso_inv_comp_twistTensor (d e : ℤ)
    (W ω' ωf : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (χ : (twistShift Λ X e).obj (constantComplex Λ X) ⟶ ω')
    (ξ : (twistShift Λ X d).obj (constantComplex Λ X) ⟶ ωf)
    (h : (twistShift Λ X (d + e)).obj W = (twistShift Λ X (e + d)).obj W) :
    eqToHom h ≫ (twistShiftTwistShiftIso Λ X e d W).inv ≫
      (twistShift Λ X d).map ((twistShiftObjIso Λ X e W).hom ≫ W ◁ χ ≫ (β_ W ω').hom) ≫
      (twistShiftObjIso Λ X d (ω' ⊗ W)).hom ≫ (ω' ⊗ W) ◁ ξ ≫ (β_ (ω' ⊗ W) ωf).hom ≫
      (α_ ωf ω' W).inv =
    (twistShiftObjIso Λ X (d + e) W).hom ≫
      W ◁ ((eqToHom (by rw [add_comm]) ≫
        (twistShiftTwistShiftIso Λ X e d (constantComplex Λ X)).inv ≫
        (twistShiftObjIso Λ X d ((twistShift Λ X e).obj (constantComplex Λ X))).hom) ≫
        (β_ _ _).hom ≫ (ξ ⊗ₘ χ)) ≫ (β_ W (ωf ⊗ ω')).hom := by
  have hTW : (twistShiftTwistShiftIso Λ X e d W).hom ≫ (twistShiftObjIso Λ X (e + d) W).hom =
      (twistShift Λ X d).map (twistShiftObjIso Λ X e W).hom ≫
        (twistShiftObjIso Λ X d (W ⊗ (twistShift Λ X e).obj (constantComplex Λ X))).hom ≫
        (α_ _ _ _).hom ≫ W ◁
          ((twistShiftObjIso Λ X d ((twistShift Λ X e).obj (constantComplex Λ X))).inv ≫
            (twistShiftTwistShiftIso Λ X e d (constantComplex Λ X)).hom) :=
    twistShiftTwistShiftIso_hom_comp_twistShiftObjIso_hom Λ X e d W
  have hTW' : (twistShift Λ X d).map (twistShiftObjIso Λ X e W).hom ≫
      (twistShiftObjIso Λ X d (W ⊗ (twistShift Λ X e).obj (constantComplex Λ X))).hom =
      (twistShiftTwistShiftIso Λ X e d W).hom ≫ (twistShiftObjIso Λ X (e + d) W).hom ≫
        W ◁ ((twistShiftTwistShiftIso Λ X e d (constantComplex Λ X)).inv ≫
          (twistShiftObjIso Λ X d ((twistShift Λ X e).obj (constantComplex Λ X))).hom) ≫
        (α_ _ _ _).inv := by
    rw [reassoc_of% hTW]
    erw [← whiskerLeft_comp_assoc]
    simp
  rw [← Category.assoc (eqToHom h)]
  refine twistTensor_twistTensor_aux _ (fun v ↦ twistShiftObjIso_hom_naturality Λ d v) _ _ _ _
    ?_ χ ξ
  simp only [Category.assoc]
  rw [hTW', Iso.inv_hom_id_assoc, reassoc_of% (eqToHom_comp_twistShiftObjIso_hom Λ X
    (add_comm d e) W h), whiskerLeft_comp_assoc, whiskerLeft_comp_assoc, whiskerLeft_comp_assoc]

end Twist

section Main

open Scheme

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ] [HasKummerClass Λ]
  [HasKummerClass.IsNormalized Λ]

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (d e : ℕ)
  [SmoothOfRelativeDimension d f] [SmoothOfRelativeDimension e g] [IsSeparated f] [IsSeparated g]
  [HasCompactification f] [HasCompactification g] [HasCompactification (f ≫ g)]
  [QuasiCompact (f ≫ g)] [HasInvertibleExponent Λ X] [HasInvertibleExponent Λ Y]
  {k : Type u} [Field k] (aY : Y ⟶ Spec (.of k)) [IsSeparated aY] [LocallyOfFiniteType aY]
  (aZ : Z ⟶ Spec (.of k)) [IsSeparated aZ] [LocallyOfFiniteType aZ]

/-- `AlgebraicGeometry.Etale.canonicalSmoothPurityMap` in monoidal notation. -/
private lemma canonicalSmoothPurityMap_eq {X Y : Scheme.{u}} (f : X ⟶ Y) (d : ℕ)
    [SmoothOfRelativeDimension d f] [IsSeparated f] [HasCompactification f]
    [HasInvertibleExponent Λ X] (aY : Y ⟶ Spec (.of k)) [IsSeparated aY] [LocallyOfFiniteType aY]
    (K : _root_.DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    canonicalSmoothPurityMap Λ f d aY K =
      (twistShiftObjIso Λ X d _).hom ≫ _ ◁ (dualizingComplexTwistShiftIso Λ f d aY).inv ≫
        (β_ _ _).hom ≫ dualizingComplexTensorMap Λ f K := rfl

/-- **Compatibility of the canonical orientations with composition**, finite coefficients. The
inverse of the canonical orientation `θ_{f ≫ g} : ω_{f ≫ g} ≅ Λ_X(d + e)[2d + 2e]`
(`AlgebraicGeometry.Etale.dualizingComplexTwistShiftIso`) is the composite

`Λ_X(d + e)[2d + 2e] ≅ Λ_X(d)[2d] ⊗ᴸ Λ_X(e)[2e] ⟶ ω_f ⊗ᴸ Lf^* ω_g ⟶ Rf^! ω_g ≅ ω_{f ≫ g}`

of the tensor product of `θ_f⁻¹` and of the pullback of `θ_g⁻¹`, of the canonical tensor map
`θ_{f, ω_g}` (`AlgebraicGeometry.Etale.dualizingComplexTensorMap`) and of the composition
isomorphism `Rf^! Rg^! ≅ R(f ≫ g)^!` conjugate to
`AlgebraicGeometry.Etale.rightDerivedLowerShriekCompIso`. The first identification comes from the
additivity of the twists (`AlgebraicGeometry.Etale.twistShiftTwistShiftIso`), the twist
reassociation and the symmetry. -/
theorem dualizingComplexTwistShiftIso_comp :
    (dualizingComplexTwistShiftIso Λ (f ≫ g) (d + e) aZ).inv =
      (eqToHom (by rw [add_comm]) :
        (twistShift Λ X ((d : ℤ) + e)).obj (constantComplex Λ X) ⟶
          (twistShift Λ X ((e : ℤ) + d)).obj (constantComplex Λ X)) ≫
        (twistShiftTwistShiftIso Λ X e d (constantComplex Λ X)).inv ≫
        (twistShiftObjIso Λ X d ((twistShift Λ X e).obj (constantComplex Λ X))).hom ≫
        (β_ _ _).hom ≫
        ((dualizingComplexTwistShiftIso Λ f d aY).inv ⊗ₘ
          ((twistShiftConstantComplexBaseChangeIso Λ f e).inv ≫
            (L((f)^*[ModuleCat.{u + 1} Λ])).map (dualizingComplexTwistShiftIso Λ g e aZ).inv)) ≫
        (dualizingComplexTensorMap Λ f (dualizingComplex Λ g) :
          _ ⟶ (R(f)^![Λ]).obj ((R(g)^![Λ]).obj (𝟙_ _))) ≫
        (rightDerivedUpperShriekCompIsoOfLowerShriek Λ f g
          (rightDerivedLowerShriekCompIso Λ f g)).hom.app (𝟙_ _) := by
  sorry

set_option hygiene false in
local notation "ρfg" => Adjunction.rightAdjointUniq
  ((rightDerivedUpperShriekAdjunction Λ (f ≫ g)).ofNatIsoLeft
    (rightDerivedLowerShriekCompIso Λ f g))
  ((rightDerivedUpperShriekAdjunction Λ f).comp (rightDerivedUpperShriekAdjunction Λ g))

/-- The composite of `Lf^*(γ_g(K))(d)[2d]` and `γ_f(Rg^! K)`, through the composition law of the
canonical tensor maps. -/
private lemma canonicalSmoothPurityMap_comp_aux₁
    (K : _root_.DerivedCategory (Sheaf Z.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (twistShift Λ X d).map
        ((L((f)^*[ModuleCat.{u + 1} Λ])).map (canonicalSmoothPurityMap Λ g e aZ K)) ≫
      canonicalSmoothPurityMap Λ f d aY ((R(g)^![Λ]).obj K) ≫ (ρfg).inv.app K =
    (twistShift Λ X d).map
        ((leftDerivedUpperStarTwistShiftIso Λ f e ((L((g)^*[ModuleCat.{u + 1} Λ])).obj K)).hom ≫
        (twistShiftObjIso Λ X e
          ((L((f)^*[ModuleCat.{u + 1} Λ])).obj ((L((g)^*[ModuleCat.{u + 1} Λ])).obj K))).hom ≫
        _ ◁ ((twistShiftConstantComplexBaseChangeIso Λ f e).inv ≫
          (L((f)^*[ModuleCat.{u + 1} Λ])).map (dualizingComplexTwistShiftIso Λ g e aZ).inv) ≫
        (β_ _ ((L((f)^*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ g))).hom) ≫
      (twistShiftObjIso Λ X d (((derivedTensor (ModuleCat.{u + 1} Λ) X).obj
        ((L((f)^*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ g))).obj
        ((L((f)^*[ModuleCat.{u + 1} Λ])).obj ((L((g)^*[ModuleCat.{u + 1} Λ])).obj K)))).hom ≫
      _ ◁ (dualizingComplexTwistShiftIso Λ f d aY).inv ≫ (β_ _ (dualizingComplex Λ f)).hom ≫
      dualizingComplex Λ f ◁ (L((f)^*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ g) ◁
        (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) f g).inv.app K ≫
      (α_ _ _ _).inv ≫
      ((dualizingComplexTensorMap Λ f (dualizingComplex Λ g) :
        _ ⟶ (R(f)^![Λ]).obj ((R(g)^![Λ]).obj (𝟙_ _))) ≫ (ρfg).inv.app (𝟙_ _)) ▷ _ ≫
      dualizingComplexTensorMap Λ (f ≫ g) K := by
  have : QuasiCompact f := HasCompactification.quasiCompact_of_locallyOfFiniteType f aY
  have : QuasiCompact g := HasCompactification.quasiCompact_of_locallyOfFiniteType g aZ
  have hc := ProEtale.dualizingComplexTensorMap_comp_rightDerivedLowerShriekCompIso Λ f g K
  have h1 := canonicalSmoothPurityMap_naturality Λ f d aY (dualizingComplexTensorMap Λ g K)
  have h2 := lowerShriekRightAdjointUnitTensorMap_naturality (rightDerivedUpperShriekAdjunction Λ f)
    (dualizingComplexTensorMap Λ g K)
  conv_lhs => rw [canonicalSmoothPurityMap_eq Λ g e aZ K]
  conv_lhs => simp only [Functor.map_comp, Category.assoc]
  conv_lhs => rw [← reassoc_of% h1, canonicalSmoothPurityMap_eq Λ f d aY]
  conv_lhs => simp only [Category.assoc]
  conv_lhs => erw [reassoc_of% h2]
  have h3 := hc =≫ (ρfg).inv.app K
  simp only [Category.assoc, Iso.hom_inv_id_app, Category.comp_id] at h3
  rw [← Iso.inv_comp_eq] at h3
  have h4 := (dualizingComplex Λ f ◁ ((leftDerivedUpperStarTensorIso _ f (dualizingComplex Λ g)
    ((L((g)^*[ModuleCat.{u + 1} Λ])).obj K)).hom ≫
      (L((f)^*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ g) ◁
        (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) f g).inv.app K)) ≫= h3
  simp only [← whiskerLeft_comp_assoc, Category.assoc, Iso.inv_hom_id_app] at h4
  erw [whiskerLeft_id, Category.id_comp, Iso.hom_inv_id_assoc] at h4
  conv_lhs => erw [← h4]
  have h5 := twistTensor_naturality (T := twistShift Λ X d)
    (fun V ↦ (twistShiftObjIso Λ X d V).hom) (fun v ↦ twistShiftObjIso_hom_naturality Λ d v)
    (dualizingComplexTwistShiftIso Λ f d aY).inv
    (leftDerivedUpperStarTensorIso _ f (dualizingComplex Λ g)
      ((L((g)^*[ModuleCat.{u + 1} Λ])).obj K)).hom
  have h6 := congrArg (twistShift Λ X d).map (leftDerivedUpperStar_map_twistTensor Λ f e
    ((L((g)^*[ModuleCat.{u + 1} Λ])).obj K) (dualizingComplex Λ g)
    (dualizingComplexTwistShiftIso Λ g e aZ).inv)
  simp only [Functor.map_comp, Category.assoc] at h6
  conv_lhs => rw [whiskerLeft_comp]
  conv_lhs => simp only [Category.assoc]
  conv_lhs => rw [← reassoc_of% h5, reassoc_of% h6]
  simp only [Functor.map_comp, Category.assoc]

omit [HasCompactification (f ≫ g)] [QuasiCompact (f ≫ g)] in
/-- The twist part of `AlgebraicGeometry.Etale.canonicalSmoothPurityMap_comp`. -/
private lemma canonicalSmoothPurityMap_comp_aux₂
    (K : _root_.DerivedCategory (Sheaf Z.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    {ω T : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (D : dualizingComplex Λ f ⊗ (L((f)^*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ g) ⟶ ω)
    (t : ω ⊗ (L((f ≫ g)^*[ModuleCat.{u + 1} Λ])).obj K ⟶ T) :
    (twistShiftCompIso Λ f g d e K).hom ≫
    (twistShift Λ X d).map
        ((leftDerivedUpperStarTwistShiftIso Λ f e ((L((g)^*[ModuleCat.{u + 1} Λ])).obj K)).hom ≫
        (twistShiftObjIso Λ X e
          ((L((f)^*[ModuleCat.{u + 1} Λ])).obj ((L((g)^*[ModuleCat.{u + 1} Λ])).obj K))).hom ≫
        _ ◁ ((twistShiftConstantComplexBaseChangeIso Λ f e).inv ≫
          (L((f)^*[ModuleCat.{u + 1} Λ])).map (dualizingComplexTwistShiftIso Λ g e aZ).inv) ≫
        (β_ _ ((L((f)^*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ g))).hom) ≫
      (twistShiftObjIso Λ X d (((derivedTensor (ModuleCat.{u + 1} Λ) X).obj
        ((L((f)^*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ g))).obj
        ((L((f)^*[ModuleCat.{u + 1} Λ])).obj ((L((g)^*[ModuleCat.{u + 1} Λ])).obj K)))).hom ≫
      _ ◁ (dualizingComplexTwistShiftIso Λ f d aY).inv ≫ (β_ _ (dualizingComplex Λ f)).hom ≫
      dualizingComplex Λ f ◁ (L((f)^*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ g) ◁
        (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) f g).inv.app K ≫
      (α_ _ _ _).inv ≫ D ▷ _ ≫ t =
    (twistShiftObjIso Λ X (d + e : ℤ) _).hom ≫
      _ ◁ (((eqToHom (by rw [add_comm]) ≫
        (twistShiftTwistShiftIso Λ X e d (constantComplex Λ X)).inv ≫
        (twistShiftObjIso Λ X d ((twistShift Λ X e).obj (constantComplex Λ X))).hom) ≫
        (β_ _ _).hom ≫ ((dualizingComplexTwistShiftIso Λ f d aY).inv ⊗ₘ
          ((twistShiftConstantComplexBaseChangeIso Λ f e).inv ≫
            (L((f)^*[ModuleCat.{u + 1} Λ])).map (dualizingComplexTwistShiftIso Λ g e aZ).inv))) ≫
        D) ≫ (β_ _ _).hom ≫ t := by
  have h7 := twistShiftTwistShiftIso_inv_comp_twistTensor Λ X d e
    ((L((f)^*[ModuleCat.{u + 1} Λ])).obj ((L((g)^*[ModuleCat.{u + 1} Λ])).obj K))
    ((L((f)^*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ g)) (dualizingComplex Λ f)
    ((twistShiftConstantComplexBaseChangeIso Λ f e).inv ≫
      (L((f)^*[ModuleCat.{u + 1} Λ])).map (dualizingComplexTwistShiftIso Λ g e aZ).inv)
    (dualizingComplexTwistShiftIso Λ f d aY).inv (by rw [add_comm])
  simp only [Functor.map_comp, Category.assoc] at h7
  conv_lhs => simp only [twistShiftCompIso, Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom,
    Iso.symm_hom, Category.assoc, Functor.map_comp]
  conv_lhs => rw [← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
    Category.id_comp, associator_inv_naturality_right_assoc]
  conv_lhs => erw [reassoc_of% h7]
  rw [reassoc_of% (twistTensor_naturality (T := twistShift Λ X (d + e : ℤ))
    (fun V ↦ (twistShiftObjIso Λ X (d + e : ℤ) V).hom)
    (fun v ↦ twistShiftObjIso_hom_naturality Λ _ v) _
    ((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) f g).app K).hom)]
  rw [← whiskerLeft_comp_assoc, Iso.app_hom, Iso.hom_inv_id_app, whiskerLeft_id]
  erw [Category.id_comp]
  rw [← BraidedCategory.braiding_naturality_right_assoc]
  simp only [whiskerLeft_comp, Category.assoc]

omit [HasCompactification f] [HasCompactification g] [QuasiCompact (f ≫ g)]
  [HasInvertibleExponent Λ Y] in
/-- `AlgebraicGeometry.Etale.canonicalSmoothPurityMap` of `f ≫ g`, with the twist `d + e` written
as a sum of integers. -/
private lemma canonicalSmoothPurityMap_eq_add
    (K : _root_.DerivedCategory (Sheaf Z.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    canonicalSmoothPurityMap Λ (f ≫ g) (d + e) aZ K =
      (twistShiftObjIso Λ X ((d : ℤ) + e) _).hom ≫
        _ ◁ (dualizingComplexTwistShiftIso Λ (f ≫ g) (d + e) aZ).inv ≫
        (β_ _ _).hom ≫ dualizingComplexTensorMap Λ (f ≫ g) K := rfl

/-- The composite of `Lf^*(γ_g(K))(d)[2d]` and `γ_f(Rg^! K)` in the form of a canonical purity map
of `f ≫ g`. -/
private lemma canonicalSmoothPurityMap_comp_aux₃
    (K : _root_.DerivedCategory (Sheaf Z.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (twistShiftCompIso Λ f g d e K).hom ≫
        (twistShift Λ X d).map
          ((L((f)^*[ModuleCat.{u + 1} Λ])).map (canonicalSmoothPurityMap Λ g e aZ K)) ≫
        canonicalSmoothPurityMap Λ f d aY ((R(g)^![Λ]).obj K) ≫
        (rightDerivedUpperShriekCompIsoOfLowerShriek Λ f g
          (rightDerivedLowerShriekCompIso Λ f g)).hom.app K =
      (twistShiftObjIso Λ X ((d : ℤ) + e) _).hom ≫
        _ ◁ ((eqToHom (by rw [add_comm]) :
          (twistShift Λ X ((d : ℤ) + e)).obj (constantComplex Λ X) ⟶
            (twistShift Λ X ((e : ℤ) + d)).obj (constantComplex Λ X)) ≫
          (twistShiftTwistShiftIso Λ X e d (constantComplex Λ X)).inv ≫
          (twistShiftObjIso Λ X d ((twistShift Λ X e).obj (constantComplex Λ X))).hom ≫
          (β_ _ _).hom ≫
          ((dualizingComplexTwistShiftIso Λ f d aY).inv ⊗ₘ
            ((twistShiftConstantComplexBaseChangeIso Λ f e).inv ≫
              (L((f)^*[ModuleCat.{u + 1} Λ])).map (dualizingComplexTwistShiftIso Λ g e aZ).inv)) ≫
          (dualizingComplexTensorMap Λ f (dualizingComplex Λ g) :
            _ ⟶ (R(f)^![Λ]).obj ((R(g)^![Λ]).obj (𝟙_ _))) ≫
          (rightDerivedUpperShriekCompIsoOfLowerShriek Λ f g
            (rightDerivedLowerShriekCompIso Λ f g)).hom.app (𝟙_ _)) ≫
        (β_ _ (dualizingComplex Λ (f ≫ g))).hom ≫ dualizingComplexTensorMap Λ (f ≫ g) K := by
  have hρ := Adjunction.conjugateIsoEquiv_comp_hom_eq_rightAdjointUniq_inv
    (rightDerivedUpperShriekAdjunction Λ f) (rightDerivedUpperShriekAdjunction Λ g)
    (rightDerivedUpperShriekAdjunction Λ (f ≫ g)) (rightDerivedLowerShriekCompIso Λ f g)
  simp only [rightDerivedUpperShriekCompIsoOfLowerShriek, hρ]
  rw [canonicalSmoothPurityMap_comp_aux₁ Λ f g d e aY aZ K,
    canonicalSmoothPurityMap_comp_aux₂ Λ f g d e aY aZ K
      (((dualizingComplexTensorMap Λ f (dualizingComplex Λ g) :
        _ ⟶ (R(f)^![Λ]).obj ((R(g)^![Λ]).obj (𝟙_ _))) ≫ (ρfg).inv.app (𝟙_ _) :
          _ ⟶ dualizingComplex Λ (f ≫ g)))
      (dualizingComplexTensorMap Λ (f ≫ g) K)]
  simp only [Category.assoc]

/-- **Compatibility of the canonical purity map with composition**, finite coefficients.
For `K ∈ D(Z_ét, Λ)`,

`γ_{f ≫ g}(K) = c_{g,f}⁻¹ ∘ γ_f(Rg^! K) ∘ Lf^*(γ_g(K))(d)[2d]`

after the identification `L(f ≫ g)^* K(d + e)[2d + 2e] ≅ Lf^*(Lg^* K(e)[2e])(d)[2d]`
(`AlgebraicGeometry.Etale.twistShiftCompIso`), where `c_{g,f}⁻¹ : Rf^! Rg^! ≅ R(f ≫ g)^!` is the
composition isomorphism conjugate to `R(f ≫ g)_! ≅ Rf_! ⋙ Rg_!`
(`AlgebraicGeometry.Etale.rightDerivedLowerShriekCompIso`). -/
theorem canonicalSmoothPurityMap_comp
    (K : _root_.DerivedCategory (Sheaf Z.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    canonicalSmoothPurityMap Λ (f ≫ g) (d + e) aZ K =
      (twistShiftCompIso Λ f g d e K).hom ≫
        (twistShift Λ X d).map
          ((L((f)^*[ModuleCat.{u + 1} Λ])).map (canonicalSmoothPurityMap Λ g e aZ K)) ≫
        canonicalSmoothPurityMap Λ f d aY ((R(g)^![Λ]).obj K) ≫
        (rightDerivedUpperShriekCompIsoOfLowerShriek Λ f g
          (rightDerivedLowerShriekCompIso Λ f g)).hom.app K := by
  rw [canonicalSmoothPurityMap_eq_add, dualizingComplexTwistShiftIso_comp Λ f g d e aY aZ,
    canonicalSmoothPurityMap_comp_aux₃ Λ f g d e aY aZ]

end Main

end AlgebraicGeometry.Etale
