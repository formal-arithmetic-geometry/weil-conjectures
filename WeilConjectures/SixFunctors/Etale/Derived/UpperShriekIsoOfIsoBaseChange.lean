/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.Etale.Derived.UpperStarLowerStarIsoUnit
public import WeilConjectures.CategoryTheory.Adjunction.RightAdjointUniqTranspose
public import WeilConjectures.SixFunctors.Etale.Derived.UpperShriekIso
public import WeilConjectures.SixFunctors.Etale.Derived.LowerShriekBaseChangeIsoMate
public import WeilConjectures.SixFunctors.Etale.Derived.UpperStarCompCoherence
public import WeilConjectures.EtaleCohomology.Purity.Smooth.IdentitySquareBaseChange
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.TraceClass

/-!
# The exceptional inverse image along a section which is an isomorphism

Let `d : S ⟶ P` be an isomorphism of schemes with `d ≫ p = 𝟙`. The identification
`Ld^* Rp^! ≅ Rd^! Rp^! ≅ R(d ≫ p)^! = R(𝟙)^! ≅ 𝟭`, built from `Rd^! ≅ Ld^*`
(`AlgebraicGeometry.Etale.rightDerivedUpperShriekIsoOfIso`), is the exceptional base change map
of the square `d ≫ p = 𝟙 ≫ 𝟙` followed by the identity isomorphisms
(`AlgebraicGeometry.Etale.rightDerivedUpperShriekIsoOfIso_comp_eq_baseChangeMap`).
-/

@[expose] public section

universe u

open CategoryTheory

open scoped CategoryTheory.Functor

/-- The computation behind the compact-support base change of a section which is an isomorphism. -/
lemma CategoryTheory.comp_eq_of_baseChange_section {C D : Type*} [Category* C] [Category* D]
    {Lu R1 Rep : C ⥤ C} {Rp : D ⥤ C} {Rex Res Linv : C ⥤ D} {Le : D ⥤ C}
    (lam : Lu ≅ 𝟭 C) (zeta : R1 ≅ 𝟭 C) (comp : Rep ≅ Rex ⋙ Rp) (cg : Rep ≅ R1)
    (c₁ : Rex ≅ Res) (c₂ : Res ≅ Linv) (K : C) (u : K ⟶ Le.obj (Linv.obj K))
    (E : Lu.obj (Rp.obj (Linv.obj K)) ⟶ R1.obj (Le.obj (Linv.obj K)))
    (hE : E = lam.hom.app _ ≫ Rp.map ((c₂.inv.app K ≫ Res.map u) ≫ c₁.inv.app _) ≫
      comp.inv.app _ ≫ cg.hom.app _) :
    E = (Lu.map (Rp.map ((c₁ ≪≫ c₂).inv.app K) ≫ comp.inv.app K ≫ (cg ≪≫ zeta).hom.app K) ≫
      lam.hom.app K) ≫ (u ≫ zeta.inv.app _) := by
  rw [hE]
  have n₀ := lam.hom.naturality (Rp.map ((c₁ ≪≫ c₂).inv.app K) ≫ comp.inv.app K ≫
    (cg ≪≫ zeta).hom.app K)
  simp only [Functor.id_map] at n₀
  simp only [Category.assoc]
  erw [reassoc_of% n₀]
  congr 1
  have n₁ := zeta.inv.naturality u
  have n₂ := cg.hom.naturality u
  have n₃ := comp.inv.naturality u
  have n₄ := c₁.inv.naturality u
  simp only [Functor.id_map, Functor.comp_map] at n₁ n₂ n₃ n₄
  simp only [Iso.trans_inv, Iso.trans_hom, NatTrans.comp_app, Functor.map_comp, Category.assoc]
  rw [n₁, Iso.hom_inv_id_app_assoc, ← n₂, ← reassoc_of% n₃, ← Rp.map_comp_assoc (c₁.inv.app K), ← n₄]
  simp only [Functor.map_comp, Category.assoc]

namespace AlgebraicGeometry.Etale


attribute [local instance 10000]
  CategoryTheory.Abelian.hasKInjectiveResolutions_of_isGrothendieckAbelian
  AlgebraicGeometry.Etale.lowerStar_additive CategoryTheory.Sheaf.instHasColimitsOfShape
  CategoryTheory.Limits.hasExactColimitsOfShape_int AlgebraicGeometry.Etale.additive_upperStar
  AlgebraicGeometry.Etale.hasFunctorialFlatResolution_sheaf

variable (Λ : Type (u + 1)) [CommRing Λ]

/-- The unit of `L(𝟙)^* ⊣ R(𝟙)_*` is inverse to `R(𝟙)_* L(𝟙)^* ≅ L(𝟙)^* ≅ 𝟭`. -/
lemma derivedUpperStarLowerStarAdjunction_id_unit_app_comp (X : Scheme.{u})
    (M : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) (𝟙 X)).unit.app M ≫
        (rightDerivedLowerStarIdNatIso Λ X).hom.app
          ((L((𝟙 X)^*[ModuleCat.{u + 1} Λ])).obj M) =
      (leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) X).inv.app M := by
  rw [← cancel_epi ((leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) X).hom.app M),
    Iso.hom_inv_id_app]
  have hn := (leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) X).hom.naturality
    ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) (𝟙 X)).unit.app M ≫
      (rightDerivedLowerStarIdNatIso Λ X).hom.app ((L((𝟙 X)^*[ModuleCat.{u + 1} Λ])).obj M))
  have hn' := (leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) X).hom.naturality
    ((rightDerivedLowerStarIdNatIso Λ X).hom.app ((L((𝟙 X)^*[ModuleCat.{u + 1} Λ])).obj M))
  have ht :=
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) (𝟙 X)).left_triangle_components M
  rw [derivedUpperStarLowerStarAdjunction_id_counit_app] at ht
  simp only [Functor.id_map, Functor.map_comp, Category.assoc] at hn hn' ht ⊢
  erw [← hn, hn']
  exact ht

/-- **The zigzag identity for the composition isomorphisms of `L^*`**: for `f : S ⟶ P` and
`g : P ⟶ S` with `f ≫ g = 𝟙` and `g ≫ f = 𝟙`, the composite
`Lg^* ≅ Lg^* L(𝟙)^* ≅ Lg^* Lf^* Lg^* ≅ L(𝟙)^* Lg^* ≅ Lg^*` is the identity. -/
lemma leftDerivedUpperStarComp_zigzag {S P : Scheme.{u}} (f : S ⟶ P) (g : P ⟶ S)
    (hfg : 𝟙 S = f ≫ g) (hgf : 𝟙 P = g ≫ f)
    (K : _root_.DerivedCategory (Sheaf S.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (L((g)^*[ModuleCat.{u + 1} Λ])).map
        ((leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) S).inv.app K ≫
          (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) f g (𝟙 S) hfg).hom.app K) ≫
      (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) g f (𝟙 P) hgf).inv.app
        ((L((g)^*[ModuleCat.{u + 1} Λ])).obj K) ≫
      (leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) P).hom.app
        ((L((g)^*[ModuleCat.{u + 1} Λ])).obj K) = 𝟙 _ := by
  have ha := leftDerivedUpperStarComp_assoc'_app (ModuleCat.{u + 1} Λ) g f g (𝟙 P) (𝟙 S) g
    hgf hfg (Category.id_comp g).symm K
  have hr := leftDerivedUpperStarComp_id_right_hom_app (ModuleCat.{u + 1} Λ) g K
  have hl := leftDerivedUpperStarComp_id_left_hom_app (ModuleCat.{u + 1} Λ) g K
  have hr' : (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) g (𝟙 S) g
      (Category.comp_id g).symm).hom.app K =
      (L((g)^*[ModuleCat.{u + 1} Λ])).map
        ((leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) S).inv.app K) := by
    rw [← cancel_mono ((L((g)^*[ModuleCat.{u + 1} Λ])).map
      ((leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) S).hom.app K)), ← Functor.map_comp,
      Iso.inv_hom_id_app]
    erw [CategoryTheory.Functor.map_id]
    exact hr
  rw [hr'] at ha
  rw [Functor.map_comp, Category.assoc, reassoc_of% ha, Iso.hom_inv_id_app_assoc]
  exact hl


/-- For an isomorphism `e : S ≅ P`, the unit of `Le^* ⊣ Re_*` at `L(e⁻¹)^* K` is
`L(e⁻¹)^* K ≅ Re_* K ≅ Re_* L(𝟙)^* K ≅ Re_* Le^* L(e⁻¹)^* K`. -/
lemma derivedUpperStarLowerStarAdjunction_unit_app_leftDerivedUpperStar_inv {S P : Scheme.{u}}
    (e : S ≅ P) (K : _root_.DerivedCategory (Sheaf S.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) e.hom).unit.app
        ((L((e.inv)^*[ModuleCat.{u + 1} Λ])).obj K) =
      (rightDerivedLowerStarIsoLeftDerivedUpperStarInv (ModuleCat.{u + 1} Λ) e).inv.app K ≫
        (R((e.hom)_*[ModuleCat.{u + 1} Λ])).map
          ((leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) S).inv.app K ≫
            (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) e.hom e.inv (𝟙 S)
              e.hom_inv_id.symm).hom.app K) := by
  have hu := derivedUpperStarLowerStarAdjunction_unit_app_comp_of_iso Λ e
    ((L((e.inv)^*[ModuleCat.{u + 1} Λ])).obj K)
  rw [← cancel_mono ((rightDerivedLowerStarIsoLeftDerivedUpperStarInv (ModuleCat.{u + 1} Λ) e).hom.app
      ((L((e.hom)^*[ModuleCat.{u + 1} Λ])).obj ((L((e.inv)^*[ModuleCat.{u + 1} Λ])).obj K)) ≫
    (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) e.inv e.hom (𝟙 P) (by simp)).inv.app
      ((L((e.inv)^*[ModuleCat.{u + 1} Λ])).obj K) ≫
    (leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) P).hom.app
      ((L((e.inv)^*[ModuleCat.{u + 1} Λ])).obj K)), hu, Category.assoc]
  erw [(rightDerivedLowerStarIsoLeftDerivedUpperStarInv (ModuleCat.{u + 1} Λ) e).hom.naturality_assoc]
  rw [Iso.inv_hom_id_app_assoc]
  exact (leftDerivedUpperStarComp_zigzag Λ e.hom e.inv e.hom_inv_id.symm e.inv_hom_id.symm K).symm


section Section

variable [Finite Λ] {S P : Scheme.{u}} (d : S ⟶ P) [IsIso d] (p : P ⟶ S) (hp : d ≫ p = 𝟙 S)
  [HasCompactification p] [QuasiCompact p]
  [HasCompactification (d ≫ p)] [QuasiCompact (d ≫ p)]
  [HasCompactification (𝟙 S ≫ 𝟙 S)] [QuasiCompact (𝟙 S ≫ 𝟙 S)]
  (sq : IsPullback d (𝟙 S) p (𝟙 S))

include hp in
/-- The compact-support base change map of the square `d ≫ p = 𝟙 ≫ 𝟙`, for an isomorphism
`d`: `L(𝟙)^* Rp_! ≅ Rp_! ⟶ Rp_! Rd_* Ld^* ≅ Rp_! Rd_! Ld^* ≅ R(d ≫ p)_! Ld^* = R(𝟙)_! Ld^*`. -/
lemma rightDerivedLowerShriekBaseChangeMap_app_of_isIso_section
    (N : _root_.DerivedCategory (Sheaf P.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (rightDerivedLowerShriekBaseChangeMap Λ sq).app N =
      (leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) S).hom.app
          ((R(p)_![ModuleCat.{u + 1} Λ]).obj N) ≫
        (R(p)_![ModuleCat.{u + 1} Λ]).map
          ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) d).unit.app N ≫
            (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) d).inv.app
              ((L((d)^*[ModuleCat.{u + 1} Λ])).obj N)) ≫
        (rightDerivedLowerShriekCompIso Λ d p).inv.app ((L((d)^*[ModuleCat.{u + 1} Λ])).obj N) ≫
        (rightDerivedLowerShriekCongrIso Λ hp).hom.app ((L((d)^*[ModuleCat.{u + 1} Λ])).obj N) := by
  have h := unit_app_comp_map_rightDerivedLowerShriekBaseChangeMap_app Λ sq N
  have hι := congrArg (· ≫ (rightDerivedLowerStarIdNatIso Λ S).hom.app
    ((R(𝟙 S)_![ModuleCat.{u + 1} Λ]).obj ((L((d)^*[ModuleCat.{u + 1} Λ])).obj N))) h
  simp only [Category.assoc] at hι
  have hn := (rightDerivedLowerStarIdNatIso Λ S).hom.naturality
    ((rightDerivedLowerShriekBaseChangeMap Λ sq).app N)
  simp only [Functor.id_map] at hn
  erw [hn] at hι
  have hu := derivedUpperStarLowerStarAdjunction_id_unit_app_comp Λ S
    ((R(p)_![ModuleCat.{u + 1} Λ]).obj N)
  rw [← Category.assoc] at hι
  erw [hu] at hι
  have hζ (X : _root_.DerivedCategory (Sheaf S.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
      (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) (𝟙 S)).hom.app X ≫
        (rightDerivedLowerStarIdNatIso Λ S).hom.app X =
      (rightDerivedLowerShriekIdIso (ModuleCat.{u + 1} Λ) S).hom.app X := by
    have hI : rightDerivedLowerShriekIdIso (ModuleCat.{u + 1} Λ) S =
        rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) (𝟙 S) ≪≫
          rightDerivedLowerStarIdNatIso Λ S := rfl
    rw [hI, Iso.trans_hom, NatTrans.comp_app]
  rw [hζ, rightDerivedLowerShriekCompIso_id_right_hom_app,
    rightDerivedLowerShriekCongrIso_hom_app_trans] at hι
  rw [← Iso.app_inv, Iso.inv_comp_eq, Iso.app_hom] at hι
  rw [hι]
  have hc : rightDerivedLowerShriekCongrIso Λ (sq.w.trans (Category.comp_id (𝟙 S))) =
      rightDerivedLowerShriekCongrIso Λ hp := rfl
  rewrite [Functor.map_comp, Category.assoc, ← hc]
  rfl

end Section

/-- Transport of the comparison `Rf'^! ≅ 𝟭` of right adjoints along an equation `f = f'`. -/
lemma rightDerivedUpperShriekIsoOfEq_hom_app_comp_rightAdjointUniq {X : Scheme.{u}}
    [Finite Λ] {f f' : X ⟶ X} [HasCompactification f] [HasCompactification f'] (e : f = f')
    (z : R(f')_![ModuleCat.{u + 1} Λ] ≅ 𝟭 _)
    (K : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (rightDerivedUpperShriekIsoOfEq (Λ := Λ) e).hom.app K ≫
        ((rightDerivedUpperShriekAdjunction Λ f').rightAdjointUniq
          (Adjunction.id.ofNatIsoLeft z.symm)).hom.app K =
      ((rightDerivedUpperShriekAdjunction Λ f).rightAdjointUniq
          (Adjunction.id.ofNatIsoLeft (rightDerivedLowerShriekCongrIso Λ e ≪≫ z).symm)).hom.app K := by
  subst e
  have h : rightDerivedLowerShriekCongrIso Λ (rfl : f = f) ≪≫ z = z := by
    ext
    simp [rightDerivedLowerShriekCongrIso]
  rw [h]
  exact Category.id_comp _

section Section

variable [Finite Λ] {S P : Scheme.{u}} (e : S ≅ P) (p : P ⟶ S) (hp : e.hom ≫ p = 𝟙 S)
  [HasCompactification p] [QuasiCompact p]
  [HasCompactification (e.hom ≫ p)] [QuasiCompact (e.hom ≫ p)]
  [HasCompactification (𝟙 S ≫ 𝟙 S)] [QuasiCompact (𝟙 S ≫ 𝟙 S)]
  (sq : IsPullback e.hom (𝟙 S) p (𝟙 S))

omit [Finite Λ] [HasCompactification p] [QuasiCompact p] [HasCompactification (e.hom ≫ p)]
  [QuasiCompact (e.hom ≫ p)] [HasCompactification (𝟙 S ≫ 𝟙 S)] [QuasiCompact (𝟙 S ≫ 𝟙 S)] in
/-- The unit of the adjunction `L(e⁻¹)^* ⊣ R(e⁻¹)_* ≅ Le^*` along an isomorphism `e : S ≅ P`
is `𝟭 ≅ L(𝟙)^* ≅ L(e⁻¹)^* ⋙ Le^*`. -/
lemma derivedUpperStarLowerStarAdjunction_inv_ofNatIsoRight_unit_app
    (K : _root_.DerivedCategory (Sheaf S.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (Adjunction.ofNatIsoRight (H := L((e.inv)^*[ModuleCat.{u + 1} Λ]))
      (G := L((e.hom)^*[ModuleCat.{u + 1} Λ]))
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) e.inv)
      (rightDerivedLowerStarIsoLeftDerivedUpperStarInv (ModuleCat.{u + 1} Λ) e.symm)).unit.app K =
      (leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) S).inv.app K ≫
        (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) e.hom e.inv (𝟙 S)
          e.hom_inv_id.symm).hom.app K := by
  have hu := derivedUpperStarLowerStarAdjunction_unit_app_comp_of_iso Λ e.symm K
  rw [Adjunction.ofNatIsoRight_unit, NatTrans.comp_app, Functor.whiskerLeft_app]
  rw [← cancel_mono ((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) e.hom e.inv (𝟙 S)
    e.hom_inv_id.symm).inv.app K ≫ (leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) S).hom.app K),
    Category.assoc]
  refine hu.trans ?_
  simp

/-- The compact-support base change map of the square `e ≫ p = 𝟙 ≫ 𝟙` at `L(e⁻¹)^* K`, through
the identifications `L(𝟙)^* ≅ 𝟭`, `R(𝟙)_! ≅ 𝟭` and `𝟭 ≅ L(𝟙)^* ≅ Le^* L(e⁻¹)^*`, is the
identification `Rp_! L(e⁻¹)^* ≅ Rp_! Re_! ≅ R(e ≫ p)_! = R(𝟙)_! ≅ 𝟭`. -/
lemma rightDerivedLowerShriekBaseChangeMap_app_leftDerivedUpperStar_inv
    (K : _root_.DerivedCategory (Sheaf S.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (rightDerivedLowerShriekBaseChangeMap Λ sq).app ((L((e.inv)^*[ModuleCat.{u + 1} Λ])).obj K) =
      ((L((𝟙 S)^*[ModuleCat.{u + 1} Λ])).map
          ((R(p)_![ModuleCat.{u + 1} Λ]).map
              ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) e.hom ≪≫
                rightDerivedLowerStarIsoLeftDerivedUpperStarInv (ModuleCat.{u + 1} Λ) e).inv.app K) ≫
            (rightDerivedLowerShriekCompIso Λ e.hom p).inv.app K ≫
            (rightDerivedLowerShriekCongrIso Λ hp ≪≫
              rightDerivedLowerShriekIdIso (ModuleCat.{u + 1} Λ) S).hom.app K) ≫
        (leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) S).hom.app K) ≫
      (((leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) S).inv.app K ≫
          (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) e.hom e.inv (𝟙 S)
            e.hom_inv_id.symm).hom.app K :
          K ⟶ (L((e.hom)^*[ModuleCat.{u + 1} Λ])).obj ((L((e.inv)^*[ModuleCat.{u + 1} Λ])).obj K)) ≫
        (rightDerivedLowerShriekIdIso (ModuleCat.{u + 1} Λ) S).inv.app _) := by
  obtain ⟨u, hu⟩ : ∃ u : K ⟶ (L((e.hom)^*[ModuleCat.{u + 1} Λ])).obj
      ((L((e.inv)^*[ModuleCat.{u + 1} Λ])).obj K),
      u = (leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) S).inv.app K ≫
        (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) e.hom e.inv (𝟙 S)
          e.hom_inv_id.symm).hom.app K := ⟨_, rfl⟩
  rw [← hu]
  have hEx := rightDerivedLowerShriekBaseChangeMap_app_of_isIso_section Λ e.hom p hp sq
    ((L((e.inv)^*[ModuleCat.{u + 1} Λ])).obj K)
  rw [derivedUpperStarLowerStarAdjunction_unit_app_leftDerivedUpperStar_inv Λ e K, ← hu] at hEx
  exact comp_eq_of_baseChange_section (Lu := L((𝟙 S)^*[ModuleCat.{u + 1} Λ]))
    (R1 := R(𝟙 S)_![ModuleCat.{u + 1} Λ]) (Rep := R(e.hom ≫ p)_![ModuleCat.{u + 1} Λ])
    (Rp := R(p)_![ModuleCat.{u + 1} Λ]) (Rex := R(e.hom)_![ModuleCat.{u + 1} Λ])
    (Res := R((e.hom)_*[ModuleCat.{u + 1} Λ])) (Linv := L((e.inv)^*[ModuleCat.{u + 1} Λ]))
    (Le := L((e.hom)^*[ModuleCat.{u + 1} Λ])) (leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) S)
    (rightDerivedLowerShriekIdIso (ModuleCat.{u + 1} Λ) S) (rightDerivedLowerShriekCompIso Λ e.hom p)
    (rightDerivedLowerShriekCongrIso Λ hp)
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) e.hom)
    (rightDerivedLowerStarIsoLeftDerivedUpperStarInv (ModuleCat.{u + 1} Λ) e) K u _ hEx

/-- **The identification `Le^* Rp^! ≅ 𝟭` for a section `e` of `p` which is an isomorphism**: the
composite `Le^* Rp^! ≅ Re^! Rp^! ≅ R(e ≫ p)^! = R(𝟙)^! ≅ 𝟭` is the exceptional base change map
of the square `e ≫ p = 𝟙 ≫ 𝟙` followed by `R(𝟙)^! L(𝟙)^* ≅ R(𝟙)^! ≅ 𝟭`. -/
lemma rightDerivedUpperShriekIsoOfIso_comp_eq_baseChangeMap
    (K : _root_.DerivedCategory (Sheaf S.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (rightDerivedUpperShriekIsoOfIso Λ e).inv.app ((R(p)^![Λ]).obj K) ≫
        (rightDerivedUpperShriekCompIso Λ e.hom p).inv.app K ≫
        (rightDerivedUpperShriekIsoOfEq (Λ := Λ) hp).hom.app K ≫
        (rightDerivedUpperShriekIdIso Λ S).hom.app K =
      (rightDerivedUpperShriekBaseChangeMap Λ sq).app K ≫
        (R(𝟙 S)^![Λ]).map ((leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) S).hom.app K) ≫
        (rightDerivedUpperShriekIdIso Λ S).hom.app K := by
  rw [rightDerivedUpperShriekIdIso_eq, rightDerivedUpperShriekIsoOfEq_hom_app_comp_rightAdjointUniq]
  have hθ : rightDerivedUpperShriekIsoOfIso Λ e =
      ((rightDerivedUpperShriekAdjunction Λ e.hom).ofNatIsoLeft
        (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) e.hom ≪≫
          rightDerivedLowerStarIsoLeftDerivedUpperStarInv (ModuleCat.{u + 1} Λ) e)).rightAdjointUniq
      (Adjunction.ofNatIsoRight (H := L((e.inv)^*[ModuleCat.{u + 1} Λ]))
        (G := L((e.hom)^*[ModuleCat.{u + 1} Λ]))
        (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) e.inv)
        (rightDerivedLowerStarIsoLeftDerivedUpperStarInv (ModuleCat.{u + 1} Λ) e.symm)) := rfl
  have hρ : rightDerivedUpperShriekCompIso Λ e.hom p =
      ((rightDerivedUpperShriekAdjunction _ (e.hom ≫ p)).ofNatIsoLeft
        (rightDerivedLowerShriekCompIso Λ e.hom p)).rightAdjointUniq
      ((rightDerivedUpperShriekAdjunction _ e.hom).comp (rightDerivedUpperShriekAdjunction _ p)) :=
    rfl
  have := isIso_rightDerivedLowerShriekBaseChangeMap Λ sq
  rw [hθ, hρ]
  exact Adjunction.rightAdjointUniq_ofNatIsoLeft_comp_eq_mateEquiv_inv
    (rightDerivedUpperShriekAdjunction Λ e.hom)
    (Adjunction.ofNatIsoRight (H := L((e.inv)^*[ModuleCat.{u + 1} Λ]))
      (G := L((e.hom)^*[ModuleCat.{u + 1} Λ]))
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) e.inv)
      (rightDerivedLowerStarIsoLeftDerivedUpperStarInv (ModuleCat.{u + 1} Λ) e.symm))
    (rightDerivedUpperShriekAdjunction Λ p) (rightDerivedUpperShriekAdjunction Λ (e.hom ≫ p))
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) e.hom ≪≫
      rightDerivedLowerStarIsoLeftDerivedUpperStarInv (ModuleCat.{u + 1} Λ) e)
    (rightDerivedLowerShriekCompIso Λ e.hom p)
    (rightDerivedLowerShriekCongrIso Λ hp ≪≫ rightDerivedLowerShriekIdIso _ S)
    (rightDerivedUpperShriekAdjunction Λ (𝟙 S)) (rightDerivedLowerShriekIdIso _ S)
    (leftDerivedUpperStarId _ S) (rightDerivedLowerShriekBaseChangeMap Λ sq) K
    ((leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) S).inv.app K ≫
      (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) e.hom e.inv (𝟙 S)
        e.hom_inv_id.symm).hom.app K)
    (derivedUpperStarLowerStarAdjunction_inv_ofNatIsoRight_unit_app Λ e K)
    (rightDerivedLowerShriekBaseChangeMap_app_leftDerivedUpperStar_inv Λ e p hp sq K)

end Section


section SectionHom

variable [Finite Λ] {S P : Scheme.{u}} (d : S ⟶ P) [IsIso d] (p : P ⟶ S) (hp : d ≫ p = 𝟙 S)
  [HasCompactification p] [QuasiCompact p]
  [HasCompactification (d ≫ p)] [QuasiCompact (d ≫ p)]
  [HasCompactification (𝟙 S ≫ 𝟙 S)] [QuasiCompact (𝟙 S ≫ 𝟙 S)]
  (sq : IsPullback d (𝟙 S) p (𝟙 S))

/-- `AlgebraicGeometry.Etale.rightDerivedUpperShriekIsoOfIso_comp_eq_baseChangeMap` for an
isomorphism given as a morphism `d` with `IsIso d`. -/
lemma rightDerivedUpperShriekIsoOfIso_asIso_comp_eq_baseChangeMap
    (K : _root_.DerivedCategory (Sheaf S.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (Iso.inv (X := R(d)^![Λ]) (Y := L((d)^*[ModuleCat.{u + 1} Λ]))
        (rightDerivedUpperShriekIsoOfIso Λ (asIso d))).app ((R(p)^![Λ]).obj K) ≫
        (rightDerivedUpperShriekCompIso Λ d p).inv.app K ≫
        (rightDerivedUpperShriekIsoOfEq (Λ := Λ) hp).hom.app K ≫
        (rightDerivedUpperShriekIdIso Λ S).hom.app K =
      (rightDerivedUpperShriekBaseChangeMap Λ sq).app K ≫
        (R(𝟙 S)^![Λ]).map ((leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) S).hom.app K) ≫
        (rightDerivedUpperShriekIdIso Λ S).hom.app K := by
  have : HasCompactification ((asIso d).hom ≫ p) := inferInstanceAs (HasCompactification (d ≫ p))
  have : QuasiCompact ((asIso d).hom ≫ p) := inferInstanceAs (QuasiCompact (d ≫ p))
  set_option maxRecDepth 10000 in
  exact rightDerivedUpperShriekIsoOfIso_comp_eq_baseChangeMap Λ (asIso d) p hp sq K

end SectionHom

end AlgebraicGeometry.Etale
