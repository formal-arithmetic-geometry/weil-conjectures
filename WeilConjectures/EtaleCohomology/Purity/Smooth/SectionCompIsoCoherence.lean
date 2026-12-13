/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.Purity.Smooth.DiagonalOrientationSection
public import WeilConjectures.EtaleCohomology.Purity.Smooth.IdentitySquareBaseChange
public import WeilConjectures.EtaleCohomology.Purity.Smooth.NestedSectionForgetSupports
public import WeilConjectures.EtaleCohomology.Purity.Smooth.Trace
public import WeilConjectures.SixFunctors.Etale.Derived.LowerShriekBaseChangeIsoMate
public import WeilConjectures.SixFunctors.Etale.Derived.WeilOperations

/-!
# Composition isomorphisms along a section through an isomorphism

Let `s : V ⟶ X` be a closed immersion and `p : X ⟶ Y` such that `e = s ≫ p` is an isomorphism, and
let `g : X ⟶ V` be a retraction of `s` with `g ≫ e = p`. This file identifies the composite

`Λ_V ≅ Rs^! ω_g ≅ Rs^! ω_p ≅ Re^! Λ_Y`

of the composition isomorphism `Rs^! ω_g ≅ Λ_V`
(`AlgebraicGeometry.Etale.rightDerivedUpperShriekDualizingComplexIsoOfCompEqId`), the base change
identification `ω_g ≅ ω_p` (`AlgebraicGeometry.Etale.dualizingComplexSectionCompMap`) and the
composition isomorphism `Rs^! Rp^! ≅ Re^!`, with the transpose of the canonical identification
`Λ_Y ≅ Re_* Λ_V ≅ Re_! Λ_V`.

## Main statements

- `AlgebraicGeometry.Etale.rightDerivedUpperShriekDualizingComplexIsoOfCompEqId_inv_transpose`:
  the transpose of `Λ_V ≅ Rs^! ω_g` is the composition isomorphism `Rg_! Rs_! ≅ R(𝟙)_! ≅ 𝟭`.
- `AlgebraicGeometry.Etale.unit_comp_counit_rightDerivedUpperShriekDualizingComplexIsoOfCompEqId_inv`:
  the composite `Λ_V ≅ Rs^! ω_g ≅ Rs^! ω_p ≅ Re^! Λ_Y` is the transpose of `Λ_Y ≅ Re_! Λ_V`.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Functor

namespace CategoryTheory

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]

/-- The transpose of the inverse of the conjugate of a composition isomorphism `c : F ≅ Fs ⋙ Fg`
with `F ≅ 𝟭`, read through the induced `G ≅ 𝟭` of the right adjoint of `F`: it is `c⁻¹`
followed by `F ≅ 𝟭`. -/
lemma Adjunction.map_comp_counit_conjugateIsoEquiv_inv_app {Fs : C ⥤ D} {Gs : D ⥤ C}
    {Fg : D ⥤ C} {Gg : C ⥤ D} {F G : C ⥤ C} (adjS : Fs ⊣ Gs) (adjG : Fg ⊣ Gg) (adj : F ⊣ G)
    (c : F ≅ Fs ⋙ Fg) (e : F ≅ 𝟭 C) (Z : C) :
    Fg.map (Fs.map (((conjugateIsoEquiv (adjS.comp adjG) adj c).app Z ≪≫
        (adj.rightAdjointUniq (Adjunction.id.ofNatIsoLeft e.symm)).app Z).inv) ≫
          adjS.counit.app (Gg.obj Z)) ≫ adjG.counit.app Z =
      c.inv.app Z ≫ e.hom.app Z := by
  have h₁ : F.map ((conjugateIsoEquiv (adjS.comp adjG) adj c).hom.app Z) ≫ adj.counit.app Z =
      c.hom.app _ ≫ Fg.map (adjS.counit.app (Gg.obj Z)) ≫ adjG.counit.app Z := by
    rw [conjugateIsoEquiv_apply_hom, conjugateEquiv_counit, Adjunction.comp_counit_app]
    rfl
  have h₂ := Adjunction.rightAdjointUniq_ofNatIsoLeft_id_hom_app_counit adj e Z
  have hn := c.hom.naturality (((conjugateIsoEquiv (adjS.comp adjG) adj c).app Z ≪≫
        (adj.rightAdjointUniq (Adjunction.id.ofNatIsoLeft e.symm)).app Z).inv)
  simp only [Functor.comp_map, Functor.id_obj, Functor.comp_obj] at hn
  rw [← cancel_epi (c.hom.app Z), Iso.hom_inv_id_app_assoc, Functor.map_comp]
  simp only [Category.assoc]
  rw [← reassoc_of% hn, ← h₁, ← F.map_comp_assoc]
  simp only [Iso.trans_inv, Iso.app_inv, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  rw [← h₂, ← F.map_comp_assoc, Iso.inv_hom_id_app]
  simp
end CategoryTheory

namespace AlgebraicGeometry.Etale

open Scheme

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ]

/-- **The transpose of the composition isomorphism of a section.** For a section `s` of `g`,
the transpose under `Rs_! ⋙ Rg_! ⊣ Rg^! ⋙ Rs^!` of `Λ_B ≅ Rs^! ω_g`
(`AlgebraicGeometry.Etale.rightDerivedUpperShriekDualizingComplexIsoOfCompEqId`) is the inverse of
the composition isomorphism `R(𝟙)_! ≅ Rs_! ⋙ Rg_!` followed by `R(𝟙)_! ≅ 𝟭`. -/
lemma rightDerivedUpperShriekDualizingComplexIsoOfCompEqId_inv_transpose {V B : Scheme.{u}}
    (g : V ⟶ B) [HasCompactification g] (s : B ⟶ V) [HasCompactification s]
    (hs : s ≫ g = 𝟙 B) :
    (R(g)_![ModuleCat.{u + 1} Λ]).map ((R(s)_![ModuleCat.{u + 1} Λ]).map
        (rightDerivedUpperShriekDualizingComplexIsoOfCompEqId Λ g s hs).inv ≫
          (rightDerivedUpperShriekAdjunction Λ s).counit.app (dualizingComplex Λ g)) ≫
      (rightDerivedUpperShriekAdjunction Λ g).counit.app (constantComplex Λ B) =
    (rightDerivedLowerShriekCompIsoOfEq Λ s g (𝟙 B) hs).inv.app (constantComplex Λ B) ≫
      (rightDerivedLowerShriekIdIso (ModuleCat.{u + 1} Λ) B).hom.app (constantComplex Λ B) := by
  unfold rightDerivedUpperShriekDualizingComplexIsoOfCompEqId rightDerivedUpperShriekIdIso
  exact Adjunction.map_comp_counit_conjugateIsoEquiv_inv_app (rightDerivedUpperShriekAdjunction Λ s)
    (rightDerivedUpperShriekAdjunction Λ g) (rightDerivedUpperShriekAdjunction Λ (𝟙 B))
    (rightDerivedLowerShriekCompIsoOfEq Λ s g (𝟙 B) hs)
    (rightDerivedLowerShriekIdIso (ModuleCat.{u + 1} Λ) B) (constantComplex Λ B)



section Identity

variable {X : Scheme.{u}}

omit [Finite Λ] in
/-- The unit of `L(𝟙)^* ⊣ R(𝟙)_*`, followed by `R(𝟙)_* ≅ 𝟭`, is the inverse of `L(𝟙)^* ≅ 𝟭`. -/
lemma derivedUpperStarLowerStarAdjunction_id_unit_app_comp
    (K : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) (𝟙 X)).unit.app K ≫
        (rightDerivedLowerStarIdNatIso Λ X).hom.app ((L((𝟙 X)^*[ModuleCat.{u + 1} Λ])).obj K) =
      (leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) X).inv.app K := by
  have hn := (leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) X).hom.naturality
    ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) (𝟙 X)).unit.app K)
  simp only [Functor.id_map] at hn
  rw [← cancel_epi ((leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) X).hom.app K),
    Iso.hom_inv_id_app, ← reassoc_of% hn, ← derivedUpperStarLowerStarAdjunction_id_counit_app]
  exact (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) (𝟙 X)).left_triangle_components K

end Identity
section Retraction

variable {V X Y : Scheme.{u}} (s : V ⟶ X) (g : X ⟶ V) (p : X ⟶ Y) (hs : s ≫ g = 𝟙 V)
  (hg : g ≫ s ≫ p = p) [HasCompactification s] [HasCompactification g] [HasCompactification p]
  [HasCompactification (s ≫ p)] [QuasiCompact s] [QuasiCompact g] [QuasiCompact p]
  [QuasiCompact (s ≫ p)]

omit [QuasiCompact s] [QuasiCompact p] [QuasiCompact (s ≫ p)] in
/-- The counit of `R(s ≫ p)_! ⊣ R(s ≫ p)^!` on `x ∘ Rs^!(m)`, read through a composition
isomorphism `α : R(s ≫ p)_! ≅ Rs_! ⋙ Rp_!` and its conjugate
(`AlgebraicGeometry.Etale.rightDerivedUpperShriekCompIsoOfLowerShriek`), is the counit of
`Rp_! ⊣ Rp^!` on `m` after the counit of `Rs_! ⊣ Rs^!` on `x`. -/
lemma rightDerivedLowerShriekCompIso_hom_app_comp_counit_comp_counit
    (α : R(s ≫ p)_![ModuleCat.{u + 1} Λ] ≅
      R(s)_![ModuleCat.{u + 1} Λ] ⋙ R(p)_![ModuleCat.{u + 1} Λ])
    {A : _root_.DerivedCategory (Sheaf V.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    {T : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    {K : _root_.DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (x : A ⟶ (R(s)^![Λ]).obj T) (m : T ⟶ (R(p)^![Λ]).obj K) :
    α.hom.app A ≫ (R(p)_![ModuleCat.{u + 1} Λ]).map
        ((R(s)_![ModuleCat.{u + 1} Λ]).map x ≫
          (rightDerivedUpperShriekAdjunction Λ s).counit.app T) ≫
      (R(p)_![ModuleCat.{u + 1} Λ]).map m ≫ (rightDerivedUpperShriekAdjunction Λ p).counit.app K =
    (R(s ≫ p)_![ModuleCat.{u + 1} Λ]).map
        (x ≫ (R(s)^![Λ]).map m ≫ (rightDerivedUpperShriekCompIsoOfLowerShriek Λ s p α).hom.app K) ≫
      (rightDerivedUpperShriekAdjunction Λ (s ≫ p)).counit.app K := by
  have hε := (rightDerivedUpperShriekAdjunction Λ s).counit.naturality m
  simp only [Functor.comp_map, Functor.id_map] at hε
  have hα := α.hom.naturality (x ≫ (R(s)^![Λ]).map m)
  simp only [Functor.comp_map] at hα
  simp only [Functor.map_comp, Category.assoc]
  rw [rightDerivedUpperShriekCompIsoOfLowerShriek_hom_app_counit,
    ← Category.assoc ((R(s ≫ p)_![ModuleCat.{u + 1} Λ]).map x), ← Functor.map_comp, reassoc_of% hα]
  simp only [Functor.map_comp, Category.assoc]
  rw [← Functor.map_comp_assoc (R(p)_![ModuleCat.{u + 1} Λ])
    ((R(s)_![ModuleCat.{u + 1} Λ]).map ((R(s)^![Λ]).map m)), hε, Functor.map_comp, Category.assoc]


/-- **The composition isomorphisms along `s ≫ g = 𝟙` and `g ≫ e = p` cancel.** For `e = s ≫ p`,
the composite
`R(e)_! ≅ Rp_! Rs_! ≅ Re_! Rg_! Rs_! ≅ Re_! R(𝟙)_! ≅ Re_!`
of the composition isomorphisms and of `R(𝟙)_! ≅ 𝟭` is the identity. -/
lemma rightDerivedLowerShriekCompIso_hom_app_comp_compIsoOfEq_retraction
    (P : _root_.DerivedCategory (Sheaf V.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (rightDerivedLowerShriekCompIso Λ s p).hom.app P ≫
      (rightDerivedLowerShriekCompIsoOfEq Λ g (s ≫ p) p hg).hom.app
        ((R(s)_![ModuleCat.{u + 1} Λ]).obj P) ≫
      (R(s ≫ p)_![ModuleCat.{u + 1} Λ]).map
        ((rightDerivedLowerShriekCompIsoOfEq Λ s g (𝟙 V) hs).inv.app P ≫
          (rightDerivedLowerShriekIdIso (ModuleCat.{u + 1} Λ) V).hom.app P) = 𝟙 _ := by
  have h := rightDerivedLowerShriekCompIsoOfEq_assoc_hom_app (Λ := Λ) s g (s ≫ p) p (s ≫ p) (𝟙 V)
    rfl hg hs (Category.id_comp _) P
  have hα := rightDerivedLowerShriekCompIsoOfEq_hom_app_eq (Λ := Λ) s p (s ≫ p) rfl P
  rw [rightDerivedLowerShriekCongrIso_hom_app_self, Category.id_comp] at hα
  rw [← hα, reassoc_of% h.symm, ← Functor.map_comp, Iso.hom_inv_id_app_assoc]
  exact rightDerivedLowerShriekCompIsoOfEq_id_left_hom_app (Λ := Λ) (s ≫ p) P


omit [HasCompactification s] [QuasiCompact s] [QuasiCompact g] [QuasiCompact (s ≫ p)] in
/-- The pullback part of the compact-support base change along `𝟙 ≫ p = g ≫ e`: through
`c₂ : Rp_! ≅ Rg_! ⋙ Re_!`, the composite `Rp_! ⟶ Rp_! R(𝟙)_* L(𝟙)^* ≅ Rp_! R(𝟙)_! L(𝟙)^* ≅
R(𝟙 ≫ p)_! L(𝟙)^* = R(g ≫ e)_! L(𝟙)^* ≅ Re_! Rg_! L(𝟙)^*` is `Re_! Rg_!` of `𝟭 ≅ L(𝟙)^*`. -/
lemma rightDerivedLowerShriekCompIsoOfEq_hom_app_comp_map_map_leftDerivedUpperStarId_inv
    [HasCompactification (𝟙 X ≫ p)] [QuasiCompact (𝟙 X ≫ p)] [HasCompactification (g ≫ s ≫ p)]
    [QuasiCompact (g ≫ s ≫ p)] (w : 𝟙 X ≫ p = g ≫ s ≫ p)
    (K : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (rightDerivedLowerShriekCompIsoOfEq Λ g (s ≫ p) p hg).hom.app K ≫
        (R(s ≫ p)_![ModuleCat.{u + 1} Λ]).map ((R(g)_![ModuleCat.{u + 1} Λ]).map
          ((leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) X).inv.app K)) =
      (R(p)_![ModuleCat.{u + 1} Λ]).map
          ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) (𝟙 X)).unit.app K) ≫
        (R(p)_![ModuleCat.{u + 1} Λ]).map
          ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) (𝟙 X)).inv.app
            ((L((𝟙 X)^*[ModuleCat.{u + 1} Λ])).obj K)) ≫
        (rightDerivedLowerShriekCompIso Λ (𝟙 X) p).inv.app
          ((L((𝟙 X)^*[ModuleCat.{u + 1} Λ])).obj K) ≫
        (rightDerivedLowerShriekCongrIso Λ w).hom.app ((L((𝟙 X)^*[ModuleCat.{u + 1} Λ])).obj K) ≫
        (rightDerivedLowerShriekCompIso Λ g (s ≫ p)).hom.app
          ((L((𝟙 X)^*[ModuleCat.{u + 1} Λ])).obj K) := by
  have hid := rightDerivedLowerShriekCompIso_id_left_hom_app Λ p
    ((L((𝟙 X)^*[ModuleCat.{u + 1} Λ])).obj K)
  have hinv : (rightDerivedLowerShriekCompIso Λ (𝟙 X) p).inv.app
        ((L((𝟙 X)^*[ModuleCat.{u + 1} Λ])).obj K) =
      (R(p)_![ModuleCat.{u + 1} Λ]).map
          ((rightDerivedLowerShriekIdIso (ModuleCat.{u + 1} Λ) X).hom.app
            ((L((𝟙 X)^*[ModuleCat.{u + 1} Λ])).obj K)) ≫
      (rightDerivedLowerShriekCongrIso Λ (Category.id_comp p)).inv.app
        ((L((𝟙 X)^*[ModuleCat.{u + 1} Λ])).obj K) := by
    rw [← cancel_epi ((rightDerivedLowerShriekCompIso Λ (𝟙 X) p).hom.app _), Iso.hom_inv_id_app,
      reassoc_of% hid]
    exact (Iso.hom_inv_id_app _ _).symm
  have hu := derivedUpperStarLowerStarAdjunction_id_unit_app_comp Λ K
  have hc₁ := (rightDerivedLowerShriekCongrIso Λ hg.symm).hom.naturality
    ((leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) X).inv.app K)
  have hc₂ := (rightDerivedLowerShriekCompIso Λ g (s ≫ p)).hom.naturality
    ((leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) X).inv.app K)
  simp only [Functor.comp_map, Functor.id_obj] at hc₁ hc₂
  rw [rightDerivedLowerShriekCompIsoOfEq_hom_app_eq (Λ := Λ), Category.assoc, ← hc₂,
    ← reassoc_of% hc₁, hinv, Category.assoc, rightDerivedLowerShriekCongrIso_inv]
  rw [rightDerivedLowerShriekCongrIso_hom_app_trans_assoc]
  have hI : rightDerivedLowerShriekIdIso (ModuleCat.{u + 1} Λ) X =
      rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) (𝟙 X) ≪≫
        rightDerivedLowerStarIdNatIso Λ X := rfl
  rw [hI, Iso.trans_hom, NatTrans.comp_app, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  rw [hu]


omit [HasCompactification s] [QuasiCompact s] [QuasiCompact (s ≫ p)] in
/-- **The compact-support base change along `𝟙 ≫ p = g ≫ e`**, for `e = s ≫ p` an isomorphism:
through `c₂ : Rp_! ≅ Rg_! ⋙ Re_!` and `L(𝟙)^* ≅ 𝟭`, the inverse of
`Ex_! : Le^* Rp_! ≅ Rg_! L(𝟙)^*` is the unit of `Le^* ⊣ Re_*` read through `Re_! ≅ Re_*`. -/
lemma rightDerivedLowerShriekCompIsoOfEq_hom_app_comp_map_baseChangeNatIso_inv [IsIso (s ≫ p)]
    (K : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (rightDerivedLowerShriekCompIsoOfEq Λ g (s ≫ p) p hg).hom.app K ≫
        (R(s ≫ p)_![ModuleCat.{u + 1} Λ]).map ((R(g)_![ModuleCat.{u + 1} Λ]).map
          ((leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) X).inv.app K) ≫
          (rightDerivedLowerShriekBaseChangeNatIso Λ (isPullback_id_sectionComp p hg)).inv.app K) =
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) (s ≫ p)).unit.app
          ((R(p)_![ModuleCat.{u + 1} Λ]).obj K) ≫
        inv ((compactificationForgetSupports (ModuleCat.{u + 1} Λ)
          (HasCompactification.compactification (s ≫ p))).app _) := by
  have : HasCompactification (𝟙 X ≫ p) := .of_eq (Category.id_comp p).symm
  have : QuasiCompact (𝟙 X ≫ p) := by rw [Category.id_comp]; infer_instance
  have : HasCompactification (g ≫ s ≫ p) := .of_eq hg.symm
  have : QuasiCompact (g ≫ s ≫ p) := by rw [hg]; infer_instance
  have U := unit_app_comp_map_rightDerivedLowerShriekBaseChangeMap_app Λ
    (isPullback_id_sectionComp p hg) K
  have h := rightDerivedLowerShriekCompIsoOfEq_hom_app_comp_map_map_leftDerivedUpperStarId_inv Λ
    s g p hg (isPullback_id_sectionComp p hg).w K
  rw [rightDerivedLowerShriekIsoRightDerivedLowerStar_hom_eq_compactificationForgetSupports] at U
  have hFS : (R(s ≫ p)_![ModuleCat.{u + 1} Λ]).map
        ((rightDerivedLowerShriekBaseChangeNatIso Λ (isPullback_id_sectionComp p hg)).inv.app K) ≫
      (compactificationForgetSupports (ModuleCat.{u + 1} Λ)
        (HasCompactification.compactification (s ≫ p))).app
          ((L((s ≫ p)^*[ModuleCat.{u + 1} Λ])).obj ((R(p)_![ModuleCat.{u + 1} Λ]).obj K)) =
      (compactificationForgetSupports (ModuleCat.{u + 1} Λ)
        (HasCompactification.compactification (s ≫ p))).app
          ((R(g)_![ModuleCat.{u + 1} Λ]).obj ((L((𝟙 X)^*[ModuleCat.{u + 1} Λ])).obj K)) ≫
      (R((s ≫ p)_*[ModuleCat.{u + 1} Λ])).map
        ((rightDerivedLowerShriekBaseChangeNatIso Λ (isPullback_id_sectionComp p hg)).inv.app K) :=
    (compactificationForgetSupports (ModuleCat.{u + 1} Λ)
      (HasCompactification.compactification (s ≫ p))).naturality _
  have U' : (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) (s ≫ p)).unit.app
        ((R(p)_![ModuleCat.{u + 1} Λ]).obj K) ≫ (R((s ≫ p)_*[ModuleCat.{u + 1} Λ])).map
          ((rightDerivedLowerShriekBaseChangeNatIso Λ (isPullback_id_sectionComp p hg)).hom.app K) =
      _ := U
  rw [IsIso.eq_comp_inv, ← cancel_mono ((R((s ≫ p)_*[ModuleCat.{u + 1} Λ])).map
    ((rightDerivedLowerShriekBaseChangeNatIso Λ (isPullback_id_sectionComp p hg)).hom.app K)), U',
    Functor.map_comp]
  simp only [Category.assoc]
  rw [reassoc_of% hFS]
  rw [← Functor.map_comp, Iso.inv_hom_id_app]
  erw [CategoryTheory.Functor.map_id, Category.comp_id]
  erw [reassoc_of% h]


omit [HasCompactification s] [QuasiCompact s] [QuasiCompact (s ≫ p)] in
/-- **The counit of `Rp_! ⊣ Rp^!` through the retraction.** For `e = s ≫ p` an isomorphism, the
counit `Rp_! ω_p ⟶ Λ_Y` followed by the canonical identification `ρ_e : Λ_Y ≅ Re_* Λ_V ≅ Re_! Λ_V`
is `c₂ : Rp_! ≅ Re_! Rg_!` followed by `Re_!` of the transpose of `ω_p ⟶ ω_g`
(`AlgebraicGeometry.Etale.dualizingComplexSectionCompMap`). -/
lemma counit_comp_unit_comp_eq_compIsoOfEq_retraction [IsIso (s ≫ p)] :
    (rightDerivedUpperShriekAdjunction Λ p).counit.app (constantComplex Λ Y) ≫
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) (s ≫ p)).unit.app
        (constantComplex Λ Y) ≫
      (R((s ≫ p)_*[ModuleCat.{u + 1} Λ])).map
        (leftDerivedUpperStarConstantComplexIso Λ (s ≫ p)).hom ≫
      inv ((compactificationForgetSupports (ModuleCat.{u + 1} Λ)
        (HasCompactification.compactification (s ≫ p))).app (constantComplex Λ V)) =
    (rightDerivedLowerShriekCompIsoOfEq Λ g (s ≫ p) p hg).hom.app (dualizingComplex Λ p) ≫
      (R(s ≫ p)_![ModuleCat.{u + 1} Λ]).map
        ((R(g)_![ModuleCat.{u + 1} Λ]).map (dualizingComplexSectionCompMap Λ p hg) ≫
          (rightDerivedUpperShriekAdjunction Λ g).counit.app (constantComplex Λ V)) := by
  have sq := isPullback_id_sectionComp p hg
  have hν : (R(g)_![ModuleCat.{u + 1} Λ]).map (dualizingComplexSectionCompMap Λ p hg) ≫
      (rightDerivedUpperShriekAdjunction Λ g).counit.app (constantComplex Λ V) =
      (R(g)_![ModuleCat.{u + 1} Λ]).map
          ((leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) X).inv.app (dualizingComplex Λ p)) ≫
        (rightDerivedLowerShriekBaseChangeNatIso Λ sq).inv.app (dualizingComplex Λ p) ≫
        (L((s ≫ p)^*[ModuleCat.{u + 1} Λ])).map
          ((rightDerivedUpperShriekAdjunction Λ p).counit.app (constantComplex Λ Y)) ≫
        (leftDerivedUpperStarConstantComplexIso Λ (s ≫ p)).hom := by
    have e₂ := map_rightDerivedUpperShriekBaseChangeMap_app_counit (Λ := Λ) sq (𝟙_ _)
    have e₃ := (rightDerivedUpperShriekAdjunction Λ g).counit.naturality
      (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) (s ≫ p)).hom
    simp only [Functor.comp_map, Functor.id_map] at e₃
    have e₁ : (R(g)_![ModuleCat.{u + 1} Λ]).map (dualizingComplexSectionCompMap Λ p hg) =
        (R(g)_![ModuleCat.{u + 1} Λ]).map
          ((leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) X).inv.app (dualizingComplex Λ p)) ≫
        (R(g)_![ModuleCat.{u + 1} Λ]).map ((rightDerivedUpperShriekBaseChangeMap Λ sq).app (𝟙_ _)) ≫
        (R(g)_![ModuleCat.{u + 1} Λ]).map ((R(g)^![Λ]).map
          (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) (s ≫ p)).hom) := by
      rw [← Functor.map_comp, ← Functor.map_comp]
      rfl
    rw [e₁, Category.assoc, Category.assoc]
    change _ ≫ _ ≫ _ ≫ (rightDerivedUpperShriekAdjunction Λ g).counit.app (𝟙_ _) = _
    rw [e₃, reassoc_of% e₂, leftDerivedUpperStarConstantComplexIso_hom]
    rfl
  have h₃ := rightDerivedLowerShriekCompIsoOfEq_hom_app_comp_map_baseChangeNatIso_inv Λ s g p hg
    (dualizingComplex Λ p)
  have hFS := (compactificationForgetSupports (ModuleCat.{u + 1} Λ)
    (HasCompactification.compactification (s ≫ p))).naturality
      ((L((s ≫ p)^*[ModuleCat.{u + 1} Λ])).map
          ((rightDerivedUpperShriekAdjunction Λ p).counit.app (constantComplex Λ Y)) ≫
        (leftDerivedUpperStarConstantComplexIso Λ (s ≫ p)).hom)
  have hu := (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) (s ≫ p)).unit.naturality
    ((rightDerivedUpperShriekAdjunction Λ p).counit.app (constantComplex Λ Y))
  simp only [Functor.comp_map, Functor.id_map] at hu
  rw [hν, ← Category.assoc ((R(g)_![ModuleCat.{u + 1} Λ]).map _), Functor.map_comp,
    reassoc_of% h₃, ← cancel_mono ((compactificationForgetSupports (ModuleCat.{u + 1} Λ)
      (HasCompactification.compactification (s ≫ p))).app (constantComplex Λ V))]
  simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  erw [hFS]
  erw [IsIso.inv_hom_id_assoc]
  rw [Functor.map_comp, reassoc_of% hu]
  rfl

/-- The formal assembly of
`AlgebraicGeometry.Etale.unit_comp_counit_rightDerivedUpperShriekDualizingComplexIsoOfCompEqId_inv`:
a composite `W` is the inverse of an isomorphism `ρ = ρ₁ ≫ ρ₂ ≫ ρ₃` as soon as `W ≫ ρ = 𝟙`, which
is computed through a natural isomorphism `c : Fp ≅ Fg ⋙ Fe`. -/
private lemma comp_map_comp_map_comp_eq_id {CV CX CY : Type*} [Category* CV] [Category* CX]
    [Category* CY] {Fs : CV ⥤ CX} {Fg : CX ⥤ CV} {Fp : CX ⥤ CY} {Fe : CV ⥤ CY}
    (c : Fp ≅ Fg ⋙ Fe) {L : CV} {ωg ωp : CX} {E E₁ E₂ : CY} (ρ₁ : E ⟶ E₁) (ρ₂ : E₁ ⟶ E₂)
    (ρ₃ : E₂ ⟶ Fe.obj L) [IsIso ρ₁] [IsIso ρ₂] [IsIso ρ₃]
    (a : Fe.obj L ⟶ Fp.obj (Fs.obj L)) (σ : Fs.obj L ⟶ ωg) (m : ωg ⟶ ωp) (n : ωp ⟶ ωg)
    (εp : Fp.obj ωp ⟶ E) (εg : Fg.obj ωg ⟶ L) (κ : Fg.obj (Fs.obj L) ⟶ L)
    (h₃ : εp ≫ ρ₁ ≫ ρ₂ ≫ ρ₃ = c.hom.app ωp ≫ Fe.map (Fg.map n ≫ εg)) (h₁ : Fg.map σ ≫ εg = κ)
    (h₂ : a ≫ c.hom.app (Fs.obj L) ≫ Fe.map κ = 𝟙 _) (hmn : m ≫ n = 𝟙 _) :
    ρ₁ ≫ ρ₂ ≫ ρ₃ ≫ a ≫ Fp.map σ ≫ Fp.map m ≫ εp = 𝟙 _ := by
  have hm := c.hom.naturality m
  have hσ := c.hom.naturality σ
  simp only [Functor.comp_map] at hm hσ
  have h : (a ≫ Fp.map σ ≫ Fp.map m ≫ εp) ≫ ρ₁ ≫ ρ₂ ≫ ρ₃ = 𝟙 _ := by
    simp only [Category.assoc]
    rw [h₃, reassoc_of% hm, ← Functor.map_comp, ← Functor.map_comp_assoc, hmn, Fg.map_id,
      Category.id_comp, reassoc_of% hσ, ← Functor.map_comp, h₁, h₂]
  rw [← cancel_mono (ρ₁ ≫ ρ₂ ≫ ρ₃)]
  simp only [Category.assoc] at h ⊢
  rw [h, Category.comp_id, Category.id_comp]

/-- **The composition isomorphisms along a retraction and the identification `Λ_Y ≅ Re_! Λ_V`.**
For a closed immersion `s` with `e = s ≫ p` an isomorphism and a retraction `g` of `s` with
`g ≫ e = p`, the counit of `Re_! ⊣ Re^!` sends the composite
`Λ_V ≅ Rs^! ω_g ≅ Rs^! ω_p ≅ Re^! Λ_Y`
of the composition isomorphism `Rs^! ω_g ≅ Λ_V`
(`AlgebraicGeometry.Etale.rightDerivedUpperShriekDualizingComplexIsoOfCompEqId`), the base change
identification `ω_g ≅ ω_p` (`AlgebraicGeometry.Etale.dualizingComplexSectionCompMap`) and the
composition isomorphism `Rs^! Rp^! ≅ Re^!`, read through `Λ_Y ≅ Re_* Λ_V ≅ Re_! Λ_V`, to `1`. -/
theorem unit_comp_counit_rightDerivedUpperShriekDualizingComplexIsoOfCompEqId_inv
    [IsIso (s ≫ p)] [IsIso (dualizingComplexSectionCompMap Λ p hg)] :
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) (s ≫ p)).unit.app
        (constantComplex Λ Y) ≫
      (R((s ≫ p)_*[ModuleCat.{u + 1} Λ])).map
        (leftDerivedUpperStarConstantComplexIso Λ (s ≫ p)).hom ≫
      inv ((compactificationForgetSupports (ModuleCat.{u + 1} Λ)
        (HasCompactification.compactification (s ≫ p))).app (constantComplex Λ V)) ≫
      (R(s ≫ p)_![ModuleCat.{u + 1} Λ]).map
        ((rightDerivedUpperShriekDualizingComplexIsoOfCompEqId Λ g s hs).inv ≫
          (R(s)^![Λ]).map (inv (dualizingComplexSectionCompMap Λ p hg)) ≫
          (rightDerivedUpperShriekCompIsoOfLowerShriek Λ s p
            (rightDerivedLowerShriekCompIso Λ s p)).hom.app (constantComplex Λ Y)) ≫
      (rightDerivedUpperShriekAdjunction Λ (s ≫ p)).counit.app (constantComplex Λ Y) = 𝟙 _ := by
  have : (L((s ≫ p)^*[ModuleCat.{u + 1} Λ])).IsEquivalence := inferInstance
  have hc := rightDerivedLowerShriekCompIso_hom_app_comp_counit_comp_counit Λ s p
    (K := constantComplex Λ Y)
    (rightDerivedLowerShriekCompIso Λ s p)
    (rightDerivedUpperShriekDualizingComplexIsoOfCompEqId Λ g s hs).inv
    (inv (dualizingComplexSectionCompMap Λ p hg))
  have h₁ := rightDerivedUpperShriekDualizingComplexIsoOfCompEqId_inv_transpose Λ g s hs
  have h₂ := rightDerivedLowerShriekCompIso_hom_app_comp_compIsoOfEq_retraction Λ s g p hs hg
    (constantComplex Λ V)
  have h₃ := counit_comp_unit_comp_eq_compIsoOfEq_retraction Λ s g p hg
  rw [← hc]
  exact comp_map_comp_map_comp_eq_id (rightDerivedLowerShriekCompIsoOfEq Λ g (s ≫ p) p hg) _ _ _
    _ _ _ _ _ _ _ h₃ h₁ h₂ (IsIso.inv_hom_id _)
end Retraction
end AlgebraicGeometry.Etale
