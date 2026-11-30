/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.EtaleTensorTraceBaseChange
public import WeilConjectures.EtaleCohomology.Purity.Smooth.SectionInvariantComp
public import WeilConjectures.EtaleCohomology.Purity.Smooth.CompositionBaseChange
public import WeilConjectures.EtaleCohomology.Purity.Smooth.SectionTwistShiftTransport
public import WeilConjectures.EtaleCohomology.Purity.Smooth.DiagonalPasteHoriz

/-!
# Compatibility of the canonical orientations with composition

For `f : X ⟶ Y` and `g : Y ⟶ Z` smooth separated of pure relative dimensions `d` and `e`, this
file proves that the canonical orientation of `f ≫ g`
(`AlgebraicGeometry.Etale.dualizingComplexTwistShiftIso`) is the tensor product of those of `f`
and of `g`, through the canonical tensor map of `f` and the composition isomorphism of the
exceptional inverse images (`AlgebraicGeometry.Etale.dualizingComplexTwistShiftIso_comp`), assuming
nested purity for sections of smooth morphisms
(`AlgebraicGeometry.Etale.rightDerivedUpperShriekTateObjectIsoOfSection_comp` and
`AlgebraicGeometry.Etale.rightDerivedUpperShriekDualizingComplexIsoOfCompEqId_comp`).

## Main statements

- `AlgebraicGeometry.Etale.dualizingComplexTensorMap_comp_baseChange`: the composite of the
  canonical tensor map and of the composition isomorphism commutes with base change.
- `AlgebraicGeometry.Etale.dualizingComplexTensorMap_comp_diagonal`: pulled back along the diagonal
  of `f ≫ g`, it is the corresponding map of `f` and `g`.
- `AlgebraicGeometry.Etale.dualizingComplexTwistShiftIso_comp`: the canonical orientations are
  compatible with composition.

## Implementation details

The diagonal `x : X ⟶ X ×_Z X` of `f ≫ g` is a section of the composite
`X ×_Z X ⟶ X ×_Z Y ⟶ X` of the base changes of `f` and `g`. It lies over the graph
`t = (𝟙, f) : X ⟶ X ×_Z Y`, the base change of the diagonal of `g` along `f`, and inside the fibre
`X ×_Y X` of `X ×_Z X ⟶ X ×_Z Y` over `t` it is the diagonal of `f`. The section invariant of a
composite section (`AlgebraicGeometry.Etale.sectionInvariantTwistShiftIsoOfSection_comp'`) and the
base change of section invariants
(`AlgebraicGeometry.Etale.sectionInvariantTwistShiftIsoOfSection_baseChange`) then reduce the claim
to formal compatibilities of the dualizing complexes, proved here for abstract cartesian squares.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

section Geometry

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- `X ×_Z X ⟶ X ×_Z Y`. -/
noncomputable abbrev compPullbackMap : pullback (f ≫ g) (f ≫ g) ⟶ pullback (f ≫ g) g :=
  pullback.map (f ≫ g) (f ≫ g) (f ≫ g) g (𝟙 X) f (𝟙 Z) (by simp) (by simp)

/-- `X ×_Y X ⟶ X ×_Z X`. -/
noncomputable abbrev pullbackMapComp : pullback f f ⟶ pullback (f ≫ g) (f ≫ g) :=
  pullback.map f f (f ≫ g) (f ≫ g) (𝟙 X) (𝟙 X) g (by simp) (by simp)

lemma isPullback_compPullbackMap :
    IsPullback (pullback.snd (f ≫ g) (f ≫ g)) (compPullbackMap f g) f
      (pullback.snd (f ≫ g) g) :=
  IsPullback.of_bot (by simpa using (IsPullback.of_hasPullback (f ≫ g) (f ≫ g)).flip)
    (by simp) (IsPullback.of_hasPullback (f ≫ g) g).flip

lemma compPullbackMap_fst : compPullbackMap f g ≫ pullback.fst (f ≫ g) g =
    pullback.fst (f ≫ g) (f ≫ g) := by simp

lemma isPullback_pullbackMapComp :
    IsPullback (pullbackMapComp f g) (pullback.fst f f) (compPullbackMap f g)
      (pullback.lift (𝟙 X) f (by simp) : X ⟶ pullback (f ≫ g) g) :=
  IsPullback.of_right (by simpa using (IsPullback.of_hasPullback f f).flip)
    (by ext <;> simp) (isPullback_compPullbackMap f g)

end Geometry

end AlgebraicGeometry.Etale

namespace AlgebraicGeometry.Etale

open Scheme

attribute [local instance high] SymmetricCategory.toBraidedCategory
attribute [local instance] DerivedCategory.braidedCategory'

section Coherence

variable (R : Type (u + 1)) [CommRing R]

/-- The composite `Lt^* Lq^* ≅ Lx^* Lb^* Lq^* ≅ Lx^* La^* Lf^* ≅ Lf^*` through a section `x` of
`a` is the composition isomorphism of `t ≫ q = f`. -/
lemma leftDerivedUpperStarComp_derivedSquare_section_hom_app {X P Q Y : Scheme.{u}}
    {x : X ⟶ P} {b : P ⟶ Q} {t : X ⟶ Q} {q : Q ⟶ Y} {a : P ⟶ X} {f : X ⟶ Y}
    (hxt : x ≫ b = t) (htq : t ≫ q = f) (hxa : x ≫ a = 𝟙 X) (sq : CommSq a b f q)
    (K : _root_.DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} R))) :
    (leftDerivedUpperStarComp _ x b t hxt.symm).hom.app (L((q)^*[ModuleCat.{u + 1} R]).obj K) ≫
      L((x)^*[ModuleCat.{u + 1} R]).map ((derivedSquareUpperStarIso _ sq).hom.app K) ≫
      (leftDerivedUpperStarCompSectionIso _ x a hxa).hom.app
        (L((f)^*[ModuleCat.{u + 1} R]).obj K) =
    (leftDerivedUpperStarComp _ t q f htq.symm).inv.app K := by
  simp only [derivedSquareUpperStarIso, leftDerivedUpperStarCompSectionIso, Iso.trans_hom,
    Iso.symm_hom, NatTrans.comp_app, Functor.map_comp, Category.assoc]
  rw [leftDerivedUpperStarComp_hom_app_map_leftDerivedUpperStarComp_inv_app_assoc _ x b q t
    (a ≫ f) f hxt.symm sq.w htq.symm,
    leftDerivedUpperStarComp_assoc'_app_assoc _ x a f (𝟙 X) (a ≫ f) f hxa.symm rfl
      (Category.id_comp f).symm,
    Iso.hom_inv_id_app_assoc, leftDerivedUpperStarComp_id_left_hom_app, Category.comp_id]

/-- The composite `Lt^* Lm^* Lp^* ≅ Lf^* LΔ^* Lp^* ≅ Lf^*` through a section `Δ` of `p` is
`Lt^*` of `Lm^* Lp^* ≅ Lq^*` followed by the composition isomorphism of `t ≫ q = f`. -/
lemma derivedSquareUpperStarIso_section_hom_app {X Q Y Y₂ : Scheme.{u}}
    {t : X ⟶ Q} {m : Q ⟶ Y₂} {Δ : Y ⟶ Y₂} {p : Y₂ ⟶ Y} {q : Q ⟶ Y} {f : X ⟶ Y}
    (hm : m ≫ p = q) (htq : t ≫ q = f) (hΔ : Δ ≫ p = 𝟙 Y) (sq : CommSq f t Δ m)
    (K : _root_.DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} R))) :
    (derivedSquareUpperStarIso _ sq).hom.app (L((p)^*[ModuleCat.{u + 1} R]).obj K) ≫
      L((f)^*[ModuleCat.{u + 1} R]).map
        ((leftDerivedUpperStarCompSectionIso _ Δ p hΔ).hom.app K) =
    L((t)^*[ModuleCat.{u + 1} R]).map ((leftDerivedUpperStarComp _ m p q hm.symm).inv.app K) ≫
      (leftDerivedUpperStarComp _ t q f htq.symm).inv.app K := by
  rw [← cancel_epi (L((t)^*[ModuleCat.{u + 1} R]).map
    ((leftDerivedUpperStarComp _ m p q hm.symm).hom.app K))]
  simp only [derivedSquareUpperStarIso, leftDerivedUpperStarCompSectionIso, Iso.trans_hom,
    Iso.symm_hom, NatTrans.comp_app, Functor.map_comp, Category.assoc]
  rw [map_leftDerivedUpperStarComp_hom_app_leftDerivedUpperStarComp_inv_app_assoc _ t m p
    (f ≫ Δ) q f sq.w hm.symm (by rw [Category.assoc, hΔ, Category.comp_id]),
    ← leftDerivedUpperStarComp_assoc'_app_assoc _ f Δ p (f ≫ Δ) (𝟙 Y) f rfl hΔ.symm
      (by rw [Category.assoc, hΔ, Category.comp_id]),
    ← Functor.map_comp_assoc, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp,
    leftDerivedUpperStarComp_id_right_hom_app, Category.comp_id, ← Functor.map_comp_assoc,
    Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp]

end Coherence

section PasteHoriz

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ]
  {X X' X'' Y Y' Y'' : Scheme.{u}} {f : X ⟶ Y} {f' : X' ⟶ Y'} {f'' : X'' ⟶ Y''}
  {v : Y' ⟶ Y} {w : Y'' ⟶ Y'} {v' : X' ⟶ X} {w' : X'' ⟶ X'} {v₀' : X'' ⟶ X}
  [HasCompactification f] [HasCompactification f'] [HasCompactification f'']
  [QuasiCompact f'] [QuasiCompact f'']

/-- **Horizontal pasting of the base change maps of the dualizing complexes**. -/
lemma dualizingComplexBaseChangeMap_paste_horiz [QuasiCompact f]
    (sq₁ : IsPullback v' f' f v) (sq₂ : IsPullback w' f'' f' w)
    (sq₃ : IsPullback v₀' f'' f (w ≫ v)) (hv' : v₀' = w' ≫ v') :
    dualizingComplexBaseChangeMap Λ sq₃ =
      (leftDerivedUpperStarComp _ w' v' v₀' hv').hom.app (dualizingComplex Λ f) ≫
        (L((w')^*[ModuleCat.{u + 1} Λ])).map (dualizingComplexBaseChangeMap Λ sq₁) ≫
        dualizingComplexBaseChangeMap Λ sq₂ := by
  have hc := congrArg Iso.hom (leftDerivedUpperStarConstantComplexIso_comp Λ w v (w ≫ v) rfl)
  simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom] at hc
  have hn := (rightDerivedUpperShriekBaseChangeMap Λ sq₂).naturality
    (leftDerivedUpperStarConstantComplexIso Λ v).hom
  simp only [Functor.comp_map] at hn
  rw [dualizingComplexBaseChangeMap_eq, dualizingComplexBaseChangeMap_eq,
    dualizingComplexBaseChangeMap_eq,
    rightDerivedUpperShriekBaseChangeMap_paste_horiz sq₁ sq₂ sq₃ rfl hv', hc]
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% hn, ← Functor.map_comp_assoc, Iso.inv_hom_id_app]
  simp only [Functor.comp_obj, CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

end PasteHoriz

section Formal

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ]

/-- The base change map of dualizing complexes along an equality of the base-changed morphism. -/
lemma dualizingComplexBaseChangeMap_congr {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y}
    {f₁ f₂ : X' ⟶ Y'} {g' : X' ⟶ X} (h : f₁ = f₂) (sq₁ : IsPullback g' f₁ f g)
    (sq₂ : IsPullback g' f₂ f g) [HasCompactification f] [HasCompactification f₁]
    [HasCompactification f₂] [QuasiCompact f₁] [QuasiCompact f₂] :
    dualizingComplexBaseChangeMap Λ sq₁ ≫ eqToHom (by subst h; rfl) =
      dualizingComplexBaseChangeMap Λ sq₂ := by
  subst h
  simp

/-- The dualizing complex along an equality of morphisms. -/
lemma dualizingComplex_congr {X Y : Scheme.{u}} {f₁ f₂ : X ⟶ Y} (h : f₁ = f₂)
    [HasCompactification f₁] [HasCompactification f₂] :
    dualizingComplex Λ f₁ = dualizingComplex Λ f₂ := by
  subst h
  rfl

variable [HasTateTwist Λ]

omit [Finite Λ] [HasTateTwist Λ] in
/-- The monoidal computation behind
`AlgebraicGeometry.Etale.dualizingComplexTensorMap_comp_baseChange`. -/
private lemma dualizingComplexTensorMap_comp_baseChange_aux {C : Type*} [Category* C]
    [MonoidalCategory C] {S T0 T1 T2 T3 T4 W M M' M'' V R2 R1 : C}
    (LA : S ⟶ T2) (A : S ⟶ T0) (Cc : T0 ⟶ T2) (Dgf : T2 ⟶ T4) (B : T2 ⟶ T3)
    (U : T3 ⟶ T4)
    (Bf : T0 ⟶ T1) (Bg' : T1 ⟶ R2) (cL : R2 ⟶ T3) (RU : R2 ⟶ R1) (c1 : R1 ⟶ T4)
    (tiso : S ⟶ W ⊗ M) (Df : W ⟶ V) (κ : M ⟶ M') (Dg : M' ⟶ M'') (τL : V ⊗ M' ⟶ T1)
    (Dg' : T1 ⟶ R1) (τ1 : V ⊗ M'' ⟶ R1)
    (hL : LA = A ≫ Cc) (hgf : Dgf = B ≫ U) (h3 : Cc ≫ B = Bf ≫ Bg' ≫ cL)
    (hn : RU ≫ c1 = cL ≫ U) (h2 : A ≫ Bf = tiso ≫ Df ▷ M ≫ V ◁ κ ≫ τL)
    (hDg : Dg' = Bg' ≫ RU) (hτ : τL ≫ Dg' = V ◁ Dg ≫ τ1) :
    LA ≫ Dgf = tiso ≫ (Df ⊗ₘ (κ ≫ Dg)) ≫ τ1 ≫ c1 := by
  rw [hL, hgf, Category.assoc, reassoc_of% h3, ← hn, ← reassoc_of% hDg, reassoc_of% h2,
    reassoc_of% hτ, MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc]

/-- **Base change of the composition of the canonical tensor maps**: for stacked cartesian squares
`sqf` and `sqg`, the base change of `ω_f ⊗ᴸ Lf^* ω_g ⟶ Rf^! ω_g ≅ ω_{f ≫ g}` is the corresponding
map of the base-changed morphisms. -/
theorem dualizingComplexTensorMap_comp_baseChange
    {X Y Z P Q : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} {gQ : Q ⟶ X} {q₂ : Q ⟶ Y}
    {fP : P ⟶ Q} {p₂ : P ⟶ X} (sqf : IsPullback p₂ fP f q₂) (sqg : IsPullback q₂ gQ g (f ≫ g))
    (sqgf : IsPullback p₂ (fP ≫ gQ) (f ≫ g) (f ≫ g))
    [QuasiCompact f] [QuasiCompact (f ≫ g)] [QuasiCompact fP] [QuasiCompact gQ]
    [QuasiCompact (fP ≫ gQ)] [HasCompactification f] [HasCompactification g]
    [HasCompactification (f ≫ g)] [HasCompactification fP] [HasCompactification gQ]
    [HasCompactification (fP ≫ gQ)] :
    (L((p₂)^*[ModuleCat.{u + 1} Λ])).map (dualizingComplexTensorMap Λ f (dualizingComplex Λ g) ≫
        (rightDerivedUpperShriekCompIsoOfLowerShriek Λ f g
          (rightDerivedLowerShriekCompIso Λ f g)).hom.app (𝟙_ _)) ≫
      dualizingComplexBaseChangeMap Λ sqgf =
    (leftDerivedUpperStarTensorIso _ p₂ _ _).hom ≫
      (dualizingComplexBaseChangeMap Λ sqf ⊗ₘ
        (derivedSquareUpperStarIsoInvApp _ sqf.toCommSq _ ≫
          (L((fP)^*[ModuleCat.{u + 1} Λ])).map (dualizingComplexBaseChangeMap Λ sqg))) ≫
      dualizingComplexTensorMap Λ fP (dualizingComplex Λ gQ) ≫
      (rightDerivedUpperShriekCompIsoOfLowerShriek Λ fP gQ
        (rightDerivedLowerShriekCompIso Λ fP gQ)).hom.app (𝟙_ _) := by
  have h3 := rightDerivedUpperShriekCompIsoOfLowerShriek_baseChange Λ sqf sqg sqgf (𝟙_ _)
  have hn := (rightDerivedUpperShriekCompIsoOfLowerShriek Λ fP gQ
    (rightDerivedLowerShriekCompIso Λ fP gQ)).hom.naturality
    (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) (f ≫ g)).hom
  generalize rightDerivedUpperShriekCompIsoOfLowerShriek Λ fP gQ
    (rightDerivedLowerShriekCompIso Λ fP gQ) = c' at hn h3 ⊢
  exact dualizingComplexTensorMap_comp_baseChange_aux
    (hL := (L((p₂)^*[ModuleCat.{u + 1} Λ])).map_comp _ _) (hn := hn) (h3 := h3)
    (h2 := dualizingComplexTensorMap_baseChange sqf (dualizingComplex Λ g))
    (hτ := lowerShriekRightAdjointUnitTensorMap_naturality
      (rightDerivedUpperShriekAdjunction Λ fP) (dualizingComplexBaseChangeMap Λ sqg))
    (hgf := rfl) (hDg := (R(fP)^![Λ]).map_comp _ _)

section Diagonal

variable {X Y Z P Q Pt Y₂ : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
  {gQ : Q ⟶ X} {q₂ : Q ⟶ Y} {fP : P ⟶ Q} {p₂ : P ⟶ X}
  (sqf : IsPullback p₂ fP f q₂) (sqg : IsPullback q₂ gQ g (f ≫ g))
  (sqgf : IsPullback p₂ (fP ≫ gQ) (f ≫ g) (f ≫ g))
  {t : X ⟶ Q} (htq : t ≫ q₂ = f) {x : X ⟶ P} (hxt : x ≫ fP = t) (hxp : x ≫ p₂ = 𝟙 X)
  {j : Pt ⟶ P} {ft : Pt ⟶ X} (sq : IsPullback j ft fP t) {pf : Pt ⟶ X} (hpf : j ≫ p₂ = pf)
  (sqθf : IsPullback pf ft f f) {x' : X ⟶ Pt} (hx'j : x' ≫ j = x) (hx'p : x' ≫ pf = 𝟙 X)
  {p₁g p₂g : Y₂ ⟶ Y} (sqθg : IsPullback p₂g p₁g g g) {Δg : Y ⟶ Y₂} (hΔ : Δg ≫ p₂g = 𝟙 Y)
  {m : Q ⟶ Y₂} (sqm : IsPullback m gQ p₁g f) (hm : m ≫ p₂g = q₂) (hsq : IsPullback f t Δg m)
  [QuasiCompact f] [QuasiCompact g] [QuasiCompact (f ≫ g)] [QuasiCompact fP] [QuasiCompact gQ]
  [QuasiCompact (fP ≫ gQ)] [QuasiCompact ft] [QuasiCompact p₁g]
  [HasCompactification f] [HasCompactification g] [HasCompactification (f ≫ g)]
  [HasCompactification fP] [HasCompactification gQ] [HasCompactification (fP ≫ gQ)]
  [HasCompactification ft] [HasCompactification p₁g]

omit [HasTateTwist Λ] in
include htq hpf in
/-- Horizontal pasting of the dualizing complex base change maps. -/
lemma dualizingComplexBaseChangeMap_paste_horiz_fst :
    dualizingComplexBaseChangeMap Λ sqθf =
      (leftDerivedUpperStarComp _ j p₂ pf hpf.symm).hom.app (dualizingComplex Λ f) ≫
        (L((j)^*[ModuleCat.{u + 1} Λ])).map (dualizingComplexBaseChangeMap Λ sqf) ≫
        dualizingComplexBaseChangeMap Λ sq := by
  have hu := congrArg Iso.hom (leftDerivedUpperStarConstantComplexIso_comp Λ t q₂ f htq.symm)
  simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom] at hu
  have hn := (rightDerivedUpperShriekBaseChangeMap Λ sq).naturality
    (leftDerivedUpperStarConstantComplexIso Λ q₂).hom
  simp only [Functor.comp_map] at hn
  rw [dualizingComplexBaseChangeMap_eq, dualizingComplexBaseChangeMap_eq,
    dualizingComplexBaseChangeMap_eq,
    rightDerivedUpperShriekBaseChangeMap_paste_horiz sqf sq sqθf htq.symm hpf.symm]
  simp only [Category.assoc, Functor.map_comp]
  rw [reassoc_of% hn, hu, ← Functor.map_comp, Iso.inv_hom_id_app_assoc, Functor.map_comp]
  rfl

omit [Finite Λ] [HasTateTwist Λ] in
/-- The section isomorphisms `Lp^* ⋙ Ls^* ≅ 𝟭` are compatible with factoring the section
`x = x' ≫ j` and the projection `pf = j ≫ p₂`. -/
lemma leftDerivedUpperStarCompSectionIso_hom_app_comp
    (K : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (leftDerivedUpperStarComp _ x' j x hx'j.symm).inv.app
        ((L((p₂)^*[ModuleCat.{u + 1} Λ])).obj K) ≫
      (leftDerivedUpperStarCompSectionIso _ x p₂ hxp).hom.app K =
    (L((x')^*[ModuleCat.{u + 1} Λ])).map
        ((leftDerivedUpperStarComp _ j p₂ pf hpf.symm).inv.app K) ≫
      (leftDerivedUpperStarCompSectionIso _ x' pf hx'p).hom.app K := by
  simp only [leftDerivedUpperStarCompSectionIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app]
  rw [map_leftDerivedUpperStarComp_inv_app_leftDerivedUpperStarComp_inv_app_assoc _ x' j p₂ x pf
    (𝟙 X) hx'j.symm hpf.symm hxp.symm]

omit [HasTateTwist Λ] in
include htq hpf in
/-- The `f`-part of `AlgebraicGeometry.Etale.dualizingComplexTensorMap_comp_diagonal`. -/
lemma dualizingComplexBaseChangeMap_diagonal_fst
    [IsIso (dualizingComplexBaseChangeMap Λ sq)] [IsIso (dualizingComplexBaseChangeMap Λ sqf)]
    [IsIso (dualizingComplexBaseChangeMap Λ sqθf)] :
    (leftDerivedUpperStarComp _ x' j x hx'j.symm).inv.app (dualizingComplex Λ fP) ≫
      (L((x)^*[ModuleCat.{u + 1} Λ])).map (inv (dualizingComplexBaseChangeMap Λ sqf)) ≫
      (leftDerivedUpperStarCompSectionIso _ x p₂ hxp).hom.app (dualizingComplex Λ f) =
    (L((x')^*[ModuleCat.{u + 1} Λ])).map (dualizingComplexBaseChangeMap Λ sq) ≫
      (L((x')^*[ModuleCat.{u + 1} Λ])).map (inv (dualizingComplexBaseChangeMap Λ sqθf)) ≫
      (leftDerivedUpperStarCompSectionIso _ x' pf hx'p).hom.app (dualizingComplex Λ f) := by
  have h₁ : inv (dualizingComplexBaseChangeMap Λ sqθf) =
      inv (dualizingComplexBaseChangeMap Λ sq) ≫
        (L((j)^*[ModuleCat.{u + 1} Λ])).map (inv (dualizingComplexBaseChangeMap Λ sqf)) ≫
        (leftDerivedUpperStarComp _ j p₂ pf hpf.symm).inv.app (dualizingComplex Λ f) := by
    refine IsIso.inv_eq_of_hom_inv_id ?_
    rw [dualizingComplexBaseChangeMap_paste_horiz_fst sqf htq sq hpf sqθf]
    simp
  have h₂ := (leftDerivedUpperStarComp _ x' j x hx'j.symm).inv.naturality
    (inv (dualizingComplexBaseChangeMap Λ sqf))
  simp only [Functor.comp_map] at h₂
  rw [← reassoc_of% h₂, leftDerivedUpperStarCompSectionIso_hom_app_comp hxp hpf hx'j hx'p,
    h₁]
  simp

omit [HasTateTwist Λ] [QuasiCompact f] [QuasiCompact (f ≫ g)] [QuasiCompact fP]
  [QuasiCompact (fP ≫ gQ)] [HasCompactification f] [HasCompactification (f ≫ g)]
  [HasCompactification fP] [HasCompactification (fP ≫ gQ)] in
include htq hm in
/-- The `g`-part of `AlgebraicGeometry.Etale.dualizingComplexTensorMap_comp_diagonal`. -/
lemma dualizingComplexBaseChangeMap_diagonal_snd
    [IsIso (dualizingComplexBaseChangeMap Λ sqg)] [IsIso (dualizingComplexBaseChangeMap Λ sqm)]
    [IsIso (dualizingComplexBaseChangeMap Λ sqθg)] :
    (leftDerivedUpperStarComp _ x fP t hxt.symm).hom.app (dualizingComplex Λ gQ) ≫
      (L((x)^*[ModuleCat.{u + 1} Λ])).map ((L((fP)^*[ModuleCat.{u + 1} Λ])).map
        (inv (dualizingComplexBaseChangeMap Λ sqg))) ≫
      (L((x)^*[ModuleCat.{u + 1} Λ])).map
        ((derivedSquareUpperStarIso _ sqf.toCommSq).hom.app (dualizingComplex Λ g)) ≫
      (leftDerivedUpperStarCompSectionIso _ x p₂ hxp).hom.app
        ((L((f)^*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ g)) =
    (L((t)^*[ModuleCat.{u + 1} Λ])).map (inv (dualizingComplexBaseChangeMap Λ sqm)) ≫
      (derivedSquareUpperStarIso _ hsq.toCommSq).hom.app (dualizingComplex Λ p₁g) ≫
      (L((f)^*[ModuleCat.{u + 1} Λ])).map
        ((L((Δg)^*[ModuleCat.{u + 1} Λ])).map (inv (dualizingComplexBaseChangeMap Λ sqθg)) ≫
          (leftDerivedUpperStarCompSectionIso _ Δg p₂g hΔ).hom.app (dualizingComplex Λ g)) := by
  have hp : dualizingComplexBaseChangeMap Λ sqg =
      (leftDerivedUpperStarComp _ m p₂g q₂ hm.symm).hom.app (dualizingComplex Λ g) ≫
        (L((m)^*[ModuleCat.{u + 1} Λ])).map (dualizingComplexBaseChangeMap Λ sqθg) ≫
        dualizingComplexBaseChangeMap Λ sqm :=
    dualizingComplexBaseChangeMap_paste_horiz sqθg sqm sqg hm.symm
  have hinv : inv (dualizingComplexBaseChangeMap Λ sqg) =
      inv (dualizingComplexBaseChangeMap Λ sqm) ≫
        (L((m)^*[ModuleCat.{u + 1} Λ])).map (inv (dualizingComplexBaseChangeMap Λ sqθg)) ≫
        (leftDerivedUpperStarComp _ m p₂g q₂ hm.symm).inv.app (dualizingComplex Λ g) := by
    simp [hp, Functor.map_inv]
  have nat₁ (K₁ K₂ : _root_.DerivedCategory (Sheaf Q.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
      (φ : K₁ ⟶ K₂) :
      (leftDerivedUpperStarComp _ x fP t hxt.symm).hom.app K₁ ≫
        (L((x)^*[ModuleCat.{u + 1} Λ])).map ((L((fP)^*[ModuleCat.{u + 1} Λ])).map φ) =
      (L((t)^*[ModuleCat.{u + 1} Λ])).map φ ≫
        (leftDerivedUpperStarComp _ x fP t hxt.symm).hom.app K₂ :=
    ((leftDerivedUpperStarComp _ x fP t hxt.symm).hom.naturality φ).symm
  have nat₂ (K₁ K₂ : _root_.DerivedCategory (Sheaf Y₂.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
      (φ : K₁ ⟶ K₂) :
      (derivedSquareUpperStarIso _ hsq.toCommSq).hom.app K₁ ≫
        (L((f)^*[ModuleCat.{u + 1} Λ])).map ((L((Δg)^*[ModuleCat.{u + 1} Λ])).map φ) =
      (L((t)^*[ModuleCat.{u + 1} Λ])).map ((L((m)^*[ModuleCat.{u + 1} Λ])).map φ) ≫
        (derivedSquareUpperStarIso _ hsq.toCommSq).hom.app K₂ :=
    ((derivedSquareUpperStarIso _ hsq.toCommSq).hom.naturality φ).symm
  rw [hinv, reassoc_of% nat₁, leftDerivedUpperStarComp_derivedSquare_section_hom_app _ hxt htq hxp
    sqf.toCommSq, Functor.map_comp L((f)^*[ModuleCat.{u + 1} Λ]), reassoc_of% nat₂,
    derivedSquareUpperStarIso_section_hom_app _ hm htq hΔ hsq.toCommSq]
  simp only [Functor.map_comp, Category.assoc]

/-- The formal part of `AlgebraicGeometry.Etale.dualizingComplexTensorMap_comp_diagonal`: a
monoidal pullback `F` along a section, with `G ⋙ F ≅ 𝟭`. -/
private lemma comp_diagonal_aux {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
    [MonoidalCategory D] (F : D ⥤ C) (G : C ⥤ D) (σ : G ⋙ F ≅ 𝟭 C) {S₁ S₂ : C} {M N E : D}
    {Mf Ng Ω : C} (A : S₁ ⟶ F.obj M) (B : S₂ ⟶ F.obj N) (μx : F.obj (M ⊗ N) ≅ F.obj M ⊗ F.obj N)
    (μx' : F.obj (G.obj Mf ⊗ G.obj Ng) ≅ F.obj (G.obj Mf) ⊗ F.obj (G.obj Ng))
    (μp : G.obj (Mf ⊗ Ng) ≅ G.obj Mf ⊗ G.obj Ng) (TP : M ⊗ N ⟶ E) (ε : E ⟶ G.obj Ω)
    (TX : Mf ⊗ Ng ⟶ Ω) (a : M ⟶ G.obj Mf) (w : N ⟶ G.obj Ng) {Da : S₁ ⟶ Mf} {Db : S₂ ⟶ Ng}
    (h₁ : TP ≫ ε = (a ⊗ₘ w) ≫ μp.inv ≫ G.map TX)
    (hT : F.map μp.inv ≫ σ.hom.app (Mf ⊗ Ng) = μx'.hom ≫ (σ.hom.app Mf ⊗ₘ σ.hom.app Ng))
    (hμ : F.map (a ⊗ₘ w) ≫ μx'.hom = μx.hom ≫ (F.map a ⊗ₘ F.map w))
    (hA : A ≫ F.map a ≫ σ.hom.app Mf = Da) (hB : B ≫ F.map w ≫ σ.hom.app Ng = Db) :
    (A ⊗ₘ B) ≫ μx.inv ≫ F.map TP ≫ F.map ε ≫ σ.hom.app Ω = (Da ⊗ₘ Db) ≫ TX := by
  have hN := σ.hom.naturality TX
  simp only [Functor.comp_map, Functor.id_map] at hN
  rw [← F.map_comp_assoc, h₁, F.map_comp, F.map_comp, Category.assoc, Category.assoc, hN,
    reassoc_of% hT, ← Category.assoc (F.map (a ⊗ₘ w)), hμ, Category.assoc, Iso.inv_hom_id_assoc,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, Category.assoc,
    Category.assoc, hA, hB]

include htq hpf hm in
/-- **The composition tensor map along the diagonal**: pulled back along the diagonal section
`x` of `X ×_Z X ⟶ X`, the composition tensor map of the base changes of `f` and `g` is that of
`f` and `g`, through the identifications of the section invariants with the dualizing
complexes. -/
theorem dualizingComplexTensorMap_comp_diagonal
    [IsIso (dualizingComplexBaseChangeMap Λ sq)] [IsIso (dualizingComplexBaseChangeMap Λ sqf)]
    [IsIso (dualizingComplexBaseChangeMap Λ sqg)] [IsIso (dualizingComplexBaseChangeMap Λ sqgf)]
    [IsIso (dualizingComplexBaseChangeMap Λ sqθf)] [IsIso (dualizingComplexBaseChangeMap Λ sqm)]
    [IsIso (dualizingComplexBaseChangeMap Λ sqθg)] :
    (((L((x')^*[ModuleCat.{u + 1} Λ])).map (inv (dualizingComplexBaseChangeMap Λ sq)) ≫
        (leftDerivedUpperStarComp _ x' j x hx'j.symm).inv.app (dualizingComplex Λ fP)) ⊗ₘ
      (leftDerivedUpperStarComp _ x fP t hxt.symm).hom.app (dualizingComplex Λ gQ)) ≫
      (leftDerivedUpperStarTensorIso _ x _ _).inv ≫
      (L((x)^*[ModuleCat.{u + 1} Λ])).map
        (dualizingComplexTensorMap Λ fP (dualizingComplex Λ gQ) ≫
          (rightDerivedUpperShriekCompIsoOfLowerShriek Λ fP gQ
            (rightDerivedLowerShriekCompIso Λ fP gQ)).hom.app (𝟙_ _)) ≫
      (L((x)^*[ModuleCat.{u + 1} Λ])).map (asIso (dualizingComplexBaseChangeMap Λ sqgf)).inv ≫
      (leftDerivedUpperStarCompSectionIso _ x p₂ hxp).hom.app (dualizingComplex Λ (f ≫ g)) =
    (((L((x')^*[ModuleCat.{u + 1} Λ])).map (inv (dualizingComplexBaseChangeMap Λ sqθf)) ≫
        (leftDerivedUpperStarCompSectionIso _ x' pf hx'p).hom.app (dualizingComplex Λ f)) ⊗ₘ
      ((L((t)^*[ModuleCat.{u + 1} Λ])).map (inv (dualizingComplexBaseChangeMap Λ sqm)) ≫
        (derivedSquareUpperStarIso _ hsq.toCommSq).hom.app (dualizingComplex Λ p₁g) ≫
        (L((f)^*[ModuleCat.{u + 1} Λ])).map
          ((L((Δg)^*[ModuleCat.{u + 1} Λ])).map (inv (dualizingComplexBaseChangeMap Λ sqθg)) ≫
            (leftDerivedUpperStarCompSectionIso _ Δg p₂g hΔ).hom.app (dualizingComplex Λ g)))) ≫
      dualizingComplexTensorMap Λ f (dualizingComplex Λ g) ≫
      (rightDerivedUpperShriekCompIsoOfLowerShriek Λ f g
        (rightDerivedLowerShriekCompIso Λ f g)).hom.app (𝟙_ _) := by
  have hC1 := dualizingComplexTensorMap_comp_baseChange (Λ := Λ) sqf sqg sqgf
  have h1 : (dualizingComplexTensorMap Λ fP (dualizingComplex Λ gQ) ≫
      (rightDerivedUpperShriekCompIsoOfLowerShriek Λ fP gQ
        (rightDerivedLowerShriekCompIso Λ fP gQ)).hom.app (𝟙_ _)) ≫
      (asIso (dualizingComplexBaseChangeMap Λ sqgf)).inv =
    (inv (dualizingComplexBaseChangeMap Λ sqf) ⊗ₘ
        ((L((fP)^*[ModuleCat.{u + 1} Λ])).map (inv (dualizingComplexBaseChangeMap Λ sqg)) ≫
          (derivedSquareUpperStarIso _ sqf.toCommSq).hom.app (dualizingComplex Λ g))) ≫
      (leftDerivedUpperStarTensorIso _ p₂ _ _).inv ≫
      (L((p₂)^*[ModuleCat.{u + 1} Λ])).map (dualizingComplexTensorMap Λ f (dualizingComplex Λ g) ≫
        (rightDerivedUpperShriekCompIsoOfLowerShriek Λ f g
          (rightDerivedLowerShriekCompIso Λ f g)).hom.app (𝟙_ _)) := by
    rw [asIso_inv, IsIso.comp_inv_eq]
    simp only [Category.assoc]
    rw [hC1, Iso.inv_hom_id_assoc, tensorHom_comp_tensorHom_assoc]
    simp [derivedSquareUpperStarIsoInvApp]
  have hT := sectionPullback_tensor (ModuleCat.{u + 1} Λ) x p₂ hxp (dualizingComplex Λ f)
    ((L((f)^*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ g))
  simp only [canonicalPullbackTensorComparison_eq, ← leftDerivedUpperStarTensorIso_hom] at hT
  have hT' : (L((x)^*[ModuleCat.{u + 1} Λ])).map (leftDerivedUpperStarTensorIso _ p₂
      (dualizingComplex Λ f) ((L((f)^*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ g))).inv ≫
      (leftDerivedUpperStarCompSectionIso _ x p₂ hxp).hom.app
        (dualizingComplex Λ f ⊗ (L((f)^*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ g)) =
      (leftDerivedUpperStarTensorIso _ x _ _).hom ≫
        ((leftDerivedUpperStarCompSectionIso _ x p₂ hxp).hom.app (dualizingComplex Λ f) ⊗ₘ
          (leftDerivedUpperStarCompSectionIso _ x p₂ hxp).hom.app
            ((L((f)^*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ g))) := by
    rw [← hT, ← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
      Category.id_comp]
  have hμ := leftDerivedUpperStarTensorIso_hom_naturality (ModuleCat.{u + 1} Λ) x
    (inv (dualizingComplexBaseChangeMap Λ sqf))
    ((L((fP)^*[ModuleCat.{u + 1} Λ])).map (inv (dualizingComplexBaseChangeMap Λ sqg)) ≫
      (derivedSquareUpperStarIso _ sqf.toCommSq).hom.app (dualizingComplex Λ g))
  have hμ' : (L((x)^*[ModuleCat.{u + 1} Λ])).map (inv (dualizingComplexBaseChangeMap Λ sqf) ⊗ₘ
      ((L((fP)^*[ModuleCat.{u + 1} Λ])).map (inv (dualizingComplexBaseChangeMap Λ sqg)) ≫
        (derivedSquareUpperStarIso _ sqf.toCommSq).hom.app (dualizingComplex Λ g))) ≫
      (leftDerivedUpperStarTensorIso _ x _ _).hom =
    (leftDerivedUpperStarTensorIso _ x _ _).hom ≫
      ((L((x)^*[ModuleCat.{u + 1} Λ])).map (inv (dualizingComplexBaseChangeMap Λ sqf)) ⊗ₘ
        (L((x)^*[ModuleCat.{u + 1} Λ])).map
          ((L((fP)^*[ModuleCat.{u + 1} Λ])).map (inv (dualizingComplexBaseChangeMap Λ sqg)) ≫
            (derivedSquareUpperStarIso _ sqf.toCommSq).hom.app (dualizingComplex Λ g))) := hμ
  have hCf := dualizingComplexBaseChangeMap_diagonal_fst (Λ := Λ) sqf htq hxp sq hpf sqθf hx'j
    hx'p
  have hCg := dualizingComplexBaseChangeMap_diagonal_snd (Λ := Λ) sqf sqg htq hxt hxp sqθg hΔ sqm
    hm hsq
  refine comp_diagonal_aux (L((x)^*[ModuleCat.{u + 1} Λ])) (L((p₂)^*[ModuleCat.{u + 1} Λ]))
    (leftDerivedUpperStarCompSectionIso _ x p₂ hxp) _ _ (leftDerivedUpperStarTensorIso _ x _ _)
    (leftDerivedUpperStarTensorIso _ x _ _) (leftDerivedUpperStarTensorIso _ p₂ _ _) _ _ _ _ _ h1
    hT' hμ' ?_ ?_
  · dsimp only [Functor.id_obj]
    rw [Category.assoc, hCf, ← Functor.map_comp_assoc, IsIso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
  · rw [Functor.map_comp, Category.assoc]
    exact hCg

end Diagonal

end Formal

/-- Inverting an equation `a ≫ b = s ≫ v ≫ w` between composites of isomorphisms. -/
private lemma inv_comp_inv_eq_of_hom_comp_hom_eq {C : Type*} [Category* C] {A B D E F : C}
    (a : A ≅ B) (b : B ≅ D) (s : A ≅ E) (v : E ≅ F) (w : F ≅ D)
    (h : a.hom ≫ b.hom = s.hom ≫ v.hom ≫ w.hom) : b.inv ≫ a.inv = w.inv ≫ v.inv ≫ s.inv := by
  rw [← cancel_epi (a.hom ≫ b.hom)]
  conv_rhs => rw [h]
  simp

section Orientation

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ] [HasKummerClass Λ]
  [HasKummerClass.IsNormalized Λ]

/-- The section invariant isomorphism `𝒞(g, s) ≅ Λ_B(c)[2c]` does not depend on the structure
morphism of `B` to a field. -/
theorem sectionInvariantTwistShiftIsoOfSection_eq {V B : Scheme.{u}} (c : ℕ) (g : V ⟶ B)
    [SmoothOfRelativeDimension c g] [HasCompactification g] (s : B ⟶ V) [IsClosedImmersion s]
    (hs : s ≫ g = 𝟙 B) {k k' : Type u} [Field k] [Field k'] (aB : B ⟶ Spec (.of k))
    [IsSeparated aB] [LocallyOfFiniteType aB] (aB' : B ⟶ Spec (.of k')) [IsSeparated aB']
    [LocallyOfFiniteType aB'] [HasInvertibleExponent Λ V] :
    sectionInvariantTwistShiftIsoOfSection Λ c g s hs aB =
      sectionInvariantTwistShiftIsoOfSection Λ c g s hs aB' := by
  simp only [sectionInvariantTwistShiftIsoOfSection, rightDerivedUpperShriekTateObjectIsoOfSection,
    thomFundamentalClassMap]
  have := SmoothOfRelativeDimension.smooth c g
  simp only [thomFundamentalClass_eq Λ _ _ (g ≫ aB) (g ≫ aB')]

/-- The section invariant isomorphism along an equality of smooth morphisms. -/
lemma sectionInvariantTwistShiftIsoOfSection_congr {V B : Scheme.{u}} (c : ℕ) {g₁ g₂ : V ⟶ B}
    (h : g₁ = g₂) [SmoothOfRelativeDimension c g₁] [SmoothOfRelativeDimension c g₂]
    [HasCompactification g₁] [HasCompactification g₂] (s : B ⟶ V) [IsClosedImmersion s]
    (hs₁ : s ≫ g₁ = 𝟙 B) (hs₂ : s ≫ g₂ = 𝟙 B) {k : Type u} [Field k] (aB : B ⟶ Spec (.of k))
    [IsSeparated aB] [LocallyOfFiniteType aB] [HasInvertibleExponent Λ V] :
    (sectionInvariantTwistShiftIsoOfSection Λ c g₁ s hs₁ aB).inv ≫
        eqToHom (by subst h; rfl) =
      (sectionInvariantTwistShiftIsoOfSection Λ c g₂ s hs₂ aB).inv := by
  subst h
  simp

section Nested

variable {B Q P Pt : Scheme.{u}} (d e : ℕ)
  (g : Q ⟶ B) [SmoothOfRelativeDimension e g] [HasCompactification g]
  (t : B ⟶ Q) [IsClosedImmersion t] (ht : t ≫ g = 𝟙 B)
  (f : P ⟶ Q) [SmoothOfRelativeDimension d f] [HasCompactification f] [QuasiCompact f]
  [HasCompactification (f ≫ g)] [SmoothOfRelativeDimension (d + e) (f ≫ g)]
  [QuasiCompact (f ≫ g)]
  (x : B ⟶ P) [IsClosedImmersion x] (hx : x ≫ f ≫ g = 𝟙 B)
  (j : Pt ⟶ P) (ft : Pt ⟶ B) (sq : IsPullback j ft f t) [IsClosedImmersion j]
  [SmoothOfRelativeDimension d ft] [HasCompactification ft] [QuasiCompact ft]
  (x' : B ⟶ Pt) [IsClosedImmersion x'] (hx' : x' ≫ ft = 𝟙 B) (hx'j : x' ≫ j = x)
  {k : Type u} [Field k] (aB : B ⟶ Spec (.of k)) [IsSeparated aB] [LocallyOfFiniteType aB]
  [HasInvertibleExponent Λ P] [HasInvertibleExponent Λ Pt] [HasInvertibleExponent Λ Q]
  [QuasiSeparatedSpace Q]

/-- **Nested purity for sections.** The purity isomorphism `Rx^!(Λ(d + e)[2(d + e)]) ≅ Λ_B` of the
section `x` of `f ≫ g` is the product of the purity isomorphism of the section `x'` of the base
change `f_t` of `f` along `t` and of the base change along `f` of the purity isomorphism of `t`:
the fundamental class of `x` is the cup product of those of `x'` and of `t`. -/
theorem rightDerivedUpperShriekTateObjectIsoOfSection_comp :
    (rightDerivedUpperShriekTateObjectIsoOfSection Λ (d + e) (f ≫ g) x hx aB).inv =
      ((rightDerivedUpperShriekTateObjectIsoOfSection Λ d ft x' hx' aB).inv ≫
        (R(x')^![Λ]).map (leftDerivedUpperStarTateShiftIso Λ j d).inv ≫
        (R(x')^![Λ]).map (classTensorMap (fun M N ↦ rightDerivedUpperShriekTensorMap j M N)
          (exceptionalBaseChangeClass Λ t f j ft sq
            (rightDerivedUpperShriekTateObjectIsoOfSection Λ e g t ht aB).inv)
          ((tateObject Λ P d)⟦2 * (d : ℤ)⟧)) ≫
        (rightDerivedUpperShriekIsoCompOfEq x' j x hx'j).inv.app _) ≫
        (R(x)^![Λ]).map (tateShiftBaseChangeAddIso Λ d e f).hom := by
  sorry

/-- **Nested sections and the composition isomorphisms.** The isomorphism `Rx^! ω_{f ≫ g} ≅ Λ_B`
of the section `x` of `f ≫ g`
(`AlgebraicGeometry.Etale.rightDerivedUpperShriekDualizingComplexIsoOfCompEqId`) is the product
of that of the section `x'` of `f_t` and of the base change along `f` of that of `t`, through
`ω_{f ≫ g} ≅ Lf^* ω_g ⊗ᴸ ω_f`
(`AlgebraicGeometry.Etale.dualizingComplexCompTensorIso`). -/
theorem rightDerivedUpperShriekDualizingComplexIsoOfCompEqId_comp :
    (rightDerivedUpperShriekDualizingComplexIsoOfCompEqId Λ (f ≫ g) x hx).inv =
      ((rightDerivedUpperShriekDualizingComplexIsoOfCompEqId Λ ft x' hx').inv ≫
        (R(x')^![Λ]).map (dualizingComplexBaseChangeIsoOfSmooth Λ sq d).inv ≫
        (R(x')^![Λ]).map (classTensorMap (fun M N ↦ rightDerivedUpperShriekTensorMap j M N)
          (exceptionalBaseChangeClass Λ t f j ft sq
            (rightDerivedUpperShriekDualizingComplexIsoOfCompEqId Λ g t ht).inv)
          (dualizingComplex Λ f)) ≫
        (rightDerivedUpperShriekIsoCompOfEq x' j x hx'j).inv.app _) ≫
        (R(x)^![Λ]).map (dualizingComplexCompTensorIso Λ d g f).hom := by
  sorry

end Nested

section Main

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (d e : ℕ)
  [SmoothOfRelativeDimension d f] [SmoothOfRelativeDimension e g] [IsSeparated f] [IsSeparated g]
  [HasCompactification f] [HasCompactification g] [HasCompactification (f ≫ g)]
  [QuasiCompact (f ≫ g)] [HasInvertibleExponent Λ X] [HasInvertibleExponent Λ Y]
  {k : Type u} [Field k] (aY : Y ⟶ Spec (.of k)) [IsSeparated aY] [LocallyOfFiniteType aY]
  (aZ : Z ⟶ Spec (.of k)) [IsSeparated aZ] [LocallyOfFiniteType aZ]

/-- **Compatibility of the canonical orientations with composition**, finite coefficients. The
inverse of the canonical orientation `θ_{f ≫ g} : ω_{f ≫ g} ≅ Λ_X(d + e)[2d + 2e]`
(`AlgebraicGeometry.Etale.dualizingComplexTwistShiftIso`) is the composite

`Λ_X(d + e)[2d + 2e] ≅ Λ_X(d)[2d] ⊗ᴸ Λ_X(e)[2e] ⟶ ω_f ⊗ᴸ Lf^* ω_g ⟶ Rf^! ω_g ≅ ω_{f ≫ g}`

of the tensor product of `θ_f⁻¹` and of the pullback of `θ_g⁻¹`, of the canonical tensor map
`θ_{f, ω_g}` (`AlgebraicGeometry.Etale.dualizingComplexTensorMap`) and of the composition
isomorphism `Rf^! Rg^! ≅ R(f ≫ g)^!` conjugate to
`AlgebraicGeometry.Etale.rightDerivedLowerShriekCompIso`. -/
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
  have : QuasiCompact f := HasCompactification.quasiCompact_of_locallyOfFiniteType f aY
  have : QuasiCompact g := HasCompactification.quasiCompact_of_locallyOfFiniteType g aZ
  have : QuasiSeparatedSpace Z := quasiSeparatedSpace_of_quasiSeparated aZ
  have : QuasiSeparatedSpace Y := quasiSeparatedSpace_of_quasiSeparated aY
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated (f ≫ aY)
  have := quasiSeparatedSpace_of_quasiSeparated (pullback.fst (f ≫ g) g ≫ f ≫ aY)
  have : HasInvertibleExponent Λ (pullback (f ≫ g) g) := .of_hom (pullback.fst (f ≫ g) g)
  have : HasInvertibleExponent Λ (pullback (f ≫ g) (f ≫ g)) :=
    .of_hom (pullback.fst (f ≫ g) (f ≫ g))
  have : HasInvertibleExponent Λ (pullback f f) := .of_hom (pullback.fst f f)
  have : HasInvertibleExponent Λ (pullback g g) := .of_hom (pullback.fst g g)
  have : SmoothOfRelativeDimension d (compPullbackMap f g) :=
    MorphismProperty.of_isPullback (isPullback_compPullbackMap f g) ‹_›
  have : HasCompactification (compPullbackMap f g) :=
    HasCompactification.of_isPullback (isPullback_compPullbackMap f g)
  have : QuasiCompact (compPullbackMap f g) :=
    MorphismProperty.of_isPullback (isPullback_compPullbackMap f g) ‹_›
  have : HasCompactification (compPullbackMap f g ≫ pullback.fst (f ≫ g) g) :=
    HasCompactification.of_eq (compPullbackMap_fst f g).symm
  have : IsClosedImmersion (pullbackMapComp f g) :=
    MorphismProperty.of_isPullback (isPullback_pullbackMapComp f g).flip inferInstance
  have key := sectionInvariantTwistShiftIsoOfSection_comp' (Λ := Λ) d e (pullback.fst (f ≫ g) g)
    (pullback.lift (𝟙 X) f (Category.id_comp _) : X ⟶ pullback (f ≫ g) g)
    (pullback.lift_fst _ _ _) (compPullbackMap f g)
    (pullback.diagonal (f ≫ g)) (by simp) (pullbackMapComp f g) (pullback.fst f f)
    (isPullback_pullbackMapComp f g) (pullback.diagonal f) (pullback.diagonal_fst f)
    (by ext <;> simp) ((f ≫ g) ≫ aZ) (by ext <;> simp)
    (rightDerivedUpperShriekTateObjectIsoOfSection_comp ..)
    (rightDerivedUpperShriekDualizingComplexIsoOfCompEqId_comp ..)
  have hbc := sectionInvariantTwistShiftIsoOfSection_baseChange Λ e (pullback.fst g g)
    (pullback.diagonal g) (pullback.diagonal_fst g) (pullback.fst (f ≫ g) g)
    (pullback.lift (𝟙 X) f (Category.id_comp _) : X ⟶ pullback (f ≫ g) g)
    (pullback.lift_fst _ _ _) _ (isPullback_graph_diagonal f g) (g ≫ aZ) ((f ≫ g) ≫ aZ)
    (dualizingComplexBaseChangeIso Λ (isPullback_pullbackMap_fst f g) e)
    (rightDerivedUpperShriekDualizingComplexIsoOfCompEqId_graph_baseChange f g Λ e)
  have : IsIso (dualizingComplexBaseChangeMap Λ (isPullback_pullbackMapComp f g)) :=
    (dualizingComplexBaseChangeIsoOfSmooth Λ (isPullback_pullbackMapComp f g) d).isIso_hom
  have : IsIso (dualizingComplexBaseChangeMap Λ (isPullback_compPullbackMap f g)) :=
    (dualizingComplexBaseChangeIsoOfSmooth Λ (isPullback_compPullbackMap f g) d).isIso_hom
  have : IsIso (dualizingComplexBaseChangeMap Λ (IsPullback.of_hasPullback (f ≫ g) g).flip) :=
    (dualizingComplexBaseChangeIsoOfSmooth Λ (IsPullback.of_hasPullback (f ≫ g) g).flip e).isIso_hom
  have : IsIso (dualizingComplexBaseChangeMap Λ
      ((isPullback_compPullbackMap f g).paste_vert (IsPullback.of_hasPullback (f ≫ g) g).flip)) :=
    (dualizingComplexBaseChangeIsoOfSmooth Λ
      ((isPullback_compPullbackMap f g).paste_vert (IsPullback.of_hasPullback (f ≫ g) g).flip)
      (d + e)).isIso_hom
  have : IsIso (dualizingComplexBaseChangeMap Λ (IsPullback.of_hasPullback f f).flip) :=
    (dualizingComplexBaseChangeIsoOfSmooth Λ (IsPullback.of_hasPullback f f).flip d).isIso_hom
  have : IsIso (dualizingComplexBaseChangeMap Λ (IsPullback.of_hasPullback g g).flip) :=
    (dualizingComplexBaseChangeIsoOfSmooth Λ (IsPullback.of_hasPullback g g).flip e).isIso_hom
  have : IsIso (dualizingComplexBaseChangeMap Λ (isPullback_pullbackMap_fst f g)) :=
    (dualizingComplexBaseChangeIsoOfSmooth Λ (isPullback_pullbackMap_fst f g) e).isIso_hom
  have hC := dualizingComplexTensorMap_comp_diagonal (Λ := Λ) (isPullback_compPullbackMap f g)
    (IsPullback.of_hasPullback (f ≫ g) g).flip
    ((isPullback_compPullbackMap f g).paste_vert (IsPullback.of_hasPullback (f ≫ g) g).flip)
    (pullback.lift_snd _ _ _) (x := pullback.diagonal (f ≫ g)) (by ext <;> simp)
    (pullback.diagonal_snd _) (isPullback_pullbackMapComp f g) (pf := pullback.snd f f)
    (by simp) (IsPullback.of_hasPullback f f).flip (x' := pullback.diagonal f) (by ext <;> simp)
    (pullback.diagonal_snd _) (IsPullback.of_hasPullback g g).flip (pullback.diagonal_snd _)
    (isPullback_pullbackMap_fst f g) (by simp) (isPullback_graph_diagonal f g)
  simp only [dualizingComplexTwistShiftIso, Iso.trans_inv, Iso.symm_inv]
  rw [sectionInvariantTwistShiftIsoOfSection_eq Λ d (pullback.fst f f) (pullback.diagonal f) _
    (f ≫ aY) ((f ≫ g) ≫ aZ),
    ← sectionInvariantTwistShiftIsoOfSection_congr Λ (d + e) (compPullbackMap_fst f g) _
      (by simp) (pullback.diagonal_fst _) ((f ≫ g) ≫ aZ), key]
  simp only [derivedSquareUpperStarIsoInvApp] at hbc
  have hbc' := inv_comp_inv_eq_of_hom_comp_hom_eq
    ((L((f)^*[ModuleCat.{u + 1} Λ])).mapIso (sectionInvariantTwistShiftIsoOfSection Λ e
      (pullback.fst g g) (pullback.diagonal g) (pullback.diagonal_fst g) (g ≫ aZ)))
    (twistShiftConstantComplexBaseChangeIso Λ f e)
    ((derivedSquareUpperStarIso _ (isPullback_graph_diagonal f g).toCommSq).app
      (dualizingComplex Λ (pullback.fst g g))).symm
    ((L(((pullback.lift (𝟙 X) f (Category.id_comp _) :
      X ⟶ pullback (f ≫ g) g))^*[ModuleCat.{u + 1} Λ])).mapIso
      (dualizingComplexBaseChangeIso Λ (isPullback_pullbackMap_fst f g) e))
    (sectionInvariantTwistShiftIsoOfSection Λ e (pullback.fst (f ≫ g) g)
      (pullback.lift (𝟙 X) f (Category.id_comp _) : X ⟶ pullback (f ≫ g) g)
      (pullback.lift_fst _ _ _) ((f ≫ g) ≫ aZ)) hbc
  simp only [Functor.mapIso_inv, Iso.symm_inv, Iso.app_hom] at hbc'
  rw [Functor.map_comp (L((f)^*[ModuleCat.{u + 1} Λ]))]
  simp only [reassoc_of% hbc']
  have hv : (dualizingComplexBaseChangeIso Λ (isPullback_pullbackMap_fst f g) e).inv =
      inv (dualizingComplexBaseChangeMap Λ (isPullback_pullbackMap_fst f g)) := by
    refine IsIso.eq_inv_of_hom_inv_id ?_
    rw [dualizingComplexBaseChangeMap_eq,
      ← dualizingComplexBaseChangeIso_hom_eq Λ (isPullback_pullbackMap_fst f g) e, Iso.hom_inv_id]
  have hP := dualizingComplexBaseChangeMap_congr (Λ := Λ) (compPullbackMap_fst f g)
    ((isPullback_compPullbackMap f g).paste_vert (IsPullback.of_hasPullback (f ≫ g) g).flip)
    (IsPullback.of_hasPullback (f ≫ g) (f ≫ g)).flip
  have : IsIso (dualizingComplexBaseChangeMap Λ (IsPullback.of_hasPullback (f ≫ g) (f ≫ g)).flip) :=
    (dualizingComplexBaseChangeIsoOfSmooth Λ (IsPullback.of_hasPullback (f ≫ g) (f ≫ g)).flip
      (d + e)).isIso_hom
  have hP' : eqToHom (show sectionInvariant Λ (compPullbackMap f g ≫ pullback.fst (f ≫ g) g)
      (pullback.diagonal (f ≫ g)) = sectionInvariant Λ (pullback.fst (f ≫ g) (f ≫ g))
        (pullback.diagonal (f ≫ g)) from
      congrArg (L((pullback.diagonal (f ≫ g))^*[ModuleCat.{u + 1} Λ])).obj
        (dualizingComplex_congr (Λ := Λ) (compPullbackMap_fst f g))) ≫
      (L((pullback.diagonal (f ≫ g))^*[ModuleCat.{u + 1} Λ])).map
        (inv (dualizingComplexBaseChangeMap Λ (IsPullback.of_hasPullback (f ≫ g) (f ≫ g)).flip)) =
      (L((pullback.diagonal (f ≫ g))^*[ModuleCat.{u + 1} Λ])).map
        (asIso (dualizingComplexBaseChangeMap Λ
          ((isPullback_compPullbackMap f g).paste_vert
            (IsPullback.of_hasPullback (f ≫ g) g).flip))).inv := by
    have h0 : eqToHom (dualizingComplex_congr (Λ := Λ) (compPullbackMap_fst f g)) ≫
        inv (dualizingComplexBaseChangeMap Λ (IsPullback.of_hasPullback (f ≫ g) (f ≫ g)).flip) =
        (asIso (dualizingComplexBaseChangeMap Λ
          ((isPullback_compPullbackMap f g).paste_vert
            (IsPullback.of_hasPullback (f ≫ g) g).flip))).inv := by
      rw [← cancel_epi (dualizingComplexBaseChangeMap Λ
        ((isPullback_compPullbackMap f g).paste_vert (IsPullback.of_hasPullback (f ≫ g) g).flip)),
        reassoc_of% hP]
      simp
    rw [← h0, Functor.map_comp, eqToHom_map]
  have hDf : (sectionInvariantDiagonalIso Λ f d).hom =
      (L((pullback.diagonal f)^*[ModuleCat.{u + 1} Λ])).map
        (inv (dualizingComplexBaseChangeMap Λ (IsPullback.of_hasPullback f f).flip)) ≫
      (leftDerivedUpperStarCompSectionIso _ (pullback.diagonal f) (pullback.snd f f)
        (pullback.diagonal_snd f)).hom.app (dualizingComplex Λ f) := rfl
  have hDg : (sectionInvariantDiagonalIso Λ g e).hom =
      (L((pullback.diagonal g)^*[ModuleCat.{u + 1} Λ])).map
        (inv (dualizingComplexBaseChangeMap Λ (IsPullback.of_hasPullback g g).flip)) ≫
      (leftDerivedUpperStarCompSectionIso _ (pullback.diagonal g) (pullback.snd g g)
        (pullback.diagonal_snd g)).hom.app (dualizingComplex Λ g) := rfl
  have hDfg : (sectionInvariantDiagonalIso Λ (f ≫ g) (d + e)).hom =
      (L((pullback.diagonal (f ≫ g))^*[ModuleCat.{u + 1} Λ])).map
        (inv (dualizingComplexBaseChangeMap Λ (IsPullback.of_hasPullback (f ≫ g) (f ≫ g)).flip)) ≫
      (leftDerivedUpperStarCompSectionIso _ (pullback.diagonal (f ≫ g)) (pullback.snd _ _)
        (pullback.diagonal_snd (f ≫ g))).hom.app (dualizingComplex Λ (f ≫ g)) := rfl
  dsimp only [sectionInvariant]
  simp only [dualizingComplexBaseChangeIsoOfSmooth, asIso_inv, hv, Category.assoc]
  iterate 4 apply whisker_eq
  rw [← tensorHom_comp_tensorHom]
  simp only [Category.assoc]
  apply whisker_eq
  refine Eq.trans ?_ (hC.trans ?_)
  · iterate 3 apply whisker_eq
    refine Eq.trans ?_ (congrArg (· ≫ _) hP')
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    exact whisker_eq _ hDfg
  · rfl

end Main

end Orientation

end AlgebraicGeometry.Etale
