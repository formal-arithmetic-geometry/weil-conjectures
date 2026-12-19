/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.Etale.Derived.SmoothDuality.ProjectiveLineDiagonalClass
public import WeilConjectures.SixFunctors.Etale.Derived.SmoothDuality.ProjectiveLineDiagonalGysinSwap
public import WeilConjectures.SixFunctors.Etale.Derived.SmoothDuality.ProjectiveLineKernelBraiding

/-!
# Diagonal classes of the projective line on an arbitrary fibre square

Let `q : P = ℙ¹_S ⟶ S`. The two integrals of a class `c : RΔ_* Λ_P ⟶ La^* Lq^* τ` on a fibre
square `W = P ×_S P` (`AlgebraicGeometry.Etale.IsProjectiveLineDiagonalClass`) only depend on its
cycle class `Λ_W ⟶ RΔ_* Λ_P ⟶ La^* Lq^* τ`, and they are compatible with pullback along a map
`φ : W ⟶ W'` of fibre squares. So a class whose cycle class is the pullback along `φ` of the cycle
class of a diagonal class on `W'` is a diagonal class. Taking for `W'` the projective line
`ℙ¹_P ⟶ P` and the Gysin map of its diagonal
(`AlgebraicGeometry.Etale.projectiveLineDiagonalGysin`), we obtain a criterion on every fibre
square of the projective line: a class whose cycle class is the pullback of the cycle class
`δ = c₁(𝒪(Δ))` of the diagonal of `ℙ¹_P` is a diagonal class.

## Main statements

* `AlgebraicGeometry.Etale.homEquiv_comp_inv_kernelBaseChange_of_hom`: the trace along `α` of a
  map pulled back along `φ` is the trace along `α'` of the map.
* `AlgebraicGeometry.Etale.IsProjectiveLineDiagonalClass.of_hom`: a class whose cycle class is the
  pullback of the cycle class of a diagonal class is a diagonal class.
* `AlgebraicGeometry.Etale.isProjectiveLineDiagonalClass_projectiveLineDiagonalGysin`: the Gysin
  map of the diagonal of `ℙ¹_P` is a diagonal class.
* `AlgebraicGeometry.Etale.isProjectiveLineDiagonalClass_of_cycleClass`: on any fibre square, a
  class whose cycle class is the pullback of the cycle class of the diagonal of `ℙ¹_P` is a
  diagonal class.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry

open Scheme

namespace Etale

-- The context of `ProjectiveLineKernelAssembly`,
-- so that the statements below are syntactically those of
-- `AlgebraicGeometry.Etale.IsProjectiveLineDiagonalClass`.
attribute [local instance high] SymmetricCategory.toBraidedCategory

attribute [local instance 20000] Etale.sheafBraidedCategory

attribute [-instance] CategoryTheory.sheafToPresheaf_isRightAdjoint ModuleCat.hasColimitsOfShape
  ModuleCat.hasColimitsOfSize

attribute [local instance] leftDerivedUpperStarMonoidal _root_.DerivedCategory.braidedCategory'

section Transport

variable (Λ : Type (u + 1)) [CommRing Λ] {P S : Scheme.{u}} (q : P ⟶ S)

/-- **The trace along `α` of a pulled back map.** Let `φ : W ⟶ W'` with `α = φ ≫ α'` and
`β = φ ≫ β'`, and let `e : Lq^* ⋙ Lα^* ≅ Lq^* ⋙ Lβ^*` be the pullback along `φ` of
`e' : Lq^* ⋙ Lα'^* ≅ Lq^* ⋙ Lβ'^*`. For `x' : Lα'^* Λ_P ⟶ Lβ'^* M`, the adjoint
`Λ_P ⟶ Rα_* Lβ^* M` of the pullback `Lα^* Λ_P ≅ Lφ^* Lα'^* Λ_P ⟶ Lφ^* Lβ'^* M ≅ Lβ^* M` of `x'`
followed by the inverse of the base change map `Lq^* Rq_* M ⟶ Rα_* Lβ^* M` is the adjoint of `x'`
followed by the inverse of the base change map `Lq^* Rq_* M ⟶ Rα'_* Lβ'^* M`. -/
theorem homEquiv_comp_inv_kernelBaseChange_of_hom {W W' : Scheme.{u}} {α β : W ⟶ P}
    {α' β' : W' ⟶ P} (φ : W ⟶ W') (hα : α = φ ≫ α') (hβ : β = φ ≫ β')
    (e : L((q)^*[ModuleCat.{u + 1} Λ]) ⋙ L((α)^*[ModuleCat.{u + 1} Λ]) ≅
      L((q)^*[ModuleCat.{u + 1} Λ]) ⋙ L((β)^*[ModuleCat.{u + 1} Λ]))
    (e' : L((q)^*[ModuleCat.{u + 1} Λ]) ⋙ L((α')^*[ModuleCat.{u + 1} Λ]) ≅
      L((q)^*[ModuleCat.{u + 1} Λ]) ⋙ L((β')^*[ModuleCat.{u + 1} Λ]))
    (he : ∀ K, (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) φ α' α hα).hom.app
          ((L((q)^*[ModuleCat.{u + 1} Λ])).obj K) ≫
        (L((φ)^*[ModuleCat.{u + 1} Λ])).map (e'.hom.app K) ≫
        (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) φ β' β hβ).inv.app
          ((L((q)^*[ModuleCat.{u + 1} Λ])).obj K) = e.hom.app K)
    (M : _root_.DerivedCategory (Sheaf P.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    [IsIso (Adjunction.kernelBaseChange
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) q)
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) α) e M)]
    [IsIso (Adjunction.kernelBaseChange
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) q)
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) α') e' M)]
    (x' : (L((α')^*[ModuleCat.{u + 1} Λ])).obj (𝟙_ _) ⟶ (L((β')^*[ModuleCat.{u + 1} Λ])).obj M) :
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) α).homEquiv _ _
        ((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) φ α' α hα).hom.app (𝟙_ _) ≫
          (L((φ)^*[ModuleCat.{u + 1} Λ])).map x' ≫
          (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) φ β' β hβ).inv.app M) ≫
        inv (Adjunction.kernelBaseChange
          (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) q)
          (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) α) e M) =
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) α').homEquiv _ _ x' ≫
        inv (Adjunction.kernelBaseChange
          (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) q)
          (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) α') e' M) := by
  have hx : (L((α')^*[ModuleCat.{u + 1} Λ])).map
        ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) α').homEquiv _ _ x' ≫
          inv (Adjunction.kernelBaseChange
            (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) q)
            (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) α') e' M)) ≫
        e'.hom.app ((R((q)_*[ModuleCat.{u + 1} Λ])).obj M) ≫
        (L((β')^*[ModuleCat.{u + 1} Λ])).map
          ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) q).counit.app M) = x' := by
    rw [← Adjunction.map_kernelBaseChange_counit, ← Functor.map_comp_assoc,
      Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    exact (Adjunction.homEquiv_counit _ _ _ _).symm.trans
      ((Adjunction.homEquiv _ _ _).symm_apply_apply x')
  generalize (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) α').homEquiv _ _ x' ≫
    inv (Adjunction.kernelBaseChange
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) q)
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) α') e' M) = y at hx ⊢
  subst hx
  rw [IsIso.comp_inv_eq]
  apply (Adjunction.homEquiv _ _ _).symm.injective
  rw [Equiv.symm_apply_apply, Adjunction.homEquiv_counit]
  simp only [Functor.map_comp, Category.assoc, Adjunction.map_kernelBaseChange_counit]
  have hy := (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) φ α' α hα).hom.naturality y
  have hε := (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) φ β' β hβ).inv.naturality
      ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) q).counit.app M)
  simp only [Functor.comp_map, Functor.comp_obj, Functor.id_obj] at hy hε
  rw [hε, ← he, ← reassoc_of% hy]
  simp only [Category.assoc, Functor.comp_obj]

/-- The form with units of `AlgebraicGeometry.Etale.homEquiv_comp_inv_kernelBaseChange_of_hom`. -/
@[reassoc]
theorem unit_app_comp_map_comp_inv_kernelBaseChange_of_hom {W W' : Scheme.{u}} {α β : W ⟶ P}
    {α' β' : W' ⟶ P} (φ : W ⟶ W') (hα : α = φ ≫ α') (hβ : β = φ ≫ β')
    (e : L((q)^*[ModuleCat.{u + 1} Λ]) ⋙ L((α)^*[ModuleCat.{u + 1} Λ]) ≅
      L((q)^*[ModuleCat.{u + 1} Λ]) ⋙ L((β)^*[ModuleCat.{u + 1} Λ]))
    (e' : L((q)^*[ModuleCat.{u + 1} Λ]) ⋙ L((α')^*[ModuleCat.{u + 1} Λ]) ≅
      L((q)^*[ModuleCat.{u + 1} Λ]) ⋙ L((β')^*[ModuleCat.{u + 1} Λ]))
    (he : ∀ K, (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) φ α' α hα).hom.app
          ((L((q)^*[ModuleCat.{u + 1} Λ])).obj K) ≫
        (L((φ)^*[ModuleCat.{u + 1} Λ])).map (e'.hom.app K) ≫
        (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) φ β' β hβ).inv.app
          ((L((q)^*[ModuleCat.{u + 1} Λ])).obj K) = e.hom.app K)
    (M : _root_.DerivedCategory (Sheaf P.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    [IsIso (Adjunction.kernelBaseChange
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) q)
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) α) e M)]
    [IsIso (Adjunction.kernelBaseChange
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) q)
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) α') e' M)]
    (x' : (L((α')^*[ModuleCat.{u + 1} Λ])).obj (𝟙_ _) ⟶ (L((β')^*[ModuleCat.{u + 1} Λ])).obj M) :
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) α).unit.app (𝟙_ _) ≫
      (R((α)_*[ModuleCat.{u + 1} Λ])).map
        ((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) φ α' α hα).hom.app (𝟙_ _) ≫
          (L((φ)^*[ModuleCat.{u + 1} Λ])).map x' ≫
          (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) φ β' β hβ).inv.app M) ≫
        inv (Adjunction.kernelBaseChange
          (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) q)
          (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) α) e M) =
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) α').unit.app (𝟙_ _) ≫
        (R((α')_*[ModuleCat.{u + 1} Λ])).map x' ≫
        inv (Adjunction.kernelBaseChange
          (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) q)
          (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) α') e' M) := by
  have h := homEquiv_comp_inv_kernelBaseChange_of_hom Λ q φ hα hβ e e' he M x'
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Category.assoc, Category.assoc] at h
  exact h


/-- The pullback along `φ : W ⟶ W'` of the isomorphism `Lq^* ⋙ La'^* ≅ Lq^* ⋙ Lb'^*` of the
square `a' ≫ q = b' ≫ q` is the isomorphism `Lq^* ⋙ La^* ≅ Lq^* ⋙ Lb^*` of the square
`a ≫ q = b ≫ q`, for `a = φ ≫ a'` and `b = φ ≫ b'`. -/
lemma leftDerivedUpperStarComp_hom_app_map_leftDerivedUpperStarCompSquareIso_hom_app
    {W W' : Scheme.{u}} {a b : W ⟶ P} {a' b' : W' ⟶ P} (φ : W ⟶ W') (ha : a = φ ≫ a')
    (hb : b = φ ≫ b') (fg : W ⟶ S) (fg' : W' ⟶ S) (hfa : fg = a ≫ q) (hfb : fg = b ≫ q)
    (hfa' : fg' = a' ≫ q) (hfb' : fg' = b' ≫ q)
    (K : _root_.DerivedCategory (Sheaf S.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) φ a' a ha).hom.app
        ((L((q)^*[ModuleCat.{u + 1} Λ])).obj K) ≫
      (L((φ)^*[ModuleCat.{u + 1} Λ])).map
        ((leftDerivedUpperStarCompSquareIso (ModuleCat.{u + 1} Λ) a' b' q fg' hfa' hfb').hom.app
          K) ≫
      (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) φ b' b hb).inv.app
        ((L((q)^*[ModuleCat.{u + 1} Λ])).obj K) =
    (leftDerivedUpperStarCompSquareIso (ModuleCat.{u + 1} Λ) a b q fg hfa hfb).hom.app K := by
  have h₁ := map_leftDerivedUpperStarComp_hom_app_leftDerivedUpperStarComp_inv_app
    (ModuleCat.{u + 1} Λ) φ a' q a fg' fg ha hfa' hfa K
  have h₂ := map_leftDerivedUpperStarComp_hom_app_leftDerivedUpperStarComp_inv_app
    (ModuleCat.{u + 1} Λ) φ b' q b fg' fg hb hfb' hfb K
  have h₁' : (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) φ fg' fg
      (by rw [hfa, hfa', ha, Category.assoc])).inv.app K =
      (L((φ)^*[ModuleCat.{u + 1} Λ])).map
          ((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) a' q fg' hfa').hom.app K) ≫
        (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) φ a' a ha).inv.app
          ((L((q)^*[ModuleCat.{u + 1} Λ])).obj K) ≫
        (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) a q fg hfa).inv.app K := by
    rw [reassoc_of% h₁, Iso.hom_inv_id_app, Category.comp_id]
  simp only [leftDerivedUpperStarCompSquareIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.map_comp, Category.assoc]
  rw [h₂, reassoc_of% h₁', ← Functor.map_comp_assoc, Iso.inv_hom_id_app]
  erw [CategoryTheory.Functor.map_id]
  rw [Category.id_comp, Iso.hom_inv_id_app_assoc]

variable {Λ} in
/-- The unit comparison `η` of `La^*` for `a = φ ≫ a'` is that of `Lφ^* ⋙ La'^*`. -/
lemma η_leftDerivedUpperStar_eq_comp {W W' : Scheme.{u}} {a : W ⟶ P} {a' : W' ⟶ P}
    (φ : W ⟶ W') (ha : a = φ ≫ a') :
    η (L((a)^*[ModuleCat.{u + 1} Λ])) =
      (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) φ a' a ha).hom.app (𝟙_ _) ≫
        (L((φ)^*[ModuleCat.{u + 1} Λ])).map (η (L((a')^*[ModuleCat.{u + 1} Λ]))) ≫
        η (L((φ)^*[ModuleCat.{u + 1} Λ])) := by
  have h := congrArg Iso.hom (leftDerivedUpperStarConstantComplexIso_comp Λ φ a' a ha)
  simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom] at h
  simp only [leftDerivedUpperStarConstantComplexIso_hom_eq_η] at h
  exact h

end Transport

section ProjectiveLine

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ] [HasKummerClass Λ]
  [HasKummerClass.IsNormalized Λ] (S : Scheme.{u}) [HasInvertibleExponent Λ S]

set_option hygiene false in
/-- The projective line `P = ℙ¹_S`. -/
local notation "𝐏" => ℙ(Option (ULift.{u} (Fin 1)); S)

set_option hygiene false in
/-- The object `τ = Λ_S(1)[2]`. -/
local notation "𝛕" => (tateObject Λ S 1)⟦(2 : ℤ)⟧

/-- **Transport of diagonal classes.** Let `φ : W ⟶ W'` be a map of fibre squares `P ×_S P`,
with `a = φ ≫ a'` and `b = φ ≫ b'`, and let `c'` be a diagonal class on `W'`. A class `c` on `W`
whose cycle class `Λ_W ⟶ RΔ_* Λ_P ⟶ La^* Lq^* τ` is the pullback along `φ` of the cycle class of
`c'` is a diagonal class. -/
theorem IsProjectiveLineDiagonalClass.of_hom {W W' : Scheme.{u}} {a b : W ⟶ 𝐏}
    {a' b' : W' ⟶ 𝐏} (sq : IsPullback b a (𝐏 ↘ S) (𝐏 ↘ S))
    (sq' : IsPullback b' a' (𝐏 ↘ S) (𝐏 ↘ S)) (φ : W ⟶ W') (ha : a = φ ≫ a')
    (hb : b = φ ≫ b') (Δ : 𝐏 ⟶ W) (Δ' : 𝐏 ⟶ W')
    [∀ M, IsIso (Adjunction.kernelBaseChange
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) (𝐏 ↘ S))
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) a)
      (leftDerivedUpperStarCompSquareIso (ModuleCat.{u + 1} Λ) a b (𝐏 ↘ S) (b ≫ (𝐏 ↘ S))
        sq.w rfl) M)]
    [∀ M, IsIso (Adjunction.kernelBaseChange
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) (𝐏 ↘ S))
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) b)
      (leftDerivedUpperStarCompSquareIso (ModuleCat.{u + 1} Λ) a b (𝐏 ↘ S) (b ≫ (𝐏 ↘ S))
        sq.w rfl).symm M)]
    [∀ M, IsIso (Adjunction.kernelBaseChange
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) (𝐏 ↘ S))
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) a')
      (leftDerivedUpperStarCompSquareIso (ModuleCat.{u + 1} Λ) a' b' (𝐏 ↘ S) (b' ≫ (𝐏 ↘ S))
        sq'.w rfl) M)]
    [∀ M, IsIso (Adjunction.kernelBaseChange
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) (𝐏 ↘ S))
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) b')
      (leftDerivedUpperStarCompSquareIso (ModuleCat.{u + 1} Λ) a' b' (𝐏 ↘ S) (b' ≫ (𝐏 ↘ S))
        sq'.w rfl).symm M)]
    (c : (R((Δ)_*[ModuleCat.{u + 1} Λ])).obj (𝟙_ _) ⟶
      (L((a)^*[ModuleCat.{u + 1} Λ])).obj ((L(((𝐏 ↘ S))^*[ModuleCat.{u + 1} Λ])).obj 𝛕))
    (c' : (R((Δ')_*[ModuleCat.{u + 1} Λ])).obj (𝟙_ _) ⟶
      (L((a')^*[ModuleCat.{u + 1} Λ])).obj ((L(((𝐏 ↘ S))^*[ModuleCat.{u + 1} Λ])).obj 𝛕))
    (hc' : IsProjectiveLineDiagonalClass Λ S sq' Δ' c')
    (hc : (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) Δ).unit.app (𝟙_ _) ≫
        (R((Δ)_*[ModuleCat.{u + 1} Λ])).map (η (L((Δ)^*[ModuleCat.{u + 1} Λ]))) ≫ c =
      inv (η (L((φ)^*[ModuleCat.{u + 1} Λ]))) ≫
        (L((φ)^*[ModuleCat.{u + 1} Λ])).map
          ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) Δ').unit.app (𝟙_ _) ≫
            (R((Δ')_*[ModuleCat.{u + 1} Λ])).map (η (L((Δ')^*[ModuleCat.{u + 1} Λ]))) ≫ c') ≫
        (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) φ a' a ha).inv.app
          ((L(((𝐏 ↘ S))^*[ModuleCat.{u + 1} Λ])).obj 𝛕)) :
    IsProjectiveLineDiagonalClass Λ S sq Δ c := by
  obtain ⟨-, hA, hB⟩ := hc'
  refine ⟨braiding_leftDerivedUpperStar_shift_tateObject_self Λ a (𝐏 ↘ S) 1 even_two, ?_, ?_⟩
  · have he := leftDerivedUpperStarComp_hom_app_map_leftDerivedUpperStarCompSquareIso_hom_app
      Λ (𝐏 ↘ S) φ ha hb (b ≫ (𝐏 ↘ S)) (b' ≫ (𝐏 ↘ S)) sq.w rfl sq'.w rfl
    have hX : η (L((a)^*[ModuleCat.{u + 1} Λ])) ≫
        ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) Δ).unit.app (𝟙_ _) ≫
          (R((Δ)_*[ModuleCat.{u + 1} Λ])).map (η (L((Δ)^*[ModuleCat.{u + 1} Λ]))) ≫ c) ≫
        (leftDerivedUpperStarCompSquareIso (ModuleCat.{u + 1} Λ) a b (𝐏 ↘ S) (b ≫ (𝐏 ↘ S))
          sq.w rfl).hom.app 𝛕 =
        (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) φ a' a ha).hom.app (𝟙_ _) ≫
          (L((φ)^*[ModuleCat.{u + 1} Λ])).map (η (L((a')^*[ModuleCat.{u + 1} Λ])) ≫
            ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) Δ').unit.app (𝟙_ _) ≫
              (R((Δ')_*[ModuleCat.{u + 1} Λ])).map (η (L((Δ')^*[ModuleCat.{u + 1} Λ]))) ≫ c') ≫
            (leftDerivedUpperStarCompSquareIso (ModuleCat.{u + 1} Λ) a' b' (𝐏 ↘ S)
              (b' ≫ (𝐏 ↘ S)) sq'.w rfl).hom.app 𝛕) ≫
          (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) φ b' b hb).inv.app
            ((L(((𝐏 ↘ S))^*[ModuleCat.{u + 1} Λ])).obj 𝛕) := by
      rw [hc, η_leftDerivedUpperStar_eq_comp φ ha, ← he]
      simp only [Functor.map_comp, Category.assoc, IsIso.hom_inv_id_assoc,
        Iso.inv_hom_id_app_assoc]
    rw [hX, Adjunction.kernelTraceA,
      unit_app_comp_map_comp_inv_kernelBaseChange_of_hom_assoc Λ _ φ ha hb _ _ he]
    rw [Adjunction.kernelTraceA] at hA
    exact hA
  · have he := leftDerivedUpperStarComp_hom_app_map_leftDerivedUpperStarCompSquareIso_hom_app
      Λ (𝐏 ↘ S) φ hb ha (b ≫ (𝐏 ↘ S)) (b' ≫ (𝐏 ↘ S)) rfl sq.w rfl sq'.w
    rw [← leftDerivedUpperStarCompSquareIso_symm (ModuleCat.{u + 1} Λ) a b,
      ← leftDerivedUpperStarCompSquareIso_symm (ModuleCat.{u + 1} Λ) a' b'] at he
    have hX : η (L((b)^*[ModuleCat.{u + 1} Λ])) ≫
        ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) Δ).unit.app (𝟙_ _) ≫
          (R((Δ)_*[ModuleCat.{u + 1} Λ])).map (η (L((Δ)^*[ModuleCat.{u + 1} Λ]))) ≫ c) =
        (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) φ b' b hb).hom.app (𝟙_ _) ≫
          (L((φ)^*[ModuleCat.{u + 1} Λ])).map (η (L((b')^*[ModuleCat.{u + 1} Λ])) ≫
            ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) Δ').unit.app (𝟙_ _) ≫
              (R((Δ')_*[ModuleCat.{u + 1} Λ])).map (η (L((Δ')^*[ModuleCat.{u + 1} Λ]))) ≫ c')) ≫
          (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) φ a' a ha).inv.app
            ((L(((𝐏 ↘ S))^*[ModuleCat.{u + 1} Λ])).obj 𝛕) := by
      rw [hc, η_leftDerivedUpperStar_eq_comp φ hb]
      simp only [Functor.map_comp, Category.assoc, IsIso.hom_inv_id_assoc]
    rw [Adjunction.kernelTraceA] at hB ⊢
    rw [← unit_app_comp_map_comp_inv_kernelBaseChange_of_hom_assoc Λ _ φ hb ha _ _ he
      ((L(((𝐏 ↘ S))^*[ModuleCat.{u + 1} Λ])).obj 𝛕), ← hX] at hB
    exact hB

set_option hygiene false in
/-- The projective line `W = ℙ¹_P = P ×_S P` over `P = ℙ¹_S`. -/
local notation "𝐖" => ℙ(Option (ULift.{u} (Fin 1)); ℙ(Option (ULift.{u} (Fin 1)); S))

set_option hygiene false in
/-- The second projection `b = map q : W ⟶ P`. -/
local notation "𝐛" => ProjectiveSpace.map (Option (ULift.{u} (Fin 1))) (𝐏 ↘ S)

set_option hygiene false in
/-- The diagonal `Δ : P ⟶ W`. -/
local notation "𝐝" => ProjectiveSpace.diagonal (Option (ULift.{u} (Fin 1))) S

/-- `AlgebraicGeometry.Etale.isIso_projectiveLineKernelSquareIso_kernelBaseChange`, in the form of
`AlgebraicGeometry.Etale.IsProjectiveLineDiagonalClass`. -/
instance isIso_kernelBaseChange_isPullback_map_fst
    (M : _root_.DerivedCategory (Sheaf 𝐏.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    IsIso (Adjunction.kernelBaseChange
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) (𝐏 ↘ S))
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) (𝐖 ↘ 𝐏))
      (leftDerivedUpperStarCompSquareIso (ModuleCat.{u + 1} Λ) (𝐖 ↘ 𝐏) 𝐛 (𝐏 ↘ S) (𝐛 ≫ (𝐏 ↘ S))
        (ProjectiveSpace.isPullback_map _ (𝐏 ↘ S)).w rfl) M) :=
  isIso_projectiveLineKernelSquareIso_kernelBaseChange Λ S M

/-- `AlgebraicGeometry.Etale.isIso_projectiveLineKernelSquareIso_symm_kernelBaseChange`, in the
form of `AlgebraicGeometry.Etale.IsProjectiveLineDiagonalClass`. -/
instance isIso_kernelBaseChange_isPullback_map_snd
    (M : _root_.DerivedCategory (Sheaf 𝐏.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    IsIso (Adjunction.kernelBaseChange
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) (𝐏 ↘ S))
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) 𝐛)
      (leftDerivedUpperStarCompSquareIso (ModuleCat.{u + 1} Λ) (𝐖 ↘ 𝐏) 𝐛 (𝐏 ↘ S) (𝐛 ≫ (𝐏 ↘ S))
        (ProjectiveSpace.isPullback_map _ (𝐏 ↘ S)).w rfl).symm M) :=
  isIso_projectiveLineKernelSquareIso_symm_kernelBaseChange Λ S M

/-- The Gysin map of the diagonal of `W = ℙ¹_P` is a diagonal class. -/
theorem isProjectiveLineDiagonalClass_projectiveLineDiagonalGysin :
    IsProjectiveLineDiagonalClass Λ S (ProjectiveSpace.isPullback_map _ (𝐏 ↘ S)) 𝐝
      (projectiveLineDiagonalGysin Λ S) :=
  ⟨braiding_leftDerivedUpperStar_shift_tateObject_self Λ _ _ 1 even_two,
    projectiveLineDiagonalGysin_integral_fst Λ S, projectiveLineDiagonalGysin_integral_snd Λ S⟩

/-- **Diagonal classes on a fibre square of the projective line.** Let `W = P ×_S P` be a fibre
square with projections `a, b : W ⟶ P` and let `φ : W ⟶ ℙ¹_P` be a map with `a = φ ≫ (ℙ¹_P ↘ P)`
and `b = φ ≫ map q`. A class `c : RΔ_* Λ_P ⟶ La^* Lq^* τ` whose cycle class
`Λ_W ⟶ RΔ_* Λ_P ⟶ La^* Lq^* τ` is the pullback along `φ` of the cycle class `δ = c₁(𝒪(Δ))` of
the diagonal of `ℙ¹_P` is a diagonal class. -/
theorem isProjectiveLineDiagonalClass_of_cycleClass {W : Scheme.{u}} {a b : W ⟶ 𝐏}
    (sq : IsPullback b a (𝐏 ↘ S) (𝐏 ↘ S)) (φ : W ⟶ 𝐖) (ha : a = φ ≫ (𝐖 ↘ 𝐏)) (hb : b = φ ≫ 𝐛)
    (Δ : 𝐏 ⟶ W)
    [∀ M, IsIso (Adjunction.kernelBaseChange
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) (𝐏 ↘ S))
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) a)
      (leftDerivedUpperStarCompSquareIso (ModuleCat.{u + 1} Λ) a b (𝐏 ↘ S) (b ≫ (𝐏 ↘ S))
        sq.w rfl) M)]
    [∀ M, IsIso (Adjunction.kernelBaseChange
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) (𝐏 ↘ S))
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) b)
      (leftDerivedUpperStarCompSquareIso (ModuleCat.{u + 1} Λ) a b (𝐏 ↘ S) (b ≫ (𝐏 ↘ S))
        sq.w rfl).symm M)]
    (c : (R((Δ)_*[ModuleCat.{u + 1} Λ])).obj (𝟙_ _) ⟶
      (L((a)^*[ModuleCat.{u + 1} Λ])).obj ((L(((𝐏 ↘ S))^*[ModuleCat.{u + 1} Λ])).obj 𝛕))
    (hc : (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) Δ).unit.app (𝟙_ _) ≫
        (R((Δ)_*[ModuleCat.{u + 1} Λ])).map (η (L((Δ)^*[ModuleCat.{u + 1} Λ]))) ≫ c =
      inv (η (L((φ)^*[ModuleCat.{u + 1} Λ]))) ≫
        (L((φ)^*[ModuleCat.{u + 1} Λ])).map
          (cartierKummerCycleClass Λ 𝐝 (supportedTatePure_projectiveSpaceDiagonal_line Λ S) ≫
            (projectiveLineDiagonalTateIso Λ S).hom) ≫
        (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) φ (𝐖 ↘ 𝐏) a ha).inv.app
          ((L(((𝐏 ↘ S))^*[ModuleCat.{u + 1} Λ])).obj 𝛕)) :
    IsProjectiveLineDiagonalClass Λ S sq Δ c :=
  IsProjectiveLineDiagonalClass.of_hom Λ S sq (ProjectiveSpace.isPullback_map _ (𝐏 ↘ S)) φ ha hb
    Δ 𝐝 c (projectiveLineDiagonalGysin Λ S)
    (isProjectiveLineDiagonalClass_projectiveLineDiagonalGysin Λ S)
    (by rw [hc, unit_app_comp_map_η_comp_projectiveLineDiagonalGysin])

end ProjectiveLine

end Etale

end AlgebraicGeometry
