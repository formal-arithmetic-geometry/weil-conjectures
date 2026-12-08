/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.GrothendieckLefschetz.KernelPairing
public import WeilConjectures.SixFunctors.Etale.Derived.UpperStarCompCoherence
public import WeilConjectures.SixFunctors.Etale.Derived.UpperStarMonoidal.Unitor

/-!
# Composition isomorphisms for the pulled back kernel point of a graph on the point

Coherences of the composition isomorphisms of the derived pullbacks used to compute the pull back
of the kernel point of a graph on the point
(`WeilConjectures.TraceFormula.GrothendieckLefschetz.KernelPairingPointGraphKernel`).
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped CategoryTheory.Functor

namespace CategoryTheory.Functor.Monoidal

variable {CQ CP CS CX : Type*} [Category CQ] [Category CP] [Category CS] [Category CX]
  [MonoidalCategory CQ] [MonoidalCategory CP] [MonoidalCategory CS] [MonoidalCategory CX]

/-- The unit part of the coherence of two composition isomorphisms `Lq ≅ Lc Lδ` and
`Lc ≅ Lp₁ La` of monoidal functors compatible with the counits `η`. -/
lemma comp_unit_eq (Lq : CQ ⥤ CP) [Lq.Monoidal] (Lδ : CQ ⥤ CS) [Lδ.Monoidal] (Lc : CS ⥤ CP)
    [Lc.Monoidal] (La : CS ⥤ CX) [La.Monoidal] (Lp₁ : CX ⥤ CP) [Lp₁.Monoidal]
    (Φ : Lq ≅ Lδ ⋙ Lc) (Ψ : Lc ≅ La ⋙ Lp₁) (uq : Lq.obj (𝟙_ CQ) ⟶ 𝟙_ CP)
    (uδ : Lδ.obj (𝟙_ CQ) ⟶ 𝟙_ CS) (huq : uq = η Lq) (huδ : uδ = η Lδ)
    (hΦ : Φ.hom.app (𝟙_ CQ) ≫ Lc.map (η Lδ) ≫ η Lc = η Lq)
    (hΨ : Ψ.hom.app (𝟙_ CS) ≫ Lp₁.map (η La) ≫ η Lp₁ = η Lc) :
    Φ.hom.app _ ≫ Lc.map uδ ≫ Ψ.hom.app _ = uq ≫ ε Lp₁ ≫ Lp₁.map (ε La) := by
  subst huq huδ
  rw [← hΦ, ← hΨ]
  simp only [Category.assoc, ← Functor.map_comp, η_ε, Functor.map_id, η_ε_assoc]
  exact (Category.comp_id _).symm

end CategoryTheory.Functor.Monoidal

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

attribute [local instance] _root_.DerivedCategory.braidedCategory' leftDerivedUpperStarMonoidal

variable {Λ : Type (u + 1)} [CommRing Λ]

/-- The unit part of the coherence of the composition isomorphisms `L(c ≫ δ)^* ≅ Lc^* Lδ^*` and
`L(p₁ ≫ a)^* ≅ Lp₁^* La^*`, with the units `Lf^* Λ ≅ Λ`. -/
lemma leftDerivedUpperStarComp_unit_eq {P Q S X : Scheme.{u}} (q : P ⟶ Q) (δ : S ⟶ Q)
    (c : P ⟶ S) (p₁ : P ⟶ X) (a : X ⟶ S) (hq : q = c ≫ δ) (hc : c = p₁ ≫ a) :
    (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) c δ q hq).hom.app (𝟙_ _) ≫
      (L((c)^*[ModuleCat.{u + 1} Λ])).map (leftDerivedUpperStarUnitIso _ δ).hom ≫
      (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) p₁ a c hc).hom.app (𝟙_ _) =
    (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) q).hom ≫
      ε (L((p₁)^*[ModuleCat.{u + 1} Λ])) ≫
      (L((p₁)^*[ModuleCat.{u + 1} Λ])).map (ε (L((a)^*[ModuleCat.{u + 1} Λ]))) :=
  Functor.Monoidal.comp_unit_eq _ _ _ _ _ _ _ _ _ (leftDerivedUpperStarUnitIso_hom_eq_η q)
    (leftDerivedUpperStarUnitIso_hom_eq_η δ)
    (leftDerivedUpperStarComp_hom_app_unit (ModuleCat.{u + 1} Λ) c δ q hq)
    (leftDerivedUpperStarComp_hom_app_unit (ModuleCat.{u + 1} Λ) p₁ a c hc)

/-- For a section `δ` of `π`, the composition isomorphisms `Lq^* ≅ Lc^* Lδ^*` and
`L(q ≫ π)^* ≅ Lπ^* Lq^*` combine, along `c = q ≫ π`, to `Lc^*` of `Lδ^* Lπ^* ≅ L(𝟙)^* ≅ 𝟭`. -/
lemma leftDerivedUpperStarComp_inv_app_comp_inv_app_section {P Q S : Scheme.{u}} (q : P ⟶ Q)
    (δ : S ⟶ Q) (c : P ⟶ S) (π : Q ⟶ S) (hq : q = c ≫ δ) (hπ : δ ≫ π = 𝟙 S)
    (hc : c = q ≫ π) (M : _root_.DerivedCategory (Sheaf S.smallEtaleTopology
      (ModuleCat.{u + 1} Λ))) :
    (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) c δ q hq).inv.app
        ((L((π)^*[ModuleCat.{u + 1} Λ])).obj M) ≫
      (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) q π c hc).inv.app M =
    (L((c)^*[ModuleCat.{u + 1} Λ])).map
      ((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) δ π (𝟙 S) hπ.symm).inv.app M ≫
        (leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) S).hom.app M) := by
  have h := map_leftDerivedUpperStarComp_inv_app_leftDerivedUpperStarComp_inv_app
    (ModuleCat.{u + 1} Λ) c δ π q (𝟙 S) c hq hπ.symm hc M
  have hu := leftDerivedUpperStarComp_id_right_hom_app (ModuleCat.{u + 1} Λ) c M
  rw [← h, Functor.map_comp]
  congr 1
  rw [← cancel_epi ((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) c (𝟙 S) c
    (Category.comp_id c).symm).hom.app M), Iso.hom_inv_id_app, hu]

/-- The comparison `Lq^* Lπ^* ≅ L(q ≫ π)^* ≅ Lp^* La^*` read through `Lq^* ≅ Lc^* Lδ^*`, for a
section `δ` of `π`, is `Lc^*` of `Lδ^* Lπ^* ≅ 𝟭` followed by `Lc^* ≅ Lp₁^* La^*` and the square
isomorphism `Lp₁^* La^* ≅ Lp^* La^*` through `d = p₁ ≫ a = p ≫ a`. -/
lemma leftDerivedUpperStarComp_inv_app_comp_inv_app_comp_hom_app {P Q S X : Scheme.{u}}
    (q : P ⟶ Q) (δ : S ⟶ Q) (c c' d : P ⟶ S) (π : Q ⟶ S) (p₁ p : P ⟶ X) (a : X ⟶ S)
    (hq : q = c ≫ δ) (hπ : δ ≫ π = 𝟙 S) (hc' : c' = q ≫ π) (w : c' = p ≫ a)
    (hc : c = p₁ ≫ a) (hd : d = p₁ ≫ a) (hd' : d = p ≫ a)
    (M : _root_.DerivedCategory (Sheaf S.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) c δ q hq).inv.app
        ((L((π)^*[ModuleCat.{u + 1} Λ])).obj M) ≫
      (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) q π c' hc').inv.app M ≫
      (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) p a c' w).hom.app M =
    (L((c)^*[ModuleCat.{u + 1} Λ])).map
        ((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) δ π (𝟙 S) hπ.symm).inv.app M ≫
          (leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) S).hom.app M) ≫
      (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) p₁ a c hc).hom.app M ≫
      (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) p₁ a d hd).inv.app M ≫
      (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) p a d hd').hom.app M := by
  obtain rfl : c' = c := by rw [hc', hq, Category.assoc, hπ, Category.comp_id]
  obtain rfl : d = c' := hd.trans hc.symm
  rw [← leftDerivedUpperStarComp_inv_app_comp_inv_app_section q δ _ π hq hπ hc' M,
    Iso.hom_inv_id_app_assoc, Category.assoc]

end AlgebraicGeometry.Etale
