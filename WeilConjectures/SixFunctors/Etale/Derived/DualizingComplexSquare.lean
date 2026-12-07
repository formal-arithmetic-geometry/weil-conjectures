/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Adjunction.SectionIntegral
public import WeilConjectures.SixFunctors.Etale.Derived.DualBaseChangeCounit
public import WeilConjectures.SixFunctors.Etale.Derived.LowerShriekCompIsoAssoc
public import WeilConjectures.SixFunctors.Etale.Derived.VerdierExchange
public import WeilConjectures.Tactic.ExactModProofs

/-!
# The composition isomorphisms of the dualizing complexes around a square

Let `ι ≫ c = d ≫ Δ` be a commutative square of schemes over a base `S`, through `a_P` on the
target of `c` and `a = Δ ≫ a_P`. The composition isomorphisms `Rf^! ω ≅ ω` of the dualizing
complexes (`AlgebraicGeometry.Etale.rightDerivedUpperShriekDualizingComplexIso`) are compatible
with the conjugate `Rd^! RΔ^! ⟶ Rι^! Rc^!` of the composition law of the square
(`AlgebraicGeometry.Etale.rightDerivedUpperShriekDualizingComplexIso_square`).

## Implementation details

All maps are components at the unit of conjugates of composition isomorphisms of the lower shriek,
and the statement is `CategoryTheory.Adjunction.conjugateEquiv_square_app` applied to the
associativity of the composition isomorphisms
(`AlgebraicGeometry.Etale.rightDerivedLowerShriekCompIso_square`).
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ]

/-- The dualizing complexes along equal structure morphisms are equal. -/
lemma dualizingComplex_eq_of_eq {X S : Scheme.{u}} {f f' : X ⟶ S} [HasCompactification f]
    [HasCompactification f'] (e : f = f') : dualizingComplex Λ f = dualizingComplex Λ f' := by
  subst e
  rfl

/-- The identification of the dualizing complexes along equal structure morphisms is the
component at the unit of the conjugate of `R(f')_! ≅ R(f)_!`. -/
lemma eqToHom_dualizingComplex_eq_of_eq {X S : Scheme.{u}} {f f' : X ⟶ S}
    [HasCompactification f] [HasCompactification f'] (e : f = f') :
    eqToHom (dualizingComplex_eq_of_eq Λ e) =
      (conjugateEquiv (rightDerivedUpperShriekAdjunction Λ f)
        (rightDerivedUpperShriekAdjunction Λ f')
        (rightDerivedLowerShriekCongrIso Λ e.symm).hom).app (𝟙_ _) := by
  subst e
  simp [rightDerivedLowerShriekCongrIso_refl, dualizingComplex]

section CompIso

variable {X Y S : Scheme.{u}} (f : X ⟶ Y) (aY : Y ⟶ S) [HasCompactification f]
  [HasCompactification aY] [HasCompactification (f ≫ aY)]
  (e : R(f ≫ aY)_![ModuleCat.{u + 1} Λ] ≅
    R(f)_![ModuleCat.{u + 1} Λ] ⋙ R(aY)_![ModuleCat.{u + 1} Λ])

/-- The isomorphism `Rf^! ω_Y ≅ ω_X` is the component at the unit of the conjugate of the
composition isomorphism. -/
lemma rightDerivedUpperShriekDualizingComplexIso_hom :
    (rightDerivedUpperShriekDualizingComplexIso Λ f aY e).hom =
      (conjugateEquiv ((rightDerivedUpperShriekAdjunction Λ f).comp
          (rightDerivedUpperShriekAdjunction Λ aY))
        (rightDerivedUpperShriekAdjunction Λ (f ≫ aY)) e.hom).app (𝟙_ _) := by
  simp only [rightDerivedUpperShriekDualizingComplexIso, Iso.app_hom, Iso.symm_hom,
    Adjunction.rightAdjointUniq_ofNatIsoLeft, conjugateIsoEquiv_apply_inv, Iso.symm_inv]

/-- The inverse of the isomorphism `Rf^! ω_Y ≅ ω_X` is the component at the unit of the conjugate
of the inverse of the composition isomorphism. -/
lemma rightDerivedUpperShriekDualizingComplexIso_inv :
    (rightDerivedUpperShriekDualizingComplexIso Λ f aY e).inv =
      (conjugateEquiv (rightDerivedUpperShriekAdjunction Λ (f ≫ aY))
        ((rightDerivedUpperShriekAdjunction Λ f).comp
          (rightDerivedUpperShriekAdjunction Λ aY)) e.inv).app (𝟙_ _) := by
  simp only [rightDerivedUpperShriekDualizingComplexIso, Iso.app_inv, Iso.symm_inv,
    Adjunction.rightAdjointUniq_ofNatIsoLeft, conjugateIsoEquiv_apply_hom, Iso.symm_hom]

end CompIso

section Congr

variable {X Y : Scheme.{u}}

omit [Finite Λ] in
private lemma congrIso_hom_app_comp_hom_app {f f' f'' : X ⟶ Y} [HasCompactification f]
    [HasCompactification f'] [HasCompactification f''] (e : f = f') (e' : f' = f'')
    (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (rightDerivedLowerShriekCongrIso Λ e).hom.app K ≫
        (rightDerivedLowerShriekCongrIso Λ e').hom.app K =
      (rightDerivedLowerShriekCongrIso Λ (e.trans e')).hom.app K := by
  subst e e'
  simp [rightDerivedLowerShriekCongrIso_refl]

omit [Finite Λ] in
private lemma congrIso_inv {f f' : X ⟶ Y} [HasCompactification f] [HasCompactification f']
    (e : f = f') :
    (rightDerivedLowerShriekCongrIso Λ e).inv = (rightDerivedLowerShriekCongrIso Λ e.symm).hom := by
  subst e
  simp [rightDerivedLowerShriekCongrIso_refl]

/-- The composition isomorphism of the lower shriek is natural in the first morphism. -/
private lemma compIso_hom_app_comp_map_congrIso {S : Scheme.{u}} {f f' : X ⟶ Y} (g : Y ⟶ S)
    [HasCompactification f] [HasCompactification f'] [HasCompactification g]
    [HasCompactification (f ≫ g)] [QuasiCompact (f ≫ g)] [HasCompactification (f' ≫ g)]
    [QuasiCompact (f' ≫ g)] (e : f = f')
    (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (rightDerivedLowerShriekCompIso Λ f g).hom.app K ≫
        (R(g)_![ModuleCat.{u + 1} Λ]).map ((rightDerivedLowerShriekCongrIso Λ e).hom.app K) =
      (rightDerivedLowerShriekCongrIso Λ (e ▸ rfl : f ≫ g = f' ≫ g)).hom.app K ≫
        (rightDerivedLowerShriekCompIso Λ f' g).hom.app K := by
  subst e
  simp [rightDerivedLowerShriekCongrIso_refl]

end Congr

section Square

variable {F C X P S : Scheme.{u}} {ι : F ⟶ C} {d : F ⟶ X} {c : C ⟶ P} {Δ : X ⟶ P} {aP : P ⟶ S}
  {a : X ⟶ S} [HasCompactification ι] [HasCompactification c] [HasCompactification d]
  [HasCompactification Δ] [HasCompactification aP] [HasCompactification a]
  [QuasiCompact ι] [QuasiCompact c] [QuasiCompact d] [QuasiCompact Δ] [QuasiCompact aP]
  [HasCompactification (ι ≫ c)] [QuasiCompact (ι ≫ c)] [HasCompactification (d ≫ Δ)]
  [QuasiCompact (d ≫ Δ)] [HasCompactification (c ≫ aP)] [QuasiCompact (c ≫ aP)]
  [HasCompactification (Δ ≫ aP)] [QuasiCompact (Δ ≫ aP)] [HasCompactification (d ≫ a)]
  [QuasiCompact (d ≫ a)] [HasCompactification (ι ≫ c ≫ aP)] [QuasiCompact (ι ≫ c ≫ aP)]

/-- **The composition isomorphisms of the lower shriek around a square over a base**: for a
commutative square `ι ≫ c = d ≫ Δ` and `Δ ≫ a_P = a`, the two isomorphisms
`R(c ≫ a_P)_! Rι_! ≅ Ra_! Rd_!` through the square and through `R(ι ≫ c ≫ a_P)_! = R(d ≫ a)_!`
agree. -/
lemma rightDerivedLowerShriekCompIso_square (w : ι ≫ c = d ≫ Δ) (hΔ : Δ ≫ aP = a)
    (hb : d ≫ a = ι ≫ c ≫ aP)
    (K : DerivedCategory (Sheaf F.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (rightDerivedLowerShriekCompIso Λ c aP).hom.app ((R(ι)_![ModuleCat.{u + 1} Λ]).obj K) ≫
        (R(aP)_![ModuleCat.{u + 1} Λ]).map ((rightDerivedLowerShriekSquareIso Λ w).hom.app K) ≫
        (rightDerivedLowerShriekCompIso Λ Δ aP).inv.app ((R(d)_![ModuleCat.{u + 1} Λ]).obj K) ≫
        (rightDerivedLowerShriekCongrIso Λ hΔ).hom.app ((R(d)_![ModuleCat.{u + 1} Λ]).obj K) =
      (rightDerivedLowerShriekCompIso Λ ι (c ≫ aP)).inv.app K ≫
        (rightDerivedLowerShriekCongrIso Λ hb).inv.app K ≫
        (rightDerivedLowerShriekCompIso Λ d a).hom.app K := by
  subst hΔ
  have : HasCompactification ((ι ≫ c) ≫ aP) := HasCompactification.of_eq (Category.assoc _ _ _).symm
  have : QuasiCompact ((ι ≫ c) ≫ aP) := by rw [Category.assoc]; infer_instance
  have : HasCompactification ((d ≫ Δ) ≫ aP) := by rw [Category.assoc]; infer_instance
  have : QuasiCompact ((d ≫ Δ) ≫ aP) := by rw [Category.assoc]; infer_instance
  have h₁ := rightDerivedLowerShriekCompIso_assoc_app Λ ι c aP K
  have h₂ := rightDerivedLowerShriekCompIso_assoc_app Λ d Δ aP K
  have h₃ := compIso_hom_app_comp_map_congrIso Λ aP w K
  rw [← cancel_epi ((rightDerivedLowerShriekCompIso Λ ι (c ≫ aP)).hom.app K), ← reassoc_of% h₁]
  simp only [rightDerivedLowerShriekSquareIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.map_comp, Category.assoc, Iso.hom_inv_id_app_assoc]
  have h₂' : (rightDerivedLowerShriekCompIso Λ (d ≫ Δ) aP).hom.app K ≫
      (R(aP)_![ModuleCat.{u + 1} Λ]).map ((rightDerivedLowerShriekCompIso Λ d Δ).hom.app K) =
      (rightDerivedLowerShriekCongrIso Λ (Category.assoc d Δ aP)).hom.app K ≫
        (rightDerivedLowerShriekCompIso Λ d (Δ ≫ aP)).hom.app K ≫
        (rightDerivedLowerShriekCompIso Λ Δ aP).hom.app ((R(d)_![ModuleCat.{u + 1} Λ]).obj K) := by
    rw [← h₂, Iso.hom_inv_id_app_assoc]
  rw [← Functor.map_comp_assoc, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id,
    Category.id_comp, reassoc_of% h₃, reassoc_of% h₂', Iso.hom_inv_id_app_assoc]
  rw [congrIso_inv, reassoc_of% congrIso_hom_app_comp_hom_app,
    reassoc_of% congrIso_hom_app_comp_hom_app, congrIso_inv, rightDerivedLowerShriekCongrIso_refl,
    Iso.refl_hom, NatTrans.id_app, Category.comp_id]

/-- **The composition isomorphisms of the dualizing complexes around a square**: for a commutative
square `ι ≫ c = d ≫ Δ` over a base `S` through `a_P` and `a = Δ ≫ a_P`, the identifications
```
Rd^! ω_a = Rd^! ω_{Δ ≫ a_P} ≅ Rd^! RΔ^! ω_P --Θ--> Rι^! Rc^! ω_P ≅ Rι^! ω_{c ≫ a_P}
```
and `Rd^! ω_a ≅ ω_{d ≫ a} = ω_{ι ≫ c ≫ a_P} ≅ Rι^! ω_{c ≫ a_P}` agree, where `Θ` is the
conjugate of the composition law of the square. -/
theorem rightDerivedUpperShriekDualizingComplexIso_square (w : ι ≫ c = d ≫ Δ) (hΔ : Δ ≫ aP = a)
    (hb : d ≫ a = ι ≫ c ≫ aP) :
    (R(d)^![Λ]).map (eqToHom (dualizingComplex_eq_of_eq Λ hΔ.symm) ≫
        (rightDerivedUpperShriekDualizingComplexIso Λ Δ aP
          (rightDerivedLowerShriekCompIso Λ Δ aP)).inv) ≫
      (conjugateEquiv ((rightDerivedUpperShriekAdjunction Λ d).comp
          (rightDerivedUpperShriekAdjunction Λ Δ))
        ((rightDerivedUpperShriekAdjunction Λ ι).comp (rightDerivedUpperShriekAdjunction Λ c))
        (rightDerivedLowerShriekSquareIso Λ w).hom).app (dualizingComplex Λ aP) ≫
      (R(ι)^![Λ]).map (rightDerivedUpperShriekDualizingComplexIso Λ c aP
        (rightDerivedLowerShriekCompIso Λ c aP)).hom =
    (rightDerivedUpperShriekDualizingComplexIso Λ d a (rightDerivedLowerShriekCompIso Λ d a)).hom ≫
      eqToHom (dualizingComplex_eq_of_eq Λ hb) ≫
      (rightDerivedUpperShriekDualizingComplexIso Λ ι (c ≫ aP)
        (rightDerivedLowerShriekCompIso Λ ι (c ≫ aP))).inv := by
  rw [eqToHom_dualizingComplex_eq_of_eq Λ hΔ.symm, eqToHom_dualizingComplex_eq_of_eq Λ hb,
    rightDerivedUpperShriekDualizingComplexIso_inv, rightDerivedUpperShriekDualizingComplexIso_inv,
    rightDerivedUpperShriekDualizingComplexIso_hom, rightDerivedUpperShriekDualizingComplexIso_hom]
  have h := Adjunction.conjugateEquiv_square_app (rightDerivedUpperShriekAdjunction Λ ι)
    (rightDerivedUpperShriekAdjunction Λ c) (rightDerivedUpperShriekAdjunction Λ d)
    (rightDerivedUpperShriekAdjunction Λ Δ) (rightDerivedUpperShriekAdjunction Λ aP)
    (rightDerivedUpperShriekAdjunction Λ a) (rightDerivedUpperShriekAdjunction Λ (Δ ≫ aP))
    (rightDerivedUpperShriekAdjunction Λ (c ≫ aP)) (rightDerivedUpperShriekAdjunction Λ (d ≫ a))
    (rightDerivedUpperShriekAdjunction Λ (ι ≫ c ≫ aP)) (rightDerivedLowerShriekSquareIso Λ w)
    (rightDerivedLowerShriekCompIso Λ c aP) (rightDerivedLowerShriekCompIso Λ Δ aP)
    (rightDerivedLowerShriekCompIso Λ d a) (rightDerivedLowerShriekCompIso Λ ι (c ≫ aP))
    (rightDerivedLowerShriekCongrIso Λ hΔ) (rightDerivedLowerShriekCongrIso Λ hb)
    (rightDerivedLowerShriekCompIso_square Λ w hΔ hb) (𝟙_ _)
  rw [congrIso_inv] at h
  dsimp only [Functor.comp_obj] at h
  dsimp only [dualizingComplex, Functor.comp_obj]
  exact_mod_proofs h

end Square

end AlgebraicGeometry.Etale
