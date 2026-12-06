/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.GrothendieckLefschetz.FrobeniusPullback
public import WeilConjectures.SixFunctors.Etale.Derived.LowerShriekBaseChangePaste
public import WeilConjectures.SixFunctors.Etale.Derived.LowerShriekLowerStarExchange
public import WeilConjectures.SixFunctors.Etale.Derived.LowerShriekCompIsoExchangeCompatible
public import WeilConjectures.SixFunctors.Etale.Derived.UpperStarCompCoherence
public import WeilConjectures.SixFunctors.Etale.Derived.EtaleLowerShriekCompactificationBaseChange
public import WeilConjectures.SixFunctors.Etale.Derived.LowerShriekBaseChangeIsoMate

/-!
# Base change of the pullbacks along proper morphisms

Let `Λ` be a finite coefficient ring. For a proper morphism `r : X ⟶ X''` over `f'' : X'' ⟶ Y`
the pullback `r^♯ : Rf''_! ⟶ Lr^* ⋙ R(r ≫ f'')_!`
(`AlgebraicGeometry.Etale.lowerShriekPullbackOfComp`) is built from the unit of
`Lr^* ⊣ Rr_*`. For cartesian squares `p ≫ r = t ≫ q` and `q ≫ f'' = f' ≫ a`, the compact-support
base change `Ex_!` of the pasted rectangle carries `La^*(r^♯)` to the pullback `t^♯` composed with
the base change of the lower square and the square isomorphism of the derived pullbacks of the
upper square
(`AlgebraicGeometry.Etale.map_lowerShriekPullbackOfComp_app_comp_rightDerivedLowerShriekBaseChangeMap_app`).

## Implementation details

The proof transports the unit of `Lr^* ⊣ Rr_*` through the vertical pasting of the
compact-support base change maps, using that `Rr_! ≅ Rr_*` intertwines `Ex_!` and the derived
base change map `Ex_*` of the upper square, whose unit form is the square isomorphism.
-/

@[expose] public section

universe u

open CategoryTheory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ]

section Pullback

variable {s X Y : Scheme.{u}} {a : X ⟶ s} {a' : Y ⟶ s} [QuasiCompact a] [HasCompactification a]
  [QuasiCompact a'] [HasCompactification a']

omit [QuasiCompact a'] in
/-- The component of the pullback `u^♯` along a proper morphism `u` with `u ≫ a' = a`. -/
lemma lowerShriekPullbackOfComp_app (u : X ⟶ Y) [IsProper u] (h : u ≫ a' = a)
    [HasCompactification (u ≫ a')] [QuasiCompact (u ≫ a')]
    (K : DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (lowerShriekPullbackOfComp Λ u h).app K =
      (R(a')_![ModuleCat.{u + 1} Λ]).map
          ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) u).unit.app K) ≫
        (R(a')_![ModuleCat.{u + 1} Λ]).map
          ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) u).inv.app
            ((L((u)^*[ModuleCat.{u + 1} Λ])).obj K)) ≫
        (rightDerivedLowerShriekCompIso Λ u a').inv.app ((L((u)^*[ModuleCat.{u + 1} Λ])).obj K) ≫
        (rightDerivedLowerShriekCongrIso Λ h).hom.app ((L((u)^*[ModuleCat.{u + 1} Λ])).obj K) :=
  pullbackOfComp_app (lowerShriekPullbackOfComp Λ u h)
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) u)
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) u)
    (rightDerivedLowerShriekCompIso Λ u a') (rightDerivedLowerShriekCongrIso Λ h) rfl K

end Pullback

section BaseChange

variable {X X'a X'b X'ab Y Y' : Scheme.{u}} {p : X'a ⟶ X} {t : X'a ⟶ X'ab} {r : X ⟶ X'b}
  {q : X'ab ⟶ X'b} {f' : X'ab ⟶ Y'} {f'' : X'b ⟶ Y} {a : Y' ⟶ Y} [IsProper r] [IsProper t]
  [QuasiCompact f'] [HasCompactification f'] [QuasiCompact f''] [HasCompactification f'']

/-- The unit of `Lr^* ⊣ Rr_*`, read through `Rr_! ≅ Rr_*`, is carried by the compact-support
base change of a cartesian square `p ≫ r = t ≫ q` with `r` and `t` proper to the unit of
`Lt^* ⊣ Rt_*` followed by the square isomorphism of the derived pullbacks. -/
lemma map_unit_comp_rightDerivedLowerShriekBaseChangeMap_app (hT : IsPullback p t r q)
    (M : DerivedCategory (Sheaf X'b.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (L((q)^*[ModuleCat.{u + 1} Λ])).map
        ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) r).unit.app M ≫
          (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) r).inv.app
            ((L((r)^*[ModuleCat.{u + 1} Λ])).obj M)) ≫
      (rightDerivedLowerShriekBaseChangeMap Λ hT).app ((L((r)^*[ModuleCat.{u + 1} Λ])).obj M) =
    ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) t).unit.app
        ((L((q)^*[ModuleCat.{u + 1} Λ])).obj M) ≫
      (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) t).inv.app
        ((L((t)^*[ModuleCat.{u + 1} Λ])).obj ((L((q)^*[ModuleCat.{u + 1} Λ])).obj M))) ≫
      (R(t)_![ModuleCat.{u + 1} Λ]).map
        ((derivedSquareUpperStarIso (ModuleCat.{u + 1} Λ) hT.toCommSq).hom.app M) := by
  have h₁ := map_unit_derivedBaseChangeMap_app (ModuleCat.{u + 1} Λ) hT.toCommSq M
  rw [Functor.map_comp, Category.assoc,
    leftDerivedUpperStar_map_lowerStarIso_inv_comp_rightDerivedLowerShriekBaseChangeMap,
    reassoc_of% h₁, Category.assoc]
  have h₂ := (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) t).inv.naturality
    (X := (L((t)^*[ModuleCat.{u + 1} Λ])).obj ((L((q)^*[ModuleCat.{u + 1} Λ])).obj M))
    (Y := (L((p)^*[ModuleCat.{u + 1} Λ])).obj ((L((r)^*[ModuleCat.{u + 1} Λ])).obj M))
    ((derivedSquareUpperStarIso (ModuleCat.{u + 1} Λ) hT.toCommSq).hom.app M)
  exact congrArg (CategoryStruct.comp _) h₂

omit [QuasiCompact f''] in
/-- **Base change of the pullback along a proper morphism**: for cartesian squares
`p ≫ r = t ≫ q` (with `r` and `t` proper) and `q ≫ f'' = f' ≫ a`, with outer rectangle
`p ≫ g = g' ≫ a` where `g = r ≫ f''` and `g' = t ≫ f'`, the compact-support base change of the
rectangle carries `La^*(r^♯)` to the base change of the lower square followed by `t^♯` and the
square isomorphism `Lt^* Lq^* ≅ Lp^* Lr^*`. -/
theorem map_lowerShriekPullbackOfComp_app_comp_rightDerivedLowerShriekBaseChangeMap_app
    {g : X ⟶ Y} {g' : X'a ⟶ Y'} [QuasiCompact g] [HasCompactification g] [QuasiCompact g']
    [HasCompactification g'] (hT : IsPullback p t r q) (hQ : IsPullback q f' f'' a)
    (hP : IsPullback p g' g a) (hg : r ≫ f'' = g) (hg' : t ≫ f' = g')
    (M : DerivedCategory (Sheaf X'b.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (L((a)^*[ModuleCat.{u + 1} Λ])).map ((lowerShriekPullbackOfComp Λ r hg).app M) ≫
      (rightDerivedLowerShriekBaseChangeMap Λ hP).app ((L((r)^*[ModuleCat.{u + 1} Λ])).obj M) =
    (rightDerivedLowerShriekBaseChangeMap Λ hQ).app M ≫
      (lowerShriekPullbackOfComp Λ t hg').app ((L((q)^*[ModuleCat.{u + 1} Λ])).obj M) ≫
      (R(g')_![ModuleCat.{u + 1} Λ]).map
        ((derivedSquareUpperStarIso (ModuleCat.{u + 1} Λ) hT.toCommSq).hom.app M) := by
  subst hg hg'
  have hV := rightDerivedLowerShriekBaseChangeMap_paste_vert (Λ := Λ) hT hQ hP
    ((L((r)^*[ModuleCat.{u + 1} Λ])).obj M)
  have hN := (rightDerivedLowerShriekBaseChangeMap Λ hQ).naturality (X := M)
    (Y := (R(r)_![ModuleCat.{u + 1} Λ]).obj ((L((r)^*[ModuleCat.{u + 1} Λ])).obj M))
    ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) r).unit.app M ≫
      (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) r).inv.app
        ((L((r)^*[ModuleCat.{u + 1} Λ])).obj M))
  rw [Functor.comp_map, Functor.comp_map] at hN
  have hU := congrArg (R(f')_![ModuleCat.{u + 1} Λ]).map
    (map_unit_comp_rightDerivedLowerShriekBaseChangeMap_app Λ hT M)
  rw [Functor.map_comp, Functor.map_comp] at hU
  have hC := (unboundedEtaleLowerShriekCompIso Λ t f').hom.naturality
    (X := (L((t)^*[ModuleCat.{u + 1} Λ])).obj ((L((q)^*[ModuleCat.{u + 1} Λ])).obj M))
    (Y := (L((p)^*[ModuleCat.{u + 1} Λ])).obj ((L((r)^*[ModuleCat.{u + 1} Λ])).obj M))
    ((derivedSquareUpperStarIso (ModuleCat.{u + 1} Λ) hT.toCommSq).hom.app M)
  rw [Functor.comp_map] at hC
  rw [lowerShriekPullbackOfComp_app, lowerShriekPullbackOfComp_app,
    rightDerivedLowerShriekCongrIso_hom_app_self, rightDerivedLowerShriekCongrIso_hom_app_self,
    Category.comp_id, Category.comp_id, rightDerivedLowerShriekCompIso_eq_symm,
    rightDerivedLowerShriekCompIso_eq_symm, Iso.symm_inv, Iso.symm_inv]
  simp only [Functor.map_comp, Category.assoc] at hN hU ⊢
  rw [hV, reassoc_of% hN, reassoc_of% hU, hC]

end BaseChange

section Coherence

variable {X X'a X'b X'ab : Scheme.{u}} {ra : X ⟶ X'a} {t : X'a ⟶ X'ab} {q : X'ab ⟶ X'b}
  {pb : X'b ⟶ X} {pa : X'a ⟶ X} {rb : X ⟶ X'b}

omit [Finite Λ] in
/-- The coherence of the composition isomorphisms of the derived pullbacks behind the
composition law of the Frobenius comparisons: for a commutative square `pa ≫ rb = t ≫ q` and
`aX = ra ≫ pa`, `bX = rb ≫ pb`, `abX = aX ≫ bX`, the two identifications of
`Lra^* Lt^* Lq^* Lpb^*` with `L(abX)^*` agree. -/
lemma leftDerivedUpperStarComp_inv_app_relativeFrobenius {aX bX abX : X ⟶ X}
    (w : CommSq pa t rb q) (haX : aX = ra ≫ pa) (hbX : bX = rb ≫ pb) (hX : abX = aX ≫ bX)
    (h₁ : abX = (ra ≫ t) ≫ q ≫ pb)
    (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (leftDerivedUpperStarComp _ ra t (ra ≫ t) rfl).inv.app
        ((L((q)^*[ModuleCat.{u + 1} Λ])).obj ((L((pb)^*[ModuleCat.{u + 1} Λ])).obj K)) ≫
      (L((ra ≫ t)^*[ModuleCat.{u + 1} Λ])).map
        ((leftDerivedUpperStarComp _ q pb (q ≫ pb) rfl).inv.app K) ≫
      (leftDerivedUpperStarComp _ (ra ≫ t) (q ≫ pb) abX h₁).inv.app K =
    (L((ra)^*[ModuleCat.{u + 1} Λ])).map
        ((derivedSquareUpperStarIso (ModuleCat.{u + 1} Λ) w).hom.app
          ((L((pb)^*[ModuleCat.{u + 1} Λ])).obj K)) ≫
      (L((ra)^*[ModuleCat.{u + 1} Λ])).map ((L((pa)^*[ModuleCat.{u + 1} Λ])).map
        ((leftDerivedUpperStarComp _ rb pb bX hbX).inv.app K)) ≫
      (leftDerivedUpperStarComp _ ra pa aX haX).inv.app
        ((L((bX)^*[ModuleCat.{u + 1} Λ])).obj K) ≫
      (leftDerivedUpperStarComp _ aX bX abX hX).inv.app K := by
  have he : aX ≫ rb = ra ≫ pa ≫ rb := by rw [haX, Category.assoc]
  have hN := (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) ra pa aX haX).inv.naturality
    (X := (L((rb)^*[ModuleCat.{u + 1} Λ])).obj ((L((pb)^*[ModuleCat.{u + 1} Λ])).obj K))
    (Y := (L((bX)^*[ModuleCat.{u + 1} Λ])).obj K)
    ((leftDerivedUpperStarComp _ rb pb bX hbX).inv.app K)
  rw [Functor.comp_map] at hN
  rw [reassoc_of% hN,
    map_leftDerivedUpperStarComp_inv_app_leftDerivedUpperStarComp_inv_app (ModuleCat.{u + 1} Λ)
      aX rb pb (ra ≫ pa ≫ rb) bX abX he.symm hbX (by rw [hX, hbX, haX]; simp),
    derivedSquareUpperStarIso_hom_app_eq (ModuleCat.{u + 1} Λ) w (pa ≫ rb) rfl, Functor.map_comp,
    Category.assoc,
    map_leftDerivedUpperStarComp_hom_app_leftDerivedUpperStarComp_inv_app_assoc
      (ModuleCat.{u + 1} Λ) ra pa rb aX (pa ≫ rb) (ra ≫ pa ≫ rb) haX rfl he.symm,
    Iso.hom_inv_id_app_assoc,
    map_leftDerivedUpperStarComp_inv_app_leftDerivedUpperStarComp_inv_app_assoc
      (ModuleCat.{u + 1} Λ) ra t q (ra ≫ t) (pa ≫ rb) (ra ≫ pa ≫ rb) rfl w.w
      (by rw [w.w, Category.assoc]),
    map_leftDerivedUpperStarComp_inv_app_leftDerivedUpperStarComp_inv_app (ModuleCat.{u + 1} Λ)
      (ra ≫ t) q pb (ra ≫ pa ≫ rb) (q ≫ pb) abX (by rw [w.w, Category.assoc]) rfl
      (by rw [hX, hbX, haX]; simp)]

omit [Finite Λ] in
/-- The coherence of the composition isomorphisms of the derived pullbacks at a fibre of the
relative Frobenius: for a commutative square `(j ≫ p) ≫ r = Φ_Z ≫ j`, the identifications of
`LΦ_Z^* Lj^* Lp^*` with `L((j ≫ p) ≫ r ≫ p)^*` through `Lj^* Lp^* ≅ L(j ≫ p)^*`, the square and
`Lr^* Lp^* ≅ L(r ≫ p)^*`, and through `LΦ_Z^* L(j ≫ p)^* ≅ L(Φ_Z ≫ j ≫ p)^*`, agree. -/
lemma leftDerivedUpperStarComp_relativeFrobenius_fibre {Z : Scheme.{u}} {ΦZ : Z ⟶ Z}
    {j : Z ⟶ X'b} {p : X'b ⟶ X} {r : X ⟶ X'b} (w : CommSq (j ≫ p) ΦZ r j)
    (h : (j ≫ p) ≫ r ≫ p = ΦZ ≫ j ≫ p)
    (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (L((ΦZ)^*[ModuleCat.{u + 1} Λ])).map
        ((leftDerivedUpperStarComp _ j p (j ≫ p) rfl).hom.app K) ≫
      (derivedSquareUpperStarIso (ModuleCat.{u + 1} Λ) w).hom.app
        ((L((p)^*[ModuleCat.{u + 1} Λ])).obj K) ≫
      (L((j ≫ p)^*[ModuleCat.{u + 1} Λ])).map
        ((leftDerivedUpperStarComp _ r p (r ≫ p) rfl).inv.app K) =
    (leftDerivedUpperStarComp _ ΦZ (j ≫ p) ((j ≫ p) ≫ r ≫ p) h).inv.app K ≫
      (leftDerivedUpperStarComp _ (j ≫ p) (r ≫ p) ((j ≫ p) ≫ r ≫ p) rfl).hom.app K := by
  have he : (j ≫ p) ≫ r ≫ p = ((j ≫ p) ≫ r) ≫ p := by simp
  rw [derivedSquareUpperStarIso_hom_app_eq (ModuleCat.{u + 1} Λ) w ((j ≫ p) ≫ r) rfl,
    Category.assoc,
    map_leftDerivedUpperStarComp_hom_app_leftDerivedUpperStarComp_inv_app_assoc
      (ModuleCat.{u + 1} Λ) ΦZ j p ((j ≫ p) ≫ r) (j ≫ p) ((j ≫ p) ≫ r ≫ p) w.w rfl
      (by rw [he, w.w]),
    leftDerivedUpperStarComp_hom_app_map_leftDerivedUpperStarComp_inv_app
      (ModuleCat.{u + 1} Λ) (j ≫ p) r p ((j ≫ p) ≫ r) (r ≫ p) ((j ≫ p) ≫ r ≫ p) rfl rfl he,
    Iso.hom_inv_id_app_assoc]

end Coherence

end AlgebraicGeometry.Etale
