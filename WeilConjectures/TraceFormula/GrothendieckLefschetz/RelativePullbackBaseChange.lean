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
public import WeilConjectures.EtaleCohomology.Purity.Smooth.IdentitySquareBaseChange

/-!
# Pullbacks along proper morphisms and compact-support base change

Let `Λ` be a finite coefficient ring. For a proper morphism `u : X ⟶ X'` over `a' : X' ⟶ s`
the pullback `u^♯ : Ra'_! ⟶ Lu^* ⋙ R(u ≫ a')_!`
(`AlgebraicGeometry.Etale.lowerShriekPullbackOfComp`) is built from the unit of
`Lu^* ⊣ Ru_*`. This file proves the compatibilities of these pullbacks used for the comparison
via the relative Frobenius.

## Main statements

- `map_lowerShriekPullbackOfComp_app_comp_rightDerivedLowerShriekBaseChangeMap_app`: for
  cartesian squares `p ≫ r = t ≫ q` and `q ≫ f'' = f' ≫ a`, compact-support base change of the
  pasted rectangle carries `La^*(r^♯)` to the base change of the lower square, the pullback `t^♯`
  and the square isomorphism `Lt^* Lq^* ≅ Lp^* Lr^*`.
- `map_lowerShriekPullbackOfComp_app_comp_compIso`: `Ra_{Y!}` of the pullback `u^♯` over `Y` is
  the pullback `u^♯` over `s`.
- `unit_app_comp_map_rightDerivedLowerShriekBaseChangeMap_app_of_isProper`: compact-support base
  change of a cartesian square with proper vertical sides is adjoint to the composition
  isomorphism.
- `lowerShriekPullback_app_comp_map_rightDerivedLowerShriekBaseChangeMap_app`: for a cartesian
  square `p ≫ f = f' ≫ Φ_Y` with `Φ_Y` over `a_Y`, the pullback `Φ_Y^♯` followed by
  compact-support base change is the pullback `p^♯`.
- `lowerShriekPullback_app_comp_map_of_eq_id`: the pullback along the identity is the identity.

## Implementation details

The base change of `u^♯` transports the unit of `Lr^* ⊣ Rr_*` through the vertical pasting of
the compact-support base change maps, using that `Rr_! ≅ Rr_*` intertwines `Ex_!` and the derived
base change map `Ex_*` of the upper square, whose unit form is the square isomorphism. The
compatibility of `Ex_!` with the units along proper vertical sides is proved by
`AlgebraicGeometry.Etale.unit_app_comp_map_rightDerivedLowerShriekBaseChangeMap_app` when the
vertical sides are isomorphisms; for general proper vertical sides it is stated here and left
open. It would follow, as for `ℚ̄_ℓ`-sheaves on the pro-étale site
(`ProEtale.CondensedRing.boundedConstructibleLowerShriekBaseChange_padicAlgCl_eq_mateEquiv'`),
from the computation of both sides through triangles of compactifications in the exchange
formalism of the derived étale lower shriek.
-/

@[expose] public section

universe u

set_option backward.isDefEq.respectTransparency true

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
  have h₂ :=
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) t).inv.naturality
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

section Pushforward

variable {s X X' Y : Scheme.{u}}

/-- The associativity of the composition isomorphisms of the lower shriek, in inverse form. -/
lemma map_rightDerivedLowerShriekCompIso_inv_app_comp_inv_app (u : X ⟶ X') (f' : X' ⟶ Y)
    (aY : Y ⟶ s) [HasCompactification u] [HasCompactification f'] [HasCompactification aY]
    [HasCompactification (u ≫ f')] [HasCompactification (f' ≫ aY)]
    [HasCompactification ((u ≫ f') ≫ aY)] [HasCompactification (u ≫ f' ≫ aY)] [QuasiCompact u]
    [QuasiCompact f'] [QuasiCompact aY]
    (M : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (R(aY)_![ModuleCat.{u + 1} Λ]).map ((rightDerivedLowerShriekCompIso Λ u f').inv.app M) ≫
        (rightDerivedLowerShriekCompIso Λ (u ≫ f') aY).inv.app M =
      (rightDerivedLowerShriekCompIso Λ f' aY).inv.app ((R(u)_![ModuleCat.{u + 1} Λ]).obj M) ≫
        (rightDerivedLowerShriekCompIso Λ u (f' ≫ aY)).inv.app M ≫
        (rightDerivedLowerShriekCongrIso Λ (Category.assoc u f' aY).symm).hom.app M := by
  have hA := rightDerivedLowerShriekCompIso_assoc_app Λ u f' aY M
  rw [← cancel_mono ((rightDerivedLowerShriekCompIso Λ (u ≫ f') aY).hom.app M ≫
    (R(aY)_![ModuleCat.{u + 1} Λ]).map ((rightDerivedLowerShriekCompIso Λ u f').hom.app M)),
    ← rightDerivedLowerShriekCongrIso_inv Λ (Category.assoc u f' aY)]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, ← Functor.map_comp, Iso.inv_hom_id_app,
    CategoryTheory.Functor.map_id, hA, Iso.inv_hom_id_app_assoc]
  rfl

/-- **The pullbacks along a proper morphism commute with the lower shriek**: for a proper
`u : X ⟶ X'` over `f' : X' ⟶ Y` and `a_Y : Y ⟶ s`, `Ra_{Y!}` of the pullback `u^♯` over `Y` is,
through the composition isomorphisms, the pullback `u^♯` over `s`. -/
lemma map_lowerShriekPullbackOfComp_app_comp_compIso (u : X ⟶ X') [IsProper u] (f' : X' ⟶ Y)
    (aY : Y ⟶ s) [HasCompactification f'] [QuasiCompact f'] [HasCompactification aY]
    [QuasiCompact aY] [HasCompactification (u ≫ f')] [QuasiCompact (u ≫ f')]
    [HasCompactification (f' ≫ aY)] [QuasiCompact (f' ≫ aY)]
    [HasCompactification ((u ≫ f') ≫ aY)] [QuasiCompact ((u ≫ f') ≫ aY)]
    [HasCompactification (u ≫ f' ≫ aY)] [QuasiCompact (u ≫ f' ≫ aY)]
    (N : DerivedCategory (Sheaf X'.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (R(aY)_![ModuleCat.{u + 1} Λ]).map
        ((lowerShriekPullbackOfComp Λ u (rfl : u ≫ f' = u ≫ f')).app N) ≫
      (rightDerivedLowerShriekCompIso Λ (u ≫ f') aY).inv.app
        ((L((u)^*[ModuleCat.{u + 1} Λ])).obj N) ≫
      (rightDerivedLowerShriekCongrIso Λ (Category.assoc u f' aY)).hom.app
        ((L((u)^*[ModuleCat.{u + 1} Λ])).obj N) =
    (rightDerivedLowerShriekCompIso Λ f' aY).inv.app N ≫
      (lowerShriekPullbackOfComp Λ u (rfl : u ≫ f' ≫ aY = u ≫ f' ≫ aY)).app N := by
  have hn := (rightDerivedLowerShriekCompIso Λ f' aY).inv.naturality (X := N)
    (Y := (R(u)_![ModuleCat.{u + 1} Λ]).obj ((L((u)^*[ModuleCat.{u + 1} Λ])).obj N))
    ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) u).unit.app N ≫
      (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) u).inv.app
        ((L((u)^*[ModuleCat.{u + 1} Λ])).obj N))
  rw [Functor.comp_map] at hn
  have hA := map_rightDerivedLowerShriekCompIso_inv_app_comp_inv_app Λ u f' aY
    ((L((u)^*[ModuleCat.{u + 1} Λ])).obj N)
  have hc := rightDerivedLowerShriekCongrIso_hom_app_trans Λ (Category.assoc u f' aY).symm
    (Category.assoc u f' aY) ((L((u)^*[ModuleCat.{u + 1} Λ])).obj N)
  rw [rightDerivedLowerShriekCongrIso_hom_app_self] at hc
  simp only [Functor.map_comp, Category.assoc] at hn hA
  rw [lowerShriekPullbackOfComp_app, lowerShriekPullbackOfComp_app,
    rightDerivedLowerShriekCongrIso_hom_app_self, rightDerivedLowerShriekCongrIso_hom_app_self,
    Category.comp_id, Category.comp_id]
  simp only [Functor.map_comp, Category.assoc, reassoc_of% hA, hc, Category.comp_id,
    reassoc_of% hn]

/-- The composition isomorphisms of the lower shriek along equal first factors agree up to the
congruence isomorphisms. -/
lemma map_congrIso_hom_app_comp_compIso_inv_app {v v' : X ⟶ Y} (e : v = v') (aY : Y ⟶ s)
    [HasCompactification v] [HasCompactification v'] [HasCompactification aY]
    [HasCompactification (v ≫ aY)] [HasCompactification (v' ≫ aY)] [QuasiCompact (v ≫ aY)]
    [QuasiCompact (v' ≫ aY)]
    (Q : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (R(aY)_![ModuleCat.{u + 1} Λ]).map ((rightDerivedLowerShriekCongrIso Λ e).hom.app Q) ≫
        (rightDerivedLowerShriekCompIso Λ v' aY).inv.app Q =
      (rightDerivedLowerShriekCompIso Λ v aY).inv.app Q ≫
        (rightDerivedLowerShriekCongrIso Λ (congrArg (· ≫ aY) e)).hom.app Q := by
  subst e
  simp only [rightDerivedLowerShriekCongrIso_hom_app_self, CategoryTheory.Functor.map_id,
    Category.id_comp, Category.comp_id]

/-- The composition isomorphisms of the lower shriek along equal second factors agree up to the
congruence isomorphisms. -/
lemma congrIso_hom_app_comp_compIso_inv_app (f' : X ⟶ Y) {b b' : Y ⟶ s} (e : b = b')
    [HasCompactification f'] [HasCompactification b] [HasCompactification b']
    [HasCompactification (f' ≫ b)] [HasCompactification (f' ≫ b')] [QuasiCompact (f' ≫ b)]
    [QuasiCompact (f' ≫ b')]
    (Q : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (rightDerivedLowerShriekCongrIso Λ e).hom.app ((R(f')_![ModuleCat.{u + 1} Λ]).obj Q) ≫
        (rightDerivedLowerShriekCompIso Λ f' b').inv.app Q =
      (rightDerivedLowerShriekCompIso Λ f' b).inv.app Q ≫
        (rightDerivedLowerShriekCongrIso Λ (congrArg (f' ≫ ·) e)).hom.app Q := by
  subst e
  simp only [rightDerivedLowerShriekCongrIso_hom_app_self, Category.id_comp, Category.comp_id]

/-- The pullbacks along `u` over equal morphisms agree up to the congruence isomorphisms. -/
lemma congrIso_hom_app_comp_lowerShriekPullbackOfComp_app (u : X ⟶ X') [IsProper u]
    {a' a'' : X' ⟶ s} (e : a' = a'') {a b : X ⟶ s} (h : u ≫ a' = a) (h' : u ≫ a'' = b)
    (hab : a = b) [HasCompactification a'] [QuasiCompact a'] [HasCompactification a'']
    [QuasiCompact a''] [HasCompactification a] [QuasiCompact a] [HasCompactification b]
    [QuasiCompact b]
    (N : DerivedCategory (Sheaf X'.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (rightDerivedLowerShriekCongrIso Λ e).hom.app N ≫ (lowerShriekPullbackOfComp Λ u h').app N =
      (lowerShriekPullbackOfComp Λ u h).app N ≫
        (rightDerivedLowerShriekCongrIso Λ hab).hom.app
          ((L((u)^*[ModuleCat.{u + 1} Λ])).obj N) := by
  subst e hab
  obtain rfl : h = h' := rfl
  rw [rightDerivedLowerShriekCongrIso_hom_app_self, rightDerivedLowerShriekCongrIso_hom_app_self,
    Category.id_comp]
  dsimp only [Functor.comp_obj]
  rw [Category.comp_id]

end Pushforward

section ProperUnit

variable {X X' s s' : Scheme.{u}} {g : X' ⟶ X} {h : s' ⟶ s} {a : X ⟶ s} {a' : X' ⟶ s'}
  [QuasiCompact a] [HasCompactification a] [QuasiCompact a'] [HasCompactification a']

/-- **Compact-support base change is adjoint to the composition isomorphism** along proper
vertical maps: for a cartesian square `g ≫ a = a' ≫ h` with `g` and `h` proper,
`Ex_! : Lh^* Ra_! ⟶ Ra'_! Lg^*` is adjoint, under `Lh^* ⊣ Rh_*`, to the composite
```
Ra_! ⟶ Ra_! Rg_* Lg^* ≅ Ra_! Rg_! Lg^* ≅ R(g ≫ a)_! Lg^* = R(a' ≫ h)_! Lg^* ≅ Rh_! Ra'_! Lg^*
  ≅ Rh_* Ra'_! Lg^*.
``` -/
theorem unit_app_comp_map_rightDerivedLowerShriekBaseChangeMap_app_of_isProper [IsProper g]
    [IsProper h] (sq : IsPullback g a' a h) [HasCompactification (a' ≫ h)]
    [QuasiCompact (a' ≫ h)] [HasCompactification (g ≫ a)] [QuasiCompact (g ≫ a)]
    (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) h).unit.app
        ((R(a)_![ModuleCat.{u + 1} Λ]).obj K) ≫
      (R((h)_*[ModuleCat.{u + 1} Λ])).map ((rightDerivedLowerShriekBaseChangeMap Λ sq).app K) =
      (R(a)_![ModuleCat.{u + 1} Λ]).map
          ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) g).unit.app K) ≫
        (R(a)_![ModuleCat.{u + 1} Λ]).map
          ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) g).inv.app
            ((L((g)^*[ModuleCat.{u + 1} Λ])).obj K)) ≫
        (rightDerivedLowerShriekCompIso Λ g a).inv.app ((L((g)^*[ModuleCat.{u + 1} Λ])).obj K) ≫
        (rightDerivedLowerShriekCongrIso Λ sq.w).hom.app ((L((g)^*[ModuleCat.{u + 1} Λ])).obj K) ≫
        (rightDerivedLowerShriekCompIso Λ a' h).hom.app ((L((g)^*[ModuleCat.{u + 1} Λ])).obj K) ≫
        (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) h).hom.app
          ((R(a')_![ModuleCat.{u + 1} Λ]).obj ((L((g)^*[ModuleCat.{u + 1} Λ])).obj K)) := by
  sorry

end ProperUnit

section FrobeniusPullback

variable {s X X' Y : Scheme.{u}} {p : X' ⟶ X} {f' : X' ⟶ Y} {f : X ⟶ Y} {ΦY : Y ⟶ Y}
  {aY : Y ⟶ s} [HasCompactification f] [QuasiCompact f] [HasCompactification f']
  [QuasiCompact f'] [HasCompactification aY] [QuasiCompact aY]
  [HasCompactification (f ≫ aY)] [QuasiCompact (f ≫ aY)] [HasCompactification (f' ≫ aY)]
  [QuasiCompact (f' ≫ aY)] [HasCompactification (p ≫ f)] [QuasiCompact (p ≫ f)]
  [HasCompactification ((p ≫ f) ≫ aY)] [QuasiCompact ((p ≫ f) ≫ aY)]
  [HasCompactification (p ≫ f ≫ aY)] [QuasiCompact (p ≫ f ≫ aY)]
  [HasCompactification (f' ≫ ΦY)] [QuasiCompact (f' ≫ ΦY)]
  [HasCompactification ((f' ≫ ΦY) ≫ aY)] [QuasiCompact ((f' ≫ ΦY) ≫ aY)]
  [HasCompactification (f' ≫ ΦY ≫ aY)] [QuasiCompact (f' ≫ ΦY ≫ aY)]
  [HasCompactification (ΦY ≫ aY)] [QuasiCompact (ΦY ≫ aY)]

/-- The coherence of the composition isomorphisms of the lower shriek behind
`AlgebraicGeometry.Etale.lowerShriekPullback_app_comp_map_rightDerivedLowerShriekBaseChangeMap_app`:
for `p ≫ f = f' ≫ Φ_Y` and `Φ_Y ≫ a_Y = a_Y`, the two identifications of
`Ra_{Y!} Rf_! Rp_!` with `R(p ≫ f ≫ a_Y)_!` agree. -/
lemma rightDerivedLowerShriekCompIso_inv_app_frobenius [HasCompactification p] [QuasiCompact p]
    [HasCompactification ΦY] [QuasiCompact ΦY] (w : p ≫ f = f' ≫ ΦY) (hY : ΦY ≫ aY = aY)
    (hf' : f' ≫ aY = p ≫ f ≫ aY)
    (Q : DerivedCategory (Sheaf X'.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (R(aY)_![ModuleCat.{u + 1} Λ]).map ((rightDerivedLowerShriekCompIso Λ p f).inv.app Q ≫
        (rightDerivedLowerShriekCongrIso Λ w).hom.app Q ≫
        (rightDerivedLowerShriekCompIso Λ f' ΦY).hom.app Q) ≫
      (rightDerivedLowerShriekCompIso Λ ΦY aY).inv.app ((R(f')_![ModuleCat.{u + 1} Λ]).obj Q) ≫
      (rightDerivedLowerShriekCongrIso Λ hY).hom.app ((R(f')_![ModuleCat.{u + 1} Λ]).obj Q) ≫
      (rightDerivedLowerShriekCompIso Λ f' aY).inv.app Q ≫
      (rightDerivedLowerShriekCongrIso Λ hf').hom.app Q =
    (rightDerivedLowerShriekCompIso Λ f aY).inv.app ((R(p)_![ModuleCat.{u + 1} Λ]).obj Q) ≫
      (rightDerivedLowerShriekCompIso Λ p (f ≫ aY)).inv.app Q := by
  have c₁ := congrIso_hom_app_comp_compIso_inv_app Λ f' hY Q
  have A₂ := map_rightDerivedLowerShriekCompIso_inv_app_comp_inv_app Λ f' ΦY aY Q
  have c₂ := map_congrIso_hom_app_comp_compIso_inv_app Λ w aY Q
  have A₁ := map_rightDerivedLowerShriekCompIso_inv_app_comp_inv_app Λ p f aY Q
  have A₂' : (rightDerivedLowerShriekCompIso Λ ΦY aY).inv.app
        ((R(f')_![ModuleCat.{u + 1} Λ]).obj Q) ≫
      (rightDerivedLowerShriekCompIso Λ f' (ΦY ≫ aY)).inv.app Q =
      (R(aY)_![ModuleCat.{u + 1} Λ]).map ((rightDerivedLowerShriekCompIso Λ f' ΦY).inv.app Q) ≫
        (rightDerivedLowerShriekCompIso Λ (f' ≫ ΦY) aY).inv.app Q ≫
        (rightDerivedLowerShriekCongrIso Λ (Category.assoc f' ΦY aY)).hom.app Q := by
    rw [reassoc_of% A₂, rightDerivedLowerShriekCongrIso_hom_app_trans,
      rightDerivedLowerShriekCongrIso_hom_app_self, Category.comp_id]
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% c₁, reassoc_of% A₂', ← Functor.map_comp_assoc _
    ((rightDerivedLowerShriekCompIso Λ f' ΦY).hom.app Q), Iso.hom_inv_id_app,
    CategoryTheory.Functor.map_id, Category.id_comp, reassoc_of% c₂, reassoc_of% A₁]
  simp only [rightDerivedLowerShriekCongrIso_hom_app_trans,
    rightDerivedLowerShriekCongrIso_hom_app_self, Category.comp_id]

/-- **The pullback along a proper endomorphism of the base commutes with compact-support base
change**: for a cartesian square `p ≫ f = f' ≫ Φ_Y` with `p` and `Φ_Y` proper, `Φ_Y` over
`a_Y : Y ⟶ s`, the pullback `Φ_Y^♯` on `Ra_{Y!} Rf_!` followed by `Ex_!` is, through the
composition isomorphisms, the pullback `p^♯` along `p` over `s`. -/
theorem lowerShriekPullback_app_comp_map_rightDerivedLowerShriekBaseChangeMap_app [IsProper p]
    [IsProper ΦY] (sq : IsPullback p f' f ΦY) (hY : ΦY ≫ aY = aY)
    (hf' : f' ≫ aY = p ≫ f ≫ aY)
    (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (lowerShriekPullback Λ ΦY hY).app ((R(f)_![ModuleCat.{u + 1} Λ]).obj K) ≫
      (R(aY)_![ModuleCat.{u + 1} Λ]).map ((rightDerivedLowerShriekBaseChangeMap Λ sq).app K) ≫
      (rightDerivedLowerShriekCompIso Λ f' aY).inv.app ((L((p)^*[ModuleCat.{u + 1} Λ])).obj K) ≫
      (rightDerivedLowerShriekCongrIso Λ hf').hom.app ((L((p)^*[ModuleCat.{u + 1} Λ])).obj K) =
    (rightDerivedLowerShriekCompIso Λ f aY).inv.app K ≫
      (lowerShriekPullbackOfComp Λ p (rfl : p ≫ f ≫ aY = p ≫ f ≫ aY)).app K := by
  have hM := unit_app_comp_map_rightDerivedLowerShriekBaseChangeMap_app_of_isProper Λ sq K
  have hM' := congrArg (R(aY)_![ModuleCat.{u + 1} Λ]).map hM
  simp only [Functor.map_comp] at hM'
  have n₁ := (rightDerivedLowerShriekCongrIso Λ hY).hom.naturality
    (X := L((ΦY)^*[ModuleCat.{u + 1} Λ]).obj ((R(f)_![ModuleCat.{u + 1} Λ]).obj K))
    (Y := (R(f')_![ModuleCat.{u + 1} Λ]).obj ((L((p)^*[ModuleCat.{u + 1} Λ])).obj K))
    ((rightDerivedLowerShriekBaseChangeMap Λ sq).app K)
  have n₂ := (rightDerivedLowerShriekCompIso Λ ΦY aY).inv.naturality
    (X := L((ΦY)^*[ModuleCat.{u + 1} Λ]).obj ((R(f)_![ModuleCat.{u + 1} Λ]).obj K))
    (Y := (R(f')_![ModuleCat.{u + 1} Λ]).obj ((L((p)^*[ModuleCat.{u + 1} Λ])).obj K))
    ((rightDerivedLowerShriekBaseChangeMap Λ sq).app K)
  have n₃ :=
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) ΦY).inv.naturality
    (X := L((ΦY)^*[ModuleCat.{u + 1} Λ]).obj ((R(f)_![ModuleCat.{u + 1} Λ]).obj K))
    (Y := (R(f')_![ModuleCat.{u + 1} Λ]).obj ((L((p)^*[ModuleCat.{u + 1} Λ])).obj K))
    ((rightDerivedLowerShriekBaseChangeMap Λ sq).app K)
  have n₃' := congrArg (R(aY)_![ModuleCat.{u + 1} Λ]).map n₃
  have n₄ := (rightDerivedLowerShriekCompIso Λ f aY).inv.naturality
    (X := K)
    (Y := (R(p)_![ModuleCat.{u + 1} Λ]).obj ((L((p)^*[ModuleCat.{u + 1} Λ])).obj K))
    ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) p).unit.app K ≫
      (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) p).inv.app
        ((L((p)^*[ModuleCat.{u + 1} Λ])).obj K))
  have hc := rightDerivedLowerShriekCompIso_inv_app_frobenius Λ sq.w hY hf'
    ((L((p)^*[ModuleCat.{u + 1} Λ])).obj K)
  simp only [Functor.comp_map, Functor.map_comp, Category.assoc] at n₁ n₂ n₃' n₄ hc
  rw [← lowerShriekPullbackOfComp_eq_lowerShriekPullback, lowerShriekPullbackOfComp_app,
    lowerShriekPullbackOfComp_app, rightDerivedLowerShriekCongrIso_hom_app_self, Category.comp_id]
  simp only [Category.assoc]
  rw [← reassoc_of% n₁, ← reassoc_of% n₂, ← reassoc_of% n₃', reassoc_of% hM',
    ← Functor.map_comp_assoc _
      ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) ΦY).hom.app _),
    Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp, hc, ← reassoc_of% n₄]

end FrobeniusPullback

section Identity

variable {s X : Scheme.{u}} {a : X ⟶ s} [QuasiCompact a] [HasCompactification a]

omit [Finite Λ] in
/-- The unit of `L(𝟙 X)^* ⊣ R(𝟙 X)_*` is the composite of the identity isomorphisms
`𝟭 ≅ R(𝟙 X)_*` and `L(𝟙 X)^* ≅ 𝟭`. -/
lemma derivedUpperStarLowerStarAdjunction_id_unit_app
    (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) (𝟙 X)).unit.app K ≫
        (R((𝟙 X)_*[ModuleCat.{u + 1} Λ])).map ((leftDerivedUpperStarId _ X).hom.app K) =
      (rightDerivedLowerStarIdNatIso Λ X).inv.app K := by
  have ht :=
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) (𝟙 X)).left_triangle_components K
  rw [derivedUpperStarLowerStarAdjunction_id_counit_app] at ht
  have hn := (leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) X).hom.naturality
    ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) (𝟙 X)).unit.app K)
  have hρ := (rightDerivedLowerStarIdNatIso Λ X).hom.naturality
    ((leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) X).hom.app K)
  simp only [Functor.id_map, Functor.id_obj] at hn hρ
  have h₁ : (leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) X).hom.app K ≫
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) (𝟙 X)).unit.app K ≫
      (rightDerivedLowerStarIdNatIso Λ X).hom.app ((L((𝟙 X)^*[ModuleCat.{u + 1} Λ])).obj K) =
        𝟙 _ := by
    rw [← reassoc_of% hn]
    exact ht
  rw [← cancel_mono ((rightDerivedLowerStarIdNatIso Λ X).hom.app K), Iso.inv_hom_id_app,
    Category.assoc, hρ, ← cancel_epi
      ((leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) X).hom.app K), reassoc_of% h₁]
  simp

/-- The pullback `𝟙^♯` along the identity followed by `L(𝟙 X)^* ≅ 𝟭` is the identity. -/
lemma lowerShriekPullback_id_app_comp_map_leftDerivedUpperStarId {g : X ⟶ X} [IsProper g]
    (e : g = 𝟙 X) (h : g ≫ a = a)
    (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (lowerShriekPullback Λ g h).app K ≫
        (R(a)_![ModuleCat.{u + 1} Λ]).map (eqToHom (by rw [e]) ≫
          (leftDerivedUpperStarId _ X).hom.app K) = 𝟙 _ := by
  subst e
  rw [eqToHom_refl, Category.id_comp]
  have : HasCompactification (𝟙 X ≫ a) := .of_eq h.symm
  have : QuasiCompact (𝟙 X ≫ a) := by rw [h]; infer_instance
  have n₁ := (rightDerivedLowerShriekCongrIso Λ h).hom.naturality
    (X := L((𝟙 X)^*[ModuleCat.{u + 1} Λ]).obj K) (Y := K)
    ((leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) X).hom.app K)
  have n₂ := (rightDerivedLowerShriekCompIso Λ (𝟙 X) a).inv.naturality
    (X := L((𝟙 X)^*[ModuleCat.{u + 1} Λ]).obj K) (Y := K)
    ((leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) X).hom.app K)
  have n₃ := (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ)
    (𝟙 X)).inv.naturality (X := L((𝟙 X)^*[ModuleCat.{u + 1} Λ]).obj K) (Y := K)
    ((leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) X).hom.app K)
  have n₃' := congrArg (R(a)_![ModuleCat.{u + 1} Λ]).map n₃
  have hU := congrArg (R(a)_![ModuleCat.{u + 1} Λ]).map
    (derivedUpperStarLowerStarAdjunction_id_unit_app Λ K)
  have hI : (rightDerivedLowerShriekIdIso (ModuleCat.{u + 1} Λ) X).inv.app K =
      (rightDerivedLowerStarIdNatIso Λ X).inv.app K ≫
        (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) (𝟙 X)).inv.app K :=
    by
    have hI₀ : rightDerivedLowerShriekIdIso (ModuleCat.{u + 1} Λ) X =
        rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) (𝟙 X) ≪≫
          rightDerivedLowerStarIdNatIso Λ X := rfl
    rw [hI₀, Iso.trans_inv, NatTrans.comp_app]
  have hL := rightDerivedLowerShriekCompIso_id_left_hom_app Λ a K
  have hL' : (rightDerivedLowerShriekCompIso Λ (𝟙 X) a).inv.app K =
      (R(a)_![ModuleCat.{u + 1} Λ]).map
          ((rightDerivedLowerShriekIdIso (ModuleCat.{u + 1} Λ) X).hom.app K) ≫
        (rightDerivedLowerShriekCongrIso Λ (Category.id_comp a)).inv.app K := by
    rw [← cancel_epi ((rightDerivedLowerShriekCompIso Λ (𝟙 X) a).hom.app K), Iso.hom_inv_id_app,
      reassoc_of% hL, Iso.hom_inv_id_app]
  simp only [Functor.comp_map, Functor.map_comp] at n₂ n₃' hU
  rw [← lowerShriekPullbackOfComp_eq_lowerShriekPullback, lowerShriekPullbackOfComp_app]
  simp only [Category.assoc]
  rw [← n₁, ← reassoc_of% n₂, ← reassoc_of% n₃', reassoc_of% hU, hL', ← Functor.map_comp_assoc,
    ← hI, Category.assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id_app]
  dsimp only [Functor.id_obj]
  rw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id_app]

/-- The pullback along an endomorphism equal to the identity, followed by a correspondence equal
to `L(𝟙 X)^* ≅ 𝟭`, is the identity. -/
lemma lowerShriekPullback_app_comp_map_of_eq_id {h : X ⟶ X} [hP : IsProper h] (hh : h ≫ a = a)
    (e : h = 𝟙 X)
    {K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (φ : L((h)^*[ModuleCat.{u + 1} Λ]).obj K ⟶ K)
    (hφ : HEq φ ((leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) X).hom.app K)) :
    (lowerShriekPullback Λ h hh).app K ≫ (R(a)_![ModuleCat.{u + 1} Λ]).map φ = 𝟙 _ := by
  subst e
  obtain rfl := eq_of_heq hφ
  have := lowerShriekPullback_id_app_comp_map_leftDerivedUpperStarId Λ rfl hh K
  rwa [eqToHom_refl, Category.id_comp] at this

end Identity

end AlgebraicGeometry.Etale
