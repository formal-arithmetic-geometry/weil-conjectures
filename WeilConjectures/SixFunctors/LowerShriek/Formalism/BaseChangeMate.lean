/-
Copyright (c) 2026 Weil conjectures project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Weil conjectures project
-/
module

public import WeilConjectures.CategoryTheory.ExchangeFormalism.ShriekBaseChangeMate
public import WeilConjectures.SixFunctors.LowerShriek.Formalism.BaseChange
public import WeilConjectures.SixFunctors.LowerShriek.Formalism.Canonical

/-!
# The compact-support base change as a mate of the composition isomorphisms

Let `F` be a compact support formalism satisfying proper base change for the extension by zero,
and let `sq : IsPullback g' f' f g` be a cartesian square of schemes with `g` and `g'` proper.
The compact-support base change `Ex_! : Rf_! ⋙ g^* ⟶ g'^* ⋙ Rf'_!` of the canonical compactly
supported direct images is the mate, for the adjunctions `g'^* ⊣ g'_*` and `g^* ⊣ g_*`, of the
composite
```
g'_* ⋙ Rf_! ≅ Rg'_! ⋙ Rf_! ≅ R(g' ≫ f)_! = R(f' ≫ g)_! ≅ Rf'_! ⋙ Rg_! ≅ Rf'_! ⋙ g_*
```
of the composition isomorphisms and the identifications `Rg_! ≅ g_*` of proper morphisms
(`AlgebraicGeometry.CompactSupportFormalism.mateEquiv_lowerShriekBaseChange`).

The proof computes both composition isomorphisms through triangles of compactifications built
from a compactification `c` of `f` and its base change `c'` along `g`: the triangles
`(X' ⟶[𝟙] X' ⟶[g'] X, c, c' ≫ g)` and `(c', Y' ⟶[𝟙] Y' ⟶[g] Y, c' ≫ g)`
(`AlgebraicGeometry.Compactification.Triangle.baseChangeLeft`,
`AlgebraicGeometry.Compactification.Triangle.baseChangeRight`), whose composition isomorphisms
compose to the mate of the exchange map of `(c, c')` by
`CategoryTheory.ExchangeFormalism.mateEquiv_shriekBaseChange_eq_compIso`.
-/

@[expose] public section

universe w v u

open CategoryTheory Limits

namespace AlgebraicGeometry

namespace Compactification.Triangle

variable {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {f' : X' ⟶ Y'} {g : Y' ⟶ Y} {g' : X' ⟶ X}

/-- The triangle of compactifications `X' ⟶[𝟙] X' ⟶[g'] X`, `X ⟶[i] Z ⟶[p] Y`,
`X' ⟶[i'] Z' ⟶[p' ≫ g] Y` of `g'` and `f`, for a compactification `c = (i, p)` of `f` and a
compactification `c' = (i', p')` of `f'` lying over it along `h : Z' ⟶ Z`. -/
abbrev baseChangeLeft (c : Compactification f) (c' : Compactification f') (h : c'.Z ⟶ c.Z)
    (hi : IsPullback g' c'.i c.i h) (hp : IsPullback h c'.g c.g g) [IsProper g] [IsProper g']
    (w : g' ≫ f = f' ≫ g) : Triangle g' f where
  cf := .ofIsProper g'
  cg := c
  cfg := (c'.postcomp g).copy w
  q := c'.i
  p := h
  i_q := Category.id_comp _
  p_g := hp.w
  isPullback := hi

/-- The triangle of compactifications `X' ⟶[i'] Z' ⟶[p'] Y'`, `Y' ⟶[𝟙] Y' ⟶[g] Y`,
`X' ⟶[i'] Z' ⟶[p' ≫ g] Y` of `f'` and `g`, for a compactification `c' = (i', p')` of `f'`. -/
abbrev baseChangeRight (c' : Compactification f') [IsProper g] : Triangle f' g where
  cf := c'
  cg := .ofIsProper g
  cfg := c'.postcomp g
  q := 𝟙 c'.Z
  p := c'.g
  i_q := Category.comp_id _
  p_g := rfl
  isPullback := IsPullback.of_id_snd

end Compactification.Triangle

namespace CompactSupportFormalism

variable (F : CompactSupportFormalism.{w, v, u}) [F.HasProperExchange]

section Proper

variable {X Y : Scheme.{u}}

/-- **The identification `Rf_! ≅ f_*` of a proper morphism** `f`: the comparison of the chosen
compactification of `f` with the trivial compactification `X ⟶[𝟙] X ⟶[f] Y`, followed by
`(𝟙 X)_! ≅ 𝟭`. -/
noncomputable def lowerShriekIsoPfOfIsProper (f : X ⟶ Y) [IsProper f] [HasCompactification f] :
    F.lowerShriek f ≅ F.pf f :=
  F.shriekIso _ (Compactification.ofIsProper f) ≪≫
    Functor.isoWhiskerRight (F.shId X) (F.pf f) ≪≫ Functor.leftUnitor _

/-- The comparison of a copy of a compactification `d` of `ψ` along `φ = ψ` with the chosen
compactification of `φ`, followed by `Rφ_! = Rψ_!` and the comparison of the chosen
compactification of `ψ` with `d`, is the identity. -/
lemma shriekIso_copy_hom_comp_lowerShriekCongr_hom_comp_shriekIso_inv {φ ψ : X ⟶ Y}
    [HasCompactification φ] [HasCompactification ψ] [QuasiCompact φ] [QuasiCompact ψ]
    (e : φ = ψ) (d : Compactification ψ) :
    (F.shriekIso (d.copy e) (HasCompactification.compactification φ)).hom ≫
        (F.lowerShriekCongr e).hom ≫ (F.shriekIso d (HasCompactification.compactification ψ)).inv =
      𝟙 _ := by
  subst e
  rw [lowerShriekCongr_refl, Iso.refl_hom, Category.id_comp]
  exact Iso.hom_inv_id _

end Proper

variable {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {f' : X' ⟶ Y'} {g : Y' ⟶ Y} {g' : X' ⟶ X}

/-- **`Ex_!` is the mate of the composition isomorphism**: for a cartesian square
`sq : g' ≫ f = f' ≫ g` with `g` and `g'` proper, the compact-support base change
`Ex_! : Rf_! ⋙ g^* ⟶ g'^* ⋙ Rf'_!` is the mate, for the adjunctions `g'^* ⊣ g'_*` and
`g^* ⊣ g_*`, of the composite
`g'_* ⋙ Rf_! ≅ Rg'_! ⋙ Rf_! ≅ R(g' ≫ f)_! = R(f' ≫ g)_! ≅ Rf'_! ⋙ Rg_! ≅ Rf'_! ⋙ g_*`. -/
theorem mateEquiv_lowerShriekBaseChange (sq : IsPullback g' f' f g) [IsProper g] [IsProper g']
    [HasCompactification f] [HasCompactification f'] [HasCompactification g]
    [HasCompactification g'] [HasCompactification (g' ≫ f)] [HasCompactification (f' ≫ g)]
    [QuasiCompact f] [QuasiCompact f'] [QuasiCompact (g' ≫ f)] [QuasiCompact (f' ≫ g)] :
    mateEquiv (F.adj g') (F.adj g) (F.lowerShriekBaseChange sq) =
      Functor.whiskerRight (F.lowerShriekIsoPfOfIsProper g').inv (F.lowerShriek f) ≫
        (F.lowerShriekCompIso g' f).hom ≫ (F.lowerShriekCongr sq.w).hom ≫
        (F.lowerShriekCompIso f' g).inv ≫
        Functor.whiskerLeft (F.lowerShriek f') (F.lowerShriekIsoPfOfIsProper g).hom := by
  set c := HasCompactification.compactification f
  set c' := c.ofIsPullback sq
  have hi := c.isPullback_i_ofIsPullback sq
  have hp := (c.isPullback_g_ofIsPullback sq).flip
  have := HasBaseChange.isIso_baseChange (F := F) hi
  have := HasProperExchange.isIso_exchange (F := F) hi
  have hm := F.mateEquiv_shriekBaseChange_eq_compIso c.i c.g c'.i c'.g g' (pullback.fst c.g g) g
    hi.w hp.w
  have hL := F.lowerShriekCompIso_hom_eq
    (Compactification.Triangle.baseChangeLeft c c' (pullback.fst c.g g) hi hp sq.w)
  have hR : F.lowerShriekCompIso f' g =
      NatIso.hcomp (F.shriekIso _ c') (F.shriekIso _ (Compactification.ofIsProper g)) ≪≫
        F.compIso (Compactification.Triangle.baseChangeRight c' (g := g)) ≪≫
        F.shriekIso (c'.postcomp g) _ := Iso.ext
    (F.lowerShriekCompIso_hom_eq (Compactification.Triangle.baseChangeRight c' (g := g)))
  have hC := F.shriekIso_copy_hom_comp_lowerShriekCongr_hom_comp_shriekIso_inv sq.w
    (c'.postcomp g)
  rw [lowerShriekBaseChange, mateEquiv_whiskerBottom]
  change (mateEquiv (F.adj g') (F.adj g)
    (ExchangeFormalism.shriekBaseChange F c.i c.g c'.i c'.g g' (pullback.fst c.g g) g
      hi.w hp.w)).whiskerLeft _ = _
  rw [hm, hL, hR]
  ext K
  have hC' := congr_app hC K
  simp only [NatTrans.comp_app, NatTrans.id_app] at hC'
  simp only [TwoSquare.whiskerLeft, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Iso.trans_inv, Iso.trans_hom, NatTrans.hcomp_app, NatIso.hcomp,
    lowerShriekIsoPfOfIsProper, Functor.isoWhiskerRight_inv, Functor.isoWhiskerRight_hom,
    Category.assoc, Functor.leftUnitor_inv_app, Functor.leftUnitor_hom_app, Category.id_comp]
  have hrefl : F.shriekIso (HasCompactification.compactification f) c = Iso.refl _ :=
    F.shriekIso_refl c
  have hsymm : (F.shriekIso (HasCompactification.compactification f') c').inv =
      (F.shriekIso c' (HasCompactification.compactification f')).hom := by
    rw [← F.shriekIso_symm]
    rfl
  have hnat := (F.shriekIso (HasCompactification.compactification g)
    (Compactification.ofIsProper g)).hom.naturality
      ((F.shriekIso c' (HasCompactification.compactification f')).hom.app K)
  have hsh := (F.shId Y').hom.naturality
    ((F.shriekIso c' (HasCompactification.compactification f')).hom.app K)
  simp only [hrefl, hsymm, Iso.refl_hom, NatTrans.id_app, Functor.map_comp,
    Category.assoc, reassoc_of% hC', reassoc_of% hnat, Iso.inv_hom_id_app_assoc]
  have e₂ : (F.shriek (Compactification.ofIsProper g)).map
        ((F.shriekIso c' (HasCompactification.compactification f')).hom.app K) ≫
      (F.pf g).map ((F.shId Y').hom.app ((F.lowerShriek f').obj K)) =
      (F.pf g).map ((F.shId Y').hom.app ((F.shriek c').obj K) ≫
        (F.shriekIso c' (HasCompactification.compactification f')).hom.app K) :=
    ((F.pf g).map_comp _ _).symm.trans (congrArg (F.pf g).map hsh)
  erw [Category.id_comp, Category.id_comp, Category.comp_id, e₂, ← (F.pf g).map_comp,
    ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
  simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  rfl

end CompactSupportFormalism

end AlgebraicGeometry
