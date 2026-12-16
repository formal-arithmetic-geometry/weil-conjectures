/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.CategoryTheory.NatIso

/-!
# Transport of a compatibility with projection maps along isomorphisms of functors

Let `Ψ_Z`, `Ψ_X` be functors and `β : R_p ⋙ Ψ_X ⟶ Ψ_Z ⋙ R'_p` an exchange map compatible with
projection maps `π_p`, `π'_p`. Given isomorphisms `R_s ≅ R_p` and `R'_s ≅ R'_p` under which other
projection maps `π_s`, `π'_s` correspond to `π_p`, `π'_p`, the exchange map
`R_s ⋙ Ψ_X ⟶ Ψ_Z ⋙ R'_s` induced by `β` is compatible with `π_s`, `π'_s`
(`CategoryTheory.map_comp_exchange_comp_map_eq_of_iso`).

For the derived extension of scalars of étale sheaves and a closed immersion `i`, this transports
the compatibility with the projection maps of `Ri_*` to those of `Ri_! ≅ Ri_*`.

## Implementation details

The statement is formulated over general functors, so that the kernel checks it without unfolding
them.
-/

@[expose] public section

namespace CategoryTheory

/-- Transport of a compatibility of an exchange map with projection maps along isomorphisms.
Let `Ψ_Z`, `Ψ_X` be functors, `e : R_s ≅ R_p` and `e' : R'_s ≅ R'_p` isomorphisms of functors,
`β : R_p ⋙ Ψ_X ⟶ Ψ_Z ⋙ R'_p` an exchange map and `Ex : R_s ⋙ Ψ_X ⟶ Ψ_Z ⋙ R'_s` the exchange map
obtained from `β` through `e` and `e'`. If `Ψ_X` carries the projection map `π_p` to `π'_p`
through `β`, a comparison `m` natural in its first variable and `c`, and the projection maps
`π_s`, `π'_s` correspond to `π_p`, `π'_p` through `e` and `e'`, then `Ψ_X` carries `π_s` to `π'_s`
through `Ex`, `m` and `c`. -/
lemma map_comp_exchange_comp_map_eq_of_iso
    {CZ CX CZ' CX' : Type*} [Category* CZ] [Category* CX] [Category* CZ'] [Category* CX']
    (TX : CX ⥤ CX ⥤ CX) (TX' : CX' ⥤ CX' ⥤ CX')
    {ΨZ : CZ ⥤ CZ'} {ΨX : CX ⥤ CX'} {Rs Rp : CZ ⥤ CX} {Rs' Rp' : CZ' ⥤ CX'}
    (e : Rs ≅ Rp) (e' : Rs' ≅ Rp') (β : Rp ⋙ ΨX ⟶ ΨZ ⋙ Rp') (Ex : Rs ⋙ ΨX ⟶ ΨZ ⋙ Rs')
    (hEx : ∀ K, Ex.app K = ΨX.map (e.hom.app K) ≫ β.app K ≫ e'.inv.app (ΨZ.obj K))
    {M W : CZ} {N : CX} {W' : CZ'} {N' : CX'}
    (πs : (TX.obj (Rs.obj M)).obj N ⟶ Rs.obj W) (πp : (TX.obj (Rp.obj M)).obj N ⟶ Rp.obj W)
    (πs' : (TX'.obj (Rs'.obj (ΨZ.obj M))).obj N' ⟶ Rs'.obj W')
    (πp' : (TX'.obj (Rp'.obj (ΨZ.obj M))).obj N' ⟶ Rp'.obj W')
    (c : ΨZ.obj W ⟶ W') (m : ∀ K, ΨX.obj ((TX.obj K).obj N) ⟶ (TX'.obj (ΨX.obj K)).obj N')
    (hm : ∀ {K K' : CX} (φ : K ⟶ K'),
      ΨX.map ((TX.map φ).app N) ≫ m K' = m K ≫ (TX'.map (ΨX.map φ)).app N')
    (P : πs ≫ e.hom.app W = (TX.map (e.hom.app M)).app N ≫ πp)
    (P' : πs' ≫ e'.hom.app W' = (TX'.map (e'.hom.app (ΨZ.obj M))).app N' ≫ πp')
    (Q : ΨX.map πp ≫ β.app W ≫ Rp'.map c =
      m (Rp.obj M) ≫ (TX'.map (β.app M)).app N' ≫ πp') :
    ΨX.map πs ≫ Ex.app W ≫ Rs'.map c = m (Rs.obj M) ≫ (TX'.map (Ex.app M)).app N' ≫ πs' := by
  have P'' : (TX'.map (e'.inv.app (ΨZ.obj M))).app N' ≫ πs' = πp' ≫ e'.inv.app W' := by
    rw [← cancel_mono (e'.hom.app W'), Category.assoc, Category.assoc, P', Iso.inv_hom_id_app,
      ← NatTrans.comp_app_assoc, ← Functor.map_comp, Iso.inv_hom_id_app, Functor.map_id,
      NatTrans.id_app, Category.id_comp, Category.comp_id]
  simp only [hEx, Functor.map_comp, NatTrans.comp_app, Category.assoc]
  rw [P'', ← e'.inv.naturality c, ← Functor.map_comp_assoc, P, Functor.map_comp_assoc,
    reassoc_of% Q, reassoc_of% (hm (e.hom.app M))]

end CategoryTheory
