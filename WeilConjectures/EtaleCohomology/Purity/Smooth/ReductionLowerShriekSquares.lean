/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.Purity.Smooth.DiagonalOrientationReductionSupports
public import WeilConjectures.SixFunctors.Etale.Derived.Kunneth.RelativeMap
public import WeilConjectures.SixFunctors.Etale.Derived.ClopenLowerShriek
public import WeilConjectures.SixFunctors.Etale.Derived.LowerShriekCompIsoUnit

/-!
# The reduction of coefficients and `Rf_!` along open immersions and composites

Let `ρ : Λ →+* Λ'` be a surjective morphism of finite coefficient rings with principal kernel and
`Ψ = - ⊗ᴸ_Λ Λ'` the derived extension of scalars (`AlgebraicGeometry.Etale.derivedExtendScalars`).
For a closed immersion, `Ψ` commutes with `Ri_!`
(`AlgebraicGeometry.Etale.derivedExtendScalarsLowerShriekIso`). This file provides the
comparisons `Rf_! ⋙ Ψ ⟶ Ψ ⋙ Rf_!` used to compare reductions of `Rf_!` along a
compactification `f = p ∘ j`:

* for an open immersion `j`, the inverse of the transpose under `Rj_! ⊣ Rj^!` of the commutation
  of `Ψ` with `Rj^! ≅ Lj^*` (`AlgebraicGeometry.Etale.derivedExtendScalarsPullbackIso`); the
  transpose is invertible, as `Ψ` commutes with extension by zero;
* for a composite `f ≫ g = h`, the paste of the comparisons for `f` and `g` along the composition
  isomorphisms `Rh_! ≅ Rf_! ⋙ Rg_!`.

## Main definitions

- `AlgebraicGeometry.Etale.derivedExtendScalarsUpperShriekIsoOfIsOpenImmersion`:
  `Rj^! ⋙ Ψ ≅ Ψ ⋙ Rj^!` for an open immersion `j`.
- `AlgebraicGeometry.Etale.derivedExtendScalarsLowerShriekSquareOfIsOpenImmersion`:
  `Ψ ⋙ Rj_! ⟶ Rj_! ⋙ Ψ`, its transpose.
- `AlgebraicGeometry.Etale.derivedExtendScalarsLowerShriekIsoOfIsOpenImmersion`:
  `Rj_! ⋙ Ψ ≅ Ψ ⋙ Rj_!`, its inverse.
- `AlgebraicGeometry.Etale.derivedExtendScalarsLowerShriekMapOfComp`: the paste for a
  composite.
-/

@[expose] public section

universe u

open CategoryTheory Limits

open scoped CategoryTheory.Functor

namespace CategoryTheory

open Category

section Mates

variable {S X W S' X' W' : Type*} [Category S] [Category X] [Category W] [Category S']
  [Category X'] [Category W'] {Ff : S ⥤ X} {Gf : X ⥤ S} {Fp : X ⥤ W} {Gp : W ⥤ X}
  {Fc : S ⥤ W} {Gc : W ⥤ S} {Ff' : S' ⥤ X'} {Gf' : X' ⥤ S'} {Fp' : X' ⥤ W'} {Gp' : W' ⥤ X'}
  {Fc' : S' ⥤ W'} {Gc' : W' ⥤ S'} (af : Ff ⊣ Gf) (ap : Fp ⊣ Gp) (ac : Fc ⊣ Gc)
  (af' : Ff' ⊣ Gf') (ap' : Fp' ⊣ Gp') (ac' : Fc' ⊣ Gc')
  {ΨS : S ⥤ S'} {ΨX : X ⥤ X'} {ΨW : W ⥤ W'}

/-- **Transposes of pullback comparisons compose.** Let `π_f, π_p, π_c` be squares
`Ψ ⋙ F' ⟶ F ⋙ Ψ` for the left adjoints of adjunctions `F_f ⊣ G_f`, `F_p ⊣ G_p`, `F_c ⊣ G_c`,
compatible with an isomorphism `ι : F_c ≅ F_f ⋙ F_p`. Then the transpose of `π_c` is the paste
of the transposes of `π_f` and `π_p`, through the conjugate `G_p ⋙ G_f ≅ G_c` of `ι`. -/
lemma mateEquiv_app_eq_of_conjugateIsoEquiv (πf : TwoSquare ΨS Ff Ff' ΨX)
    (πp : TwoSquare ΨX Fp Fp' ΨW) (πc : TwoSquare ΨS Fc Fc' ΨW) (ι : Fc ≅ Ff ⋙ Fp)
    (ι' : Fc' ≅ Ff' ⋙ Fp')
    (h : ∀ K, πc.app K ≫ ΨW.map (ι.hom.app K) =
      ι'.hom.app (ΨS.obj K) ≫ Fp'.map (πf.app K) ≫ πp.app (Ff.obj K)) (K : W) :
    (mateEquiv ac ac' πc).app K =
      ΨS.map ((conjugateIsoEquiv (af.comp ap) ac ι).inv.app K) ≫
        (mateEquiv af af' πf).app (Gp.obj K) ≫ Gf'.map ((mateEquiv ap ap' πp).app K) ≫
        (conjugateIsoEquiv (af'.comp ap') ac' ι').hom.app (ΨW.obj K) := by
  apply (ac'.homEquiv _ _).symm.injective
  simp only [Adjunction.homEquiv_counit, Functor.map_comp, assoc]
  have hκ : Fc.map ((conjugateIsoEquiv (af.comp ap) ac ι).hom.app K) ≫ ac.counit.app K =
      ι.hom.app (Gf.obj (Gp.obj K)) ≫ Fp.map (af.counit.app (Gp.obj K)) ≫ ap.counit.app K := by
    rw [conjugateIsoEquiv_apply_hom, conjugateEquiv_counit, Adjunction.comp_counit_app]
    rfl
  have hκ' : Fc'.map ((conjugateIsoEquiv (af'.comp ap') ac' ι').hom.app (ΨW.obj K)) ≫
      ac'.counit.app (ΨW.obj K) =
      ι'.hom.app _ ≫ Fp'.map (af'.counit.app (Gp'.obj (ΨW.obj K))) ≫
        ap'.counit.app (ΨW.obj K) := by
    rw [conjugateIsoEquiv_apply_hom, conjugateEquiv_counit, Adjunction.comp_counit_app]
    rfl
  have hε : ac.counit.app K = Fc.map ((conjugateIsoEquiv (af.comp ap) ac ι).inv.app K) ≫
      ι.hom.app (Gf.obj (Gp.obj K)) ≫ Fp.map (af.counit.app (Gp.obj K)) ≫ ap.counit.app K := by
    rw [← hκ, ← Fc.map_comp_assoc, Iso.inv_hom_id_app, Functor.map_id, id_comp]
  have hπc := πc.naturality ((conjugateIsoEquiv (af.comp ap) ac ι).inv.app K)
  have hπp := πp.naturality (af.counit.app (Gp.obj K))
  have hp := mateEquiv_counit ap ap' πp K
  have hf := mateEquiv_counit af af' πf (Gp.obj K)
  have hι := ι'.hom.naturality ((mateEquiv af af' πf).app (Gp.obj K) ≫
    Gf'.map ((mateEquiv ap ap' πp).app K))
  have hn := af'.counit.naturality ((mateEquiv ap ap' πp).app K)
  simp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map,
    Functor.map_comp, assoc] at hπc hπp hp hf hι hn
  rw [mateEquiv_counit, hε]
  simp only [Functor.map_comp]
  rw [← reassoc_of% hπc, reassoc_of% (h _), ← reassoc_of% hπp, ← hp, hκ', reassoc_of% hι]
  rw [← Fp'.map_comp_assoc, ← Fp'.map_comp_assoc, ← hf]
  simp only [Functor.map_comp, assoc]
  rw [← Fp'.map_comp_assoc (Ff'.map (Gf'.map _)), hn, Fp'.map_comp_assoc]

end Mates

section Paste

variable {W X S W' X' S' : Type*} [Category W] [Category X] [Category S] [Category W']
  [Category X'] [Category S'] {Lp Pp : W ⥤ X} {Lf Pf : X ⥤ S} {Lh Ph : W ⥤ S}
  {Lp' Pp' : W' ⥤ X'} {Lf' Pf' : X' ⥤ S'} {Lh' Ph' : W' ⥤ S'}
  {ΨW : W ⥤ W'} {ΨX : X ⥤ X'} {ΨS : S ⥤ S'}

/-- **Comparisons transported along isomorphisms paste.** Let `σ_p, σ_f, σ_h` be squares
`P ⋙ Ψ ⟶ Ψ ⋙ P'` whose `σ_h` is the paste of `σ_f` and `σ_p` through `κ : P_p ⋙ P_f ≅ P_h`,
and let `e : L ≅ P` be isomorphisms compatible with `α : L_h ≅ L_p ⋙ L_f` and `κ`. Then the
transport of `σ_h` along `e` is the paste of the transports of `σ_p` and `σ_f`. -/
lemma TwoSquare.whiskerBottom_whiskerTop_hComp_eq (ep : Lp ≅ Pp) (ef : Lf ≅ Pf) (eh : Lh ≅ Ph)
    (ep' : Lp' ≅ Pp') (ef' : Lf' ≅ Pf') (eh' : Lh' ≅ Ph') (α : Lh ≅ Lp ⋙ Lf)
    (α' : Lh' ≅ Lp' ⋙ Lf') (κ : Pp ⋙ Pf ≅ Ph) (κ' : Pp' ⋙ Pf' ≅ Ph')
    (σp : TwoSquare Pp ΨW ΨX Pp') (σf : TwoSquare Pf ΨX ΨS Pf') (σh : TwoSquare Ph ΨW ΨS Ph')
    (hα : ∀ P, α.hom.app P ≫ ef.hom.app (Lp.obj P) ≫ Pf.map (ep.hom.app P) =
      eh.hom.app P ≫ κ.inv.app P)
    (hα' : ∀ P, α'.hom.app P ≫ ef'.hom.app (Lp'.obj P) ≫ Pf'.map (ep'.hom.app P) =
      eh'.hom.app P ≫ κ'.inv.app P)
    (hσ : ∀ K, σh.app K = ΨS.map (κ.inv.app K) ≫ σf.app (Pp.obj K) ≫ Pf'.map (σp.app K) ≫
      κ'.hom.app (ΨW.obj K)) :
    ((TwoSquare.hComp (TwoSquare.mk _ _ _ _
        (Functor.whiskerRight ep.hom ΨX ≫ σp ≫ Functor.whiskerLeft ΨW ep'.inv))
        (TwoSquare.mk _ _ _ _
        (Functor.whiskerRight ef.hom ΨS ≫ σf ≫ Functor.whiskerLeft ΨX ef'.inv))).whiskerTop
          α.hom).whiskerBottom α'.inv =
      Functor.whiskerRight eh.hom ΨS ≫ σh ≫ Functor.whiskerLeft ΨW eh'.inv := by
  ext K
  simp only [TwoSquare.whiskerBottom_app, TwoSquare.whiskerTop_app, TwoSquare.hComp_app,
    NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app, Functor.comp_obj,
    Functor.map_comp, assoc, hσ]
  have h₁ : eh'.hom.app (ΨW.obj K) = α'.hom.app _ ≫ ef'.hom.app (Lp'.obj (ΨW.obj K)) ≫
      Pf'.map (ep'.hom.app _) ≫ κ'.hom.app _ := by
    rw [reassoc_of% (hα' (ΨW.obj K)), Iso.inv_hom_id_app, comp_id]
  have h₂ : ΨS.map (eh.hom.app K) ≫ ΨS.map (κ.inv.app K) = ΨS.map (α.hom.app K) ≫
      ΨS.map (ef.hom.app (Lp.obj K)) ≫ ΨS.map (Pf.map (ep.hom.app K)) := by
    simp only [← ΨS.map_comp, hα]
  have h₃ := σf.naturality (ep.hom.app K)
  simp only [Functor.comp_obj, Functor.comp_map] at h₃
  rw [← cancel_mono (eh'.hom.app _)]
  simp only [assoc, Iso.inv_hom_id_app, comp_id]
  rw [reassoc_of% h₂, reassoc_of% h₃, h₁, Iso.inv_hom_id_app_assoc, ← Lf'.map_comp_assoc,
    ← Lf'.map_comp_assoc, NatIso.naturality_1_assoc]
  simp only [Functor.map_comp, assoc]
  rw [← Pf'.map_comp_assoc (ep'.inv.app _), Iso.inv_hom_id_app, Functor.map_id, id_comp]

end Paste

section Ambidextrous

variable {P X P' X' : Type*} [Category P] [Category X] [Category P'] [Category X']
  {Lo : X ⥤ P} {Ro : P ⥤ X} {Lo' : X' ⥤ P'} {Ro' : P' ⥤ X'} {F : P ⥤ X} {G : X ⥤ P}
  {F' : P' ⥤ X'} {G' : X' ⥤ P'} {J : X ⥤ P} {J' : X' ⥤ P'}
  (ao : Lo ⊣ Ro) (ao' : Lo' ⊣ Ro') (a : F ⊣ G) (a' : F' ⊣ G') (aJ : J ⊣ F) (aJ' : J' ⊣ F')
  {ΨX : X ⥤ X'} {ΨP : P ⥤ P'}

/-- **Transposes along two adjunctions of an ambidextrous functor are inverse.** Let
`Lo ⊣ Ro`, `F ⊣ G` and `J ⊣ F` be adjunctions with `Lo ≅ J`, `Lo ≅ G` and `F ≅ Ro` (conjugate to
`Lo ≅ J`), such that the unit of `J ⊣ F` is inverse to the counit of `F ⊣ G` through these
isomorphisms, and similarly for primed functors. Let `π : F ⋙ Ψ ≅ Ψ ⋙ F'`. Then the transpose
under `Lo ⊣ Ro` of `π` (read through `F ≅ Ro`) is inverse to the transpose under `F ⊣ G` of
`π⁻¹` (read through `Lo ≅ G`). -/
lemma mateEquiv_symm_comp_eq_id (ν : Lo ≅ J) (ν' : Lo' ≅ J') (e : Lo ≅ G) (e' : Lo' ≅ G')
    (c : F ≅ Ro) (c' : F' ≅ Ro') (π : F ⋙ ΨX ≅ ΨP ⋙ F')
    (hc : conjugateEquiv aJ ao ν.hom = c.hom) (hc' : conjugateEquiv aJ' ao' ν'.hom = c'.hom)
    [IsIso aJ.unit] [IsIso aJ'.unit]
    (hcl : ∀ M, aJ.unit.app M ≫ F.map (ν.inv.app M ≫ e.hom.app M) ≫ a.counit.app M = 𝟙 M)
    (hcl' : ∀ M, aJ'.unit.app M ≫ F'.map (ν'.inv.app M ≫ e'.hom.app M) ≫ a'.counit.app M = 𝟙 M) :
    (mateEquiv ao ao').symm
        (Functor.isoWhiskerRight c.symm ΨX ≪≫ π ≪≫ Functor.isoWhiskerLeft ΨP c').hom ≫
      (Functor.whiskerRight e.hom ΨP ≫ mateEquiv a a' (TwoSquare.mk _ _ _ _ π.inv) ≫
        Functor.whiskerLeft ΨX e'.inv) = 𝟙 _ := by
  -- the unit of `Lo ⊣ Ro`, read through `c` and `ν`, is the unit of `J ⊣ F`
  have h₆ : ∀ M, ao.unit.app M ≫ c.inv.app (Lo.obj M) =
      aJ.unit.app M ≫ F.map (ν.inv.app M) := by
    intro M
    have h := unit_conjugateEquiv aJ ao ν.hom M
    rw [hc] at h
    rw [← cancel_mono (F.map (ν.hom.app M)), assoc, assoc, ← F.map_comp, Iso.inv_hom_id_app,
      F.map_id]
    dsimp only [Functor.comp_obj, Functor.id_obj]
    rw [comp_id, ← c.inv.naturality, ← reassoc_of% h, Iso.hom_inv_id_app]
    exact comp_id _
  have h₆' : ∀ M, ao'.unit.app M ≫ c'.inv.app (Lo'.obj M) =
      aJ'.unit.app M ≫ F'.map (ν'.inv.app M) := by
    intro M
    have h := unit_conjugateEquiv aJ' ao' ν'.hom M
    rw [hc'] at h
    rw [← cancel_mono (F'.map (ν'.hom.app M)), assoc, assoc, ← F'.map_comp, Iso.inv_hom_id_app,
      F'.map_id]
    dsimp only [Functor.comp_obj, Functor.id_obj]
    rw [comp_id, ← c'.inv.naturality, ← reassoc_of% h, Iso.hom_inv_id_app]
    exact comp_id _
  have h₁ : ∀ M, F.map (e.hom.app M) ≫ a.counit.app M =
      F.map (ν.hom.app M) ≫ inv (aJ.unit.app M) := by
    intro M
    rw [← cancel_epi (aJ.unit.app M ≫ F.map (ν.inv.app M))]
    simp only [assoc]
    rw [← F.map_comp_assoc, hcl M, ← F.map_comp_assoc, Iso.inv_hom_id_app]
    simp
  have h₁' : ∀ M, F'.map (e'.hom.app M) ≫ a'.counit.app M =
      F'.map (ν'.hom.app M) ≫ inv (aJ'.unit.app M) := by
    intro M
    rw [← cancel_epi (aJ'.unit.app M ≫ F'.map (ν'.inv.app M))]
    simp only [assoc]
    rw [← F'.map_comp_assoc, hcl' M, ← F'.map_comp_assoc, Iso.inv_hom_id_app]
    simp
  ext N
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    NatTrans.id_app]
  rw [← cancel_mono (e'.hom.app (ΨX.obj N))]
  simp only [assoc, Iso.inv_hom_id_app, id_comp]
  apply (a'.homEquiv _ _).symm.injective
  simp only [Adjunction.homEquiv_counit, Functor.map_comp, assoc]
  rw [show F'.map (𝟙 (G'.obj (ΨX.obj N))) = 𝟙 _ from F'.map_id _]
  erw [id_comp]
  rw [mateEquiv_counit, h₁']
  have hπ := π.inv.naturality (e.hom.app N)
  simp only [Functor.comp_obj, Functor.comp_map] at hπ
  simp only [TwoSquare.mk]
  rw [reassoc_of% hπ, ← ΨX.map_comp, h₁, ΨX.map_comp]
  have h₅ := unit_mateEquiv ao ao'
    ((mateEquiv ao ao').symm
      (Functor.isoWhiskerRight c.symm ΨX ≪≫ π ≪≫ Functor.isoWhiskerLeft ΨP c').hom) N
  rw [Equiv.apply_symm_apply] at h₅
  have hc'n := c'.hom.naturality
    (((mateEquiv ao ao').symm
      (Functor.isoWhiskerRight c.symm ΨX ≪≫ π ≪≫ Functor.isoWhiskerLeft ΨP c').hom).app N)
  simp only [Functor.comp_obj, Functor.id_obj, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Iso.symm_hom] at h₅ hc'n
  have h₇ : ΨX.map (aJ.unit.app N) ≫ ΨX.map (F.map (ν.inv.app N)) ≫ π.hom.app (Lo.obj N) =
      aJ'.unit.app (ΨX.obj N) ≫ F'.map (ν'.inv.app _) ≫
        F'.map (((mateEquiv ao ao').symm
          (Functor.isoWhiskerRight c.symm ΨX ≪≫ π ≪≫ Functor.isoWhiskerLeft ΨP c').hom).app N) := by
    rw [← reassoc_of% (h₆' (ΨX.obj N)), ← ΨX.map_comp_assoc, ← h₆, ΨX.map_comp_assoc,
      ← cancel_mono (c'.hom.app (ΨP.obj (Lo.obj N)))]
    simp only [assoc]
    erw [hc'n, Iso.inv_hom_id_app_assoc]
    exact h₅
  rw [← cancel_epi (aJ'.unit.app (ΨX.obj N) ≫ F'.map (ν'.inv.app _)), assoc, ← reassoc_of% h₇]
  simp only [Iso.hom_inv_id_app_assoc, assoc]
  simp only [← ΨX.map_comp, ← F.map_comp_assoc, ← F'.map_comp_assoc]
  simp

end Ambidextrous

end CategoryTheory

namespace AlgebraicGeometry.Etale

open Scheme

variable {Λ Λ' : Type (u + 1)} [CommRing Λ] [CommRing Λ'] {ρ : Λ →+* Λ'} {a : Λ}
  (hρ : Function.Surjective ρ) (ha : RingHom.ker ρ = Ideal.span {a}) [Finite Λ] [Finite Λ']

section LowerStar

omit [Finite Λ] [Finite Λ'] in
/-- **The comparisons `Ψ Rf_* ⟶ Rf_* Ψ` compose**: for `p ≫ f = c`, the comparison for `c` is
the paste of those for `f` and `p` through the composition isomorphisms `Rp_* ⋙ Rf_* ≅ Rc_*`
(`AlgebraicGeometry.Etale.rightDerivedLowerStarCompIsoOfComp`). -/
lemma derivedExtendScalarsLowerStarMap_app_eq_comp {W X S : Scheme.{u}} (p : W ⟶ X) (f : X ⟶ S)
    (c : W ⟶ S) (hp : p ≫ f = c)
    (K : _root_.DerivedCategory (Sheaf W.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (derivedExtendScalarsLowerStarMap hρ ha c).app K =
      (derivedExtendScalars hρ ha S).map
          ((rightDerivedLowerStarCompIsoOfComp _ p f c hp).inv.app K) ≫
        (derivedExtendScalarsLowerStarMap hρ ha f).app ((R((p)_*[ModuleCat.{u + 1} Λ])).obj K) ≫
        (R((f)_*[ModuleCat.{u + 1} Λ'])).map ((derivedExtendScalarsLowerStarMap hρ ha p).app K) ≫
        (rightDerivedLowerStarCompIsoOfComp _ p f c hp).hom.app
          ((derivedExtendScalars hρ ha W).obj K) := by
  refine mateEquiv_app_eq_of_conjugateIsoEquiv _ _ _ _ _ _ _ _ _
    (leftDerivedUpperStarComp _ p f c hp.symm) (leftDerivedUpperStarComp _ p f c hp.symm)
    (fun K ↦ ?_) K
  have h := derivedExtendScalarsPullbackMap_comp hρ ha p f c hp.symm K
  simp only [← derivedExtendScalarsPullbackIso_hom] at h
  simp only [TwoSquare.mk, Functor.comp_obj]
  rw [← cancel_epi ((derivedExtendScalarsPullbackIso hρ ha c).hom.app K),
    Iso.hom_inv_id_app_assoc, ← reassoc_of% h, ← Functor.map_comp_assoc, Iso.hom_inv_id_app]
  dsimp only [Functor.comp_obj]
  rw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id_app]
  exact (Category.comp_id _).symm

end LowerStar

section OpenImmersion

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] [HasCompactification j]
  [QuasiCompact j]

variable (Λ) in
/-- The exceptional inverse image along an open immersion is the derived pullback,
`Lj^* ≅ D(j^*) ≅ Rj^!`. -/
noncomputable def leftDerivedUpperStarIsoRightDerivedUpperShriek :
    L((j)^*[ModuleCat.{u + 1} Λ]) ≅ R(j)^![Λ] :=
  leftDerivedUpperStarIsoMapDerivedCategory _ j ≪≫
    (rightDerivedUpperShriekIsoOfIsOpenImmersion Λ j).symm

/-- **The derived extension of scalars commutes with `Rj^!`** for an open immersion `j`:
`Ψ_U(Rj^! K) ≅ Rj^!(Ψ_X K)`, the commutation of `Ψ` with the derived pullback
(`AlgebraicGeometry.Etale.derivedExtendScalarsPullbackIso`) through `Rj^! ≅ Lj^*`. -/
noncomputable def derivedExtendScalarsUpperShriekIsoOfIsOpenImmersion :
    R(j)^![Λ] ⋙ derivedExtendScalars hρ ha U ≅ derivedExtendScalars hρ ha X ⋙ R(j)^![Λ'] :=
  Functor.isoWhiskerRight (leftDerivedUpperStarIsoRightDerivedUpperShriek Λ j).symm _ ≪≫
    derivedExtendScalarsPullbackIso hρ ha j ≪≫
    Functor.isoWhiskerLeft _ (leftDerivedUpperStarIsoRightDerivedUpperShriek Λ' j)

/-- The comparison `Ψ_X(Rj_! N) ⟶ Rj_!(Ψ_U N)`, written `Ψ ⋙ Rj_! ⟶ Rj_! ⋙ Ψ`, for an open
immersion `j`: the transpose under the adjunctions `Rj_! ⊣ Rj^!` of
`derivedExtendScalarsUpperShriekIsoOfIsOpenImmersion`. -/
noncomputable def derivedExtendScalarsLowerShriekSquareOfIsOpenImmersion :
    TwoSquare (derivedExtendScalars hρ ha U) R(j)_![ModuleCat.{u + 1} Λ]
      R(j)_![ModuleCat.{u + 1} Λ'] (derivedExtendScalars hρ ha X) :=
  (mateEquiv (rightDerivedUpperShriekAdjunction Λ j)
    (rightDerivedUpperShriekAdjunction Λ' j)).symm
    (derivedExtendScalarsUpperShriekIsoOfIsOpenImmersion hρ ha j).hom

/-- The transpose of `derivedExtendScalarsLowerShriekSquareOfIsOpenImmersion` under
`Rj_! ⊣ Rj^!` is `derivedExtendScalarsUpperShriekIsoOfIsOpenImmersion`. -/
lemma mateEquiv_derivedExtendScalarsLowerShriekSquareOfIsOpenImmersion :
    mateEquiv (rightDerivedUpperShriekAdjunction Λ j) (rightDerivedUpperShriekAdjunction Λ' j)
        (derivedExtendScalarsLowerShriekSquareOfIsOpenImmersion hρ ha j) =
      (derivedExtendScalarsUpperShriekIsoOfIsOpenImmersion hρ ha j).hom :=
  Equiv.apply_symm_apply _ _

/-- The comparison `Ψ ⋙ Rj_! ⟶ Rj_! ⋙ Ψ` of an open immersion `j` is an isomorphism: the
derived extension of scalars commutes with extension by zero. This is checked after `j^*`, where
it is identified, through the invertible units of the adjunctions `Rj_! ⊣ Rj^!`, with
`derivedExtendScalarsUpperShriekIsoOfIsOpenImmersion`, and after the pullback to the closed
complement of `j`, where its source and target vanish. -/
instance isIso_derivedExtendScalarsLowerShriekSquareOfIsOpenImmersion :
    IsIso (derivedExtendScalarsLowerShriekSquareOfIsOpenImmersion hρ ha j) := by
  have hu (Γ : Type (u + 1)) [CommRing Γ] [Finite Γ] :
      IsIso (rightDerivedUpperShriekAdjunction Γ j).unit := by
    have ff := (derivedOpenImmersionLowerShriekUpperStarAdjunction (ModuleCat.{u + 1} Γ)
      j).fullyFaithfulLOfIsIsoUnit.ofIso (rightDerivedLowerShriekIsoOfIsOpenImmersion Γ j).symm
    have := ff.full
    have := ff.faithful
    infer_instance
  have (N : _root_.DerivedCategory (Sheaf U.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
      IsIso ((derivedExtendScalarsLowerShriekSquareOfIsOpenImmersion hρ ha j).app N) := by
    have hd : Disjoint (Set.range j.closedComplement.base) (Set.range j.base) := by
      rw [j.range_closedComplement]
      exact disjoint_compl_left
    refine (jointlyReflectIsomorphisms_mapDerivedCategoryUpperStar' (ModuleCat.{u + 1} Λ') j
      j.closedComplement j.range_closedComplement).isIso_of_pairFunctor _ ?_ ?_
    · -- after `j^*`, the comparison is the transpose `Rj^! ⋙ Ψ ≅ Ψ ⋙ Rj^!`
      rw [← NatIso.isIso_map_iff (rightDerivedUpperShriekIsoOfIsOpenImmersion Λ' j)]
      have := hu Λ
      have := hu Λ'
      have h := unit_mateEquiv (rightDerivedUpperShriekAdjunction Λ j)
        (rightDerivedUpperShriekAdjunction Λ' j)
        (derivedExtendScalarsLowerShriekSquareOfIsOpenImmersion hρ ha j) N
      rw [mateEquiv_derivedExtendScalarsLowerShriekSquareOfIsOpenImmersion] at h
      dsimp only [Functor.id_obj, Functor.comp_obj] at h
      have hc : IsIso ((derivedExtendScalars hρ ha U).map
          ((rightDerivedUpperShriekAdjunction Λ j).unit.app N) ≫
          (derivedExtendScalarsUpperShriekIsoOfIsOpenImmersion hρ ha j).hom.app
            ((R(j)_![ModuleCat.{u + 1} Λ]).obj N)) :=
        inferInstance
      rw [h] at hc
      exact IsIso.of_isIso_comp_left ((rightDerivedUpperShriekAdjunction Λ' j).unit.app _) _
    · -- after the pullback to the closed complement, both sides vanish
      have h₁ : IsZero (D((j.closedComplement)^*[ModuleCat.{u + 1} Λ']).obj
          ((R(j)_![ModuleCat.{u + 1} Λ']).obj ((derivedExtendScalars hρ ha U).obj N))) :=
        (isZero_mapDerivedCategoryUpperStar_obj_openImmersionLowerShriek_of_disjoint_range _ j
          j.closedComplement hd _).of_iso (D((j.closedComplement)^*[ModuleCat.{u + 1} Λ']).mapIso
            ((rightDerivedLowerShriekIsoOfIsOpenImmersion Λ' j).app _))
      have h₂ : IsZero (D((j.closedComplement)^*[ModuleCat.{u + 1} Λ']).obj
          ((derivedExtendScalars hρ ha X).obj ((R(j)_![ModuleCat.{u + 1} Λ]).obj N))) := by
        have (S : Scheme.{u}) : (derivedExtendScalars hρ ha S).PreservesZeroMorphisms :=
          have := (derivedExtendScalarsAdjunction hρ ha S).isLeftAdjoint
          inferInstance
        have h₃ : IsZero (D((j.closedComplement)^*[ModuleCat.{u + 1} Λ]).obj
            ((R(j)_![ModuleCat.{u + 1} Λ]).obj N)) :=
          (isZero_mapDerivedCategoryUpperStar_obj_openImmersionLowerShriek_of_disjoint_range _ j
            j.closedComplement hd N).of_iso (D((j.closedComplement)^*[ModuleCat.{u + 1} Λ]).mapIso
              ((rightDerivedLowerShriekIsoOfIsOpenImmersion Λ j).app N))
        exact (Functor.map_isZero (derivedExtendScalars hρ ha _) h₃).of_iso
          (((leftDerivedUpperStarIsoMapDerivedCategory _ _).app _).symm ≪≫
            ((derivedExtendScalarsPullbackIso hρ ha j.closedComplement).app _).symm ≪≫
            (derivedExtendScalars hρ ha _).mapIso
              ((leftDerivedUpperStarIsoMapDerivedCategory _ _).app _))
      exact ⟨0, h₁.eq_of_src _ _, h₂.eq_of_src _ _⟩
  exact NatIso.isIso_of_isIso_app _


/-- **The derived extension of scalars commutes with `Rj_!`** for an open immersion `j`:
`Ψ_X(Rj_! N) ≅ Rj_!(Ψ_U N)`, the inverse of
`derivedExtendScalarsLowerShriekSquareOfIsOpenImmersion`. -/
noncomputable def derivedExtendScalarsLowerShriekIsoOfIsOpenImmersion :
    R(j)_![ModuleCat.{u + 1} Λ] ⋙ derivedExtendScalars hρ ha X ≅
      derivedExtendScalars hρ ha U ⋙ R(j)_![ModuleCat.{u + 1} Λ'] :=
  (asIso (derivedExtendScalarsLowerShriekSquareOfIsOpenImmersion hρ ha j)).symm

@[reassoc (attr := simp)]
lemma derivedExtendScalarsLowerShriekIsoOfIsOpenImmersion_hom_app_comp
    (N : _root_.DerivedCategory (Sheaf U.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (derivedExtendScalarsLowerShriekIsoOfIsOpenImmersion hρ ha j).hom.app N ≫
        (derivedExtendScalarsLowerShriekSquareOfIsOpenImmersion hρ ha j).app N = 𝟙 _ :=
  (derivedExtendScalarsLowerShriekIsoOfIsOpenImmersion hρ ha j).hom_inv_id_app N

end OpenImmersion

section Comp

variable {X Y S : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ S) (h : X ⟶ S) (w : f ≫ g = h)
  [HasCompactification f] [HasCompactification g] [HasCompactification h] [QuasiCompact h]

/-- The comparison `Rh_! ⋙ Ψ ⟶ Ψ ⋙ Rh_!` for a composite `f ≫ g = h`: the horizontal paste of
comparisons `θ` for `f` and `ε` for `g`, transported along the composition isomorphisms
`Rh_! ≅ Rf_! ⋙ Rg_!` (`AlgebraicGeometry.Etale.rightDerivedLowerShriekCompIsoOfEq`). -/
noncomputable def derivedExtendScalarsLowerShriekMapOfComp
    (θ : TwoSquare R(f)_![ModuleCat.{u + 1} Λ] (derivedExtendScalars hρ ha X)
      (derivedExtendScalars hρ ha Y) R(f)_![ModuleCat.{u + 1} Λ'])
    (ε : TwoSquare R(g)_![ModuleCat.{u + 1} Λ] (derivedExtendScalars hρ ha Y)
      (derivedExtendScalars hρ ha S) R(g)_![ModuleCat.{u + 1} Λ']) :
    TwoSquare R(h)_![ModuleCat.{u + 1} Λ] (derivedExtendScalars hρ ha X)
      (derivedExtendScalars hρ ha S) R(h)_![ModuleCat.{u + 1} Λ'] :=
  ((θ.hComp ε).whiskerTop (rightDerivedLowerShriekCompIsoOfEq Λ f g h w).hom).whiskerBottom
    (rightDerivedLowerShriekCompIsoOfEq Λ' f g h w).inv

end Comp

section Proper

variable {X Y : Scheme.{u}} (p : X ⟶ Y) [HasCompactification p] [IsProper p]

/-- The comparison `Rp_! ⋙ Ψ ⟶ Ψ ⋙ Rp_!` for a proper `p`: the comparison
`Ψ Rp_* ⟶ Rp_* Ψ` (`AlgebraicGeometry.Etale.derivedExtendScalarsLowerStarMap`) through
`Rp_! ≅ Rp_*` (`AlgebraicGeometry.Etale.rightDerivedLowerShriekIsoRightDerivedLowerStar`). -/
noncomputable def derivedExtendScalarsLowerShriekMapOfIsProper :
    TwoSquare R(p)_![ModuleCat.{u + 1} Λ] (derivedExtendScalars hρ ha X)
      (derivedExtendScalars hρ ha Y) R(p)_![ModuleCat.{u + 1} Λ'] :=
  Functor.whiskerRight
      (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) p).hom
      (derivedExtendScalars hρ ha Y) ≫ derivedExtendScalarsLowerStarMap hρ ha p ≫
    Functor.whiskerLeft (derivedExtendScalars hρ ha X)
      (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ') p).inv

omit [Finite Λ] [Finite Λ'] in
/-- For a closed immersion, `derivedExtendScalarsLowerShriekMapOfIsProper` is the commutation
`Ψ ⋙ Ri_! ≅ Ri_! ⋙ Ψ` of `AlgebraicGeometry.Etale.derivedExtendScalarsLowerShriekIso`. -/
lemma derivedExtendScalarsLowerShriekMapOfIsProper_eq [IsClosedImmersion p] :
    derivedExtendScalarsLowerShriekMapOfIsProper hρ ha p =
      (derivedExtendScalarsLowerShriekIso hρ ha p).hom :=
  rfl

end Proper

section ProperComp

variable {W X S : Scheme.{u}} (p : W ⟶ X) (f : X ⟶ S) (h : W ⟶ S) (w : p ≫ f = h)
  [hp : HasCompactification p] [hf : HasCompactification f] [hh : HasCompactification h]
  [QuasiCompact h]
  [IsProper p] [IsProper f] [IsProper h]

/-- **The comparisons of `Ψ` with `R_!` of proper morphisms compose**: for `p ≫ f = h`, the
paste (`derivedExtendScalarsLowerShriekMapOfComp`) of the comparisons of `p` and `f` is the one
of `h`. Through `R_! ≅ R_*`, this is the composition of the comparisons with `R_*`
(`derivedExtendScalarsLowerStarMap_app_eq_comp`), as forgetting supports is compatible with
composition (`rightDerivedLowerShriekCompIso_hom_app_comp_isoRightDerivedLowerStar`). -/
theorem derivedExtendScalarsLowerShriekMapOfComp_eq :
    derivedExtendScalarsLowerShriekMapOfComp hρ ha p f h w
        (derivedExtendScalarsLowerShriekMapOfIsProper hρ ha p)
        (derivedExtendScalarsLowerShriekMapOfIsProper hρ ha f) =
      derivedExtendScalarsLowerShriekMapOfIsProper hρ ha h := by
  subst w
  obtain rfl : hp = HasCompactification.of_isProper p := Subsingleton.elim _ _
  obtain rfl : hf = HasCompactification.of_isProper f := Subsingleton.elim _ _
  obtain rfl : hh = HasCompactification.of_isProper (p ≫ f) := Subsingleton.elim _ _
  refine TwoSquare.whiskerBottom_whiskerTop_hComp_eq _ _ _ _ _ _ _ _
    (rightDerivedLowerStarCompIsoOfComp _ p f _ rfl)
    (rightDerivedLowerStarCompIsoOfComp _ p f _ rfl) _ _ _ (fun P ↦ ?_) (fun P ↦ ?_)
    (derivedExtendScalarsLowerStarMap_app_eq_comp hρ ha p f _ rfl)
  · rw [show (rightDerivedLowerShriekCompIsoOfEq Λ p f (p ≫ f) rfl).hom.app P =
        (rightDerivedLowerShriekCompIso Λ p f).hom.app P by
      simp only [rightDerivedLowerShriekCompIsoOfEq, Iso.trans_hom, eqToIso_refl, Iso.refl_hom,
        Category.id_comp]]
    exact rightDerivedLowerShriekCompIso_hom_app_comp_isoRightDerivedLowerStar Λ p f P
  · rw [show (rightDerivedLowerShriekCompIsoOfEq Λ' p f (p ≫ f) rfl).hom.app P =
        (rightDerivedLowerShriekCompIso Λ' p f).hom.app P by
      simp only [rightDerivedLowerShriekCompIsoOfEq, Iso.trans_hom, eqToIso_refl, Iso.refl_hom,
        Category.id_comp]]
    exact rightDerivedLowerShriekCompIso_hom_app_comp_isoRightDerivedLowerStar Λ' p f P

end ProperComp

section Clopen

variable {X P : Scheme.{u}} (i : X ⟶ P) [IsOpenImmersion i] [IsClosedImmersion i]
  [hi : HasCompactification i] [QuasiCompact i]

/-- **For an open and closed immersion `i`, the two commutations of `Ψ` with `Ri_!` agree**: the
one of the open immersion (`derivedExtendScalarsLowerShriekIsoOfIsOpenImmersion`, through
`Ri^! ≅ Li^*`) is the one of the proper morphism (`derivedExtendScalarsLowerShriekMapOfIsProper`,
through `Ri_! ≅ Ri_*`). -/
theorem derivedExtendScalarsLowerShriekIsoOfIsOpenImmersion_hom_eq :
    (derivedExtendScalarsLowerShriekIsoOfIsOpenImmersion hρ ha i).hom =
      derivedExtendScalarsLowerShriekMapOfIsProper hρ ha i := by
  obtain rfl : hi = HasCompactification.of_isProper i := Subsingleton.elim _ _
  have h := mateEquiv_symm_comp_eq_id (rightDerivedUpperShriekAdjunction Λ i)
    (rightDerivedUpperShriekAdjunction Λ' i) (derivedUpperStarLowerStarAdjunction _ i)
    (derivedUpperStarLowerStarAdjunction _ i)
    (openImmersionLowerShriekLeftDerivedUpperStarAdjunction _ i)
    (openImmersionLowerShriekLeftDerivedUpperStarAdjunction _ i)
    (rightDerivedLowerShriekIsoOfIsOpenImmersion Λ i)
    (rightDerivedLowerShriekIsoOfIsOpenImmersion Λ' i)
    (rightDerivedLowerShriekIsoRightDerivedLowerStar _ i)
    (rightDerivedLowerShriekIsoRightDerivedLowerStar _ i)
    (leftDerivedUpperStarIsoRightDerivedUpperShriek Λ i)
    (leftDerivedUpperStarIsoRightDerivedUpperShriek Λ' i)
    (derivedExtendScalarsPullbackIso hρ ha i)
    (conjugateEquiv_rightDerivedLowerShriekIsoOfIsOpenImmersion i)
    (conjugateEquiv_rightDerivedLowerShriekIsoOfIsOpenImmersion i)
    (unit_app_comp_map_comp_counit_app_eq_id i) (unit_app_comp_map_comp_counit_app_eq_id i)
  change derivedExtendScalarsLowerShriekSquareOfIsOpenImmersion hρ ha i ≫ _ = 𝟙 _ at h
  rw [derivedExtendScalarsLowerShriekIsoOfIsOpenImmersion, Iso.symm_hom, asIso_inv]
  exact (IsIso.eq_inv_of_hom_inv_id h).symm

end Clopen

end AlgebraicGeometry.Etale
