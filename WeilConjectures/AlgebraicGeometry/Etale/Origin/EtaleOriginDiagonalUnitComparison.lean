/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Etale.Origin.EtaleOriginPullbackComparisonComp
public import WeilConjectures.AlgebraicGeometry.Etale.Origin.EtaleOriginPushforwardComparison
public import WeilConjectures.Tactic.TransportExact
public import WeilConjectures.SixFunctors.Etale.Derived.UpperStarIdCoherence
public import WeilConjectures.SixFunctors.Etale.Derived.UpperStarMonoidal.CommSq

/-!
# The étale to pro-étale comparison and diagonal units

Let `Δ : X ⟶ W`, `a : W ⟶ X`, `b : W ⟶ Z` and `j : X ⟶ Z` be morphisms of schemes with
`Δ ≫ a ≫ j = Δ ≫ b` (for a compactification `X ⟶ Z ⟶ Y` of `X ⟶ Y`, the graph `Δ` of `j` and the
projections of `W = Z ×_Y X`). The *diagonal unit*
`j^* V ⟶ a_* a^* j^* V ⟶ a_* Δ_* Δ^* a^* j^* V ≅ a_* Δ_* Δ^* b^* V`
is built from the units of `a^* ⊣ a_*` and `Δ^* ⊣ Δ_*` and from the composition isomorphisms of
derived pullbacks. We show that the comparison `C` from étale to pro-étale constant finite
coefficients carries the étale diagonal unit to the pro-étale constant-ring one, through the
commutations of `C` with derived pullbacks and direct images.

## Main definitions

* `AlgebraicGeometry.ProEtale.etaleDiagonalPullbackIso`: the étale isomorphism
  `Δ^* a^* j^* ≅ Δ^* b^*`.
* `AlgebraicGeometry.ProEtale.proEtaleConstantRingDiagonalPullbackIso`: the pro-étale
  constant-ring isomorphism `Δ^* a^* j^* ≅ Δ^* b^*`.

## Main statements

* `AlgebraicGeometry.ProEtale.map_etaleDiagonalPullbackIso_hom_app`: the comparison `C`
  carries the étale isomorphism `Δ^* a^* j^* ≅ Δ^* b^*` to the pro-étale one.
* `AlgebraicGeometry.ProEtale.map_etaleDiagonalUnit_comp_pushforward`: the comparison `C` carries
  the étale diagonal unit to the pro-étale constant-ring diagonal unit.
* `AlgebraicGeometry.ProEtale.etaleDiagonalUnit_id_comp_kernel`: for `j = 𝟙`, the étale diagonal
  unit followed by a kernel `Δ_* Δ^* ⟶ G` is, up to `𝟙^* ≅ 𝟭`, the kernel unit
  `M ⟶ a_* G (b^* M)` of `CategoryTheory.Adjunction.kernelUnit`.

## Implementation details

The diagram chases are carried out for abstract functors and comparisons
(`CategoryTheory.CompCoherence.map_diagonalIso_hom_app`,
`CategoryTheory.Adjunction.map_diagonalUnit_comp`) and then instantiated with `transport_exact`:
chasing them directly in the derived categories makes the kernel time out.

Both isomorphisms `Δ^* a^* j^* ≅ Δ^* b^*` are composites of composition isomorphisms of derived
pullbacks and of the transport along `(Δ ≫ a) ≫ j = Δ ≫ b`; the commutations of `C` with derived
pullbacks are compatible with both
(`AlgebraicGeometry.ProEtale.finiteCoefficientIntrinsicDerivedComparisonPullbackIso_compCoherence`).
The commutations of `C` with derived direct images are mates of those with derived pullbacks, so
they carry the étale units to the pro-étale ones
(`AlgebraicGeometry.ProEtale.unit_comp_finiteCoefficientIntrinsicDerivedComparisonPushforward_app`).
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory

open scoped CategoryTheory.Functor

namespace CategoryTheory

variable {Cz Cx Cw Pz Px Pw : Type*} [Category* Cz] [Category* Cx] [Category* Cw] [Category* Pz]
  [Category* Px] [Category* Pw] {CZ : Cz ⥤ Pz} {CX : Cx ⥤ Px} {CW : Cw ⥤ Pw}
  {lj : Cz ⥤ Cx} {la : Cx ⥤ Cw} {lΔ : Cw ⥤ Cx} {lb : Cz ⥤ Cw} {lΔa : Cx ⥤ Cx}
  {lΔaj lΔb : Cz ⥤ Cx}
  {pj : Pz ⥤ Px} {pa : Px ⥤ Pw} {pΔ : Pw ⥤ Px} {pb : Pz ⥤ Pw} {pΔa : Px ⥤ Px}
  {pΔaj pΔb : Pz ⥤ Px}

/-- Let `C` be compatible with composition isomorphisms `Δ^* a^* ≅ (Δa)^*`, `(Δa)^* j^* ≅ (Δaj)^*`
and `Δ^* b^* ≅ (Δb)^*` on both sides, and with transports `(Δaj)^* ≅ (Δb)^*`. Then `C` carries the
composite `Δ^* a^* j^* ≅ (Δaj)^* ≅ (Δb)^* ≅ Δ^* b^*` to the corresponding composite. -/
theorem CompCoherence.map_diagonalIso_hom_app
    {eΔa : lΔa ≅ la ⋙ lΔ} {eΔaj : lΔaj ≅ lj ⋙ lΔa} {eΔb : lΔb ≅ lb ⋙ lΔ}
    {cΔa : pa ⋙ pΔ ≅ pΔa} {cΔaj : pj ⋙ pΔa ≅ pΔaj} {cΔb : pb ⋙ pΔ ≅ pΔb}
    {φj : lj ⋙ CX ≅ CZ ⋙ pj} {φa : la ⋙ CW ≅ CX ⋙ pa} {φΔ : lΔ ⋙ CX ≅ CW ⋙ pΔ}
    {φb : lb ⋙ CW ≅ CZ ⋙ pb} {φΔa : lΔa ⋙ CX ≅ CX ⋙ pΔa} {φΔaj : lΔaj ⋙ CX ≅ CZ ⋙ pΔaj}
    {φΔb : lΔb ⋙ CX ≅ CZ ⋙ pΔb} (tE : lΔaj ≅ lΔb) (tP : pΔaj ≅ pΔb)
    (hΔa : CompCoherence eΔa cΔa.symm φa φΔ φΔa)
    (hΔaj : CompCoherence eΔaj cΔaj.symm φj φΔa φΔaj)
    (hΔb : CompCoherence eΔb cΔb.symm φb φΔ φΔb)
    (ht : ∀ V, φΔaj.hom.app V ≫ tP.hom.app (CZ.obj V) = CX.map (tE.hom.app V) ≫ φΔb.hom.app V)
    (V : Cz) :
    CX.map ((Functor.isoWhiskerLeft lj eΔa.symm ≪≫ eΔaj.symm ≪≫ tE ≪≫ eΔb).hom.app V) ≫
        φΔ.hom.app (lb.obj V) ≫ pΔ.map (φb.hom.app V) =
      φΔ.hom.app (la.obj (lj.obj V)) ≫ pΔ.map (φa.hom.app (lj.obj V)) ≫
        pΔ.map (pa.map (φj.hom.app V)) ≫
        (Functor.isoWhiskerLeft pj cΔa ≪≫ cΔaj ≪≫ tP ≪≫ cΔb.symm).hom.app (CZ.obj V) := by
  have e₁ := hΔb V
  have e₂ := hΔaj V
  have e₃ := hΔa (lj.obj V)
  have n := cΔa.hom.naturality (φj.hom.app V)
  dsimp at e₁ e₂ e₃ n
  have e₂' : CX.map (eΔaj.inv.app V) ≫ φΔaj.hom.app V =
      φΔa.hom.app (lj.obj V) ≫ pΔa.map (φj.hom.app V) ≫ cΔaj.hom.app (CZ.obj V) := by
    rw [← cancel_epi (CX.map (eΔaj.hom.app V)), ← CX.map_comp_assoc, Iso.hom_inv_id_app,
      CX.map_id, Category.id_comp, ← reassoc_of% e₂, Iso.inv_hom_id_app, Category.comp_id]
  have e₃' : CX.map (eΔa.inv.app (lj.obj V)) ≫ φΔa.hom.app (lj.obj V) =
      φΔ.hom.app (la.obj (lj.obj V)) ≫ pΔ.map (φa.hom.app (lj.obj V)) ≫
        cΔa.hom.app (CX.obj (lj.obj V)) := by
    rw [← cancel_epi (CX.map (eΔa.hom.app (lj.obj V))), ← CX.map_comp_assoc, Iso.hom_inv_id_app,
      CX.map_id, Category.id_comp, ← reassoc_of% e₃, Iso.inv_hom_id_app, Category.comp_id]
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, Iso.symm_hom, Functor.map_comp, Category.assoc]
  rw [← e₁, ← reassoc_of% (ht V), reassoc_of% e₂', reassoc_of% e₃', reassoc_of% n]

variable {ra : Cw ⥤ Cx} {rΔ : Cx ⥤ Cw} {qa : Pw ⥤ Px} {qΔ : Px ⥤ Pw}

section Unit

variable {C D : Type*} [Category* C] [Category* D] {L1 lΔa lΔa1 lΔb : C ⥤ C} {la lb : C ⥤ D}
  {lΔ : D ⥤ C}

/-- Let `Δ^* a^* ≅ (Δa)^*`, `(Δa)^* 𝟙^* ≅ (Δa𝟙)^*` and `Δ^* b^* ≅ (Δb)^*` be composition
isomorphisms satisfying the right unit law for `𝟙^* ≅ 𝟭`, and compatible with the transports along
`Δa𝟙 = Δa` and `Δa = Δb`. Then `Δ^* a^* 𝟙^* ≅ (Δa𝟙)^* = (Δb)^* ≅ Δ^* b^*` is `𝟙^* ≅ 𝟭` followed
by `Δ^* a^* ≅ (Δa)^* = (Δb)^* ≅ Δ^* b^*`. -/
theorem Iso.diagonalIso_id_hom_app (idI : L1 ≅ 𝟭 C) (eΔa : lΔa ≅ la ⋙ lΔ)
    (eΔa1 : lΔa1 ≅ L1 ⋙ lΔa) (eΔb : lΔb ≅ lb ⋙ lΔ) (eΔb' : lΔa ≅ lb ⋙ lΔ)
    (p : lΔa1 = lΔa) (q : lΔa1 = lΔb) (r : lΔa = lΔb) (eΔa1'' : lΔa ≅ L1 ⋙ lΔa)
    (hid : ∀ M, eΔa1''.hom.app M ≫ lΔa.map (idI.hom.app M) = 𝟙 _)
    (h₁ : ∀ M, eΔa1.hom.app M = (eqToHom p).app M ≫ eΔa1''.hom.app M)
    (h₂ : ∀ M, eΔb'.hom.app M = (eqToHom r).app M ≫ eΔb.hom.app M) (M : C) :
    (Functor.isoWhiskerLeft L1 eΔa.symm ≪≫ eΔa1.symm ≪≫ eqToIso q ≪≫ eΔb).hom.app M =
      lΔ.map (la.map (idI.hom.app M)) ≫ (eΔa.symm ≪≫ eΔb').hom.app M := by
  have hinv : eΔa1''.inv.app M = lΔa.map (idI.hom.app M) := by
    rw [← cancel_epi (eΔa1''.hom.app M), Iso.hom_inv_id_app, hid]
  have n := eΔa.inv.naturality (idI.hom.app M)
  have e₁ : eΔa1.inv.app M = lΔa.map (idI.hom.app M) ≫ (eqToHom p.symm).app M := by
    rw [← hinv, ← cancel_epi (eΔa1.hom.app M), Iso.hom_inv_id_app, h₁ M]
    simp [eqToHom_app]
  dsimp at n
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, Iso.symm_hom, h₂ M, e₁, Category.assoc, eqToIso.hom]
  rw [reassoc_of% n]
  simp [eqToHom_app]

end Unit

section Kernel

variable {C D : Type*} [Category* C] [Category* D] {la : C ⥤ D} {lΔ : D ⥤ C} {ra : D ⥤ C}
  {rΔ : C ⥤ D} {G : D ⥤ D}

/-- The diagonal unit `X' ⟶ a_* a^* X' ⟶ a_* Δ_* Δ^* a^* X'`, followed by `Δ_*` of
`Δ^* a^* g ≫ φ` for `g : X' ⟶ X`, is `g` followed by the diagonal unit at `X` and `φ`; composed
with a kernel `κ`, this is the adjoint transpose of `X ⟶ Δ_* Δ^* a^* X ⟶ Δ_* φ ⟶ κ`. -/
theorem Adjunction.unit_comp_map_unit_comp_kernel (adjA : la ⊣ ra) (adjΔ : lΔ ⊣ rΔ)
    (κ : lΔ ⋙ rΔ ⟶ G) {X' X : C} (g : X' ⟶ X) {Y : D} (φ : lΔ.obj (la.obj X) ⟶ lΔ.obj Y)
    {ψ : lΔ.obj (la.obj X') ⟶ lΔ.obj Y} (hψ : ψ = lΔ.map (la.map g) ≫ φ) :
    (adjA.unit.app X' ≫ ra.map (adjΔ.unit.app (la.obj X')) ≫ ra.map (rΔ.map ψ) : X' ⟶ _) ≫
        ra.map (κ.app Y) =
      g ≫ adjA.homEquiv X _ (adjΔ.unit.app (la.obj X) ≫ rΔ.map φ ≫ κ.app Y) := by
  subst hψ
  have n₁ := adjA.unit.naturality g
  have n₂ := adjΔ.unit.naturality (la.map g)
  dsimp at n₁ n₂
  simp only [Adjunction.homEquiv_unit, Functor.map_comp, Category.assoc, reassoc_of% n₁]
  rw [← ra.map_comp_assoc, ← n₂]
  simp

end Kernel


/-- Let `C` commute with pullbacks `j^*, a^*, Δ^*, b^*` and with direct images `a_*, Δ_*`
compatibly with the units of `a^* ⊣ a_*` and `Δ^* ⊣ Δ_*`, and carry an isomorphism
`Δ^* a^* j^* ≅ Δ^* b^*` to another one. Then `C` carries the diagonal unit
`j^* V ⟶ a_* a^* j^* V ⟶ a_* Δ_* Δ^* a^* j^* V ≅ a_* Δ_* Δ^* b^* V` to the corresponding one. -/
theorem Adjunction.map_diagonalUnit_comp
    (adjA : la ⊣ ra) (adjΔ : lΔ ⊣ rΔ) (adjPa : pa ⊣ qa) (adjPΔ : pΔ ⊣ qΔ)
    {φj : lj ⋙ CX ≅ CZ ⋙ pj} {φa : la ⋙ CW ≅ CX ⋙ pa} {φΔ : lΔ ⋙ CX ≅ CW ⋙ pΔ}
    {φb : lb ⋙ CW ≅ CZ ⋙ pb} (ψa : ra ⋙ CX ⟶ CW ⋙ qa) (ψΔ : rΔ ⋙ CW ⟶ CX ⋙ qΔ)
    (hua : ∀ K, CX.map (adjA.unit.app K) ≫ ψa.app (la.obj K) =
      adjPa.unit.app (CX.obj K) ≫ qa.map (φa.inv.app K))
    (huΔ : ∀ K, CW.map (adjΔ.unit.app K) ≫ ψΔ.app (lΔ.obj K) =
      adjPΔ.unit.app (CW.obj K) ≫ qΔ.map (φΔ.inv.app K))
    (ιE : lj ⋙ la ⋙ lΔ ≅ lb ⋙ lΔ) (ιP : pj ⋙ pa ⋙ pΔ ≅ pb ⋙ pΔ)
    (hι : ∀ V, CX.map (ιE.hom.app V) ≫ φΔ.hom.app (lb.obj V) ≫ pΔ.map (φb.hom.app V) =
      φΔ.hom.app (la.obj (lj.obj V)) ≫ pΔ.map (φa.hom.app (lj.obj V)) ≫
        pΔ.map (pa.map (φj.hom.app V)) ≫ ιP.hom.app (CZ.obj V))
    (V : Cz) :
    CX.map (adjA.unit.app (lj.obj V) ≫ ra.map (adjΔ.unit.app (la.obj (lj.obj V))) ≫
        ra.map (rΔ.map (ιE.hom.app V))) ≫
      ψa.app (rΔ.obj (lΔ.obj (lb.obj V))) ≫ qa.map (ψΔ.app (lΔ.obj (lb.obj V))) ≫
      qa.map (qΔ.map (φΔ.hom.app (lb.obj V) ≫ pΔ.map (φb.hom.app V))) =
    φj.hom.app V ≫ adjPa.unit.app (pj.obj (CZ.obj V)) ≫
      qa.map (adjPΔ.unit.app (pa.obj (pj.obj (CZ.obj V)))) ≫
      qa.map (qΔ.map (ιP.hom.app (CZ.obj V))) := by
  have na := ψa.naturality (adjΔ.unit.app (la.obj (lj.obj V)) ≫ rΔ.map (ιE.hom.app V))
  have nΔ := ψΔ.naturality (ιE.hom.app V)
  have hι' : φΔ.inv.app (la.obj (lj.obj V)) ≫ CX.map (ιE.hom.app V) ≫ φΔ.hom.app (lb.obj V) ≫
      pΔ.map (φb.hom.app V) = pΔ.map (φa.hom.app (lj.obj V)) ≫
        pΔ.map (pa.map (φj.hom.app V)) ≫ ιP.hom.app (CZ.obj V) := by
    rw [hι, Iso.inv_hom_id_app_assoc]
  have uΔ := adjPΔ.unit.naturality (φa.inv.app (lj.obj V))
  have uΔ' := adjPΔ.unit.naturality (pa.map (φj.hom.app V))
  have ua := adjPa.unit.naturality (φj.hom.app V)
  dsimp at na nΔ uΔ uΔ' ua
  simp only [Functor.map_comp, Category.assoc] at na ⊢
  rw [reassoc_of% na, reassoc_of% (hua (lj.obj V)), reassoc_of% ua]
  congr 1
  simp only [← Functor.map_comp]
  congr 1
  rw [reassoc_of% nΔ, reassoc_of% (huΔ (la.obj (lj.obj V))), reassoc_of% uΔ, reassoc_of% uΔ']
  simp only [← Functor.map_comp]
  rw [hι', ← Functor.map_comp_assoc, Iso.inv_hom_id_app]
  simp


end CategoryTheory


namespace AlgebraicGeometry.ProEtale

open Scheme

variable (A : Type u) [CommRing A] [Finite A] {X W Z : Scheme.{u}} (Δ : X ⟶ W) (a : W ⟶ X)
  (j : X ⟶ Z) (b : W ⟶ Z) (h : (Δ ≫ a) ≫ j = Δ ≫ b)

set_option hygiene false in
/-- The étale coefficient category of finite `A`-modules. -/
local notation "𝐌" => ModuleCat.{u + 1} (ULift.{u + 1, u} A)

/-- The étale isomorphism `Δ^* a^* j^* ≅ Δ^* b^*` of derived pullbacks with finite coefficients,
from `(Δ ≫ a) ≫ j = Δ ≫ b`. -/
def etaleDiagonalPullbackIso :
    L(Etale.upperStar 𝐌 j) ⋙ L(Etale.upperStar 𝐌 a) ⋙ L(Etale.upperStar 𝐌 Δ) ≅
      L(Etale.upperStar 𝐌 b) ⋙ L(Etale.upperStar 𝐌 Δ) :=
  Functor.isoWhiskerLeft _ (Etale.leftDerivedUpperStarComp 𝐌 Δ a).symm ≪≫
    (Etale.leftDerivedUpperStarComp 𝐌 (Δ ≫ a) j).symm ≪≫
    eqToIso (congrArg (fun k ↦ L(Etale.upperStar 𝐌 k)) h) ≪≫
    Etale.leftDerivedUpperStarComp 𝐌 Δ b

/-- The pro-étale constant-ring isomorphism `Δ^* a^* j^* ≅ Δ^* b^*` of derived pullbacks, from
`(Δ ≫ a) ≫ j = Δ ≫ b`. -/
def proEtaleConstantRingDiagonalPullbackIso :
    proEtaleConstantRingDerivedPullback A j ⋙ proEtaleConstantRingDerivedPullback A a ⋙
        proEtaleConstantRingDerivedPullback A Δ ≅
      proEtaleConstantRingDerivedPullback A b ⋙ proEtaleConstantRingDerivedPullback A Δ :=
  Functor.isoWhiskerLeft _ (proEtaleConstantRingPullbackComposition Δ a A) ≪≫
    proEtaleConstantRingPullbackComposition (Δ ≫ a) j A ≪≫
    eqToIso (congrArg (fun k ↦ proEtaleConstantRingDerivedPullback A k) h) ≪≫
    (proEtaleConstantRingPullbackComposition Δ b A).symm

/-- The commutations of the comparison `C` with derived pullbacks are compatible with the
transport of derived pullbacks along equal morphisms. -/
@[reassoc]
theorem finiteCoefficientIntrinsicDerivedComparisonPullbackIso_hom_app_eqToIso {Y : Scheme.{u}}
    {g g' : Z ⟶ Y} (hg : g = g')
    (K : FiniteCoefficientEtaleDerivedCategory Y (ULift.{u + 1, u} A)) :
    (finiteCoefficientIntrinsicDerivedComparisonPullbackIso A g).hom.app K ≫
        (eqToIso (congrArg (fun k ↦ proEtaleConstantRingDerivedPullback A k) hg)).hom.app
          ((finiteCoefficientIntrinsicDerivedComparison Y A).obj K) =
      (finiteCoefficientIntrinsicDerivedComparison Z A).map
          ((eqToIso (congrArg (fun k ↦ L(Etale.upperStar 𝐌 k)) hg)).hom.app K) ≫
        (finiteCoefficientIntrinsicDerivedComparisonPullbackIso A g').hom.app K := by
  subst hg
  simp

/-- The comparison `C` from étale to pro-étale constant coefficients carries the étale
isomorphism `Δ^* a^* j^* ≅ Δ^* b^*` to the pro-étale one, through the commutations of `C` with
derived pullbacks. -/
theorem map_etaleDiagonalPullbackIso_hom_app
    (V : FiniteCoefficientEtaleDerivedCategory Z (ULift.{u + 1, u} A)) :
    (finiteCoefficientIntrinsicDerivedComparison X A).map
        ((etaleDiagonalPullbackIso A Δ a j b h).hom.app V) ≫
      (finiteCoefficientIntrinsicDerivedComparisonPullbackIso A Δ).hom.app
        ((L(Etale.upperStar 𝐌 b)).obj V) ≫
      (proEtaleConstantRingDerivedPullback A Δ).map
        ((finiteCoefficientIntrinsicDerivedComparisonPullbackIso A b).hom.app V) =
    (finiteCoefficientIntrinsicDerivedComparisonPullbackIso A Δ).hom.app
        ((L(Etale.upperStar 𝐌 a)).obj ((L(Etale.upperStar 𝐌 j)).obj V)) ≫
      (proEtaleConstantRingDerivedPullback A Δ).map
        ((finiteCoefficientIntrinsicDerivedComparisonPullbackIso A a).hom.app
          ((L(Etale.upperStar 𝐌 j)).obj V)) ≫
      (proEtaleConstantRingDerivedPullback A Δ).map
        ((proEtaleConstantRingDerivedPullback A a).map
          ((finiteCoefficientIntrinsicDerivedComparisonPullbackIso A j).hom.app V)) ≫
      (proEtaleConstantRingDiagonalPullbackIso A Δ a j b h).hom.app
        ((finiteCoefficientIntrinsicDerivedComparison Z A).obj V) := by
  have ht := fun V ↦ finiteCoefficientIntrinsicDerivedComparisonPullbackIso_hom_app_eqToIso A h V
  have key := CompCoherence.map_diagonalIso_hom_app
    (eqToIso (congrArg (fun k ↦ L(Etale.upperStar 𝐌 k)) h))
    (eqToIso (congrArg (fun k ↦ proEtaleConstantRingDerivedPullback A k) h))
    (finiteCoefficientIntrinsicDerivedComparisonPullbackIso_compCoherence A Δ a)
    (finiteCoefficientIntrinsicDerivedComparisonPullbackIso_compCoherence A (Δ ≫ a) j)
    (finiteCoefficientIntrinsicDerivedComparisonPullbackIso_compCoherence A Δ b)
    (fun V ↦ by transport_exact ht V) V
  transport_exact key

/-- The comparison `C` from étale to pro-étale constant coefficients carries the étale diagonal
unit `j^* V ⟶ a_* a^* j^* V ⟶ a_* Δ_* Δ^* a^* j^* V ≅ a_* Δ_* Δ^* b^* V` to the pro-étale
constant-ring one, through the commutations of `C` with derived pullbacks and direct images. -/
theorem map_etaleDiagonalUnit_comp_pushforward
    (V : FiniteCoefficientEtaleDerivedCategory Z (ULift.{u + 1, u} A)) :
    (finiteCoefficientIntrinsicDerivedComparison X A).map
        ((Etale.derivedUpperStarLowerStarAdjunction 𝐌 a).unit.app
            ((L(Etale.upperStar 𝐌 j)).obj V) ≫
          (Etale.lowerStar 𝐌 a).rightDerivedFunctor.map
            ((Etale.derivedUpperStarLowerStarAdjunction 𝐌 Δ).unit.app
              ((L(Etale.upperStar 𝐌 a)).obj ((L(Etale.upperStar 𝐌 j)).obj V))) ≫
          (Etale.lowerStar 𝐌 a).rightDerivedFunctor.map
            ((Etale.lowerStar 𝐌 Δ).rightDerivedFunctor.map
              ((etaleDiagonalPullbackIso A Δ a j b h).hom.app V))) ≫
      (finiteCoefficientIntrinsicDerivedComparisonPushforward A a).app
        ((Etale.lowerStar 𝐌 Δ).rightDerivedFunctor.obj
          ((L(Etale.upperStar 𝐌 Δ)).obj ((L(Etale.upperStar 𝐌 b)).obj V))) ≫
      (proEtaleConstantRingPushforward A a).rightDerivedFunctor.map
        ((finiteCoefficientIntrinsicDerivedComparisonPushforward A Δ).app
          ((L(Etale.upperStar 𝐌 Δ)).obj ((L(Etale.upperStar 𝐌 b)).obj V))) ≫
      (proEtaleConstantRingPushforward A a).rightDerivedFunctor.map
        ((proEtaleConstantRingPushforward A Δ).rightDerivedFunctor.map
          ((finiteCoefficientIntrinsicDerivedComparisonPullbackIso A Δ).hom.app
              ((L(Etale.upperStar 𝐌 b)).obj V) ≫
            (proEtaleConstantRingDerivedPullback A Δ).map
              ((finiteCoefficientIntrinsicDerivedComparisonPullbackIso A b).hom.app V))) =
    (finiteCoefficientIntrinsicDerivedComparisonPullbackIso A j).hom.app V ≫
      (proEtaleConstantRingAdjunction A a).mapDerivedCategoryRightDerivedAdjunction.unit.app
        ((proEtaleConstantRingDerivedPullback A j).obj
          ((finiteCoefficientIntrinsicDerivedComparison Z A).obj V)) ≫
      (proEtaleConstantRingPushforward A a).rightDerivedFunctor.map
        ((proEtaleConstantRingAdjunction A Δ).mapDerivedCategoryRightDerivedAdjunction.unit.app
          ((proEtaleConstantRingDerivedPullback A a).obj
            ((proEtaleConstantRingDerivedPullback A j).obj
              ((finiteCoefficientIntrinsicDerivedComparison Z A).obj V)))) ≫
      (proEtaleConstantRingPushforward A a).rightDerivedFunctor.map
        ((proEtaleConstantRingPushforward A Δ).rightDerivedFunctor.map
          ((proEtaleConstantRingDiagonalPullbackIso A Δ a j b h).hom.app
            ((finiteCoefficientIntrinsicDerivedComparison Z A).obj V))) := by
  have hι := map_etaleDiagonalPullbackIso_hom_app A Δ a j b h
  have hua := unit_comp_finiteCoefficientIntrinsicDerivedComparisonPushforward_app A a
  have huΔ := unit_comp_finiteCoefficientIntrinsicDerivedComparisonPushforward_app A Δ
  have key := Adjunction.map_diagonalUnit_comp
    (φj := finiteCoefficientIntrinsicDerivedComparisonPullbackIso A j)
    (φa := finiteCoefficientIntrinsicDerivedComparisonPullbackIso A a)
    (φΔ := finiteCoefficientIntrinsicDerivedComparisonPullbackIso A Δ)
    (φb := finiteCoefficientIntrinsicDerivedComparisonPullbackIso A b)
    (Etale.derivedUpperStarLowerStarAdjunction 𝐌 a) (Etale.derivedUpperStarLowerStarAdjunction 𝐌 Δ)
    (proEtaleConstantRingAdjunction A a).mapDerivedCategoryRightDerivedAdjunction
    (proEtaleConstantRingAdjunction A Δ).mapDerivedCategoryRightDerivedAdjunction
    (finiteCoefficientIntrinsicDerivedComparisonPushforward A a)
    (finiteCoefficientIntrinsicDerivedComparisonPushforward A Δ)
    (fun K ↦ by transport_exact hua K) (fun K ↦ by transport_exact huΔ K)
    (etaleDiagonalPullbackIso A Δ a j b h) (proEtaleConstantRingDiagonalPullbackIso A Δ a j b h)
    (fun V ↦ by transport_exact hι V) V
  transport_exact key

omit [Finite A] in
/-- The composition isomorphisms of étale derived pullbacks for two representatives of the same
composite differ by the transport along their equality. -/
theorem _root_.AlgebraicGeometry.Etale.leftDerivedUpperStarComp_hom_app_congr {T S R : Scheme.{u}}
    (g₁ : T ⟶ S) (g₂ : S ⟶ R) {g₁₂ g₁₂' : T ⟶ R} (e : g₁₂ = g₁₂') (hg : g₁₂ = g₁ ≫ g₂)
    (hg' : g₁₂' = g₁ ≫ g₂) (M : FiniteCoefficientEtaleDerivedCategory R (ULift.{u + 1, u} A)) :
    (Etale.leftDerivedUpperStarComp 𝐌 g₁ g₂ g₁₂ hg).hom.app M =
      (eqToHom (congrArg (fun k ↦ L(Etale.upperStar 𝐌 k)) e)).app M ≫
        (Etale.leftDerivedUpperStarComp 𝐌 g₁ g₂ g₁₂' hg').hom.app M := by
  subst e
  simp

omit [Finite A] in
/-- For `j = 𝟙`, the étale isomorphism `Δ^* a^* j^* ≅ Δ^* b^*` is the identification `𝟙^* ≅ 𝟭`
followed by the isomorphism `Δ^* a^* ≅ Δ^* b^*` of `Δ ≫ a = Δ ≫ b`. -/
theorem etaleDiagonalPullbackIso_id_hom_app (b : W ⟶ X) (h : (Δ ≫ a) ≫ 𝟙 X = Δ ≫ b)
    (h' : Δ ≫ a = Δ ≫ b) (M : FiniteCoefficientEtaleDerivedCategory X (ULift.{u + 1, u} A)) :
    (etaleDiagonalPullbackIso A Δ a (𝟙 X) b h).hom.app M =
      (L(Etale.upperStar 𝐌 Δ)).map ((L(Etale.upperStar 𝐌 a)).map
          ((Etale.leftDerivedUpperStarId 𝐌 X).hom.app M)) ≫
        (Etale.leftDerivedUpperStarSectionSquareIso 𝐌 a b Δ h').hom.app M := by
  have hid := Etale.leftDerivedUpperStarComp_id_right_hom_app 𝐌 (Δ ≫ a)
  have h₁ := Etale.leftDerivedUpperStarComp_hom_app_congr A (Δ ≫ a) (𝟙 X)
    (Category.comp_id (Δ ≫ a)) rfl (Category.comp_id (Δ ≫ a)).symm
  have h₂ := Etale.leftDerivedUpperStarComp_hom_app_congr A Δ b h' h' rfl
  have key := Iso.diagonalIso_id_hom_app (Etale.leftDerivedUpperStarId 𝐌 X)
    (Etale.leftDerivedUpperStarComp 𝐌 Δ a) (Etale.leftDerivedUpperStarComp 𝐌 (Δ ≫ a) (𝟙 X))
    (Etale.leftDerivedUpperStarComp 𝐌 Δ b) (Etale.leftDerivedUpperStarComp 𝐌 Δ b (Δ ≫ a) h')
    (congrArg (fun k ↦ L(Etale.upperStar 𝐌 k)) (Category.comp_id (Δ ≫ a)))
    (congrArg (fun k ↦ L(Etale.upperStar 𝐌 k)) h)
    (congrArg (fun k ↦ L(Etale.upperStar 𝐌 k)) h')
    (Etale.leftDerivedUpperStarComp 𝐌 (Δ ≫ a) (𝟙 X) (Δ ≫ a) (Category.comp_id (Δ ≫ a)).symm)
    (fun M ↦ by transport_exact hid M) (fun M ↦ by transport_exact h₁ M)
    (fun M ↦ by transport_exact h₂ M) M
  transport_exact key

omit [Finite A] in
/-- For `j = 𝟙`, the étale diagonal unit `𝟙^* M ⟶ a_* a^* 𝟙^* M ⟶ a_* Δ_* Δ^* a^* 𝟙^* M ≅
a_* Δ_* Δ^* b^* M`, followed by a kernel `κ : Δ_* Δ^* ⟶ G`, is `𝟙^* M ≅ M` followed by the
adjoint transpose of `M ⟶ Δ_* Δ^* a^* M ≅ Δ_* Δ^* b^* M ⟶ G (b^* M)` (the kernel unit of
`κ`). -/
theorem etaleDiagonalUnit_id_comp_kernel (b : W ⟶ X) (h : (Δ ≫ a) ≫ 𝟙 X = Δ ≫ b)
    (h' : Δ ≫ a = Δ ≫ b)
    {G : FiniteCoefficientEtaleDerivedCategory W (ULift.{u + 1, u} A) ⥤
      FiniteCoefficientEtaleDerivedCategory W (ULift.{u + 1, u} A)}
    (κ : L(Etale.upperStar 𝐌 Δ) ⋙ (Etale.lowerStar 𝐌 Δ).rightDerivedFunctor ⟶ G)
    (M : FiniteCoefficientEtaleDerivedCategory X (ULift.{u + 1, u} A)) :
    ((Etale.derivedUpperStarLowerStarAdjunction 𝐌 a).unit.app ((L(Etale.upperStar 𝐌 (𝟙 X))).obj M) ≫
      (Etale.lowerStar 𝐌 a).rightDerivedFunctor.map
        ((Etale.derivedUpperStarLowerStarAdjunction 𝐌 Δ).unit.app
          ((L(Etale.upperStar 𝐌 a)).obj ((L(Etale.upperStar 𝐌 (𝟙 X))).obj M))) ≫
      (Etale.lowerStar 𝐌 a).rightDerivedFunctor.map
        ((Etale.lowerStar 𝐌 Δ).rightDerivedFunctor.map
          ((etaleDiagonalPullbackIso A Δ a (𝟙 X) b h).hom.app M)) :
        (L(Etale.upperStar 𝐌 (𝟙 X))).obj M ⟶ _) ≫
      (Etale.lowerStar 𝐌 a).rightDerivedFunctor.map (κ.app ((L(Etale.upperStar 𝐌 b)).obj M)) =
    (Etale.leftDerivedUpperStarId 𝐌 X).hom.app M ≫
      (Etale.derivedUpperStarLowerStarAdjunction 𝐌 a).homEquiv _ _
        ((Etale.derivedUpperStarLowerStarAdjunction 𝐌 Δ).unit.app
            ((L(Etale.upperStar 𝐌 a)).obj M) ≫
          (Etale.lowerStar 𝐌 Δ).rightDerivedFunctor.map
            ((Etale.leftDerivedUpperStarSectionSquareIso 𝐌 a b Δ h').hom.app M) ≫
          κ.app ((L(Etale.upperStar 𝐌 b)).obj M)) := by
  have hι := etaleDiagonalPullbackIso_id_hom_app A Δ a b h h' M
  have key := Adjunction.unit_comp_map_unit_comp_kernel
    (Etale.derivedUpperStarLowerStarAdjunction 𝐌 a) (Etale.derivedUpperStarLowerStarAdjunction 𝐌 Δ)
    κ ((Etale.leftDerivedUpperStarId 𝐌 X).hom.app M)
    ((Etale.leftDerivedUpperStarSectionSquareIso 𝐌 a b Δ h').hom.app M)
    (ψ := (etaleDiagonalPullbackIso A Δ a (𝟙 X) b h).hom.app M) (by transport_exact hι)
  transport_exact key

end AlgebraicGeometry.ProEtale
