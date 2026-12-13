/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.SpTowerCalculus.CoefficientTowerIdentity
public import WeilConjectures.AlgebraicGeometry.SpTowerClasses.Class.TowerClassDiagonalSourceIso
public import WeilConjectures.AlgebraicGeometry.SmoothPurity.TowerChernPullback
public import WeilConjectures.CategoryTheory.Adjunction.HomEquivComparison
public import WeilConjectures.AlgebraicGeometry.SpTowerClasses.Class.TowerClassTwistingExistence
public import WeilConjectures.AlgebraicGeometry.SpTowerClasses.Class.TowerClassLinePullbackExistence

/-!
# Transport of tower classes of closed immersions along isomorphisms

Let `Δ : P ⟶ W` and `Δ' : P' ⟶ W'` be morphisms and `Φ : W ≅ W'`, `ψ : P ≅ P'` isomorphisms with
`Δ ≫ Φ = ψ ≫ Δ'`. A class `δ' : Δ'_* O ⟶ K'` on towers on `W'` transports to a class
`Δ_* O ⟶ Φ^* K'` on `W`: the inverse of the base change map `Φ^* Δ'_* ⟶ Δ_* ψ^*`, which is
invertible since `Φ^*` and `ψ^*` are equivalences, followed by `Φ^* δ'`. Its composite with the
unit `O ⟶ Δ_* O` is the pullback along `Φ` of the composite of `δ'` with the unit
`O ⟶ Δ'_* O` (`SpTowerCalculus.homEquiv_comp_transportClass`).

Applied to the tower diagonal class of `P ×_S P` for `P = ProjectiveLine S`
(`AlgebraicGeometry.ProEtale.SpTowerClasses.Diagonal`), whose composite with the unit is the
first Chern class of `𝒪(Δ)`, this gives a tower class of the diagonal on every scheme isomorphic
to `P ×_S P` compatibly with the diagonals, whose composite with the unit is the first Chern class
of the pullback of `𝒪(Δ)` (`SpTowerCalculus.exists_transportClass_firstChern`).

## Main definitions

* `AlgebraicGeometry.ProEtale.SpTowerCalculus.transportClass`: the transported class.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.transportUnitIso`: the transported identification
  `Δ^* O_W ≅ O_P`.

## Main statements

* `AlgebraicGeometry.ProEtale.SpTowerCalculus.homEquiv_comp_transportClass`
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.exists_transportClass_firstChern`
-/

@[expose] public noncomputable section

set_option autoImplicit false

-- Reuse the inherited coefficient-universe sheafification, as `pullIdIso` does.
attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.ProEtale.SpTowerCalculus

open Scheme SpTowerClasses

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]
  (b : SpTowerShriek.Base l E) (o : SpTowerShriek.Operations l E b)
  {W W' P P' : Scheme.{u}} (Φ : W ≅ W') (ψ : P ≅ P') (Δ : P ⟶ W) (Δ' : P' ⟶ W')
  (h : Δ ≫ Φ.hom = ψ.hom ≫ Δ')

/-- The comparison `Φ^* ⋙ Δ^* ≅ Δ'^* ⋙ ψ^*` of inverse images along the square
`Δ ≫ Φ = ψ ≫ Δ'`. -/
abbrev transportSquare :
    SpTowerShriek.pull l E b (o.geometry Φ.hom) ⋙ SpTowerShriek.pull l E b (o.geometry Δ) ≅
      SpTowerShriek.pull l E b (o.geometry Δ') ⋙ SpTowerShriek.pull l E b (o.geometry ψ.hom) :=
  SpTowerShriek.square l E b o ψ.hom Δ Δ' Φ.hom h.symm

/-- The base change map `Φ^* Δ'_* ⟶ Δ_* ψ^*`, the mate of `transportSquare`. -/
abbrev transportBaseChange :
    SpTowerShriek.push l E b (o.geometry Δ') ⋙ SpTowerShriek.pull l E b (o.geometry Φ.hom) ⟶
      SpTowerShriek.pull l E b (o.geometry ψ.hom) ⋙ SpTowerShriek.push l E b (o.geometry Δ) :=
  mateEquiv (SpTowerShriek.adjunction l E b (o.geometry Δ'))
    (SpTowerShriek.adjunction l E b (o.geometry Δ)) (transportSquare l E b o Φ ψ Δ Δ' h).hom

instance isIso_transportBaseChange : IsIso (transportBaseChange l E b o Φ ψ Δ Δ' h) :=
  have : (SpTowerShriek.pull l E b (o.geometry Φ.hom)).IsEquivalence :=
    (pullEquivalence l E b o Φ).isEquivalence_functor
  have : (SpTowerShriek.pull l E b (o.geometry ψ.hom)).IsEquivalence :=
    (pullEquivalence l E b o ψ).isEquivalence_functor
  isIso_mateEquiv_of_isEquivalence _ _ _

/-- The transport `Δ_* O_P ⟶ Φ^* K'` of a class `δ' : Δ'_* O_{P'} ⟶ K'`, for an identification
`eψ : ψ^* O_{P'} ≅ O_P`: the inverse of the base change map followed by `Φ^* δ'`. -/
def transportClass {K' : SpTowerShriek.D l E W'}
    (eψ : (SpTowerShriek.pull l E b (o.geometry ψ.hom)).obj (unit P' (Arings l E P')) ≅
      unit P (Arings l E P))
    (δ' : (SpTowerShriek.push l E b (o.geometry Δ')).obj (unit P' (Arings l E P')) ⟶ K') :
    (SpTowerShriek.push l E b (o.geometry Δ)).obj (unit P (Arings l E P)) ⟶
      (SpTowerShriek.pull l E b (o.geometry Φ.hom)).obj K' :=
  (SpTowerShriek.push l E b (o.geometry Δ)).map eψ.inv ≫
    inv ((transportBaseChange l E b o Φ ψ Δ Δ' h).app (unit P' (Arings l E P'))) ≫
    (SpTowerShriek.pull l E b (o.geometry Φ.hom)).map δ'

/-- The transported identification `Δ^* O_W ≅ O_P`, from identifications of the inverse images of
the coefficient units along `Φ`, `Δ'` and `ψ`. -/
def transportUnitIso
    (eΦ : (SpTowerShriek.pull l E b (o.geometry Φ.hom)).obj (unit W' (Arings l E W')) ≅
      unit W (Arings l E W))
    (eψ : (SpTowerShriek.pull l E b (o.geometry ψ.hom)).obj (unit P' (Arings l E P')) ≅
      unit P (Arings l E P))
    (e' : (SpTowerShriek.pull l E b (o.geometry Δ')).obj (unit W' (Arings l E W')) ≅
      unit P' (Arings l E P')) :
    (SpTowerShriek.pull l E b (o.geometry Δ)).obj (unit W (Arings l E W)) ≅
      unit P (Arings l E P) :=
  (SpTowerShriek.pull l E b (o.geometry Δ)).mapIso eΦ.symm ≪≫
    (transportSquare l E b o Φ ψ Δ Δ' h).app (unit W' (Arings l E W')) ≪≫
    (SpTowerShriek.pull l E b (o.geometry ψ.hom)).mapIso e' ≪≫ eψ

/-- **The unit composite of a transported class.** The unit `O_W ⟶ Δ_* O_P` of the transported
identification followed by the transported class is the pullback along `Φ` of the unit
`O_{W'} ⟶ Δ'_* O_{P'}` followed by `δ'`. -/
theorem homEquiv_comp_transportClass {K' : SpTowerShriek.D l E W'}
    (eΦ : (SpTowerShriek.pull l E b (o.geometry Φ.hom)).obj (unit W' (Arings l E W')) ≅
      unit W (Arings l E W))
    (eψ : (SpTowerShriek.pull l E b (o.geometry ψ.hom)).obj (unit P' (Arings l E P')) ≅
      unit P (Arings l E P))
    (e' : (SpTowerShriek.pull l E b (o.geometry Δ')).obj (unit W' (Arings l E W')) ≅
      unit P' (Arings l E P'))
    (δ' : (SpTowerShriek.push l E b (o.geometry Δ')).obj (unit P' (Arings l E P')) ⟶ K') :
    (SpTowerShriek.adjunction l E b (o.geometry Δ)).homEquiv _ _
        (transportUnitIso l E b o Φ ψ Δ Δ' h eΦ eψ e').hom ≫
      transportClass l E b o Φ ψ Δ Δ' h eψ δ' =
    eΦ.inv ≫ (SpTowerShriek.pull l E b (o.geometry Φ.hom)).map
      ((SpTowerShriek.adjunction l E b (o.geometry Δ')).homEquiv _ _ e'.hom ≫ δ') := by
  exact homEquiv_comp_inv_mateEquiv_app_comp_map (SpTowerShriek.adjunction l E b (o.geometry Δ'))
    (SpTowerShriek.adjunction l E b (o.geometry Δ)) (transportSquare l E b o Φ ψ Δ Δ' h).hom
    eΦ eψ e' δ'

section Diagonal

attribute [local instance] diagonalLine_invertible

variable {S : Scheme.{u}} [IsNoetherian (diagonalSurface S)]
  (Φ : W ≅ diagonalSurface S) (Δ : P ⟶ W)

/-- **A tower class of the diagonal, transported from `P ×_S P`.** Let `Φ : W ≅ P ×_S P` and
`ψ : X ≅ P` be isomorphisms carrying `Δ : X ⟶ W` to the diagonal of `P = ProjectiveLine S`, and
let `cW` be normalized Chern data on `W`. For every coefficient pullback `θ` along `Δ` there is a
class `δ : Δ_* O ⟶ L_W[2]` whose composite with the unit `O_W ⟶ Δ_* O` of `θ` is the first Chern
class of the pullback of `𝒪(Δ)` along `Φ`. -/
theorem exists_transportClass_firstChern (ψ : P ≅ ProjectiveLine S)
    (h : Δ ≫ Φ.hom = ψ.hom ≫ diagonalImmersion S) (hW : IsUnit (l : Γ(W, ⊤)))
    (cW : Chern l E W) (hcW : cW.Normalized l E)
    (θ : CoefficientPullback l E b Δ (o.geometry Δ)) :
    ∃ δ : (SpTowerShriek.push l E b (o.geometry Δ)).obj (unit P (Arings l E P)) ⟶
        (line l E cW)⟦(2 : ℤ)⟧,
      unitArrow l E θ ≫ δ = firstChern l E cW (Scheme.Pic.ofIsInvertible
        ((Scheme.Modules.pullback Φ.hom).obj (diagonalLine S))) := by
  have hS : IsUnit (l : Γ(diagonalSurface S, ⊤)) := by
    simpa only [map_natCast] using hW.map Φ.inv.appTop.hom
  obtain ⟨c, hc, -, -⟩ := exists_chern_twisting l E (diagonalSurface S) hS
  obtain ⟨θ'⟩ := nonempty_coefficientPullback l E (o.geometry (diagonalImmersion S))
  obtain ⟨θΦ⟩ := nonempty_coefficientPullback l E (o.geometry Φ.hom)
  obtain ⟨θψ⟩ := nonempty_coefficientPullback l E (o.geometry ψ.hom)
  let D := Diagonal.ofCoefficientPullback c hc θ'
  obtain ⟨k⟩ := nonempty_tensorPullback l E (o.geometry Φ.hom)
  obtain ⟨p⟩ := linePullback_nonempty l E Φ.hom (o.geometry Φ.hom) θΦ k hS c cW hc hcW
  have hD : unitArrow l E θ' ≫ diagonalArrow l E c D.sourceIso =
      firstChern l E c (diagonalPic S) :=
    D.chern_normalization
  have hP := tower_firstChern_pullback l E Φ.hom hW hS b (o.geometry Φ.hom) c cW hc hcW θΦ p
    (diagonalLine S)
  let e := transportUnitIso l E b o Φ ψ Δ (diagonalImmersion S) h (θΦ.derivedIso l E)
    (θψ.derivedIso l E) (θ'.derivedIso l E)
  let δ₀ := transportClass l E b o Φ ψ Δ (diagonalImmersion S) h (θψ.derivedIso l E)
      (diagonalArrow l E c D.sourceIso) ≫
    ((SpTowerShriek.pull l E b (o.geometry Φ.hom)).commShiftIso (2 : ℤ)).hom.app (line l E c) ≫
    ((p.derivedIso l E).hom)⟦(2 : ℤ)⟧'
  have h₀ : (SpTowerShriek.adjunction l E b (o.geometry Δ)).homEquiv _ _ e.hom ≫ δ₀ =
      firstChern l E cW (Scheme.Pic.ofIsInvertible
        ((Scheme.Modules.pullback Φ.hom).obj (diagonalLine S))) := by
    rw [← Category.assoc, homEquiv_comp_transportClass,
      show (SpTowerShriek.adjunction l E b (o.geometry (diagonalImmersion S))).homEquiv _ _
        (θ'.derivedIso l E).hom = unitArrow l E θ' from Adjunction.homEquiv_unit _ _ _ _, hD,
      Category.assoc]
    exact (Iso.inv_comp_eq _).2 hP
  refine ⟨(SpTowerShriek.push l E b (o.geometry Δ)).map ((θ.derivedIso l E).inv ≫ e.hom) ≫ δ₀,
    ?_⟩
  rw [← h₀, Adjunction.homEquiv_unit, unitArrow, Category.assoc, ← Functor.map_comp_assoc,
    Iso.hom_inv_id_assoc, Category.assoc]

end Diagonal

end AlgebraicGeometry.ProEtale.SpTowerCalculus
