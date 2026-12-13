/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityTowerClassKernel
public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityTowerClassTransport
public import WeilConjectures.AlgebraicGeometry.DiagonalTrace.DiagonalTraceGeometricModelExistence
public import WeilConjectures.SixFunctors.ProjectiveLinePresentations

/-!
# The tower class of the diagonal of the projective line

Let `P = ℙ¹_S` over a separated scheme `S` of finite type over a field in which `ℓ` is invertible,
and `W = P ×_S P` with projection `a : W ⟶ P` and diagonal `Δ : P ⟶ W`. This file collects the
tower data on `W` from which the diagonal kernel of `P` on towers is built
(`AlgebraicGeometry.ProEtale.SpTowerCalculus.towerClassKernel`): normalized Chern data and a
twisting on `W`, pullbacks of the Tate lines and of the twistings along `a`, and a class
`δ : Δ_* O ⟶ L_W[2]` whose composite with the unit `O_W ⟶ Δ_* O` is the first Chern class of
`𝒪(Δ)`, transported from the model `ProjectiveLine S ×_S ProjectiveLine S`.

## Main definitions

* `AlgebraicGeometry.ProEtale.SpTowerCalculus.projectiveLineFibreSquareIso`: the isomorphism
  `W ≅ ProjectiveLine S ×_S ProjectiveLine S` induced by a presentation of `P`.

## Main statements

* `AlgebraicGeometry.ProEtale.SpTowerCalculus.exists_towerClassData_projectiveLine`
-/

@[expose] public noncomputable section

set_option autoImplicit false

-- Reuse the inherited coefficient-universe sheafification, as `pullIdIso` does.
attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.ProEtale.SpTowerCalculus

open Scheme SpTowerClasses

variable (S : Scheme.{u})

set_option hygiene false in
/-- The projective line `P = ℙ¹_S`. -/
local notation "𝐏" => ℙ(Option (ULift.{u} (Fin 1)); S)

set_option hygiene false in
/-- The compactification `(𝟙, ℙ¹_S ⟶ S)` of the projective line. -/
local notation "𝐜" => projectiveLineCompactification S

set_option hygiene false in
/-- The fibre product `W = P ×_S P` of the projective line. -/
local notation "𝐖" => pullback (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)

/-- The isomorphism `W = P ×_S P ≅ ProjectiveLine S ×_S ProjectiveLine S` induced by an
isomorphism `ψ : P ≅ ProjectiveLine S` over `S`. -/
def projectiveLineFibreSquareIso (ψ : 𝐏 ≅ ProjectiveLine S)
    (hψ : ψ.hom ≫ (ProjectiveLine S ↘ S) = 𝐏 ↘ S) : 𝐖 ≅ diagonalSurface S :=
  asIso (pullback.map _ _ _ _ ψ.hom ψ.hom (𝟙 S) (by simp [hψ]) (by simp [hψ]))

/-- The isomorphism `projectiveLineFibreSquareIso` carries the diagonal of `P` to the diagonal of
`ProjectiveLine S`. -/
theorem selfGraph_comp_projectiveLineFibreSquareIso_hom (ψ : 𝐏 ≅ ProjectiveLine S)
    (hψ : ψ.hom ≫ (ProjectiveLine S ↘ S) = 𝐏 ↘ S) :
    (𝐜).selfGraph ≫ (projectiveLineFibreSquareIso S ψ hψ).hom = ψ.hom ≫ diagonalImmersion S := by
  apply pullback.hom_ext <;> simp [projectiveLineFibreSquareIso, Compactification.selfGraph]

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]

attribute [local instance] diagonalLine_invertible in
/-- **The tower data of the diagonal of the projective line.** Let `c` be normalized Chern data
with a twisting `t` on `P = ℙ¹_S`. There are normalized Chern data `cW` with a twisting `tW` on
`W = P ×_S P`, pullbacks `p` and `v` of the Tate lines and of the twistings along `a : W ⟶ P`, a
presentation `ψ : P ≅ ProjectiveLine S`, identifications of the inverse images of the coefficient
units, and a class `δ : Δ_* O ⟶ L_W[2]` whose composite with the unit `O_W ⟶ Δ_* O` is the first
Chern class of the pullback of `𝒪(Δ)`. -/
theorem exists_towerClassData_projectiveLine (k : Type u) [Field k] [NeZero (l : k)]
    (b : SpTowerShriek.Base l E) (o : SpTowerShriek.Operations l E b)
    [S.Over (Spec (.of k))] [LocallyOfFiniteType (S ↘ Spec (.of k))]
    [QuasiCompact (S ↘ Spec (.of k))]
    (hP : IsUnit (l : Γ(𝐏, ⊤))) (c : Chern l E 𝐏) (hc : c.Normalized l E)
    (t : Twisting l E c) :
    ∃ (cW : Chern l E 𝐖) (_ : cW.Normalized l E) (_ : FiniteChernNormalization l E cW)
      (tW : Twisting l E cW)
      (p : LinePullback l E (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))
        (o.geometry (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))) c cW)
      (_ : PositivePullback l E (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))
        (o.geometry (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))) t tW p)
      (ψ : 𝐏 ≅ ProjectiveLine S) (hψ : ψ.hom ≫ (ProjectiveLine S ↘ S) = 𝐏 ↘ S)
      (θΦ : CoefficientPullback l E b (projectiveLineFibreSquareIso S ψ hψ).hom
        (o.geometry (projectiveLineFibreSquareIso S ψ hψ).hom))
      (θψ : CoefficientPullback l E b ψ.hom (o.geometry ψ.hom))
      (θ : CoefficientPullback l E b (diagonalImmersion S) (o.geometry (diagonalImmersion S)))
      (δ : (SpTowerShriek.push l E b (o.geometry (𝐜).selfGraph)).obj (unit 𝐏 (Arings l E 𝐏)) ⟶
        (line l E cW)⟦(2 : ℤ)⟧),
      (SpTowerShriek.adjunction l E b (o.geometry (𝐜).selfGraph)).homEquiv _ _
          (transportUnitIso l E b o (projectiveLineFibreSquareIso S ψ hψ) ψ (𝐜).selfGraph
            (diagonalImmersion S) (selfGraph_comp_projectiveLineFibreSquareIso_hom S ψ hψ)
            (θΦ.derivedIso l E) (θψ.derivedIso l E) (θ.derivedIso l E)).hom ≫ δ =
        firstChern l E cW (Scheme.Pic.ofIsInvertible
          ((Scheme.Modules.pullback (projectiveLineFibreSquareIso S ψ hψ).hom).obj
            (diagonalLine S))) := by
  have : IsNoetherian S := isNoetherian_of_locallyOfFiniteType (S ↘ Spec (.of k))
  have : IsNoetherian 𝐏 := isNoetherian_of_locallyOfFiniteType (𝐏 ↘ S)
  have : IsNoetherian 𝐖 :=
    isNoetherian_of_locallyOfFiniteType (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))
  have : IsNoetherian (ProjectiveLine S) :=
    isNoetherian_of_locallyOfFiniteType (ProjectiveLine S ↘ S)
  have : IsNoetherian (diagonalSurface S) :=
    isNoetherian_of_locallyOfFiniteType (pullback.snd (ProjectiveLine S ↘ S)
      (ProjectiveLine S ↘ S))
  have hW : IsUnit (l : Γ(𝐖, ⊤)) := by
    simpa only [map_natCast] using
      hP.map (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)).appTop.hom
  obtain ⟨ψ, hψ⟩ := Etale.exists_projectiveLinePresentation S
  have hD : IsUnit (l : Γ(diagonalSurface S, ⊤)) := by
    simpa only [map_natCast] using
      hW.map (projectiveLineFibreSquareIso S ψ hψ).inv.appTop.hom
  obtain ⟨cW, hcW, hfW, ⟨tW⟩⟩ := exists_chern_twisting l E 𝐖 hW
  obtain ⟨qa⟩ := nonempty_coefficientPullback l E
    (o.geometry (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)))
  obtain ⟨ka⟩ := nonempty_tensorPullback l E (o.geometry (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)))
  obtain ⟨p⟩ := linePullback_nonempty l E _ _ qa ka hP c cW hc hcW
  obtain ⟨v⟩ := DiagonalTrace.positivePullback_nonempty l E _ ka t tW p
  obtain ⟨θΦ⟩ := nonempty_coefficientPullback l E
    (o.geometry (projectiveLineFibreSquareIso S ψ hψ).hom)
  obtain ⟨θψ⟩ := nonempty_coefficientPullback l E (o.geometry ψ.hom)
  obtain ⟨θ, δ, hδ⟩ := exists_transportClass_firstChern l E b o
    (projectiveLineFibreSquareIso S ψ hψ) ψ (𝐜).selfGraph
    (selfGraph_comp_projectiveLineFibreSquareIso_hom S ψ hψ) hW hD cW hcW θΦ θψ
  exact ⟨cW, hcW, hfW, tW, p, v, ψ, hψ, θΦ, θψ, θ, δ, hδ⟩

end AlgebraicGeometry.ProEtale.SpTowerCalculus
