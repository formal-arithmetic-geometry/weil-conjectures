/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.RationalP1.Scalar.RationalP1ScalarChernLocalFactorization
public import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Coefficient.DiagonalCoefficientPullbackEndpoints
public import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Coefficient.DiagonalCoefficientExchange
public import WeilConjectures.AlgebraicGeometry.RationalP1.Tate.RationalTatePullback
import all WeilConjectures.AlgebraicGeometry.RationalP1.First.RationalP1FirstScalarTracePullSquare
import all WeilConjectures.AlgebraicGeometry.RationalP1.First.RationalP1FirstScalarTraceEndpoint
import all WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Local.DiagonalLocalChernHorizontalRealization
import WeilConjectures.AlgebraicGeometry.RationalP1.FlatCoefficientExchange
import all WeilConjectures.AlgebraicGeometry.ProjectiveSpace.Line.ProjectiveLineAutomorphismHyperplane
import all WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Finite.DiagonalFiniteScalarSquares
import WeilConjectures.Tactic.ExactByKernel

/-! # Pulling back local scalar Chern classes along the first projection

The pullback along `p₁ : ℙ¹_Y ×_Y ℙ¹_Y ⟶ ℙ¹_Y` of a realized local section class of
`q : ℙ¹_Y ⟶ Y` is the realized local section class of `p₂`, first with `ℤ_ℓ`
coefficients and then after the integral and rational scalar extensions.

## Main statements

- `zl_local_chern_pullback`: the `ℤ_ℓ` equation.
- `pull_equation_chain`: its transport through both scalar extensions.

## Implementation details

- The `ℤ_ℓ` equation is `diagonalLocalChern_horizontal_realization` for the square
  `p₂ ≫ q = p₁ ≫ q`; the second projective model pulls the relative hyperplane class back
  to `p₁^* O(1)` exactly.
- One scalar extension step is pure pasting: the flat scalar/pullback comparison
  `derivedPullIso` commutes with the coefficient-unit endpoints (`endpoint_pull_square`)
  and with the shifted line endpoints (`endpoint_pull_square_shift`), and the two composite
  unit pullbacks agree (`derivedUnit_square`).
- Endpoints are passed as hypotheses: specializing the generic statements to concrete
  endpoint terms inside a larger proof makes the kernel check very slow.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxSize 4096
universe u
open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.Functor
namespace AlgebraicGeometry.ProEtale.RationalP1
open DiagonalCoefficients CondensedRing

/-- A pullback equation `t ≫ L(g ≫ x) ≫ ℓ = G(g) ≫ v ≫ y` of local classes is transported
along scalar extensions `SP`, `SW` commuting with `L` up to `φ`, given the compatibility of
the unit and line endpoints. -/
private theorem transfer_pull_equation {CP CW CP' CW' : Type*} [Category CP] [Category CW]
    [Category CP'] [Category CW'] {L G : CP ⥤ CW} {L' G' : CP' ⥤ CW'} {SP : CP ⥤ CP'}
    {SW : CW ⥤ CW'} (φ : L ⋙ SW ⟶ SP ⋙ L')
    {B uP lP : CP} {uW lW : CW} {B' uP' lP' : CP'} {uW' lW' : CW'}
    {x : uP ⟶ lP} {y : uW ⟶ lW} {t : G.obj B ⟶ L.obj B} {g : B ⟶ uP} {v : G.obj uP ⟶ uW}
    {ℓ : L.obj lP ⟶ lW} {t' : G'.obj B' ⟶ L'.obj B'} {g' : B' ⟶ uP'}
    {v' : G'.obj uP' ⟶ uW'} {ℓ' : L'.obj lP' ⟶ lW'}
    {cUP : SP.obj uP ≅ uP'} {cUW : SW.obj uW ≅ uW'}
    {cLP : SP.obj lP ⟶ lP'} {cLW : SW.obj lW ⟶ lW'} [IsIso (G.map g ≫ v)]
    (hE : t ≫ L.map (g ≫ x) ≫ ℓ = G.map g ≫ v ≫ y)
    (hU : (t' ≫ L'.map g') ≫ L'.map cUP.inv =
      (G'.map g' ≫ v') ≫ cUW.inv ≫ SW.map (inv (G.map g ≫ v) ≫ t ≫ L.map g) ≫ φ.app uP)
    (hL : φ.app lP ≫ L'.map cLP ≫ ℓ' = SW.map ℓ ≫ cLW) :
    t' ≫ L'.map (g' ≫ cUP.inv ≫ SP.map x ≫ cLP) ≫ ℓ' =
      G'.map g' ≫ v' ≫ cUW.inv ≫ SW.map y ≫ cLW := by
  have hy : y = inv (G.map g ≫ v) ≫ (t ≫ L.map g) ≫ L.map x ≫ ℓ := by
    rw [IsIso.eq_inv_comp]
    simp only [Functor.map_comp, Category.assoc] at hE ⊢
    exact hE.symm
  have hn := φ.naturality x
  simp only [Functor.comp_map] at hn
  simp only [Category.assoc] at hU
  rw [hy]
  simp only [Functor.map_comp, Category.assoc, reassoc_of% hU, ← hL]
  rw [← reassoc_of% hn]

/-- The unit hypothesis of `transfer_pull_equation` follows from the two unit squares and
the compatibility of the unit endpoints with `φ`. -/
private theorem transfer_unit_hypothesis {CP CW CP' CW' : Type*} [Category CP]
    [Category CW] [Category CP'] [Category CW'] {L G : CP ⥤ CW} {L' G' : CP' ⥤ CW'}
    {SP : CP ⥤ CP'} {SW : CW ⥤ CW'} (φ : L ⋙ SW ⟶ SP ⋙ L')
    {B uP : CP} {uW : CW} {B' uP' : CP'} {uW' : CW'}
    {t : G.obj B ⟶ L.obj B} {g : B ⟶ uP} {v : G.obj uP ⟶ uW} {u : L.obj uP ⟶ uW}
    {t' : G'.obj B' ⟶ L'.obj B'} {g' : B' ⟶ uP'} {v' : G'.obj uP' ⟶ uW'}
    {u' : L'.obj uP' ⟶ uW'} {cUP : SP.obj uP ≅ uP'} {cUW : SW.obj uW ≅ uW'}
    [IsIso (G.map g ≫ v)] [IsIso u] [IsIso u']
    (hu : t ≫ L.map g ≫ u = G.map g ≫ v) (hu' : t' ≫ L'.map g' ≫ u' = G'.map g' ≫ v')
    (hc : φ.app uP ≫ L'.map cUP.hom ≫ u' = SW.map u ≫ cUW.hom) :
    (t' ≫ L'.map g') ≫ L'.map cUP.inv =
      (G'.map g' ≫ v') ≫ cUW.inv ≫ SW.map (inv (G.map g ≫ v) ≫ t ≫ L.map g) ≫ φ.app uP := by
  have hα : inv (G.map g ≫ v) ≫ t ≫ L.map g = inv u := by
    rw [IsIso.inv_comp_eq, ← hu, Category.assoc, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  have hφ : φ.app uP = SW.map u ≫ cUW.hom ≫ inv u' ≫ L'.map cUP.inv := by
    rw [← reassoc_of% hc]
    simp [← Functor.map_comp]
  rw [hα, hφ, ← hu']
  simp

/-- The derived map of a pull endpoint is an isomorphism. -/
private theorem isIso_pullEndpoint_derived
    {Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}}
    [MonObj Λ] [IsCommMonObj Λ] {X S : Scheme.{u}} {f : X ⟶ S}
    {M : Modules Λ S} {N : Modules Λ X}
    {m : (upperStar Ab.{u + 1} f).obj M.X ⟶ N.X}
    (e : PullEndpoint Λ f M N m) : IsIso e.derived := by
  unfold PullEndpoint.derived
  infer_instance

/-- A pullback equation of local classes survives a flat scalar extension. -/
private theorem pull_equation_scalar
    {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}}
    [MonObj Λ] [IsCommMonObj Λ] [MonObj Λ'] [IsCommMonObj Λ']
    (a : Λ ⟶ Λ') [IsMonHom a]
    [∀ S : Scheme.{u}, PreservesFiniteLimits (Mod.extendScalars (coefficientMap a S))]
    (Y : Scheme.{u})
    (cUP : Endpoint a (Mod.regular (condensedRingObj Λ (ProjectiveLine Y)))
      (Mod.regular (condensedRingObj Λ' (ProjectiveLine Y)))
      (coefficientMap a (ProjectiveLine Y)))
    (cUW : Endpoint a (Mod.regular (condensedRingObj Λ (diagonalSurface Y)))
      (Mod.regular (condensedRingObj Λ' (diagonalSurface Y)))
      (coefficientMap a (diagonalSurface Y)))
    {MP : Modules Λ (ProjectiveLine Y)} {MW : Modules Λ (diagonalSurface Y)}
    {MP' : Modules Λ' (ProjectiveLine Y)} {MW' : Modules Λ' (diagonalSurface Y)}
    {mP : MP.X ⟶ MP'.X} {mW : MW.X ⟶ MW'.X}
    (cLP : Endpoint a MP MP' mP) (cLW : Endpoint a MW MW' mW)
    {r : (upperStar Ab.{u + 1} (firstProjection Y)).obj MP.X ⟶ MW.X}
    {r' : (upperStar Ab.{u + 1} (firstProjection Y)).obj MP'.X ⟶ MW'.X}
    (e : PullEndpoint Λ (firstProjection Y) MP MW r)
    (e' : PullEndpoint Λ' (firstProjection Y) MP' MW' r')
    (hr : (upperStar Ab.{u + 1} (firstProjection Y)).map mP ≫ r' = r ≫ mW)
    (cq : UnitPullEndpoint Λ (ProjectiveLine Y ↘ Y))
    (c₁ : UnitPullEndpoint Λ (firstProjection Y))
    (c₂ : UnitPullEndpoint Λ (secondProjection Y))
    (cq' : UnitPullEndpoint Λ' (ProjectiveLine Y ↘ Y))
    (c₁' : UnitPullEndpoint Λ' (firstProjection Y))
    (c₂' : UnitPullEndpoint Λ' (secondProjection Y))
    (x : unit Λ (ProjectiveLine Y) ⟶
      ((DerivedCategory.singleFunctor (Modules Λ (ProjectiveLine Y)) 0).obj MP) ⟦(2 : ℤ)⟧)
    (y : unit Λ (diagonalSurface Y) ⟶
      ((DerivedCategory.singleFunctor (Modules Λ (diagonalSurface Y)) 0).obj MW) ⟦(2 : ℤ)⟧)
    (h : ((CondensedRing.leftDerivedUpperStarComp Λ (secondProjection Y)
          (ProjectiveLine Y ↘ Y)).symm ≪≫
        Functor.leftDerivedFunctorNatIso _ (CondensedRing.upperStarCongr Λ
          (pullback.condition.symm : secondProjection Y ≫ (ProjectiveLine Y ↘ Y) =
            firstProjection Y ≫ (ProjectiveLine Y ↘ Y))) ≪≫
        CondensedRing.leftDerivedUpperStarComp Λ (firstProjection Y)
          (ProjectiveLine Y ↘ Y)).hom.app (unit Λ Y) ≫
        (derivedUpper Λ (firstProjection Y)).map (cq.derived ≫ x) ≫ e.shift =
      (derivedUpper Λ (secondProjection Y)).map cq.derived ≫ c₂.derived ≫ y) :
    ((CondensedRing.leftDerivedUpperStarComp Λ' (secondProjection Y)
          (ProjectiveLine Y ↘ Y)).symm ≪≫
        Functor.leftDerivedFunctorNatIso _ (CondensedRing.upperStarCongr Λ'
          (pullback.condition.symm : secondProjection Y ≫ (ProjectiveLine Y ↘ Y) =
            firstProjection Y ≫ (ProjectiveLine Y ↘ Y))) ≪≫
        CondensedRing.leftDerivedUpperStarComp Λ' (firstProjection Y)
          (ProjectiveLine Y ↘ Y)).hom.app (unit Λ' Y) ≫
        (derivedUpper Λ' (firstProjection Y)).map
          (cq'.derived ≫ extendLocalChern a _ cUP cLP x) ≫ e'.shift =
      (derivedUpper Λ' (secondProjection Y)).map cq'.derived ≫ c₂'.derived ≫
        extendLocalChern a _ cUW cLW y := by
  have := isIso_pullEndpoint_derived cq
  have := isIso_pullEndpoint_derived c₁
  have := isIso_pullEndpoint_derived c₂
  have := isIso_pullEndpoint_derived c₁'
  have hu := derivedUnit_square Λ (ProjectiveLine Y ↘ Y) (secondProjection Y)
    (firstProjection Y) (ProjectiveLine Y ↘ Y) pullback.condition.symm cq c₂ cq c₁
  have hu' := derivedUnit_square Λ' (ProjectiveLine Y ↘ Y) (secondProjection Y)
    (firstProjection Y) (ProjectiveLine Y ↘ Y) pullback.condition.symm cq' c₂' cq' c₁'
  have hc := endpoint_pull_square a (firstProjection Y) cUP cUW c₁ c₁'
    (map_coefficientMap_comp_condensedPullbackHom a (firstProjection Y))
  have hL := endpoint_pull_square_shift a (firstProjection Y) cLP cLW e e' hr
  unfold PullEndpointSquare at hL
  dsimp only at hu hu'
  have hU := transfer_unit_hypothesis (derivedPullIso a (firstProjection Y)).hom hu hu' hc
  have ht := transfer_pull_equation (derivedPullIso a (firstProjection Y)).hom h hU hL
  unfold extendLocalChern
  simp only [Functor.map_comp, Category.assoc] at ht ⊢
  exact ht

/-- The second projective model carries the relative hyperplane class to the pullback
along the first projection of the hyperplane class of `ℙ¹_Y`. -/
private theorem pic_map_firstProjection_hyperplane (l : ℕ) [Fact l.Prime] (Y : Scheme.{u})
    [DiagonalTraceLocalizations l Y]
    [DiagonalTraceLocalizations l (ProjectiveLine Y)]
    [DiagonalTraceLocalizations l (diagonalSurface Y)]
    {δ : diagonalCompletedDomain l Y ⟶ diagonalCompletedCodomain l Y}
    {family : Family l Y} (r : Reference l Y δ family) :
    Scheme.Pic.map (firstProjection Y)
        (Scheme.Pic.map r.tq.model.model.hom (SpTowerClasses.hyperplanePic Y)) =
      Scheme.Pic.map r.t₂.model.model.hom
        (SpTowerClasses.hyperplanePic (ProjectiveLine Y)) := by
  rw [r.q_model, r.p₂_model]
  let j := ProjectiveSpace.map (ULift.{u} (Fin 2)) (ProjectiveLine Y ↘ Y)
  have hj : Scheme.Pic.map j (SpTowerClasses.hyperplanePic Y) =
      SpTowerClasses.hyperplanePic (ProjectiveLine Y) := by
    change Scheme.Pic.map j (Scheme.Pic.ofIsInvertible _) = Scheme.Pic.ofIsInvertible _
    rw [ProjectiveLine.pic_map_ofIsInvertible]
    exact Scheme.Pic.ofIsInvertible_eq_of_iso
      (ProjectiveSpace.pullbackMapTwistIso (ULift.{u} (Fin 2)) (ProjectiveLine Y ↘ Y) 1)
  have hm : (diagonalTraceSecondModel Y).hom ≫ j = firstProjection Y := by
    simp [diagonalTraceSecondModel, diagonalTraceFirstModel, j, firstProjection]
  rw [Iso.refl_hom, Scheme.Pic.map_id, ← hm, Scheme.Pic.map_comp, hj]

/-- With `ℤ_ℓ` coefficients, the pullback along the first projection of the realized local
section class of `q` is the realized local section class of the second projection. -/
theorem zl_local_chern_pullback (l : ℕ) [Fact l.Prime] (Y : Scheme.{u})
    [IsNoetherian Y] [IsNoetherian (ProjectiveLine Y)] [IsNoetherian (diagonalSurface Y)]
    [DiagonalTraceLocalizations l Y]
    [DiagonalTraceLocalizations l (ProjectiveLine Y)]
    [DiagonalTraceLocalizations l (diagonalSurface Y)]
    {δ : diagonalCompletedDomain l Y ⟶ diagonalCompletedCodomain l Y}
    {family : Family l Y} (r : Reference l Y δ family) (hY : IsUnit (l : Γ(Y, ⊤)))
    (z : DiagonalTrace.completedUnit l (ProjectiveLine Y) ⟶
      (DiagonalTrace.completedLine l (ProjectiveLine Y)) ⟦(2 : ℤ)⟧)
    (hz : CompletedLocalChernNormalized l r.tq.toPresentation z)
    (w : DiagonalTrace.completedUnit l (diagonalSurface Y) ⟶
      (DiagonalTrace.completedLine l (diagonalSurface Y)) ⟦(2 : ℤ)⟧)
    (hw : CompletedLocalChernNormalized l r.t₂.toPresentation w)
    (cq : UnitPullEndpoint (Profinite.continuousMapRingObj.{u} ℤ_[l]) (ProjectiveLine Y ↘ Y))
    (c₂ : UnitPullEndpoint (Profinite.continuousMapRingObj.{u} ℤ_[l]) (secondProjection Y))
    (line : PullEndpoint (Profinite.continuousMapRingObj.{u} ℤ_[l]) (firstProjection Y)
      (zlLine l (ProjectiveLine Y)) (zlLine l (diagonalSurface Y))
      (spIntegralComparison (firstProjection Y) l (bottomField l))) :
    let Λ := Profinite.continuousMapRingObj.{u} ℤ_[l]
    let θ := (CondensedRing.leftDerivedUpperStarComp Λ (secondProjection Y)
        (ProjectiveLine Y ↘ Y)).symm ≪≫
      Functor.leftDerivedFunctorNatIso _ (CondensedRing.upperStarCongr Λ
        (pullback.condition.symm : secondProjection Y ≫ (ProjectiveLine Y ↘ Y) =
          firstProjection Y ≫ (ProjectiveLine Y ↘ Y))) ≪≫
      CondensedRing.leftDerivedUpperStarComp Λ (firstProjection Y) (ProjectiveLine Y ↘ Y)
    θ.hom.app (unit Λ Y) ≫
        (derivedUpper Λ (firstProjection Y)).map
          (cq.derived ≫ realizeLocalChern l _ r.eP z) ≫ line.shift =
      (derivedUpper Λ (secondProjection Y)).map cq.derived ≫ c₂.derived ≫
        realizeLocalChern l _ r.eW w := by
  have hP : IsUnit (l : Γ(ProjectiveLine Y, ⊤)) := by
    simpa only [map_natCast] using hY.map (ProjectiveLine Y ↘ Y).appTop.hom
  have hpic := pic_map_firstProjection_hyperplane l Y r
  have h := diagonalLocalChern_horizontal_realization l (ProjectiveLine Y ↘ Y)
    (secondProjection Y) (firstProjection Y) (ProjectiveLine Y ↘ Y) pullback.condition.symm
    hY hP r.tq.toPresentation r.t₂.toPresentation r.eP r.eW cq c₂ line cq z w
    (by simpa only [ModelLocalChernNormalized, CompletedLocalChernNormalized,
      Scheme.Pic.mapHom_apply] using hz)
    (by simpa only [CompletedLocalChernNormalized, Scheme.Pic.mapHom_apply, hpic] using hw)
  simpa only [realizeLocalChern, CompletedRealization.localChern] using h

/-- The integral and rational scalar extensions of a pullback equation. -/
theorem pull_equation_chain (l : ℕ) [Fact l.Prime]
    (E : PadicAlgCl.FiniteIntermediateField l) (Y : Scheme.{u})
    [∀ x : ProjectiveLine Y, Invertible (l : (ProjectiveLine Y).residueField x)]
    [∀ x : diagonalSurface Y, Invertible (l : (diagonalSurface Y).residueField x)]
    (family : Family l Y)
    (line₀ : PullEndpoint (Profinite.continuousMapRingObj.{u} ℤ_[l]) (firstProjection Y)
      (zlLine l (ProjectiveLine Y)) (zlLine l (diagonalSurface Y))
      (spIntegralComparison (firstProjection Y) l (bottomField l)))
    (cq : UnitPullEndpoint (Profinite.continuousMapRingObj.{u} ℤ_[l]) (ProjectiveLine Y ↘ Y))
    (c₁ : UnitPullEndpoint (Profinite.continuousMapRingObj.{u} ℤ_[l]) (firstProjection Y))
    (c₂ : UnitPullEndpoint (Profinite.continuousMapRingObj.{u} ℤ_[l]) (secondProjection Y))
    (dq : UnitPullEndpoint (Profinite.padicIntegersRingObj.{u} l E.val) (ProjectiveLine Y ↘ Y))
    (d₁ : UnitPullEndpoint (Profinite.padicIntegersRingObj.{u} l E.val) (firstProjection Y))
    (d₂ : UnitPullEndpoint (Profinite.padicIntegersRingObj.{u} l E.val) (secondProjection Y))
    (eq : UnitPullEndpoint (Profinite.continuousMapRingObj.{u} E.val) (ProjectiveLine Y ↘ Y))
    (e₁ : UnitPullEndpoint (Profinite.continuousMapRingObj.{u} E.val) (firstProjection Y))
    (e₂ : UnitPullEndpoint (Profinite.continuousMapRingObj.{u} E.val) (secondProjection Y))
    (ℓ : PullEndpoint (Profinite.continuousMapRingObj.{u} E.val) (firstProjection Y)
      (spRationalTwist (ProjectiveLine Y) l E) (spRationalTwist (diagonalSurface Y) l E)
      ((adicComparison l (firstProjection Y)).rational E))
    (x : unit (Profinite.continuousMapRingObj.{u} ℤ_[l]) (ProjectiveLine Y) ⟶
      ((DerivedCategory.singleFunctor (Modules (Profinite.continuousMapRingObj.{u} ℤ_[l])
        (ProjectiveLine Y)) 0).obj (zlLine l (ProjectiveLine Y))) ⟦(2 : ℤ)⟧)
    (y : unit (Profinite.continuousMapRingObj.{u} ℤ_[l]) (diagonalSurface Y) ⟶
      ((DerivedCategory.singleFunctor (Modules (Profinite.continuousMapRingObj.{u} ℤ_[l])
        (diagonalSurface Y)) 0).obj (zlLine l (diagonalSurface Y))) ⟦(2 : ℤ)⟧)
    (h : ((CondensedRing.leftDerivedUpperStarComp (Profinite.continuousMapRingObj.{u} ℤ_[l])
          (secondProjection Y) (ProjectiveLine Y ↘ Y)).symm ≪≫
        Functor.leftDerivedFunctorNatIso _ (CondensedRing.upperStarCongr
          (Profinite.continuousMapRingObj.{u} ℤ_[l])
          (pullback.condition.symm : secondProjection Y ≫ (ProjectiveLine Y ↘ Y) =
            firstProjection Y ≫ (ProjectiveLine Y ↘ Y))) ≪≫
        CondensedRing.leftDerivedUpperStarComp (Profinite.continuousMapRingObj.{u} ℤ_[l])
          (firstProjection Y) (ProjectiveLine Y ↘ Y)).hom.app
            (unit (Profinite.continuousMapRingObj.{u} ℤ_[l]) Y) ≫
        (derivedUpper (Profinite.continuousMapRingObj.{u} ℤ_[l]) (firstProjection Y)).map
          (cq.derived ≫ x) ≫ line₀.shift =
      (derivedUpper (Profinite.continuousMapRingObj.{u} ℤ_[l]) (secondProjection Y)).map
        cq.derived ≫ c₂.derived ≫ y) :
    ((CondensedRing.leftDerivedUpperStarComp (Profinite.continuousMapRingObj.{u} E.val)
          (secondProjection Y) (ProjectiveLine Y ↘ Y)).symm ≪≫
        Functor.leftDerivedFunctorNatIso _ (CondensedRing.upperStarCongr
          (Profinite.continuousMapRingObj.{u} E.val)
          (pullback.condition.symm : secondProjection Y ≫ (ProjectiveLine Y ↘ Y) =
            firstProjection Y ≫ (ProjectiveLine Y ↘ Y))) ≪≫
        CondensedRing.leftDerivedUpperStarComp (Profinite.continuousMapRingObj.{u} E.val)
          (firstProjection Y) (ProjectiveLine Y ↘ Y)).hom.app
            (unit (Profinite.continuousMapRingObj.{u} E.val) Y) ≫
        (derivedUpper (Profinite.continuousMapRingObj.{u} E.val) (firstProjection Y)).map
          (eq.derived ≫ extendLocalChern (padicIntegersRingObjToContinuousMapRingObj l E) _
            ((family.toRational E).units (ProjectiveLine Y)) (family.toRational E).lineP
            (extendLocalChern (integralMap l E) _
              ((family.toIntegral E).units (ProjectiveLine Y)) (family.toIntegral E).lineP x)) ≫
          ℓ.shift =
      (derivedUpper (Profinite.continuousMapRingObj.{u} E.val) (secondProjection Y)).map
        eq.derived ≫ e₂.derived ≫
          extendLocalChern (padicIntegersRingObjToContinuousMapRingObj l E) _
            ((family.toRational E).units (diagonalSurface Y)) (family.toRational E).lineW
            (extendLocalChern (integralMap l E) _
              ((family.toIntegral E).units (diagonalSurface Y)) (family.toIntegral E).lineW
              y) := by
  have : ∀ S : Scheme.{u}, PreservesFiniteLimits
      (Mod.extendScalars (coefficientMap (integralMap l E) S)) :=
    (integralScalarComparison_isIso l E (ProjectiveLine Y ↘ Y)).choose
  have h₁ := pull_equation_scalar (integralMap l E) Y
    ((family.toIntegral E).units _) ((family.toIntegral E).units _)
    (family.toIntegral E).lineP (family.toIntegral E).lineW
    line₀ (integralPullEndpoint l E (firstProjection Y))
    ((adicComparison l (firstProjection Y)).integral_inclusion (bottomField l) E (by
      change (⊥ : IntermediateField ℚ_[l] (PadicAlgCl l)) ≤ E.val
      exact bot_le))
    cq c₁ c₂ dq d₁ d₂ x y h
  have : ∀ S : Scheme.{u}, PreservesFiniteLimits
      (Mod.extendScalars (coefficientMap (padicIntegersRingObjToContinuousMapRingObj l E) S)) :=
    fun S ↦ preservesFiniteLimits_extendScalars_padicIntegersToPadicSubfield l E S
  -- The conclusion differs from the goal only in instance proofs; the elaborator unifier
  -- would spend over a minute matching them, the kernel checks it at once.
  exact_by_kernel pull_equation_scalar (padicIntegersRingObjToContinuousMapRingObj l E) Y
    ((family.toRational E).units _) ((family.toRational E).units _)
    (family.toRational E).lineP (family.toRational E).lineW
    (integralPullEndpoint l E (firstProjection Y))
    ℓ
    (rational_root_scalar_square l E (firstProjection Y))
    dq d₁ d₂ eq e₁ e₂ _ _ h₁


end AlgebraicGeometry.ProEtale.RationalP1
