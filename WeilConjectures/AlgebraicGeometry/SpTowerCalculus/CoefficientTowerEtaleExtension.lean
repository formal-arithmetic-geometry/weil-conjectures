/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.SpTowerCalculus.CoefficientTowerShriekInterfaces
public import WeilConjectures.AlgebraicGeometry.SpShriekTransition.ShriekRestrictionPullbackPinning
public import WeilConjectures.AlgebraicGeometry.Semilinear.SemilinearOrdinaryExtensionSystem
public import WeilConjectures.AlgebraicGeometry.ProEtale.ProEtaleUnitLerayChainFormula
public import WeilConjectures.CategoryTheory.GrothendieckAbelian.HasLeftKanExtension
public import WeilConjectures.Algebra.Homology.OpenDerivedMatePresentation

/-!
# Étale extension of coefficient towers

For an étale morphism `e : X ⟶ Y`, restriction of coefficient towers along `e` has a left
adjoint `e_{!,•}` on the unbounded derived categories (`isRightAdjoint_etalePullback`).

On strict systems the inverse image of `e` is computed levelwise by the finite inverse images,
compatibly with the transitions through the canonical restriction comparisons
(`SpShriekTransition.restrictionPullbackIso`), which are the unique compatible ones. The finite
étale extensions `finiteEtaleExtension` are exact left adjoints of the finite inverse images,
so the inverse image of systems has an exact left adjoint
(`SemilinearSections.exists_exact_leftAdjoint_of_levelwise`), which derives termwise.

## References

* Stacks Project, Tags 03DI, 03DJ and 0941
* B. Bhatt and P. Scholze, *The pro-étale topology for schemes*, Section 6
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall

universe u

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
open WeilConjectures

namespace AlgebraicGeometry.ProEtale.SpTowerCalculus

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]

/-- The finite direct-image coordinates given by the identity on underlying sections. -/
def finiteCoordinates : FiniteCoordinates l E where
  direct f n := proEtaleUnitLerayDirectImageIso (SpTowerShriek.R l E n) f
  sections _ _ _ _ _ := HEq.rfl

/-- Finite étale extension is left exact. -/
instance finiteEtaleExtension_preservesFiniteLimits {U T : Scheme.{u}} (e : U ⟶ T) [Etale e]
    (A : Type u) [CommRing A] [Finite A] : PreservesFiniteLimits (finiteEtaleExtension e A) := by
  have : MorphismProperty.IsStableUnderComposition (@WeaklyEtale : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have hlan := SmallSite.preservesFiniteLimits_op_lan_overMap_of_isGrothendieckAbelian.{u + 2, u}
    (ModuleCat.{u + 1} (ULift.{u + 1} A)) (P := @WeaklyEtale) (inferInstance : WeaklyEtale e)
  have hs : PreservesFiniteLimits (Functor.sheafPullbackConstruction.sheafPullback
      (MorphismProperty.Over.map ⊤ (inferInstance : WeaklyEtale e))
      (ModuleCat.{u + 1} (ULift.{u + 1} A))
      (Scheme.ProEt.topology U) (Scheme.ProEt.topology T)) := by
    unfold Functor.sheafPullbackConstruction.sheafPullback
    exact comp_preservesFiniteLimits _ _
  unfold finiteEtaleExtension
  exact comp_preservesFiniteLimits _ _

/-- The inverse-image transitions of a tower geometry are compatible with the canonical
restriction comparison, with the generic geometry as free variables. -/
private theorem isPullTransitionComparison_of_generic {Z Y : Scheme.{u}} (p : Z ⟶ Y)
    {m n : ℕ} (h : m ≤ n)
    (Cf : ℕ → Sheaf (ProEt.topology Z) CommRingCat.{u + 1}) (σ : ∀ k, Cf (k + 1) ⟶ Cf k)
    (L : ∀ k, SemilinearSections.Mod.{u + 1, u, u + 1} (ProEt.topology Y)
        (SpTowerShriek.B l E Y k) ⥤
      SemilinearSections.Mod.{u + 1, u, u + 1} (ProEt.topology Z) (Cf k))
    (Rt : ∀ k, SemilinearSections.Mod.{u + 1, u, u + 1} (ProEt.topology Z) (Cf k) ⥤
      SemilinearSections.Mod.{u + 1, u, u + 1} (ProEt.topology Y) (SpTowerShriek.B l E Y k))
    (adj : ∀ k, L k ⊣ Rt k)
    (pullG : SpTowerShriek.S l E Y ⥤
      SemilinearSections.Systems.{u + 1, u, u + 1} (ProEt.topology Z) Cf σ)
    (eG : ∀ k, pullG ⋙
        SemilinearSections.evaluation.{u + 1, u, u + 1} (ProEt.topology Z) Cf σ k ≅
      SpTowerShriek.ev l E Y k ⋙ L k)
    (θG : SemilinearSections.res.{u + 1, u, u + 1}
        (SemilinearSections.coefficientMap.{u + 1, u, u + 1} (ProEt.topology Y)
          (SpTowerShriek.B l E Y) (SpTowerShriek.tau l E Y) h) ⋙ L n ≅
      L m ⋙ SemilinearSections.res.{u + 1, u, u + 1}
        (SemilinearSections.coefficientMap.{u + 1, u, u + 1} (ProEt.topology Z) Cf σ h))
    (hθG : SemilinearSections.IsPullTransitionComparison.{u + 1, u, u + 1} (ProEt.topology Y)
      (SpTowerShriek.B l E Y) (SpTowerShriek.tau l E Y) (ProEt.topology Z) Cf σ pullG L eG h θG)
    (pull : SpTowerShriek.S l E Y ⥤ SpTowerShriek.S l E Z)
    (e : ∀ k, pull ⋙ SpTowerShriek.ev l E Z k ≅
      SpTowerShriek.ev l E Y k ⋙ proEtaleConstantRingPullback (SpTowerShriek.R l E k) p)
    (hC : Cf = SpTowerShriek.B l E Z) (hσ : σ ≍ SpTowerShriek.tau l E Z)
    (hL : ∀ k, HEq
      (⟨L k, Rt k, adj k⟩ :
        Σ L' : SemilinearSections.Mod.{u + 1, u, u + 1}
            (Scheme.ProEt.topology Y) (SpTowerShriek.B l E Y k) ⥤
          SemilinearSections.Mod.{u + 1, u, u + 1} (Scheme.ProEt.topology Z) (Cf k),
        Σ R' : SemilinearSections.Mod.{u + 1, u, u + 1} (Scheme.ProEt.topology Z) (Cf k) ⥤
          SemilinearSections.Mod.{u + 1, u, u + 1}
            (Scheme.ProEt.topology Y) (SpTowerShriek.B l E Y k), L' ⊣ R')
      (⟨proEtaleConstantRingPullback (SpTowerShriek.R l E k) p,
        proEtaleConstantRingPushforward (SpTowerShriek.R l E k) p,
        proEtaleConstantRingAdjunction (SpTowerShriek.R l E k) p⟩ :
        Σ L' : SemilinearSections.Mod.{u + 1, u, u + 1}
            (Scheme.ProEt.topology Y) (SpTowerShriek.B l E Y k) ⥤
          SemilinearSections.Mod.{u + 1, u, u + 1}
            (Scheme.ProEt.topology Z) (SpTowerShriek.B l E Z k),
        Σ R' : SemilinearSections.Mod.{u + 1, u, u + 1}
            (Scheme.ProEt.topology Z) (SpTowerShriek.B l E Z k) ⥤
          SemilinearSections.Mod.{u + 1, u, u + 1}
            (Scheme.ProEt.topology Y) (SpTowerShriek.B l E Y k), L' ⊣ R'))
    (hpull : pull ≍ pullG) (he : ∀ k, e k ≍ eG k)
    (θ : SemilinearSections.res.{u + 1, u, u + 1}
        (SemilinearSections.coefficientMap.{u + 1, u, u + 1} (ProEt.topology Y)
          (SpTowerShriek.B l E Y) (SpTowerShriek.tau l E Y) h) ⋙
        proEtaleConstantRingPullback (SpTowerShriek.R l E n) p ≅
      proEtaleConstantRingPullback (SpTowerShriek.R l E m) p ⋙
        SemilinearSections.res.{u + 1, u, u + 1}
          (SemilinearSections.coefficientMap.{u + 1, u, u + 1} (ProEt.topology Z)
            (SpTowerShriek.B l E Z) (SpTowerShriek.tau l E Z) h))
    (hθ : θG ≍ θ) :
    SemilinearSections.IsPullTransitionComparison.{u + 1, u, u + 1} (ProEt.topology Y)
      (SpTowerShriek.B l E Y) (SpTowerShriek.tau l E Y) (ProEt.topology Z)
      (SpTowerShriek.B l E Z) (SpTowerShriek.tau l E Z) pull
      (fun k ↦ proEtaleConstantRingPullback (SpTowerShriek.R l E k) p) e h θ := by
  subst hC
  obtain rfl := eq_of_heq hσ
  obtain rfl := eq_of_heq hpull
  have hL' (k : ℕ) := eq_of_heq (hL k)
  obtain rfl : L = fun k ↦ proEtaleConstantRingPullback (SpTowerShriek.R l E k) p :=
    funext fun k ↦ congrArg Sigma.fst (hL' k)
  obtain rfl : e = eG := funext fun k ↦ eq_of_heq (he k)
  obtain rfl := eq_of_heq hθ
  exact hθG

/-- The inverse image of systems along a morphism carries the transitions to the inverse
images of the transitions followed by the canonical restriction comparison. -/
theorem isPullTransitionComparison_restrictionPullbackIso (b : SpTowerShriek.Base l E)
    {Z Y : Scheme.{u}} {p : Z ⟶ Y} (g : SpTowerShriek.Geometry l E b p) {m n : ℕ}
    (h : m ≤ n) :
    SemilinearSections.IsPullTransitionComparison.{u + 1, u, u + 1} (ProEt.topology Y)
      (SpTowerShriek.B l E Y) (SpTowerShriek.tau l E Y) (ProEt.topology Z)
      (SpTowerShriek.B l E Z) (SpTowerShriek.tau l E Z) g.pull
      (fun k ↦ proEtaleConstantRingPullback (SpTowerShriek.R l E k) p) g.ordinaryPullEvaluation h
      (SpShriekTransition.restrictionPullbackIso l E p h) :=
  isPullTransitionComparison_of_generic l E p h g.generic.coefficients
    g.generic.coefficientTransition (fun k ↦ (g.generic.inverseImage k).modules)
    g.generic.levelPush g.generic.levelAdjunction g.generic.pull
    g.generic.ordinaryPullEvaluation (g.generic.restrictionPullback h)
    (fun M ↦ g.generic.ordinaryPullTransition h M) g.pull g.ordinaryPullEvaluation
    g.coefficients g.transitions g.levelAdjunction_eq g.pull_eq g.ordinaryPullEvaluation_eq _
    (SpShriekTransition.restrictionPullback_heq l E b g h)

/-- **Étale extension of towers.** For an étale morphism `e : X ⟶ Y`, restriction of towers
along `e` admits a left adjoint `e_{!,•}`. -/
theorem isRightAdjoint_etalePullback (b : SpTowerShriek.Base l E)
    (o : SpTowerShriek.Operations l E b) (q : Coordinates l E b) {X Y : Scheme.{u}}
    (e : X ⟶ Y) [Etale e] :
    (etalePullback l E b o q e).IsRightAdjoint := by
  let g := o.geometry e
  obtain ⟨G, hl, hc, ⟨adj⟩⟩ :=
    SemilinearSections.exists_exact_leftAdjoint_of_levelwise.{u + 1, u, u + 1}
      (ProEt.topology Y) (SpTowerShriek.B l E Y) (SpTowerShriek.tau l E Y) (ProEt.topology X)
      (SpTowerShriek.B l E X) (SpTowerShriek.tau l E X) g.pull
      (fun k ↦ proEtaleConstantRingPullback (SpTowerShriek.R l E k) e) g.ordinaryPullEvaluation
      (fun h ↦ SpShriekTransition.restrictionPullbackIso l E e h)
      (fun h ↦ isPullTransitionComparison_restrictionPullbackIso l E b g h)
      (fun h θ' hθ' ↦ SpShriekTransition.restrictionPullback_eq_of_unitTransition l E e h g.pull
        g.ordinaryPullEvaluation g.ordinaryUnitTransition θ' hθ')
      (fun k ↦ finiteEtaleExtension e (SpTowerShriek.R l E k))
      (fun k ↦ finiteEtaleAdjunction l E b (finiteCoordinates l E) e k)
  have : G.Additive := Functor.additive_of_preserves_binary_products _
  exact (((realization l E b X (q.abelian X)).toAdjunction.comp
    adj.onDerivedCategory).comp
      (realization l E b Y (q.abelian Y)).symm.toAdjunction).isRightAdjoint

end AlgebraicGeometry.ProEtale.SpTowerCalculus
