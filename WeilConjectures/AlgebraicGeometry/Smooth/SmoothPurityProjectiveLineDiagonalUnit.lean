/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityProjectiveLineBaseChange
public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityProjectiveLineKernelUnit
public import WeilConjectures.AlgebraicGeometry.Etale.Origin.EtaleOriginFiniteTorComparison
public import WeilConjectures.AlgebraicGeometry.Etale.Origin.EtaleOriginPullbackComparison
public import WeilConjectures.AlgebraicGeometry.Etale.Origin.EtaleOriginLineTensorComparison
public import WeilConjectures.AlgebraicGeometry.SpTowerP1.FiniteP1CoefficientExistence
public import WeilConjectures.AlgebraicGeometry.FiniteP1ArbitraryBaseIntegrals
public import WeilConjectures.AlgebraicGeometry.Finite.FiniteP1CoordinateKernel
public import WeilConjectures.AlgebraicGeometry.Finite.FiniteP1AdjunctionOfIntegrals
public import WeilConjectures.AlgebraicGeometry.Normalized.NormalizedTateLineComparison
public import WeilConjectures.EtaleCohomology.TateTwist.Normalized
public import WeilConjectures.EtaleCohomology.Purity.Smooth.AffineSpace

/-!
# The diagonal unit of the projective line on towers

Let `q : P = ℙ¹_S ⟶ S` be the projective line over a separated scheme `S` of finite type over a
field in which `ℓ` is invertible. At every level `n`, compact support along `q` is left adjoint
to the level `n` twisted pullback `q^*(-)(1)[2]` on pro-étale constructible complexes of finite
Tor dimension with coefficients `O_E/ℓ^{n+1}`. We construct the diagonal unit
`M ⟶ q^*(Rq_{*,•} M)(1)[2]` on constructible towers, computed level by level by such
adjunctions, as the kernel unit of a diagonal kernel on towers, whose existence is still open.

## Main statements

* `AlgebraicGeometry.ProEtale.SpTowerCalculus.levelAdjunctionProjectiveLine`: the level `n`
  adjunction.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.exists_towerDiagonalKernel_projectiveLine`: the
  diagonal kernel of the projective line on towers.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.exists_diagonalUnit_levelAutomorphism_projectiveLine`:
  the tower diagonal unit relative to given level adjunctions.
* `SpTowerCalculus.exists_diagonalUnit_levelAutomorphism_projectiveLine_of_isIso_towerBaseChange`:
  the same, given that the tower base change map of `P ×_S P ⟶ P` is invertible on constructible
  towers.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.exists_diagonalUnit_projectiveLine`: the diagonal
  unit.

## Implementation details

The level `n` adjunction is the étale adjunction `Rq_* ⊣ Lq^*(- ⊗ᴸ Λ_N(1))[2]` of
`AlgebraicGeometry.Etale.finiteP1AdjunctionOfIntegrals` for `Λ = O_E/ℓ^{n+1}` and
`N = ℓ^{n+1}`, restricted to constructible complexes of finite Tor dimension and transported
along the comparison from étale to pro-étale constant coefficients, which is an equivalence on
them (`AlgebraicGeometry.ProEtale.finiteTorComparison`). Under this comparison the étale direct
image is compact support, the étale pullback is the pro-étale pullback, and the tensor product
with the finite root-of-unity line `Λ_N(1)` is the tensor product with the level `n` Tate line
(`AlgebraicGeometry.ProEtale.SpTowerP1.CoefficientCoordinates.line` and
`AlgebraicGeometry.ProEtale.SpTowerClasses.lineEvaluation`).

Any two adjunctions between the same functors differ by an automorphism of the left adjoint
(`CategoryTheory.Adjunction.ofNatIsoLeft`), so the diagonal unit only has to be the unit of the
given level adjunctions up to such automorphisms. It is the kernel unit
`M ⟶ a_* Δ_* Δ^* b^* M ⟶ (a_* b^* M)(1)[2] ≅ (q^* q_* M)(1)[2]` of a diagonal kernel
`κ_N : a_* Δ_* Δ^* N ⟶ (a_* N)(1)[2]` on towers on `P ×_S P`, where `a, b : P ×_S P ⟶ P` are the
projections and `Δ` is the diagonal (`towerKernelUnit` in
`WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityProjectiveLineKernelUnit`), and its levels
are computed by `levelFormula_towerKernelUnit`. The remaining input is
`exists_towerDiagonalKernel_projectiveLine` (`sorry`): a diagonal kernel on towers, given at
every level `n` by a level `n` diagonal kernel whose level `n` kernel unit is, on the levels of
constructible towers, the unit of the given level adjunction up to an automorphism of level `n`
compact support. The intended kernel is the action of the tower diagonal class
`Δ_* O_E ⟶ a^* O_E(1)[2]` (`SpTowerClasses.Diagonal`, which needs `CoefficientPullback` data for
the diagonal geometry of the given operations) followed by the projection formula along `a` (by
`SpTowerProjection.isIso_projection_iff` invertibility reduces to that of the finite projection
maps `SpTowerProjection.finiteProperMap`). Its level `n` kernel unit is then the kernel unit of the
finite diagonal class, which is the unit of the finite kernel adjunction
(`CategoryTheory.Adjunction.kernelAdjunction`); this is so far only instantiated on the étale site
(`AlgebraicGeometry.Etale.exists_projectiveLineAdjunction_of_class`) and has to be transported to
pro-étale constant coefficients along `AlgebraicGeometry.ProEtale.finiteTorComparison`, as for
`levelAdjunctionProjectiveLine`. Base change for `P ×_S P ⟶ P` is invertible on extensions by
zero of constructible towers (`isIso_towerBaseChange_app_openD`), so the hypothesis of
`exists_diagonalUnit_levelAutomorphism_projectiveLine_of_isIso_towerBaseChange` is not used.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale.SpTowerCalculus

open Scheme SpTowerClasses

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]

section ProjectiveLine

variable (S : Scheme.{u})

/-- Level `n` compact support for the projective line is left adjoint to the level `n` twisted
pullback on constructible complexes of finite Tor dimension. -/
def levelAdjunctionProjectiveLine (k : Type u) [Field k] [NeZero (l : k)]
    (b : SpTowerShriek.Base l E) [S.Over (Spec (.of k))] [IsSeparated (S ↘ Spec (.of k))]
    [LocallyOfFiniteType (S ↘ Spec (.of k))] [QuasiCompact (S ↘ Spec (.of k))]
    (hP : IsUnit (l : Γ(ℙ(Option (ULift.{u} (Fin 1)); S), ⊤)))
    (c : Chern l E ℙ(Option (ULift.{u} (Fin 1)); S)) (n : ℕ) :
    projectiveLineLevelSupport l E S k b n ⊣
      levelTwistedPullbackCtf l E (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) hP c n := by
  let P := ℙ(Option (ULift.{u} (Fin 1)); S)
  let A := SpTowerShriek.R l E n
  let Λ := ULift.{u + 1, u} A
  let N := l ^ (n + 1)
  have hN : 0 < N := pow_pos (Fact.out : l.Prime).pos _
  have hΛ : (N : Λ) = 0 := SpTowerP1.levelAnnihilates l E n
  have hSl : IsUnit (l : Γ(S, ⊤)) := by
    simpa only [map_natCast] using (isUnit_iff_ne_zero.2 (NeZero.ne (l : k))).map
      ((S ↘ Spec (.of k)).appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom)
  have hS : IsUnit (N : Γ(S, ⊤)) := by simpa [N] using hSl.pow (n + 1)
  have hPN : IsUnit (N : Γ(P, ⊤)) := by simpa [N] using hP.pow (n + 1)
  have : HasInvertibleExponent Λ S := .of_hom (S ↘ Spec (.of k))
  have : HasInvertibleExponent Λ P := .of_hom (P ↘ S)
  have hInt := Etale.exists_arbitraryBaseFiniteP1Integrals N hN Λ hΛ
  let t := hInt.choose
  let d := hInt.choose_spec.choose
  let adj :=
    Etale.finiteP1AdjunctionOfIntegrals Λ N hN hΛ t d hInt.choose_spec.choose_spec.1 S hS _
      (Etale.finiteP1DiagonalClass_integral Λ N hΛ t d S hS (hInt.choose_spec.choose_spec.2 S hS))
  let T := Scheme.finiteEtaleTateLine P N Λ hΛ
  let DP := Etale.DerivedCategory.constructibleFiniteTor (ModuleCat.{u + 1} Λ) P
  let DS := Etale.DerivedCategory.constructibleFiniteTor (ModuleCat.{u + 1} Λ) S
  have hL : DP ((DerivedCategory.singleFunctor _ 0).obj T) := by
    have : NeZero (ringChar Λ) := ⟨CharP.ringChar_ne_zero_of_finite Λ⟩
    let : Etale.HasTateTwist Λ := (Etale.hasKummerClass Λ).toHasTateTwist
    have : Etale.HasTateTwist.IsNormalized Λ :=
      ⟨⟨Etale.hasKummerClass Λ, rfl, Etale.hasKummerClass_isNormalized Λ⟩⟩
    obtain ⟨e⟩ := Etale.nonempty_normalizedTateLineComparison Λ N hN hΛ P hPN
    exact DP.prop_of_iso e (Etale.boundedConstructibleFiniteTor_tateObject Λ P 1)
  have hF (K) (hK : DP K) :
      DS ((Etale.lowerStar (ModuleCat.{u + 1} Λ) (P ↘ S)).rightDerivedFunctor.obj K) :=
    Etale.constructibleFiniteTor_rightDerivedLowerStar_of_isProper (k := k) Λ
      (P ↘ S ≫ S ↘ Spec (.of k)) (S ↘ Spec (.of k)) (P ↘ S) rfl hK
  have hG (K) (hK : DS K) : DP ((L(Etale.upperStar (ModuleCat.{u + 1} Λ) (P ↘ S)) ⋙
      ((Etale.derivedTensor (ModuleCat.{u + 1} Λ) P).flip.obj
        ((DerivedCategory.singleFunctor _ 0).obj T) ⋙ shiftFunctor _ (2 : ℤ))).obj K) :=
    Etale.DerivedCategory.boundedConstructibleFiniteTor.shift
      (Etale.constructibleFiniteTor_tensor Λ P
        (Etale.constructibleFiniteTor_leftDerivedUpperStar _ (P ↘ S) hK) hL) 2
  let Fet :=
    DS.lift (DP.ι ⋙ (Etale.lowerStar (ModuleCat.{u + 1} Λ) (P ↘ S)).rightDerivedFunctor)
      fun K ↦ hF _ K.property
  let Get := DP.lift (DS.ι ⋙ L(Etale.upperStar (ModuleCat.{u + 1} Λ) (P ↘ S)) ⋙
      ((Etale.derivedTensor (ModuleCat.{u + 1} Λ) P).flip.obj
        ((DerivedCategory.singleFunctor _ 0).obj T) ⋙ shiftFunctor _ (2 : ℤ)))
    fun K ↦ hG _ K.property
  let adjCtf : Fet ⊣ Get :=
    adj.restrictFullyFaithful DP.fullyFaithfulι DS.fullyFaithfulι (Iso.refl _) (Iso.refl _)
  let JP := finiteTorComparison P A
  let JS := finiteTorComparison S A
  let βL : JP ⋙ projectiveLineLevelSupport l E S k b n ≅ Fet ⋙ JS :=
    ((spFiniteConstructibleTor S A).fullyFaithfulι.whiskeringRight _).preimageIso
      (finiteTorComparisonDirectImageIso A (P ↘ S))
  let := (levelTwist_exact l E hP c n).1
  let := (levelTwist_exact l E hP c n).2.1
  let := (levelTwist_exact l E hP c n).2.2
  have := lineModule_evaluation_isFiniteLocallyFreeOfRank_one l E hP c n
  let eT := finiteCoefficientIntrinsicDerivedComparisonTensorIso P A T
    (Etale.isLisseRankOneSheaf_finiteEtaleTateLine Λ N hN hΛ P hPN)
    ((SpTowerShriek.ev l E P n).obj (lineModule l E c))
    ((SpTowerP1.finiteP1CoefficientCoordinates l E n P hPN).line ≪≫
      (lineEvaluation l E c n).symm)
  let Lq := L(Etale.upperStar (ModuleCat.{u + 1} Λ) (P ↘ S))
  let Tq := (Etale.derivedTensor (ModuleCat.{u + 1} Λ) P).flip.obj
    ((DerivedCategory.singleFunctor _ 0).obj T)
  let CP := finiteCoefficientIntrinsicDerivedComparison P A
  let CS := finiteCoefficientIntrinsicDerivedComparison S A
  let lD := (levelTwist l E c n).mapDerivedCategory
  let sh := shiftFunctor (proEtaleDerivedCategory P A) (2 : ℤ)
  let e₁ : CS ⋙ levelTwistedPullback l E (P ↘ S) hP c n ≅ (Lq ⋙ CP) ⋙ (lD ⋙ sh) :=
    Functor.isoWhiskerRight
      (finiteCoefficientIntrinsicDerivedComparisonPullbackIso A (P ↘ S)).symm (lD ⋙ sh)
  let e₂ : (Lq ⋙ CP) ⋙ (lD ⋙ sh) ≅ Lq ⋙ ((Tq ⋙ CP) ⋙ sh) :=
    Functor.isoWhiskerLeft Lq (Functor.isoWhiskerRight eT.symm sh)
  let e₃ : Lq ⋙ ((Tq ⋙ CP) ⋙ sh) ≅ Lq ⋙ (Tq ⋙ (shiftFunctor _ (2 : ℤ) ⋙ CP)) :=
    Functor.isoWhiskerLeft Lq (Functor.isoWhiskerLeft Tq
      ((finiteCoefficientIntrinsicComparison P A).mapDerivedCategory.commShiftIso (2 : ℤ)).symm)
  let βG : JS ⋙ levelTwistedPullbackCtf l E (P ↘ S) hP c n ≅ Get ⋙ JP :=
    ((spFiniteConstructibleTor P A).fullyFaithfulι.whiskeringRight _).preimageIso
      (Functor.isoWhiskerLeft DS.ι (e₁ ≪≫ e₂ ≪≫ e₃))
  let eP := JP.asEquivalence
  let eS := JS.asEquivalence
  let adj₁ := (eP.symm.toAdjunction.comp adjCtf).comp eS.toAdjunction
  let isoL : projectiveLineLevelSupport l E S k b n ≅ eP.inverse ⋙ Fet ⋙ JS :=
    (eP.invFunIdAssoc _).symm ≪≫ Functor.isoWhiskerLeft eP.inverse βL
  let isoG : levelTwistedPullbackCtf l E (P ↘ S) hP c n ≅ eS.inverse ⋙ Get ⋙ JP :=
    (eS.invFunIdAssoc _).symm ≪≫ Functor.isoWhiskerLeft eS.inverse βG
  exact (adj₁.ofNatIsoLeft isoL.symm).ofNatIsoRight isoG.symm

section KernelUnit

-- Use the coefficient-universe sheafification, as `towerKernelUnit` does.
attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall

/-- **The diagonal kernel of the projective line on towers.** There is a diagonal kernel
`κ_N : a_* Δ_* Δ^* N ⟶ (a_* N)(1)[2]` on towers on `P ×_S P` which at every level `n` is given by a
level `n` diagonal kernel `κn`, whose level `n` kernel unit is, on the levels of constructible
towers, the unit of `adj n` followed by `G_n α` for an automorphism `α` of level `n` compact
support (after base change). -/
theorem exists_towerDiagonalKernel_projectiveLine
    (k : Type u) [Field k] [NeZero (l : k)] (b : SpTowerShriek.Base l E)
    (o : SpTowerShriek.Operations l E b)
    (q : Coordinates l E b) [S.Over (Spec (.of k))] [IsSeparated (S ↘ Spec (.of k))]
    [LocallyOfFiniteType (S ↘ Spec (.of k))] [QuasiCompact (S ↘ Spec (.of k))]
    (hP : IsUnit (l : Γ(ℙ(Option (ULift.{u} (Fin 1)); S), ⊤)))
    (c : Chern l E ℙ(Option (ULift.{u} (Fin 1)); S)) (hc : c.Normalized l E)
    (t : Twisting l E c)
    (adj : ∀ n : ℕ, projectiveLineLevelSupport l E S k b n ⊣
      levelTwistedPullbackCtf l E (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) hP c n) :
    ∃ κ : towerKernelSource l E (projectiveLineCompactification S) b o q ⟶
        towerKernelTarget l E (projectiveLineCompactification S) b o q t,
      ∀ n : ℕ, ∃ κn : levelKernelSource l E (projectiveLineCompactification S) n ⟶
          levelKernelTarget l E (projectiveLineCompactification S) hP c n,
        (∀ N, (spDerivedCoefficientEvaluation l E ℙ(Option (ULift.{u} (Fin 1)); S)
              (q.abelian ℙ(Option (ULift.{u} (Fin 1)); S)) n).map (κ.app N) ≫
            (towerKernelTargetEvaluationIso l E (projectiveLineCompactification S) b o q hP t
              n).hom.app N =
          (towerKernelSourceEvaluationIso l E (projectiveLineCompactification S) b o q n).hom.app
              N ≫ κn.app _) ∧
        ∃ α : projectiveLineLevelSupport l E S k b n ≅ projectiveLineLevelSupport l E S k b n,
          ∀ (M : spDerivedCoefficientTowers l E ℙ(Option (ULift.{u} (Fin 1)); S)
              (q.abelian ℙ(Option (ULift.{u} (Fin 1)); S)))
            (hM : spConstructibleTorTowers l E ℙ(Option (ULift.{u} (Fin 1)); S)
              (q.abelian ℙ(Option (ULift.{u} (Fin 1)); S)) M),
            levelKernelPreUnit l E (projectiveLineCompactification S) b hP c n κn
                ((spDerivedCoefficientEvaluation l E ℙ(Option (ULift.{u} (Fin 1)); S)
                  (q.abelian ℙ(Option (ULift.{u} (Fin 1)); S)) n).obj M) =
              ((adj n).unit.app ⟨_, hM.1 n⟩).hom ≫
                ((levelTwistedPullbackCtf l E (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) hP c n).map
                  (α.hom.app ⟨_, hM.1 n⟩)).hom ≫
                (eqToHom (congrArg (fun f ↦ levelTwistedPullback l E f hP c n)
                  (Category.id_comp (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)).symm)).app _ ≫
                (levelTwistShift l E hP c n).map
                  ((levelBaseChange l E _ (projectiveLineCompactification S) n).app
                    ((levelOpen l E (projectiveLineCompactification S) b n).obj
                      ((spDerivedCoefficientEvaluation l E ℙ(Option (ULift.{u} (Fin 1)); S)
                        (q.abelian ℙ(Option (ULift.{u} (Fin 1)); S)) n).obj M))) := by
  sorry

/-- The diagonal unit `η : M ⟶ G (Rq_{*,•} M)` of the projective line on constructible towers,
relative to given level `n` adjunctions `adj n`, given that the tower base change map
`q^* q_* ⟶ a_* b^*` of the square `P ×_S P ⟶ P` is invertible on constructible towers: at every
level `n` there is an automorphism `α` of level `n` compact support such that the level `n` of
`η_M` is the unit of `adj n` followed by `G_n α`. -/
theorem exists_diagonalUnit_levelAutomorphism_projectiveLine_of_isIso_towerBaseChange
    (k : Type u) [Field k] [NeZero (l : k)] (b : SpTowerShriek.Base l E)
    (o : SpTowerShriek.Operations l E b)
    (q : Coordinates l E b) [S.Over (Spec (.of k))] [IsSeparated (S ↘ Spec (.of k))]
    [LocallyOfFiniteType (S ↘ Spec (.of k))] [QuasiCompact (S ↘ Spec (.of k))]
    (hP : IsUnit (l : Γ(ℙ(Option (ULift.{u} (Fin 1)); S), ⊤)))
    (c : Chern l E ℙ(Option (ULift.{u} (Fin 1)); S)) (hc : c.Normalized l E)
    (t : Twisting l E c)
    (adj : ∀ n : ℕ, projectiveLineLevelSupport l E S k b n ⊣
      levelTwistedPullbackCtf l E (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) hP c n)
    (_hbc : ∀ (M : spDerivedCoefficientTowers l E ℙ(Option (ULift.{u} (Fin 1)); S)
        (q.abelian ℙ(Option (ULift.{u} (Fin 1)); S))),
      spConstructibleTorTowers l E ℙ(Option (ULift.{u} (Fin 1)); S)
        (q.abelian ℙ(Option (ULift.{u} (Fin 1)); S)) M →
      IsIso ((towerBaseChange l E b o _ (projectiveLineCompactification S)).app
        ((realization l E b ℙ(Option (ULift.{u} (Fin 1)); S)
          (q.abelian ℙ(Option (ULift.{u} (Fin 1)); S))).functor.obj M))) :
    ∃ η : inclusion l E b q ℙ(Option (ULift.{u} (Fin 1)); S) ⟶
        inclusion l E b q ℙ(Option (ULift.{u} (Fin 1)); S) ⋙
          F l E b o q (projectiveLineCompactification S) ⋙
            twistedPullback l E b o q (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) t,
      ∀ n : ℕ, ∃ α : projectiveLineLevelSupport l E S k b n ≅
          projectiveLineLevelSupport l E S k b n,
        ∀ (M : spDerivedCoefficientTowers l E ℙ(Option (ULift.{u} (Fin 1)); S)
            (q.abelian ℙ(Option (ULift.{u} (Fin 1)); S)))
          (hM : spConstructibleTorTowers l E ℙ(Option (ULift.{u} (Fin 1)); S)
            (q.abelian ℙ(Option (ULift.{u} (Fin 1)); S)) M),
          (spDerivedCoefficientEvaluation l E ℙ(Option (ULift.{u} (Fin 1)); S)
              (q.abelian ℙ(Option (ULift.{u} (Fin 1)); S)) n).map (η.app ⟨M, hM⟩) ≫
            (twistedPullbackEvaluationIso l E b o q
              (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) hP t n).hom.app
                ((F l E b o q (projectiveLineCompactification S)).obj M) ≫
            (levelTwistedPullback l E (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) hP c n).map
              ((compactSupportEvaluationIso l E b o q (projectiveLineCompactification S) n).hom.app
                M) =
          ((adj n).unit.app ⟨_, hM.1 n⟩).hom ≫
            ((levelTwistedPullbackCtf l E (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) hP c n).map
              (α.hom.app ⟨_, hM.1 n⟩)).hom := by
  obtain
 ⟨κ, hκ⟩ := exists_towerDiagonalKernel_projectiveLine l E S k b o q hP c hc t adj
  have he : 𝟙 ℙ(Option (ULift.{u} (Fin 1)); S) ≫ ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S =
      ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S := Category.id_comp _
  refine ⟨towerKernelUnit l E (projectiveLineCompactification S) b o q t κ ≫
      Functor.whiskerLeft (inclusion l E b q _ ⋙ F l E b o q (projectiveLineCompactification S))
        (eqToHom (congrArg (fun f ↦ twistedPullback l E b o q f t) he)), fun n ↦ ?_⟩
  obtain ⟨κn, hκn, α, hα⟩ := hκ n
  exact ⟨α, fun M hM ↦ levelFormula_towerKernelUnit l E (projectiveLineCompactification S) b o q
    he hP t κ n κn hκn M hM _ ((hα M hM).trans (Category.assoc _ _ _).symm)⟩

end KernelUnit

/-- The diagonal unit `η : M ⟶ G (Rq_{*,•} M)` of the projective line on constructible towers,
relative to given level `n` adjunctions `adj n` between compact support and the twisted
pullback: at every level `n` there is an automorphism `α` of level `n` compact support such
that the level `n` of `η_M` is the unit of `adj n` followed by `G_n α`. -/
theorem exists_diagonalUnit_levelAutomorphism_projectiveLine (k : Type u) [Field k]
    [NeZero (l : k)] (b : SpTowerShriek.Base l E) (o : SpTowerShriek.Operations l E b)
    (q : Coordinates l E b) [S.Over (Spec (.of k))] [IsSeparated (S ↘ Spec (.of k))]
    [LocallyOfFiniteType (S ↘ Spec (.of k))] [QuasiCompact (S ↘ Spec (.of k))]
    (hP : IsUnit (l : Γ(ℙ(Option (ULift.{u} (Fin 1)); S), ⊤)))
    (c : Chern l E ℙ(Option (ULift.{u} (Fin 1)); S)) (hc : c.Normalized l E)
    (t : Twisting l E c)
    (adj : ∀ n : ℕ, projectiveLineLevelSupport l E S k b n ⊣
      levelTwistedPullbackCtf l E (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) hP c n) :
    ∃ η : inclusion l E b q ℙ(Option (ULift.{u} (Fin 1)); S) ⟶
        inclusion l E b q ℙ(Option (ULift.{u} (Fin 1)); S) ⋙
          F l E b o q (projectiveLineCompactification S) ⋙
            twistedPullback l E b o q (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) t,
      ∀ n : ℕ, ∃ α : projectiveLineLevelSupport l E S k b n ≅
          projectiveLineLevelSupport l E S k b n,
        ∀ (M : spDerivedCoefficientTowers l E ℙ(Option (ULift.{u} (Fin 1)); S)
            (q.abelian ℙ(Option (ULift.{u} (Fin 1)); S)))
          (hM : spConstructibleTorTowers l E ℙ(Option (ULift.{u} (Fin 1)); S)
            (q.abelian ℙ(Option (ULift.{u} (Fin 1)); S)) M),
          (spDerivedCoefficientEvaluation l E ℙ(Option (ULift.{u} (Fin 1)); S)
              (q.abelian ℙ(Option (ULift.{u} (Fin 1)); S)) n).map (η.app ⟨M, hM⟩) ≫
            (twistedPullbackEvaluationIso l E b o q
              (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) hP t n).hom.app
                ((F l E b o q (projectiveLineCompactification S)).obj M) ≫
            (levelTwistedPullback l E (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) hP c n).map
              ((compactSupportEvaluationIso l E b o q (projectiveLineCompactification S) n).hom.app
                M) =
          ((adj n).unit.app ⟨_, hM.1 n⟩).hom ≫
            ((levelTwistedPullbackCtf l E (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) hP c n).map
              (α.hom.app ⟨_, hM.1 n⟩)).hom :=
  exists_diagonalUnit_levelAutomorphism_projectiveLine_of_isIso_towerBaseChange l E S k b o q hP c
    hc t adj fun M hM ↦ isIso_towerBaseChange_projectiveLine l E b o S q M hM

/-- The diagonal unit `η : M ⟶ G (Rq_{*,•} M)` of the projective line on constructible towers:
at every level `n`, the level `n` of `η_M` is the unit of an adjunction between level `n`
compact support and the level `n` twisted pullback. -/
theorem exists_diagonalUnit_projectiveLine (k : Type u) [Field k] [NeZero (l : k)]
    (b : SpTowerShriek.Base l E) (o : SpTowerShriek.Operations l E b)
    (q : Coordinates l E b) [S.Over (Spec (.of k))] [IsSeparated (S ↘ Spec (.of k))]
    [LocallyOfFiniteType (S ↘ Spec (.of k))] [QuasiCompact (S ↘ Spec (.of k))]
    (hP : IsUnit (l : Γ(ℙ(Option (ULift.{u} (Fin 1)); S), ⊤)))
    (c : Chern l E ℙ(Option (ULift.{u} (Fin 1)); S)) (hc : c.Normalized l E)
    (t : Twisting l E c) :
    ∃ η : inclusion l E b q ℙ(Option (ULift.{u} (Fin 1)); S) ⟶
        inclusion l E b q ℙ(Option (ULift.{u} (Fin 1)); S) ⋙
          F l E b o q (projectiveLineCompactification S) ⋙
            twistedPullback l E b o q (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) t,
      ∀ n : ℕ, ∃ adj : projectiveLineLevelSupport l E S k b n ⊣
          levelTwistedPullbackCtf l E (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) hP c n,
        ∀ (M : spDerivedCoefficientTowers l E ℙ(Option (ULift.{u} (Fin 1)); S)
            (q.abelian ℙ(Option (ULift.{u} (Fin 1)); S)))
          (hM : spConstructibleTorTowers l E ℙ(Option (ULift.{u} (Fin 1)); S)
            (q.abelian ℙ(Option (ULift.{u} (Fin 1)); S)) M),
          (spDerivedCoefficientEvaluation l E ℙ(Option (ULift.{u} (Fin 1)); S)
              (q.abelian ℙ(Option (ULift.{u} (Fin 1)); S)) n).map (η.app ⟨M, hM⟩) ≫
            (twistedPullbackEvaluationIso l E b o q
              (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) hP t n).hom.app
                ((F l E b o q (projectiveLineCompactification S)).obj M) ≫
            (levelTwistedPullback l E (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) hP c n).map
              ((compactSupportEvaluationIso l E b o q (projectiveLineCompactification S) n).hom.app
                M) =
          (adj.unit.app ⟨_, hM.1 n⟩).hom := by
  obtain ⟨η, hη⟩ :=
    exists_diagonalUnit_levelAutomorphism_projectiveLine l E S k b o q hP c hc t
      fun n ↦ levelAdjunctionProjectiveLine l E S k b hP c n
  refine ⟨η, fun n ↦ ?_⟩
  obtain ⟨α, hα⟩ := hη n
  refine ⟨(levelAdjunctionProjectiveLine l E S k b hP c n).ofNatIsoLeft α, fun M hM ↦ ?_⟩
  rw [hα M hM]
  rfl

end ProjectiveLine

end AlgebraicGeometry.ProEtale.SpTowerCalculus
