/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityProjectiveLineDiagonalUnit
public import WeilConjectures.AlgebraicGeometry.SpTowerCalculus.CoefficientTowerIdentity
public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerFiniteProperProjection

/-!
# The levels of the shifted Tate line are constructible of finite Tor dimension

For a scheme `T` on which `ℓ` is invertible and a Chern datum `c` on `T`, level `n` of the
extension by zero along the identity of the shifted Tate line `line l E c ⟦2⟧` is constructible
of finite Tor dimension.

## Main statements

* `AlgebraicGeometry.ProEtale.SpTowerCalculus.spFiniteConstructibleTor_evaluation_openD_line`:
  level `n` of the Tate line shifted by two is constructible of finite Tor dimension.
* `SpTowerCalculus.isIso_finiteProperMap_projectiveLine_of_levelTensorCompatible`: the level
  `n` projection formula for the projective line, assuming the compatibility
  `SpTowerProjection.LevelTensorCompatible`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory

namespace AlgebraicGeometry.ProEtale.SpTowerCalculus

open Scheme SpTowerClasses

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]

/-- Level `n` of the extension by zero along the identity of the shifted Tate line is the
comparison of the shifted étale Tate object `Λ(1)[2]`, `Λ = O_E/ℓ^{n+1}`, on a scheme where `ℓ`
is invertible, for a normalized Kummer class of `Λ`. -/
theorem nonempty_finiteCoefficientIntrinsicDerivedComparison_tateObject_iso
    (b : SpTowerShriek.Base l E) (o : SpTowerShriek.Operations l E b) {T : Scheme.{u}}
    (hT : IsUnit (l : Γ(T, ⊤))) (c : Chern l E T) (n : ℕ)
    [Etale.HasKummerClass (ULift.{u + 1} (SpTowerShriek.R l E n))]
    [Etale.HasKummerClass.IsNormalized (ULift.{u + 1} (SpTowerShriek.R l E n))]
    [HasInvertibleExponent (ULift.{u + 1} (SpTowerShriek.R l E n)) T] :
    Nonempty ((finiteCoefficientIntrinsicDerivedComparison T (SpTowerShriek.R l E n)).obj
        ((Etale.tateObject (ULift.{u + 1} (SpTowerShriek.R l E n)) T 1)⟦(2 : ℤ)⟧) ≅
      (SpTowerShriek.Ev l E T n).obj
        ((SpTowerShriek.openD l E b (o.openOp (𝟙 T))).obj ((line l E c)⟦(2 : ℤ)⟧))) := by
  let A := SpTowerShriek.R l E n
  let Λ := ULift.{u + 1, u} A
  let N := l ^ (n + 1)
  have hN : 0 < N := pow_pos (Fact.out : l.Prime).pos _
  have hΛ : (N : Λ) = 0 := SpTowerP1.levelAnnihilates l E n
  have hTN : IsUnit (N : Γ(T, ⊤)) := by simpa [N] using hT.pow (n + 1)
  let Tl := Scheme.finiteEtaleTateLine T N Λ hΛ
  obtain ⟨e⟩ := Etale.nonempty_normalizedTateLineComparison Λ N hN hΛ T hTN
  let CP := finiteCoefficientIntrinsicComparison T A
  let eL : CP.obj Tl ≅ (SpTowerShriek.ev l E T n).obj (lineModule l E c) :=
    (SpTowerP1.finiteP1CoefficientCoordinates l E n T hTN).line ≪≫
      (lineEvaluation l E c n).symm
  exact ⟨CP.mapDerivedCategory.mapIso ((shiftFunctor _ (2 : ℤ)).mapIso e) ≪≫
    (CP.mapDerivedCategory.commShiftIso (2 : ℤ)).app _ ≪≫
    (shiftFunctor _ (2 : ℤ)).mapIso
      ((CP.mapDerivedCategorySingleFunctor 0).app Tl ≪≫
        (DerivedCategory.singleFunctor _ 0).mapIso eL ≪≫
        ((SpTowerShriek.ev l E T n).mapDerivedCategorySingleFunctor 0).symm.app
          (lineModule l E c)) ≪≫
    ((SpTowerShriek.Ev l E T n).commShiftIso (2 : ℤ)).symm.app (line l E c) ≪≫
    (SpTowerShriek.Ev l E T n).mapIso ((openDIdIso l E b o T).app _).symm⟩

/-- Level `n` of the extension by zero along the identity of the shifted Tate line is
constructible of finite Tor dimension, on a scheme where `ℓ` is invertible. -/
theorem spFiniteConstructibleTor_evaluation_openD_line (b : SpTowerShriek.Base l E)
    (o : SpTowerShriek.Operations l E b) {T : Scheme.{u}} (hT : IsUnit (l : Γ(T, ⊤)))
    (c : Chern l E T) (n : ℕ) :
    spFiniteConstructibleTor T (SpTowerShriek.R l E n)
      ((SpTowerShriek.Ev l E T n).obj
        ((SpTowerShriek.openD l E b (o.openOp (𝟙 T))).obj ((line l E c)⟦(2 : ℤ)⟧))) := by
  let A := SpTowerShriek.R l E n
  let Λ := ULift.{u + 1, u} A
  let N := l ^ (n + 1)
  have hN : 0 < N := pow_pos (Fact.out : l.Prime).pos _
  have hΛ : (N : Λ) = 0 := SpTowerP1.levelAnnihilates l E n
  have hTN : IsUnit (N : Γ(T, ⊤)) := by simpa [N] using hT.pow (n + 1)
  have : HasInvertibleExponent Λ T := ⟨N, hN, hΛ, hTN⟩
  have : NeZero (ringChar Λ) := ⟨CharP.ringChar_ne_zero_of_finite Λ⟩
  let : Etale.HasKummerClass Λ := Etale.hasKummerClass Λ
  have : Etale.HasKummerClass.IsNormalized Λ := Etale.hasKummerClass_isNormalized Λ
  obtain ⟨e⟩ := nonempty_finiteCoefficientIntrinsicDerivedComparison_tateObject_iso l E b o hT c n
  exact spFiniteConstructibleTor_of_iso A e
    (spFiniteConstructibleTor_finiteCoefficientIntrinsicDerivedComparison T A
      (Etale.DerivedCategory.boundedConstructibleFiniteTor.shift
        (Etale.boundedConstructibleFiniteTor_tateObject Λ T 1) 2))

/-- **Projection formula at level `n`** for the projective line `q : P = ℙ¹_S ⟶ S` and the Tate
line: the finite proper projection map `Rq_*(O(1)[2]) ⊗ X_n ⟶ Rq_*(O(1)[2] ⊗ q^* X_n)` is
invertible if the level `n` of `X` is constructible of finite Tor dimension, provided the level
`n` tensor/pullback comparison of the geometry of `q` is compatible with the pro-étale one
(`SpTowerProjection.LevelTensorCompatible`). -/
theorem isIso_finiteProperMap_projectiveLine_of_levelTensorCompatible (S : Scheme.{u})
    (k : Type u) [Field k] [NeZero (l : k)] (b : SpTowerShriek.Base l E)
    (o : SpTowerShriek.Operations l E b)
    [S.Over (Spec (.of k))] [IsSeparated (S ↘ Spec (.of k))]
    [LocallyOfFiniteType (S ↘ Spec (.of k))] [QuasiCompact (S ↘ Spec (.of k))]
    (hP : IsUnit (l : Γ(ℙ(Option (ULift.{u} (Fin 1)); S), ⊤)))
    (c : Chern l E ℙ(Option (ULift.{u} (Fin 1)); S)) (n : ℕ) (X : SpTowerShriek.D l E S)
    (hX : spFiniteConstructibleTor S (SpTowerShriek.R l E n) ((SpTowerShriek.Ev l E S n).obj X))
    (hT : SpTowerProjection.LevelTensorCompatible l E b
      (o.geometry (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)) n) :
    IsIso (SpTowerProjection.finiteProperMap l E b
      (o.geometry (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)) n
      ((SpTowerShriek.openD l E b (o.openOp (𝟙 ℙ(Option (ULift.{u} (Fin 1)); S)))).obj
        ((line l E c)⟦(2 : ℤ)⟧)) X) :=
  SpTowerProjection.isIso_finiteProperMap_of_levelTensorCompatible l E b _ n hT _ X
    (spFiniteConstructibleTor_evaluation_openD_line l E b o hP c n) hX

end AlgebraicGeometry.ProEtale.SpTowerCalculus
