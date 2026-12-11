/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityProjectiveLineKernelUnitLevels
public import WeilConjectures.AlgebraicGeometry.Etale.Origin.EtaleOriginDiagonalUnitComparison

/-!
# Level kernel units and the étale diagonal unit

Let `e : X ⟶ Y` have a compactification `c = (X ⟶[j] Z ⟶[p] Y)`, with `W = Z ×_Y X`, projections
`b : W ⟶ Z`, `a : W ⟶ X` and graph `Δ : X ⟶ W` of `j`. The level `n` kernel pre-unit of a level
`n` diagonal kernel `κ` is `K ⟶ j^* j_! K` followed by the level `n` diagonal unit
`j^* V ⟶ a_* a^* j^* V ⟶ a_* Δ_* Δ^* a^* j^* V ≅ a_* Δ_* Δ^* b^* V` at `V = j_! K` and by `κ`. We
show that the comparison `C` from étale to pro-étale constant coefficients `O_E/ℓ^{n+1}` carries
the étale diagonal unit to the level `n` diagonal unit.

## Main statements

* `AlgebraicGeometry.ProEtale.SpTowerCalculus.levelKernelPreUnit_eq`: the level `n` kernel pre-unit
  is the open unit followed by the level `n` diagonal unit and the kernel.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.map_etaleDiagonalUnit_comp_levelDiagonalUnitTail`:
  the comparison `C` carries the étale diagonal unit to the level `n` diagonal unit.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.levelKernelPreUnit_comp_projectiveLine`: for the
  projective line, the level `n` kernel pre-unit of a level kernel which is the comparison of an
  étale kernel `κ` is, up to the open unit and the commutations of `C` with pullbacks, the
  comparison of the étale kernel unit of `κ`.

## Implementation details

The diagram chase is done for abstract functors
(`CategoryTheory.NatTrans.comp_app_comp_eq_of_comparison`) and instantiated with
`transport_exact`: rewriting directly with lemmas elaborated in other files makes the kernel time
out.
-/

@[expose] public noncomputable section

set_option autoImplicit false

-- Reuse the inherited coefficient-universe sheafification, as `levelDiagonalUnitTail` does.
attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall

universe u

open CategoryTheory CategoryTheory.Limits

open scoped CategoryTheory.Functor

namespace CategoryTheory

variable {Tx Tw Ex Ew : Type*} [Category* Tx] [Category* Tw] [Category* Ex] [Category* Ew]

/-- Abstract form of the comparison of a kernel pre-unit with a kernel unit: if
`pre = u ≫ t_V ≫ κ_{b^* V}`, if `C` carries `e` to `t` through `φ` and `k` to `κ` through `τ`,
and if `e ≫ k = m`, then `pre ≫ Ft (b^* f ≫ φ_b⁻¹) = u ≫ j^* f ≫ φ⁻¹ ≫ C m ≫ τ`. -/
theorem NatTrans.comp_app_comp_eq_of_comparison {Tx' : Type*} [Category* Tx'] {CX : Ex ⥤ Tx}
    {CW : Ew ⥤ Tw} {j : Tx ⥤ Tx} {bP : Tx ⥤ Tw} {dΔ : Tw ⥤ Tx} {rΔ : Tx ⥤ Tx'} {ra : Tx' ⥤ Tx}
    {Ft : Tw ⥤ Tx} (t : j ⟶ bP ⋙ dΔ ⋙ rΔ ⋙ ra) (κ : dΔ ⋙ rΔ ⋙ ra ⟶ Ft) {lb : Ex ⥤ Ew}
    (φb : lb ⋙ CW ≅ CX ⋙ bP) {M E₁ E₂ E₃ : Ex} {V : Tx} {Q : Tx'} {R : Tx}
    (u : CX.obj M ⟶ j.obj V) (f : V ⟶ CX.obj M) (φ : CX.obj E₁ ≅ j.obj (CX.obj M))
    (e : E₁ ⟶ E₂) (p : CX.obj E₂ ⟶ ra.obj Q) (q : Q ⟶ rΔ.obj R)
    (φΔ : R ⟶ dΔ.obj (CW.obj (lb.obj M))) (k : E₂ ⟶ E₃)
    (τ : CX.obj E₃ ⟶ Ft.obj (CW.obj (lb.obj M))) {pre : CX.obj M ⟶ Ft.obj (bP.obj V)}
    {m : E₁ ⟶ E₃} (hpre : pre = u ≫ t.app V ≫ κ.app (bP.obj V)) (hm : e ≫ k = m)
    (he : CX.map e ≫ p ≫ ra.map q ≫ ra.map (rΔ.map (φΔ ≫ dΔ.map (φb.hom.app M))) =
      φ.hom ≫ t.app (CX.obj M))
    (hk : p ≫ ra.map q ≫ ra.map (rΔ.map φΔ) ≫ κ.app (CW.obj (lb.obj M)) = CX.map k ≫ τ) :
    pre ≫ Ft.map (bP.map f ≫ φb.inv.app M) = u ≫ j.map f ≫ φ.inv ≫ CX.map m ≫ τ := by
  subst hpre hm
  have n₁ := κ.naturality (bP.map f)
  have n₂ := t.naturality f
  have n₃ := κ.naturality (φb.hom.app M)
  have he' : t.app (CX.obj M) = φ.inv ≫ CX.map e ≫ p ≫ ra.map q ≫
      ra.map (rΔ.map φΔ) ≫ ra.map (rΔ.map (dΔ.map (φb.hom.app M))) := by
    rw [Iso.eq_inv_comp, ← he]
    simp
  dsimp at n₁ n₂ n₃
  simp only [Functor.map_comp, Category.assoc]
  rw [← reassoc_of% n₁, ← reassoc_of% n₂, he']
  simp only [Category.assoc]
  rw [reassoc_of% n₃, ← Ft.map_comp, Iso.hom_inv_id_app]
  simp only [Functor.comp_obj, Functor.map_id, Category.comp_id]
  rw [hk]

end CategoryTheory

namespace AlgebraicGeometry.ProEtale.SpTowerCalculus

open Scheme

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]
  {X Y : Scheme.{u}} {e : X ⟶ Y} (c : Compactification e)

/-- The level `n` kernel pre-unit is the open unit `K ⟶ j^* j_! K`, followed by the level `n`
diagonal unit at `j_! K` and by the kernel. -/
theorem levelKernelPreUnit_eq (b : SpTowerShriek.Base l E) (hX : IsUnit (l : Γ(X, ⊤)))
    (ch : SpTowerClasses.Chern l E X) (n : ℕ)
    (κ : levelKernelSource l E c n ⟶ levelKernelTarget l E c hX ch n)
    (K : proEtaleDerivedCategory X (SpTowerShriek.R l E n)) :
    levelKernelPreUnit l E c b hX ch n κ K =
      (SpTowerShriek.comparisonLevelOpenAdjunction l E b c.i n).unit.app K ≫
        (levelDiagonalUnitTail l E c n).app ((levelOpen l E c b n).obj K) ≫
        κ.app ((proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n)
          (pullback.fst c.g e)).obj ((levelOpen l E c b n).obj K)) := by
  have h := levelDiagonalUnitTail_app l E c n ((levelOpen l E c b n).obj K)
  rw [h]
  unfold levelKernelPreUnit
  rw [levelDiagonalUnit_eq]
  simp only [NatTrans.comp_app, Category.assoc]
  transport_rfl

set_option hygiene false in
/-- The étale coefficient category of finite `O_E/ℓ^{n+1}`-modules. -/
local notation "𝐌ₙ" => ModuleCat.{u + 1} (ULift.{u + 1, u} (SpTowerShriek.R l E n))

/-- The comparison `C` from étale to pro-étale constant coefficients `O_E/ℓ^{n+1}` carries the
étale diagonal unit `j^* V ⟶ a_* a^* j^* V ⟶ a_* Δ_* Δ^* a^* j^* V ≅ a_* Δ_* Δ^* b^* V` to the
level `n` diagonal unit, through the commutations of `C` with derived pullbacks and direct
images. -/
theorem map_etaleDiagonalUnit_comp_levelDiagonalUnitTail (b : SpTowerShriek.Base l E) (n : ℕ)
    (V : FiniteCoefficientEtaleDerivedCategory c.Z (ULift.{u + 1, u} (SpTowerShriek.R l E n))) :
    letI := b.finite n
    (finiteCoefficientIntrinsicDerivedComparison X (SpTowerShriek.R l E n)).map
        ((Etale.derivedUpperStarLowerStarAdjunction 𝐌ₙ (pullback.snd c.g e)).unit.app
            ((L(Etale.upperStar 𝐌ₙ c.i)).obj V) ≫
          (Etale.lowerStar 𝐌ₙ (pullback.snd c.g e)).rightDerivedFunctor.map
            ((Etale.derivedUpperStarLowerStarAdjunction 𝐌ₙ c.selfGraph).unit.app
              ((L(Etale.upperStar 𝐌ₙ (pullback.snd c.g e))).obj
                ((L(Etale.upperStar 𝐌ₙ c.i)).obj V))) ≫
          (Etale.lowerStar 𝐌ₙ (pullback.snd c.g e)).rightDerivedFunctor.map
            ((Etale.lowerStar 𝐌ₙ c.selfGraph).rightDerivedFunctor.map
              ((etaleDiagonalPullbackIso (SpTowerShriek.R l E n) c.selfGraph (pullback.snd c.g e)
                c.i (pullback.fst c.g e) (selfGraph_snd_comp_eq_selfGraph_fst c)).hom.app V))) ≫
      (finiteCoefficientIntrinsicDerivedComparisonPushforward (SpTowerShriek.R l E n)
          (pullback.snd c.g e)).app
        ((Etale.lowerStar 𝐌ₙ c.selfGraph).rightDerivedFunctor.obj
          ((L(Etale.upperStar 𝐌ₙ c.selfGraph)).obj
            ((L(Etale.upperStar 𝐌ₙ (pullback.fst c.g e))).obj V))) ≫
      (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
          (pullback.snd c.g e)).rightDerivedFunctor.map
        ((finiteCoefficientIntrinsicDerivedComparisonPushforward (SpTowerShriek.R l E n)
            c.selfGraph).app
          ((L(Etale.upperStar 𝐌ₙ c.selfGraph)).obj
            ((L(Etale.upperStar 𝐌ₙ (pullback.fst c.g e))).obj V))) ≫
      (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
          (pullback.snd c.g e)).rightDerivedFunctor.map
        ((proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
            c.selfGraph).rightDerivedFunctor.map
          ((finiteCoefficientIntrinsicDerivedComparisonPullbackIso (SpTowerShriek.R l E n)
              c.selfGraph).hom.app ((L(Etale.upperStar 𝐌ₙ (pullback.fst c.g e))).obj V) ≫
            (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) c.selfGraph).map
              ((finiteCoefficientIntrinsicDerivedComparisonPullbackIso (SpTowerShriek.R l E n)
                (pullback.fst c.g e)).hom.app V))) =
    (finiteCoefficientIntrinsicDerivedComparisonPullbackIso (SpTowerShriek.R l E n) c.i).hom.app
        V ≫
      (levelDiagonalUnitTail l E c n).app
        ((finiteCoefficientIntrinsicDerivedComparison c.Z (SpTowerShriek.R l E n)).obj V) := by
  have := b.finite n
  have key := map_etaleDiagonalUnit_comp_pushforward (SpTowerShriek.R l E n) c.selfGraph
    (pullback.snd c.g e) c.i (pullback.fst c.g e) (selfGraph_snd_comp_eq_selfGraph_fst c) V
  simp only [levelDiagonalUnitTail_app]
  transport_exact key


section ProjectiveLine

variable (S : Scheme.{u})

set_option hygiene false in
/-- The compactification `(𝟙, ℙ¹_S ⟶ S)` of the projective line. -/
local notation "𝐜" => projectiveLineCompactification S

set_option hygiene false in
/-- The fibre product `W = P ×_S P` of the projective line. -/
local notation "𝐖" => pullback (𝐜).g (𝟙 ℙ(Option (ULift.{u} (Fin 1)); S) ≫
  ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)

/-- **The level `n` kernel pre-unit of the projective line from an étale kernel.** Let `κn` be a
level `n` diagonal kernel of the projective line `P` which is the comparison of an étale kernel
`κ : Δ_* Δ^* ⟶ G` on `W = P ×_S P` up to `τ`, after the commutations of the comparison `C` with
`a_*`, `Δ_*` and `Δ^*`. Then for every étale complex `M` on `P` and every map
`f : j_! (C M) ⟶ C M`, the level `n` kernel pre-unit of `κn` at `C M`, followed by `f` and the
commutation of `C` with `b^*`, is the open unit followed by `f`, by `C (𝟙^* M ≅ M)` and by the
comparison of the étale kernel unit `M ⟶ a_* G (b^* M)` of `κ`, followed by `τ`. -/
theorem levelKernelPreUnit_comp_projectiveLine (b : SpTowerShriek.Base l E)
    (hP : IsUnit (l : Γ(ℙ(Option (ULift.{u} (Fin 1)); S), ⊤)))
    (ch : SpTowerClasses.Chern l E ℙ(Option (ULift.{u} (Fin 1)); S)) (n : ℕ)
    (κn : levelKernelSource l E 𝐜 n ⟶ levelKernelTarget l E 𝐜 hP ch n)
    {G : FiniteCoefficientEtaleDerivedCategory 𝐖 (ULift.{u + 1, u} (SpTowerShriek.R l E n)) ⥤
      FiniteCoefficientEtaleDerivedCategory 𝐖 (ULift.{u + 1, u} (SpTowerShriek.R l E n))}
    (κ : L(Etale.upperStar 𝐌ₙ (𝐜).selfGraph) ⋙
      (Etale.lowerStar 𝐌ₙ (𝐜).selfGraph).rightDerivedFunctor ⟶ G)
    (τ : letI := b.finite n
      G ⋙ (Etale.lowerStar 𝐌ₙ (pullback.snd (𝐜).g _)).rightDerivedFunctor ⋙
        finiteCoefficientIntrinsicDerivedComparison _ (SpTowerShriek.R l E n) ⟶
      finiteCoefficientIntrinsicDerivedComparison _ (SpTowerShriek.R l E n) ⋙
        levelKernelTarget l E 𝐜 hP ch n)
    (hκ : letI := b.finite n
      ∀ N, (finiteCoefficientIntrinsicDerivedComparisonPushforward (SpTowerShriek.R l E n)
          (pullback.snd (𝐜).g _)).app ((Etale.lowerStar 𝐌ₙ (𝐜).selfGraph).rightDerivedFunctor.obj
            ((L(Etale.upperStar 𝐌ₙ (𝐜).selfGraph)).obj N)) ≫
        (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
          (pullback.snd (𝐜).g _)).rightDerivedFunctor.map
          ((finiteCoefficientIntrinsicDerivedComparisonPushforward (SpTowerShriek.R l E n)
            (𝐜).selfGraph).app ((L(Etale.upperStar 𝐌ₙ (𝐜).selfGraph)).obj N)) ≫
        (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
          (pullback.snd (𝐜).g _)).rightDerivedFunctor.map
          ((proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
            (𝐜).selfGraph).rightDerivedFunctor.map
            ((finiteCoefficientIntrinsicDerivedComparisonPullbackIso (SpTowerShriek.R l E n)
              (𝐜).selfGraph).hom.app N)) ≫
        κn.app ((finiteCoefficientIntrinsicDerivedComparison _ (SpTowerShriek.R l E n)).obj N) =
      (finiteCoefficientIntrinsicDerivedComparison _ (SpTowerShriek.R l E n)).map
          ((Etale.lowerStar 𝐌ₙ (pullback.snd (𝐜).g _)).rightDerivedFunctor.map (κ.app N)) ≫
        τ.app N)
    (M : FiniteCoefficientEtaleDerivedCategory ℙ(Option (ULift.{u} (Fin 1)); S)
      (ULift.{u + 1, u} (SpTowerShriek.R l E n)))
    (f : letI := b.finite n
      (levelOpen l E 𝐜 b n).obj
        ((finiteCoefficientIntrinsicDerivedComparison _ (SpTowerShriek.R l E n)).obj M) ⟶
      (finiteCoefficientIntrinsicDerivedComparison _ (SpTowerShriek.R l E n)).obj M) :
    letI := b.finite n
    levelKernelPreUnit l E 𝐜 b hP ch n κn
        ((finiteCoefficientIntrinsicDerivedComparison _ (SpTowerShriek.R l E n)).obj M) ≫
      (levelKernelTarget l E 𝐜 hP ch n).map
        ((proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) (pullback.fst (𝐜).g _)).map
            f ≫
          (finiteCoefficientIntrinsicDerivedComparisonPullbackIso (SpTowerShriek.R l E n)
            (pullback.fst (𝐜).g _)).inv.app M) =
    (SpTowerShriek.comparisonLevelOpenAdjunction l E b (𝐜).i n).unit.app
        ((finiteCoefficientIntrinsicDerivedComparison _ (SpTowerShriek.R l E n)).obj M) ≫
      (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) (𝐜).i).map f ≫
      (finiteCoefficientIntrinsicDerivedComparisonPullbackIso (SpTowerShriek.R l E n)
        (𝐜).i).inv.app M ≫
      (finiteCoefficientIntrinsicDerivedComparison _ (SpTowerShriek.R l E n)).map
        ((Etale.leftDerivedUpperStarId 𝐌ₙ _).hom.app M ≫
          (Etale.derivedUpperStarLowerStarAdjunction 𝐌ₙ (pullback.snd (𝐜).g _)).homEquiv _ _
            ((Etale.derivedUpperStarLowerStarAdjunction 𝐌ₙ (𝐜).selfGraph).unit.app
                ((L(Etale.upperStar 𝐌ₙ (pullback.snd (𝐜).g _))).obj M) ≫
              (Etale.lowerStar 𝐌ₙ (𝐜).selfGraph).rightDerivedFunctor.map
                ((Etale.leftDerivedUpperStarSectionSquareIso 𝐌ₙ (pullback.snd (𝐜).g _)
                  (pullback.fst (𝐜).g _) (𝐜).selfGraph
                  ((𝐜).selfGraph_snd.trans (𝐜).selfGraph_fst.symm)).hom.app M) ≫
              κ.app ((L(Etale.upperStar 𝐌ₙ (pullback.fst (𝐜).g _))).obj M))) ≫
      τ.app ((L(Etale.upperStar 𝐌ₙ (pullback.fst (𝐜).g _))).obj M) := by
  have := b.finite n
  have h1 := levelKernelPreUnit_eq l E 𝐜 b hP ch n κn
    ((finiteCoefficientIntrinsicDerivedComparison _ (SpTowerShriek.R l E n)).obj M)
  have h2 := levelDiagonalUnitTail_naturality l E 𝐜 n f
  have h3 := map_etaleDiagonalUnit_comp_levelDiagonalUnitTail l E 𝐜 b n M
  have h4 := etaleDiagonalUnit_id_comp_kernel (SpTowerShriek.R l E n) (𝐜).selfGraph
    (pullback.snd (𝐜).g _) (pullback.fst (𝐜).g _) (selfGraph_snd_comp_eq_selfGraph_fst 𝐜)
    ((𝐜).selfGraph_snd.trans (𝐜).selfGraph_fst.symm) κ M
  have h5 := hκ ((L(Etale.upperStar 𝐌ₙ (pullback.fst (𝐜).g _))).obj M)
  have key := NatTrans.comp_app_comp_eq_of_comparison (levelDiagonalUnitTail l E 𝐜 n) κn
    (finiteCoefficientIntrinsicDerivedComparisonPullbackIso (SpTowerShriek.R l E n)
      (pullback.fst (𝐜).g _))
    ((SpTowerShriek.comparisonLevelOpenAdjunction l E b (𝐜).i n).unit.app
      ((finiteCoefficientIntrinsicDerivedComparison _ (SpTowerShriek.R l E n)).obj M)) f
    ((finiteCoefficientIntrinsicDerivedComparisonPullbackIso (SpTowerShriek.R l E n)
      (𝐜).i).app M)
    ((Etale.derivedUpperStarLowerStarAdjunction 𝐌ₙ (pullback.snd (𝐜).g _)).unit.app
        ((L(Etale.upperStar 𝐌ₙ (𝐜).i)).obj M) ≫
      (Etale.lowerStar 𝐌ₙ (pullback.snd (𝐜).g _)).rightDerivedFunctor.map
        ((Etale.derivedUpperStarLowerStarAdjunction 𝐌ₙ (𝐜).selfGraph).unit.app
          ((L(Etale.upperStar 𝐌ₙ (pullback.snd (𝐜).g _))).obj
            ((L(Etale.upperStar 𝐌ₙ (𝐜).i)).obj M))) ≫
      (Etale.lowerStar 𝐌ₙ (pullback.snd (𝐜).g _)).rightDerivedFunctor.map
        ((Etale.lowerStar 𝐌ₙ (𝐜).selfGraph).rightDerivedFunctor.map
          ((etaleDiagonalPullbackIso (SpTowerShriek.R l E n) (𝐜).selfGraph (pullback.snd (𝐜).g _)
            (𝐜).i (pullback.fst (𝐜).g _) (selfGraph_snd_comp_eq_selfGraph_fst 𝐜)).hom.app M)))
    ((finiteCoefficientIntrinsicDerivedComparisonPushforward (SpTowerShriek.R l E n)
      (pullback.snd (𝐜).g _)).app ((Etale.lowerStar 𝐌ₙ (𝐜).selfGraph).rightDerivedFunctor.obj
        ((L(Etale.upperStar 𝐌ₙ (𝐜).selfGraph)).obj
          ((L(Etale.upperStar 𝐌ₙ (pullback.fst (𝐜).g _))).obj M))))
    ((finiteCoefficientIntrinsicDerivedComparisonPushforward (SpTowerShriek.R l E n)
      (𝐜).selfGraph).app ((L(Etale.upperStar 𝐌ₙ (𝐜).selfGraph)).obj
        ((L(Etale.upperStar 𝐌ₙ (pullback.fst (𝐜).g _))).obj M)))
    ((finiteCoefficientIntrinsicDerivedComparisonPullbackIso (SpTowerShriek.R l E n)
      (𝐜).selfGraph).hom.app ((L(Etale.upperStar 𝐌ₙ (pullback.fst (𝐜).g _))).obj M))
    ((Etale.lowerStar 𝐌ₙ (pullback.snd (𝐜).g _)).rightDerivedFunctor.map
      (κ.app ((L(Etale.upperStar 𝐌ₙ (pullback.fst (𝐜).g _))).obj M)))
    (τ.app ((L(Etale.upperStar 𝐌ₙ (pullback.fst (𝐜).g _))).obj M))
    (pre := levelKernelPreUnit l E 𝐜 b hP ch n κn
        ((finiteCoefficientIntrinsicDerivedComparison _ (SpTowerShriek.R l E n)).obj M))
    (m := (Etale.leftDerivedUpperStarId 𝐌ₙ _).hom.app M ≫
          (Etale.derivedUpperStarLowerStarAdjunction 𝐌ₙ (pullback.snd (𝐜).g _)).homEquiv _ _
            ((Etale.derivedUpperStarLowerStarAdjunction 𝐌ₙ (𝐜).selfGraph).unit.app
                ((L(Etale.upperStar 𝐌ₙ (pullback.snd (𝐜).g _))).obj M) ≫
              (Etale.lowerStar 𝐌ₙ (𝐜).selfGraph).rightDerivedFunctor.map
                ((Etale.leftDerivedUpperStarSectionSquareIso 𝐌ₙ (pullback.snd (𝐜).g _)
                  (pullback.fst (𝐜).g _) (𝐜).selfGraph
                  ((𝐜).selfGraph_snd.trans (𝐜).selfGraph_fst.symm)).hom.app M) ≫
              κ.app ((L(Etale.upperStar 𝐌ₙ (pullback.fst (𝐜).g _))).obj M)))
    (by transport_exact h1) (by transport_exact h4) (by transport_exact h3) (by transport_exact h5)
  transport_exact key

end ProjectiveLine

end AlgebraicGeometry.ProEtale.SpTowerCalculus
