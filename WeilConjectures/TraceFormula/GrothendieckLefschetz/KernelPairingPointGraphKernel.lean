/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.GrothendieckLefschetz.KernelPairing
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.PointTraceClassCoefficient
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.PointTraceClassIntegrand
public import WeilConjectures.SixFunctors.Etale.Derived.UpperShriekIsoOfIsoUnit
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.KernelPairingPointGraphKernelAbstract

/-!
# The pulled back kernel point of a graph on the point

Let `s = Spec Ω`, `q = a × a : X ×_s X ⟶ s ×_s s` and `θ` the kernel point of the graph
correspondence `(𝟙, 𝟙)` on `s` with coefficient `ψ`, for the cohomology `L = Ra_! K`. The pull
back `Lq^* θ` followed by the transpose of the Künneth map to the point is the pullback along
`X ×_s X ⟶ X ⟶ s` of the coevaluation `k : Λ_s ⟶ L ⊗ 𝔻L` of
`AlgebraicGeometry.Etale.CohomologicalCorrespondence.pointGraph_zigzag`, followed by the counits
`La^* L ⟶ La^* Ra_* K ⟶ K` and `La^* 𝔻L ⟶ La^* Ra_* 𝔻K ⟶ 𝔻K`
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.map_kernelPoint_pointGraph_comp_homEquiv_symm`).
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

attribute [local instance] _root_.DerivedCategory.braidedCategory' leftDerivedUpperStarMonoidal

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {Ω : Type u} [Field Ω]

namespace CohomologicalCorrespondence

variable {X : Scheme.{u}} {a : X ⟶ Spec (.of Ω)} [IsProper a]
  {K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}

variable [HasInvertibleExponent Λ (Spec (.of Ω))]

/-- **The pulled back kernel point of a graph on the point**: `Lq^* θ` followed by the transpose
of the Künneth map to the point is `Lq^* Λ ≅ Λ ≅ Lp₁^* La^* Λ`, the pullback of the coevaluation
`k : Λ ⟶ L ⊗ 𝔻L` of `pointGraph_zigzag`, the tensor comparisons, the identification
`Lp₁^* La^* ≅ Lp₂^* La^*` on the second factor and the counits
`La^* L ⟶ La^* Ra_* K ⟶ K`, `La^* 𝔻L ⟶ La^* Ra_* 𝔻K ⟶ 𝔻K`. -/
theorem map_kernelPoint_pointGraph_comp_homEquiv_symm
    (hL : constructibleFiniteTor (ModuleCat.{u + 1} Λ) (Spec (.of Ω))
      ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))
    (ψ : (L((𝟙 (Spec (.of Ω)))^*[ModuleCat.{u + 1} Λ])).obj ((R(a)_![ModuleCat.{u + 1} Λ]).obj K) ⟶
      (R(a)_![ModuleCat.{u + 1} Λ]).obj K) :
    (L((prodMapStructure a)^*[ModuleCat.{u + 1} Λ])).map
        ((graphOfLeftDerived (a := 𝟙 (Spec (.of Ω))) (𝟙 _) (Category.comp_id _) ψ).kernelPoint
          hL) ≫
      ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) (prodMapStructure a)).homEquiv
        _ _).symm (kunnethPushforwardMap a K) =
    (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) (prodMapStructure a)).hom ≫
      ε (L((pullback.fst a a)^*[ModuleCat.{u + 1} Λ])) ≫
      (L((pullback.fst a a)^*[ModuleCat.{u + 1} Λ])).map
        (ε (L((a)^*[ModuleCat.{u + 1} Λ])) ≫
          (L((a)^*[ModuleCat.{u + 1} Λ])).map
            (((pointGraph ψ).mate ≫ ((pointGraph ψ).verdierDualityIso hL).hom) ≫
              (pointDiagonalUpperShriekIso Λ Ω).hom.app
                (externalProduct (ModuleCat.{u + 1} Λ) (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω)))
                  ((R(a)_![ModuleCat.{u + 1} Λ]).obj K)
                  ((verdierDual Λ (𝟙 (Spec (.of Ω)))).obj
                    (op ((R(a)_![ModuleCat.{u + 1} Λ]).obj K)))) ≫
              (diagonalUpperStarExternalProductIso (𝟙 (Spec (.of Ω)))
                ((R(a)_![ModuleCat.{u + 1} Λ]).obj K)
                ((verdierDual Λ (𝟙 (Spec (.of Ω)))).obj
                  (op ((R(a)_![ModuleCat.{u + 1} Λ]).obj K)))).hom) ≫
          δ (L((a)^*[ModuleCat.{u + 1} Λ])) _ _) ≫
      δ (L((pullback.fst a a)^*[ModuleCat.{u + 1} Λ])) _ _ ≫
      _ ◁ ((derivedSquareUpperStarIso (ModuleCat.{u + 1} Λ)
        (IsPullback.of_hasPullback a a).flip.toCommSq).app
          ((verdierDual Λ (𝟙 (Spec (.of Ω)))).obj
            (op ((R(a)_![ModuleCat.{u + 1} Λ]).obj K)))).hom ≫
      (L((pullback.fst a a)^*[ModuleCat.{u + 1} Λ])).map
        ((L((a)^*[ModuleCat.{u + 1} Λ])).map
            ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) a).hom.app K) ≫
          (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) a).counit.app K) ▷ _ ≫
      _ ◁ (L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).map
        ((L((a)^*[ModuleCat.{u + 1} Λ])).map (verdierDualExchangeMap a K) ≫
          (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) a).counit.app
            ((verdierDual Λ a).obj (op K))) := by
  have hq : prodMapStructure a = (prodMapStructure a ≫
      pullback.fst (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω)))) ≫
      pullback.diagonal (𝟙 (Spec (.of Ω))) := by
    apply pullback.hom_ext <;> simp [pullback.condition]
  have hc : prodMapStructure a ≫ pullback.fst (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω))) =
      pullback.fst a a ≫ a := by simp
  refine MonoidalCategory.map_kernel_comp_homEquiv_symm_eq
    (Lδ := L((pullback.diagonal (𝟙 (Spec (.of Ω))))^*[ModuleCat.{u + 1} Λ]))
    (Lc := L((prodMapStructure a ≫
      pullback.fst (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω))))^*[ModuleCat.{u + 1} Λ]))
    (κ₁ := leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) (prodMapStructure a)
      (pullback.fst (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω)))))
    (κ₂ := leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) (prodMapStructure a)
      (pullback.snd (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω)))))
    (ν₁ := leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) (pullback.fst a a) a
      (prodMapStructure a ≫ pullback.fst (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω)))) (by simp))
    (ν₂ := leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) (pullback.snd a a) a
      (prodMapStructure a ≫ pullback.snd (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω)))) (by simp))
    (Φ := leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) _ _ _ hq)
    (Ψ := leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) (pullback.fst a a) a _ hc)
    (σ₁ := (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) (pullback.diagonal (𝟙 (Spec (.of Ω))))
        (pullback.fst (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω)))) (𝟙 _) (by simp)).inv.app _ ≫
      (leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) (Spec (.of Ω))).hom.app _)
    (σ₂ := (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) (pullback.diagonal (𝟙 (Spec (.of Ω))))
        (pullback.snd (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω)))) (𝟙 _) (by simp)).inv.app _ ≫
      (leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) (Spec (.of Ω))).hom.app _)
    (uδ := (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ)
      (pullback.diagonal (𝟙 (Spec (.of Ω))))).hom)
    (hρ := ?Hρ) (hk := ?Hk) (hΦ := ?HΦ) (hΨ := ?HΨ) (hu := ?Hu) (h₁ := ?H₁) (h₂ := ?H₂)
  all_goals (trace_state; sorry)

end CohomologicalCorrespondence

end AlgebraicGeometry.Etale
