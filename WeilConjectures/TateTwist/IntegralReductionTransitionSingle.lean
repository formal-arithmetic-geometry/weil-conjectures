/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TateTwist.IntegralReductionTransition

/-!
# The condensed transition of the reductions of the integral Tate twists, read on sheaves

Let `T = 𝒪_{E,X}(d)` and let `Φ_m` be the finite-coefficient comparison
`D(Mod (𝒪_E ⧸ ℓᵐ)_X) ⥤ D(X_proét, 𝒪_E ⧸ ℓᵐ)`, the derived functor of
`ProEtale.finiteCoefficientModEquivalence`. Through the identifications
`Φ_m(red_m T) ≅ Φ_m((Λ_m ⊗ T)[0]) ≅ Φ_m(Λ_m ⊗ T)[0]`, the condensed transition
`red_{n+1} T ⟶ Res(red_n T)` read through `Φ` is the transition of sheaves
`Λ_{n+1} ⊗ T ⟶ Res(Λ_n ⊗ T)` followed by the commutation of `Φ` with the restriction of scalars,
placed in degree zero
(`ProEtale.CondensedRing.finiteCoefficientDerivedEquivalence_map_transition_integralTateTwist`).

## Implementation details

The restriction of scalars of sheaves `Sheaf.restrictScalars` takes commutative rings, so that its
categories of sheaves of `ULift T`-modules are built on `CommRing.toRing (ULift.commRing T)`,
whereas `ProEtale.finiteCoefficientModEquivalence` uses `ULift.ring`. The derived restriction of
scalars is therefore written with the categories of `finiteCoefficientModEquivalence` given
explicitly: otherwise the kernel compares derived functors built on the two instances by unfolding
them, which costs more than 4 GB.
-/

@[expose] public section

universe u

open CategoryTheory Category

open scoped CategoryTheory.Obj CategoryTheory.Functor

/-- The bookkeeping behind
`ProEtale.CondensedRing.finiteCoefficientDerivedEquivalence_map_transition_integralTateTwist`.
Let `Φ_m = D(Φm_m)` be functors between derived categories induced by `Φm_m : A_m ⥤ B_m`, with
`α_m : s ⋙ Φ_m ≅ Φm_m ⋙ s` their commutations with the inclusions in degree zero, and let
`cI : D(cm) ⋙ Φ₁ ≅ Φ₀ ⋙ D(rs)` be induced by `e : cm ⋙ Φm₁ ≅ Φm₀ ⋙ rs` (`hcI`). If `u` is the
morphism `t[0]` of degree zero objects read through isomorphisms `a₁ ≫ b₁` and `a₀ ≫ b₀`, then
`Φ₁ u` read through `cI` and `α₀` is `(Φm₁ t ≫ e)[0]` read through `α₁`. -/
lemma CategoryTheory.Functor.map_comp_map_comp_eq_of_singleFunctor
    {A₁ A₀ B₁ B₀ M₁ M₀ P₁ P₀ : Type*} [Category* A₁] [Category* A₀] [Category* B₁]
    [Category* B₀] [Category* M₁] [Category* M₀] [Category* P₁] [Category* P₀]
    {Φm₁ : A₁ ⥤ B₁} {Φm₀ : A₀ ⥤ B₀} {cm : A₀ ⥤ A₁} {rs : B₀ ⥤ B₁}
    {Φ₁ : M₁ ⥤ P₁} {Φ₀ : M₀ ⥤ P₀} {Dc : M₀ ⥤ M₁} {Res : P₀ ⥤ P₁}
    {sA₁ : A₁ ⥤ M₁} {sA₀ : A₀ ⥤ M₀} {sB₁ : B₁ ⥤ P₁} {sB₀ : B₀ ⥤ P₀}
    (α₁ : sA₁ ⋙ Φ₁ ≅ Φm₁ ⋙ sB₁) (α₀ : sA₀ ⋙ Φ₀ ≅ Φm₀ ⋙ sB₀) (γ : sA₀ ⋙ Dc ≅ cm ⋙ sA₁)
    (ρ : sB₀ ⋙ Res ≅ rs ⋙ sB₁) (e : cm ⋙ Φm₁ ≅ Φm₀ ⋙ rs) (cI : Dc ⋙ Φ₁ ≅ Φ₀ ⋙ Res)
    (hcI : ∀ X, Φ₁.map (γ.inv.app X) ≫ cI.hom.app (sA₀.obj X) ≫ Res.map (α₀.hom.app X) ≫
      ρ.hom.app (Φm₀.obj X) = α₁.hom.app (cm.obj X) ≫ sB₁.map (e.hom.app X))
    {R₁ L₁ : M₁} {R₀ L₀ : M₀} {Q₁ : A₁} {Q₀ : A₀}
    (u : R₁ ⟶ Dc.obj R₀) (a₁ : R₁ ⟶ L₁) (b₁ : L₁ ⟶ sA₁.obj Q₁) (a₀ : R₀ ⟶ L₀)
    (b₀ : L₀ ⟶ sA₀.obj Q₀) (a₀' : L₀ ⟶ R₀) (b₀' : sA₀.obj Q₀ ⟶ L₀) (t : Q₁ ⟶ cm.obj Q₀)
    (ha : a₀' ≫ a₀ = 𝟙 _) (hb : b₀' ≫ b₀ = 𝟙 _)
    (hu : u = a₁ ≫ b₁ ≫ sA₁.map t ≫ γ.inv.app Q₀ ≫ Dc.map (b₀' ≫ a₀')) :
    Φ₁.map u ≫ cI.hom.app R₀ ≫ Res.map (Φ₀.map (a₀ ≫ b₀) ≫ α₀.hom.app Q₀) ≫
        ρ.hom.app (Φm₀.obj Q₀) =
      Φ₁.map (a₁ ≫ b₁) ≫ α₁.hom.app Q₁ ≫ sB₁.map (Φm₁.map t ≫ e.hom.app Q₀) := by
  have hc : ((b₀' ≫ a₀') ≫ a₀) ≫ b₀ = 𝟙 _ := by rw [assoc, assoc, reassoc_of% ha, hb]
  have h₁ := cI.hom.naturality (b₀' ≫ a₀')
  have h₂ := α₁.hom.naturality t
  simp only [Functor.comp_map, Functor.comp_obj] at h₁ h₂
  subst hu
  simp only [Functor.map_comp, assoc] at h₁ ⊢
  rw [reassoc_of% h₁, ← Res.map_comp_assoc, ← Res.map_comp_assoc, ← Res.map_comp_assoc,
    ← Φ₀.map_comp, ← Φ₀.map_comp, ← Φ₀.map_comp, hc, Φ₀.map_id, Res.map_id, id_comp,
    hcI Q₀, reassoc_of% h₂]

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [NeZero (ℓ : k)] (E : Type) [Field E]
  [Algebra E (PadicAlgCl ℓ)] [Algebra ℚ_[ℓ] E] [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)]
  [FiniteDimensional ℚ_[ℓ] E] (n : ℕ) (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom]
  [QuasiCompact X.hom] (d : ℕ)

/-- **The condensed transition of the reductions of `𝒪_{E,X}(d)`, read on sheaves.** Through
the identifications `Φ_m(red_m 𝒪_{E,X}(d)) ≅ Φ_m(Λ_m ⊗ 𝒪_{E,X}(d))[0]` of the flat integral Tate
twist, where `Φ_m` is the derived functor of `finiteCoefficientModEquivalence`, the condensed
transition `red_{n+1} 𝒪_{E,X}(d) ⟶ Res(red_n 𝒪_{E,X}(d))`, followed by the commutation of `Φ` with
the restriction of scalars, is the transition of sheaves
`Λ_{n+1} ⊗ 𝒪_{E,X}(d) ⟶ Res(Λ_n ⊗ 𝒪_{E,X}(d))` (`Mod.extendScalarsTransition`) read through
`Φ` and placed in degree zero. -/
theorem finiteCoefficientDerivedEquivalence_map_transition_integralTateTwist :
    (finiteCoefficientModEquivalence X.left
        (PadicAlgCl.integersModPow ℓ E (n + 1))).functor.mapDerivedCategory.map
        ((Mod.derivedExtendMapDerivedCategoryAdjunction
            (integersModPowTransition X.left ℓ E n)).unit.app
            ((boundedConstructible _).ι.obj
              ((boundedConstructibleIntegersModPowReduction X.left ℓ E (n + 1)).obj
                (integralTateTwistBoundedConstructible ℓ E X.hom d))) ≫
          (Mod.comap (integersModPowTransition X.left ℓ E n)).mapDerivedCategory.map
            ((boundedConstructibleIntegersModPowReductionTransitionIso ℓ E n X.left).hom.app
              (integralTateTwistBoundedConstructible ℓ E X.hom d))) ≫
      (Functor.mapDerivedCategorySquareIso (finiteCoefficientModEquivalenceComapIso X.left
        (PadicAlgCl.integersModPowTransition ℓ E n))).hom.app
        ((boundedConstructibleIntegersModPowReduction X.left ℓ E n ⋙ (boundedConstructible _).ι).obj
          (integralTateTwistBoundedConstructible ℓ E X.hom d)) ≫
      (@Functor.mapDerivedCategory (Sheaf (Scheme.ProEt.topology X.left)
          (ModuleCat.{u + 1} (ULift.{u + 1} (PadicAlgCl.integersModPow ℓ E n))))
          (ObjectProperty.FullSubcategory.category
            (Presheaf.IsSheaf (Scheme.ProEt.topology X.left))) _ _
        (Sheaf (Scheme.ProEt.topology X.left)
          (ModuleCat.{u + 1} (ULift.{u + 1} (PadicAlgCl.integersModPow ℓ E (n + 1)))))
          (ObjectProperty.FullSubcategory.category
            (Presheaf.IsSheaf (Scheme.ProEt.topology X.left))) _ _
        (Sheaf.restrictScalars (Scheme.ProEt.topology X.left)
          (RingHom.ulift.{u + 1, u + 1} (PadicAlgCl.integersModPowTransition ℓ E n))) _ _ _).map
        ((finiteCoefficientModEquivalence X.left
            (PadicAlgCl.integersModPow ℓ E n)).functor.mapDerivedCategory.map
            ((boundedConstructibleIntegersModPowReductionCompatibility X.left ℓ E n).hom.app
                (integralTateTwistBoundedConstructible ℓ E X.hom d) ≫
              (Functor.leftDerivedFunctorSingleFunctorIsoOfFlat _
                (isLocallyFree_integralTateTwistNat ℓ E X.hom d).flat).hom) ≫
          ((finiteCoefficientModEquivalence X.left
            (PadicAlgCl.integersModPow ℓ E n)).functor.mapDerivedCategorySingleFunctor 0).hom.app
            ((Mod.extendScalars (integersModPowReduction X.left ℓ E n)).obj
              (integralTateTwistNat X.left ℓ E d))) ≫
      (@Functor.mapDerivedCategorySingleFunctor (Sheaf (Scheme.ProEt.topology X.left)
          (ModuleCat.{u + 1} (ULift.{u + 1} (PadicAlgCl.integersModPow ℓ E n))))
          (ObjectProperty.FullSubcategory.category
            (Presheaf.IsSheaf (Scheme.ProEt.topology X.left))) _ _
        (Sheaf (Scheme.ProEt.topology X.left)
          (ModuleCat.{u + 1} (ULift.{u + 1} (PadicAlgCl.integersModPow ℓ E (n + 1)))))
          (ObjectProperty.FullSubcategory.category
            (Presheaf.IsSheaf (Scheme.ProEt.topology X.left))) _ _
        (Sheaf.restrictScalars (Scheme.ProEt.topology X.left)
          (RingHom.ulift.{u + 1, u + 1} (PadicAlgCl.integersModPowTransition ℓ E n))) _ _ _
          0).hom.app
        ((finiteCoefficientModEquivalence X.left (PadicAlgCl.integersModPow ℓ E n)).functor.obj
          ((Mod.extendScalars (integersModPowReduction X.left ℓ E n)).obj
            (integralTateTwistNat X.left ℓ E d))) =
    (finiteCoefficientModEquivalence X.left
        (PadicAlgCl.integersModPow ℓ E (n + 1))).functor.mapDerivedCategory.map
        ((boundedConstructibleIntegersModPowReductionCompatibility X.left ℓ E (n + 1)).hom.app
            (integralTateTwistBoundedConstructible ℓ E X.hom d) ≫
          (Functor.leftDerivedFunctorSingleFunctorIsoOfFlat _
            (isLocallyFree_integralTateTwistNat ℓ E X.hom d).flat).hom) ≫
      ((finiteCoefficientModEquivalence X.left
        (PadicAlgCl.integersModPow ℓ E (n + 1))).functor.mapDerivedCategorySingleFunctor 0).hom.app
        ((Mod.extendScalars (integersModPowReduction X.left ℓ E (n + 1))).obj
          (integralTateTwistNat X.left ℓ E d)) ≫
      (DerivedCategory.singleFunctor (Sheaf (Scheme.ProEt.topology X.left)
          (ModuleCat.{u + 1} (ULift.{u + 1} (PadicAlgCl.integersModPow ℓ E (n + 1))))) 0).map
        ((finiteCoefficientModEquivalence X.left
            (PadicAlgCl.integersModPow ℓ E (n + 1))).functor.map
          ((Mod.extendScalarsTransition _ _ _
            (integersModPowReduction_comp_integersModPowTransition X.left ℓ E n)).app
            (integralTateTwistNat X.left ℓ E d)) ≫
          (finiteCoefficientModEquivalenceComapIso X.left
            (PadicAlgCl.integersModPowTransition ℓ E n)).hom.app
            ((Mod.extendScalars (integersModPowReduction X.left ℓ E n)).obj
              (integralTateTwistNat X.left ℓ E d))) :=
  Functor.map_comp_map_comp_eq_of_singleFunctor _ _ _ _
    (finiteCoefficientModEquivalenceComapIso X.left (PadicAlgCl.integersModPowTransition ℓ E n))
    _ (Functor.map_inv_app_comp_mapDerivedCategorySquareIso_hom_app_singleFunctor _)
    _ _ _ _ _ _ _ _ (Iso.inv_hom_id_app _ _) (Iso.inv_hom_id _)
    (derivedExtendMapDerivedCategoryAdjunction_unit_app_comp_map_transitionIso ℓ E n X d)

end AlgebraicGeometry.ProEtale.CondensedRing
