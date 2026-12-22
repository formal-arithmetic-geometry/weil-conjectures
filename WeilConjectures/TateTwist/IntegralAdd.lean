/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.ChangeOfRingsMonoidal
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.ModEquivalenceMonoidal
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.UpperStarTensor
public import WeilConjectures.TateTwist.EtaleTateSheafPowAdd
public import WeilConjectures.TateTwist.IntegralReduction

/-!
# Additivity of the integral and étale Tate twists of nonnegative weight

The integral Tate twists `𝒪_{E,X}(d) = 𝒪_{E,X}(1)^{⊗ d}` (`ProEtale.integralTateTwistNat`) and the
tensor powers `Λ_X(1)^{⊗ d}` of the étale Tate sheaf (`Etale.tateSheafPow`), `d ∈ ℕ`, are both
defined by the recursion `P 0 = 𝟙`, `P (d + 1) = P d ⊗ P 1`. This file constructs the
identifications `P d ⊗ P e ≅ P (d + e)`, by induction on `e` with the right unitor and the
associators (`ProEtale.integralTateTwistNatAddIso`, `Etale.tateSheafPowAddIso`), and shows that
the reduction modulo `ℓⁿ` of the first, read as a pro-étale sheaf of `Λ`-modules,
`Λ = 𝒪_E ⧸ ℓⁿ`, is `ν^*` of the second
(`ProEtale.finiteCoefficientModEquivalence_map_extendScalars_map_integralTateTwistNatAddIso`).

The latter is a formal consequence of the monoidality of the functors involved: extension of
scalars, the comparison `Φ` of module objects with pro-étale sheaves of modules, and `ν^*`. For
`Φ`, we use its section-normalized monoidal structure (`ProEtale.canonicalFiniteCoefficientTensor`),
whose tensor maps are the isomorphisms `ProEtale.finiteCoefficientModEquivalenceTensorIso`, and
whose unit map is `ProEtale.finiteCoefficientModEquivalenceUnitIso`
(`ProEtale.η_eq_finiteCoefficientModEquivalenceUnitIso_hom`) since the latter is compatible with
the right unitors (`ProEtale.finiteCoefficientModEquivalence_map_rightUnitor_hom`).
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace CategoryTheory.Functor

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [MonoidalCategory C]
  [MonoidalCategory D] [MonoidalCategory E] (G : C ⥤ E) (H : D ⥤ E) [G.Monoidal] [H.Monoidal]

/-- For monoidal functors `G` and `H` and `r : G A ⟶ H A'`, the image under `G` of the right
unitor of `A`, followed by `r`, is `r ⊗ (η ≫ ε)` conjugated by the tensor maps, followed by the
image under `H` of the right unitor of `A'`. -/
lemma map_rightUnitor_hom_comp_eq {A : C} {A' : D} (r : G.obj A ⟶ H.obj A') :
    G.map (ρ_ A).hom ≫ r =
      δ G A (𝟙_ C) ≫ (r ⊗ₘ (η G ≫ ε H)) ≫ μ H A' (𝟙_ D) ≫ H.map (ρ_ A').hom := by
  simp only [MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← LaxMonoidal.right_unitality, ← whisker_exchange_assoc, rightUnitor_naturality,
    OplaxMonoidal.right_unitality_hom_assoc]

/-- Let `G` and `H` be monoidal functors, and `add : A ⊗ B ⟶ AB`, `add' : A' ⊗ B' ⟶ AB'` be
compatible, through the tensor maps, with morphisms `G A ⟶ H A'`, `G B ⟶ H B'` and
`G AB ⟶ H AB'`. Then, for `r : G T ⟶ H L`, the morphisms `A ⊗ (B ⊗ T) ⟶ AB ⊗ T` and
`A' ⊗ (B' ⊗ L) ⟶ AB' ⊗ L` given by the associators followed by `add` and `add'` are compatible
with the morphisms `G (B ⊗ T) ⟶ H (B' ⊗ L)` and `G (AB ⊗ T) ⟶ H (AB' ⊗ L)` induced by `r`. -/
lemma map_associator_inv_comp_whiskerRight_comp_eq {A B AB T : C} {A' B' AB' L : D}
    (add : A ⊗ B ⟶ AB) (add' : A' ⊗ B' ⟶ AB') (rA : G.obj A ⟶ H.obj A')
    (rB : G.obj B ⟶ H.obj B') (rAB : G.obj AB ⟶ H.obj AB') (r : G.obj T ⟶ H.obj L)
    (h : G.map add ≫ rAB = δ G A B ≫ (rA ⊗ₘ rB) ≫ μ H A' B' ≫ H.map add') :
    G.map ((α_ A B T).inv ≫ add ▷ T) ≫ δ G AB T ≫ (rAB ⊗ₘ r) ≫ μ H AB' L =
      δ G A (B ⊗ T) ≫ (rA ⊗ₘ (δ G B T ≫ (rB ⊗ₘ r) ≫ μ H B' L)) ≫ μ H A' (B' ⊗ L) ≫
        H.map ((α_ A' B' L).inv ≫ add' ▷ L) := by
  rw [G.map_comp, Category.assoc, ← δ_natural_left_assoc, MonoidalCategory.tensorHom_def_assoc,
    ← comp_whiskerRight_assoc, h]
  simp only [comp_whiskerRight, Category.assoc]
  rw [← OplaxMonoidal.associativity_inv_assoc]
  simp only [MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    H.map_comp]
  rw [LaxMonoidal.associativity_inv_assoc, ← μ_natural_left,
    ← whisker_exchange_assoc (H.map add') r, ← whisker_exchange_assoc (μ H A' B') r]
  simp only [comp_whiskerRight, Category.assoc]
  congr 1
  rw [associator_inv_naturality_right_assoc, associator_inv_naturality_middle_assoc,
    ← whisker_exchange_assoc rA (δ G B T), associator_inv_naturality_left_assoc]

end CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale

open Scheme

/-! ### The monoidal structure of the finite-coefficient comparison -/

section FiniteCoefficient

variable (X : Scheme.{u}) (T : Type) [TopologicalSpace T] [CommRing T] [IsTopologicalRing T]
  [DiscreteTopology T] [Finite T]

/-- For a section-normalized monoidal structure on the finite-coefficient comparison `Φ`
(`canonicalFiniteCoefficientTensor`), the tensor maps `δ` are the tensor isomorphisms
`finiteCoefficientModEquivalenceTensorIso`. -/
lemma δ_eq_finiteCoefficientModEquivalenceTensorIso_hom
    (m : (finiteCoefficientModEquivalence X T).functor.Monoidal)
    (hm : CanonicalFiniteTensorNormalized T X m)
    (M N : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.continuousMapRingObj T) X)) :
    letI := m
    δ (finiteCoefficientModEquivalence X T).functor M N =
      ((finiteCoefficientModEquivalenceTensorIso X T).hom.app M).app N := by
  let := m
  rw [← cancel_epi (μ (finiteCoefficientModEquivalence X T).functor M N),
    Functor.Monoidal.μ_δ, μ_eq_finiteCoefficientModEquivalenceTensorIso_inv T X m hm,
    Iso.inv_hom_id_app_app]
  rfl

/-- For a section-normalized monoidal structure on the finite-coefficient comparison `Φ`
(`canonicalFiniteCoefficientTensor`), the unit map `η` is the unit isomorphism
`finiteCoefficientModEquivalenceUnitIso`. -/
lemma η_eq_finiteCoefficientModEquivalenceUnitIso_hom
    (m : (finiteCoefficientModEquivalence X T).functor.Monoidal)
    (hm : CanonicalFiniteTensorNormalized T X m) :
    letI := m
    η (finiteCoefficientModEquivalence X T).functor =
      (finiteCoefficientModEquivalenceUnitIso X T).hom := by
  let := m
  let u := finiteCoefficientModEquivalenceUnitIso X T
  have h₁ := Functor.OplaxMonoidal.right_unitality_hom (finiteCoefficientModEquivalence X T).functor
    (𝟙_ _)
  rw [finiteCoefficientModEquivalence_map_rightUnitor_hom, Functor.TensorIso.iso, Iso.app_hom,
    Iso.app_hom,
    δ_eq_finiteCoefficientModEquivalenceTensorIso_hom X T m hm, cancel_epi,
    cancel_mono] at h₁
  have h₂ := whisker_exchange u.hom (η (finiteCoefficientModEquivalence X T).functor)
  rw [h₁, whisker_exchange, cancel_epi] at h₂
  calc η (finiteCoefficientModEquivalence X T).functor
      = (λ_ _).inv ≫ 𝟙_ _ ◁ η (finiteCoefficientModEquivalence X T).functor ≫ (λ_ _).hom := by
        rw [leftUnitor_naturality, Iso.inv_hom_id_assoc]
    _ = u.hom := by rw [← h₂, leftUnitor_naturality, Iso.inv_hom_id_assoc]


end FiniteCoefficient

/-! ### The additivity of the integral Tate twists -/

variable (X : Scheme.{u}) (ℓ : ℕ) [Fact ℓ.Prime] (E : Type) [Field E] [Algebra E (PadicAlgCl ℓ)]
  [Algebra ℚ_[ℓ] E] [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)]

/-- The additivity `𝒪_{E,X}(d) ⊗ 𝒪_{E,X}(e) ≅ 𝒪_{E,X}(d + e)` of the integral Tate twists of
nonnegative weight: the right unitor for `e = 0`, and for `e + 1` the associator followed by the
identification for `e`. -/
noncomputable def integralTateTwistNatAddIso (d : ℕ) :
    (e : ℕ) → integralTateTwistNat X ℓ E d ⊗ integralTateTwistNat X ℓ E e ≅
      integralTateTwistNat X ℓ E (d + e)
  | 0 => ρ_ _
  | e + 1 => (α_ _ _ _).symm ≪≫ whiskerRightIso (integralTateTwistNatAddIso d e) _

lemma integralTateTwistNatAddIso_zero (d : ℕ) :
    integralTateTwistNatAddIso X ℓ E d 0 = ρ_ _ := rfl

lemma integralTateTwistNatAddIso_succ (d e : ℕ) :
    integralTateTwistNatAddIso X ℓ E d (e + 1) =
      (α_ _ _ _).symm ≪≫ whiskerRightIso (integralTateTwistNatAddIso X ℓ E d e) _ := rfl

end AlgebraicGeometry.ProEtale

namespace AlgebraicGeometry.ProEtale

open Scheme CondensedRing

variable (ℓ : ℕ) [Fact ℓ.Prime] (E : Type) [Field E] [Algebra E (PadicAlgCl ℓ)] [Algebra ℚ_[ℓ] E]
  [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)] [FiniteDimensional ℚ_[ℓ] E] (n : ℕ)
  {k : Type u} [Field k] [NeZero (ℓ : k)] {X : Scheme.{u}}

/-- **The reduction of the additivity of the integral Tate twists.** Through the reductions
`Φ(Λ_X ⊗_{𝒪_{E,X}} 𝒪_{E,X}(d)) ≅ ν^*(Λ_X(1)^{⊗ d})`
(`finiteCoefficientModEquivalenceExtendScalarsIntegralTateTwistNatIso`) and the tensor maps of
extension of scalars, of `Φ` and of `ν^*`, the reduction modulo `ℓⁿ` of the additivity
`𝒪_{E,X}(d) ⊗ 𝒪_{E,X}(e) ≅ 𝒪_{E,X}(d + e)` is `ν^*` of the additivity
`Λ_X(1)^{⊗ d} ⊗ Λ_X(1)^{⊗ e} ≅ Λ_X(1)^{⊗ (d + e)}`, `Λ = 𝒪_E ⧸ ℓⁿ`. -/
theorem finiteCoefficientModEquivalence_map_extendScalars_map_integralTateTwistNatAddIso
    (f : X ⟶ Spec (.of k)) (d e : ℕ) :
    letI := Mod.extendScalarsMonoidal (integersModPowReduction X ℓ E n)
    (finiteCoefficientModEquivalence X (PadicAlgCl.integersModPow ℓ E n)).functor.map
        ((Mod.extendScalars (integersModPowReduction X ℓ E n)).map
          (integralTateTwistNatAddIso X ℓ E d e).hom) ≫
      (finiteCoefficientModEquivalenceExtendScalarsIntegralTateTwistNatIso ℓ E n f (d + e)).hom =
    (finiteCoefficientModEquivalence X (PadicAlgCl.integersModPow ℓ E n)).functor.map
        (Functor.Monoidal.μIso (Mod.extendScalars (integersModPowReduction X ℓ E n)) _ _).inv ≫
      ((finiteCoefficientModEquivalenceTensorIso X _).hom.app _).app _ ≫
      ((finiteCoefficientModEquivalenceExtendScalarsIntegralTateTwistNatIso ℓ E n f d).hom ⊗ₘ
        (finiteCoefficientModEquivalenceExtendScalarsIntegralTateTwistNatIso ℓ E n f e).hom) ≫
      (Functor.Monoidal.μIso ν^*(X)[ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)] _ _).hom ≫
      ν^*(X)[ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)].map
        (Etale.tateSheafPowAddIso (integersModPowCoeff.{u} ℓ E n) X d e).hom := by
  let := Mod.extendScalarsMonoidal (integersModPowReduction X ℓ E n)
  obtain ⟨m, hm, -⟩ := canonicalFiniteCoefficientTensor (PadicAlgCl.integersModPow ℓ E n) X
  let := m
  let G := Mod.extendScalars (integersModPowReduction X ℓ E n) ⋙
    (finiteCoefficientModEquivalence X (PadicAlgCl.integersModPow ℓ E n)).functor
  let H := ν^*(X)[ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)]
  let r := finiteCoefficientModEquivalenceExtendScalarsIntegralTateTwistNatIso ℓ E n f
  let r₁ := finiteCoefficientModEquivalenceExtendScalarsIntegralTateTwistOneIso ℓ E n f
  have hδ : ∀ A B, (finiteCoefficientModEquivalence X _).functor.map
      (@Functor.Monoidal.μIso _ _ _ _ _ _ (Mod.extendScalars (integersModPowReduction X ℓ E n))
        (Mod.extendScalarsMonoidal (integersModPowReduction X ℓ E n)) A B).inv ≫
      ((finiteCoefficientModEquivalenceTensorIso X _).hom.app _).app _ = δ G A B := by
    intro A B
    rw [Functor.OplaxMonoidal.comp_δ, δ_eq_finiteCoefficientModEquivalenceTensorIso_hom _ _ m hm]
    rfl
  have hr₀ : (r 0).hom = η G ≫ ε H := by
    rw [Functor.OplaxMonoidal.comp_η, η_eq_finiteCoefficientModEquivalenceUnitIso_hom _ _ m hm]
    rfl
  have hr : ∀ d, (r (d + 1)).hom = δ G _ _ ≫ ((r d).hom ⊗ₘ (r₁).hom) ≫ μ H _ _ := by
    intro d
    rw [← hδ]
    rfl
  have key : ∀ e, G.map (integralTateTwistNatAddIso X ℓ E d e).hom ≫ (r (d + e)).hom =
      δ G _ _ ≫ ((r d).hom ⊗ₘ (r e).hom) ≫ μ H _ _ ≫
        H.map (Etale.tateSheafPowAddIso (integersModPowCoeff.{u} ℓ E n) X d e).hom := by
    intro e
    induction e with
    | zero =>
      rw [hr₀]
      exact G.map_rightUnitor_hom_comp_eq H (r d).hom
    | succ e ih =>
      rw [hr e, show (r (d + (e + 1))).hom = _ from hr (d + e)]
      exact G.map_associator_inv_comp_whiskerRight_comp_eq H _ _ _ _ _ _ ih
  have k := key e
  rw [← hδ] at k
  exact k

end AlgebraicGeometry.ProEtale
