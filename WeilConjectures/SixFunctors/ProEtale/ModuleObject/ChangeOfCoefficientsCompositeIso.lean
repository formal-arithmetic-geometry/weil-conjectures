/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.CategoryTheory.Monoidal.CommMon_
public import Mathlib.CategoryTheory.MorphismProperty.Composition
public import WeilConjectures.CategoryTheory.Adjunction.MateOfIsoIdentity
public import WeilConjectures.CategoryTheory.ModuleObjects.DerivedExtendScalarsId
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.ChangeOfCoefficientsCompIso

/-!
# The direct image comparison for finite composites of coefficient changes

Let `f : X ⟶ Y` be a morphism of schemes. For a coefficient change `a : Λ ⟶ Λ'` of commutative
condensed rings, `ProEtale.CondensedRing.derivedUpperStarExtendScalarsPushHom a f` is the
comparison `(Rf_* K)_{Λ'} ⟶ Rf_*(K_{Λ'})`.

* For the identity coefficient change the comparison is an isomorphism
  (`ProEtale.CondensedRing.isIso_derivedUpperStarExtendScalarsPushHom_of_eq_id`).
* If the comparisons for a class `W` of coefficient changes are isomorphisms on a class of
  complexes preserved by the extensions of scalars, then so are the comparisons for all finite
  composites of maps in `W`:
  `ProEtale.CondensedRing.isIso_derivedUpperStarExtendScalarsPushHom_app_of_multiplicativeClosure`.
  This is an induction on the composite, using the two-step case
  `ProEtale.CondensedRing.isIso_derivedUpperStarExtendScalarsPushHom_app_of_coefficient_comp`.
-/

@[expose] public section

universe u

open CategoryTheory Limits

open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- For a coefficient change `a : Λ ⟶ Λ` equal to the identity, the comparison
`(Rf_* K)_Λ ⟶ Rf_*(K_Λ)` is an isomorphism. -/
theorem isIso_derivedUpperStarExtendScalarsPushHom_of_eq_id
    {Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ] [IsCommMonObj Λ]
    (a : Λ ⟶ Λ) [IsMonHom a] (h : a = 𝟙 Λ) :
    IsIso (derivedUpperStarExtendScalarsPushHom a f) :=
  isIso_mateEquiv_of_iso_id _ _
    (Mod.derivedExtendScalarsIsoOfEqId _ (by subst h; exact coefficientMap_id Y))
    (Mod.derivedExtendScalarsIsoOfEqId _ (by subst h; exact coefficientMap_id X))
    (derivedUpperStarExtendScalarsIso a f)

variable (W : MorphismProperty (CommMon (Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})))
  (P : ∀ Λ : CommMon (Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}),
    ObjectProperty (DerivedCategory
      (Mod (Sheaf (ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ.X X))))
  [∀ Λ, (P Λ).IsClosedUnderIsomorphisms]

/-- Induction step for finite composites: the comparison for a finite composite `c` of
coefficient changes in `W` is invertible on `P`, and the extension of scalars along `c`
preserves `P`. -/
lemma isIso_derivedUpperStarExtendScalarsPushHom_app_and_prop_of_multiplicativeClosure
    (hW : ∀ ⦃Λ Λ'⦄ (a : Λ ⟶ Λ'), W a → ∀ K, P Λ K →
      IsIso ((derivedUpperStarExtendScalarsPushHom (Λ := Λ.X) (Λ' := Λ'.X) a.hom.hom f).app K) ∧
        P Λ' (L(Mod.extendScalars (coefficientMap (Λ := Λ.X) (Λ' := Λ'.X) a.hom.hom X)).obj K))
    {Λ Λ'} (c : Λ ⟶ Λ') (hc : W.multiplicativeClosure c) (K) (hK : P Λ K) :
    IsIso ((derivedUpperStarExtendScalarsPushHom (Λ := Λ.X) (Λ' := Λ'.X) c.hom.hom f).app K) ∧
      P Λ' (L(Mod.extendScalars (coefficientMap (Λ := Λ.X) (Λ' := Λ'.X) c.hom.hom X)).obj K) := by
  induction hc with
  | of a ha => exact hW a ha K hK
  | id Λ =>
    have := isIso_derivedUpperStarExtendScalarsPushHom_of_eq_id (Λ := Λ.X) f
      (InducedCategory.Hom.hom (𝟙 Λ)).hom rfl
    exact ⟨inferInstance, (P Λ).prop_of_iso
      ((Mod.derivedExtendScalarsIsoOfEqId _ (coefficientMap_id X)).app K).symm hK⟩
  | @comp_of Λ₁ Λ₂ Λ₃ a b _ hb ih =>
    obtain ⟨h₁, h₂⟩ := ih K hK
    obtain ⟨h₃, h₄⟩ := hW b hb _ h₂
    exact ⟨isIso_derivedUpperStarExtendScalarsPushHom_app_of_coefficient_comp
      (Λ := Λ₁.X) (Λ' := Λ₂.X) (Λ'' := Λ₃.X) _ _ _ f rfl K,
      (P _).prop_of_iso ((Mod.derivedExtendScalarsCompIso _ _ _
        (coefficientMap_comp_eq (Λ := Λ₁.X) (Λ' := Λ₂.X) (Λ'' := Λ₃.X) a.hom.hom b.hom.hom _
          rfl X)).app K).symm h₄⟩

/-- **Composite coefficient maps.** Let `W` be a class of coefficient changes and, for every
coefficient ring `Λ`, let `P Λ` be a class of complexes on `X_proét` with `Λ`-coefficients, closed
under isomorphisms. Suppose that for every `a : Λ ⟶ Λ'` in `W` and every `K` in `P Λ` the
comparison `(Rf_* K)_{Λ'} ⟶ Rf_*(K_{Λ'})` is an isomorphism and `K_{Λ'}` lies in `P Λ'`. Then for
every finite composite `c : Λ ⟶ Λ'` of maps in `W` and every `K` in `P Λ`, the comparison
`(Rf_* K)_{Λ'} ⟶ Rf_*(K_{Λ'})` is an isomorphism. -/
theorem isIso_derivedUpperStarExtendScalarsPushHom_app_of_multiplicativeClosure
    (hW : ∀ ⦃Λ Λ'⦄ (a : Λ ⟶ Λ'), W a → ∀ K, P Λ K →
      IsIso ((derivedUpperStarExtendScalarsPushHom (Λ := Λ.X) (Λ' := Λ'.X) a.hom.hom f).app K) ∧
        P Λ' (L(Mod.extendScalars (coefficientMap (Λ := Λ.X) (Λ' := Λ'.X) a.hom.hom X)).obj K))
    {Λ Λ'} (c : Λ ⟶ Λ') (hc : W.multiplicativeClosure c) (K) (hK : P Λ K) :
    IsIso ((derivedUpperStarExtendScalarsPushHom (Λ := Λ.X) (Λ' := Λ'.X) c.hom.hom f).app K) :=
  (isIso_derivedUpperStarExtendScalarsPushHom_app_and_prop_of_multiplicativeClosure f W P hW c hc
    K hK).1

end AlgebraicGeometry.ProEtale.CondensedRing
