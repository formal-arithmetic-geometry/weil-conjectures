/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.GrothendieckLefschetz.PushforwardComp

/-!
# Pushforward of Borel–Moore sections with finite coefficients

Let `Λ` be a finite ring. The pushforward `g_* β` of a Borel–Moore section `β` of `T` along a
proper morphism `g : T ⟶ F` (`AlgebraicGeometry.Etale.BorelMooreSection.pushforward`) preserves
integrals, and its restriction to an open and closed subscheme containing the image of `g` is
`β` again, so that the local term of `g_* β` along such a subscheme is `∫_T β`.

## Main statements

- `AlgebraicGeometry.Etale.BorelMooreSection.integral_pushforward`: `∫_F g_* β = ∫_T β`.
- `AlgebraicGeometry.Etale.BorelMooreSection.restrict_pushforward_self`: `j^* j_* γ = γ` for an
  open and closed immersion `j`.
- `AlgebraicGeometry.Etale.BorelMooreSection.localTerm_pushforward`: `LT_B(g_* β) = ∫_T β` when
  the image of `g` lies in the open and closed subscheme `B`.
- `AlgebraicGeometry.Etale.BorelMooreSection.localTerm_add`: the local term is additive.

## Implementation details

The local term of `g_* β` is computed by factoring `g` through `B` and using the functoriality
`AlgebraicGeometry.Etale.BorelMooreSection.pushforward_comp`.

-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {Ω : Type u} [Field Ω]

namespace BorelMooreSection

/-! ### Transport along an equality of structure morphisms -/

section OfEq

variable {F S : Scheme.{u}}

/-- The transport of a Borel–Moore section along an equality `a_F = a_F'` of structure
morphisms. -/
noncomputable def ofEq {aF aF' : F ⟶ S} [HasCompactification aF] [HasCompactification aF']
    (e : aF = aF') (α : BorelMooreSection Λ aF) : BorelMooreSection Λ aF' :=
  α ≫ eqToHom (dualizingComplex_eq_of_eq Λ e)

/-- The transport along `rfl` is the identity. -/
@[simp]
lemma ofEq_rfl {aF : F ⟶ S} [HasCompactification aF] (α : BorelMooreSection Λ aF) :
    ofEq rfl α = α := by
  simp [ofEq]

/-- The integral is invariant under transport. -/
lemma integral_ofEq [IsSepClosed Ω] {aF aF' : F ⟶ Spec (.of Ω)} [IsProper aF] [IsProper aF']
    (e : aF = aF') (α : BorelMooreSection Λ aF) : (ofEq e α).integral = α.integral := by
  subst e
  rw [ofEq_rfl]

end OfEq

/-! ### The pushforward -/

section Pushforward

variable {F T B S : Scheme.{u}} {aF : F ⟶ S} [HasCompactification aF]

/-- The restriction to an open and closed subscheme `j : B ⟶ F` of the pushforward along `j` of
a Borel–Moore section of `B` is the section itself. -/
lemma restrict_pushforward_self (j : B ⟶ F) [IsOpenImmersion j] [IsClosedImmersion j]
    [HasCompactification (j ≫ aF)] [QuasiCompact (j ≫ aF)] (γ : BorelMooreSection Λ (j ≫ aF)) :
    (pushforward j γ).restrict j = γ := by
  have key := Adjunction.conjugateIsoEquiv_inv_app_comp_map_clopenPush
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) j)
    (openImmersionLowerShriekLeftDerivedUpperStarAdjunction (ModuleCat.{u + 1} Λ) j)
    (rightDerivedUpperShriekAdjunction Λ j) (rightDerivedLowerShriekIsoOfIsOpenImmersion Λ j)
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) j)
    (unit_app_comp_map_comp_counit_app_eq_id j)
    ((leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) j).hom ≫ γ)
    (rightDerivedUpperShriekDualizingComplexIso Λ j aF (rightDerivedLowerShriekCompIso Λ j aF)).inv
  rw [conjugateIsoEquiv_apply_inv, Iso.symm_inv,
    conjugateEquiv_rightDerivedLowerShriekIsoOfIsOpenImmersion] at key
  rw [restrict, pushforward, Adjunction.sectionRestrict, Adjunction.sectionPushforward,
    reassoc_of% key]
  simp

end Pushforward

section Integral

variable {F T B : Scheme.{u}} {aF : F ⟶ Spec (.of Ω)}

/-- **Invariance of the integral under proper pushforward**: for a proper morphism `g : T ⟶ F`
of schemes proper over `Ω`, `∫_F g_* β = ∫_T β`. -/
theorem integral_pushforward [IsSepClosed Ω] [IsProper aF] (g : T ⟶ F) [IsProper g]
    (β : BorelMooreSection Λ (g ≫ aF)) : (pushforward g β).integral = β.integral :=
  integral_sectionPushforward g β

/-- **The local term of a pushforward**: for an open and closed subscheme `j : B ⟶ F`, proper over
`Ω`, and a proper morphism `g : T ⟶ F` from a scheme proper over `Ω` with image in `B`, the local
term along `B` of the pushforward `g_* β` is `∫_T β`. -/
theorem localTerm_pushforward [IsSepClosed Ω] [HasCompactification aF] [QuasiCompact aF]
    (j : B ⟶ F) [IsOpenImmersion j] [IsClosedImmersion j] [IsProper (j ≫ aF)] (g : T ⟶ F)
    [IsProper g] [IsProper (g ≫ aF)] (hg : Set.range g.base ⊆ Set.range j.base)
    (β : BorelMooreSection Λ (g ≫ aF)) : (pushforward g β).localTerm j = β.integral := by
  obtain ⟨e, rfl⟩ : ∃ e : T ⟶ B, e ≫ j = g :=
    ⟨IsOpenImmersion.lift j g hg, IsOpenImmersion.lift_fac _ _ _⟩
  have : IsProper e := IsProper.of_comp e j
  have h : pushforward (e ≫ j) β =
      pushforward j (pushforward e (ofEq (Category.assoc e j aF) β)) := by
    rw [pushforward_comp]
    simp [ofEq]
  rw [h, localTerm, restrict_pushforward_self, integral_pushforward, integral_ofEq]

end Integral

section Add

/-- The restriction along an open immersion is additive. -/
lemma restrict_add {F B S : Scheme.{u}} {aF : F ⟶ S} [HasCompactification aF] (j : B ⟶ F)
    [IsOpenImmersion j] [HasCompactification j] [QuasiCompact j] [HasCompactification (j ≫ aF)]
    [QuasiCompact (j ≫ aF)] (α β : BorelMooreSection Λ aF) :
    (α + β).restrict j = α.restrict j + β.restrict j := by
  have := (rightDerivedUpperShriekAdjunction Λ j).right_adjoint_additive
  simp only [restrict, Adjunction.sectionRestrict, Functor.map_add, Preadditive.add_comp,
    Preadditive.comp_add]

/-- The local term is additive. -/
lemma localTerm_add [IsSepClosed Ω] {F B : Scheme.{u}} {aF : F ⟶ Spec (.of Ω)}
    [HasCompactification aF] (j : B ⟶ F) [IsOpenImmersion j] [IsClosedImmersion j]
    [IsProper (j ≫ aF)] (α β : BorelMooreSection Λ aF) :
    (α + β).localTerm j = α.localTerm j + β.localTerm j := by
  rw [localTerm, restrict_add, integral_add]
  rfl

end Add

end BorelMooreSection

end AlgebraicGeometry.Etale
