/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.GrothendieckLefschetz.LocalTerm

/-!
# Pushforward of Borel–Moore sections with finite coefficients

Let `Λ` be a finite ring. For a proper morphism `g : T ⟶ F` of schemes over a base `S`, the
*pushforward* of a Borel–Moore section `β : Λ_T ⟶ ω_T` is the Borel–Moore section
```
g_* β : Λ_F ⟶ Rg_* Lg^* Λ_F ≅ Rg_* Λ_T --β--> Rg_* ω_T ≅ Rg_! ω_T ≅ Rg_! Rg^! ω_F ⟶ ω_F
```
(`AlgebraicGeometry.Etale.BorelMooreSection.pushforward`). It is functorial, it preserves
integrals, and its restriction to an open and closed subscheme containing the image of `g` is
`β` again, so that the local term of `g_* β` along such a subscheme is `∫_T β`.

## Main statements

- `AlgebraicGeometry.Etale.BorelMooreSection.integral_pushforward`: `∫_F g_* β = ∫_T β`.
- `AlgebraicGeometry.Etale.BorelMooreSection.pushforward_comp`: `g_* (e_* β) = (e ≫ g)_* β`.
- `AlgebraicGeometry.Etale.BorelMooreSection.restrict_pushforward_self`: `j^* j_* γ = γ` for an
  open and closed immersion `j`.
- `AlgebraicGeometry.Etale.BorelMooreSection.localTerm_pushforward`: `LT_B(g_* β) = ∫_T β` when
  the image of `g` lies in the open and closed subscheme `B`.
- `AlgebraicGeometry.Etale.BorelMooreSection.localTerm_add`: the local term is additive.

## Implementation details

The functoriality is the abstract statement `CategoryTheory.pushforward_comp_aux`, fed with the
composition isomorphisms of `Lf^*`, `Rf_*` and `Rf_!`; the compatibility of the dualizing
isomorphisms `Rf^! ω ≅ ω` with composition is the conjugate of the associativity of the
composition isomorphisms of the lower shriek
(`AlgebraicGeometry.Etale.rightDerivedLowerShriekCompIso_assoc_app`).

-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {Ω : Type u} [Field Ω]

omit [Finite Λ] in
/-- The congruence isomorphism of the lower shriek is an `eqToIso`. -/
lemma rightDerivedLowerShriekCongrIso_eq_eqToIso {X Y : Scheme.{u}} {f f' : X ⟶ Y}
    [HasCompactification f] [HasCompactification f'] (h : f = f') :
    rightDerivedLowerShriekCongrIso Λ h = eqToIso (by
      subst h
      rfl) := by
  subst h
  rfl

/-- The dualizing complexes along equal structure morphisms agree. -/
lemma dualizingComplex_congr {F S : Scheme.{u}} {aF aF' : F ⟶ S} [HasCompactification aF]
    [HasCompactification aF'] (e : aF = aF') : dualizingComplex Λ aF = dualizingComplex Λ aF' := by
  subst e
  rfl

/-- **Associativity of the dualizing isomorphisms**: for `e : T ⟶ B`, `g : B ⟶ F` and
`a_F : F ⟶ S`, the isomorphism `Re^! Rg^! ω_F ≅ Re^! ω_B ≅ ω_T` is
`Re^! Rg^! ω_F ≅ R(e ≫ g)^! ω_F ≅ ω_T`, the conjugate of the composition isomorphism of the
lower shriek. -/
lemma rightDerivedUpperShriekDualizingComplexIso_inv_comp {T B F S : Scheme.{u}} (e : T ⟶ B)
    (g : B ⟶ F) (aF : F ⟶ S) [HasCompactification e] [HasCompactification g]
    [HasCompactification aF] [HasCompactification (e ≫ g)] [HasCompactification (g ≫ aF)]
    [HasCompactification ((e ≫ g) ≫ aF)] [HasCompactification (e ≫ g ≫ aF)] [QuasiCompact e]
    [QuasiCompact g] [QuasiCompact aF] :
    (rightDerivedUpperShriekDualizingComplexIso Λ e (g ≫ aF)
        (rightDerivedLowerShriekCompIso Λ e (g ≫ aF))).inv ≫
      (R(e)^![Λ]).map (rightDerivedUpperShriekDualizingComplexIso Λ g aF
        (rightDerivedLowerShriekCompIso Λ g aF)).inv =
      eqToHom (dualizingComplex_congr (Category.assoc e g aF)).symm ≫
        (rightDerivedUpperShriekDualizingComplexIso Λ (e ≫ g) aF
          (rightDerivedLowerShriekCompIso Λ (e ≫ g) aF)).inv ≫
        (conjugateIsoEquiv (rightDerivedUpperShriekAdjunction Λ (e ≫ g))
          ((rightDerivedUpperShriekAdjunction Λ e).comp (rightDerivedUpperShriekAdjunction Λ g))
          (rightDerivedLowerShriekCompIso Λ e g).symm).hom.app (dualizingComplex Λ aF) := by
  have key := conjugateIsoEquiv_assoc_aux
    (M := {m : T ⟶ S // HasCompactification m})
    (fun m ↦ haveI := m.2; R(m.1)_![ModuleCat.{u + 1} Λ])
    (fun m ↦ haveI := m.2; R(m.1)^![Λ])
    (fun m ↦ haveI := m.2; rightDerivedUpperShriekAdjunction Λ m.1)
    (m₁ := ⟨(e ≫ g) ≫ aF, inferInstance⟩) (m₂ := ⟨e ≫ g ≫ aF, inferInstance⟩)
    (Subtype.ext (Category.assoc e g aF))
    (rightDerivedUpperShriekAdjunction Λ e) (rightDerivedUpperShriekAdjunction Λ g)
    (rightDerivedUpperShriekAdjunction Λ aF) (rightDerivedUpperShriekAdjunction Λ (e ≫ g))
    (rightDerivedUpperShriekAdjunction Λ (g ≫ aF))
    (rightDerivedLowerShriekCompIso Λ e g) (rightDerivedLowerShriekCompIso Λ g aF)
    (rightDerivedLowerShriekCompIso Λ (e ≫ g) aF) (rightDerivedLowerShriekCompIso Λ e (g ≫ aF))
    (fun K ↦ by
      have h := rightDerivedLowerShriekCompIso_assoc_app Λ e g aF K
      rw [rightDerivedLowerShriekCongrIso_eq_eqToIso, eqToIso.inv, eqToHom_app] at h
      rw [← h, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp])
    (𝟙_ _)
  simp only [rightDerivedUpperShriekDualizingComplexIso, Iso.app_inv, Iso.symm_inv,
    Adjunction.rightAdjointUniq_ofNatIsoLeft]
  unfold dualizingComplex
  dsimp only at key
  rw [key, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

namespace BorelMooreSection

/-! ### Transport along an equality of structure morphisms -/

section OfEq

variable {F S : Scheme.{u}}

/-- The transport of a Borel–Moore section along an equality `a_F = a_F'` of structure
morphisms. -/
noncomputable def ofEq {aF aF' : F ⟶ S} [HasCompactification aF] [HasCompactification aF']
    (e : aF = aF') (α : BorelMooreSection Λ aF) : BorelMooreSection Λ aF' :=
  α ≫ eqToHom (dualizingComplex_congr e)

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

/-- The *pushforward* of a Borel–Moore section `β` along a proper morphism `g : T ⟶ F`:
```
g_* β : Λ_F ⟶ Rg_* Lg^* Λ_F ≅ Rg_* Λ_T --β--> Rg_* ω_T ≅ Rg_! ω_T ≅ Rg_! Rg^! ω_F ⟶ ω_F,
```
the unit of `Lg^* ⊣ Rg_*`, the unit isomorphism of `Lg^*`, the identification `Rg_! ≅ Rg_*` of
the proper `g`, the dualizing isomorphism `Rg^! ω_F ≅ ω_T` and the counit of `Rg_! ⊣ Rg^!`. -/
noncomputable def pushforward (g : T ⟶ F) [IsProper g] [HasCompactification (g ≫ aF)]
    [QuasiCompact (g ≫ aF)] (β : BorelMooreSection Λ (g ≫ aF)) : BorelMooreSection Λ aF :=
  Adjunction.sectionPushforward (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) g)
    (rightDerivedUpperShriekAdjunction Λ g)
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) g)
    (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) g)
    (rightDerivedUpperShriekDualizingComplexIso Λ g aF (rightDerivedLowerShriekCompIso Λ g aF)) β

/-- **Invariance of the integrand under proper pushforward**: `g_* β` and `β` have the same
integrand. -/
theorem integrand_pushforward [IsProper aF] (g : T ⟶ F) [IsProper g]
    (β : BorelMooreSection Λ (g ≫ aF)) : (pushforward g β).integrand = β.integrand :=
  integrand_sectionPushforward g β

/-- **Functoriality of the pushforward** of Borel–Moore sections along proper morphisms:
`g_* (e_* β) = (e ≫ g)_* β`. -/
theorem pushforward_comp [QuasiCompact aF] (e : T ⟶ B) (g : B ⟶ F) [IsProper e] [IsProper g]
    [HasCompactification (g ≫ aF)] [HasCompactification (e ≫ g ≫ aF)]
    [HasCompactification ((e ≫ g) ≫ aF)] (β : BorelMooreSection Λ ((e ≫ g) ≫ aF)) :
    pushforward g (pushforward e (ofEq (Category.assoc e g aF) β)) = pushforward (e ≫ g) β := by
  have hε := leftDerivedUpperStarComp_hom_app_unit (ModuleCat.{u + 1} Λ) e g (e ≫ g) rfl
  simp only [← leftDerivedUpperStarUnitIso_hom_eq_η] at hε
  have key := pushforward_comp_aux
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) e)
    (rightDerivedUpperShriekAdjunction Λ e)
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) e)
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) g)
    (rightDerivedUpperShriekAdjunction Λ g)
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) g)
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) (e ≫ g))
    (rightDerivedUpperShriekAdjunction Λ (e ≫ g))
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) (e ≫ g))
    (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) e g (e ≫ g) rfl)
    (rightDerivedLowerStarCompIsoOfComp (ModuleCat.{u + 1} Λ) e g (e ≫ g) rfl) rfl
    (rightDerivedLowerShriekCompIso Λ e g)
    (fun K ↦ rightDerivedLowerShriekCompIso_hom_app_comp_isoRightDerivedLowerStar Λ e g K)
    (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) e).symm
    (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) g).symm
    (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) (e ≫ g)).symm (by simpa using hε)
    (rightDerivedUpperShriekDualizingComplexIso Λ e (g ≫ aF)
      (rightDerivedLowerShriekCompIso Λ e (g ≫ aF)))
    (rightDerivedUpperShriekDualizingComplexIso Λ g aF (rightDerivedLowerShriekCompIso Λ g aF))
    (rightDerivedUpperShriekDualizingComplexIso Λ (e ≫ g) aF
      (rightDerivedLowerShriekCompIso Λ (e ≫ g) aF) ≪≫
        eqToIso (dualizingComplex_congr (Category.assoc e g aF)))
    (lowerShriekComp_dualizingComplexComp_counit_aux _ _ _ _ _ _ _
      (by
        rw [rightDerivedUpperShriekDualizingComplexIso_inv_comp, Iso.trans_inv, eqToIso.inv]
        exact (Category.assoc _ _ _).symm))
    (ofEq (Category.assoc e g aF) β)
  simp only [pushforward, Adjunction.sectionPushforward, Iso.symm_inv,
    Iso.trans_inv, eqToIso.inv, Functor.map_comp, Category.assoc, ofEq] at key ⊢
  rw [key,
    (rightDerivedLowerShriekIsoRightDerivedLowerStar _ (e ≫ g)).inv.naturality_assoc,
    ← Functor.map_comp_assoc (R(e ≫ g)_![ModuleCat.{u + 1} Λ]) (eqToHom _),
    eqToHom_trans, eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp]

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
of schemes proper over `s`, `∫_F g_* β = ∫_T β`. -/
theorem integral_pushforward [IsSepClosed Ω] [IsProper aF] (g : T ⟶ F) [IsProper g]
    (β : BorelMooreSection Λ (g ≫ aF)) : (pushforward g β).integral = β.integral :=
  integral_sectionPushforward g β

/-- **The local term of a pushforward**: for an open and closed subscheme `j : B ⟶ F`, proper over
`s`, and a proper morphism `g : T ⟶ F` from a scheme proper over `s` with image in `B`, the local
term along `B` of the pushforward `g_* β` is `∫_T β`. -/
theorem localTerm_pushforward [IsSepClosed Ω] [HasCompactification aF] [QuasiCompact aF]
    (j : B ⟶ F) [IsOpenImmersion j] [IsClosedImmersion j] [IsProper (j ≫ aF)] (g : T ⟶ F)
    [IsProper g] [IsProper (g ≫ aF)] (hg : Set.range g.base ⊆ Set.range j.base)
    (β : BorelMooreSection Λ (g ≫ aF)) : (pushforward g β).localTerm j = β.integral := by
  obtain ⟨e, rfl⟩ : ∃ e : T ⟶ B, e ≫ j = g :=
    ⟨IsOpenImmersion.lift j g hg, IsOpenImmersion.lift_fac _ _ _⟩
  have : IsProper e := IsProper.of_comp e j
  rw [← pushforward_comp e j β, localTerm, restrict_pushforward_self, integral_pushforward,
    integral_ofEq]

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
