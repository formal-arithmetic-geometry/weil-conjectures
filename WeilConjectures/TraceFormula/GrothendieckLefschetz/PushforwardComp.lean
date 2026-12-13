/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.GrothendieckLefschetz.KernelSection

/-!
# Functoriality of the pushforward of Borel–Moore sections, finite coefficients

For proper morphisms `f : A ⟶ B`, `g : B ⟶ F` of schemes proper over `S`, pushing a Borel–Moore
section forward along `f` and then along `g` is pushing it forward along `f ≫ g`
(`AlgebraicGeometry.Etale.BorelMooreSection.pushforward_comp`), up to the transport along
`f ≫ g ≫ a_F = (f ≫ g) ≫ a_F`.

## Implementation details

This is the abstract `CategoryTheory.pushforward_comp_aux`. Its compatibility hypothesis on the
dualizing isomorphisms is the associativity of the conjugates of the composition isomorphisms of
the lower shriek (`AlgebraicGeometry.Etale.rightDerivedUpperShriekDualizingComplexIso_assoc`),
obtained from `CategoryTheory.conjugateIsoEquiv_assoc_aux` for the family of lower shrieks
indexed by the morphisms admitting a compactification.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ]

section Assoc

variable {A B F S : Scheme.{u}}

omit [Finite Λ] in
/-- The congruence isomorphism of the lower shriek is the transport along the equality of the
lower shrieks indexed by morphisms admitting a compactification. -/
private lemma rightDerivedLowerShriekCongrIso_hom_app_eq_eqToHom
    {m₁ m₂ : {m : A ⟶ S // HasCompactification m}} (hm : m₁ = m₂)
    (K : DerivedCategory (Sheaf A.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (haveI := m₁.property
     haveI := m₂.property
     (rightDerivedLowerShriekCongrIso Λ (congrArg Subtype.val hm)).hom.app K) =
      eqToHom (congrArg (fun m : {m : A ⟶ S // HasCompactification m} ↦
        haveI := m.property
        (R(m.val)_![ModuleCat.{u + 1} Λ]).obj K) hm) := by
  subst hm
  rfl

variable (Λ) in
/-- **Associativity of the dualizing isomorphisms**: for `f : A ⟶ B`, `g : B ⟶ F` and
`a_F : F ⟶ S`, the isomorphisms `ω_{f ≫ g ≫ a_F} ≅ Rf^! ω_{g ≫ a_F} ≅ Rf^! Rg^! ω_F` agree with
`ω_{f ≫ g ≫ a_F} = ω_{(f ≫ g) ≫ a_F} ≅ R(f ≫ g)^! ω_F ≅ Rf^! Rg^! ω_F`, the last isomorphism
being the conjugate of the composition isomorphism of the lower shriek. -/
theorem rightDerivedUpperShriekDualizingComplexIso_assoc (f : A ⟶ B) (g : B ⟶ F) (aF : F ⟶ S)
    [HasCompactification f] [HasCompactification g] [HasCompactification aF]
    [HasCompactification (f ≫ g)] [HasCompactification (g ≫ aF)]
    [HasCompactification ((f ≫ g) ≫ aF)] [HasCompactification (f ≫ g ≫ aF)] [QuasiCompact f]
    [QuasiCompact g] [QuasiCompact aF] :
    (rightDerivedUpperShriekDualizingComplexIso Λ f (g ≫ aF)
        (rightDerivedLowerShriekCompIso Λ f (g ≫ aF))).inv ≫
      (R(f)^![Λ]).map (rightDerivedUpperShriekDualizingComplexIso Λ g aF
        (rightDerivedLowerShriekCompIso Λ g aF)).inv =
    eqToHom (dualizingComplex_eq_of_eq Λ (Category.assoc f g aF).symm) ≫
      (rightDerivedUpperShriekDualizingComplexIso Λ (f ≫ g) aF
        (rightDerivedLowerShriekCompIso Λ (f ≫ g) aF)).inv ≫
      (conjugateIsoEquiv (rightDerivedUpperShriekAdjunction Λ (f ≫ g))
        ((rightDerivedUpperShriekAdjunction Λ f).comp (rightDerivedUpperShriekAdjunction Λ g))
        (rightDerivedLowerShriekCompIso Λ f g).symm).hom.app (dualizingComplex Λ aF) := by
  have hm : (⟨(f ≫ g) ≫ aF, inferInstance⟩ : {m : A ⟶ S // HasCompactification m}) =
      ⟨f ≫ g ≫ aF, inferInstance⟩ := Subtype.ext (Category.assoc f g aF)
  have h := conjugateIsoEquiv_assoc_aux
    (fun m : {m : A ⟶ S // HasCompactification m} ↦
      haveI := m.property
      R(m.val)_![ModuleCat.{u + 1} Λ])
    (fun m : {m : A ⟶ S // HasCompactification m} ↦
      haveI := m.property
      R(m.val)^![Λ])
    (fun m : {m : A ⟶ S // HasCompactification m} ↦
      haveI := m.property
      rightDerivedUpperShriekAdjunction Λ m.val) hm
    (rightDerivedUpperShriekAdjunction Λ f) (rightDerivedUpperShriekAdjunction Λ g)
    (rightDerivedUpperShriekAdjunction Λ aF) (rightDerivedUpperShriekAdjunction Λ (f ≫ g))
    (rightDerivedUpperShriekAdjunction Λ (g ≫ aF))
    (rightDerivedLowerShriekCompIso Λ f g) (rightDerivedLowerShriekCompIso Λ g aF)
    (rightDerivedLowerShriekCompIso Λ (f ≫ g) aF) (rightDerivedLowerShriekCompIso Λ f (g ≫ aF))
    (fun K ↦ by
      rw [← rightDerivedLowerShriekCongrIso_hom_app_eq_eqToHom hm K,
        ← rightDerivedLowerShriekCompIso_assoc_app Λ f g aF K]
      exact (Iso.hom_inv_id_app_assoc _ _ _).symm)
    (𝟙_ _)
  rw [rightDerivedUpperShriekDualizingComplexIso_inv,
    rightDerivedUpperShriekDualizingComplexIso_inv,
    rightDerivedUpperShriekDualizingComplexIso_inv]
  simp only [conjugateIsoEquiv_apply_hom, Iso.symm_hom] at h ⊢
  rw [eq_comm, eqToHom_comp_iff] at h
  dsimp only [dualizingComplex]
  convert h using 3

end Assoc

namespace BorelMooreSection

variable {A B F S : Scheme.{u}}

/-- The pushforward commutes with the transport of sections along equal structure morphisms. -/
lemma pushforward_comp_eqToHom {aF aF' : F ⟶ S} [IsProper aF] [IsProper aF'] (e : aF = aF')
    (j : B ⟶ F) [IsProper j] (β : BorelMooreSection Λ (j ≫ aF)) :
    pushforward j β ≫ eqToHom (dualizingComplex_eq_of_eq Λ e) =
      pushforward (aF := aF') j
        (β ≫ eqToHom (dualizingComplex_eq_of_eq Λ (e ▸ rfl : j ≫ aF = j ≫ aF'))) := by
  subst e
  simp

/-- The pushforward only depends on the morphism, up to the transport of the sections along the
equal structure morphisms. -/
lemma pushforward_congr {aF : F ⟶ S} [IsProper aF] {j j' : B ⟶ F} (e : j = j') [IsProper j]
    [IsProper j'] (β : BorelMooreSection Λ (j ≫ aF)) :
    pushforward j β =
      pushforward j' (β ≫ eqToHom (dualizingComplex_eq_of_eq Λ (e ▸ rfl : j ≫ aF = j' ≫ aF))) := by
  subst e
  simp

/-- **Functoriality of the pushforward** of Borel–Moore sections along proper morphisms:
`g_* (f_* β) = (f ≫ g)_* β`, up to the transport along `f ≫ g ≫ a_F = (f ≫ g) ≫ a_F`. -/
theorem pushforward_comp {aF : F ⟶ S} [HasCompactification aF] [QuasiCompact aF] (f : A ⟶ B)
    (g : B ⟶ F) [IsProper f] [IsProper g] [HasCompactification (g ≫ aF)]
    [HasCompactification (f ≫ g ≫ aF)] [HasCompactification ((f ≫ g) ≫ aF)]
    (β : BorelMooreSection Λ (f ≫ g ≫ aF)) :
    pushforward g (pushforward f β) =
      pushforward (f ≫ g)
        (β ≫ eqToHom (dualizingComplex_eq_of_eq Λ (Category.assoc f g aF).symm)) := by
  have hε := leftDerivedUpperStarComp_hom_app_unit (ModuleCat.{u + 1} Λ) f g (f ≫ g) rfl
  simp only [← leftDerivedUpperStarUnitIso_hom_eq_η] at hε
  have key := pushforward_comp_aux
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) f)
    (rightDerivedUpperShriekAdjunction Λ f)
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) f)
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) g)
    (rightDerivedUpperShriekAdjunction Λ g)
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) g)
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) (f ≫ g))
    (rightDerivedUpperShriekAdjunction Λ (f ≫ g))
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) (f ≫ g))
    (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) f g (f ≫ g) rfl)
    (rightDerivedLowerStarCompIsoOfComp (ModuleCat.{u + 1} Λ) f g (f ≫ g) rfl) rfl
    (rightDerivedLowerShriekCompIso Λ f g)
    (fun K ↦ rightDerivedLowerShriekCompIso_hom_app_comp_isoRightDerivedLowerStar Λ f g K)
    (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) f).symm
    (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) g).symm
    (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) (f ≫ g)).symm hε
    (rightDerivedUpperShriekDualizingComplexIso Λ f (g ≫ aF)
      (rightDerivedLowerShriekCompIso Λ f (g ≫ aF)))
    (rightDerivedUpperShriekDualizingComplexIso Λ g aF (rightDerivedLowerShriekCompIso Λ g aF))
    (rightDerivedUpperShriekDualizingComplexIso Λ (f ≫ g) aF
        (rightDerivedLowerShriekCompIso Λ (f ≫ g) aF) ≪≫
      eqToIso (dualizingComplex_eq_of_eq Λ (Category.assoc f g aF)))
    (lowerShriekComp_dualizingComplexComp_counit_aux _ _ _ _ _ _ _ (by
      rw [rightDerivedUpperShriekDualizingComplexIso_assoc]
      simp)) β
  rw [pushforward, pushforward, pushforward, Adjunction.sectionPushforward,
    Adjunction.sectionPushforward, Adjunction.sectionPushforward]
  refine key.trans ?_
  simp only [Iso.symm_inv, Iso.trans_inv, eqToIso.inv, Functor.map_comp, Category.assoc]
  rw [← NatTrans.naturality_assoc]

end BorelMooreSection

end AlgebraicGeometry.Etale
