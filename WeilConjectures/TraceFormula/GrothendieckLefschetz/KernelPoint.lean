/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.GrothendieckLefschetz.PushforwardComp

/-!
# The kernel point of a correspondence and the Künneth map to the point

Let `Ω` be a field, `Λ` a finite ring, `X` a proper `Ω`-scheme with structure morphism `a`,
`P = X ×_s X` and `c = (C, c₁, c₂, u)` a cohomological correspondence on `K ∈ Dctf(X, Λ)` with
proper pullback leg. This file defines

* the *kernel point* `θ_c(u) : Λ_P ⟶ K ⊠ 𝔻_X K`
  (`AlgebraicGeometry.Etale.CohomologicalCorrespondence.kernelPoint`), the map
  `Λ_P ⟶ Rc_* Λ_C ≅ Rc_! Λ_C ⟶ K ⊠ 𝔻_X K` adjoint to `ũ` followed by the external duality
  isomorphism `RHom(Lc₂^* K, Rc₁^! K) ≅ Rc^! (K ⊠ 𝔻_X K)`;
* the *Künneth map to the point*
  `Ra_! K ⊠ 𝔻_s (Ra_! K) ⟶ R(a × a)_* (K ⊠ 𝔻_X K)`
  (`AlgebraicGeometry.Etale.CohomologicalCorrespondence.kunnethPushforwardMap`), built from
  `Ra_! ≅ Ra_*`, the Verdier-duality exchange `𝔻_s Ra_! K ⟶ Ra_* 𝔻_X K` and the Künneth map.

The kernel section of `c` is the kernel point followed by the evaluation kernel and the trace of
the diagonal (`AlgebraicGeometry.Etale.CohomologicalCorrespondence.kernelSection_eq`), and the
pushforward of a Borel–Moore section along a proper morphism is the unit followed by the direct
image of the section and the trace
(`AlgebraicGeometry.Etale.BorelMooreSection.pushforward_comp_eqToHom_eq`).
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite

open scoped CategoryTheory.Functor

namespace CategoryTheory.Adjunction

variable {C₁ C₂ : Type*} [Category C₁] [Category C₂]

/-- The pushforward of a section of the form `κ ≫ R t ≫ d` is the integral of `κ` followed by
`t`. -/
lemma sectionPushforward_comp_map_comp {U : C₂ ⥤ C₁} {L : C₁ ⥤ C₂} (a : U ⊣ L)
    {S : C₁ ⥤ C₂} {R : C₂ ⥤ C₁} (b : S ⊣ R) (I : S ≅ L) {e₂ : C₂} {e₁ : C₁}
    (ε : U.obj e₂ ≅ e₁) {ω₂ Q : C₂} {ω₁ : C₁} (d : R.obj ω₂ ≅ ω₁) (κ : e₁ ⟶ R.obj Q)
    (t : Q ⟶ ω₂) :
    sectionPushforward a b I ε d (κ ≫ R.map t ≫ d.hom) = sectionIntegral a b I ε κ ≫ t := by
  have hI := I.inv.naturality κ
  have hc := b.counit.naturality t
  simp only [Functor.comp_map, Functor.id_map] at hc
  have h₁ : L.map d.hom ≫ I.inv.app ω₁ ≫ S.map d.inv = I.inv.app (R.obj ω₂) := by
    rw [I.inv.naturality_assoc, ← S.map_comp, Iso.hom_inv_id, S.map_id, Category.comp_id]
  have h₂ : L.map (R.map t) ≫ I.inv.app (R.obj ω₂) ≫ b.counit.app ω₂ =
      I.inv.app (R.obj Q) ≫ b.counit.app Q ≫ t := by
    rw [I.inv.naturality_assoc, hc]
  simp only [sectionPushforward, sectionIntegral, homEquiv_counit, Functor.map_comp,
    Category.assoc, reassoc_of% h₁, h₂, reassoc_of% hI]

end CategoryTheory.Adjunction

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {Ω : Type u} [Field Ω]

namespace BorelMooreSection

variable {B F S : Scheme.{u}}

/-- The pushforward of a Borel–Moore section `γ` of `B` along a proper `j : B ⟶ F` is
`Λ_F ⟶ Rj_* Lj^* Λ_F ≅ Rj_* Λ_B --γ--> Rj_* ω_B ⟶ ω_F`, the unit, the section and the trace
of `j`. -/
lemma pushforward_comp_eqToHom_eq {aF : F ⟶ S} {aB : B ⟶ S} [IsProper aF] [IsProper aB]
    (j : B ⟶ F) [IsProper j] (h : aB = j ≫ aF) (γ : BorelMooreSection Λ aB) :
    pushforward j (γ ≫ eqToHom (dualizingComplex_eq_of_eq Λ h)) =
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) j).unit.app _ ≫
        (R((j)_*[ModuleCat.{u + 1} Λ])).map
          ((leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) j).hom ≫ γ) ≫
        dualizingComplexTrace Λ j aF h.symm := by
  simp only [pushforward, Adjunction.sectionPushforward, dualizingComplexTrace, Functor.map_comp,
    Category.assoc]

end BorelMooreSection

namespace CohomologicalCorrespondence

variable {X : Scheme.{u}} {a : X ⟶ Spec (.of Ω)} [IsProper a]
  {K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
  (c : CohomologicalCorrespondence Λ a K)

variable [HasInvertibleExponent Λ (Spec (.of Ω))]

/-- The *kernel point* `θ_c(u) : Λ_P ⟶ K ⊠ 𝔻_X K` of a cohomological correspondence on
`K ∈ Dctf(X, Λ)`: the map `Λ_P ⟶ Rc_* Λ_C ≅ Rc_! Λ_C ⟶ K ⊠ 𝔻_X K` adjoint to the composite
`Λ_C --ũ--> RHom(Lc₂^* K, Rc₁^! K) ≅ Rc^! (K ⊠ 𝔻_X K)`. -/
noncomputable def kernelPoint [IsProper c.c₂]
    (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K) :
    𝟙_ (DerivedCategory (Sheaf (pullback a a).smallEtaleTopology (ModuleCat.{u + 1} Λ))) ⟶
      externalProduct (ModuleCat.{u + 1} Λ) a a K ((verdierDual Λ a).obj (op K)) :=
  Adjunction.sectionIntegral
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) c.support)
    (rightDerivedUpperShriekAdjunction Λ c.support)
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) c.support)
    (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) c.support)
    (c.mate ≫ (c.verdierDualityIso hK).hom)

/-- The kernel section `c_* σ_c(u)` is the kernel point followed by the evaluation kernel and
the trace of the diagonal. -/
lemma kernelSection_eq [IsProper c.c₂] (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K) :
    c.kernelSection hK = c.kernelPoint hK ≫ evaluationKernel a K ≫ diagonalTrace a := by
  rw [kernelSection, BorelMooreSection.pushforward, supportSection, ← Category.assoc c.mate]
  exact Adjunction.sectionPushforward_comp_map_comp _ _ _ _ _ _ _

end CohomologicalCorrespondence

end AlgebraicGeometry.Etale
