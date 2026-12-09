/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.GrothendieckLefschetz.KernelTransport
public import WeilConjectures.SixFunctors.Etale.Derived.Kunneth.PullbackFstIsoTranspose

/-!
# The adjoint of the exceptional Künneth isomorphism, explicitly

The adjoint `Rp₁_!(Lp₁^* K ⊗ Lp₂^* ω_b) ⟶ K` of the exceptional Künneth isomorphism
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.kunnethAdjoint`) is the symmetry, the
inverse of the projection formula of `p₁`, the inverse of compact-support base change, the counit
of `Rb_! ⊣ Rb^!` and the unitors
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.kunnethAdjoint_eq`); in particular it is
natural in `K` (`AlgebraicGeometry.Etale.CohomologicalCorrespondence.kunnethAdjoint_naturality`).
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite

open scoped CategoryTheory.Functor

namespace CategoryTheory.Functor

/-- Abstract form of the naturality of the adjoint of the exceptional Künneth isomorphism: for a
functor `P`, bifunctors `TP`, `TX`, a natural transformation `βP : TP.flip ⟶ TP`, isomorphisms
`PF N : TX (P A) N ≅ P (TP A (L₁ N))` natural in `N` and maps `lam N : TX U N ⟶ N` natural in `N`,
the composite `P βP ≫ PF⁻¹ ≫ TX t N ≫ lam N` is natural in `N`. -/
lemma map_braiding_comp_projection_naturality {CP CX : Type*}
    [Category CP] [Category CX] (P : CP ⥤ CX) (L₁ : CX ⥤ CP) (TP : CP ⥤ CP ⥤ CP)
    (TX : CX ⥤ CX ⥤ CX) (βP : TP.flip ⟶ TP) (A : CP)
    (PF : ∀ N, (TX.obj (P.obj A)).obj N ≅ P.obj ((TP.obj A).obj (L₁.obj N)))
    (hPF : ∀ {N N' : CX} (φ : N ⟶ N'),
      P.map ((TP.obj A).map (L₁.map φ)) ≫ (PF N').inv = (PF N).inv ≫ (TX.obj (P.obj A)).map φ)
    {U : CX} (t : P.obj A ⟶ U) (lam : ∀ N, (TX.obj U).obj N ⟶ N)
    (hlam : ∀ {N N' : CX} (φ : N ⟶ N'), (TX.obj U).map φ ≫ lam N' = lam N ≫ φ)
    {N N' : CX} (φ : N ⟶ N') :
    P.map ((TP.map (L₁.map φ)).app A) ≫
        (P.map ((βP.app A).app (L₁.obj N')) ≫ (PF N').inv ≫ (TX.map t).app N' ≫ lam N') =
      (P.map ((βP.app A).app (L₁.obj N)) ≫ (PF N).inv ≫ (TX.map t).app N ≫ lam N) ≫ φ := by
  have hβ : (TP.map (L₁.map φ)).app A ≫ (βP.app A).app (L₁.obj N') =
      (βP.app A).app (L₁.obj N) ≫ (TP.obj A).map (L₁.map φ) :=
    (βP.app A).naturality (L₁.map φ)
  simp only [Category.assoc]
  rw [← P.map_comp_assoc, hβ, P.map_comp_assoc, reassoc_of% (hPF φ),
    NatTrans.naturality_assoc, hlam]

end CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {Ω : Type u} [Field Ω]
  [HasInvertibleExponent Λ (Spec (.of Ω))]

namespace CohomologicalCorrespondence

section Adjoint

variable {X Y : Scheme.{u}} (a : X ⟶ Spec (.of Ω)) (b : Y ⟶ Spec (.of Ω)) [LocallyOfFiniteType a]
  [QuasiCompact a] [HasCompactification b] [QuasiCompact b]
  [HasCompactification (pullback.fst a b)]

/-- The adjoint of the exceptional Künneth isomorphism, explicitly: the symmetry, the inverse of
the projection formula, the inverse of base change, the counit of `Rb_! ⊣ Rb^!` and the unitor. -/
lemma kunnethAdjoint_eq (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    kunnethAdjoint a b K =
      (R(pullback.fst a b)_![ModuleCat.{u + 1} Λ]).map
          (((derivedTensorBraiding (ModuleCat.{u + 1} Λ) (pullback a b)).inv.app
            ((L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ b))).app
            ((L((pullback.fst a b)^*[ModuleCat.{u + 1} Λ])).obj K)) ≫
        (projectionIsoApp Λ (pullback.fst a b) _ K).inv ≫
        ((-⊗ᴸ-(X)[ModuleCat.{u + 1} Λ]).map
          ((rightDerivedLowerShriekBaseChangeIso Λ (IsPullback.of_hasPullback a b).flip
            (dualizingComplex Λ b)).inv ≫
          (L((a)^*[ModuleCat.{u + 1} Λ])).map
            ((rightDerivedUpperShriekAdjunction Λ b).counit.app (𝟙_ _)) ≫
          (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) a).hom)).app K ≫
        (derivedTensorLeftUnitor (ModuleCat.{u + 1} Λ) X K).hom :=
  homEquiv_symm_rightDerivedUpperShriekPullbackFstIso_inv a b K

/-- The adjoint of the exceptional Künneth isomorphism is natural. -/
lemma kunnethAdjoint_naturality
    {N N' : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))} (φ : N ⟶ N') :
    (R(pullback.fst a b)_![ModuleCat.{u + 1} Λ]).map
        (((-⊗ᴸ-(pullback a b)[ModuleCat.{u + 1} Λ]).map
          ((L((pullback.fst a b)^*[ModuleCat.{u + 1} Λ])).map φ)).app _) ≫
      kunnethAdjoint a b N' = kunnethAdjoint a b N ≫ φ := by
  rw [kunnethAdjoint_eq, kunnethAdjoint_eq]
  exact Functor.map_braiding_comp_projection_naturality _ _ _ _
    (derivedTensorBraiding (ModuleCat.{u + 1} Λ) (pullback a b)).inv _
    (projectionIsoApp Λ (pullback.fst a b) _)
    (fun φ ↦ projectionIsoApp_inv_naturality_right Λ _ _ φ) _
    (fun K ↦ (derivedTensorLeftUnitor (ModuleCat.{u + 1} Λ) X K).hom)
    (fun φ ↦ leftUnitor_naturality φ) φ

end Adjoint

end CohomologicalCorrespondence

end AlgebraicGeometry.Etale
