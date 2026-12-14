/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Adjunction.MateCube
public import WeilConjectures.EtaleCohomology.Purity.Smooth.ReductionLowerShriekSquares
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.EtaleReadingBaseChange
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.EtaleReductionLowerShriekCanonical
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.EtaleReductionTransitionUpperStar

/-!
# The reduction comparison of a proper pushforward and the change of level

Write `red_m` for the reduction modulo `ℓᵐ` of bounded constructible `𝒪_E`-complexes read on the
étale site (`ProEtale.CondensedRing.etaleReduction`), `υ_m : red_m ∘ Lp^* ≅ Lp^* ∘ red_m` for its
pullback comparison (`ProEtale.CondensedRing.etaleReductionUpperStarIso`),
`β : Ψ(red_{n+1} K) ≅ red_n K` (`ProEtale.CondensedRing.etaleReductionExtendScalarsIso`) for the
change of level `Ψ = - ⊗ᴸ_{𝒪_E ⧸ ℓⁿ⁺¹} 𝒪_E ⧸ ℓⁿ` and, for a proper `p`,
`γ_m : Rp_! ⋙ red_m ≅ red_m ⋙ Rp_!` for the reduction comparison of `Rp_!`
(`ProEtale.CondensedRing.etaleReductionLowerShriekIso`).

* `ProEtale.CondensedRing.mateEquiv_etaleReductionUpperStarIso_inv_app`: the mate `μ_m` of `υ_m⁻¹`
  under the adjunctions `Lp^* ⊣ Rp_*` is the paste of the condensed comparison
  `boundedConstructibleLowerStarIntegersModPowReduction` and of the comparison
  `finiteEtaleReadingLowerStarIso` of the étale reading with `Rp_*`;
* `ProEtale.CondensedRing.map_mateEquiv_etaleReductionUpperStarIso_inv_app_comp`: the `μ_m` are
  compatible with `β` and with the commutation `Ψ Rp_* ⟶ Rp_* Ψ`
  (`Etale.derivedExtendScalarsLowerStarMap`), by the cube law of mates from the corresponding
  statement for `υ_m`
  (`map_etaleReductionUpperStarIso_hom_app_comp_derivedExtendScalarsPullbackIso`);
* `ProEtale.CondensedRing.etaleReductionLowerShriekIso_inv_app_comp`: through `Rp_! ≅ Rp_*` on
  both sides, `γ_m⁻¹` is `μ_m⁻¹`;
* `ProEtale.CondensedRing.map_etaleReductionLowerShriekIso_inv_app_comp`: hence `γ_m` is
  compatible with `β` and with the commutation `Rp_! ⋙ Ψ ⟶ Ψ ⋙ Rp_!`
  (`Etale.derivedExtendScalarsLowerShriekMapOfIsProper`).

The kernel compares components of the isomorphism `Rp_! ≅ Rp_*` at the two spellings `red M` and
`ρ(red^{cond} M)` of the same object only slowly; the private lemmas `app_etaleReduction_obj` and
`app_comp_obj` make this comparison for a variable natural transformation.
-/

@[expose] public section

universe u

open CategoryTheory

open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale.CondensedRing

open PadicAlgCl (integersModPowULiftTransition integersModPowULiftTransition_surjective
  ker_integersModPowULiftTransition)
open Scheme

variable (ℓ : ℕ) [Fact ℓ.Prime] (E : Type) [Field E] [Algebra E (PadicAlgCl ℓ)]
  [Algebra ℚ_[ℓ] E] [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)] [FiniteDimensional ℚ_[ℓ] E] (n : ℕ)
  {k : Type u} [Field k] [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
  {X Y : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
  [IsSeparated X.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]

attribute [local instance] HasCompactification.of_over

/-- **The mate of the pullback comparison of the étale reduction**: under the adjunctions
`Lp^* ⊣ Rp_*` on bounded constructible `𝒪_E`-complexes and on étale complexes, the mate
`Rp_* ⋙ red ⟶ red ⋙ Rp_*` of `υ⁻¹` (`etaleReductionUpperStarIso`) is the étale reading of the
condensed comparison `boundedConstructibleLowerStarIntegersModPowReduction` followed by the
comparison `finiteEtaleReadingLowerStarIso` of the étale reading with `Rp_*`. -/
theorem mateEquiv_etaleReductionUpperStarIso_inv_app (p : X ⟶ Y)
    (K : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    (mateEquiv (PadicIntegersRingObj.boundedConstructibleUpperStarLowerStarAdjunction ℓ E p)
        (Etale.derivedUpperStarLowerStarAdjunction
          (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) p.left)
        (etaleReductionUpperStarIso ℓ E n p).inv).app K =
      (finiteEtaleReading ℓ E n Y).map
          ((boundedConstructibleLowerStarIntegersModPowReduction ℓ E n p).app K) ≫
        (finiteEtaleReadingLowerStarIso ℓ E n p).hom.app
          ((boundedConstructibleIntegersModPowReduction X.left ℓ E n).obj K) := by
  have h : (etaleReductionUpperStarIso ℓ E n p).inv =
      TwoSquare.hComp (boundedConstructibleUpperStarIntegersModPowReductionIso ℓ E n p).inv
        (finiteEtaleReadingUpperStarIso ℓ E n p).inv := by
    rw [etaleReductionUpperStarIso_eq]
    ext M
    simp only [Functor.comp_obj, Iso.trans_inv, Functor.isoWhiskerLeft_inv,
      Functor.isoWhiskerRight_inv, NatTrans.comp_app, Functor.whiskerLeft_app,
      Functor.whiskerRight_app, TwoSquare.hComp_app]
  have h₂ := mateEquiv_vcomp
    (PadicIntegersRingObj.boundedConstructibleUpperStarLowerStarAdjunction ℓ E p)
    (IntegersModPowRingObj.boundedConstructibleUpperStarLowerStarAdjunction ℓ E n p)
    (Etale.derivedUpperStarLowerStarAdjunction
      (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) p.left)
    (boundedConstructibleUpperStarIntegersModPowReductionIso ℓ E n p).inv
    (finiteEtaleReadingUpperStarIso ℓ E n p).inv
  rw [mateEquiv_finiteEtaleReadingUpperStarIso_inv, ← h] at h₂
  refine (NatTrans.congr_app h₂ K).trans ?_
  simp [TwoSquare.vComp, boundedConstructibleLowerStarIntegersModPowReduction]

/-- **The mates of the pullback comparisons of the étale reduction are compatible with the change
of level**: for the mates `μ_m : Rp_* ⋙ red_m ⟶ red_m ⋙ Rp_*` of `υ_m⁻¹`
(`etaleReductionUpperStarIso`), `Ψ(μ_{n+1}) ≫ θ_* ≫ Rp_*(β) = β ≫ μ_n`, where
`θ_* : Ψ Rp_* ⟶ Rp_* Ψ` is `Etale.derivedExtendScalarsLowerStarMap`. This is the cube law of mates
(`CategoryTheory.mateEquiv_app_cube`) applied to the compatibility of the `υ_m` with `β`
(`map_etaleReductionUpperStarIso_hom_app_comp_derivedExtendScalarsPullbackIso`). -/
theorem map_mateEquiv_etaleReductionUpperStarIso_inv_app_comp (p : X ⟶ Y)
    (K : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    (integersModPowDerivedExtendScalars ℓ E n Y.left).map
        ((mateEquiv (PadicIntegersRingObj.boundedConstructibleUpperStarLowerStarAdjunction ℓ E p)
          (Etale.derivedUpperStarLowerStarAdjunction
            (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E (n + 1))) p.left)
          (etaleReductionUpperStarIso ℓ E (n + 1) p).inv).app K) ≫
      (Etale.derivedExtendScalarsLowerStarMap
        (integersModPowULiftTransition_surjective.{u + 1} ℓ E n)
        (ker_integersModPowULiftTransition.{u + 1} ℓ E n) p.left).app
        ((etaleReduction ℓ E (n + 1) X).obj K) ≫
      (R(Etale.lowerStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) p.left)).map
        ((etaleReductionExtendScalarsIso ℓ E n X).hom.app K) =
    (etaleReductionExtendScalarsIso ℓ E n Y).hom.app
        ((PadicIntegersRingObj.boundedConstructibleLowerStar ℓ E p).obj K) ≫
      (mateEquiv (PadicIntegersRingObj.boundedConstructibleUpperStarLowerStarAdjunction ℓ E p)
          (Etale.derivedUpperStarLowerStarAdjunction
            (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) p.left)
          (etaleReductionUpperStarIso ℓ E n p).inv).app K := by
  have hid : (mateEquiv
      (PadicIntegersRingObj.boundedConstructibleUpperStarLowerStarAdjunction ℓ E p)
      (PadicIntegersRingObj.boundedConstructibleUpperStarLowerStarAdjunction ℓ E p)
      (TwoSquare.hId _)).app K = 𝟙 _ := by
    simp [mateEquiv_apply]
  have h := mateEquiv_app_cube
    (PadicIntegersRingObj.boundedConstructibleUpperStarLowerStarAdjunction ℓ E p)
    (Etale.derivedUpperStarLowerStarAdjunction
      (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E (n + 1))) p.left)
    (PadicIntegersRingObj.boundedConstructibleUpperStarLowerStarAdjunction ℓ E p)
    (Etale.derivedUpperStarLowerStarAdjunction
      (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) p.left)
    (etaleReductionUpperStarIso ℓ E (n + 1) p).inv (etaleReductionUpperStarIso ℓ E n p).inv
    (TwoSquare.hId _)
    (Etale.derivedExtendScalarsPullbackIso
      (integersModPowULiftTransition_surjective.{u + 1} ℓ E n)
      (ker_integersModPowULiftTransition.{u + 1} ℓ E n) p.left).inv
    (etaleReductionExtendScalarsIso ℓ E n Y).inv (etaleReductionExtendScalarsIso ℓ E n X).inv
    (fun M ↦ by
      have e : (integersModPowDerivedExtendScalars ℓ E n X.left).mapIso
            ((etaleReductionUpperStarIso ℓ E (n + 1) p).app M) ≪≫
          (Etale.derivedExtendScalarsPullbackIso
            (integersModPowULiftTransition_surjective.{u + 1} ℓ E n)
            (ker_integersModPowULiftTransition.{u + 1} ℓ E n) p.left).app
            ((etaleReduction ℓ E (n + 1) Y).obj M) ≪≫
          (L(Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) p.left)).mapIso
            ((etaleReductionExtendScalarsIso ℓ E n Y).app M) =
          (etaleReductionExtendScalarsIso ℓ E n X).app _ ≪≫
            (etaleReductionUpperStarIso ℓ E n p).app M :=
        Iso.ext (map_etaleReductionUpperStarIso_hom_app_comp_derivedExtendScalarsPullbackIso
          ℓ E n p M)
      have e' := congrArg Iso.inv e
      simp only [Iso.trans_inv, Functor.mapIso_inv, Iso.app_inv, Category.assoc] at e'
      simp only [TwoSquare.hId_app, Functor.id_obj, CategoryTheory.Functor.map_id]
      exact e'.trans (by erw [Category.id_comp])) K
  rw [hid] at h
  rw [← cancel_epi ((etaleReductionExtendScalarsIso ℓ E n Y).inv.app
    ((PadicIntegersRingObj.boundedConstructibleLowerStar ℓ E p).obj K)), Iso.inv_hom_id_app_assoc]
  erw [reassoc_of% h]
  rw [← Functor.map_comp, Iso.inv_hom_id_app]
  erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
    Category.comp_id]

omit [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)] [LocallyOfFiniteType Y.hom] in
/-- The components at `red M` and at `ρ(red^{cond} M)` of a natural transformation
`Rp_! ⟶ Rp_*` agree. Stated for a variable natural transformation, the comparison of the two
spellings is cheap for the kernel. -/
private lemma app_etaleReduction_obj (p : X ⟶ Y) [IsProper p.left]
    (M : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E⟧)
    (e : Etale.rightDerivedLowerShriek (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) p.left ⟶
      R(Etale.lowerStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) p.left)) :
    e.app ((etaleReduction ℓ E n X).obj M) =
      e.app ((finiteEtaleReading ℓ E n X).obj
        ((boundedConstructibleIntegersModPowReduction X.left ℓ E n).obj M)) :=
  rfl

/-- `e⁻¹ ≫ F(f) ≫ e = G(f)` for an isomorphism `e : F ≅ G`, stated for a variable `e`, so that
the kernel compares the objects without unfolding `e`. -/
private lemma inv_app_comp_map_comp_hom_app {C D : Type*} [Category C] [Category D]
    {F G : C ⥤ D} (e : F ≅ G) {A B : C} (f : A ⟶ B) :
    e.inv.app A ≫ F.map f ≫ e.hom.app B = G.map f := by
  simp

omit [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)] [LocallyOfFiniteType Y.hom] in
/-- The components at `Ψ(red M)` and at `(red ⋙ Ψ) M` of a natural transformation agree, see
`app_etaleReduction_obj`. -/
private lemma app_comp_obj {C : Type*} [Category C]
    {F G : DerivedCategory (Sheaf X.left.smallEtaleTopology
      (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n))) ⥤ C}
    (M : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) (e : F ⟶ G) :
    e.app ((integersModPowDerivedExtendScalars ℓ E n X.left).obj
        ((etaleReduction ℓ E (n + 1) X).obj M)) =
      e.app ((etaleReduction ℓ E (n + 1) X ⋙ integersModPowDerivedExtendScalars ℓ E n X.left).obj
        M) :=
  rfl

/-- **The reduction comparison of `Rp_!` through `Rp_! ≅ Rp_*`**: for a proper `p`, `γ⁻¹`
(`etaleReductionLowerShriekIso`), followed by `red(Rp_! ≅ Rp_*)` and by the mate `μ` of the
inverse of the pullback comparison `etaleReductionUpperStarIso`, is the isomorphism
`Rp_! ≅ Rp_*` of étale complexes. -/
theorem etaleReductionLowerShriekIso_inv_app_comp (p : X ⟶ Y) [IsProper p.left]
    (M : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    (etaleReductionLowerShriekIso ℓ E n p).inv.app M ≫
        (etaleReduction ℓ E n Y).map
          ((boundedConstructibleLowerShriekIsoLowerStar_padicIntegers ℓ E p).hom.app M) ≫
        (mateEquiv (PadicIntegersRingObj.boundedConstructibleUpperStarLowerStarAdjunction ℓ E p)
          (Etale.derivedUpperStarLowerStarAdjunction
            (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) p.left)
          (etaleReductionUpperStarIso ℓ E n p).inv).app M =
      (Etale.rightDerivedLowerShriekIsoRightDerivedLowerStar
        (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) p.left).hom.app
        ((etaleReduction ℓ E n X).obj M) := by
  have := isIso_boundedConstructibleLowerStarIntegersModPowReduction_of_compatible ℓ E n p
    (integersModPowPullUnitCompatible ℓ E n p.left) (integersModPowPullδCompatible ℓ E n p.left)
  rw [mateEquiv_etaleReductionUpperStarIso_inv_app]
  have e : (etaleReductionLowerShriekIso ℓ E n p).inv =
      TwoSquare.hComp (boundedConstructibleLowerShriekIntegersModPowReductionSquare ℓ E n p)
        (finiteEtaleReadingLowerShriekSquare ℓ E n p) := rfl
  have e₂ : (etaleReductionLowerShriekIso ℓ E n p).inv.app M =
      (finiteEtaleReadingLowerShriekSquare ℓ E n p).app
        ((boundedConstructibleIntegersModPowReduction X.left ℓ E n).obj M) ≫
      (finiteEtaleReading ℓ E n Y).map
        ((boundedConstructibleLowerShriekIntegersModPowReductionSquare ℓ E n p).app M) := by
    refine (NatTrans.congr_app e M).trans ?_
    simp only [TwoSquare.hComp_app]
  have hS₂ : (finiteEtaleReadingLowerShriekSquare ℓ E n p).app
        ((boundedConstructibleIntegersModPowReduction X.left ℓ E n).obj M) =
      (Etale.rightDerivedLowerShriekIsoRightDerivedLowerStar
        (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) p.left).hom.app
        ((finiteEtaleReading ℓ E n X).obj
          ((boundedConstructibleIntegersModPowReduction X.left ℓ E n).obj M)) ≫
      (finiteEtaleReadingLowerStarIso ℓ E n p).inv.app
        ((boundedConstructibleIntegersModPowReduction X.left ℓ E n).obj M) := by
    have h : (finiteEtaleReadingLowerShriekIso ℓ E n p).inv =
      Functor.whiskerLeft _ (Etale.rightDerivedLowerShriekIsoRightDerivedLowerStar
          (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) p.left).hom ≫
        (finiteEtaleReadingLowerStarIso ℓ E n p).inv := rfl
    exact (NatTrans.congr_app h _).trans (NatTrans.comp_app _ _ _)
  have hS₁ : (boundedConstructibleLowerShriekIntegersModPowReductionSquare ℓ E n p).app M =
      inv ((boundedConstructibleLowerStarIntegersModPowReduction ℓ E n p).app M) ≫
      (boundedConstructibleIntegersModPowReduction Y.left ℓ E n).map
        ((boundedConstructibleLowerShriekIsoLowerStar_padicIntegers ℓ E p).inv.app M) := by
    simp [boundedConstructibleLowerShriekIntegersModPowReductionSquare]
  have hr : (etaleReduction ℓ E n Y).map
      ((boundedConstructibleLowerShriekIsoLowerStar_padicIntegers ℓ E p).hom.app M) =
      (finiteEtaleReading ℓ E n Y).map
        ((boundedConstructibleIntegersModPowReduction Y.left ℓ E n).map
        ((boundedConstructibleLowerShriekIsoLowerStar_padicIntegers ℓ E p).hom.app M)) := rfl
  rw [e₂, hS₂, hS₁, hr, app_etaleReduction_obj]
  have ht : (finiteEtaleReadingLowerStarIso ℓ E n p).inv.app
        ((boundedConstructibleIntegersModPowReduction X.left ℓ E n).obj M) ≫
      (finiteEtaleReading ℓ E n Y).map
        (inv ((boundedConstructibleLowerStarIntegersModPowReduction ℓ E n p).app M) ≫
          (boundedConstructibleIntegersModPowReduction Y.left ℓ E n).map
            ((boundedConstructibleLowerShriekIsoLowerStar_padicIntegers ℓ E p).inv.app M)) ≫
      (finiteEtaleReading ℓ E n Y).map
        ((boundedConstructibleIntegersModPowReduction Y.left ℓ E n).map
        ((boundedConstructibleLowerShriekIsoLowerStar_padicIntegers ℓ E p).hom.app M)) ≫
      (finiteEtaleReading ℓ E n Y).map
        ((boundedConstructibleLowerStarIntegersModPowReduction ℓ E n p).app M) ≫
      (finiteEtaleReadingLowerStarIso ℓ E n p).hom.app
        ((boundedConstructibleIntegersModPowReduction X.left ℓ E n).obj M) = 𝟙 _ := by
    rw [← Functor.map_comp_assoc (finiteEtaleReading ℓ E n Y), Category.assoc,
      ← Functor.map_comp (boundedConstructibleIntegersModPowReduction Y.left ℓ E n),
      ← NatTrans.comp_app, Iso.inv_hom_id, NatTrans.id_app, CategoryTheory.Functor.map_id]
    erw [Category.comp_id]
    rw [← Functor.map_comp_assoc, IsIso.inv_hom_id, CategoryTheory.Functor.map_id]
    erw [Category.id_comp, Iso.inv_hom_id_app]
  simp only [Category.assoc]
  exact (congrArg (_ ≫ ·) ht).trans (Category.comp_id _)

/-- **The reduction comparison of a proper pushforward is compatible with the change of level**:
for a proper `p` and a bounded constructible `𝒪_E`-complex `M`, the reduction comparisons
`γ_m : Rp_! ⋙ red_m ≅ red_m ⋙ Rp_!` (`etaleReductionLowerShriekIso`) satisfy
`Ψ(γ_{n+1}⁻¹) ≫ β = θ_p ≫ Rp_!(β) ≫ γ_n⁻¹`, where `θ_p : Rp_! ⋙ Ψ ⟶ Ψ ⋙ Rp_!` is
`Etale.derivedExtendScalarsLowerShriekMapOfIsProper`. Through `Rp_! ≅ Rp_*`
(`etaleReductionLowerShriekIso_inv_app_comp`), this is
`map_mateEquiv_etaleReductionUpperStarIso_inv_app_comp`. -/
theorem map_etaleReductionLowerShriekIso_inv_app_comp (p : X ⟶ Y) [IsProper p.left]
    (M : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    (integersModPowDerivedExtendScalars ℓ E n Y.left).map
        ((etaleReductionLowerShriekIso ℓ E (n + 1) p).inv.app M) ≫
      (etaleReductionExtendScalarsIso ℓ E n Y).hom.app
        ((PadicIntegersRingObj.boundedConstructibleLowerShriek ℓ E p).obj M) =
    (Etale.derivedExtendScalarsLowerShriekMapOfIsProper
        (integersModPowULiftTransition_surjective.{u + 1} ℓ E n)
        (ker_integersModPowULiftTransition.{u + 1} ℓ E n) p.left).app
        ((etaleReduction ℓ E (n + 1) X).obj M) ≫
      (Etale.rightDerivedLowerShriek (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n))
        p.left).map ((etaleReductionExtendScalarsIso ℓ E n X).hom.app M) ≫
      (etaleReductionLowerShriekIso ℓ E n p).inv.app M := by
  have h₁ := etaleReductionLowerShriekIso_inv_app_comp ℓ E (n + 1) p M
  have h₀ := etaleReductionLowerShriekIso_inv_app_comp ℓ E n p M
  have hC := map_mateEquiv_etaleReductionUpperStarIso_inv_app_comp ℓ E n p M
  have hiso : IsIso ((etaleReduction ℓ E n Y).map
          ((boundedConstructibleLowerShriekIsoLowerStar_padicIntegers ℓ E p).hom.app M) ≫
        (mateEquiv (PadicIntegersRingObj.boundedConstructibleUpperStarLowerStarAdjunction ℓ E p)
          (Etale.derivedUpperStarLowerStarAdjunction
            (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) p.left)
          (etaleReductionUpperStarIso ℓ E n p).inv).app M) := by
    rw [(Iso.inv_comp_eq ((etaleReductionLowerShriekIso ℓ E n p).app M)).mp h₀]
    infer_instance
  rw [← cancel_mono ((etaleReduction ℓ E n Y).map
          ((boundedConstructibleLowerShriekIsoLowerStar_padicIntegers ℓ E p).hom.app M) ≫
        (mateEquiv (PadicIntegersRingObj.boundedConstructibleUpperStarLowerStarAdjunction ℓ E p)
          (Etale.derivedUpperStarLowerStarAdjunction
            (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) p.left)
          (etaleReductionUpperStarIso ℓ E n p).inv).app M)]
  simp only [Category.assoc]
  rw [h₀]
  have hβ := (etaleReductionExtendScalarsIso ℓ E n Y).hom.naturality
    ((boundedConstructibleLowerShriekIsoLowerStar_padicIntegers ℓ E p).hom.app M)
  simp only [Functor.comp_obj, Functor.comp_map] at hβ
  rw [← reassoc_of% hβ, ← hC, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
    Category.assoc, h₁]
  have hθ : Etale.derivedExtendScalarsLowerShriekMapOfIsProper
      (integersModPowULiftTransition_surjective.{u + 1} ℓ E n)
      (ker_integersModPowULiftTransition.{u + 1} ℓ E n) p.left =
    Functor.whiskerRight (Etale.rightDerivedLowerShriekIsoRightDerivedLowerStar
        (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E (n + 1))) p.left).hom
        (integersModPowDerivedExtendScalars ℓ E n Y.left) ≫
      Etale.derivedExtendScalarsLowerStarMap
        (integersModPowULiftTransition_surjective.{u + 1} ℓ E n)
        (ker_integersModPowULiftTransition.{u + 1} ℓ E n) p.left ≫
      Functor.whiskerLeft (integersModPowDerivedExtendScalars ℓ E n X.left)
        (Etale.rightDerivedLowerShriekIsoRightDerivedLowerStar
          (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) p.left).inv := rfl
  have hθ' : (Etale.derivedExtendScalarsLowerShriekMapOfIsProper
        (integersModPowULiftTransition_surjective.{u + 1} ℓ E n)
        (ker_integersModPowULiftTransition.{u + 1} ℓ E n) p.left).app
        ((etaleReduction ℓ E (n + 1) X).obj M) =
      (integersModPowDerivedExtendScalars ℓ E n Y.left).map
        ((Etale.rightDerivedLowerShriekIsoRightDerivedLowerStar
          (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E (n + 1))) p.left).hom.app
          ((etaleReduction ℓ E (n + 1) X).obj M)) ≫
      (Etale.derivedExtendScalarsLowerStarMap
        (integersModPowULiftTransition_surjective.{u + 1} ℓ E n)
        (ker_integersModPowULiftTransition.{u + 1} ℓ E n) p.left).app
        ((etaleReduction ℓ E (n + 1) X).obj M) ≫
      (Etale.rightDerivedLowerShriekIsoRightDerivedLowerStar
          (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) p.left).inv.app
        ((etaleReduction ℓ E (n + 1) X ⋙ integersModPowDerivedExtendScalars ℓ E n X.left).obj
          M) :=
    (NatTrans.congr_app hθ _).trans ((NatTrans.comp_app _ _ _).trans (congrArg (_ ≫ ·)
      ((NatTrans.comp_app _ _ _).trans (congrArg (_ ≫ ·) (app_comp_obj ℓ E n M
        (Etale.rightDerivedLowerShriekIsoRightDerivedLowerStar
          (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) p.left).inv)))))
  rw [hθ', Category.assoc, Category.assoc, inv_app_comp_map_comp_hom_app]


end AlgebraicGeometry.ProEtale.CondensedRing
