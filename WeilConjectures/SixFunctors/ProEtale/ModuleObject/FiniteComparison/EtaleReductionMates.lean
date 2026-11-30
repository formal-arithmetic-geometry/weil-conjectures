/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Unbounded.UnboundedEtaleCompactSupportComparisonsSupplement
public import WeilConjectures.CategoryTheory.Adjunction.MateOfNatIsoLeft
public import WeilConjectures.SixFunctors.Etale.Derived.LowerShriekBaseChangePaste
public import WeilConjectures.SixFunctors.Etale.Derived.UpperLowerStarAdjunctionCompat
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Colimit.IntegralReductionPullCompatible
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.EtaleOriginReadingProof
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.EtaleReductionUpperShriekCanonical
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.EtaleReductionUpperStarCoherence
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.EtaleReductionUpperStarReading

/-!
# The reduction modulo `ℓⁿ` and the pushforwards and extensions by zero, as mates

Write `red_X : Dᵇc(X)⟦𝒪_E⟧ ⥤ D(X_ét, 𝒪_E ⧸ ℓⁿ)` for the reduction modulo `ℓⁿ` read on the small
étale site (`ProEtale.CondensedRing.etaleReduction`) and
`ProEtale.CondensedRing.etaleReductionMapDerivedUpperStarIso` for its canonical commutation
`Lf^* ⋙ red ≅ red ⋙ D(f^*)` with the pullbacks, the étale derived pullback being written as the
functor `D(f^*)` induced by the exact pullback of étale sheaves. This file shows that the mates of
this commutation isomorphism under the adjunctions `Lf^* ⊣ Rf_*` and `j_! ⊣ j^*` are
isomorphisms:

* `ProEtale.CondensedRing.etaleReductionLowerStarMateIso`: `Rf_* ⋙ red ≅ red ⋙ Rf_*` for every
  morphism `f`; the mate factors through the condensed reduction, for which it is the canonical
  comparison `boundedConstructibleLowerStarIntegersModPowReduction`, and through the étale reading,
  which is fully faithful and commutes with `Rf_*`
  (`CategoryTheory.isIso_mateEquiv_of_fullyFaithful`);
* `ProEtale.CondensedRing.etaleReductionOpenImmersionLowerShriekIso`: `j_! ⋙ red ≅ red ⋙ j_!` for an
  open immersion `j`; the mate is checked on the open `U` and on its closed complement.

It also records the compatibility of `etaleReductionMapDerivedUpperStarIso` with the composition
and identity isomorphisms of the pullbacks.
-/

@[expose] public section

universe u

open CategoryTheory Limits

open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace CategoryTheory

section RestrictFullyFaithful

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  {iC : A ⥤ C} {iD : B ⥤ D} {L : A ⥤ B} {R : B ⥤ A} {L' : C ⥤ D} {R' : D ⥤ C}

/-- **The mate of a commutation isomorphism along fully faithful functors is an isomorphism**,
if the right adjoints commute with them up to some isomorphism: for adjunctions `L ⊣ R` and
`L' ⊣ R'`, fully faithful `iC`, `iD`, an isomorphism `e₁ : L ⋙ iD ≅ iC ⋙ L'` and any isomorphism
`iD ⋙ R' ≅ R ⋙ iC`, the mate `R ⋙ iC ⟶ iD ⋙ R'` of `e₁⁻¹` is an isomorphism. -/
lemma isIso_mateEquiv_of_fullyFaithful (adj : L ⊣ R) (adj' : L' ⊣ R') (hiC : iC.FullyFaithful)
    (hiD : iD.FullyFaithful) (e₁ : L ⋙ iD ≅ iC ⋙ L') (e₂ : iD ⋙ R' ≅ R ⋙ iC) :
    IsIso (mateEquiv adj adj' (TwoSquare.mk _ _ _ _ e₁.inv)) := by
  let adjR := adj'.restrictFullyFaithful hiC hiD e₁.symm e₂
  have h₁ := mateEquiv_restrictFullyFaithful adj' hiC hiD e₁.symm e₂
  have h₂ := conjugateEquiv_mateEquiv_vcomp adj adjR adj' (𝟙 L) (TwoSquare.mk _ _ _ _ e₁.inv)
  have hw : (TwoSquare.mk _ _ _ _ e₁.inv).whiskerLeft (𝟙 L) = TwoSquare.mk _ _ _ _ e₁.inv := by
    ext K
    simp [TwoSquare.whiskerLeft]
  rw [hw] at h₂
  rw [h₂]
  have : IsIso (mateEquiv adjR adj' (TwoSquare.mk _ _ _ _ e₁.inv)) := by
    rw [show e₁.inv = e₁.symm.hom from rfl, h₁]
    exact inferInstanceAs (IsIso e₂.inv)
  have : IsIso (conjugateEquiv adj adjR (𝟙 L)) := inferInstance
  rw [NatTrans.isIso_iff_isIso_app]
  intro K
  simp only [TwoSquare.whiskerTop, NatTrans.comp_app, Functor.whiskerRight_app]
  infer_instance

end RestrictFullyFaithful

end CategoryTheory

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] (E : Type) [Field E] [Algebra E (PadicAlgCl ℓ)] [Algebra ℚ_[ℓ] E]
  [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)] [FiniteDimensional ℚ_[ℓ] E] (n : ℕ)


section UpperStar

variable {X Y Z : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
  [IsSeparated X.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
  [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]

/-- **Reduction modulo `ℓⁿ` commutes with pullback**, with the étale derived pullback written as
the functor `D(f^*)` induced by the exact pullback of étale sheaves:
`Lf^* ⋙ red_Z ≅ red_Y ⋙ D(f^*)`. -/
noncomputable def etaleReductionMapDerivedUpperStarIso (f : Z ⟶ Y) :
    boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ f ⋙
        etaleReduction ℓ E n Z ≅
      etaleReduction ℓ E n Y ⋙ (Etale.upperStar (ModuleCat.{u + 1}
          (integersModPowCoeff.{u} ℓ E n)) f.left).mapDerivedCategory :=
  etaleReductionUpperStarIso ℓ E n f ≪≫
    Functor.isoWhiskerLeft _ (Etale.leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{u + 1}
        (integersModPowCoeff.{u} ℓ E n)) f.left)

/-- The components of `etaleReductionMapDerivedUpperStarIso`. -/
lemma etaleReductionMapDerivedUpperStarIso_hom_app (f : Z ⟶ Y)
    (K : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    (etaleReductionMapDerivedUpperStarIso ℓ E n f).hom.app K =
      (etaleReductionUpperStarIso ℓ E n f).hom.app K ≫
        (Etale.leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{u + 1}
            (integersModPowCoeff.{u} ℓ E n)) f.left).hom.app
          ((etaleReduction ℓ E n Y).obj K) :=
  rfl

/-- The commutation isomorphisms `Lf^* ⋙ red ≅ red ⋙ D(f^*)` are compatible with the composition
isomorphisms of the pullbacks. -/
lemma etaleReductionMapDerivedUpperStarIso_hom_app_comp (p : X ⟶ Y) (q : Y ⟶ Z)
    (K : Dᵇc(Z.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    (etaleReduction ℓ E n X).map
        ((boundedConstructibleUpperStarComp (Profinite.padicIntegersRingObj ℓ E) ℓ p q).hom.app
          K) ≫
      (etaleReductionMapDerivedUpperStarIso ℓ E n p).hom.app
          ((boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ q).obj K) ≫
        (Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n))
            p.left).mapDerivedCategory.map
          ((etaleReductionMapDerivedUpperStarIso ℓ E n q).hom.app K) =
    (etaleReductionMapDerivedUpperStarIso ℓ E n (p ≫ q)).hom.app K ≫
      (Etale.unboundedEtaleUpperStarCompIso (integersModPowCoeff.{u} ℓ E n) p.left q.left).hom.app
        ((etaleReduction ℓ E n Z).obj K) := by
  have h₁ := etaleReductionUpperStarIso_hom_app_comp ℓ E n p q K
  have h₂ := Etale.leftDerivedUpperStarComp_hom_app_comp_isoMapDerivedCategory (ModuleCat.{u + 1}
      (integersModPowCoeff.{u} ℓ E n)) p.left q.left
    (p.left ≫ q.left) rfl ((etaleReduction ℓ E n Z).obj K)
  have hn := (Etale.leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{u + 1}
      (integersModPowCoeff.{u} ℓ E n)) p.left).hom.naturality
    ((etaleReductionUpperStarIso ℓ E n q).hom.app K)
  simp only [etaleReductionMapDerivedUpperStarIso_hom_app, Functor.map_comp, Category.assoc]
  rw [← reassoc_of% hn, ← reassoc_of% h₁]
  exact congrArg ((etaleReductionUpperStarIso ℓ E n (p ≫ q)).hom.app K ≫ ·) h₂

/-- The commutation isomorphism `L(𝟙)^* ⋙ red ≅ red ⋙ D(𝟙^*)` is compatible with the identity
isomorphisms of the pullbacks. -/
lemma etaleReductionMapDerivedUpperStarIso_hom_app_id
    (K : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    (etaleReductionMapDerivedUpperStarIso ℓ E n (𝟙 Y)).hom.app K ≫
        (Etale.unboundedEtaleUpperStarIdIso (integersModPowCoeff.{u} ℓ E n) Y.left).hom.app
          ((etaleReduction ℓ E n Y).obj K) =
      (etaleReduction ℓ E n Y).map
        ((boundedConstructibleUpperStarId (Profinite.padicIntegersRingObj ℓ E) ℓ Y).hom.app K) := by
  rw [← etaleReductionUpperStarIso_hom_app_id ℓ E n K,
    etaleReductionMapDerivedUpperStarIso_hom_app, Category.assoc]
  congr 1
  simp [Etale.unboundedEtaleUpperStarIdIso, Etale.leftDerivedUpperStarId,
    Etale.leftDerivedUpperStarIsoMapDerivedCategory, Functor.leftDerivedFunctorNatIso]

/-- `etaleReductionMapDerivedUpperStarIso_hom_app_comp` as a compatibility of natural
transformations with the commutation squares. -/
lemma squareCompatible_etaleReductionMapDerivedUpperStarIso_comp (p : X ⟶ Y) (q : Y ⟶ Z) :
    NatTrans.SquareCompatible (etaleReductionMapDerivedUpperStarIso ℓ E n (p ≫ q))
      (Functor.pasteSquareIso (etaleReductionMapDerivedUpperStarIso ℓ E n q)
        (etaleReductionMapDerivedUpperStarIso ℓ E n p))
      (boundedConstructibleUpperStarComp (Profinite.padicIntegersRingObj ℓ E) ℓ p q).hom
      (Etale.unboundedEtaleUpperStarCompIso (integersModPowCoeff.{u} ℓ E n) p.left q.left).hom := by
  intro K
  simp only [Functor.pasteSquareIso_hom_app]
  exact etaleReductionMapDerivedUpperStarIso_hom_app_comp ℓ E n p q K

/-- `etaleReductionMapDerivedUpperStarIso_hom_app_id` as a compatibility of natural
transformations with the commutation squares. -/
lemma squareCompatible_etaleReductionMapDerivedUpperStarIso_id :
    NatTrans.SquareCompatible (etaleReductionMapDerivedUpperStarIso ℓ E n (𝟙 Y))
      (Functor.idSquareIso (etaleReduction ℓ E n Y))
      (boundedConstructibleUpperStarId (Profinite.padicIntegersRingObj ℓ E) ℓ Y).hom
      (Etale.unboundedEtaleUpperStarIdIso (integersModPowCoeff.{u} ℓ E n) Y.left).hom := by
  intro K
  simp only [Functor.idSquareIso_hom_app]
  exact (Category.comp_id _).trans (etaleReductionMapDerivedUpperStarIso_hom_app_id ℓ E n K).symm

end UpperStar

section LowerStar

variable {Z Y : Over (Spec (.of k))} [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
  [IsSeparated Z.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]

/-- The commutation of the étale reading with pullback, with the étale derived pullback written
as `D(f^*)`. -/
noncomputable def finiteEtaleReadingMapDerivedUpperStarIso (f : Z ⟶ Y) :
    boundedConstructibleUpperStar (Profinite.integersModPowRingObj ℓ E n) ℓ f ⋙
        finiteEtaleReading ℓ E n Z ≅
      finiteEtaleReading ℓ E n Y ⋙ (Etale.upperStar (ModuleCat.{u + 1}
          (integersModPowCoeff.{u} ℓ E n)) f.left).mapDerivedCategory :=
  finiteEtaleReadingUpperStarIso ℓ E n f ≪≫
    Functor.isoWhiskerLeft _ (Etale.leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{u + 1}
        (integersModPowCoeff.{u} ℓ E n)) f.left)

/-- The mate of `etaleReductionMapDerivedUpperStarIso` under the adjunctions `Lf^* ⊣ Rf_*`: the
comparison `Rf_* ⋙ red_Y ⟶ red_Z ⋙ Rf_*`. -/
noncomputable def etaleReductionLowerStarMate (f : Z ⟶ Y) :
    TwoSquare (PadicIntegersRingObj.boundedConstructibleLowerStar ℓ E f) (etaleReduction ℓ E n Z)
      (etaleReduction ℓ E n Y) (R(Etale.lowerStar (ModuleCat.{u + 1}
          (integersModPowCoeff.{u} ℓ E n)) f.left)) :=
  mateEquiv (PadicIntegersRingObj.boundedConstructibleUpperStarLowerStarAdjunction ℓ E f)
    (Etale.mapDerivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1}
        (integersModPowCoeff.{u} ℓ E n)) f.left)
    (TwoSquare.mk _ _ _ _ (etaleReductionMapDerivedUpperStarIso ℓ E n f).inv)

/-- The commutation isomorphism of the étale reduction with pullback is the horizontal pasting
of the commutation isomorphisms of the condensed reduction and of the étale reading. -/
lemma etaleReductionMapDerivedUpperStarIso_inv_eq_hComp (f : Z ⟶ Y) :
    TwoSquare.mk _ _ _ _ (etaleReductionMapDerivedUpperStarIso ℓ E n f).inv =
      TwoSquare.hComp
        (TwoSquare.mk _ _ _ _ (boundedConstructibleUpperStarIntegersModPowReductionIso ℓ E n f).inv)
        (TwoSquare.mk _ _ _ _ (finiteEtaleReadingMapDerivedUpperStarIso ℓ E n f).inv) := by
  ext K
  simp only [etaleReductionMapDerivedUpperStarIso, finiteEtaleReadingMapDerivedUpperStarIso,
    etaleReductionUpperStarIso_eq, TwoSquare.hComp, Iso.trans_inv, NatTrans.comp_app,
    Functor.isoWhiskerLeft_inv, Functor.isoWhiskerRight_inv, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Category.id_comp, Category.comp_id, TwoSquare.mk, Category.assoc]
  exact (Category.id_comp _).symm

/-- The mate of the commutation of the étale reading with pullback is an isomorphism: the étale
reading is fully faithful and commutes with `Rf_*` (`finiteEtaleReadingLowerStarIso`). -/
instance isIso_mateEquiv_finiteEtaleReadingMapDerivedUpperStarIso (f : Z ⟶ Y) :
    IsIso (mateEquiv (IntegersModPowRingObj.boundedConstructibleUpperStarLowerStarAdjunction ℓ E n
        f)
      (Etale.mapDerivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1}
          (integersModPowCoeff.{u} ℓ E n)) f.left)
      (TwoSquare.mk _ _ _ _ (finiteEtaleReadingMapDerivedUpperStarIso ℓ E n f).inv)) :=
  isIso_mateEquiv_of_fullyFaithful _ _ (finiteEtaleReadingFullyFaithful
      (etaleOriginReading ℓ E n Y))
    (finiteEtaleReadingFullyFaithful (etaleOriginReading ℓ E n Z)) _
    (finiteEtaleReadingLowerStarIso ℓ E n f).symm

/-- The mate `Rf_* ⋙ red_Y ⟶ red_Z ⋙ Rf_*` is an isomorphism: it is the vertical pasting of the
mates for the condensed reduction and for the étale reading, both invertible. -/
instance isIso_etaleReductionLowerStarMate (f : Z ⟶ Y) :
    IsIso (etaleReductionLowerStarMate ℓ E n f) := by
  have := isNoetherian_of_locallyOfFiniteType Z.hom
  have := isNoetherian_of_locallyOfFiniteType Y.hom
  have := isIso_boundedConstructibleLowerStarIntegersModPowReduction' ℓ E n f
  have : IsIso (mateEquiv (PadicIntegersRingObj.boundedConstructibleUpperStarLowerStarAdjunction
      ℓ E f) (IntegersModPowRingObj.boundedConstructibleUpperStarLowerStarAdjunction ℓ E n f)
      (TwoSquare.mk _ _ _ _ (boundedConstructibleUpperStarIntegersModPowReductionIso ℓ E n
          f).inv)) :=
    inferInstanceAs (IsIso (boundedConstructibleLowerStarIntegersModPowReduction ℓ E n f))
  have key : etaleReductionLowerStarMate ℓ E n f =
      TwoSquare.vComp (mateEquiv
          (PadicIntegersRingObj.boundedConstructibleUpperStarLowerStarAdjunction ℓ E f)
        (IntegersModPowRingObj.boundedConstructibleUpperStarLowerStarAdjunction ℓ E n f)
        (TwoSquare.mk _ _ _ _ (boundedConstructibleUpperStarIntegersModPowReductionIso ℓ E n
            f).inv))
        (mateEquiv (IntegersModPowRingObj.boundedConstructibleUpperStarLowerStarAdjunction ℓ E n f)
        (Etale.mapDerivedUpperStarLowerStarAdjunction _ f.left)
        (TwoSquare.mk _ _ _ _ (finiteEtaleReadingMapDerivedUpperStarIso ℓ E n f).inv)) := by
    rw [etaleReductionLowerStarMate, etaleReductionMapDerivedUpperStarIso_inv_eq_hComp]
    exact mateEquiv_vcomp _ _ _ _ _
  rw [key]
  exact TwoSquare.isIso_vComp _ _

/-- **Reduction modulo `ℓⁿ` commutes with the pushforward** along any morphism `f`, by the mate
of the commutation with pullback: `Rf_* ⋙ red_Y ≅ red_Z ⋙ Rf_*`. -/
noncomputable def etaleReductionLowerStarMateIso (f : Z ⟶ Y) :
    PadicIntegersRingObj.boundedConstructibleLowerStar ℓ E f ⋙ etaleReduction ℓ E n Y ≅
      etaleReduction ℓ E n Z ⋙ R(Etale.lowerStar (ModuleCat.{u + 1}
          (integersModPowCoeff.{u} ℓ E n)) f.left) :=
  asIso (etaleReductionLowerStarMate ℓ E n f)

/-- The underlying morphism of `etaleReductionLowerStarMateIso` is the mate. -/
lemma etaleReductionLowerStarMateIso_hom (f : Z ⟶ Y) :
    (etaleReductionLowerStarMateIso ℓ E n f).hom = etaleReductionLowerStarMate ℓ E n f :=
  rfl

/-- The comparison `etaleReductionLowerStarMateIso` is compatible with the units of the
adjunctions `Lf^* ⊣ Rf_*`, through the pullback comparison `etaleReductionUpperStarIso`. -/
lemma etaleReduction_map_unit_comp_etaleReductionLowerStarMateIso (f : Z ⟶ Y)
    (K : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    (etaleReduction ℓ E n Y).map
        ((PadicIntegersRingObj.boundedConstructibleUpperStarLowerStarAdjunction ℓ E f).unit.app
          K) ≫
      (etaleReductionLowerStarMateIso ℓ E n f).hom.app
        ((boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ f).obj K) ≫
      (R(Etale.lowerStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) f.left)).map
        ((etaleReductionUpperStarIso ℓ E n f).hom.app K) =
    (Etale.derivedUpperStarLowerStarAdjunction
      (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) f.left).unit.app
        ((etaleReduction ℓ E n Y).obj K) := by
  have u₁ := unit_mateEquiv (PadicIntegersRingObj.boundedConstructibleUpperStarLowerStarAdjunction
      ℓ E f) (Etale.mapDerivedUpperStarLowerStarAdjunction
        (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) f.left)
      (TwoSquare.mk _ _ _ _ (etaleReductionMapDerivedUpperStarIso ℓ E n f).inv) K
  have u₂ := congrArg (fun adj ↦ adj.unit.app ((etaleReduction ℓ E n Y).obj K))
    (Etale.mapDerivedUpperStarLowerStarAdjunction_eq
      (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) f.left)
  simp only [Adjunction.ofNatIsoLeft, NatTrans.comp_app,
    Functor.whiskerRight_app] at u₂
  rw [etaleReductionLowerStarMateIso_hom, etaleReductionLowerStarMate, reassoc_of% u₁, u₂]
  simp [etaleReductionMapDerivedUpperStarIso, ← Functor.map_comp]

end LowerStar

section OpenImmersion

variable {U X : Over (Spec (.of k))} [LocallyOfFiniteType U.hom] [QuasiCompact U.hom]
  [IsSeparated U.hom] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  (j : U ⟶ X) [IsOpenImmersion j.left]

/-- The mate of `etaleReductionMapDerivedUpperStarIso` under the adjunctions `j_! ⊣ j^*` of an open
immersion: the comparison `red_U ⋙ j_! ⟶ j_! ⋙ red_X`. -/
noncomputable def etaleReductionOpenImmersionLowerShriekSquare :
    TwoSquare (etaleReduction ℓ E n U)
      (boundedConstructibleOpenImmersionLowerShriek (Profinite.padicIntegersRingObj ℓ E) ℓ j)
      (Etale.openImmersionLowerShriek (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n))
          j.left).mapDerivedCategory (etaleReduction ℓ E n X) :=
  (mateEquiv (boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction
      (Profinite.padicIntegersRingObj ℓ E) ℓ j)
    (Etale.openImmersionLowerShriekUpperStarAdjunction (ModuleCat.{u + 1}
        (integersModPowCoeff.{u} ℓ E n)) j.left).mapDerivedCategoryAdjunction).symm
    (etaleReductionMapDerivedUpperStarIso ℓ E n j).hom

-- Unifying the unit formula of the mate with the comparison unfolds deep instance terms.
set_option maxRecDepth 20000 in
/-- The comparison `red_U ⋙ j_! ⟶ j_! ⋙ red_X` is an isomorphism: it is checked after restriction
to the open `U`, where it is identified through the invertible units of the adjunctions
`j_! ⊣ j^*` with the commutation with pullback, and to the closed complement of `U`, where its
source and target vanish. -/
instance isIso_etaleReductionOpenImmersionLowerShriekSquare :
    IsIso (etaleReductionOpenImmersionLowerShriekSquare ℓ E n j) := by
  let adj₁ := boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction
    (Profinite.padicIntegersRingObj ℓ E) ℓ j
  let adj₂ := (Etale.openImmersionLowerShriekUpperStarAdjunction (ModuleCat.{u + 1}
      (integersModPowCoeff.{u} ℓ E n)) j.left).mapDerivedCategoryAdjunction
  have : IsIso adj₁.unit := by
    have ff := fullyFaithfulBoundedConstructibleOpenImmersionLowerShriek
      (Profinite.padicIntegersRingObj ℓ E) ℓ j
    have := ff.full
    have := ff.faithful
    infer_instance
  have : IsIso adj₂.unit := Adjunction.isIso_mapDerivedCategoryAdjunction_unit _
  have (K : Dᵇc(U.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
      IsIso ((etaleReductionOpenImmersionLowerShriekSquare ℓ E n j).app K) := by
    let i := overClosedComplement j
    refine (Etale.jointlyReflectIsomorphisms_mapDerivedCategoryUpperStar' (ModuleCat.{u + 1}
        (integersModPowCoeff.{u} ℓ E n)) j.left i.left
      (range_overClosedComplement j)).isIso_of_pairFunctor _ ?_ ?_
    · have h := unit_mateEquiv_symm adj₁ adj₂ (etaleReductionMapDerivedUpperStarIso ℓ E n j).hom K
      have hc : IsIso ((etaleReduction ℓ E n U).map (adj₁.unit.app K) ≫
          (etaleReductionMapDerivedUpperStarIso ℓ E n j).hom.app
            ((boundedConstructibleOpenImmersionLowerShriek
              (Profinite.padicIntegersRingObj ℓ E) ℓ j).obj K)) := inferInstance
      rw [h] at hc
      exact @IsIso.of_isIso_comp_left _ _ _ _ _ (adj₂.unit.app _) _ _ hc
    · have hd : Disjoint (Set.range i.left.base) (Set.range j.left.base) :=
        (isCompl_range_overClosedComplement j).disjoint
      have h₁ : IsZero ((Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n))
          i.left).mapDerivedCategory.obj
          ((Etale.openImmersionLowerShriek (ModuleCat.{u + 1}
              (integersModPowCoeff.{u} ℓ E n)) j.left).mapDerivedCategory.obj
            ((etaleReduction ℓ E n U).obj K))) :=
        Etale.isZero_mapDerivedCategoryUpperStar_obj_openImmersionLowerShriek_of_disjoint_range
          (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) j.left i.left hd _
      have h₂ : IsZero ((Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n))
          i.left).mapDerivedCategory.obj
          ((etaleReduction ℓ E n X).obj
            ((boundedConstructibleOpenImmersionLowerShriek
              (Profinite.padicIntegersRingObj ℓ E) ℓ j).obj K))) := by
        have := Functor.preservesZeroMorphisms_of_iso
          (etaleReductionIsoDerivedEtaleReduction ℓ E n (overClosedComplementObj j)).symm
        exact (Functor.map_isZero (etaleReduction ℓ E n (overClosedComplementObj j))
          (isZero_boundedConstructibleUpperStar_obj_openImmersionLowerShriek
            (Profinite.padicIntegersRingObj ℓ E) ℓ j i hd.symm K)).of_iso
          ((etaleReductionMapDerivedUpperStarIso ℓ E n i).app _).symm
      exact ⟨0, h₁.eq_of_src _ _, h₂.eq_of_src _ _⟩
  exact NatIso.isIso_of_isIso_app _

/-- **Reduction modulo `ℓⁿ` commutes with extension by zero** along an open immersion `j`, by the
mate of the commutation with pullback: `j_! ⋙ red_X ≅ red_U ⋙ j_!`. -/
noncomputable def etaleReductionOpenImmersionLowerShriekIso :
    boundedConstructibleOpenImmersionLowerShriek (Profinite.padicIntegersRingObj ℓ E) ℓ j ⋙
        etaleReduction ℓ E n X ≅
      etaleReduction ℓ E n U ⋙ (Etale.openImmersionLowerShriek (ModuleCat.{u + 1}
          (integersModPowCoeff.{u} ℓ E n)) j.left).mapDerivedCategory :=
  (asIso (etaleReductionOpenImmersionLowerShriekSquare ℓ E n j)).symm

/-- The inverse of `etaleReductionOpenImmersionLowerShriekIso` is the mate. -/
lemma etaleReductionOpenImmersionLowerShriekIso_inv :
    (etaleReductionOpenImmersionLowerShriekIso ℓ E n j).inv =
      etaleReductionOpenImmersionLowerShriekSquare ℓ E n j :=
  rfl

end OpenImmersion

end AlgebraicGeometry.ProEtale.CondensedRing
