/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.Exceptional.ExceptionalSystemCanonicalShifts
public import WeilConjectures.Mathlib.CategoryTheory.Shift.Adjunction
public import WeilConjectures.Mathlib.CategoryTheory.Shift.CommShift
public import WeilConjectures.Mathlib.Algebra.Homology.HomotopyCategory.Shift

/-!
# The exceptional system comparison commutes with shifts

For the canonical shifts of `ExceptionalSystemCanonicalShifts`, the comparison map
`exceptionalSystemComparison R` from the transported étale compact support to the pro-étale
compact support, and its origin variant `exceptionalSystemOriginComparison R`, commute with
shifts.

## Main statements

* `SheafOfModules.CoefficientDerivedImage.inverseFactors_commShift`: the factorization of an
  inverse image through the localization functors commutes with shifts.
* `SheafOfModules.CoefficientDerivedImage.square_commShift`: an isomorphism of composites of
  inverse images which is the localization of an ordinary isomorphism commutes with shifts.
* `AlgebraicGeometry.ExceptionalSystemPullbackSquare.square_commShift`: the derived square of a
  system pullback square commutes with shifts.
* `AlgebraicGeometry.exceptionalSystemComparison_commShift`,
  `AlgebraicGeometry.exceptionalSystemOriginComparison_commShift`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

namespace SheafOfModules.CoefficientDerivedImage

universe d a b av bv

section Factors

variable {A : Type a} {B : Type b} [Category.{av} A] [Category.{bv} B]
  [Abelian A] [Abelian B] [HasDerivedCategory.{d} A] [HasDerivedCategory.{d} B]
  {F : A ⥤ B} {G : B ⥤ A} [F.Additive] [G.Additive] {adj : F ⊣ G}
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- The factorization of the inverse image through the localization functors is the
comparison with `F.mapDerivedCategory` followed by its factorization. -/
lemma inverseFactors_hom_eq (T : CoefficientDerivedImage F G adj) :
    T.inverseFactors.hom = whiskerLeft DerivedCategory.Q T.inverseIso.hom ≫
      F.mapDerivedCategoryFactors.hom := by
  ext K
  simp [inverseIso, Localization.liftNatIso, Localization.liftNatTrans_app,
    Localization.Lifting.iso]

/-- The factorization of the inverse image through the localization functors commutes with
shifts. -/
lemma inverseFactors_commShift (T : CoefficientDerivedImage F G adj) :
    letI := T.inverseShift
    NatTrans.CommShift T.inverseFactors.hom ℤ := by
  let := T.inverseShift
  have := T.inverseIso_commShift
  have h : NatTrans.CommShift (whiskerLeft DerivedCategory.Q T.inverseIso.hom ≫
      F.mapDerivedCategoryFactors.hom) ℤ := inferInstance
  rw [← inverseFactors_hom_eq] at h
  exact h

end Factors

section Square

universe a₁ a₂ b₁ b₂ av₁ av₂ bv₁ bv₂

variable {A₁ : Type a₁} {A₂ : Type a₂} {B₁ : Type b₁} {B₂ : Type b₂}
  [Category.{av₁} A₁] [Category.{av₂} A₂] [Category.{bv₁} B₁] [Category.{bv₂} B₂]
  [Abelian A₁] [Abelian A₂] [Abelian B₁] [Abelian B₂]
  [HasDerivedCategory.{d} A₁] [HasDerivedCategory.{d} A₂]
  [HasDerivedCategory.{d} B₁] [HasDerivedCategory.{d} B₂]
  {F : A₁ ⥤ A₂} {GF : A₂ ⥤ A₁} [F.Additive] [GF.Additive] {adjF : F ⊣ GF}
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {P : A₂ ⥤ B₂} {GP : B₂ ⥤ A₂} [P.Additive] [GP.Additive] {adjP : P ⊣ GP}
  [PreservesFiniteLimits P] [PreservesFiniteColimits P]
  {E : A₁ ⥤ B₁} {GE : B₁ ⥤ A₁} [E.Additive] [GE.Additive] {adjE : E ⊣ GE}
  [PreservesFiniteLimits E] [PreservesFiniteColimits E]
  {F' : B₁ ⥤ B₂} {GF' : B₂ ⥤ B₁} [F'.Additive] [GF'.Additive] {adjF' : F' ⊣ GF'}
  [PreservesFiniteLimits F'] [PreservesFiniteColimits F']

/-- An isomorphism of composites of inverse images of derived images which, on complexes, is
the localization of an isomorphism of the underlying exact functors, commutes with shifts. -/
theorem square_commShift (T₁ : CoefficientDerivedImage F GF adjF)
    (T₂ : CoefficientDerivedImage P GP adjP) (T₃ : CoefficientDerivedImage E GE adjE)
    (T₄ : CoefficientDerivedImage F' GF' adjF') (ord : F ⋙ P ≅ E ⋙ F')
    (sq : T₁.inverse ⋙ T₂.inverse ≅ T₃.inverse ⋙ T₄.inverse)
    (h : ∀ K : CochainComplex A₁ ℤ,
      sq.hom.app (DerivedCategory.Q.obj K) ≫ T₄.inverse.map (T₃.inverseFactors.hom.app K) ≫
        T₄.inverseFactors.hom.app ((E.mapHomologicalComplex (.up ℤ)).obj K) =
      T₂.inverse.map (T₁.inverseFactors.hom.app K) ≫
        T₂.inverseFactors.hom.app ((F.mapHomologicalComplex (.up ℤ)).obj K) ≫
        DerivedCategory.Q.map ((NatIso.mapHomologicalComplex ord (.up ℤ)).hom.app K)) :
    letI := T₁.inverseShift
    letI := T₂.inverseShift
    letI := T₃.inverseShift
    letI := T₄.inverseShift
    NatTrans.CommShift sq.hom ℤ := by
  let := T₁.inverseShift
  let := T₂.inverseShift
  let := T₃.inverseShift
  let := T₄.inverseShift
  have := T₁.inverseFactors_commShift
  have := T₂.inverseFactors_commShift
  have := T₃.inverseFactors_commShift
  have := T₄.inverseFactors_commShift
  have e : whiskerLeft DerivedCategory.Q sq.hom =
      (Functor.associator _ _ _).inv ≫ whiskerRight T₁.inverseFactors.hom T₂.inverse ≫
        (Functor.associator _ _ _).hom ≫
        whiskerLeft (F.mapHomologicalComplex (.up ℤ)) T₂.inverseFactors.hom ≫
        (Functor.associator _ _ _).inv ≫
        whiskerRight (Functor.mapHomologicalComplexCompIso ord (.up ℤ)).hom DerivedCategory.Q ≫
        whiskerRight (Functor.mapHomologicalComplexCompIso (Iso.refl (E ⋙ F')) (.up ℤ)).inv
          DerivedCategory.Q ≫
        (Functor.associator _ _ _).hom ≫
        whiskerLeft (E.mapHomologicalComplex (.up ℤ)) T₄.inverseFactors.inv ≫
        (Functor.associator _ _ _).inv ≫ whiskerRight T₃.inverseFactors.inv T₄.inverse ≫
        (Functor.associator _ _ _).hom := by
    ext K
    have hK := h K
    have hc : (Functor.mapHomologicalComplexCompIso ord (.up ℤ)).hom.app K ≫
        (Functor.mapHomologicalComplexCompIso (Iso.refl (E ⋙ F')) (.up ℤ)).inv.app K =
        (NatIso.mapHomologicalComplex ord (.up ℤ)).hom.app K := by
      ext i
      simp
    rw [← hc, Functor.map_comp] at hK
    rw [← cancel_mono (T₄.inverse.map (T₃.inverseFactors.hom.app K) ≫
      T₄.inverseFactors.hom.app ((E.mapHomologicalComplex (.up ℤ)).obj K))]
    simp only [NatTrans.comp_app, whiskerLeft_app, whiskerRight_app, associator_hom_app,
      associator_inv_app, Category.id_comp, Category.assoc] at hK ⊢
    rw [hK]
    simp
  have : NatTrans.CommShift (whiskerLeft DerivedCategory.Q sq.hom) ℤ := by
    rw [e]
    infer_instance
  refine NatTrans.CommShift.of_whiskerLeft sq.hom DerivedCategory.Q fun X ↦ ?_
  obtain ⟨K, ⟨i⟩⟩ := (Localization.essSurj DerivedCategory.Q
    (HomologicalComplex.quasiIso A₁ (.up ℤ))).mem_essImage X
  exact ⟨K, i.inv, inferInstance⟩

end Square

end SheafOfModules.CoefficientDerivedImage

universe u
open SheafOfModules
namespace AlgebraicGeometry

variable {O : Type (u + 1)} [CommRing O] {ell : O}

/-- The derived square of a system pullback square commutes with the canonical shifts of the
four inverse images. -/
theorem ExceptionalSystemPullbackSquare.square_commShift
    {T S : Scheme.{u}} {g : T ⟶ S}
    {PT : StrictEtaleEvaluation T O ell} {PS : StrictEtaleEvaluation S O ell}
    {CT : ExceptionalSystemSiteComparison O ell T PT}
    {CS : ExceptionalSystemSiteComparison O ell S PS}
    {E : StrictEtaleOrdinaryImage O ell g} {P : ExceptionalProOrdinaryImage O ell g}
    {ED : CoefficientSystemDerivedImage.{u + 1, u, u + 1, u, u + 1, u + 2}
      (J := S.smallEtaleTopology) (K := T.smallEtaleTopology) O ell _ _ _ E PS PT}
    {PD : CoefficientSystemDerivedImage.{u + 1, u, u + 1, u, u + 1, u + 2}
      (J := Scheme.ProEt.topology S) (K := Scheme.ProEt.topology T) O ell _ _ _ P
      CS.proEvaluation CT.proEvaluation}
    (record : ExceptionalSystemPullbackSquare g CT CS E P ED PD)
    [PreservesFiniteLimits E.inverse] [PreservesFiniteColimits E.inverse]
    [PreservesFiniteLimits P.inverse] [PreservesFiniteColimits P.inverse] :
    letI := siteInverseShift CS
    letI := siteInverseShift CT
    letI := ED.system.inverseShift
    letI := PD.system.inverseShift
    NatTrans.CommShift record.square.hom ℤ := by
  let : PreservesFiniteLimits CS.ordinary.inverse := CS.ordinary.systemExact.1
  let : PreservesFiniteColimits CS.ordinary.inverse := CS.ordinary.systemExact.2
  let : PreservesFiniteLimits CT.ordinary.inverse := CT.ordinary.systemExact.1
  let : PreservesFiniteColimits CT.ordinary.inverse := CT.ordinary.systemExact.2
  exact CoefficientDerivedImage.square_commShift CS.image.system PD.system ED.system
    CT.image.system record.ordinary record.square record.property.2.2.2.2

variable {X Y : Scheme.{u}} {f : X ⟶ Y} {c : Compactification f}
  {S : StrictEtaleCompactSupport O ell c}
  {CX : ExceptionalSystemSiteComparison O ell X S.PX}
  {CY : ExceptionalSystemSiteComparison O ell Y S.PY}
  {CZ : ExceptionalSystemSiteComparison O ell c.Z S.PZ}
  {P : ExceptionalProCompactSupport O ell c
    CX.proEvaluation CY.proEvaluation CZ.proEvaluation}

/-- The proper base change mate of the comparison commutes with shifts. -/
theorem exceptionalSystemProperMate_commShift
    (R : ExceptionalSystemCompactificationComparison S CX CY CZ P) :
    letI := siteInverseShift CY
    letI := siteInverseShift CZ
    letI := etaleProperShift S
    letI := proProperShift P
    NatTrans.CommShift
      (mateEquiv S.properDerived.system.adjunction P.val.properDerived.system.adjunction
        (.mk _ _ _ _ R.properSquare.square.hom)) ℤ := by
  let : PreservesFiniteLimits S.properImage.inverse := S.properImage.systemExact.1
  let : PreservesFiniteColimits S.properImage.inverse := S.properImage.systemExact.2
  let : PreservesFiniteLimits P.val.properImage.inverse := P.val.properImage.systemExact.1
  let : PreservesFiniteColimits P.val.properImage.inverse := P.val.properImage.systemExact.2
  let := siteInverseShift CY
  let := siteInverseShift CZ
  let := S.properDerived.system.inverseShift
  let := P.val.properDerived.system.inverseShift
  let := etaleProperShift S
  let := proProperShift P
  have := S.properDerived.system.adjunction_commShift
  have := P.val.properDerived.system.adjunction_commShift
  have : NatTrans.CommShift R.properSquare.square.hom ℤ :=
    R.properSquare.square_commShift
  exact NatTrans.CommShift.mateEquiv _ _ _

/-- The open comparison commutes with shifts. -/
theorem exceptionalSystemOpenComparison_commShift
    (R : ExceptionalSystemCompactificationComparison S CX CY CZ P) :
    letI := siteInverseShift CX
    letI := siteInverseShift CZ
    letI := etaleOpenShift S
    letI := proOpenShift P
    NatTrans.CommShift R.openComparison.hom ℤ := by
  let : PreservesFiniteLimits S.openImage.inverse := S.openImage.systemExact.1
  let : PreservesFiniteColimits S.openImage.inverse := S.openImage.systemExact.2
  let : PreservesFiniteLimits P.val.openImage.inverse := P.val.openImage.systemExact.1
  let : PreservesFiniteColimits P.val.openImage.inverse := P.val.openImage.systemExact.2
  let := siteInverseShift CX
  let := siteInverseShift CZ
  let := S.openDerived.system.inverseShift
  let := P.val.openDerived.system.inverseShift
  let := etaleOpenShift S
  let := proOpenShift P
  have : S.derivedOpenAdjunction.CommShift ℤ :=
    S.derivedOpenAdjunction.commShift_of_rightAdjoint ℤ
  have : P.val.derivedOpenAdjunction.CommShift ℤ :=
    P.val.derivedOpenAdjunction.commShift_of_rightAdjoint ℤ
  have : NatTrans.CommShift R.openSquare.square.hom ℤ := R.openSquare.square_commShift
  have hm : NatTrans.CommShift
      ((mateEquiv S.derivedOpenAdjunction P.val.derivedOpenAdjunction).symm
        R.openSquare.square.inv) ℤ := by
    dsimp only [mateEquiv, Equiv.coe_fn_symm_mk]
    infer_instance
  have e : (mateEquiv S.derivedOpenAdjunction P.val.derivedOpenAdjunction).symm
      R.openSquare.square.inv = R.openComparison.inv :=
    (Equiv.symm_apply_eq _).2 R.property.1.symm
  have hinv : NatTrans.CommShift R.openComparison.inv ℤ := e ▸ hm
  have : NatTrans.CommShift R.openComparison.symm.hom ℤ := hinv
  exact NatTrans.CommShift.of_iso_inv R.openComparison.symm ℤ

/-- The exceptional system comparison commutes with the canonical shifts. -/
theorem exceptionalSystemComparison_commShift
    (R : ExceptionalSystemCompactificationComparison S CX CY CZ P) :
    letI := etaleSupportShift S
    letI := siteInverseShift CY
    letI := siteInverseShift CX
    letI := exceptionalProSupportShift P
    NatTrans.CommShift (exceptionalSystemComparison R) ℤ := by
  let := siteInverseShift CX
  let := siteInverseShift CY
  let := siteInverseShift CZ
  let := etaleOpenShift S
  let := etaleProperShift S
  let := proOpenShift P
  let := proProperShift P
  have := exceptionalSystemProperMate_commShift R
  have := exceptionalSystemOpenComparison_commShift R
  exact inferInstanceAs (NatTrans.CommShift
    ((Functor.associator _ _ _).hom ≫
    whiskerLeft S.derivedOpen
      (mateEquiv S.properDerived.system.adjunction P.val.properDerived.system.adjunction
        (.mk _ _ _ _ R.properSquare.square.hom)) ≫
    (Functor.associator _ _ _).inv ≫
    whiskerRight R.openComparison.hom P.val.properDerived.system.direct ≫
    (Functor.associator CX.image.system.inverse P.val.derivedOpen
      P.val.properDerived.system.direct).hom) ℤ)

/-- The exceptional system comparison on origin systems commutes with the canonical shifts. -/
theorem exceptionalSystemOriginComparison_commShift
    (R : ExceptionalSystemCompactificationComparison S CX CY CZ P) :
    letI := siteDirectShift CX
    letI := etaleSupportShift S
    letI := siteInverseShift CY
    letI := exceptionalProSupportShift P
    NatTrans.CommShift (exceptionalSystemOriginComparison R) ℤ := by
  let := siteInverseShift CX
  let := siteDirectShift CX
  let := etaleSupportShift S
  let := siteInverseShift CY
  let := exceptionalProSupportShift P
  have := exceptionalSystemComparison_commShift R
  have := siteAdjunction_commShift CX
  exact inferInstanceAs (NatTrans.CommShift
    (whiskerLeft CX.image.system.direct (exceptionalSystemComparison R) ≫
      (Functor.associator _ _ _).inv ≫
      whiskerRight CX.image.system.adjunction.counit (exceptionalProSupport P) ≫
      (Functor.leftUnitor _).hom) ℤ)

end AlgebraicGeometry
