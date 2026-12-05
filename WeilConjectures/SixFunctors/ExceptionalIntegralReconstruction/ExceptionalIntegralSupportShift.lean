/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.SixFunctors.ExceptionalIntegralReconstruction.ExceptionalIntegralSystemLeftBridge
public import WeilConjectures.AlgebraicGeometry.Exceptional.ExceptionalSystemCanonicalShifts
public import WeilConjectures.Mathlib.CategoryTheory.Shift.Adjunction
public import WeilConjectures.Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import WeilConjectures.CategoryTheory.Adjunction.SmoothPurity.ExactDerivedAdjunctionUnitShift
public import WeilConjectures.CategoryTheory.Shift.CommShiftExt

/-!
# The transported proper/open shift is the canonical one

The shift `supportShift` on the pro-étale compact support, transported from the shifts of the
system operations along `supportComparison`, agrees with the canonical shift
`exceptionalProSupportShift` (left adjoint shift on the open extension, right adjoint shift on
the proper direct image).

## Main statements

* `derivedInverseBridge_commShift`, `openBridge_commShift`, `properBridge_commShift`: the
  bridges between pro-étale and system operations commute with the canonical shifts.
* `supportComparison_commShift`: `supportComparison` commutes with the canonical shifts.
* `supportShift_eq`: the transported shift is the canonical one.

## Implementation details

All shift compatibilities are first proved for abstract categories (`localizedInverseBridge`,
`openWordBridge`, `wordBridge`), whose formulas are those of the concrete bridges, so that the
concrete statements follow by unfolding. Composites of functors are reassociated explicitly,
since the shifts on `(F ⋙ G) ⋙ H` and `F ⋙ G ⋙ H` are not definitionally equal.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall

attribute [local semireducible] AlgebraicGeometry.exceptionalProSystemDerived
  AlgebraicGeometry.exceptionalProLevelDerived AlgebraicGeometry.strictEtaleLevelDerived

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory

variable {A : Type*} [AddMonoid A]

namespace Adjunction

variable {C D : Type*} [Category* C] [Category* D] [HasShift C A] [HasShift D A]

/-- The isomorphism of left adjoints given by uniqueness of adjoints commutes with shifts. -/
theorem leftAdjointUniq_commShift {F F' : C ⥤ D} {G : D ⥤ C} [F.CommShift A] [F'.CommShift A]
    [G.CommShift A] (adj1 : F ⊣ G) (adj2 : F' ⊣ G) [adj1.CommShift A] [adj2.CommShift A] :
    NatTrans.CommShift (leftAdjointUniq adj1 adj2).hom A := by
  have h : (leftAdjointUniq adj1 adj2).hom = F.leftUnitor.inv ≫
      Functor.whiskerRight adj2.unit F ≫ (Functor.associator F' G F).hom ≫
      Functor.whiskerLeft F' adj1.counit ≫ F'.rightUnitor.hom := by
    ext x
    apply (adj1.homEquiv _ _).injective
    rw [homEquiv_leftAdjointUniq_hom_app]
    simp [Adjunction.homEquiv_unit]
  rw [h]
  infer_instance

/-- The isomorphism of right adjoints given by uniqueness of adjoints commutes with shifts. -/
theorem rightAdjointUniq_commShift {F : C ⥤ D} {G G' : D ⥤ C} [F.CommShift A] [G.CommShift A]
    [G'.CommShift A] (adj1 : F ⊣ G) (adj2 : F ⊣ G') [adj1.CommShift A] [adj2.CommShift A] :
    NatTrans.CommShift (rightAdjointUniq adj1 adj2).hom A := by
  have h : (rightAdjointUniq adj1 adj2).hom = G.rightUnitor.inv ≫
      Functor.whiskerLeft G adj2.unit ≫ (Functor.associator G F G').inv ≫
      Functor.whiskerRight adj1.counit G' ≫ G'.leftUnitor.hom := by
    ext x
    apply (adj2.homEquiv _ _).symm.injective
    rw [homEquiv_symm_rightAdjointUniq_hom_app]
    simp [Adjunction.homEquiv_counit]
  rw [h]
  infer_instance

/-- An adjunction commuting with shifts, transported along an isomorphism of right adjoints
commuting with shifts, commutes with shifts. -/
theorem commShift_ofNatIsoRight {F : C ⥤ D} {G H : D ⥤ C} [F.CommShift A] [G.CommShift A]
    [H.CommShift A] (adj : F ⊣ G) (iso : G ≅ H) [adj.CommShift A]
    [NatTrans.CommShift iso.hom A] :
    (adj.ofNatIsoRight iso).CommShift A := by
  have hu : (adj.ofNatIsoRight iso).unit = adj.unit ≫ Functor.whiskerLeft F iso.hom := by
    ext X
    simp [Adjunction.ofNatIsoRight]
  refine Adjunction.CommShift.mk' _ _ ?_
  rw [hu]
  infer_instance

end Adjunction

namespace Equivalence

variable {X₀ PX Z₀ PZ : Type*} [Category* X₀] [Category* PX] [Category* Z₀] [Category* PZ]
  [HasShift X₀ A] [HasShift PX A] [HasShift Z₀ A] [HasShift PZ A]

/-- The adjunction `Z⁻¹ ⊣ Z` of an equivalence, with its functors written as `Z.inverse` and
`Z.functor`. -/
abbrev symmAdj (Z : Z₀ ≌ PZ) : Z.inverse ⊣ Z.functor := Z.symm.toAdjunction

/-- The adjunction `Z⁻¹ ⊣ Z` commutes with shifts. -/
instance symmAdj_commShift (Z : Z₀ ≌ PZ) [Z.functor.CommShift A] [Z.inverse.CommShift A]
    [Z.CommShift A] : (symmAdj Z).CommShift A :=
  inferInstanceAs (Z.symm.CommShift A)

/-- The open word: for equivalences `A₀ : X₀ ≌ PX`, `Z : Z₀ ≌ PZ`, adjunctions `D ⊣ I` and
`S ⊣ R` and a bridge `Z ⋙ I ≅ R ⋙ A₀`, the left adjoint `A₀ ⋙ D ⋙ Z⁻¹` is identified with `S`
by uniqueness of adjoints. This is the formula of `openBridge`. -/
def openWordBridge (A₀ : X₀ ≌ PX) (Z : Z₀ ≌ PZ) {D : PX ⥤ PZ} {I : PZ ⥤ PX} (adjD : D ⊣ I)
    {S : X₀ ⥤ Z₀} {R : Z₀ ⥤ X₀} (adjS : S ⊣ R) (dB : Z.functor ⋙ I ≅ R ⋙ A₀.functor) :
    A₀.functor ⋙ D ⋙ Z.inverse ≅ S :=
  let adj := (A₀.toAdjunction.comp adjD).comp (symmAdj Z)
  let e : Z.functor ⋙ I ⋙ A₀.inverse ≅ R :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight dB _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ A₀.unitIso.symm ≪≫
      Functor.rightUnitor _
  (Functor.associator _ _ _).symm ≪≫ (adj.ofNatIsoRight e).leftAdjointUniq adjS

/-- The open word commutes with shifts. -/
theorem openWordBridge_commShift (A₀ : X₀ ≌ PX) (Z : Z₀ ≌ PZ) {D : PX ⥤ PZ} {I : PZ ⥤ PX}
    (adjD : D ⊣ I) {S : X₀ ⥤ Z₀} {R : Z₀ ⥤ X₀} (adjS : S ⊣ R)
    (dB : Z.functor ⋙ I ≅ R ⋙ A₀.functor) [A₀.functor.CommShift A] [A₀.inverse.CommShift A]
    [A₀.CommShift A] [Z.functor.CommShift A] [Z.inverse.CommShift A] [Z.CommShift A]
    [D.CommShift A] [I.CommShift A] [S.CommShift A] [R.CommShift A] [adjD.CommShift A]
    [adjS.CommShift A] [NatTrans.CommShift dB.hom A] :
    NatTrans.CommShift (openWordBridge A₀ Z adjD adjS dB).hom A := by
  let e : Z.functor ⋙ I ⋙ A₀.inverse ≅ R :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight dB _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ A₀.unitIso.symm ≪≫
      Functor.rightUnitor _
  have : NatTrans.CommShift e.hom A := by
    simp only [e, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom,
      Functor.isoWhiskerLeft_hom]
    infer_instance
  have : (((A₀.toAdjunction.comp adjD).comp (symmAdj Z)).ofNatIsoRight e).CommShift A :=
    Adjunction.commShift_ofNatIsoRight _ e
  have : NatTrans.CommShift ((((A₀.toAdjunction.comp adjD).comp (symmAdj Z)).ofNatIsoRight
      e).leftAdjointUniq adjS).hom A :=
    Adjunction.leftAdjointUniq_commShift _ _
  have h : (openWordBridge A₀ Z adjD adjS dB).hom = (Functor.associator _ _ _).inv ≫
      ((((A₀.toAdjunction.comp adjD).comp (symmAdj Z)).ofNatIsoRight e).leftAdjointUniq
        adjS).hom := rfl
  rw [h]
  infer_instance

/-- The proper word: for equivalences `Z : Z₀ ≌ PZ`, `B : Y₀ ≌ PY`, adjunctions `J ⊣ P` and
`R ⊣ T` and a bridge `B ⋙ J ≅ R ⋙ Z`, the right adjoint `Z ⋙ P ⋙ B⁻¹` is identified with `T`
by uniqueness of adjoints. This is the formula of `properBridge`. -/
def properWordBridge {Y₀ PY : Type*} [Category* Y₀] [Category* PY] (Z : Z₀ ≌ PZ)
    (B : Y₀ ≌ PY) {J : PY ⥤ PZ} {P : PZ ⥤ PY} (adjP : J ⊣ P) {R : Y₀ ⥤ Z₀} {T : Z₀ ⥤ Y₀}
    (adjT : R ⊣ T) (dB : B.functor ⋙ J ≅ R ⋙ Z.functor) :
    Z.functor ⋙ P ⋙ B.inverse ≅ T :=
  let adj := (B.toAdjunction.comp adjP).comp (symmAdj Z)
  let e : (B.functor ⋙ J) ⋙ Z.inverse ≅ R :=
    Functor.isoWhiskerRight dB _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ Z.unitIso.symm ≪≫ Functor.rightUnitor _
  (adj.ofNatIsoLeft e).rightAdjointUniq adjT

/-- The proper word commutes with shifts. -/
theorem properWordBridge_commShift {Y₀ PY : Type*} [Category* Y₀] [Category* PY]
    [HasShift Y₀ A] [HasShift PY A] (Z : Z₀ ≌ PZ) (B : Y₀ ≌ PY) {J : PY ⥤ PZ} {P : PZ ⥤ PY}
    (adjP : J ⊣ P) {R : Y₀ ⥤ Z₀} {T : Z₀ ⥤ Y₀} (adjT : R ⊣ T)
    (dB : B.functor ⋙ J ≅ R ⋙ Z.functor) [B.functor.CommShift A] [B.inverse.CommShift A]
    [B.CommShift A] [Z.functor.CommShift A] [Z.inverse.CommShift A] [Z.CommShift A]
    [J.CommShift A] [P.CommShift A] [R.CommShift A] [T.CommShift A] [adjP.CommShift A]
    [adjT.CommShift A] [NatTrans.CommShift dB.hom A] :
    NatTrans.CommShift (properWordBridge Z B adjP adjT dB).hom A := by
  let e : (B.functor ⋙ J) ⋙ Z.inverse ≅ R :=
    Functor.isoWhiskerRight dB _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ Z.unitIso.symm ≪≫ Functor.rightUnitor _
  have : NatTrans.CommShift e.hom A := by
    simp only [e, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom,
      Functor.isoWhiskerLeft_hom]
    infer_instance
  have : (((B.toAdjunction.comp adjP).comp (symmAdj Z)).ofNatIsoLeft e).CommShift A :=
    Adjunction.commShift_ofNatIsoLeft _ e
  exact Adjunction.rightAdjointUniq_commShift
    (((B.toAdjunction.comp adjP).comp (symmAdj Z)).ofNatIsoLeft e) adjT

end Equivalence

end CategoryTheory

namespace SheafOfModules.CoefficientDerivedImage

universe d a b av bv

variable {A : Type a} {B : Type b} [Category.{av} A] [Category.{bv} B]
  [Abelian A] [Abelian B] [HasDerivedCategory.{d} A] [HasDerivedCategory.{d} B]
  {F : A ⥤ B} {G : B ⥤ A} [F.Additive] [G.Additive] {adj : F ⊣ G}
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- The factorization of the inverse image of a derived image through `DerivedCategory.Q`
commutes with shifts. -/
theorem inverseFactors_commShift (T : CoefficientDerivedImage F G adj) :
    letI := T.inverseShift
    NatTrans.CommShift T.inverseFactors.hom ℤ := by
  let := T.inverseShift
  have := T.inverseIso_commShift
  have h : T.inverseFactors.hom = Functor.whiskerLeft DerivedCategory.Q T.inverseIso.hom ≫
      F.mapDerivedCategoryFactors.hom := by
    ext K
    simp [inverseIso, Localization.liftNatTrans_app, Localization.Lifting.iso]
  rw [h]
  infer_instance

end SheafOfModules.CoefficientDerivedImage

namespace WeilConjectures.ExceptionalIntegralReconstruction

section Abstract

universe d a₁ a₂ b₁ b₂ v₁ v₂ w₁ w₂

variable {A₁ : Type a₁} {A₂ : Type a₂} {B₁ : Type b₁} {B₂ : Type b₂} [Category.{v₁} A₁]
  [Category.{v₂} A₂] [Category.{w₁} B₁] [Category.{w₂} B₂] [Abelian A₁] [Abelian A₂]
  [Abelian B₁] [Abelian B₂] [HasDerivedCategory A₁] [HasDerivedCategory B₁]
  [HasDerivedCategory.{d} A₂] [HasDerivedCategory.{d} B₂]
  {F : A₂ ⥤ B₂} {G : B₂ ⥤ A₂} [F.Additive] [G.Additive] {adj : F ⊣ G}
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (cS : A₁ ⥤ A₂) (cT : B₁ ⥤ B₂) (p : A₁ ⥤ B₁) [cS.Additive] [cT.Additive] [p.Additive]
  [PreservesFiniteLimits cS] [PreservesFiniteColimits cS]
  [PreservesFiniteLimits cT] [PreservesFiniteColimits cT]
  [PreservesFiniteLimits p] [PreservesFiniteColimits p]

/-- Localization of an isomorphism `cS ⋙ F ≅ p ⋙ cT` of exact functors, through the inverse
image of a derived image of `F`. This is the formula of `derivedInverseBridge`. -/
def localizedInverseBridge (T : SheafOfModules.CoefficientDerivedImage F G adj)
    (β : cS ⋙ F ≅ p ⋙ cT) :
    cS.mapDerivedCategory ⋙ T.inverse ≅ p.mapDerivedCategory ⋙ cT.mapDerivedCategory :=
  let e : DerivedCategory.Q ⋙ cS.mapDerivedCategory ⋙ T.inverse ≅
      DerivedCategory.Q ⋙ p.mapDerivedCategory ⋙ cT.mapDerivedCategory :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight cS.mapDerivedCategoryFactors _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ T.inverseFactors ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight
        (Functor.mapHomologicalComplexCompIso β (.up ℤ) ≪≫
          (Functor.mapHomologicalComplexCompIso (Iso.refl _) (.up ℤ)).symm) _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ cT.mapDerivedCategoryFactors.symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight p.mapDerivedCategoryFactors.symm _ ≪≫
      Functor.associator _ _ _
  Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso _ (.up ℤ)) _ _ _ _ e

/-- The localized inverse bridge commutes with shifts. -/
theorem localizedInverseBridge_commShift (T : SheafOfModules.CoefficientDerivedImage F G adj)
    (β : cS ⋙ F ≅ p ⋙ cT) :
    letI := T.inverseShift
    NatTrans.CommShift (localizedInverseBridge cS cT p T β).hom ℤ := by
  let := T.inverseShift
  have := T.inverseFactors_commShift
  have : NatTrans.CommShift (Localization.Lifting.iso DerivedCategory.Q
      (HomologicalComplex.quasiIso A₁ (.up ℤ))
      (DerivedCategory.Q ⋙ cS.mapDerivedCategory ⋙ T.inverse)
      (cS.mapDerivedCategory ⋙ T.inverse)).hom ℤ := by
    dsimp only [Localization.Lifting.iso]
    infer_instance
  have : NatTrans.CommShift (Localization.Lifting.iso DerivedCategory.Q
      (HomologicalComplex.quasiIso A₁ (.up ℤ))
      (DerivedCategory.Q ⋙ p.mapDerivedCategory ⋙ cT.mapDerivedCategory)
      (p.mapDerivedCategory ⋙ cT.mapDerivedCategory)).hom ℤ := by
    dsimp only [Localization.Lifting.iso]
    infer_instance
  apply +allowSynthFailures NatTrans.CommShift.liftNatTrans
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom]
  infer_instance

end Abstract

section Conjugation

variable {A : Type*} [AddMonoid A]
  {C₁ D₁ C₂ D₂ : Type*} [Category* C₁] [Category* D₁] [Category* C₂] [Category* D₂]
  [HasShift C₁ A] [HasShift D₁ A] [HasShift C₂ A] [HasShift D₂ A]
  (A₀ : C₁ ≌ D₁) (B : C₂ ≌ D₂) {K : D₁ ⥤ D₂} {Q : C₁ ⥤ C₂}
  [A₀.functor.CommShift A] [A₀.inverse.CommShift A] [B.functor.CommShift A]
  [B.inverse.CommShift A] [K.CommShift A] [Q.CommShift A]

/-- `conjugateComparison` commutes with shifts when the comparison does. -/
theorem conjugateComparison_commShift (β : A₀.functor ⋙ K ⋙ B.inverse ≅ Q)
    [NatTrans.CommShift β.hom A] [NatTrans.CommShift A₀.counitIso.hom A]
    [NatTrans.CommShift B.counitIso.hom A] :
    NatTrans.CommShift (conjugateComparison A₀ B β).hom A := by
  have h : (conjugateComparison A₀ B β).hom =
      Functor.whiskerLeft A₀.inverse (Functor.whiskerRight β.inv B.functor) ≫
      Functor.whiskerLeft A₀.inverse
        (Functor.associator A₀.functor (K ⋙ B.inverse) B.functor).hom ≫
      (Functor.associator A₀.inverse A₀.functor _).inv ≫
      Functor.whiskerRight A₀.counitIso.hom _ ≫ (Functor.leftUnitor _).hom ≫
      (Functor.associator K B.inverse B.functor).hom ≫
      Functor.whiskerLeft K B.counitIso.hom ≫ (Functor.rightUnitor K).hom := by
    ext M
    simp [conjugateComparison]
  rw [h]
  infer_instance

variable {E₁ E₂ : Type*} [Category* E₁] [Category* E₂] [HasShift E₁ A] [HasShift E₂ A]
  (Z : E₁ ≌ E₂) {D : D₁ ⥤ E₂} {P : E₂ ⥤ D₂} {S : C₁ ⥤ E₁} {T : E₁ ⥤ C₂}
  [Z.functor.CommShift A] [Z.inverse.CommShift A] [D.CommShift A] [P.CommShift A]
  [S.CommShift A] [T.CommShift A]

/-- The identification of a composite word `A₀ ⋙ (D ⋙ P) ⋙ B⁻¹` with `S ⋙ T` from
identifications of its two halves. This is the formula of `systemLeftBridge`. -/
def wordBridge (oB : A₀.functor ⋙ D ⋙ Z.inverse ≅ S) (pB : Z.functor ⋙ P ⋙ B.inverse ≅ T) :
    A₀.functor ⋙ (D ⋙ P) ⋙ B.inverse ≅ S ⋙ T :=
  let p := P ⋙ B.inverse
  let e : (A₀.functor ⋙ D ⋙ Z.inverse) ⋙ (Z.functor ⋙ P ⋙ B.inverse) ≅
      A₀.functor ⋙ (D ⋙ P) ⋙ B.inverse :=
    Functor.isoWhiskerLeft (A₀.functor ⋙ D)
      (Functor.isoWhiskerRight Z.counitIso p ≪≫ Functor.leftUnitor p)
  e.symm ≪≫ Functor.isoWhiskerRight oB _ ≪≫ Functor.isoWhiskerLeft _ pB

omit [A₀.inverse.CommShift A] [B.functor.CommShift A] in
/-- The word bridge commutes with shifts. -/
theorem wordBridge_commShift (oB : A₀.functor ⋙ D ⋙ Z.inverse ≅ S)
    (pB : Z.functor ⋙ P ⋙ B.inverse ≅ T) [NatTrans.CommShift oB.hom A]
    [NatTrans.CommShift pB.hom A] [NatTrans.CommShift Z.counitIso.hom A] :
    NatTrans.CommShift (wordBridge A₀ B Z oB pB).hom A := by
  have h : (wordBridge A₀ B Z oB pB).hom =
      Functor.whiskerLeft A₀.functor (Functor.associator D P B.inverse).hom ≫
      Functor.whiskerLeft A₀.functor
        (Functor.whiskerLeft D (Functor.leftUnitor (P ⋙ B.inverse)).inv) ≫
      Functor.whiskerLeft A₀.functor
        (Functor.whiskerLeft D (Functor.whiskerRight Z.counitIso.inv (P ⋙ B.inverse))) ≫
      Functor.whiskerLeft A₀.functor
        (Functor.whiskerLeft D (Functor.associator Z.inverse Z.functor (P ⋙ B.inverse)).hom) ≫
      Functor.whiskerLeft A₀.functor
        (Functor.associator D Z.inverse (Z.functor ⋙ P ⋙ B.inverse)).inv ≫
      (Functor.associator A₀.functor (D ⋙ Z.inverse) (Z.functor ⋙ P ⋙ B.inverse)).inv ≫
      Functor.whiskerRight oB.hom _ ≫ Functor.whiskerLeft S pB.hom := by
    ext M
    simp [wordBridge]
  rw [h]
  infer_instance

end Conjugation

section Concrete

universe u
open AlgebraicGeometry AlgebraicGeometry.Scheme IntegralSystemRealization

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]

attribute [local instance] coordinateShift coordinateInverseShift

/-- The coordinate equivalence commutes with shifts. -/
theorem coordinates_commShift (T : Scheme.{u}) : (coordinates l E T).CommShift ℤ :=
  Equivalence.CommShift.mk' _ _ (coordinates_unit_commShift l E T)

/-- The derived ordinary-image inverse image bridge commutes with shifts. -/
theorem derivedInverseBridge_commShift {T S : Scheme.{u}} (g : T ⟶ S)
    {P : ExceptionalProOrdinaryImage (integralExceptionalIntegers l E)
      (integralExceptionalUniformizer l E) g}
    {PS : ExceptionalProEvaluation S (integralExceptionalIntegers l E)
      (integralExceptionalUniformizer l E)}
    {PT : ExceptionalProEvaluation T (integralExceptionalIntegers l E)
      (integralExceptionalUniformizer l E)}
    (PD : SheafOfModules.CoefficientSystemDerivedImage.{u + 1, u, u + 1, u, u + 1, u + 2}
      (J := ProEt.topology S) (K := ProEt.topology T) _ _ _ _ _ P PS PT) :
    haveI : PreservesFiniteLimits P.inverse := P.systemExact.1
    haveI : PreservesFiniteColimits P.inverse := P.systemExact.2
    letI := PD.system.inverseShift
    letI := systemPullShift l E g
    NatTrans.CommShift (derivedInverseBridge l E g PD).hom ℤ := by
  have : PreservesFiniteLimits P.inverse := P.systemExact.1
  have : PreservesFiniteColimits P.inverse := P.systemExact.2
  let : (integralExceptionalCoordinates l E S).asEquivalence.functor.Additive :=
    inferInstanceAs (integralExceptionalCoordinates l E S).Additive
  let : (integralExceptionalCoordinates l E T).asEquivalence.functor.Additive :=
    inferInstanceAs (integralExceptionalCoordinates l E T).Additive
  exact localizedInverseBridge_commShift
    (integralExceptionalCoordinates l E S).asEquivalence.functor
    (integralExceptionalCoordinates l E T).asEquivalence.functor
    (pullbackTensorSequenceInverse l E g) PD.system (ordinaryInverseBridge l E g P)

/-- The system open adjunction commutes with shifts. -/
theorem extensionAdj_commShift (o : Operations l E) {U V : Scheme.{u}} (j : U ⟶ V)
    [IsOpenImmersion j] :
    letI := systemOpenShift l E o j
    letI := systemPullShift l E j
    (o.extension j).adj.CommShift ℤ := by
  let := systemOpenShift l E o j
  let := systemPullShift l E j
  unfold Open.adj SheafOfModules.OpenTensorNormalization.exactDerivedAdjunction
  exact Adjunction.CommShift.mk' _ _
    ((o.extension j).adjunction.mapExactDerivedCategory_unit_commShift).2

variable {X Y : Scheme.{u}} {f : X ⟶ Y} (c : Compactification f)

/-- The open bridge commutes with the canonical shifts. -/
theorem openBridge_commShift (s : Systems l E c) (o : Operations l E) :
    letI := proOpenShift s.properOpen
    letI := systemOpenShift l E o c.i
    NatTrans.CommShift (openBridge l E c s o).hom ℤ := by
  have : PreservesFiniteLimits s.properOpen.val.openImage.inverse :=
    s.properOpen.val.openImage.systemExact.1
  have : PreservesFiniteColimits s.properOpen.val.openImage.inverse :=
    s.properOpen.val.openImage.systemExact.2
  let := s.properOpen.val.openDerived.system.inverseShift
  let := proOpenShift s.properOpen
  let := systemOpenShift l E o c.i
  let := systemPullShift l E c.i
  have := coordinates_commShift l E X
  have := coordinates_commShift l E c.Z
  have : s.properOpen.val.derivedOpenAdjunction.CommShift ℤ :=
    s.properOpen.val.derivedOpenAdjunction.commShift_of_rightAdjoint ℤ
  have : (o.extension c.i).adj.CommShift ℤ := extensionAdj_commShift l E o c.i
  have : NatTrans.CommShift
      (derivedInverseBridge l E c.i s.properOpen.val.openDerived).hom ℤ :=
    derivedInverseBridge_commShift l E c.i s.properOpen.val.openDerived
  exact Equivalence.openWordBridge_commShift (coordinates l E X) (coordinates l E c.Z)
    s.properOpen.val.derivedOpenAdjunction (o.extension c.i).adj
    (derivedInverseBridge l E c.i s.properOpen.val.openDerived)

/-- The proper bridge commutes with the canonical shifts. -/
theorem properBridge_commShift (s : Systems l E c) (o : Operations l E) :
    letI := proProperShift s.properOpen
    letI := systemPushShift l E o c.g
    NatTrans.CommShift (properBridge l E c s o).hom ℤ := by
  have : PreservesFiniteLimits s.properOpen.val.properImage.inverse :=
    s.properOpen.val.properImage.systemExact.1
  have : PreservesFiniteColimits s.properOpen.val.properImage.inverse :=
    s.properOpen.val.properImage.systemExact.2
  let := s.properOpen.val.properDerived.system.inverseShift
  let := proProperShift s.properOpen
  let := systemPullShift l E c.g
  let := systemPushShift l E o c.g
  have := coordinates_commShift l E Y
  have := coordinates_commShift l E c.Z
  have : s.properOpen.val.properDerived.system.adjunction.CommShift ℤ :=
    s.properOpen.val.properDerived.system.adjunction_commShift
  have : (o.direct c.g).adj.CommShift ℤ := (o.direct c.g).adj.commShift_of_leftAdjoint ℤ
  have : NatTrans.CommShift
      (derivedInverseBridge l E c.g s.properOpen.val.properDerived).hom ℤ :=
    derivedInverseBridge_commShift l E c.g s.properOpen.val.properDerived
  exact Equivalence.properWordBridge_commShift (coordinates l E c.Z) (coordinates l E Y)
    s.properOpen.val.properDerived.system.adjunction (o.direct c.g).adj
    (derivedInverseBridge l E c.g s.properOpen.val.properDerived)

/-- The proper/open word through the system operations commutes with the canonical shifts. -/
theorem supportComparison_commShift (s : Systems l E c) (o : Operations l E) :
    letI := systemOpenShift l E o c.i
    letI := systemPushShift l E o c.g
    letI := exceptionalProSupportShift s.properOpen
    NatTrans.CommShift (supportComparison l E c s o).hom ℤ := by
  let := proOpenShift s.properOpen
  let := proProperShift s.properOpen
  let := systemOpenShift l E o c.i
  let := systemPushShift l E o c.g
  have := openBridge_commShift l E c s o
  have := properBridge_commShift l E c s o
  have : NatTrans.CommShift (wordBridge (coordinates l E X) (coordinates l E Y)
      (coordinates l E c.Z) (openBridge l E c s o) (properBridge l E c s o)).hom ℤ :=
    wordBridge_commShift _ _ _ _ _
  exact conjugateComparison_commShift (coordinates l E X) (coordinates l E Y)
    (wordBridge (coordinates l E X) (coordinates l E Y) (coordinates l E c.Z)
      (openBridge l E c s o) (properBridge l E c s o))

/-- The shift on the proper/open word transported from the system operations is the canonical
one. -/
theorem supportShift_eq (s : Systems l E c) (o : Operations l E) :
    supportShift l E c s o = exceptionalProSupportShift s.properOpen := by
  let := systemOpenShift l E o c.i
  let := systemPushShift l E o c.g
  exact Functor.commShift_ext_of_iso (supportComparison l E c s o) _ _
    (Functor.CommShift.ofIso_compatibility _ ℤ) (supportComparison_commShift l E c s o)

end Concrete

end WeilConjectures.ExceptionalIntegralReconstruction
