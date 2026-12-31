/-
Copyright (c) 2025 Joël Riou, Christian Merten, Nailin Guan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou, Christian Merten, Nailin Guan
-/
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.Bifunctor
import Mathlib.Algebra.Homology.BifunctorFlip
import Mathlib.Algebra.Homology.BifunctorHomotopy
import Mathlib.Algebra.Homology.BifunctorShift
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.Algebra.Homology.Double
import Mathlib.Algebra.Homology.Embedding.AreComplementary
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.Embedding.Extend
import Mathlib.Algebra.Homology.Embedding.HomEquiv
import Mathlib.Algebra.Homology.Embedding.StupidTrunc
import Mathlib.Algebra.Homology.Embedding.TruncGE
import Mathlib.Algebra.Homology.Embedding.TruncLE
import Mathlib.Algebra.Homology.Embedding.TruncLEHomology
import Mathlib.Algebra.Homology.GrothendieckAbelian
import Mathlib.Algebra.Homology.HomologicalBicomplex
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.HomotopyCategory
import Mathlib.Algebra.Homology.HomotopyCategory.Acyclic
import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit
import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.Algebra.Homology.HomotopyCategory.Plus
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
import Mathlib.Algebra.Homology.LeftResolution.Basic
import Mathlib.Algebra.Homology.LeftResolution.Reduced
import Mathlib.Algebra.Homology.Linear
import Mathlib.Algebra.Homology.Localization
import Mathlib.Algebra.Homology.Monoidal
import Mathlib.Algebra.Homology.Precylinder
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.Refinements
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Homology.TotalComplex
import Mathlib.Algebra.Homology.TotalComplexShift
import Mathlib.AlgebraicGeometry.Sites.Etale
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
import Mathlib.CategoryTheory.Abelian.Monomorphisms
import Mathlib.CategoryTheory.Functor.CurryingThree
import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
import Mathlib.CategoryTheory.Functor.Derived.RightDerived
import Mathlib.CategoryTheory.Functor.KanExtension.Basic
import Mathlib.CategoryTheory.Functor.Trifunctor
import Mathlib.CategoryTheory.GradedObject.Bifunctor
import Mathlib.CategoryTheory.GuitartExact.Basic
import Mathlib.CategoryTheory.GuitartExact.Quotient
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.HasLimits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Localization.Composition
import Mathlib.CategoryTheory.Localization.DerivabilityStructure.Basic
import Mathlib.CategoryTheory.Localization.DerivabilityStructure.Constructor
import Mathlib.CategoryTheory.Localization.DerivabilityStructure.Derives
import Mathlib.CategoryTheory.Localization.DerivabilityStructure.OfFunctorialResolutions
import Mathlib.CategoryTheory.Localization.DerivabilityStructure.OfLocalizedEquivalences
import Mathlib.CategoryTheory.Localization.LocalizerMorphism
import Mathlib.CategoryTheory.Localization.LocallySmall
import Mathlib.CategoryTheory.Localization.OfQuotient
import Mathlib.CategoryTheory.Localization.Opposite
import Mathlib.CategoryTheory.Localization.Prod
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Reflection
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorCategory.Basic
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Monoidal.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Limits.Preserves
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.CategoryTheory.MorphismProperty.Composition
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
import Mathlib.CategoryTheory.ObjectProperty.ContainsZero
import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
import Mathlib.CategoryTheory.ObjectProperty.Retract
import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import Mathlib.CategoryTheory.Quotient
import Mathlib.CategoryTheory.Quotient.LocallySmall
import Mathlib.CategoryTheory.Retract
import Mathlib.CategoryTheory.Shift.Quotient
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.Monoidal
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
import Mathlib.CategoryTheory.Whiskering
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.Tactic.SuppressCompilation


/-! The derived completion cone (DCC), built from Mathlib alone.

This file was put together by a script from 34 modules of the Weil project (the pinned revision of the DCC
experiments, Lean 4.33.1). It keeps the declarations that DCC uses and the `simp` lemmas of those modules. Each part
starts with the name of its module. Results that are `sorry` here are `sorry` in that revision too; they are all
propositions and their proofs play no role in the slow check.

The last section has the slow declaration. -/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3

/-! ### WeilConjectures.FromJoel.Algebra.Homology.DerivedCategory.DerivabilityStructureKInjectives -/
section
section

universe w

open CategoryTheory Abelian Limits ZeroObject HomotopicalAlgebra

variable {C : Type*} [Category C] [Abelian C]

namespace CategoryTheory.Abelian

variable (C) in
class HasKInjectiveResolutions : Prop where
  exists_isKInjective (K : CochainComplex C ℤ) :
    ∃ (L : CochainComplex C ℤ) (_ : L.IsKInjective) (i : K ⟶ L), Mono i ∧ QuasiIso i

end CategoryTheory.Abelian

namespace CochainComplex

variable (C) in
abbrev KInjectives :=
  ObjectProperty.FullSubcategory (fun (K : CochainComplex C ℤ) ↦ K.IsKInjective)

namespace KInjectives

abbrev mk (K : CochainComplex C ℤ) [K.IsKInjective] : KInjectives C := ⟨K, inferInstance⟩

lemma mk_surjective (X : KInjectives C) :
    ∃ (K : CochainComplex C ℤ) (_ : K.IsKInjective),
      X = mk K :=
  ⟨X.obj, X.property, rfl⟩

abbrev ι : KInjectives C ⥤ CochainComplex C ℤ := ObjectProperty.ι _

variable (C) in
def quasiIso : MorphismProperty (KInjectives C) :=
  (HomologicalComplex.quasiIso C (.up ℤ)).inverseImage ι

variable (C) in
@[simps]
def localizerMorphism :
    LocalizerMorphism (KInjectives.quasiIso C) (HomologicalComplex.quasiIso C (.up ℤ)) where
  functor := ι
  map := by rfl

variable [HasKInjectiveResolutions C]

end KInjectives

end CochainComplex

namespace HomotopyCategory

variable (C) in
abbrev KInjectives :=
  (HomotopyCategory.subcategoryAcyclic C).rightOrthogonal.FullSubcategory

namespace KInjectives

abbrev mk (K : CochainComplex C ℤ) [K.IsKInjective] :
    KInjectives C :=
  ⟨(HomotopyCategory.quotient _ _).obj K, by
    rwa [← CochainComplex.isKInjective_iff_rightOrthogonal]⟩

lemma mk_surjective (X : KInjectives C) :
    ∃ (K : CochainComplex C ℤ) (_ : K.IsKInjective),
      X = mk K := by
  obtain ⟨X, hX⟩ := X
  obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective X
  rw [← CochainComplex.isKInjective_iff_rightOrthogonal] at hX
  exact ⟨K, inferInstance, rfl⟩

def ι : KInjectives C ⥤ HomotopyCategory C (.up ℤ) :=
  ObjectProperty.ι _

section

variable [HasDerivedCategory C]

noncomputable def Qh : KInjectives C ⥤ DerivedCategory C :=
  ι ⋙ DerivedCategory.Qh

instance : (Qh (C := C)).Full where
  map_surjective {K L} f := by
    obtain ⟨K, _, rfl⟩ := K.mk_surjective
    obtain ⟨L, _, rfl⟩ := L.mk_surjective
    obtain ⟨f, rfl⟩ := (CochainComplex.IsKInjective.Qh_map_bijective
      ((HomotopyCategory.quotient _ _).obj K) L).2 f
    exact ⟨ObjectProperty.homMk f, rfl⟩

instance : (Qh (C := C)).Faithful where
  map_injective {K L f g} h := by
    obtain ⟨K, _, rfl⟩ := K.mk_surjective
    obtain ⟨L, _, rfl⟩ := L.mk_surjective
    ext
    exact (CochainComplex.IsKInjective.Qh_map_bijective
      ((HomotopyCategory.quotient _ _).obj K) L).1 h

variable [HasKInjectiveResolutions C]

instance : (Qh (C := C)).EssSurj where
  mem_essImage X := by
    obtain ⟨K, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := DerivedCategory.Qh) X
    obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective K
    obtain ⟨L, _, j, _, _⟩ := HasKInjectiveResolutions.exists_isKInjective K
    have := Localization.inverts DerivedCategory.Qh (HomotopyCategory.quasiIso C (.up ℤ))
      ((HomotopyCategory.quotient _ _).map j)
        (by simpa [quotient_map_mem_quasiIso_iff])
    exact ⟨mk L,
      ⟨(asIso (DerivedCategory.Qh.map ((HomotopyCategory.quotient _ _).map j))).symm ≪≫ e⟩⟩

instance : (Qh (C := C)).IsEquivalence where

end

end KInjectives

end HomotopyCategory

namespace CochainComplex

namespace KInjectives

def toHomotopyCategory : KInjectives C ⥤ HomotopyCategory.KInjectives C :=
  ObjectProperty.lift _ (KInjectives.ι ⋙ HomotopyCategory.quotient _ _) (fun K ↦ by
    simpa [← CochainComplex.isKInjective_iff_rightOrthogonal] using K.property)

@[simp]
lemma toHomotopyCategory_obj (K : CochainComplex C ℤ) [K.IsKInjective] :
    toHomotopyCategory.obj (mk K) = HomotopyCategory.KInjectives.mk K := rfl

variable [HasKInjectiveResolutions C]

end KInjectives

end CochainComplex
end
end

/-! ### WeilConjectures.CategoryTheory.GrothendieckAbelian.KInjectiveResolution -/
section
section

namespace CategoryTheory.Abelian

instance hasKInjectiveResolutions_of_isGrothendieckAbelian
    {C : Type u'} [Category.{v'} C] [Abelian C] [IsGrothendieckAbelian.{w} C] :
    HasKInjectiveResolutions C :=
  sorry

end CategoryTheory.Abelian
end
end

/-! ### WeilConjectures.CategoryTheory.GrothendieckAbelian.HasDerivedCategory -/
section
section

universe w v u

open CategoryTheory Abelian

section HomotopyCategory

variable {ι : Type*} {V : Type u} [Category.{v} V] [Preadditive V] (c : ComplexShape ι)

instance HomotopyCategory.locallySmall [LocallySmall.{w} V] [Small.{w} ι] :
    LocallySmall.{w} (HomotopyCategory V c) :=
  inferInstanceAs (LocallySmall.{w} (CategoryTheory.Quotient _))

end HomotopyCategory

variable (C : Type u) [Category.{v} C] [Abelian C]

instance DerivedCategory.locallySmall [LocallySmall.{w} C] [HasKInjectiveResolutions C]
    [HasDerivedCategory C] :
    LocallySmall.{w} (DerivedCategory C) :=
  (locallySmall_congr (HomotopyCategory.KInjectives.Qh (C := C)).asEquivalence).mp
    inferInstance

@[implicit_reducible]
noncomputable def HasDerivedCategory.ofHasKInjectiveResolutions [LocallySmall.{w} C]
    [HasKInjectiveResolutions C] :
    HasDerivedCategory.{w} C :=
  letI : HasDerivedCategory.{max u v} C := HasDerivedCategory.standard C
  (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)).hasLocalizationOfLocallySmall
    (DerivedCategory.Q (C := C))

@[implicit_reducible]
noncomputable instance HasDerivedCategory.ofIsGrothendieckAbelian [IsGrothendieckAbelian.{w} C] :
    HasDerivedCategory.{w} C :=
  HasDerivedCategory.ofHasKInjectiveResolutions.{w} C
end
end

/-! ### WeilConjectures.FromJoel.CategoryTheory.QuotientTwo -/
section
section

namespace CategoryTheory.Quotient

variable {C₁ C₂ D : Type*} [Category C₁] [Category C₂] [Category D]
  (r₁ : HomRel C₁) (r₂ : HomRel C₂)

def lift₂ (F : C₁ ⥤ C₂ ⥤ D)
    (h₁ : ∀ ⦃X₁ Y₁ : C₁⦄ (f₁ f₁' : X₁ ⟶ Y₁) (_ : r₁ f₁ f₁') (X₂ : C₂),
      (F.map f₁).app X₂ = (F.map f₁').app X₂)
    (h₂ : ∀ (X₁ : C₁) ⦃X₂ Y₂ : C₂⦄ (f₂ f₂' : X₂ ⟶ Y₂) (_ : r₂ f₂ f₂'),
      (F.obj X₁).map f₂ = (F.obj X₁).map f₂') :
    Quotient r₁ ⥤ Quotient r₂ ⥤ D :=
  lift r₁
    { obj X₁ := lift r₂ (F.obj X₁) (by aesop)
      map {X₁ Y₁} f₁ := natTransLift _ (F.map f₁) }
    (by aesop)

end CategoryTheory.Quotient
end
end

/-! ### WeilConjectures.FromJoel.Algebra.Homology.BifunctorHomotopy -/
section
section

namespace CategoryTheory.Functor

open HomologicalComplex

variable {C₁ C₂ D I₁ I₂ J : Type*} [Category C₁] [Category C₂] [Category D]
  [Preadditive C₁] [Preadditive C₂] [Preadditive D]
  (F : C₁ ⥤ C₂ ⥤ D) [F.Additive] [∀ X₁, (F.obj X₁).Additive]
  (c₁ : ComplexShape I₁) (c₂ : ComplexShape I₂)
  (c : ComplexShape J) [DecidableEq J] [TotalComplexShape c₁ c₂ c]
  [∀ (K₁ : HomologicalComplex C₁ c₁) (K₂ : HomologicalComplex C₂ c₂),
    HasMapBifunctor K₁ K₂ F c]

noncomputable def bifunctorMapHomotopyCategory :
    HomotopyCategory C₁ c₁ ⥤ HomotopyCategory C₂ c₂ ⥤ HomotopyCategory D c :=
  CategoryTheory.Quotient.lift₂ _ _
    ((postcompose₂.obj (HomotopyCategory.quotient D c)).obj
    (map₂HomologicalComplex F c₁ c₂ c)) (by
      rintro _ _ _ _ ⟨h₁⟩ K₂
      exact HomotopyCategory.eq_of_homotopy _ _ (mapBifunctorMapHomotopy₁ h₁ (𝟙 K₂) F c)) (by
      rintro K₁ _ _ _ _ ⟨h₂⟩
      exact HomotopyCategory.eq_of_homotopy _ _ (mapBifunctorMapHomotopy₂ (𝟙 K₁) h₂ F c))

end CategoryTheory.Functor
end
end

/-! ### WeilConjectures.FromJoel.CategoryTheory.Functor.Quadrifunctor -/
section
section

namespace CategoryTheory

open _root_.CategoryTheory.Functor

variable {C₁ C₂ C₃ C₄ C₁₂₃ C₂₃₄ C D₁ D₂ D₃ D₄ E : Type*}
  [Category C₁] [Category C₂] [Category C₃] [Category C₁₂₃]
  [Category C₄] [Category C₂₃₄] [Category C]
  [Category D₁] [Category D₂] [Category D₃] [Category D₄] [Category E]

@[simps!]
def trifunctorComp₁₂₃ (F₁₂₃ : C₁ ⥤ C₂ ⥤ C₃ ⥤ C₁₂₃) (G : C₁₂₃ ⥤ C₄ ⥤ C) :
    C₁ ⥤ C₂ ⥤ C₃ ⥤ C₄ ⥤ C :=
  (Functor.postcompose₃.obj G).obj F₁₂₃

@[simps!]
def trifunctorComp₂₃₄ (F : C₁ ⥤ C₂₃₄ ⥤ C) (G₂₃₄ : C₂ ⥤ C₃ ⥤ C₄ ⥤ C₂₃₄) :
    C₁ ⥤ C₂ ⥤ C₃ ⥤ C₄ ⥤ C :=
  (F ⋙ Functor.postcompose₃).flip.obj G₂₃₄

variable (E)

@[simps!]
def whiskeringLeft₄ObjObjObjObj (F₁ : C₁ ⥤ D₁) (F₂ : C₂ ⥤ D₂) (F₃ : C₃ ⥤ D₃) (F₄ : C₄ ⥤ D₄) :
    (D₁ ⥤ D₂ ⥤ D₃ ⥤ D₄ ⥤ E) ⥤ C₁ ⥤ C₂ ⥤ C₃ ⥤ C₄ ⥤ E :=
  (whiskeringRight _ _ _).obj ((((whiskeringLeft₃ E).obj F₂).obj F₃).obj F₄) ⋙
    (whiskeringLeft C₁ D₁ _).obj F₁

set_option backward.defeqAttrib.useBackward true in
@[simps]
def whiskeringLeft₄ObjObjObjMap (F₁ : C₁ ⥤ D₁) (F₂ : C₂ ⥤ D₂) (F₃ : C₃ ⥤ D₃)
    {F₄ F₄' : C₄ ⥤ D₄} (τ₄ : F₄ ⟶ F₄') :
    whiskeringLeft₄ObjObjObjObj E F₁ F₂ F₃ F₄ ⟶
      whiskeringLeft₄ObjObjObjObj E F₁ F₂ F₃ F₄' where
  app F := whiskerLeft _ (whiskerLeft _ ((((whiskeringLeft₃ E).obj F₂).obj F₃).map τ₄))

variable (C₄ D₄) in
@[simps]
def whiskeringLeft₄ObjObjObj (F₁ : C₁ ⥤ D₁) (F₂ : C₂ ⥤ D₂) (F₃ : C₃ ⥤ D₃) :
    (C₄ ⥤ D₄) ⥤ (D₁ ⥤ D₂ ⥤ D₃ ⥤ D₄ ⥤ E) ⥤ (C₁ ⥤ C₂ ⥤ C₃ ⥤ C₄ ⥤ E) where
  obj F₄ := whiskeringLeft₄ObjObjObjObj E F₁ F₂ F₃ F₄
  map τ₄ := whiskeringLeft₄ObjObjObjMap E F₁ F₂ F₃ τ₄

set_option backward.defeqAttrib.useBackward true in
variable (C₄ D₄) in
@[simps]
def whiskeringLeft₄ObjObjMap (F₁ : C₁ ⥤ D₁) (F₂ : C₂ ⥤ D₂) {F₃ F₃' : C₃ ⥤ D₃} (τ₃ : F₃ ⟶ F₃') :
    whiskeringLeft₄ObjObjObj C₄ D₄ E F₁ F₂ F₃ ⟶ whiskeringLeft₄ObjObjObj C₄ D₄ E F₁ F₂ F₃' where
  app F₄ := whiskerRight ((whiskeringRight _ _ _).map
    ((((whiskeringLeft₃ E).obj F₂).map τ₃).app F₄)) _

variable (C₃ C₄ D₃ D₄) in
@[simps]
def whiskeringLeft₄ObjObj (F₁ : C₁ ⥤ D₁) (F₂ : C₂ ⥤ D₂) :
    (C₃ ⥤ D₃) ⥤ (C₄ ⥤ D₄) ⥤ (D₁ ⥤ D₂ ⥤ D₃ ⥤ D₄ ⥤ E) ⥤ (C₁ ⥤ C₂ ⥤ C₃ ⥤ C₄ ⥤ E) where
  obj F₃ := whiskeringLeft₄ObjObjObj C₄ D₄ E F₁ F₂ F₃
  map τ₃ := whiskeringLeft₄ObjObjMap C₄ D₄ E F₁ F₂ τ₃

set_option backward.defeqAttrib.useBackward true in
variable (C₃ C₄ D₃ D₄) in
@[simps]
def whiskeringLeft₄ObjMap (F₁ : C₁ ⥤ D₁) {F₂ F₂' : C₂ ⥤ D₂} (τ₂ : F₂ ⟶ F₂') :
    whiskeringLeft₄ObjObj C₃ C₄ D₃ D₄ E F₁ F₂ ⟶ whiskeringLeft₄ObjObj C₃ C₄ D₃ D₄ E F₁ F₂' where
  app F₃ :=
    { app F₄ := whiskerRight ((whiskeringRight _ _ _).map
        ((((whiskeringLeft₃ E).map τ₂).app F₃).app F₄)) _ }
  naturality F₃ F₃' τ₃ := by
    ext F₄ G X₁ X₂ X₃ X₄
    exact congr_app (((G.obj (F₁.obj X₁)).map (τ₂.app X₂)).naturality (τ₃.app X₃)) (F₄.obj X₄)

variable (C₂ C₃ C₄ D₂ D₃ D₄) in
@[simps]
def whiskeringLeft₄Obj (F₁ : C₁ ⥤ D₁) :
    (C₂ ⥤ D₂) ⥤ (C₃ ⥤ D₃) ⥤ (C₄ ⥤ D₄) ⥤ (D₁ ⥤ D₂ ⥤ D₃ ⥤ D₄ ⥤ E) ⥤ (C₁ ⥤ C₂ ⥤ C₃ ⥤ C₄ ⥤ E) where
  obj F₂ := whiskeringLeft₄ObjObj C₃ C₄ D₃ D₄ E F₁ F₂
  map τ₂ := whiskeringLeft₄ObjMap C₃ C₄ D₃ D₄ E F₁ τ₂

set_option backward.defeqAttrib.useBackward true in
variable (C₂ C₃ C₄ D₂ D₃ D₄) in
@[simps]
def whiskeringLeft₄Map {F₁ F₁' : C₁ ⥤ D₁} (τ₁ : F₁ ⟶ F₁') :
    whiskeringLeft₄Obj C₂ C₃ C₄ D₂ D₃ D₄ E F₁ ⟶ whiskeringLeft₄Obj C₂ C₃ C₄ D₂ D₃ D₄ E F₁' where
  app F₂ :=
    { app F₃ :=
      { app F₄ := whiskerLeft _ ((whiskeringLeft _ _ _).map τ₁)
        naturality _ _ _ := by
          ext
          dsimp
          simp only [NatTrans.naturality] }
      naturality F₃ F₃' τ₃ := by
        ext F₄ G X₁ X₂ X₃ X₄
        dsimp
        simp only [← NatTrans.comp_app, NatTrans.naturality] }
  naturality F₂ F₂' τ₂ := by
    ext F₃ F₄ G X₁ X₂ X₃ X₄
    dsimp
    simp only [← NatTrans.comp_app, NatTrans.naturality]

@[simps!]
def whiskeringLeft₄ :
    (C₁ ⥤ D₁) ⥤ (C₂ ⥤ D₂) ⥤ (C₃ ⥤ D₃) ⥤ (C₄ ⥤ D₄) ⥤
    (D₁ ⥤ D₂ ⥤ D₃ ⥤ D₄ ⥤ E) ⥤ (C₁ ⥤ C₂ ⥤ C₃ ⥤ C₄ ⥤ E) where
  obj F₁ := whiskeringLeft₄Obj C₂ C₃ C₄ D₂ D₃ D₄ E F₁
  map τ₁ := whiskeringLeft₄Map C₂ C₃ C₄ D₂ D₃ D₄ E τ₁

variable {E}

def currying₄ : (C₁ ⥤ C₂ ⥤ C₃ ⥤ C₄ ⥤ E) ≌ (C₁ × C₂ × C₃ × C₄ ⥤ E) :=
  currying.trans (currying₃.trans ((prod.associativity C₁ C₂ (C₃ × C₄)).congrLeft))

abbrev uncurry₄ : (C₁ ⥤ C₂ ⥤ C₃ ⥤ C₄ ⥤ E) ⥤ C₁ × C₂ × C₃ × C₄ ⥤ E := currying₄.functor

abbrev curry₄ : (C₁ × C₂ × C₃ × C₄ ⥤ E) ⥤ C₁ ⥤ C₂ ⥤ C₃ ⥤ C₄ ⥤ E := currying₄.inverse

def fullyFaithfulUncurry₄ :
    (uncurry₄ : (C₁ ⥤ C₂ ⥤ C₃ ⥤ C₄ ⥤ E) ⥤ (C₁ × C₂ × C₃ × C₄ ⥤ E)).FullyFaithful :=
  currying₄.fullyFaithfulFunctor

@[simp]
lemma curry₄_obj_map_app_app_app (F : C₁ × C₂ × C₃ × C₄ ⥤ E)
    {X₁ Y₁ : C₁} (f : X₁ ⟶ Y₁) (X₂ : C₂) (X₃ : C₃) (X₄ : C₄) :
    ((((curry₄.obj F).map f).app X₂).app X₃).app X₄ = F.map ⟨f, 𝟙 X₂, 𝟙 X₃, 𝟙 X₄⟩ := rfl

@[simp]
lemma curry₄_obj_obj_map_app_app (F : C₁ × C₂ × C₃ × C₄ ⥤ E)
    (X₁ : C₁) {X₂ Y₂ : C₂} (f : X₂ ⟶ Y₂) (X₃ : C₃) (X₄ : C₄) :
    ((((curry₄.obj F).obj X₁).map f).app X₃).app X₄ = F.map ⟨𝟙 X₁, f, 𝟙 X₃, 𝟙 X₄⟩ := rfl

@[simp]
lemma curry₄_obj_obj_obj_map_app (F : C₁ × C₂ × C₃ × C₄ ⥤ E)
    (X₁ : C₁) (X₂ : C₂) {X₃ Y₃ : C₃} (f : X₃ ⟶ Y₃) (X₄ : C₄) :
    ((((curry₄.obj F).obj X₁).obj X₂).map f).app X₄ = F.map ⟨𝟙 X₁, 𝟙 X₂, f, 𝟙 X₄⟩ := rfl

@[simp]
lemma curry₄_obj_obj_obj_obj_map (F : C₁ × C₂ × C₃ × C₄ ⥤ E)
    (X₁ : C₁) (X₂ : C₂) (X₃ : C₃) {X₄ Y₄ : C₄} (f : X₄ ⟶ Y₄) :
    ((((curry₄.obj F).obj X₁).obj X₂).obj X₃).map f = F.map ⟨𝟙 X₁, 𝟙 X₂, 𝟙 X₃, f⟩ := rfl

@[simp]
lemma curry₄_map_app_app_app_app {F G : C₁ × C₂ × C₃ × C₄ ⥤ E} (f : F ⟶ G)
    (X₁ : C₁) (X₂ : C₂) (X₃ : C₃) (X₄ : C₄) :
    ((((curry₄.map f).app X₁).app X₂).app X₃).app X₄ = f.app ⟨X₁, X₂, X₃, X₄⟩ := rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
@[simp]
lemma currying₄_unitIso_hom_app_app_app_app_app (F : C₁ ⥤ C₂ ⥤ C₃ ⥤ C₄ ⥤ E)
    (X₁ : C₁) (X₂ : C₂) (X₃ : C₃) (X₄ : C₄) :
    ((((currying₄.unitIso.hom.app F).app X₁).app X₂).app X₃).app X₄ = 𝟙 _ := by
  simp only [id_obj, currying₄, Equivalence.trans_functor, Equivalence.congrLeft_functor,
    prod.associativity_inverse, Equivalence.trans_inverse, Equivalence.congrLeft_inverse,
    prod.associativity_functor, comp_obj, whiskeringLeft_obj_obj, currying_inverse_obj_obj_obj,
    Equivalence.trans_unitIso, isoWhiskerRight_trans, Iso.trans_assoc, isoWhiskerLeft_trans,
    Iso.trans_hom, isoWhiskerRight_hom, Iso.symm_hom, isoWhiskerLeft_hom, NatTrans.comp_app,
    whiskerRight_app, rightUnitor_inv_app, map_id, whiskerLeft_app,
    Equivalence.congrLeft_unitIso_hom_app, associator_inv_app, associator_hom_app,
    Category.comp_id, Category.id_comp, currying_functor_obj_obj, currying_unitIso_hom_app_app_app,
    currying_inverse_map_app_app, currying₃_unitIso_hom_app_app_app_app, curry₃_map_app_app_app,
    Equivalence.funInvIdAssoc_inv_app, prod.associator_obj, prod.inverseAssociator_obj,
    Equivalence.unit, prod.associativity_unitIso, Iso.refl_hom, NatTrans.id_app, prod_id]
  exact Functor.map_id _ _

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
@[simp]
lemma currying₄_unitIso_inv_app_app_app_app_app (F : C₁ ⥤ C₂ ⥤ C₃ ⥤ C₄ ⥤ E)
    (X₁ : C₁) (X₂ : C₂) (X₃ : C₃) (X₄ : C₄) :
    ((((currying₄.unitIso.inv.app F).app X₁).app X₂).app X₃).app X₄ = 𝟙 _ := by
  simp only [currying₄, Equivalence.trans_functor, Equivalence.congrLeft_functor,
    prod.associativity_inverse, Equivalence.trans_inverse, Equivalence.congrLeft_inverse,
    prod.associativity_functor, comp_obj, whiskeringLeft_obj_obj, currying_inverse_obj_obj_obj,
    id_obj, Equivalence.trans_unitIso, isoWhiskerRight_trans, Iso.trans_assoc,
    isoWhiskerLeft_trans, Iso.trans_inv, isoWhiskerRight_inv, Iso.symm_inv, isoWhiskerLeft_inv,
    Category.assoc, NatTrans.comp_app, associator_inv_app, whiskerRight_app, associator_hom_app,
    map_id, whiskerLeft_app, Equivalence.congrLeft_unitIso_inv_app, rightUnitor_hom_app,
    Category.id_comp, currying_inverse_map_app_app, currying_functor_obj_obj,
    currying_unitIso_inv_app_app_app, Category.comp_id, curry₃_map_app_app_app,
    Equivalence.funInvIdAssoc_hom_app, prod.associator_obj, prod.inverseAssociator_obj,
    Equivalence.unitInv, prod.associativity_unitIso, Iso.refl_inv, NatTrans.id_app, prod_id,
    currying₃_unitIso_inv_app_app_app_app]
  exact Functor.map_id _ _

@[simp]
lemma uncurry₄_obj_map (F : C₁ ⥤ C₂ ⥤ C₃ ⥤ C₄ ⥤ E) {X Y : C₁ × C₂ × C₃ × C₄} (f : X ⟶ Y) :
    (uncurry₄.obj F).map f =
      (((((F.map f.1).app X.2.1).app X.2.2.1).app X.2.2.2 ≫
        (((F.obj Y.1).map f.2.1).app X.2.2.1).app X.2.2.2) ≫
          (((F.obj Y.1).obj Y.2.1).map f.2.2.1).app X.2.2.2) ≫
          (((F.obj Y.1).obj Y.2.1).obj Y.2.2.1).map f.2.2.2 := by
  rfl

@[simp]
lemma uncurry₄_map_app {F G : C₁ ⥤ C₂ ⥤ C₃ ⥤ C₄ ⥤ E} (f : F ⟶ G) (X : C₁ × C₂ × C₃ × C₄) :
    (uncurry₄.map f).app X = (((f.app X.1).app X.2.1).app X.2.2.1).app X.2.2.2 := by
  rfl

@[simps!]
def Functor.postcompose₄ {E' : Type*} [Category E'] :
    (E ⥤ E') ⥤ (C₁ ⥤ C₂ ⥤ C₃ ⥤ C₄ ⥤ E) ⥤ C₁ ⥤ C₂ ⥤ C₃ ⥤ C₄ ⥤ E' :=
  whiskeringRight C₄ _ _ ⋙ whiskeringRight C₃ _ _ ⋙ whiskeringRight C₂ _ _ ⋙
    whiskeringRight C₁ _ _

end CategoryTheory
end
end

/-! ### WeilConjectures.FromJoel.CategoryTheory.Monoidal.Pentagon -/
section
section

namespace CategoryTheory

open _root_.CategoryTheory.Functor

variable {C : Type*} [Category C]

namespace NatTrans

variable (F : C ⥤ C ⥤ C) (α : bifunctorComp₁₂ F F ⟶ bifunctorComp₂₃ F F)

namespace Pentagon

-- ((X₁ ⊗ X₂) ⊗ X₃) ⊗ X₄
@[simps!]
def functor₁ : C ⥤ C ⥤ C ⥤ C ⥤ C :=
  trifunctorComp₁₂₃ (bifunctorComp₁₂ F F) F

-- (X₁ ⊗ (X₂ ⊗ X₃)) ⊗ X₄
@[simps!]
def functor₂ : C ⥤ C ⥤ C ⥤ C ⥤ C :=
  trifunctorComp₁₂₃ (bifunctorComp₂₃ F F) F

-- X₁ ⊗ ((X₂ ⊗ X₃) ⊗ X₄)
@[simps!]
def functor₃ : C ⥤ C ⥤ C ⥤ C ⥤ C :=
  trifunctorComp₂₃₄ F (bifunctorComp₁₂ F F)

-- X₁ ⊗ (X₂ ⊗ (X₃ ⊗ X₄))
@[simps!]
def functor₄ : C ⥤ C ⥤ C ⥤ C ⥤ C :=
  trifunctorComp₂₃₄ F (bifunctorComp₂₃ F F)

-- (X₁ ⊗ X₂) ⊗ (X₃ ⊗ X₄)
@[simps!]
def functor₅ : C ⥤ C ⥤ C ⥤ C ⥤ C :=
  bifunctorComp₁₂ F (bifunctorComp₂₃ F F)

set_option backward.defeqAttrib.useBackward true in
example (X₁ X₂ X₃ X₄ : C) :
    ((((functor₁ F).obj X₁).obj X₂).obj X₃).obj X₄ =
    (F.obj ((F.obj ((F.obj X₁).obj X₂)).obj X₃)).obj X₄ := by
  dsimp

set_option backward.defeqAttrib.useBackward true in
example (X₁ X₂ X₃ X₄ : C) :
    ((((functor₂ F).obj X₁).obj X₂).obj X₃).obj X₄ =
    (F.obj ((F.obj X₁).obj (((F.obj X₂).obj X₃)))).obj X₄ := by
  dsimp

set_option backward.defeqAttrib.useBackward true in
example (X₁ X₂ X₃ X₄ : C) :
    ((((functor₃ F).obj X₁).obj X₂).obj X₃).obj X₄ =
    (F.obj X₁).obj ((F.obj ((F.obj X₂).obj X₃)).obj X₄) := by
  dsimp

set_option backward.defeqAttrib.useBackward true in
example (X₁ X₂ X₃ X₄ : C) :
    ((((functor₄ F).obj X₁).obj X₂).obj X₃).obj X₄ =
    (F.obj X₁).obj ((F.obj X₂).obj ((F.obj X₃).obj X₄)) := by
  dsimp

set_option backward.defeqAttrib.useBackward true in
example (X₁ X₂ X₃ X₄ : C) :
    ((((functor₅ F).obj X₁).obj X₂).obj X₃).obj X₄ =
    (F.obj ((F.obj X₁).obj X₂)).obj ((F.obj X₃).obj X₄) := by
  dsimp

variable {F}

@[simps!]
def natTrans₁₂ : functor₁ F ⟶ functor₂ F := (Functor.postcompose₃.obj F).map α

set_option backward.isDefEq.respectTransparency false in
@[simps!]
def natTrans₂₃ : functor₂ F ⟶ functor₃ F where
  app X₁ :=
  { app X₂ :=
    { app X₃ := { app X₄ := ((α.app _).app _).app _ }
      naturality _ _ _ := (α.app X₁).naturality _ }
    naturality X₂ Y₂ f₂ := by
      ext X₃ : 2
      exact (α.app X₁).naturality ((F.map f₂).app X₃) }
  naturality X₁ Y₁ f₁ := by
    ext X₂ X₃ : 4
    exact congr_app (α.naturality f₁) ((F.obj X₂).obj X₃)

@[simps!]
def natTrans₃₄ : functor₃ F ⟶ functor₄ F := (F ⋙ Functor.postcompose₃).flip.map α

set_option backward.isDefEq.respectTransparency false in
@[simps!]
def natTrans₁₅ : functor₁ F ⟶ functor₅ F where
  app X₁ :=
  { app X₂ :=
    { app X₃ := { app X₄ := ((α.app _).app _).app _ }
      naturality _ _ _ := (α.app _).naturality _ }
    naturality X₂ Y₂ f₂ := by
      ext X₃ : 2
      exact congr_app (α.naturality ((F.obj X₁).map f₂)) X₃ }
  naturality X₁ Y₁ f₁ := by
    ext X₂ : 2
    exact α.naturality ((F.map f₁).app X₂)

set_option backward.isDefEq.respectTransparency false in
@[simps!]
def natTrans₅₄ : functor₅ F ⟶ functor₄ F where
  app X₁ :=
  { app X₂ :=
    { app X₃ := { app X₄ := ((α.app _).app _).app _ }
      naturality X₃ Y₃ f₃ := by
        ext X₄
        exact ((α.app X₁).app X₂).naturality ((F.map f₃).app X₄) }
    naturality X₂ Y₂ f₂ := by
      ext X₃ X₄
      exact congr_app ((α.app X₁).naturality f₂) _ }
  naturality X₁ Y₁ f₁ := by
    ext X₂ X₃ X₄
    exact congr_app (congr_app (α.naturality f₁) X₂) ((F.obj X₃).obj X₄)

end Pentagon

variable {F}

open Pentagon in
structure Pentagon : Prop where
  natTrans₁₂_comp_natTrans₂₃_comp_natTrans₃₄ :
    natTrans₁₂ α ≫ natTrans₂₃ α ≫ natTrans₃₄ α = natTrans₁₅ α ≫ natTrans₅₄ α := by aesop_cat

structure Triangle (ε : C) (leftUnitor : F.obj ε ≅ 𝟭 C)
    (rightUnitor : F.flip.obj ε ≅ 𝟭 C) : Prop where
  -- there is some little abuse of defeq here...
  triangle : ((flipFunctor _ _ _).map α).app ε ≫
    (flipFunctor _ _ _).map (whiskerRight leftUnitor.hom F.flip) =
      whiskerRight rightUnitor.hom F

end NatTrans

namespace MonoidalCategory

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
@[implicit_reducible]
def ofBifunctor (unit : C) (F : C ⥤ C ⥤ C) (α : bifunctorComp₁₂ F F ≅ bifunctorComp₂₃ F F)
    (leftUnitor : F.obj unit ≅ 𝟭 C) (rightUnitor : F.flip.obj unit ≅ 𝟭 C)
    (pentagon : NatTrans.Pentagon α.hom)
    (triangle : NatTrans.Triangle α.hom unit leftUnitor rightUnitor) :
    MonoidalCategory C where
  tensorUnit := unit
  tensorObj X₁ X₂ := (F.obj X₁).obj X₂
  whiskerLeft X₁ _ _ f₂ := (F.obj X₁).map f₂
  whiskerRight f₁ X₂ := (F.map f₁).app X₂
  associator X₁ X₂ X₃ := ((α.app X₁).app X₂).app X₃
  leftUnitor := leftUnitor.app
  rightUnitor := rightUnitor.app
  rightUnitor_naturality _ := rightUnitor.hom.naturality _
  associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ := by
    have h₁ := congr_app (congr_app (α.hom.naturality f₁) X₂) X₃
    have h₂ := congr_app ((α.hom.app Y₁).naturality f₂) X₃
    dsimp at h₁ h₂
    simp [← reassoc_of% h₁, reassoc_of% h₂]
  pentagon X₁ X₂ X₃ X₄ :=
    congr_app (congr_app (congr_app
      (congr_app pentagon.natTrans₁₂_comp_natTrans₂₃_comp_natTrans₃₄ X₁) X₂) X₃) X₄
  triangle X₁ X₃ :=
    congr_app (congr_app triangle.triangle X₁) X₃

end MonoidalCategory

end CategoryTheory
end
end

/-! ### WeilConjectures.FromJoel.CategoryTheory.QuotientThree -/
section
section

namespace CategoryTheory.Quotient

open _root_.CategoryTheory.Functor

variable {C₁ C₂ C₃ C₁₂ C₂₃ C : Type*}
  [Category C₁] [Category C₂] [Category C₃] [Category C₁₂] [Category C₂₃] [Category C]
  (r₁ : HomRel C₁) (r₂ : HomRel C₂) (r₁₂ : HomRel C₁₂) (r₂₃ : HomRel C₂₃) (r₃ : HomRel C₃)
  (r : HomRel C)

-- to be moved
variable {r₁} in
lemma functor_obj_surjective (X : Quotient r₁) :
    ∃ (Y : C₁), (functor r₁).obj Y = X :=
  ⟨X.as, rfl⟩

def natTransLift₃ {F G : Quotient r₁ ⥤ Quotient r₂ ⥤ Quotient r₃ ⥤ C}
    (τ : ((((whiskeringLeft₃ _).obj (functor r₁)).obj (functor r₂)).obj (functor r₃)).obj F ⟶
      ((((whiskeringLeft₃ _).obj (functor r₁)).obj (functor r₂)).obj (functor r₃)).obj G) :
    F ⟶ G where
  app X₁ :=
    { app X₂ :=
        { app X₃ := ((τ.app _).app _).app _
          naturality := by
            rintro _ _ ⟨f₃⟩
            exact ((τ.app X₁.as).app X₂.as).naturality f₃ }
      naturality := by
        rintro _ _ ⟨f₂⟩
        ext ⟨X₃⟩
        exact congr_app ((τ.app X₁.as).naturality f₂) X₃ }
  naturality := by
    rintro _ _ ⟨f₁⟩
    ext ⟨X₂⟩ ⟨X₃⟩
    exact congr_app (congr_app (τ.naturality f₁) X₂) X₃

@[simp]
lemma natTransLift₃_app_app_app
    {F G : Quotient r₁ ⥤ Quotient r₂ ⥤ Quotient r₃ ⥤ C}
    (τ : ((((whiskeringLeft₃ _).obj (functor r₁)).obj (functor r₂)).obj (functor r₃)).obj F ⟶
      ((((whiskeringLeft₃ _).obj (functor r₁)).obj (functor r₂)).obj (functor r₃)).obj G)
    (X₁ : C₁) (X₂ : C₂) (X₃ : C₃) :
    (((natTransLift₃ r₁ r₂ r₃ τ).app ((functor r₁).obj X₁)).app ((functor r₂).obj X₂)).app
      ((functor r₃).obj X₃) = ((τ.app X₁).app X₂).app X₃ := rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
@[simps]
def natIsoLift₃ {F G : Quotient r₁ ⥤ Quotient r₂ ⥤ Quotient r₃ ⥤ C}
    (τ : ((((whiskeringLeft₃ _).obj (functor r₁)).obj (functor r₂)).obj (functor r₃)).obj F ≅
      ((((whiskeringLeft₃ _).obj (functor r₁)).obj (functor r₂)).obj (functor r₃)).obj G) :
    F ≅ G where
  hom := natTransLift₃ _ _ _ τ.hom
  inv := natTransLift₃ _ _ _ τ.inv
  hom_inv_id := by
    ext X₁ X₂ X₃
    obtain ⟨X₁, rfl⟩ := X₁.functor_obj_surjective
    obtain ⟨X₂, rfl⟩ := X₂.functor_obj_surjective
    obtain ⟨X₃, rfl⟩ := X₃.functor_obj_surjective
    simp
  inv_hom_id := by
    ext X₁ X₂ X₃
    obtain ⟨X₁, rfl⟩ := X₁.functor_obj_surjective
    obtain ⟨X₂, rfl⟩ := X₂.functor_obj_surjective
    obtain ⟨X₃, rfl⟩ := X₃.functor_obj_surjective
    simp

variable {r₁ r₂ r₁₂ r₂₃ r₃ r}

set_option backward.defeqAttrib.useBackward true in
@[simps!]
def bifunctorComp₁₂Iso {F₁₂ : C₁ ⥤ C₂ ⥤ C₁₂} {G : C₁₂ ⥤ C₃ ⥤ C}
    {F₁₂' : Quotient r₁ ⥤ Quotient r₂ ⥤ Quotient r₁₂}
    {G' : Quotient r₁₂ ⥤ Quotient r₃ ⥤ Quotient r}
    (eF : (((whiskeringLeft₂ _).obj (functor r₁)).obj (functor r₂)).obj F₁₂' ≅
      F₁₂ ⋙ (whiskeringRight _ _ _).obj (functor r₁₂))
    (eG : (((whiskeringLeft₂ _).obj (functor r₁₂)).obj (functor r₃)).obj G' ≅
        G ⋙ (whiskeringRight _ _ _).obj (functor r)) :
    ((((whiskeringLeft₃ _).obj (functor r₁)).obj (functor r₂)).obj (functor r₃)).obj
      (bifunctorComp₁₂ F₁₂' G') ≅
        ((Functor.postcompose₃).obj (functor r)).obj (bifunctorComp₁₂ F₁₂ G) :=
  NatIso.ofComponents
    (fun X₁ ↦ NatIso.ofComponents
      (fun X₂ ↦ NatIso.ofComponents
        (fun X₃ ↦ (G'.mapIso ((eF.app X₁).app X₂)).app ((functor r₃).obj X₃) ≪≫
          (eG.app ((F₁₂.obj X₁).obj X₂)).app X₃)
        (fun {X₃ Y₃} f₃ ↦ by
          have := (eG.hom.app ((F₁₂.obj X₁).obj X₂)).naturality f₃
          dsimp at this ⊢
          simp only [NatTrans.naturality_assoc, Category.assoc, this]))
      (fun {X₂ Y₂} f₂ ↦ by
        ext X₃
        have h₁ := congr_app (G'.congr_map ((eF.hom.app X₁).naturality f₂)) ((functor r₃).obj X₃)
        have h₂ := congr_app (eG.hom.naturality ((F₁₂.obj X₁).map f₂)) X₃
        simp only [Functor.map_comp] at h₁
        dsimp at h₁ h₂ ⊢
        simp only [Category.assoc, reassoc_of% h₁, h₂]))
    (fun {X₁ Y₁} f₁ ↦ by
      ext X₂ X₃
      dsimp
      have h₂ := congr_app (G'.congr_map (congr_app (eF.hom.naturality f₁) X₂))
        ((functor r₃).obj X₃)
      have h₁ := congr_app (eG.hom.naturality ((F₁₂.map f₁).app X₂)) X₃
      dsimp at h₁ h₂ ⊢
      simp only [Functor.map_comp, NatTrans.comp_app] at h₂
      simp only [Category.assoc, ← h₁, reassoc_of% h₂])

set_option backward.defeqAttrib.useBackward true in
@[simps!]
def bifunctorComp₂₃Iso {F : C₁ ⥤ C₂₃ ⥤ C} {G₂₃ : C₂ ⥤ C₃ ⥤ C₂₃}
    {F' : Quotient r₁ ⥤ Quotient r₂₃ ⥤ Quotient r}
    {G₂₃' : Quotient r₂ ⥤ Quotient r₃ ⥤ Quotient r₂₃}
    (eF : (((whiskeringLeft₂ _).obj (functor r₁)).obj (functor r₂₃)).obj F' ≅
      F ⋙ (whiskeringRight _ _ _).obj (functor r))
    (eG : (((whiskeringLeft₂ _).obj (functor r₂)).obj (functor r₃)).obj G₂₃' ≅
      G₂₃ ⋙ (whiskeringRight _ _ _).obj (functor r₂₃)) :
    ((((whiskeringLeft₃ _).obj (functor r₁)).obj (functor r₂)).obj (functor r₃)).obj
      (bifunctorComp₂₃ F' G₂₃') ≅
        ((Functor.postcompose₃).obj (functor r)).obj (bifunctorComp₂₃ F G₂₃) :=
  NatIso.ofComponents
    (fun X₁ ↦ NatIso.ofComponents
      (fun X₂ ↦ NatIso.ofComponents
        (fun X₃ ↦ (F'.obj ((functor r₁).obj X₁)).mapIso ((eG.app X₂).app X₃) ≪≫
            (eF.app X₁).app ((G₂₃.obj X₂).obj X₃))
        (fun {X₃ Y₃} f₃ ↦ by
          have h₁ := (eF.hom.app X₁).naturality ((G₂₃.obj X₂).map f₃)
          have h₂ := ((F'.obj ((functor r₁).obj X₁)).congr_map
            ((eG.hom.app X₂).naturality f₃))
          dsimp at h₁ h₂ ⊢
          simp only [Functor.map_comp] at h₂
          simp only [Category.assoc, ← h₁, ← reassoc_of% h₂]))
      (fun {X₂ Y₂} f₂ ↦ by
        ext X₃
        have h₁ := ((F'.obj ((functor r₁).obj X₁)).congr_map
          (congr_app (eG.hom.naturality f₂) X₃))
        have h₂ := (eF.hom.app X₁).naturality ((G₂₃.map f₂).app X₃)
        dsimp at h₁ h₂ ⊢
        simp only [Functor.map_comp] at h₁
        simp only [Category.assoc, reassoc_of% h₁, h₂]))
    (fun {X₁ Y₁} f₁ ↦ by
      ext X₂ X₃
      dsimp
      have h₁ := congr_app (eF.hom.naturality f₁) ((G₂₃.obj X₂).obj X₃)
      dsimp at h₁
      simp only [Category.assoc, ← h₁, NatTrans.naturality_assoc])

end CategoryTheory.Quotient
end
end

/-! ### WeilConjectures.FromJoel.Algebra.Homology.HomotopyCategory.Monoidal -/
section
section

open CategoryTheory Category Limits MonoidalCategory HomologicalComplex Functor

namespace HomotopyCategory

variable (C : Type*) [Category C] [Preadditive C] [MonoidalCategory C] [HasZeroObject C]
  [(curriedTensor C).Additive]
  [∀ (X₁ : C), ((curriedTensor C).obj X₁).Additive]
  {I : Type*} [AddMonoid I] (c : ComplexShape I) [c.TensorSigns]
  [∀ (X₁ X₂ : GradedObject I C), X₁.HasTensor X₂]
  [∀ (X₁ : C), PreservesColimit (Functor.empty C) ((curriedTensor C).obj X₁)]
  [∀ (X₂ : C), PreservesColimit (Functor.empty C) ((curriedTensor C).flip.obj X₂)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject I C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject I C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject I C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃] [DecidableEq I]

noncomputable example : MonoidalCategory (HomologicalComplex C c) := inferInstance

namespace MonoidalCategory

variable [∀ (K₁ K₂ : HomologicalComplex C c), HasMapBifunctor K₁ K₂ (curriedTensor C) c]

noncomputable abbrev unit : HomotopyCategory C c :=
  (quotient _ _).obj (𝟙_ _)

noncomputable def bifunctor :
    HomotopyCategory C c ⥤ HomotopyCategory C c ⥤ HomotopyCategory C c :=
  (curriedTensor C).bifunctorMapHomotopyCategory c c c

noncomputable def bifunctorIso :
    (((whiskeringLeft₂ _).obj (quotient C c)).obj (quotient C c)).obj (bifunctor C c ) ≅
      MonoidalCategory.curriedTensor (HomologicalComplex C c) ⋙
        (whiskeringRight _ _ _).obj (quotient C c) := Iso.refl _

@[simp]
lemma bifunctorIso_hom_app_app (K₁ K₂ : HomologicalComplex C c) :
  ((bifunctorIso C c).hom.app K₁).app K₂ = 𝟙 _ := rfl

@[simp]
lemma bifunctorIso_inv_app_app (K₁ K₂ : HomologicalComplex C c) :
  ((bifunctorIso C c).inv.app K₁).app K₂ = 𝟙 _ := rfl

noncomputable def bifunctorComp₁₂Iso :
    ((((whiskeringLeft₃ (HomotopyCategory C c)).obj (quotient C c)).obj
      (quotient C c)).obj (quotient C c)).obj
        (bifunctorComp₁₂ (bifunctor C c) (bifunctor C c)) ≅
    (Functor.postcompose₃.obj (quotient C c)).obj
      (bifunctorComp₁₂ (curriedTensor (HomologicalComplex C c))
        (curriedTensor (HomologicalComplex C c))) :=
  Quotient.bifunctorComp₁₂Iso (bifunctorIso C c) (bifunctorIso C c)

noncomputable def bifunctorComp₂₃Iso :
    ((((whiskeringLeft₃ (HomotopyCategory C c)).obj (quotient C c)).obj
      (quotient C c)).obj (quotient C c)).obj
      (bifunctorComp₂₃ (bifunctor C c) (bifunctor C c)) ≅
    (Functor.postcompose₃.obj (quotient C c)).obj
      (bifunctorComp₂₃ (curriedTensor (HomologicalComplex C c))
        (curriedTensor (HomologicalComplex C c))) :=
  Quotient.bifunctorComp₂₃Iso (bifunctorIso C c) (bifunctorIso C c)

variable {C c}

set_option backward.defeqAttrib.useBackward true in
@[simp]
lemma bifunctorComp₁₂Iso_hom_app_app_app (K₁ K₂ K₃ : HomologicalComplex C c) :
    (((bifunctorComp₁₂Iso C c).hom.app K₁).app K₂).app K₃ = 𝟙 _ := by
  dsimp only [bifunctorComp₁₂Iso]
  simp only [whiskeringLeft₃_obj_obj_obj_obj_obj_obj_obj, bifunctorComp₁₂_obj,
    bifunctorComp₁₂Obj_obj_obj, postcompose₃_obj_obj_obj_obj_obj, curriedTensor_obj_obj,
    Quotient.bifunctorComp₁₂Iso_hom_app_app_app, bifunctorIso_hom_app_app,
    whiskeringLeft₂_obj_obj_obj_obj_obj]
  erw [comp_id, (bifunctor C c).map_id]
  rfl

set_option backward.defeqAttrib.useBackward true in
@[simp]
lemma bifunctorComp₁₂Iso_inv_app_app_app (K₁ K₂ K₃ : HomologicalComplex C c) :
    (((bifunctorComp₁₂Iso C c).inv.app K₁).app K₂).app K₃ = 𝟙 _ := by
  dsimp only [bifunctorComp₁₂Iso]
  simp only [postcompose₃_obj_obj_obj_obj_obj, bifunctorComp₁₂_obj, bifunctorComp₁₂Obj_obj_obj,
    curriedTensor_obj_obj, whiskeringLeft₃_obj_obj_obj_obj_obj_obj_obj,
    Quotient.bifunctorComp₁₂Iso_inv_app_app_app, bifunctorIso_inv_app_app, comp_obj,
    whiskeringRight_obj_obj]
  erw [id_comp, (bifunctor C c).map_id]
  rfl

set_option backward.defeqAttrib.useBackward true in
@[simp]
lemma bifunctorComp₂₃Iso_hom_app_app_app (K₁ K₂ K₃ : HomologicalComplex C c) :
    (((bifunctorComp₂₃Iso C c).hom.app K₁).app K₂).app K₃ = 𝟙 _ := by
  dsimp only [bifunctorComp₂₃Iso]
  simp only [whiskeringLeft₃_obj_obj_obj_obj_obj_obj_obj, bifunctorComp₂₃_obj,
    bifunctorComp₂₃Obj_obj_obj, postcompose₃_obj_obj_obj_obj_obj, curriedTensor_obj_obj,
    Quotient.bifunctorComp₂₃Iso_hom_app_app_app, bifunctorIso_hom_app_app,
    whiskeringLeft₂_obj_obj_obj_obj_obj]
  erw [comp_id, ((bifunctor C c).obj _).map_id]
  rfl

set_option backward.defeqAttrib.useBackward true in
@[simp]
lemma bifunctorComp₂₃Iso_inv_app_app_app (K₁ K₂ K₃ : HomologicalComplex C c) :
    (((bifunctorComp₂₃Iso C c).inv.app K₁).app K₂).app K₃ = 𝟙 _ := by
  dsimp only [bifunctorComp₂₃Iso]
  simp only [postcompose₃_obj_obj_obj_obj_obj, bifunctorComp₂₃_obj, bifunctorComp₂₃Obj_obj_obj,
    curriedTensor_obj_obj, whiskeringLeft₃_obj_obj_obj_obj_obj_obj_obj,
    Quotient.bifunctorComp₂₃Iso_inv_app_app_app, bifunctorIso_inv_app_app, comp_obj,
    whiskeringRight_obj_obj]
  erw [id_comp, ((bifunctor C c).obj _).map_id]
  rfl

variable (C c)

noncomputable def associator :
    bifunctorComp₁₂ (bifunctor C c) (bifunctor C c) ≅
      bifunctorComp₂₃ (bifunctor C c) (bifunctor C c) :=
  Quotient.natIsoLift₃ _ _ _
    (bifunctorComp₁₂Iso C c ≪≫ (Functor.postcompose₃.obj (quotient C c)).mapIso
      (curriedAssociatorNatIso (HomologicalComplex C c)) ≪≫
        (bifunctorComp₂₃Iso C c).symm)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
variable {C c} in
@[simp]
lemma associator_hom_app_app_app (K₁ K₂ K₃ : HomologicalComplex C c) :
    (((associator C c).hom.app ((quotient C c).obj K₁)).app ((quotient C c).obj K₂)).app
      ((quotient C c).obj K₃) =
        (quotient C c).map (α_ K₁ K₂ K₃).hom  := by
  dsimp [associator]
  erw [Quotient.natTransLift₃_app_app_app]
  dsimp
  rw [bifunctorComp₁₂Iso_hom_app_app_app, bifunctorComp₂₃Iso_inv_app_app_app]
  dsimp
  rw [comp_id]
  apply Category.id_comp

noncomputable def leftUnitor :
    (bifunctor C c).obj (unit C c) ≅ 𝟭 (HomotopyCategory C c) :=
  Quotient.natIsoLift _
    ((bifunctorIso C c).app (𝟙_ _) ≪≫
    isoWhiskerRight (leftUnitorNatIso (HomologicalComplex C c)) (quotient C c))

variable {C c} in
@[simp]
lemma leftUnitor_hom_app (K : HomologicalComplex C c) :
    (leftUnitor C c).hom.app ((quotient C c).obj K) = (quotient C c).map (λ_ K).hom := by
  apply id_comp

noncomputable def rightUnitor :
    (bifunctor C c).flip.obj (unit C c) ≅ 𝟭 (HomotopyCategory C c) :=
  Quotient.natIsoLift _
    (((flipFunctor _ _ _).mapIso (bifunctorIso C c)).app (𝟙_ _) ≪≫
      isoWhiskerRight (rightUnitorNatIso (HomologicalComplex C c)) (quotient C c))

variable {C c} in
@[simp]
lemma rightUnitor_hom_app (K : HomologicalComplex C c) :
    (rightUnitor C c).hom.app ((quotient C c).obj K) = (quotient C c).map (ρ_ K).hom := by
  apply id_comp

set_option backward.defeqAttrib.useBackward true in
lemma triangle :
    NatTrans.Triangle (associator C c).hom (unit C c) (leftUnitor C c) (rightUnitor C c) where
  triangle := by
    ext K L
    obtain ⟨K, rfl⟩ := K.quotient_obj_surjective
    obtain ⟨L, rfl⟩ := L.quotient_obj_surjective
    dsimp
    rw [leftUnitor_hom_app, rightUnitor_hom_app, associator_hom_app_app_app]
    exact (quotient C c).congr_map (CategoryTheory.MonoidalCategory.triangle K L)

omit [∀ (X₁ X₂ X₃ X₄ : GradedObject I C), X₁.HasTensor₄ObjExt X₂ X₃ X₄] in
lemma quotient_map_whiskerRight {K₁ L₁ : HomologicalComplex C c} (f₁ : K₁ ⟶ L₁)
    (K₂ : HomologicalComplex C c) :
    (quotient C c).map (f₁ ▷ K₂) =
      ((bifunctor C c).map ((quotient C c).map f₁)).app ((quotient C c).obj K₂) := rfl

omit [∀ (X₁ X₂ X₃ X₄ : GradedObject I C), X₁.HasTensor₄ObjExt X₂ X₃ X₄] in
lemma quotient_map_whiskerLeft (K₁ : HomologicalComplex C c) {K₂ L₂ : HomologicalComplex C c}
    (f₂ : K₂ ⟶ L₂) :
    (quotient C c).map (K₁ ◁ f₂) =
      ((bifunctor C c).obj ((quotient C c).obj K₁)).map ((quotient C c).map f₂) := rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma pentagon :
    NatTrans.Pentagon (associator C c).hom where
  natTrans₁₂_comp_natTrans₂₃_comp_natTrans₃₄ := by
    ext K₁ K₂ K₃ K₄
    obtain ⟨K₁, rfl⟩ := K₁.quotient_obj_surjective
    obtain ⟨K₂, rfl⟩ := K₂.quotient_obj_surjective
    obtain ⟨K₃, rfl⟩ := K₃.quotient_obj_surjective
    obtain ⟨K₄, rfl⟩ := K₄.quotient_obj_surjective
    dsimp
    have h₁ := ((associator C c).hom.app ((quotient C c).obj K₁)).naturality
      (((bifunctorIso C c).hom.app K₂).app K₃)
    have h₂ := congr_app ((associator C c).hom.naturality
      (((bifunctorIso C c).hom.app K₁).app K₂)) ((quotient C c).obj K₃)
    have h₃ := (((associator C c).hom.app ((quotient C c).obj K₁)).app
      ((quotient C c).obj K₂)).naturality (((bifunctorIso C c).hom.app K₃).app K₄)
    dsimp at h₁ h₂ h₃
    simp only [CategoryTheory.Functor.map_id, id_comp, comp_id, NatTrans.id_app,
      bifunctorComp₁₂_obj, bifunctorComp₂₃_obj] at h₁ h₂ h₃
    rw [associator_hom_app_app_app K₁ K₂ K₃, associator_hom_app_app_app K₂ K₃ K₄,
      ← h₁, associator_hom_app_app_app K₁ (K₂ ⊗ K₃) K₄, ← h₂,
      associator_hom_app_app_app (K₁ ⊗ K₂) K₃ K₄, ← h₃,
      associator_hom_app_app_app K₁ K₂ (K₃ ⊗ K₄),
      ← quotient_map_whiskerRight, ← quotient_map_whiskerLeft]
    have := (quotient C c).congr_map (CategoryTheory.MonoidalCategory.pentagon K₁ K₂ K₃ K₄)
    simp only [Functor.map_comp] at this
    exact this

noncomputable instance instMonoidalCategory : MonoidalCategory (HomotopyCategory C c) :=
  .ofBifunctor (unit C c) (bifunctor C c) (associator C c)
  (leftUnitor C c) (rightUnitor C c) (pentagon C c) (triangle C c)

set_option backward.isDefEq.respectTransparency false in
noncomputable instance : (quotient C c).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso _ _ := Iso.refl _
      associativity _ _ _ := by simp [← associator_hom_app_app_app]; rfl
      left_unitality _ := by simp [← leftUnitor_hom_app]; rfl
      right_unitality _ := by simp [← rightUnitor_hom_app]; rfl }

end MonoidalCategory

end HomotopyCategory
end
end

/-! ### WeilConjectures.FromJoel.CategoryTheory.Functor.Derived.LeftDerived -/
section
section

namespace CategoryTheory

open Limits Opposite

variable {C C' D D' H H' : Type*} [Category C] [Category D] [Category H] [Category H']
  [Category D'] [Category C']

namespace Functor

section

variable {L : C ⥤ D} {F : C ⥤ H}

@[simps!]
protected def RightExtension.op (E : RightExtension L F) : LeftExtension L.op F.op :=
  LeftExtension.mk (F' := E.left.op) (NatTrans.op E.hom)

@[simps!]
protected def RightExtension.unop (E : RightExtension L.op F.op) : LeftExtension L F :=
  LeftExtension.mk (F' := E.left.unop) (NatTrans.unop E.hom)

@[simps!]
protected def LeftExtension.op (E : LeftExtension L F) : RightExtension L.op F.op :=
  RightExtension.mk (F' := E.right.op) (NatTrans.op E.hom)

@[simps!]
protected def LeftExtension.unop (E : LeftExtension L.op F.op) : RightExtension L F :=
  RightExtension.mk (F' := E.right.unop) (NatTrans.unop E.hom)

variable (L F)

set_option backward.defeqAttrib.useBackward true in
@[simps]
def rightExtensionOpEquivalence :
    (RightExtension L F)ᵒᵖ ≌ LeftExtension L.op F.op where
  functor :=
    { obj E := E.unop.op
      map f := StructuredArrow.homMk (NatTrans.op f.unop.left)
        (congr_arg NatTrans.op (CostructuredArrow.w f.unop)) }
  inverse :=
    { obj E := op (E.unop)
      map f := (CostructuredArrow.homMk (NatTrans.unop f.right)
        (congr_arg NatTrans.unop (StructuredArrow.w f))).op }
  unitIso := Iso.refl _
  counitIso := Iso.refl _

set_option backward.defeqAttrib.useBackward true in
@[simps]
def leftExtensionOpEquivalence :
    (LeftExtension L F)ᵒᵖ ≌ RightExtension L.op F.op where
  functor :=
    { obj E := E.unop.op
      map f := CostructuredArrow.homMk (NatTrans.op f.unop.right)
        (congr_arg NatTrans.op (StructuredArrow.w f.unop)) }
  inverse :=
    { obj E := op (E.unop)
      map f := (StructuredArrow.homMk (NatTrans.unop f.left)
        (congr_arg NatTrans.unop (CostructuredArrow.w f))).op }
  unitIso := Iso.refl _
  counitIso := Iso.refl _

variable {L F}

namespace RightExtension.IsUniversal

end RightExtension.IsUniversal

namespace LeftExtension.IsUniversal

end LeftExtension.IsUniversal

end

section

variable {F' : D ⥤ H} {L : C ⥤ D} {F : C ⥤ H}

end

section

variable
  (F' : H ⥤ D) {F : C ⥤ D} {L : C ⥤ H}
  (α : L ⋙ F' ⟶ F) (β : F ⟶ L ⋙ F')
  (W : MorphismProperty C) [L.IsLocalization W]

end

section

variable (F : C ⥤ D) (W : MorphismProperty C)

end

section

variable (LF : D ⥤ H) {F : C ⥤ H} {L : C ⥤ D}
  (α : L ⋙ LF ⟶ F) (W : MorphismProperty C) [L.IsLocalization W]

set_option backward.defeqAttrib.useBackward true in
instance [IsIso α] : LF.IsLeftDerivedFunctor α W where
  isRightKanExtension :=
    letI lifting : Localization.Lifting L W F LF := ⟨asIso α⟩
    ⟨⟨IsTerminal.ofUniqueHom
      (fun G => CostructuredArrow.homMk
        (Localization.liftNatTrans L W (L ⋙ G.left) F G.left LF G.hom) (by
          ext X
          dsimp
          simp only [Localization.liftNatTrans_app, comp_obj, Category.assoc]
          dsimp [Localization.Lifting.iso, lifting]
          simp only [NatIso.isIso_inv_app, comp_obj, IsIso.inv_hom_id,
            Category.comp_id, Category.id_comp]))
      (fun G φ => by
        ext1
        apply Localization.natTrans_ext L W
        intro X
        dsimp
        simp only [Localization.liftNatTrans_app, comp_obj]
        dsimp [Localization.Lifting.iso, lifting]
        simpa using NatTrans.congr_app φ.w X)⟩⟩

example (G : D ⥤ H) : G.IsLeftDerivedFunctor (𝟙 (L ⋙ G)) W := inferInstance

end

end Functor

end CategoryTheory
end
end

/-! ### WeilConjectures.FromJoel.CategoryTheory.Functor.Derived.LeftDerivedTwo -/
section
section

namespace CategoryTheory

namespace Functor

variable {C₁ C₂ D₁ D₂ H : Type*} [Category C₁] [Category C₂]
  [Category D₁] [Category D₂] [Category H]

set_option backward.defeqAttrib.useBackward true in
@[simps]
def whiskeringLeft₂Equiv {F : D₁ ⥤ D₂ ⥤ H} {G : C₁ ⥤ C₂ ⥤ H}
    {L₁ : C₁ ⥤ D₁} {L₂ : C₂ ⥤ D₂} :
    ((((whiskeringLeft₂ H).obj L₁).obj L₂).obj F ⟶ G) ≃
      (L₁.prod L₂ ⋙ uncurry.obj F ⟶ uncurry.obj G) where
  toFun α :=
    { app := fun ⟨X₁, X₂⟩ ↦ (α.app X₁).app X₂
      naturality := by
        rintro X Y f
        have h₁ := NatTrans.congr_app (α.naturality f.1) X.2
        have h₂ := (α.app Y.1).naturality f.2
        dsimp at h₁ h₂ ⊢
        rw [Category.assoc, h₂, reassoc_of% h₁] }
  invFun β :=
    { app X₁ :=
        { app X₂ := β.app (X₁, X₂)
          naturality {X₂ Y₂} f₂ := by
            simpa using β.naturality ((𝟙 X₁, f₂) : (X₁, X₂) ⟶ (X₁, Y₂)) }
      naturality {X₁ Y₁} f₁ := by
        ext X₂
        simpa using β.naturality ((f₁, 𝟙 X₂) : (X₁, X₂) ⟶ (Y₁, X₂)) }
  left_inv _ := rfl
  right_inv _ := rfl

variable (LF : D₁ ⥤ D₂ ⥤ H) (F : C₁ ⥤ C₂ ⥤ H)
  {L₁ : C₁ ⥤ D₁} {L₂ : C₂ ⥤ D₂}
  (α : (((whiskeringLeft₂ H).obj L₁).obj L₂).obj LF ⟶ F)
  (W₁ : MorphismProperty C₁) (W₂ : MorphismProperty C₂)
  [L₁.IsLocalization W₁] [L₂.IsLocalization W₂]

@[reducible]
def HasLeftDerivedFunctor₂ := (uncurry.obj F).HasLeftDerivedFunctor (W₁.prod W₂)

variable [W₁.ContainsIdentities] [W₂.ContainsIdentities]

variable {F}

@[reducible]
def IsLeftDerivedFunctor₂ : Prop :=
  (uncurry.obj LF).IsLeftDerivedFunctor (whiskeringLeft₂Equiv α) (W₁.prod W₂)

section

variable (F L₁ L₂)
variable [HasLeftDerivedFunctor₂ F W₁ W₂]

noncomputable def leftDerived₂ : D₁ ⥤ D₂ ⥤ H :=
    curry.obj ((uncurry.obj F).totalLeftDerived (L₁.prod L₂) (W₁.prod W₂))

noncomputable def leftDerivedCounit₂ :
    (((whiskeringLeft₂ H).obj L₁).obj L₂).obj (leftDerived₂ F L₁ L₂ W₁ W₂) ⟶ F :=
  whiskeringLeft₂Equiv.symm (whiskerLeft _ (currying.counitIso.hom.app _) ≫
    ((uncurry.obj F).totalLeftDerivedCounit (L₁.prod L₂) (W₁.prod W₂)))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
instance : (leftDerived₂ F L₁ L₂ W₁ W₂).IsLeftDerivedFunctor₂
    (leftDerivedCounit₂ F L₁ L₂ W₁ W₂) W₁ W₂ := by
  refine (isLeftDerivedFunctor_iff_of_iso _ _
    ((uncurry.obj F).totalLeftDerivedCounit (L₁.prod L₂) (W₁.prod W₂)) _ _
    (currying.counitIso.symm.app
      (((uncurry.obj F).totalLeftDerived (L₁.prod L₂) (W₁.prod W₂)))) ?_).1 inferInstance
  ext
  simp [leftDerivedCounit₂]

end

section

variable [LF.IsLeftDerivedFunctor₂ α W₁ W₂]
  (G : D₁ ⥤ D₂ ⥤ H)
  (β : (((whiskeringLeft₂ H).obj L₁).obj L₂).obj G ⟶ F)

noncomputable def leftDerived₂Lift : G ⟶ LF :=
  fullyFaithfulUncurry.preimage
    (leftDerivedLift (LF := uncurry.obj LF)
      (whiskeringLeft₂Equiv α) (W₁.prod W₂) (uncurry.obj G)
      (whiskeringLeft₂Equiv β))

set_option backward.defeqAttrib.useBackward true in
@[reassoc (attr := simp)]
lemma leftDerived₂_fac_app_app (X₁ : C₁) (X₂ : C₂) :
    ((leftDerived₂Lift LF α W₁ W₂ G β).app (L₁.obj X₁)).app (L₂.obj X₂) ≫
      (α.app X₁).app X₂ = (β.app X₁).app X₂ := by
  simpa [leftDerived₂Lift, fullyFaithfulUncurry, Equivalence.fullyFaithfulFunctor]
    using leftDerived_fac_app (LF := uncurry.obj LF)
      (whiskeringLeft₂Equiv α) (W₁.prod W₂) (uncurry.obj G)
      (whiskeringLeft₂Equiv β) (X₁, X₂)

set_option backward.defeqAttrib.useBackward true in
@[reassoc (attr := simp)]
lemma leftDerived₂_fac :
    (((whiskeringLeft₂ H).obj L₁).obj L₂).map (leftDerived₂Lift LF α W₁ W₂ G β) ≫ α = β := by
  aesop

include W₁ W₂ in
lemma leftDerived₂_ext (G : D₁ ⥤ D₂ ⥤ H) (γ₁ γ₂ : G ⟶ LF)
    (hγ : (((whiskeringLeft₂ H).obj L₁).obj L₂).map γ₁ ≫ α =
      (((whiskeringLeft₂ H).obj L₁).obj L₂).map γ₂ ≫ α) : γ₁ = γ₂ := by
  apply uncurry.map_injective
  apply leftDerived_ext (α := (whiskeringLeft₂Equiv α)) (W := W₁.prod W₂)
  ext ⟨X₁, X₂⟩
  exact congr_app (congr_app hγ X₁) X₂

end

variable {LF}

def bifunctorCounit₁ (X₁ : C₁) : L₂ ⋙ LF.obj (L₁.obj X₁) ⟶ F.obj X₁ := α.app X₁

@[simp]
lemma bifunctorCounit₁_app (X₁ : C₁) (X₂ : C₂) :
    (bifunctorCounit₁ α X₁).app X₂ = (α.app X₁).app X₂ := rfl

def bifunctorCounit₂ (X₂ : C₂) : L₁ ⋙ LF.flip.obj (L₂.obj X₂) ⟶ F.flip.obj X₂ :=
  ((flipFunctor _ _ _).map α).app X₂

@[simp]
lemma bifunctorCounit₂_app (X₁ : C₁) (X₂ : C₂) :
    (bifunctorCounit₂ α X₂).app X₁ = (α.app X₁).app X₂ := rfl

end Functor

end CategoryTheory
end
end

/-! ### WeilConjectures.FromJoel.CategoryTheory.Functor.CurryingThree -/
section
section

namespace CategoryTheory

namespace Functor

variable {C₁ C₂ C₃ E : Type*} [Category C₁] [Category C₂] [Category C₃] [Category E]

@[simp]
lemma uncurry₃_obj_map (F : C₁ ⥤ C₂ ⥤ C₃ ⥤ E) {X Y : C₁ × C₂ × C₃} (f : X ⟶ Y) :
    (uncurry₃.obj F).map f = (((F.map f.1).app X.2.1).app X.2.2 ≫
      ((F.obj Y.1).map f.2.1).app X.2.2) ≫ ((F.obj Y.1).obj Y.2.1).map f.2.2 :=
  rfl

@[simp]
lemma uncurry₃_map_app {F G : C₁ ⥤ C₂ ⥤ C₃ ⥤ E} (f : F ⟶ G) (X : C₁ × C₂ × C₃) :
    (uncurry₃.map f).app X = ((f.app X.1).app X.2.1).app X.2.2 :=
  rfl

end Functor

end CategoryTheory
end
end

/-! ### WeilConjectures.FromJoel.CategoryTheory.Functor.Derived.LeftDerivedThree -/
section
section

namespace CategoryTheory

namespace Functor

variable {C₁ C₂ C₃ D₁ D₂ D₃ H : Type*} [Category C₁] [Category C₂] [Category C₃]
  [Category D₁] [Category D₂] [Category D₃] [Category H]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
@[simps]
def whiskeringLeft₃Equiv {F : D₁ ⥤ D₂ ⥤ D₃ ⥤ H} {G : C₁ ⥤ C₂ ⥤ C₃ ⥤ H}
    {L₁ : C₁ ⥤ D₁} {L₂ : C₂ ⥤ D₂} {L₃ : C₃ ⥤ D₃} :
    (((((whiskeringLeft₃ H).obj L₁).obj L₂).obj L₃).obj F ⟶ G) ≃
      (L₁.prod (L₂.prod L₃) ⋙ uncurry₃.obj F ⟶ uncurry₃.obj G) where
  toFun α :=
    { app := fun ⟨X₁, X₂, X₃⟩ ↦ ((α.app X₁).app X₂).app X₃
      naturality X Y f := by
        have h₁ := congr_app (congr_app (α.naturality f.1) X.2.1) X.2.2
        have h₂ := congr_app ((α.app Y.1).naturality f.2.1) X.2.2
        have h₃ := ((α.app Y.1).app Y.2.1).naturality f.2.2
        dsimp at h₁ h₂ h₃ ⊢
        rw [Category.assoc, Category.assoc, Category.assoc, h₃, reassoc_of% h₂, reassoc_of% h₁] }
  invFun β :=
    { app X₁ :=
        { app X₂ :=
            { app X₃ := β.app (X₁, X₂, X₃)
              naturality {X₃ Y₃} f₃ := by
                simpa using β.naturality ((𝟙 X₁, 𝟙 X₂, f₃) : (X₁, X₂, X₃) ⟶ (X₁, X₂, Y₃)) }
          naturality {X₂ Y₂} f₂ := by
            ext X₃
            simpa using β.naturality ((𝟙 X₁, f₂, 𝟙 X₃) : (X₁, X₂, X₃) ⟶ (X₁, Y₂, X₃)) }
      naturality {X₁ Y₁} f₁ := by
        ext X₂ X₃
        simpa using β.naturality ((f₁, 𝟙 X₂, 𝟙 X₃) : (X₁, X₂, X₃) ⟶ (Y₁, X₂, X₃)) }
  left_inv _ := rfl
  right_inv _ := rfl

variable (LF LF' LF'' : D₁ ⥤ D₂ ⥤ D₃ ⥤ H) (F F' F'' : C₁ ⥤ C₂ ⥤ C₃ ⥤ H)
  {L₁ : C₁ ⥤ D₁} {L₂ : C₂ ⥤ D₂} {L₃ : C₃ ⥤ D₃}
  (α : ((((whiskeringLeft₃ H).obj L₁).obj L₂).obj L₃).obj LF ⟶ F)
  (α' : ((((whiskeringLeft₃ H).obj L₁).obj L₂).obj L₃).obj LF' ⟶ F')
  (α'₂ : ((((whiskeringLeft₃ H).obj L₁).obj L₂).obj L₃).obj LF' ⟶ F)
  (α'' : ((((whiskeringLeft₃ H).obj L₁).obj L₂).obj L₃).obj LF'' ⟶ F'')
  (W₁ : MorphismProperty C₁) (W₂ : MorphismProperty C₂) (W₃ : MorphismProperty C₃)
  [L₁.IsLocalization W₁] [L₂.IsLocalization W₂] [L₃.IsLocalization W₃]

@[reducible]
def HasLeftDerivedFunctor₃ := (uncurry₃.obj F).HasLeftDerivedFunctor (W₁.prod (W₂.prod W₃))

variable [W₁.ContainsIdentities] [W₂.ContainsIdentities] [W₃.ContainsIdentities]

variable {F F'}

@[reducible]
def IsLeftDerivedFunctor₃ : Prop :=
  (uncurry₃.obj LF).IsLeftDerivedFunctor (whiskeringLeft₃Equiv α) (W₁.prod (W₂.prod W₃))

section

variable (F L₁ L₂ L₃) [HasLeftDerivedFunctor₃ F W₁ W₂ W₃]

end

section

variable [LF.IsLeftDerivedFunctor₃ α W₁ W₂ W₃]
  [LF'.IsLeftDerivedFunctor₃ α' W₁ W₂ W₃]
  [LF''.IsLeftDerivedFunctor₃ α'' W₁ W₂ W₃]
  (G : D₁ ⥤ D₂ ⥤ D₃ ⥤ H)
  (β : ((((whiskeringLeft₃ H).obj L₁).obj L₂).obj L₃).obj G ⟶ F)

noncomputable def leftDerived₃Lift : G ⟶ LF :=
  fullyFaithfulUncurry₃.preimage
    (leftDerivedLift (LF := uncurry₃.obj LF)
      (whiskeringLeft₃Equiv α) (W₁.prod (W₂.prod W₃)) (uncurry₃.obj G)
      (whiskeringLeft₃Equiv β))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
lemma leftDerived₃_fac_app_app (X₁ : C₁) (X₂ : C₂) (X₃ : C₃) :
    (((leftDerived₃Lift LF α W₁ W₂ W₃ G β).app (L₁.obj X₁)).app (L₂.obj X₂)).app (L₃.obj X₃) ≫
      ((α.app X₁).app X₂).app X₃ = ((β.app X₁).app X₂).app X₃ := by
  simpa [leftDerived₃Lift, fullyFaithfulUncurry₃, Equivalence.fullyFaithfulFunctor] using
    (leftDerived_fac_app (LF := uncurry₃.obj LF)
      (whiskeringLeft₃Equiv α) (W₁.prod (W₂.prod W₃)) (uncurry₃.obj G)
      (whiskeringLeft₃Equiv β)) (X₁, X₂, X₃)

set_option backward.defeqAttrib.useBackward true in
@[reassoc (attr := simp)]
lemma leftDerived₃_fac :
    ((((whiskeringLeft₃ H).obj L₁).obj L₂).obj L₃).map
      (leftDerived₃Lift LF α W₁ W₂ W₃ G β) ≫ α = β := by
  aesop

include W₁ W₂ W₃ in
lemma leftDerived₃_ext (G : D₁ ⥤ D₂ ⥤ D₃ ⥤ H) (γ₁ γ₂ : G ⟶ LF)
    (hγ : ((((whiskeringLeft₃ H).obj L₁).obj L₂).obj L₃).map γ₁ ≫ α =
      ((((whiskeringLeft₃ H).obj L₁).obj L₂).obj L₃).map γ₂ ≫ α) : γ₁ = γ₂ := by
  apply uncurry₃.map_injective
  apply leftDerived_ext (α := (whiskeringLeft₃Equiv α)) (W := W₁.prod (W₂.prod W₃))
  ext ⟨X₁, X₂, X₃⟩
  exact congr_app (congr_app (congr_app hγ X₁) X₂) X₃

noncomputable def leftDerived₃NatTrans (τ : F ⟶ F') : LF ⟶ LF' :=
  LF'.leftDerived₃Lift α' W₁ W₂ W₃ LF (α ≫ τ)

omit [LF.IsLeftDerivedFunctor₃ α W₁ W₂ W₃] in
@[reassoc (attr := simp)]
lemma leftDerived₃NatTrans_fac (τ : F ⟶ F') :
    ((((whiskeringLeft₃ H).obj L₁).obj L₂).obj L₃).map
      (leftDerived₃NatTrans LF LF' α α' W₁ W₂ W₃ τ) ≫ α' =
    α ≫ τ := by
  dsimp only [leftDerived₃NatTrans]
  simp

omit [LF.IsLeftDerivedFunctor₃ α W₁ W₂ W₃] in
@[reassoc (attr := simp)]
lemma leftDerived₃NatTrans_fac_app_app_app (τ : F ⟶ F') (X₁ : C₁) (X₂ : C₂) (X₃ : C₃) :
    (((leftDerived₃NatTrans LF LF' α α' W₁ W₂ W₃ τ).app (L₁.obj X₁)).app
      (L₂.obj X₂)).app (L₃.obj X₃) ≫ ((α'.app X₁).app X₂).app X₃ =
      ((α.app X₁).app X₂).app X₃ ≫ ((τ.app X₁).app X₂).app X₃ := by
  dsimp only [leftDerived₃NatTrans]
  simp

@[simp]
lemma leftDerived₃NatTrans_id :
    leftDerived₃NatTrans LF LF α α W₁ W₂ W₃ (𝟙 F) = 𝟙 LF :=
  leftDerived₃_ext LF α W₁ W₂ W₃ _ _ _ (by aesop_cat)

omit [LF.IsLeftDerivedFunctor₃ α W₁ W₂ W₃] in
@[reassoc (attr := simp)]
lemma leftDerived₃NatTrans_comp (τ : F ⟶ F') (τ' : F' ⟶ F'') :
  leftDerived₃NatTrans LF LF' α α' W₁ W₂ W₃ τ ≫
      leftDerived₃NatTrans LF' LF'' α' α'' W₁ W₂ W₃ τ' =
    leftDerived₃NatTrans LF LF'' α α'' W₁ W₂ W₃ (τ ≫ τ') :=
  leftDerived₃_ext LF'' α'' W₁ W₂ W₃ _ _ _ (by aesop_cat)

@[simps]
noncomputable def leftDerived₃NatIso (τ : F ≅ F') :
    LF ≅ LF' where
  hom := leftDerived₃NatTrans LF LF' α α' W₁ W₂ W₃ τ.hom
  inv := leftDerived₃NatTrans LF' LF α' α W₁ W₂ W₃ τ.inv

@[simp]
noncomputable def leftDerivedFunctor₃Unique [LF'.IsLeftDerivedFunctor₃ α'₂ W₁ W₂ W₃] :
    LF ≅ LF' :=
  leftDerived₃NatIso LF LF' α α'₂ W₁ W₂ W₃ (Iso.refl F)

end

end Functor

end CategoryTheory
end
end

/-! ### WeilConjectures.FromJoel.CategoryTheory.Functor.Derived.LeftDerivedFour -/
section
section

namespace CategoryTheory

namespace Functor

variable {C₁ C₂ C₃ C₄ D₁ D₂ D₃ D₄ H : Type*}
  [Category C₁] [Category C₂] [Category C₃] [Category C₄]
  [Category D₁] [Category D₂] [Category D₃] [Category D₄] [Category H]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
--@[simps!]
def whiskeringLeft₄Equiv {F : D₁ ⥤ D₂ ⥤ D₃ ⥤ D₄ ⥤ H} {G : C₁ ⥤ C₂ ⥤ C₃ ⥤ C₄ ⥤ H}
    {L₁ : C₁ ⥤ D₁} {L₂ : C₂ ⥤ D₂} {L₃ : C₃ ⥤ D₃} {L₄ : C₄ ⥤ D₄} :
    ((((((whiskeringLeft₄ H).obj L₁).obj L₂).obj L₃).obj L₄).obj F ⟶ G) ≃
      (L₁.prod (L₂.prod (L₃.prod L₄)) ⋙ uncurry₄.obj F ⟶ uncurry₄.obj G) where
  toFun α :=
    { app := fun ⟨X₁, X₂, X₃, X₄⟩ ↦ (((α.app X₁).app X₂).app X₃).app X₄
      naturality := by
        rintro ⟨X₁, X₂, X₃, X₄⟩ ⟨Y₁, Y₂, Y₃, Y₄⟩ ⟨f₁, f₂, f₃, f₄⟩
        have h₁ := congr_app (congr_app (congr_app (α.naturality f₁) X₂) X₃) X₄
        have h₂ := congr_app (congr_app ((α.app Y₁).naturality f₂) X₃) X₄
        have h₃ := congr_app (((α.app Y₁).app Y₂).naturality f₃) X₄
        have h₄ := (((α.app Y₁).app Y₂).app Y₃).naturality f₄
        dsimp [uncurry₄, currying₄, Prod.mkHom] at h₁ h₂ h₃ h₄ ⊢
        simp only [Category.assoc]
        rw [← reassoc_of% h₁, ← reassoc_of% h₂, ← reassoc_of% h₃, h₄] }
  invFun β :=
    { app X₁ :=
      { app X₂ :=
        { app X₃ :=
          { app X₄ := β.app (X₁, X₂, X₃, X₄)
            naturality _ _ f₄ := by
              simpa using β.naturality ((𝟙 X₁, 𝟙 X₂, 𝟙 X₃, f₄) : (_, _, _, _) ⟶ (_, _, _, _)) }
          naturality _ _ f₃ := by
            ext X₄
            simpa using β.naturality ((𝟙 X₁, 𝟙 X₂, f₃, 𝟙 X₄) : (_, _, _, _) ⟶ (_, _, _, _)) }
        naturality _ _ f₂ := by
          ext X₃ X₄
          simpa using β.naturality ((𝟙 X₁, f₂, 𝟙 X₃, 𝟙 X₄) : (_, _, _, _) ⟶ (_, _, _, _)) }
      naturality _ _ f₁ := by
        ext X₂ X₃ X₄
        simpa using β.naturality ((f₁, 𝟙 X₂, 𝟙 X₃, 𝟙 X₄) : (_, _, _, _) ⟶ (_, _, _, _)) }
  left_inv _ := rfl
  right_inv _ := rfl

variable (LF LF' LF'' : D₁ ⥤ D₂ ⥤ D₃ ⥤ D₄ ⥤ H) (F F' F'' : C₁ ⥤ C₂ ⥤ C₃ ⥤ C₄ ⥤ H)
  {L₁ : C₁ ⥤ D₁} {L₂ : C₂ ⥤ D₂} {L₃ : C₃ ⥤ D₃} {L₄ : C₄ ⥤ D₄}
  (α : (((((whiskeringLeft₄ H).obj L₁).obj L₂).obj L₃).obj L₄).obj LF ⟶ F)
  (α' : (((((whiskeringLeft₄ H).obj L₁).obj L₂).obj L₃).obj L₄).obj LF' ⟶ F')
  (α'₂ : (((((whiskeringLeft₄ H).obj L₁).obj L₂).obj L₃).obj L₄).obj LF' ⟶ F)
  (α'' : (((((whiskeringLeft₄ H).obj L₁).obj L₂).obj L₃).obj L₄).obj LF'' ⟶ F'')
  (W₁ : MorphismProperty C₁) (W₂ : MorphismProperty C₂) (W₃ : MorphismProperty C₃)
  (W₄ : MorphismProperty C₄) [L₁.IsLocalization W₁] [L₂.IsLocalization W₂]
  [L₃.IsLocalization W₃] [L₄.IsLocalization W₄]

@[reducible]
def HasLeftDerivedFunctor₄ :=
  (uncurry₄.obj F).HasLeftDerivedFunctor (W₁.prod (W₂.prod (W₃.prod W₄)))

variable [W₁.ContainsIdentities] [W₂.ContainsIdentities] [W₃.ContainsIdentities]
  [W₄.ContainsIdentities]

variable {F F'}

@[reducible]
def IsLeftDerivedFunctor₄ : Prop :=
  (uncurry₄.obj LF).IsLeftDerivedFunctor (whiskeringLeft₄Equiv α) (W₁.prod (W₂.prod (W₃.prod W₄)))

section

variable (F L₁ L₂ L₃ L₄) [HasLeftDerivedFunctor₄ F W₁ W₂ W₃ W₄]

end

section

variable [LF.IsLeftDerivedFunctor₄ α W₁ W₂ W₃ W₄]
  [LF'.IsLeftDerivedFunctor₄ α' W₁ W₂ W₃ W₄]
  [LF''.IsLeftDerivedFunctor₄ α'' W₁ W₂ W₃ W₄]
  (G : D₁ ⥤ D₂ ⥤ D₃ ⥤ D₄ ⥤ H)
  (β : (((((whiskeringLeft₄ H).obj L₁).obj L₂).obj L₃).obj L₄).obj G ⟶ F)

noncomputable def leftDerived₄Lift : G ⟶ LF :=
  fullyFaithfulUncurry₄.preimage
    (leftDerivedLift (LF := uncurry₄.obj LF)
      (whiskeringLeft₄Equiv α) (W₁.prod (W₂.prod (W₃.prod W₄))) (uncurry₄.obj G)
      (whiskeringLeft₄Equiv β))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
lemma leftDerived₄_fac_app_app (X₁ : C₁) (X₂ : C₂) (X₃ : C₃) (X₄ : C₄) :
    ((((leftDerived₄Lift LF α W₁ W₂ W₃ W₄ G β).app (L₁.obj X₁)).app (L₂.obj X₂)).app
      (L₃.obj X₃)).app (L₄.obj X₄) ≫
      (((α.app X₁).app X₂).app X₃).app X₄ = (((β.app X₁).app X₂).app X₃).app X₄ := by
  simp only [leftDerived₄Lift, fullyFaithfulUncurry₄, Equivalence.fullyFaithfulFunctor, comp_obj,
    NatTrans.comp_app, currying₄_unitIso_hom_app_app_app_app_app, id_obj,
    curry₄_map_app_app_app_app, currying₄_unitIso_inv_app_app_app_app_app, Category.comp_id,
    Category.id_comp]
  exact (leftDerived_fac_app (LF := uncurry₄.obj LF)
    (whiskeringLeft₄Equiv α) (W₁.prod (W₂.prod (W₃.prod W₄))) (uncurry₄.obj G)
    (whiskeringLeft₄Equiv β)) (X₁, X₂, X₃, X₄)

set_option backward.defeqAttrib.useBackward true in
@[reassoc (attr := simp)]
lemma leftDerived₄_fac :
    (((((whiskeringLeft₄ H).obj L₁).obj L₂).obj L₃).obj L₄).map
      (leftDerived₄Lift LF α W₁ W₂ W₃ W₄ G β) ≫ α = β := by
  cat_disch

include W₁ W₂ W₃ W₄ in
lemma leftDerived₄_ext (G : D₁ ⥤ D₂ ⥤ D₃ ⥤ D₄ ⥤ H) (γ₁ γ₂ : G ⟶ LF)
    (hγ : (((((whiskeringLeft₄ H).obj L₁).obj L₂).obj L₃).obj L₄).map γ₁ ≫ α =
      (((((whiskeringLeft₄ H).obj L₁).obj L₂).obj L₃).obj L₄).map γ₂ ≫ α) : γ₁ = γ₂ := by
  apply uncurry₄.map_injective
  apply leftDerived_ext (α := (whiskeringLeft₄Equiv α)) (W := W₁.prod (W₂.prod (W₃.prod W₄)))
  ext ⟨X₁, X₂, X₃, X₄⟩
  exact congr_app (congr_app (congr_app (congr_app hγ X₁) X₂) X₃) X₄

end

end Functor

end CategoryTheory
end
end

/-! ### WeilConjectures.FromJoel.CategoryTheory.Functor.Derived.LeftDerivedBifunctorComp -/
section
section

namespace CategoryTheory

open _root_.CategoryTheory.Functor

variable {C₁ C₂ C₃ C₁₂ C₂₃ C D₁ D₂ D₃ D₁₂ D₂₃ D : Type*}
  [Category C₁] [Category C₂] [Category C₃] [Category C₁₂] [Category C₂₃] [Category C]
  [Category D₁] [Category D₂] [Category D₃] [Category D₁₂] [Category D₂₃] [Category D]
  {LF₁₂ : D₁ ⥤ D₂ ⥤ D₁₂} {LG : D₁₂ ⥤ D₃ ⥤ D} {F₁₂ : C₁ ⥤ C₂ ⥤ C₁₂} {G : C₁₂ ⥤ C₃ ⥤ C}
  {LF : D₁ ⥤ D₂₃ ⥤ D} {LG₂₃ : D₂ ⥤ D₃ ⥤ D₂₃} {F : C₁ ⥤ C₂₃ ⥤ C} {G₂₃ : C₂ ⥤ C₃ ⥤ C₂₃}
  {L₁ : C₁ ⥤ D₁} {L₂ : C₂ ⥤ D₂} {L₃ : C₃ ⥤ D₃} {L₁₂ : C₁₂ ⥤ D₁₂} {L₂₃ : C₂₃ ⥤ D₂₃} {L : C ⥤ D}
  (α₁₂ : (((whiskeringLeft₂ D₁₂).obj L₁).obj L₂).obj LF₁₂ ⟶ F₁₂ ⋙ (whiskeringRight _ _ _).obj L₁₂)
  (β₁₂ : (((whiskeringLeft₂ D).obj L₁₂).obj L₃).obj LG ⟶ G ⋙ (whiskeringRight _ _ _).obj L)
  (α₂₃ : (((whiskeringLeft₂ D₂₃).obj L₂).obj L₃).obj LG₂₃ ⟶ G₂₃ ⋙ (whiskeringRight _ _ _).obj L₂₃)
  (β₂₃ : (((whiskeringLeft₂ D).obj L₁).obj L₂₃).obj LF ⟶ F ⋙ (whiskeringRight _ _ _).obj L)

set_option backward.defeqAttrib.useBackward true in
@[simps]
def bifunctorComp₁₂Counit :
    (((((whiskeringLeft₃ _).obj L₁).obj L₂)).obj L₃).obj (bifunctorComp₁₂ LF₁₂ LG) ⟶
      (Functor.postcompose₃.obj L).obj (bifunctorComp₁₂ F₁₂ G) where
  app X₁ :=
    { app X₂ :=
      { app X₃ := (LG.map ((α₁₂.app X₁).app X₂)).app (L₃.obj X₃) ≫
          (β₁₂.app ((F₁₂.obj X₁).obj X₂)).app X₃
        naturality {X₃ Y₃} f₃ := by
          have := (β₁₂.app ((F₁₂.obj X₁).obj X₂)).naturality f₃
          dsimp at this ⊢
          simp only [NatTrans.naturality_assoc, Category.assoc, this] }
      naturality {X₂ Y₂} f₂ := by
        ext X₃
        have h₁ := congr_app (β₁₂.naturality ((F₁₂.obj X₁).map f₂)) X₃
        have h₂ := ((α₁₂.app X₁).naturality f₂)
        dsimp at h₁ h₂ ⊢
        rw [Category.assoc, ← h₁, ← NatTrans.comp_app_assoc, ← Functor.map_comp, h₂,
          Functor.map_comp, NatTrans.comp_app_assoc] }
  naturality {X₁ Y₁} f₁ := by
    ext X₂ X₃
    have h₁ := congr_app (β₁₂.naturality ((F₁₂.map f₁).app X₂)) X₃
    have h₂ := congr_app (α₁₂.naturality f₁) X₂
    dsimp at h₁ h₂ ⊢
    rw [Category.assoc, ← h₁, ← NatTrans.comp_app_assoc, ← Functor.map_comp, h₂,
      Functor.map_comp, NatTrans.comp_app_assoc]

set_option backward.defeqAttrib.useBackward true in
@[simps]
def bifunctorComp₂₃Counit :
    (((((whiskeringLeft₃ _).obj L₁).obj L₂)).obj L₃).obj (bifunctorComp₂₃ LF LG₂₃) ⟶
      (Functor.postcompose₃.obj L).obj (bifunctorComp₂₃ F G₂₃) where
  app X₁ :=
    { app X₂ :=
      { app X₃ := (LF.obj (L₁.obj X₁)).map ((α₂₃.app X₂).app X₃) ≫
          (β₂₃.app X₁).app ((G₂₃.obj X₂).obj X₃)
        naturality {X₃ Y₃} f₃ := by
          have h₁ := (β₂₃.app X₁).naturality (((G₂₃.obj X₂).map f₃))
          have h₂ := (α₂₃.app X₂).naturality f₃
          dsimp at h₁ h₂ ⊢
          rw [Category.assoc, ← h₁, ← Functor.map_comp_assoc, h₂, Functor.map_comp_assoc] }
      naturality {X₂ Y₂} f₂ := by
        ext X₃
        have h₁ := (β₂₃.app X₁).naturality ((G₂₃.map f₂).app X₃)
        have h₂ := congr_app (α₂₃.naturality f₂) X₃
        dsimp at h₁ h₂ ⊢
        rw [Category.assoc, ← h₁, ← Functor.map_comp_assoc, h₂, Functor.map_comp_assoc] }
  naturality {X₁ Y₁} f₁ := by
    ext X₂ X₃
    have h₁ := congr_app (β₂₃.naturality f₁) ((G₂₃.obj X₂).obj X₃)
    dsimp at h₁ ⊢
    rw [Category.assoc, ← h₁, NatTrans.naturality_assoc]

end CategoryTheory
end
end

/-! ### WeilConjectures.FromJoel.CategoryTheory.Functor.Derived.LeftDerivedTrifunctorComp -/
section
section

namespace CategoryTheory

open _root_.CategoryTheory.Functor

variable {C₁ C₂ C₃ C₄ C₂₃₄ C D₁ D₂ D₃ D₄ D₂₃₄ D : Type*}
  [Category C₁] [Category C₂] [Category C₃] [Category C₄] [Category C₂₃₄] [Category C]
  [Category D₁] [Category D₂] [Category D₃] [Category D₄] [Category D₂₃₄] [Category D]
  {LF : D₁ ⥤ D₂₃₄ ⥤ D} {LG₂₃₄ : D₂ ⥤ D₃ ⥤ D₄ ⥤ D₂₃₄}
  {F : C₁ ⥤ C₂₃₄ ⥤ C} {G₂₃₄ : C₂ ⥤ C₃ ⥤ C₄ ⥤ C₂₃₄}
  {L₁ : C₁ ⥤ D₁} {L₂ : C₂ ⥤ D₂} {L₃ : C₃ ⥤ D₃} {L₄ : C₄ ⥤ D₄} {L₂₃₄ : C₂₃₄ ⥤ D₂₃₄} {L : C ⥤ D}
  (α : ((((whiskeringLeft₃ D₂₃₄).obj L₂).obj L₃).obj L₄).obj LG₂₃₄ ⟶ G₂₃₄ ⋙
    Functor.postcompose₂.obj L₂₃₄)
  (β : (((whiskeringLeft₂ D).obj L₁).obj L₂₃₄).obj LF ⟶ F ⋙ (whiskeringRight _ _ _).obj L)

set_option backward.defeqAttrib.useBackward true in
@[simps]
def trifunctorComp₂₃₄Counit :
    (((((whiskeringLeft₄ D).obj L₁).obj L₂).obj L₃).obj L₄).obj (trifunctorComp₂₃₄ LF LG₂₃₄) ⟶
      (Functor.postcompose₄.obj L).obj (trifunctorComp₂₃₄ F G₂₃₄) where
  app X₁ :=
    { app X₂ :=
      { app X₃ :=
        { app X₄ := (LF.obj (L₁.obj X₁)).map (((α.app X₂).app X₃).app X₄) ≫
            (β.app X₁).app (((G₂₃₄.obj X₂).obj X₃).obj X₄)
          naturality X₄ Y₄ f₄ := by
            have hα := ((α.app X₂).app X₃).naturality f₄
            have hβ := (β.app X₁).naturality (((G₂₃₄.obj X₂).obj X₃).map f₄)
            dsimp at hα hβ ⊢
            rw [Category.assoc, ← Functor.map_comp_assoc, hα, Functor.map_comp_assoc, hβ] }
        naturality X₃ Y₃ f₃ := by
          ext X₄
          have hα := congr_app ((α.app X₂).naturality f₃) X₄
          have hβ := (β.app X₁).naturality (((G₂₃₄.obj X₂).map f₃).app X₄)
          dsimp at hα hβ ⊢
          rw [Category.assoc, ← Functor.map_comp_assoc, hα, Functor.map_comp_assoc, hβ] }
      naturality X₂ Y₂ f₂ := by
        ext X₃ X₄
        have hα := congr_app (congr_app (α.naturality f₂) X₃) X₄
        have hβ := (β.app X₁).naturality (((G₂₃₄.map f₂).app X₃).app X₄)
        dsimp at hα hβ ⊢
        rw [Category.assoc, ← Functor.map_comp_assoc, hα, Functor.map_comp_assoc, hβ] }
  naturality X₁ Y₁ f₁ := by
    ext X₂ X₃ X₄
    have hβ := congr_app (β.naturality f₁) (((G₂₃₄.obj X₂).obj X₃).obj X₄)
    dsimp at hβ ⊢
    rw [Category.assoc, ← NatTrans.naturality_assoc, hβ]

end CategoryTheory
end
end

/-! ### WeilConjectures.FromJoel.CategoryTheory.Monoidal.Functor -/
section
section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

open Category _root_.CategoryTheory.Functor MonoidalCategory

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

namespace Functor

namespace LaxMonoidal

section

variable (F : C ⥤ D) [F.LaxMonoidal]

set_option backward.defeqAttrib.useBackward true in
@[simps!]
noncomputable def μNatTrans :
    (((whiskeringLeft₂ D).obj F).obj F).obj (curriedTensor D) ⟶
      (Functor.postcompose₂.obj F).obj (curriedTensor C) where
  app X₁ := { app X₂ := μ F X₁ X₂ }

end

@[implicit_reducible]
def ofIso {F G : C ⥤ D} [F.LaxMonoidal] (e : F ≅ G) : G.LaxMonoidal where
  ε := ε F ≫ e.hom.app _
  μ X Y := (e.inv.app X ⊗ₘ e.inv.app Y) ≫ μ F X Y ≫ e.hom.app _
  μ_natural_left {X₁ Y₁} f₁ X₂ := by
    rw [Category.assoc, Category.assoc, ← e.hom.naturality,
      ← μ_natural_left_assoc, tensorHom_def_assoc,
      ← comp_whiskerRight_assoc, e.inv.naturality,
      tensorHom_def'_assoc, ← comp_whiskerRight_assoc, whisker_exchange_assoc]
  μ_natural_right X₂ {Y₂ X₁} f₂ := by
    rw [Category.assoc, Category.assoc, ← e.hom.naturality,
      ← μ_natural_right_assoc, tensorHom_def'_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, e.inv.naturality,
      tensorHom_def_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      whisker_exchange_assoc]
  associativity X₁ X₂ X₃ := by
    have := associativity F X₁ X₂ X₃
    rw [assoc, assoc, comp_whiskerRight_assoc, comp_whiskerRight_assoc,
      MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.whiskerLeft_comp_assoc,
      tensorHom_def'_assoc, ← whisker_exchange_assoc, ← whisker_exchange_assoc,
      ← whisker_exchange_assoc, ← comp_whiskerRight_assoc (e.hom.app _),
      Iso.hom_inv_id_app, id_whiskerRight, id_comp, ← e.hom.naturality,
      associativity_assoc, tensor_whiskerLeft_assoc,
      tensorHom_def' (e.inv.app X₂),
      MonoidalCategory.whiskerLeft_comp_assoc,
      tensorHom_def, comp_whiskerRight_assoc, whisker_assoc,
      assoc, assoc, Iso.inv_hom_id_assoc,
      associator_naturality_left_assoc, Iso.inv_hom_id_assoc,
      ← whisker_exchange_assoc, ← whisker_exchange_assoc,
      tensorHom_def'_assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc _ (e.hom.app _),
      Iso.hom_inv_id_app, MonoidalCategory.whiskerLeft_id, id_comp]
  left_unitality X := by
    rw [assoc, assoc, tensorHom_def_assoc,
      ← comp_whiskerRight_assoc, assoc, e.hom_inv_id_app, comp_id,
      ← whisker_exchange_assoc, id_whiskerLeft_assoc, left_unitality_inv_assoc,
      NatTrans.naturality_assoc, Iso.inv_hom_id_app_assoc, Iso.map_inv_hom_id, comp_id]
  right_unitality X := by
    rw [assoc, assoc, tensorHom_def'_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      assoc, Iso.hom_inv_id_app, comp_id, whisker_exchange_assoc,
      MonoidalCategory.whiskerRight_id_assoc, right_unitality_inv_assoc,
      NatTrans.naturality_assoc, Iso.inv_hom_id_app_assoc,
      Iso.map_inv_hom_id, comp_id]

end LaxMonoidal

end Functor

end CategoryTheory
end
end

/-! ### WeilConjectures.FromJoel.CategoryTheory.Monoidal.Derived -/
section
section

namespace CategoryTheory

open MonoidalCategory _root_.CategoryTheory.Functor

variable {C D : Type*} [Category C] [Category D] [MonoidalCategory C]
    (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W]
    [W.ContainsIdentities]

@[nolint unusedArguments]
def DerivedMonoidal (_ : C ⥤ D) (_ : MorphismProperty C) := D

instance : Category (DerivedMonoidal L W) := inferInstanceAs (Category D)

def toDerivedMonoidal : C ⥤ DerivedMonoidal L W := L

instance : (toDerivedMonoidal L W).IsLocalization W := by assumption

local notation "L'" => toDerivedMonoidal L W

section

variable [(curriedTensor C ⋙ (whiskeringRight C C
  (DerivedMonoidal L W)).obj (toDerivedMonoidal L W)).HasLeftDerivedFunctor₂ W W]

namespace DerivedMonoidal

noncomputable def bifunctor :
    DerivedMonoidal L W ⥤ DerivedMonoidal L W ⥤ DerivedMonoidal L W :=
  (curriedTensor C ⋙ (whiskeringRight _ _ _).obj (L')).leftDerived₂ (L') (L') W W

noncomputable def counit :
    (((whiskeringLeft₂ D).obj (L')).obj (L')).obj (bifunctor L W) ⟶
    curriedTensor C ⋙ (whiskeringRight _ _ _).obj (L') :=
  (curriedTensor C ⋙ (whiskeringRight _ _ _).obj (L')).leftDerivedCounit₂ L L W W

@[simps!]
noncomputable def trifunctor₁₂ : DerivedMonoidal L W ⥤ DerivedMonoidal L W ⥤
    DerivedMonoidal L W ⥤ DerivedMonoidal L W :=
  bifunctorComp₁₂ (bifunctor L W) (bifunctor L W)

@[simps!]
noncomputable def trifunctor₂₃ : DerivedMonoidal L W ⥤ DerivedMonoidal L W ⥤
    DerivedMonoidal L W ⥤ DerivedMonoidal L W :=
  bifunctorComp₂₃ (bifunctor L W) (bifunctor L W)

noncomputable def counit₁₂ :
  ((((whiskeringLeft₃ D).obj (L')).obj (L')).obj (L')).obj (trifunctor₁₂ L W) ⟶
    (Functor.postcompose₃.obj (L')).obj (bifunctorComp₁₂ (curriedTensor C) (curriedTensor C)) :=
  bifunctorComp₁₂Counit (counit L W) (counit L W)

@[simp]
lemma counit₁₂_app (X₁ X₂ X₃ : C) :
    (((counit₁₂ L W).app X₁).app X₂).app X₃ =
      ((bifunctor L W).map (((counit L W).app X₁).app X₂)).app ((L').obj X₃) ≫
        ((counit L W).app (X₁ ⊗ X₂)).app X₃ := by
  rfl

noncomputable def counit₂₃ :
  ((((whiskeringLeft₃ D).obj (L')).obj (L')).obj (L')).obj (trifunctor₂₃ L W) ⟶
    (Functor.postcompose₃.obj (L')).obj (bifunctorComp₂₃ (curriedTensor C) (curriedTensor C)) :=
  bifunctorComp₂₃Counit (counit L W) (counit L W)

@[simp]
lemma counit₂₃_app (X₁ X₂ X₃ : C) :
    (((counit₂₃ L W).app X₁).app X₂).app X₃ =
      ((bifunctor L W).obj ((L').obj X₁)).map (((counit L W).app X₂).app X₃) ≫
        ((counit L W).app X₁).app (X₂ ⊗ X₃) := by
  rfl

noncomputable def tensorUnitLeftCounit :
    L' ⋙ (bifunctor L W).obj ((L').obj (𝟙_ C)) ⟶ tensorLeft (𝟙_ C) ⋙ L' :=
  Functor.bifunctorCounit₁ (counit L W) (𝟙_ C)

@[simp]
lemma tensorUnitLeftCounit_app (X : C) :
    (tensorUnitLeftCounit L W).app X = ((counit L W).app (𝟙_ C)).app X := rfl

noncomputable def tensorUnitRightCounit :
    L' ⋙ (bifunctor L W).flip.obj ((L').obj (𝟙_ C)) ⟶ tensorRight (𝟙_ C) ⋙ L' :=
  Functor.bifunctorCounit₂ (counit L W) (𝟙_ C)

@[simp]
lemma tensorUnitRightCounit_app (X : C) :
    (tensorUnitRightCounit L W).app X = ((counit L W).app X).app (𝟙_ C) := rfl

instance : (bifunctor L W).IsLeftDerivedFunctor₂ (counit L W) W W :=
  inferInstanceAs (Functor.IsLeftDerivedFunctor₂ _ (Functor.leftDerivedCounit₂ _ _ _ _ _) _ _)

noncomputable def quadrifunctorRight : DerivedMonoidal L W ⥤ DerivedMonoidal L W ⥤
    DerivedMonoidal L W ⥤ DerivedMonoidal L W ⥤ DerivedMonoidal L W :=
  trifunctorComp₂₃₄ (bifunctor L W) (trifunctor₂₃ L W)

noncomputable def quadrifunctorRightCounit :
    (((((whiskeringLeft₄ D).obj (L')).obj (L')).obj (L')).obj (L')).obj
      (quadrifunctorRight L W) ⟶
        (Functor.postcompose₄.obj (L')).obj
          (trifunctorComp₂₃₄ (curriedTensor C)
          (bifunctorComp₂₃ (curriedTensor C) (curriedTensor C))) :=
  trifunctorComp₂₃₄Counit (counit₂₃ L W) (counit L W)

@[simp]
lemma quadrifunctorRightCounit_app_app_app_app (X₁ X₂ X₃ X₄ : C) :
    ((((quadrifunctorRightCounit L W).app X₁).app X₂).app X₃).app X₄ =
  ((bifunctor L W).obj ((L').obj X₁)).map
      (((bifunctor L W).obj ((L').obj X₂)).map (((counit L W).app X₃).app X₄) ≫
        ((counit L W).app X₂).app (X₃ ⊗ X₄)) ≫ ((counit L W).app X₁).app (X₂ ⊗ X₃ ⊗ X₄) :=
  rfl

end DerivedMonoidal

end

open DerivedMonoidal in
class Functor.HasDerivedMonoidalCategory : Prop where
  curriedTensor_hasLeftDerivedFunctor₂ :
    (curriedTensor C ⋙ (whiskeringRight _ _ _).obj (L')).HasLeftDerivedFunctor₂ W W
  trifunctor₁₂_isLeftDerivedFunctor₃ :
    (trifunctor₁₂ L W).IsLeftDerivedFunctor₃ (counit₁₂ L W) W W W
  trifunctor₂₃_isLeftDerivedFunctor₃ :
    (trifunctor₂₃ L W).IsLeftDerivedFunctor₃ (counit₂₃ L W) W W W
  bifunctorObjUnit_isLeftDerivedFunctor :
    ((bifunctor L W).obj ((L').obj (𝟙_ C))).IsLeftDerivedFunctor (tensorUnitLeftCounit L W) W
  bifunctorFlipObjUnit_isLeftDerivedFunctor :
    ((bifunctor L W).flip.obj ((L').obj (𝟙_ C))).IsLeftDerivedFunctor (tensorUnitRightCounit L W) W
  quadrifunctorRight_isLeftDerivedFunctor₄ :
    (quadrifunctorRight L W).IsLeftDerivedFunctor₄ (quadrifunctorRightCounit L W) W W W W

namespace Functor.HasDerivedMonoidalCategory

attribute [instance] curriedTensor_hasLeftDerivedFunctor₂
  trifunctor₁₂_isLeftDerivedFunctor₃ trifunctor₂₃_isLeftDerivedFunctor₃
  bifunctorObjUnit_isLeftDerivedFunctor bifunctorFlipObjUnit_isLeftDerivedFunctor
  quadrifunctorRight_isLeftDerivedFunctor₄

end Functor.HasDerivedMonoidalCategory

namespace DerivedMonoidal

variable [L.HasDerivedMonoidalCategory W]

noncomputable def associator :
    trifunctor₁₂ L W ≅ trifunctor₂₃ L W :=
  Functor.leftDerived₃NatIso _ _ (counit₁₂ L W) (counit₂₃ L W) W W W
    ((Functor.postcompose₃.obj L).mapIso (curriedAssociatorNatIso C))

@[reassoc (attr := simp)]
lemma associator_hom_fac_app_app_app (X₁ X₂ X₃ : C) :
    (((associator L W).hom.app ((L').obj X₁)).app ((L').obj X₂)).app ((L').obj X₃) ≫
      ((bifunctor L W).obj ((L').obj X₁)).map (((counit L W).app X₂).app X₃) ≫
        ((counit L W).app X₁).app (X₂ ⊗ X₃) =
      ((bifunctor L W).map (((counit L W).app X₁).app X₂)).app ((L').obj X₃) ≫
        ((counit L W).app (X₁ ⊗ X₂)).app X₃ ≫ (L').map (α_ X₁ X₂ X₃).hom := by
  conv_rhs => rw [← Category.assoc]
  apply Functor.leftDerived₃NatTrans_fac_app_app_app

noncomputable def leftUnitor : (bifunctor L W).obj ((L').obj (𝟙_ C)) ≅ 𝟭 _ :=
  Functor.leftDerivedNatIso _ _ (tensorUnitLeftCounit L W) (L').rightUnitor.hom W
    (isoWhiskerRight (leftUnitorNatIso C) (L') ≪≫ (L').leftUnitor)

set_option backward.defeqAttrib.useBackward true in
@[reassoc]
lemma leftUnitor_hom_app (X : C) :
    (leftUnitor L W).hom.app ((L').obj X) =
      ((counit L W).app (𝟙_ C)).app X ≫ (L').map (λ_ X).hom := by
  have := Functor.leftDerivedNatTrans_app _ _
      (tensorUnitLeftCounit L W) (L').rightUnitor.hom W
      (whiskerRight (leftUnitorNatIso C).hom (L') ≫ (L').leftUnitor.hom) X
  dsimp at this
  simp only [Category.comp_id] at this
  exact this

noncomputable def rightUnitor : (bifunctor L W).flip.obj ((L').obj (𝟙_ C)) ≅ 𝟭 _ :=
  Functor.leftDerivedNatIso _ _ (tensorUnitRightCounit L W) (L').rightUnitor.hom W
    (isoWhiskerRight (rightUnitorNatIso C) (L') ≪≫ (L').leftUnitor)

set_option backward.defeqAttrib.useBackward true in
lemma rightUnitor_hom_app (X : C) :
    (rightUnitor L W).hom.app ((L').obj X) =
      ((counit L W).app X).app (𝟙_ C) ≫ (L').map (ρ_ X).hom := by
  have := Functor.leftDerivedNatTrans_app
    ((bifunctor L W).flip.obj ((L').obj (𝟙_ C))) (𝟭 _)
    (tensorUnitRightCounit L W) (L').rightUnitor.hom W
      (whiskerRight (rightUnitorNatIso C).hom (L') ≫ (L').leftUnitor.hom) X
  dsimp at this
  simp only [Category.comp_id] at this
  exact this

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma triangle :
    NatTrans.Triangle (associator L W).hom ((L').obj (𝟙_ C))
      (leftUnitor L W) (rightUnitor L W) where
  triangle := by
    rw [← cancel_mono (Functor.leftUnitor (bifunctor L W)).hom]
    apply (bifunctor L W).leftDerived₂_ext (counit L W) W W
    ext X₁ X₃
    have h₁ := ((counit L W).app X₁).naturality (λ_ X₃).hom
    have h₂ := congr_app ((counit L W).naturality (ρ_ X₁).hom) X₃
    dsimp at h₁ h₂ ⊢
    rw [Category.comp_id, Category.comp_id, Category.assoc,
      rightUnitor_hom_app, leftUnitor_hom_app, Functor.map_comp_assoc,
      Functor.map_comp, NatTrans.comp_app_assoc, h₁,
      associator_hom_fac_app_app_app_assoc,
      ← (L').map_comp,
      MonoidalCategory.triangle, h₂]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma pentagon :
    NatTrans.Pentagon (associator L W).hom where
  natTrans₁₂_comp_natTrans₂₃_comp_natTrans₃₄ := by
    apply (quadrifunctorRight L W).leftDerived₄_ext (quadrifunctorRightCounit L W) W W W W
    ext X₁ X₂ X₃ X₄
    have h₁ := ((counit L W).app X₁).naturality (α_ X₂ X₃ X₄).hom
    have h₂ := congr_app (((associator L W).hom.app ((L').obj X₁)).naturality
      (((counit L W).app X₂).app X₃)) ((L').obj X₄)
    have h₃ := associator_hom_fac_app_app_app L W X₁ (X₂ ⊗ X₃) X₄
    have h₄ := congr_app ((counit L W).naturality (α_ X₁ X₂ X₃).hom) X₄
    have h₅ := (((associator L W).hom.app ((L').obj X₁)).app ((L').obj X₂)).naturality
      (((counit L W).app X₃).app X₄)
    have h₆ := ((bifunctor L W).map (((counit L W).app X₁).app X₂)).naturality
      (((counit L W).app X₃).app X₄)
    have h₇ := congr_app (congr_app ((associator L W).hom.naturality
      (((counit L W).app X₁).app X₂)) ((L').obj X₃)) ((L').obj X₄)
    dsimp at h₁ h₂ h₃ h₄ h₅ h₆ h₇ ⊢
    conv_lhs =>
      rw [Category.assoc, Category.assoc,
        ← Functor.map_comp_assoc, associator_hom_fac_app_app_app,
        Functor.map_comp_assoc, Functor.map_comp_assoc, h₁, ← reassoc_of% h₂,
        reassoc_of% h₃, ← NatTrans.comp_app_assoc,
        ← NatTrans.comp_app_assoc, Category.assoc, ← Functor.map_comp,
        ← Functor.map_comp, associator_hom_fac_app_app_app, Functor.map_comp,
        NatTrans.comp_app_assoc, Functor.map_comp, NatTrans.comp_app_assoc,
        reassoc_of% h₄, ← Functor.map_comp, ← Functor.map_comp, MonoidalCategory.pentagon,
        Functor.map_comp]
    conv_rhs =>
      rw [Category.assoc, Functor.map_comp_assoc,
        ← reassoc_of% h₅, associator_hom_fac_app_app_app, reassoc_of% h₆, ← reassoc_of% h₇,
        associator_hom_fac_app_app_app_assoc]

noncomputable instance : MonoidalCategory (DerivedMonoidal L W) :=
  .ofBifunctor _ _ _ _ _ (pentagon L W) (triangle L W)

lemma tensorObj_eq (X₁ X₂ : DerivedMonoidal L W) :
    X₁ ⊗ X₂ = ((bifunctor L W).obj X₁).obj X₂ :=
  rfl

lemma whiskerLeft_eq (X₁ : DerivedMonoidal L W) {X₂ Y₂ : DerivedMonoidal L W} (f₂ : X₂ ⟶ Y₂) :
    X₁ ◁ f₂ = ((bifunctor L W).obj X₁).map f₂ := rfl

lemma whiskerRight_eq {X₁ Y₁ : DerivedMonoidal L W} (f₁ : X₁ ⟶ Y₁) (X₂ : DerivedMonoidal L W) :
    f₁ ▷ X₂ = ((bifunctor L W).map f₁).app X₂ := rfl

lemma associator_eq (X₁ X₂ X₃ : DerivedMonoidal L W) :
    α_ X₁ X₂ X₃ = (((associator L W).app X₁).app X₂).app X₃ :=
  rfl

lemma leftUnitor_eq (X : DerivedMonoidal L W) :
    λ_ X = (leftUnitor L W).app X := rfl

lemma rightUnitor_eq (X : DerivedMonoidal L W) :
    ρ_ X = (rightUnitor L W).app X := rfl

attribute [local simp] tensorObj_eq whiskerLeft_eq whiskerRight_eq associator_eq
  leftUnitor_eq rightUnitor_eq leftUnitor_hom_app rightUnitor_hom_app

set_option backward.isDefEq.respectTransparency false in
noncomputable instance : (toDerivedMonoidal L W).LaxMonoidal where
  ε := 𝟙 _
  μ X₁ X₂ := ((counit L W).app X₁).app X₂
  μ_natural_right X₁ f₂ := ((counit L W).app X₁).naturality f₂
  μ_natural_left f₁ X₂ := congr_app ((counit L W).naturality f₁) X₂

end DerivedMonoidal

end CategoryTheory
end
end

/-! ### WeilConjectures.FromJoel.Algebra.Homology.DerivedCategory.Monoidal -/
section
section

open CategoryTheory MonoidalCategory Limits

universe w v u

variable (C : Type u) [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ (X₁ X₂ : GradedObject ℤ C), X₁.HasTensor X₂]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]

namespace DerivedCategory

variable [Qh.HasDerivedMonoidalCategory (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))]

noncomputable instance : MonoidalCategory (DerivedCategory C) :=
  inferInstanceAs (MonoidalCategory (DerivedMonoidal Qh
    (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))))

noncomputable instance : (Qh (C := C)).LaxMonoidal :=
  inferInstanceAs (toDerivedMonoidal Qh
    (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))).LaxMonoidal

noncomputable instance : (Q (C := C)).LaxMonoidal :=
  Functor.LaxMonoidal.ofIso (quotientCompQhIso C)

end DerivedCategory
end
end

/-! ### WeilConjectures.FromJoel.CategoryTheory.Limits.ExactFunctor -/
section
section

namespace CategoryTheory

open Limits

variable {C D : Type*} [Category* C] [Category* D]

lemma exactFunctor.preservesFiniteLimits {F : C ⥤ D} (hF : exactFunctor _ _ F) :
    PreservesFiniteLimits F := hF.1

lemma exactFunctor.preservesFiniteColimits {F : C ⥤ D} (hF : exactFunctor _ _ F) :
    PreservesFiniteColimits F := hF.2

end CategoryTheory
end
end

/-! ### WeilConjectures.FromJoel.CategoryTheory.Abelian.Flat.Basic -/
section
section

namespace CategoryTheory

open MonoidalCategory Limits

variable {A : Type*} [Category A]
  [MonoidalCategory A]

namespace ObjectProperty

def flat : ObjectProperty A := fun X ↦
  exactFunctor _ _ (tensorLeft X) ∧
    exactFunctor _ _ (tensorRight X)

namespace flat

variable {X : A}

protected lemma tensorLeft (hX : flat X) :
    exactFunctor _ _ (tensorLeft X) := hX.1

protected lemma tensorRight (hX : flat X) :
    exactFunctor _ _ (tensorRight X) := hX.2

instance : (flat (A := A)).IsClosedUnderIsomorphisms where
  of_iso e h :=
    ⟨(exactFunctor _ _).prop_of_iso
      ((curriedTensor A).mapIso e) h.1,
      (exactFunctor _ _).prop_of_iso
        ((curriedTensor A).flip.mapIso e) h.2⟩

attribute [local instance] comp_preservesFiniteLimits
  comp_preservesFiniteColimits

instance : (flat (A := A)).IsMonoidal where
  prop_unit := by
    constructor <;> constructor
    · exact preservesFiniteLimits_of_natIso (leftUnitorNatIso A).symm
    · exact preservesFiniteColimits_of_natIso (leftUnitorNatIso A).symm
    · exact preservesFiniteLimits_of_natIso (rightUnitorNatIso A).symm
    · exact preservesFiniteColimits_of_natIso (rightUnitorNatIso A).symm
  prop_tensor := by
    rintro X Y hX hY
    have := hX.tensorLeft.preservesFiniteColimits
    have := hX.tensorLeft.preservesFiniteLimits
    have := hX.tensorRight.preservesFiniteColimits
    have := hX.tensorRight.preservesFiniteLimits
    have := hY.tensorLeft.preservesFiniteColimits
    have := hY.tensorLeft.preservesFiniteLimits
    have := hY.tensorRight.preservesFiniteColimits
    have := hY.tensorRight.preservesFiniteLimits
    constructor <;> constructor
    · exact preservesFiniteLimits_of_natIso (tensorLeftTensor X Y).symm
    · exact preservesFiniteColimits_of_natIso (tensorLeftTensor X Y).symm
    · exact preservesFiniteLimits_of_natIso (tensorRightTensor X Y).symm
    · exact preservesFiniteColimits_of_natIso (tensorRightTensor X Y).symm

end flat

end ObjectProperty

namespace Abelian

variable (A) in
abbrev HasFunctorialFlatResolution : Prop :=
  Nonempty (LeftResolution (ObjectProperty.flat.ι : _ ⥤ A))

end Abelian

end CategoryTheory
end
end

/-! ### WeilConjectures.CategoryTheory.Monoidal.Instances.HomotopyCategory -/
section
section

universe w v u

open CategoryTheory Limits MonoidalCategory

variable (A : Type u) [Category.{v} A] [Abelian A] [HasColimitsOfSize.{0, 0} A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalClosed A] [BraidedCategory A]

noncomputable instance :
    MonoidalCategory (HomotopyCategory A (ComplexShape.up ℤ)) :=
  have (X₁ X₂ : GradedObject ℤ A) : X₁.HasTensor X₂ := inferInstance
  inferInstance
end
end

/-! ### WeilConjectures.CategoryTheory.DerivedCategory.HasMonoidalDerivedCategory -/
section
section

universe w v u

open CategoryTheory Limits MonoidalCategory

namespace DerivedCategory

variable (A : Type u) [Category.{v} A] [Abelian A] [IsGrothendieckAbelian.{v} A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalClosed A] [BraidedCategory A]
  [HasDerivedCategory.{w} A]

instance hasDerivedMonoidalCategory [Abelian.HasFunctorialFlatResolution A] :
    Qh.HasDerivedMonoidalCategory (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) :=
  sorry

end DerivedCategory
end
end

/-! ### WeilConjectures.CategoryTheory.Abelian.Flat.Basic -/
section
section

universe u' u

open CategoryTheory Limits MonoidalCategory

namespace CategoryTheory.ObjectProperty

variable {A : Type u'} [Category.{u} A] [Abelian A] [IsGrothendieckAbelian.{u} A]
  [MonoidalCategory A] [BraidedCategory A] [MonoidalClosed A]

omit [Abelian A] [IsGrothendieckAbelian.{u} A] in
lemma flat_iff_preservesFiniteLimits (X : A) :
    flat X ↔ PreservesFiniteLimits (tensorLeft X) := by
  refine ⟨fun h ↦ h.1.1, fun h ↦ ⟨⟨h, ?_⟩, ?_, ?_⟩⟩
  · exact inferInstanceAs (PreservesFiniteColimits (tensorLeft X))
  · exact preservesFiniteLimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight X)
  · exact preservesFiniteColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight X)

lemma flat_coproduct {I : Type u} (f : I → A) (hf : ∀ i, flat (f i)) :
    flat (∐ f) := by
  have (i : I) : PreservesFiniteLimits (tensorLeft (f i)) :=
    (flat_iff_preservesFiniteLimits (f i)).1 (hf i)
  rw [flat_iff_preservesFiniteLimits]
  have : PreservesColimit (Discrete.functor f) (curriedTensor A) :=
    MonoidalCategory.Limits.preservesCoLimit_curriedTensor _
  have e : tensorLeft (∐ f) ≅ (Discrete.functor f ⋙ curriedTensor A).flip ⋙ colim :=
    preservesColimitIso (curriedTensor A) (Discrete.functor f) ≪≫ colimitIsoFlipCompColim _
  have : PreservesFiniteLimits ((Discrete.functor f ⋙ curriedTensor A).flip) :=
    preservesFiniteLimits_of_evaluation _ (fun j ↦
      inferInstanceAs (PreservesFiniteLimits (tensorLeft (f j.as))))
  exact preservesFiniteLimits_of_natIso e.symm

end CategoryTheory.ObjectProperty
end
end

/-! ### WeilConjectures.CategoryTheory.GrothendieckAbelian.HasSheafify -/
section
section

universe u' u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme

namespace CategoryTheory.GrothendieckTopology

instance (priority := high) hasSheafify_of_essentiallySmall (A : Type u')
    [Category.{u + 1} A] [Abelian A] [IsGrothendieckAbelian.{u + 1} A]
    {C : Type*} [Category* C] [EssentiallySmall.{u + 1} C] (J : GrothendieckTopology C) :
    HasSheafify J A :=
  sorry

end CategoryTheory.GrothendieckTopology
end
end

/-! ### WeilConjectures.CategoryTheory.GrothendieckAbelian.Monoidal.Defs -/
section
section

universe u' u

open CategoryTheory

namespace CategoryTheory.GrothendieckTopology

variable (A : Type u') [Category.{u + 1} A] [Abelian A] [IsGrothendieckAbelian.{u + 1} A]

variable {C : Type (u + 1)} [Category.{u} C] [EssentiallySmall.{u + 1} C]
  (J : GrothendieckTopology C)

/- The monoidal structure on the coefficient category. It is assumed *closed* and
*braided*: closedness makes tensoring by a fixed presheaf a left adjoint whose right
adjoint preserves sheaves, hence makes the class of sheafification-inverting morphisms
stable under tensoring on the left, and the braiding transports this to the right. Both
hold, and are mathlib instances, in the intended application `A = ModuleCat.{u + 1} Λ`
with `Λ` a commutative ring — which is even symmetric monoidal closed, and covers
`A = Ab.{u + 1}` through `Λ = ℤ`. -/
variable [MonoidalCategory A] [BraidedCategory A] [MonoidalClosed A]

noncomputable instance monoidalCategory_sheaf_of_essentiallySmall :
    MonoidalCategory (Sheaf J A) :=
  Sheaf.monoidalCategory _ _

noncomputable instance braidedCategory_sheaf_of_essentiallySmall :
    BraidedCategory (Sheaf J A) :=
  Sheaf.braidedCategory _ _

end CategoryTheory.GrothendieckTopology

namespace AlgebraicGeometry

open Scheme

variable (A : Type u') [Category.{u + 1} A] [Abelian A] [IsGrothendieckAbelian.{u + 1} A]

variable (Y : Scheme.{u})

variable [MonoidalCategory A] [BraidedCategory A] [MonoidalClosed A]

end AlgebraicGeometry
end
end

/-! ### WeilConjectures.CategoryTheory.GrothendieckAbelian.Monoidal.TensorColimits -/
section
section

universe u' u

open CategoryTheory Limits MonoidalCategory

open scoped MonoidalClosed.FunctorCategory

namespace CategoryTheory.GrothendieckTopology

variable (A : Type u') [Category.{u + 1} A] [Abelian A] [IsGrothendieckAbelian.{u + 1} A]

variable {C : Type (u + 1)} [Category.{u} C] [EssentiallySmall.{u + 1} C]
  (J : GrothendieckTopology C)

/- The monoidal structure on the coefficient category, as in the sibling file `Defs`,
except that the braiding is strengthened to a symmetry: Day's reflection theorem is
stated for a symmetric ambient category. This still holds, and is a mathlib instance, in
the intended application `A = ModuleCat.{u + 1} Λ` with `Λ` a commutative ring. -/
variable [MonoidalCategory A] [SymmetricCategory A] [MonoidalClosed A]

noncomputable instance monoidalClosed_sheaf_of_essentiallySmall :
    MonoidalClosed (Sheaf J A) :=
  Monoidal.Reflective.monoidalClosed (sheafificationAdjunction J A)

end CategoryTheory.GrothendieckTopology

namespace AlgebraicGeometry

open Scheme

variable (A : Type u') [Category.{u + 1} A] [Abelian A] [IsGrothendieckAbelian.{u + 1} A]

variable (Y : Scheme.{u})

variable [MonoidalCategory A] [SymmetricCategory A] [MonoidalClosed A]

end AlgebraicGeometry
end
end

/-! ### WeilConjectures.CategoryTheory.GrothendieckAbelian.Sheaf -/
section
section

universe u' u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme

namespace CategoryTheory.GrothendieckTopology

instance (priority := high) isGrothendieckAbelian_sheaf_of_essentiallySmall (A : Type u')
    [Category.{u + 1} A] [Abelian A] [IsGrothendieckAbelian.{u + 1} A]
    {C : Type (u + 1)} [Category.{u} C] [EssentiallySmall.{u + 1} C]
    (J : GrothendieckTopology C) :
    IsGrothendieckAbelian.{u + 1} (Sheaf J A) := by
  have : HasLimitsOfSize.{u, u + 1} A := hasLimitsOfSizeShrink.{u, u + 1, u + 1, u + 1} A
  exact Sheaf.isGrothendieckAbelian_of_essentiallySmall _ _

end CategoryTheory.GrothendieckTopology
end
end

/-! ### WeilConjectures.Mathlib.CategoryTheory.Monoidal.Preadditive -/
section
section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Monoidal

open MonoidalCategory

variable (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D]
  [MonoidalCategory.{v₂} D] [Preadditive D] [MonoidalPreadditive D]

instance functorCategoryMonoidalPreadditive : MonoidalPreadditive (C ⥤ D) where
  whiskerLeft_zero := by intros; ext; simp
  zero_whiskerRight := by intros; ext; simp
  whiskerLeft_add := by intros; ext; simp
  add_whiskerRight := by intros; ext; simp

end CategoryTheory.Monoidal
end
end

/-! ### WeilConjectures.Mathlib.CategoryTheory.Sites.Monoidal -/
section
section

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Sheaf

open MonoidalCategory CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  {A : Type u₃} [Category.{v₃} A] [MonoidalCategory A] [Abelian A] [MonoidalPreadditive A]
  [HasSheafify J A] [(J.W (A := A)).IsMonoidal]

attribute [local instance] monoidalCategory

noncomputable def presheafToSheafCompTensorLeftIso (P : Cᵒᵖ ⥤ A) :
    presheafToSheaf J A ⋙ tensorLeft ((presheafToSheaf J A).obj P) ≅
      tensorLeft P ⋙ presheafToSheaf J A :=
  NatIso.ofComponents (fun Q ↦ Functor.Monoidal.μIso (presheafToSheaf J A) P Q)
    (fun _ ↦ by simp)

noncomputable def presheafToSheafCompTensorRightIso (Q : Cᵒᵖ ⥤ A) :
    presheafToSheaf J A ⋙ tensorRight ((presheafToSheaf J A).obj Q) ≅
      tensorRight Q ⋙ presheafToSheaf J A :=
  NatIso.ofComponents (fun P ↦ Functor.Monoidal.μIso (presheafToSheaf J A) P Q)
    (fun _ ↦ by simp)

noncomputable def tensorLeftIso (X : Sheaf J A) :
    tensorLeft X ≅ sheafToPresheaf J A ⋙ tensorLeft X.obj ⋙ presheafToSheaf J A :=
  (curriedTensor (Sheaf J A)).mapIso
      (asIso ((sheafificationAdjunction J A).counit.app X)).symm ≪≫
    (tensorLeft _).leftUnitor.symm ≪≫
    isoWhiskerRight (asIso (sheafificationAdjunction J A).counit).symm _ ≪≫
    associator _ _ _ ≪≫
    isoWhiskerLeft (sheafToPresheaf J A) (presheafToSheafCompTensorLeftIso X.obj)

noncomputable def tensorRightIso (X : Sheaf J A) :
    tensorRight X ≅ sheafToPresheaf J A ⋙ tensorRight X.obj ⋙ presheafToSheaf J A :=
  (curriedTensor (Sheaf J A)).flip.mapIso
      (asIso ((sheafificationAdjunction J A).counit.app X)).symm ≪≫
    (tensorRight _).leftUnitor.symm ≪≫
    isoWhiskerRight (asIso (sheafificationAdjunction J A).counit).symm _ ≪≫
    associator _ _ _ ≪≫
    isoWhiskerLeft (sheafToPresheaf J A) (presheafToSheafCompTensorRightIso X.obj)

noncomputable instance (X : Sheaf J A) : (tensorLeft X).Additive :=
  Functor.additive_of_iso (tensorLeftIso X).symm

noncomputable instance (X : Sheaf J A) : (tensorRight X).Additive :=
  Functor.additive_of_iso (tensorRightIso X).symm

instance monoidalPreadditive : MonoidalPreadditive (Sheaf J A) where
  whiskerLeft_zero {X Y Z} := (tensorLeft X).map_zero Y Z
  zero_whiskerRight {X Y Z} := (tensorRight X).map_zero Y Z
  whiskerLeft_add {X _ _} _ _ := (tensorLeft X).map_add
  add_whiskerRight {X _ _} _ _ := (tensorRight X).map_add

section Linear

variable (R : Type*) [Semiring R] [Linear R A] [MonoidalLinear R A]

end Linear

end CategoryTheory.Sheaf

namespace CategoryTheory

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D)
  (A : Type u₃) [Category.{v₃} A] [MonoidalCategory A] [BraidedCategory A]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  [(J.W (A := A)).IsMonoidal] [HasWeakSheafify J A]

attribute [local instance] Sheaf.monoidalCategory Sheaf.braidedCategory

namespace Functor

variable [F.IsContinuous J K] [(K.W (A := A)).IsMonoidal] [HasWeakSheafify K A]

end Functor

end CategoryTheory
end
end

/-! ### WeilConjectures.CategoryTheory.GrothendieckAbelian.Monoidal.FlatResolution -/
section
section

universe u' u

open CategoryTheory Limits MonoidalCategory Opposite

namespace CategoryTheory.Abelian

variable (A : Type u') [Category.{u} A] [Abelian A] [IsGrothendieckAbelian.{u} A]
  [MonoidalCategory A] [BraidedCategory A] [MonoidalClosed A]

theorem hasFunctorialFlatResolution_of_flat_separator {G : A} (hG : IsSeparator G)
    (hG' : ObjectProperty.flat G) : HasFunctorialFlatResolution A :=
  ⟨{ F := ObjectProperty.lift _ (coyoneda.obj (op G) ⋙ sigmaConst.obj G)
        (fun _ ↦ ObjectProperty.flat_coproduct _ (fun _ ↦ hG'))
     π := (sigmaConstAdj G).counit
     epi_π_app X := (isSeparator_iff_epi G).1 hG X }⟩

omit [BraidedCategory A] [MonoidalClosed A] in
theorem exists_flat_separator_of_hasFunctorialFlatResolution
    [h : HasFunctorialFlatResolution A] :
    ∃ G : A, IsSeparator G ∧ ObjectProperty.flat G := by
  obtain ⟨Λ⟩ := h
  refine ⟨(Λ.F.obj (separator A)).obj, ?_, (Λ.F.obj (separator A)).property⟩
  rw [isSeparator_def]
  intro X Y f g hfg
  refine (isSeparator_separator A).def f g (fun k ↦ ?_)
  have := hfg (Λ.π.app (separator A) ≫ k)
  simpa using (cancel_epi (Λ.π.app (separator A))).1 (by simpa using this)

theorem hasFunctorialFlatResolution_iff_exists_flat_separator :
    HasFunctorialFlatResolution A ↔ ∃ G : A, IsSeparator G ∧ ObjectProperty.flat G :=
  ⟨fun _ ↦ exists_flat_separator_of_hasFunctorialFlatResolution A,
    fun ⟨_, hG, hG'⟩ ↦ hasFunctorialFlatResolution_of_flat_separator A hG hG'⟩

end CategoryTheory.Abelian

namespace ModuleCat

instance hasFunctorialFlatResolution (Λ : Type u) [CommRing Λ] :
    Abelian.HasFunctorialFlatResolution (ModuleCat.{u} Λ) :=
  (Abelian.hasFunctorialFlatResolution_iff_exists_flat_separator _).mpr
    ⟨ModuleCat.of Λ (Shrink.{u} Λ), ModuleCat.isSeparator.{u, u} Λ,
      ObjectProperty.prop_of_iso _
        (Shrink.linearEquiv.{u, u, u} Λ Λ).toModuleIso.symm
        (ObjectProperty.prop_unit _)⟩

end ModuleCat

namespace CategoryTheory.GrothendieckTopology

variable (A : Type u') [Category.{u + 1} A] [Abelian A] [IsGrothendieckAbelian.{u + 1} A]

variable {C : Type (u + 1)} [Category.{u} C] [EssentiallySmall.{u + 1} C]
  (J : GrothendieckTopology C)

/- The monoidal structure on the coefficient category, as in the sibling file
`TensorColimits`: preadditive, symmetric and closed. The symmetry and closedness are what
make `Sheaf J A` itself monoidal closed, which is one of the hypotheses of
`Abelian.hasFunctorialFlatResolution_iff_exists_flat_separator` below. -/
variable [MonoidalCategory A] [MonoidalPreadditive A] [SymmetricCategory A] [MonoidalClosed A]

theorem exists_flat_separator_sheaf_of_essentiallySmall
    (hA : ∃ G : A, IsSeparator G ∧ ObjectProperty.flat G) :
    ∃ G : Sheaf J A, IsSeparator G ∧ ObjectProperty.flat G :=
  sorry

instance hasFunctorialFlatResolution_sheaf_of_essentiallySmall
    [Abelian.HasFunctorialFlatResolution A] :
    Abelian.HasFunctorialFlatResolution (Sheaf J A) :=
  (Abelian.hasFunctorialFlatResolution_iff_exists_flat_separator _).2
    (exists_flat_separator_sheaf_of_essentiallySmall A J
      ((Abelian.hasFunctorialFlatResolution_iff_exists_flat_separator A).1 ‹_›))

end CategoryTheory.GrothendieckTopology

namespace AlgebraicGeometry

open Scheme

variable (A : Type u') [Category.{u + 1} A] [Abelian A] [IsGrothendieckAbelian.{u + 1} A]

variable (Y : Scheme.{u})

variable [MonoidalCategory A] [MonoidalPreadditive A] [SymmetricCategory A] [MonoidalClosed A]

end AlgebraicGeometry
end
end

/-! ### WeilConjectures.CategoryTheory.Monoidal.Instances.CochainComplex -/
section
section

universe w v u

open CategoryTheory Limits MonoidalCategory

variable (A : Type u) [Category.{v} A] [Abelian A] [HasColimitsOfSize.{0, 0} A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalClosed A] [BraidedCategory A]

noncomputable instance :
    MonoidalCategory (HomologicalComplex A (ComplexShape.up ℤ)) :=
  have (X₁ X₂ : GradedObject ℤ A) : X₁.HasTensor X₂ := inferInstance
  inferInstance
end
end

/-! ### WeilConjectures.CategoryTheory.Monoidal.Instances.DerivedCategory -/
section
section

open CategoryTheory Limits MonoidalCategory

universe w v u

namespace DerivedCategory

variable (C : Type u) [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{w} C]

local instance : HasColimitsOfSize.{0, 0} C := hasColimitsOfSizeShrink C

variable [HasDerivedCategory.{w} C]

variable [MonoidalCategory C] [MonoidalClosed C] [MonoidalPreadditive C] [BraidedCategory C]
  [Qh.HasDerivedMonoidalCategory (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))]

noncomputable instance monoidalCategoryOfMonoidalClosedBraidedCategory :
  MonoidalCategory (DerivedCategory C) := inferInstance

end DerivedCategory
end
end

/-! ### WeilConjectures.CategoryTheory.DerivedCategory.Complete.Defs -/
section
section

universe w v' u' u

open CategoryTheory Limits MonoidalCategory Opposite

namespace Ideal

variable {R : Type u} [CommRing R] (I : Ideal R)

noncomputable def quotPowFunctor : ℕᵒᵖ ⥤ ModuleCat.{u} R where
  obj n := ModuleCat.of R (R ⧸ I ^ n.unop)
  map f := ModuleCat.ofHom (Submodule.factor (Ideal.pow_le_pow_right (leOfHom f.unop)))
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

noncomputable def quotPowCone : Cone (quotPowFunctor I) where
  pt := 𝟙_ (ModuleCat.{u} R)
  π :=
    { app n := ModuleCat.ofHom (Submodule.mkQ (I ^ n.unop))
      naturality _ _ _ := by ext; rfl }

variable {I}

variable (I) [IsAdicComplete I R]

end Ideal

section Aux

variable (A : Type u') [Category.{v'} A] [Abelian A] [HasColimitsOfSize.{0, 0} A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalClosed A] [BraidedCategory A]
  [HasDerivedCategory.{w} A]
  [DerivedCategory.Qh.HasDerivedMonoidalCategory
    (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))]

noncomputable def DerivedCategory.εSingleFunctorZero :
    𝟙_ (DerivedCategory A) ⟶ (DerivedCategory.singleFunctor A 0).obj (𝟙_ A) :=
  Functor.LaxMonoidal.ε DerivedCategory.Q

end Aux

variable {C : Type (u + 1)} [Category.{u} C] [EssentiallySmall.{u + 1} C]
  (J : GrothendieckTopology C) {R : Type (u + 1)} [CommRing R] (I : Ideal R)

noncomputable def CategoryTheory.Sheaf.quotPowFunctor : ℕᵒᵖ ⥤ Sheaf J (ModuleCat.{u + 1} R) :=
  Ideal.quotPowFunctor I ⋙ constantSheaf J (ModuleCat.{u + 1} R)

noncomputable def CategoryTheory.Sheaf.quotPowCone : Cone (Sheaf.quotPowFunctor J I) :=
  (constantSheaf J (ModuleCat.{u + 1} R)).mapCone (Ideal.quotPowCone I)

@[simp]
lemma CategoryTheory.Sheaf.quotPowCone_pt :
    (Sheaf.quotPowCone J I).pt = 𝟙_ (Sheaf J (ModuleCat.{u + 1} R)) := rfl

section Derived

noncomputable def DerivedCategory.quotPowFunctor :
    ℕᵒᵖ ⥤ DerivedCategory (Sheaf J (ModuleCat.{u + 1} R)) :=
  Sheaf.quotPowFunctor J I ⋙ DerivedCategory.singleFunctor _ 0

noncomputable def DerivedCategory.quotPowCone : Cone (DerivedCategory.quotPowFunctor J I) :=
  ((DerivedCategory.singleFunctor _ 0).mapCone (Sheaf.quotPowCone J I)).extend
    (DerivedCategory.εSingleFunctorZero _)

@[simp]
lemma DerivedCategory.quotPowCone_pt :
    (DerivedCategory.quotPowCone J I).pt = 𝟙_ (DerivedCategory (Sheaf J (ModuleCat.{u + 1} R))) :=
  rfl

noncomputable def DerivedCategory.derivedCompletionDiagram
    (K : DerivedCategory (Sheaf J (ModuleCat.{u + 1} R))) :
    ℕᵒᵖ ⥤ DerivedCategory (Sheaf J (ModuleCat.{u + 1} R)) :=
  DerivedCategory.quotPowFunctor J I ⋙ tensorLeft K

noncomputable def DerivedCategory.derivedCompletionCone
    (K : DerivedCategory (Sheaf J (ModuleCat.{u + 1} R))) :
    Cone (DerivedCategory.derivedCompletionDiagram J I K) :=
  ((tensorLeft K).mapCone (DerivedCategory.quotPowCone J I)).extend (ρ_ K).inv

@[simp]
lemma DerivedCategory.derivedCompletionCone_pt
    (K : DerivedCategory (Sheaf J (ModuleCat.{u + 1} R))) :
    (DerivedCategory.derivedCompletionCone J I K).pt = K := rfl

namespace DerivedCategory

variable {J I}

end DerivedCategory

end Derived
end
end

/-! ### The slow declaration

`derivedCompletionCone` above is the fast version: the functor in its type has a name. Here the same functor is
written out in the type. The option skips the kernel check when the declaration is added, so the file compiles.
Remove it to see the slow check (about 3.08 billion heartbeats, 22 minutes; needs `set_option maxHeartbeats 0`). -/

section Slow

universe u

open CategoryTheory Limits MonoidalCategory

variable {C : Type (u + 1)} [Category.{u} C] [EssentiallySmall.{u + 1} C]
  (J : GrothendieckTopology C) {R : Type (u + 1)} [CommRing R] (I : Ideal R)

set_option debug.skipKernelTC true in
noncomputable def realInlineCone (K : DerivedCategory (Sheaf J (ModuleCat.{u + 1} R))) :
    Cone (DerivedCategory.quotPowFunctor J I ⋙ tensorLeft K) :=
  ((tensorLeft K).mapCone (DerivedCategory.quotPowCone J I)).extend (ρ_ K).inv

end Slow
