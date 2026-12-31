/-
Copyright (c) 2023 Joël Riou, Claude, Christian Merten, Nailin Guan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou, Claude, Christian Merten, Nailin Guan
-/
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.Bifunctor
import Mathlib.Algebra.Homology.BifunctorFlip
import Mathlib.Algebra.Homology.BifunctorHomotopy
import Mathlib.Algebra.Homology.BifunctorShift
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Fractions
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.Algebra.Homology.DerivedCategory.Linear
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
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.HomotopyCategory
import Mathlib.Algebra.Homology.HomotopyCategory.Acyclic
import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.Algebra.Homology.HomotopyCategory.Plus
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
import Mathlib.Algebra.Homology.HomotopyCofiber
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
import Mathlib.AlgebraicTopology.ModelCategory.LeftHomotopy
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Abelian.CommSq
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.ColimCoyoneda
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.ModuleEmbedding.GabrielPopescu
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Monomorphisms
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Subobject
import Mathlib.CategoryTheory.Abelian.Monomorphisms
import Mathlib.CategoryTheory.Abelian.Refinements
import Mathlib.CategoryTheory.Abelian.Subobject
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.Category.GaloisConnection
import Mathlib.CategoryTheory.Comma.CardinalArrow
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.EssentialImage
import Mathlib.CategoryTheory.Functor.CurryingThree
import Mathlib.CategoryTheory.Functor.Derived.Adjunction
import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
import Mathlib.CategoryTheory.Functor.Derived.RightDerived
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
import Mathlib.CategoryTheory.Functor.KanExtension.Basic
import Mathlib.CategoryTheory.Functor.Trifunctor
import Mathlib.CategoryTheory.Generator.Abelian
import Mathlib.CategoryTheory.Generator.Basic
import Mathlib.CategoryTheory.Generator.Sheaf
import Mathlib.CategoryTheory.Generator.StrongGenerator
import Mathlib.CategoryTheory.GradedObject.Bifunctor
import Mathlib.CategoryTheory.GuitartExact.Basic
import Mathlib.CategoryTheory.GuitartExact.Quotient
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant
import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
import Mathlib.CategoryTheory.Limits.EssentiallySmall
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.HasLimits
import Mathlib.CategoryTheory.Limits.Preserves.Basic
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits
import Mathlib.CategoryTheory.Limits.Shapes.Multiequalizer
import Mathlib.CategoryTheory.Limits.Shapes.Preorder.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Localization.Adjunction
import Mathlib.CategoryTheory.Localization.Bifunctor
import Mathlib.CategoryTheory.Localization.Bousfield
import Mathlib.CategoryTheory.Localization.BousfieldTransfiniteComposition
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
import Mathlib.CategoryTheory.Monoidal.Closed.InternalCurrying
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Monoidal.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Limits.Colimits
import Mathlib.CategoryTheory.Monoidal.Limits.Preserves
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.CategoryTheory.MorphismProperty.Composition
import Mathlib.CategoryTheory.MorphismProperty.IsSmall
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.CategoryTheory.MorphismProperty.WeakFactorizationSystem
import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
import Mathlib.CategoryTheory.ObjectProperty.ContainsZero
import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
import Mathlib.CategoryTheory.ObjectProperty.FunctorCategory.PreservesLimits
import Mathlib.CategoryTheory.ObjectProperty.Retract
import Mathlib.CategoryTheory.ObjectProperty.Shift
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import Mathlib.CategoryTheory.Presentable.Adjunction
import Mathlib.CategoryTheory.Presentable.Limits
import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import Mathlib.CategoryTheory.Presentable.StrongGenerator
import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.CategoryTheory.Quotient
import Mathlib.CategoryTheory.Quotient.LocallySmall
import Mathlib.CategoryTheory.Retract
import Mathlib.CategoryTheory.Shift.CommShiftTwo
import Mathlib.CategoryTheory.Shift.Localization
import Mathlib.CategoryTheory.Shift.Quotient
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Sites.CompatiblePlus
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.Equivalence
import Mathlib.CategoryTheory.Sites.Grothendieck
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.Localization
import Mathlib.CategoryTheory.Sites.Monoidal
import Mathlib.CategoryTheory.Sites.Over
import Mathlib.CategoryTheory.Sites.Plus
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.Sheafification
import Mathlib.CategoryTheory.SmallObject.Basic
import Mathlib.CategoryTheory.SmallObject.TransfiniteCompositionLifting
import Mathlib.CategoryTheory.SmallObject.TransfiniteIteration
import Mathlib.CategoryTheory.Subobject.FactorThru
import Mathlib.CategoryTheory.Subobject.HasCardinalLT
import Mathlib.CategoryTheory.Subobject.Lattice
import Mathlib.CategoryTheory.Subobject.Limits
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
import Mathlib.CategoryTheory.Triangulated.Subcategory
import Mathlib.CategoryTheory.Whiskering
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Order.SuccPred.Basic
import Mathlib.Order.TransfiniteIteration
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.HasCardinalLT
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import Mathlib.Tactic.SuppressCompilation


/-! The derived completion cone (DCC), built from Mathlib alone and without unproved results.

This file was put together by a script from 151 modules of the Weil project (its last revision on Lean 4.33.1). It
keeps the declarations that DCC uses, the `simp` lemmas of those modules, and what these need. Each part starts with
the name of its module. Two things are taken from the older revision in which DCC was slow: the module
`Complete.Defs`, and the instance `MonoidalCategory (DerivedMonoidal L W)`. The project later gave that instance
separate constants for the tensor product and the whiskerings, and with them the slow check is gone.

The slow declaration is at the end. -/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3

/-! ### WeilConjectures.Mathlib.CategoryTheory.Abelian.CommSq -/
section
section

universe v u

namespace CategoryTheory

open Category Limits

variable {C : Type u} [Category.{v} C] [Abelian C]
  {X₁ X₂ X₃ X₄ : C} {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃} {r : X₂ ⟶ X₄} {b : X₃ ⟶ X₄}

@[simps]
noncomputable def biprodNegSnd (X Y : C) : X ⊞ Y ≅ X ⊞ Y where
  hom := biprod.lift biprod.fst (-biprod.snd)
  inv := biprod.lift biprod.fst (-biprod.snd)
  hom_inv_id := by ext <;> simp
  inv_hom_id := by ext <;> simp

noncomputable def CommSq.shortComplexIsoShortComplex' (sq : CommSq t l r b) :
    sq.shortComplex ≅ sq.shortComplex' :=
  ShortComplex.isoMk (Iso.refl _) (biprodNegSnd _ _) (Iso.refl _) (by apply biprod.hom_ext <;> simp)
    (by apply biprod.hom_ext' <;> simp)

lemma CommSq.isPushout_of_shortExact (sq : CommSq t l r b)
    (h : sq.shortComplex.ShortExact) : IsPushout t l r b :=
  IsPushout.of_isColimit' sq (sq.isColimitEquivIsColimitCokernelCofork.symm h.gIsCokernel)

lemma IsPullback.isPushout_of_epi (h : IsPullback t l r b) (he : Epi (biprod.desc r b)) :
    IsPushout t l r b := by
  have he' : Epi (biprod.desc r (-b)) := by
    have : (biprodNegSnd X₂ X₃).hom ≫ biprod.desc r (-b) = biprod.desc r b := by ext <;> simp
    exact epi_of_epi_fac this
  have hm : Mono (biprod.lift t (-l)) := by
    have h₁ : Mono (biprod.lift t l) := by
      simpa only [CommSq.shortComplex'_f] using h.mono_shortComplex'_f
    have e : biprod.lift t l ≫ (biprodNegSnd X₂ X₃).hom = biprod.lift t (-l) := by ext <;> simp
    rw [← e]
    exact mono_comp _ _
  refine h.toCommSq.isPushout_of_shortExact
    { exact := ShortComplex.exact_of_iso h.toCommSq.shortComplexIsoShortComplex'.symm
        h.exact_shortComplex'
      mono_f := hm
      epi_g := he }

namespace IsPushout

variable (sq : IsPushout t l r b)

noncomputable def cokernelIso : cokernel l ≅ cokernel r where
  hom := cokernel.map l r t b sq.w.symm
  inv := cokernel.desc r (sq.desc 0 (cokernel.π l) (by simp)) (by simp)
  hom_inv_id := by
    rw [← cancel_epi (cokernel.π l)]
    simp
  inv_hom_id := by
    rw [← cancel_epi (cokernel.π r)]
    simp only [cokernel.π_desc_assoc, comp_id]
    exact sq.hom_ext (by simp) (by simp)

@[reassoc (attr := simp)]
lemma π_cokernelIso_hom :
    cokernel.π l ≫ sq.cokernelIso.hom = b ≫ cokernel.π r := by
  simp [cokernelIso]

end IsPushout

end CategoryTheory
end
end

/-! ### WeilConjectures.Mathlib.CategoryTheory.Abelian.Subobject -/
section
section

universe v u

namespace CategoryTheory.Subobject

open Category Limits ZeroObject

variable {C : Type u} [Category.{v} C] [Abelian C]

section

variable {X : C}

@[reassoc (attr := simp)]
lemma ofLE_inf_comp_arrow_comp_cokernel_π (S T : Subobject X) :
    ofLE (S ⊓ T) T _root_.inf_le_right ≫ T.arrow ≫ cokernel.π S.arrow = 0 := by
  rw [← Category.assoc, ofLE_arrow, ← ofLE_arrow (_root_.inf_le_left (a := S) (b := T)),
    Category.assoc, cokernel.condition, comp_zero]

noncomputable def isLimitKernelForkInf (S T : Subobject X) :
    IsLimit (KernelFork.ofι (ofLE (S ⊓ T) T _root_.inf_le_right)
      (ofLE_inf_comp_arrow_comp_cokernel_π S T)) :=
  KernelFork.IsLimit.ofι' _ _ (fun {A} k hk => by
    rw [← Category.assoc] at hk
    have hS : S.Factors (k ≫ T.arrow) := by
      rw [← Abelian.monoLift_comp S.arrow (k ≫ T.arrow) hk]
      exact factors_comp_arrow _
    refine ⟨factorThru _ _ ((inf_factors _).2 ⟨hS, factors_comp_arrow k⟩), ?_⟩
    rw [← cancel_mono T.arrow, Category.assoc, ofLE_arrow, factorThru_arrow])

end

lemma exists_obj_eq_mk {X Y : C} (f : X ⟶ Y) (S : Subobject X) {I : C}
    (e : (S : C) ⟶ I) (i : I ⟶ Y) [Epi e] [Mono i] (comm : e ≫ i = S.arrow ≫ f) :
    («exists» f).obj S = mk i := by
  have := strongEpi_of_epi e
  refine (mk_arrow _).symm.trans (mk_eq_mk_of_comm _ _
    (IsImage.isoExt (imageFactorisation f S).isImage (Image.isImage _) ≪≫
      (image.isoStrongEpiMono e i comm).symm) ?_)
  simp [image.isoStrongEpiMono_inv_comp_mono]

lemma exists_obj_eq_bot {X Y : C} (f : X ⟶ Y) (S : Subobject X) (h : S.arrow ≫ f = 0) :
    («exists» f).obj S = ⊥ := by
  have := epi_of_target_iso_zero (0 : (S : C) ⟶ 0) (Iso.refl 0)
  have := mono_of_source_iso_zero (0 : (0 : C) ⟶ Y) (Iso.refl 0)
  rw [exists_obj_eq_mk f S (0 : (S : C) ⟶ 0) (0 : (0 : C) ⟶ Y) (by simp [h]),
    mk_eq_bot_iff_zero]

lemma exists_fac {X Y : C} (f : X ⟶ Y) (S : Subobject X) :
    ∃ e : (S : C) ⟶ (((«exists» f).obj S : Subobject Y) : C),
      Epi e ∧ e ≫ ((«exists» f).obj S).arrow = S.arrow ≫ f := by
  refine ⟨(imageFactorisation f S).F.e, ?_, ?_⟩
  · have : Epi (Image.monoFactorisation (S.arrow ≫ f)).e :=
      inferInstanceAs (Epi (factorThruImage _))
    rw [← IsImage.e_isoExt_inv (imageFactorisation f S).isImage (Image.isImage _)]
    infer_instance
  · exact (imageFactorisation f S).F.fac

lemma exists_obj_pullback_obj {X Y : C} (p : X ⟶ Y) [Epi p] (T : Subobject Y) :
    («exists» p).obj ((pullback p).obj T) = T := by
  have : Epi (pullbackπ p T) :=
    (MorphismProperty.epimorphisms C).of_isPullback (Subobject.isPullback p T).flip inferInstance
  rw [exists_obj_eq_mk p _ (pullbackπ p T) T.arrow (Subobject.isPullback p T).w, mk_arrow]

lemma pullback_exists_obj_of_le {X : C} (S V : Subobject X) (h : S ≤ V) :
    (pullback (cokernel.π S.arrow)).obj ((«exists» (cokernel.π S.arrow)).obj V) = V := by
  refine le_antisymm ?_ ((existsPullbackAdj (cokernel.π S.arrow)).gc.le_u_l V)
  obtain ⟨e, he, hef⟩ := exists_fac (cokernel.π S.arrow) V
  have hSc : S.arrow ≫ cokernel.π V.arrow = 0 := by
    rw [← ofLE_arrow h, assoc, cokernel.condition, comp_zero]
  obtain ⟨c, hfac⟩ : ∃ c, cokernel.π S.arrow ≫ c = cokernel.π V.arrow :=
    ⟨cokernel.desc _ _ hSc, cokernel.π_desc _ _ _⟩
  have hWc : (((«exists» (cokernel.π S.arrow)).obj V)).arrow ≫ c = 0 := by
    rw [← cancel_epi e, comp_zero, ← assoc, hef, assoc, hfac, cokernel.condition]
  have hUc : ((pullback (cokernel.π S.arrow)).obj
      ((«exists» (cokernel.π S.arrow)).obj V)).arrow ≫ cokernel.π V.arrow = 0 := by
    rw [← hfac, ← assoc, ← (Subobject.isPullback (cokernel.π S.arrow) _).w, assoc, hWc,
      comp_zero]
  obtain ⟨k, hk⟩ := KernelFork.IsLimit.lift'
    (Abelian.monoIsKernelOfCokernel _ (cokernelIsCokernel V.arrow)) _ hUc
  exact le_of_comm k (by simpa using hk)

lemma exists_obj_sup_eq {X : C} (S T : Subobject X) :
    («exists» (cokernel.π S.arrow)).obj (S ⊔ T) = («exists» (cokernel.π S.arrow)).obj T := by
  have hgc := (existsPullbackAdj (cokernel.π S.arrow)).gc
  have hS : («exists» (cokernel.π S.arrow)).obj S ≤ («exists» (cokernel.π S.arrow)).obj T :=
    le_of_eq_of_le (exists_obj_eq_bot _ _ (cokernel.condition _)) bot_le
  exact le_antisymm ((hgc _ _).2 (_root_.sup_le ((hgc _ _).1 hS) (hgc.le_u_l T)))
    (Functor.monotone _ _root_.le_sup_right)

lemma pullback_exists_cokernelπ {X : C} (S T : Subobject X) :
    (pullback (cokernel.π S.arrow)).obj ((«exists» (cokernel.π S.arrow)).obj T) = S ⊔ T := by
  rw [← exists_obj_sup_eq S T]
  exact pullback_exists_obj_of_le S (S ⊔ T) _root_.le_sup_left

lemma le_sup_of_exists_obj_le {X : C} (S T U : Subobject X)
    (h : («exists» (cokernel.π S.arrow)).obj T ≤ («exists» (cokernel.π S.arrow)).obj U) :
    T ≤ S ⊔ U := by
  refine le_trans ((existsPullbackAdj (cokernel.π S.arrow)).gc.le_u_l T) ?_
  rw [← pullback_exists_cokernelπ S U]
  exact Functor.monotone _ h

section Noether

variable {X : C} (S T : Subobject X)

noncomputable def supDesc : ((S : C) ⊞ (T : C) : C) ⟶ ((S ⊔ T : Subobject X) : C) :=
  biprod.desc (ofLE S (S ⊔ T) _root_.le_sup_left) (ofLE T (S ⊔ T) _root_.le_sup_right)

@[reassoc (attr := simp)]
lemma inl_supDesc : biprod.inl ≫ supDesc S T = ofLE S (S ⊔ T) _root_.le_sup_left :=
  biprod.inl_desc _ _

@[reassoc (attr := simp)]
lemma inr_supDesc : biprod.inr ≫ supDesc S T = ofLE T (S ⊔ T) _root_.le_sup_right :=
  biprod.inr_desc _ _

lemma isPullback_ofLE_inf :
    IsPullback (ofLE (S ⊓ T) S _root_.inf_le_left) (ofLE (S ⊓ T) T _root_.inf_le_right)
      (ofLE S (S ⊔ T) _root_.le_sup_left) (ofLE T (S ⊔ T) _root_.le_sup_right) := by
  have w : ofLE (S ⊓ T) S _root_.inf_le_left ≫ ofLE S (S ⊔ T) _root_.le_sup_left
      = ofLE (S ⊓ T) T _root_.inf_le_right ≫ ofLE T (S ⊔ T) _root_.le_sup_right := by
    rw [← cancel_mono (S ⊔ T).arrow]; simp
  have hc : ∀ s : PullbackCone (ofLE S (S ⊔ T) _root_.le_sup_left)
      (ofLE T (S ⊔ T) _root_.le_sup_right), s.fst ≫ S.arrow = s.snd ≫ T.arrow := fun s => by
    rw [← ofLE_arrow (_root_.le_sup_left : S ≤ S ⊔ T),
      ← ofLE_arrow (_root_.le_sup_right : T ≤ S ⊔ T), ← assoc, ← assoc, s.condition]
  have hfac : ∀ s, (S ⊓ T).Factors (PullbackCone.fst s ≫ S.arrow) := fun s =>
    (inf_factors _).2 ⟨factors_comp_arrow s.fst, (hc s) ▸ factors_comp_arrow s.snd⟩
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk w
    (fun s => (S ⊓ T).factorThru _ (hfac s)) (fun s => ?_) (fun s => ?_) (fun s m h₁ _ => ?_))
  · rw [← cancel_mono S.arrow, assoc, ofLE_arrow, factorThru_arrow]
  · rw [← cancel_mono T.arrow, assoc, ofLE_arrow, factorThru_arrow, hc s]
  · rw [← cancel_mono (S ⊓ T).arrow, factorThru_arrow,
      ← ofLE_arrow (_root_.inf_le_left : S ⊓ T ≤ S), ← assoc, h₁]

private lemma eq_zero_of_ofLE_comp_eq_zero {Z : C} (c : ((S ⊔ T : Subobject X) : C) ⟶ Z)
    (hS : ofLE S (S ⊔ T) _root_.le_sup_left ≫ c = 0)
    (hT : ofLE T (S ⊔ T) _root_.le_sup_right ≫ c = 0) : c = 0 := by
  have hS' : S ≤ mk ((kernelSubobject c).arrow ≫ (S ⊔ T).arrow) :=
    le_mk_of_comm (factorThruKernelSubobject c _ hS)
      (by rw [← assoc, factorThruKernelSubobject_comp_arrow, ofLE_arrow])
  have hT' : T ≤ mk ((kernelSubobject c).arrow ≫ (S ⊔ T).arrow) :=
    le_mk_of_comm (factorThruKernelSubobject c _ hT)
      (by rw [← assoc, factorThruKernelSubobject_comp_arrow, ofLE_arrow])
  have hV : mk ((kernelSubobject c).arrow ≫ (S ⊔ T).arrow) = mk (S ⊔ T).arrow :=
    le_antisymm (mk_le_mk_of_comm (kernelSubobject c).arrow rfl)
      (by rw [mk_arrow]; exact _root_.sup_le hS' hT')
  have h1 : (isoOfMkEqMk _ _ hV).hom = (kernelSubobject c).arrow := by
    rw [← cancel_mono (S ⊔ T).arrow, isoOfMkEqMk_hom, ofMkLEMk_comp]
  have : IsIso (kernelSubobject c).arrow := by rw [← h1]; infer_instance
  rw [← cancel_epi (kernelSubobject c).arrow, kernelSubobject_arrow_comp, comp_zero]

lemma epi_supDesc : Epi (supDesc S T) := by
  refine Abelian.epi_of_cokernel_π_eq_zero _ (eq_zero_of_ofLE_comp_eq_zero S T _ ?_ ?_)
  · rw [← inl_supDesc, assoc, cokernel.condition, comp_zero]
  · rw [← inr_supDesc, assoc, cokernel.condition, comp_zero]

lemma isPushout_inf_sup :
    IsPushout (ofLE (S ⊓ T) S _root_.inf_le_left) (ofLE (S ⊓ T) T _root_.inf_le_right)
      (ofLE S (S ⊔ T) _root_.le_sup_left) (ofLE T (S ⊔ T) _root_.le_sup_right) :=
  (isPullback_ofLE_inf S T).isPushout_of_epi (epi_supDesc S T)

noncomputable def noetherIso :
    cokernel (ofLE (S ⊓ T) T _root_.inf_le_right)
      ≅ cokernel (ofLE S (S ⊔ T) _root_.le_sup_left) :=
  (isPushout_inf_sup S T).cokernelIso

noncomputable def supCokernelDesc :
    cokernel (ofLE S (S ⊔ T) _root_.le_sup_left) ⟶ cokernel S.arrow :=
  cokernel.desc _ ((S ⊔ T).arrow ≫ cokernel.π S.arrow)
    (by rw [← assoc, ofLE_arrow, cokernel.condition])

@[reassoc (attr := simp)]
lemma π_supCokernelDesc : cokernel.π (ofLE S (S ⊔ T) _root_.le_sup_left) ≫ supCokernelDesc S T
    = (S ⊔ T).arrow ≫ cokernel.π S.arrow :=
  cokernel.π_desc _ _ _

instance mono_supCokernelDesc : Mono (supCokernelDesc S T) := by
  rw [Preadditive.mono_iff_cancel_zero]
  intro Z z hz
  obtain ⟨Z', p, _, x, hx⟩ := surjective_up_to_refinements_of_epi
    (cokernel.π (ofLE S (S ⊔ T) _root_.le_sup_left)) z
  have hx0 : (x ≫ (S ⊔ T).arrow) ≫ cokernel.π S.arrow = 0 := by
    rw [assoc, ← π_supCokernelDesc S T, ← assoc, ← hx, assoc, hz, comp_zero]
  obtain ⟨y, hy⟩ := KernelFork.IsLimit.lift'
    (Abelian.monoIsKernelOfCokernel _ (cokernelIsCokernel S.arrow)) _ hx0
  have hym : y ≫ ofLE S (S ⊔ T) _root_.le_sup_left = x := by
    rw [← cancel_mono (S ⊔ T).arrow, assoc, ofLE_arrow]
    simpa using hy
  rw [← cancel_epi p, comp_zero, hx, ← hym, assoc,
    cokernel.condition (ofLE S (S ⊔ T) _root_.le_sup_left), comp_zero]

noncomputable def cokernelOfLEIsoExistsObj :
    cokernel (ofLE (S ⊓ T) T _root_.inf_le_right) ≅
      (((«exists» (cokernel.π S.arrow)).obj T : Subobject (cokernel S.arrow)) : C) :=
  noetherIso S T ≪≫ isoOfMkEqMk (supCokernelDesc S T)
    (((«exists» (cokernel.π S.arrow)).obj T).arrow) (by
      rw [mk_arrow, ← exists_obj_sup_eq S T]
      exact (exists_obj_eq_mk _ _ (cokernel.π (ofLE S (S ⊔ T) _root_.le_sup_left)) _
        (π_supCokernelDesc S T)).symm)

end Noether

end CategoryTheory.Subobject
end
end

/-! ### WeilConjectures.Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Subobject -/
section
section

universe w v u

namespace CategoryTheory

open Limits

namespace IsGrothendieckAbelian

open Subobject

attribute [local instance] IsFiltered.isConnected

variable {C : Type u} [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{w} C]

section

variable {X : C} {ι : Type w} [Nonempty ι]

lemma inf_iSup_of_directed (S : Subobject X) (T : ι → Subobject X)
    (hT : Directed (· ≤ ·) T) : S ⊓ (⨆ i, T i) = ⨆ i, S ⊓ T i := by
  refine le_antisymm ?_
    (iSup_le fun i => le_inf _root_.inf_le_left (_root_.inf_le_right.trans (le_iSup T i)))
  -- Regard `ι` as a filtered category, via the preorder induced by the directed family `T`.
  let _ : Preorder ι := Preorder.lift T
  have : IsDirectedOrder ι := ⟨fun i j => hT i j⟩
  have hTm : Monotone T := fun i j h => h
  have hSTm : Monotone (fun i => S ⊓ T i) := fun i j h => inf_le_inf_left S h
  let F : ι ⥤ MonoOver X := hTm.functor ⋙ Subobject.representative
  let F' : ι ⥤ MonoOver X := hSTm.functor ⋙ Subobject.representative
  let c₀ : Cocone F :=
    { pt := Subobject.representative.obj (⨆ i, T i)
      ι := { app := fun i => Subobject.representative.map (homOfLE (le_iSup T i))
             naturality := fun i j φ => Subsingleton.elim _ _ } }
  let c₀' : Cocone F' :=
    { pt := Subobject.representative.obj (⨆ i, S ⊓ T i)
      ι := { app := fun i => Subobject.representative.map (homOfLE (le_iSup _ i))
             naturality := fun i j φ => Subsingleton.elim _ _ } }
  have hm : Mono ((MonoOver.forget X).mapCocone c₀).pt.hom :=
    (inferInstance : Mono (⨆ i, T i).arrow)
  have hm' : Mono ((MonoOver.forget X).mapCocone c₀').pt.hom :=
    (inferInstance : Mono (⨆ i, S ⊓ T i).arrow)
  -- The suprema `⨆ i, T i` and `⨆ i, S ⊓ T i` are the filtered colimits of the two families.
  have hc : IsColimit ((Over.forget X).mapCocone ((MonoOver.forget X).mapCocone c₀)) :=
    isColimitMapCoconeOfSubobjectMkEqISup F _ (by simp [c₀, F])
  have hc' : IsColimit ((Over.forget X).mapCocone ((MonoOver.forget X).mapCocone c₀')) :=
    isColimitMapCoconeOfSubobjectMkEqISup F' _ (by simp [c₀', F'])
  -- The complexes `S ⊓ T i ⟶ T i ⟶ X ⧸ S`, assembled into a short complex of functors.
  let SC : ShortComplex (ι ⥤ C) :=
    { X₁ := hSTm.functor ⋙ Subobject.underlying
      X₂ := hTm.functor ⋙ Subobject.underlying
      X₃ := (Functor.const ι).obj (cokernel S.arrow)
      f := { app := fun i => Subobject.ofLE (S ⊓ T i) (T i) _root_.inf_le_right
             naturality := fun i j φ => by
               dsimp only [Functor.comp_obj, Functor.comp_map, Monotone.functor]
               rw [← cancel_mono (T j).arrow]
               simp }
      g := { app := fun i => (T i).arrow ≫ cokernel.π S.arrow
             naturality := fun i j φ => by
               dsimp only [Functor.comp_obj, Functor.comp_map, Monotone.functor]
               simp }
      zero := by ext i; exact Subobject.ofLE_inf_comp_arrow_comp_cokernel_π S (T i) }
  have hSC : SC.Exact := by
    apply ShortComplex.exact_of_f_is_kernel
    refine evaluationJointlyReflectsLimits _ fun i => (KernelFork.isLimitMapConeEquiv _ _).2 ?_
    exact Subobject.isLimitKernelForkInf S (T i)
  have hVU : (⨆ i, S ⊓ T i) ≤ ⨆ i, T i :=
    iSup_le fun i => _root_.inf_le_right.trans (le_iSup T i)
  have hf : ∀ i, ((Over.forget X).mapCocone ((MonoOver.forget X).mapCocone c₀')).ι.app i ≫
      Subobject.ofLE _ _ hVU =
      SC.f.app i ≫ ((Over.forget X).mapCocone ((MonoOver.forget X).mapCocone c₀)).ι.app i :=
    fun i => by
      change Subobject.ofLE (S ⊓ T i) (⨆ i, S ⊓ T i) (le_iSup (fun i => S ⊓ T i) i) ≫
          Subobject.ofLE (⨆ i, S ⊓ T i) (⨆ i, T i) hVU =
        Subobject.ofLE (S ⊓ T i) (T i) _root_.inf_le_right ≫
          Subobject.ofLE (T i) (⨆ i, T i) (le_iSup T i)
      rw [Subobject.ofLE_comp_ofLE, Subobject.ofLE_comp_ofLE]
  have hg : ∀ i, ((Over.forget X).mapCocone ((MonoOver.forget X).mapCocone c₀)).ι.app i ≫
      ((⨆ i, T i).arrow ≫ cokernel.π S.arrow) =
      SC.g.app i ≫ (Limits.constCocone ι (cokernel S.arrow)).ι.app i :=
    fun i => by
      change Subobject.ofLE (T i) (⨆ i, T i) (le_iSup T i) ≫
          (⨆ i, T i).arrow ≫ cokernel.π S.arrow =
        ((T i).arrow ≫ cokernel.π S.arrow) ≫ 𝟙 _
      rw [← Category.assoc, Subobject.ofLE_arrow, Category.comp_id]
  -- Filtered colimits are exact, so `⨆ i, S ⊓ T i ⟶ ⨆ i, T i ⟶ X ⧸ S` is again exact,
  -- which exhibits `⨆ i, S ⊓ T i` as the kernel of `(⨆ i, T i).arrow ≫ cokernel.π S.arrow`.
  have hVS : (⨆ i, S ⊓ T i) ≤ S := iSup_le fun i => _root_.inf_le_left
  have hzero : Subobject.ofLE (⨆ i, S ⊓ T i) (⨆ i, T i) hVU ≫
      (⨆ i, T i).arrow ≫ cokernel.π S.arrow = 0 := by
    rw [← Category.assoc, Subobject.ofLE_arrow, ← Subobject.ofLE_arrow hVS, Category.assoc,
      cokernel.condition, comp_zero]
  have hEx : (ShortComplex.mk _ _ hzero).Exact :=
    Limits.colim.exact_mapShortComplex hSC hc' hc
      (Limits.isColimitConstCocone ι (cokernel S.arrow)) _ _ hf hg
  obtain ⟨β, hβ⟩ := KernelFork.IsLimit.lift' hEx.fIsKernel
    (Subobject.ofLE (S ⊓ ⨆ i, T i) (⨆ i, T i) _root_.inf_le_right)
    (Subobject.ofLE_inf_comp_arrow_comp_cokernel_π S (⨆ i, T i))
  have h1 : β ≫ Subobject.ofLE (⨆ i, S ⊓ T i) (⨆ i, T i) hVU =
      Subobject.ofLE (S ⊓ ⨆ i, T i) (⨆ i, T i) _root_.inf_le_right := hβ
  -- Finally, `S ⊓ ⨆ i, T i` maps to that kernel, hence is contained in `⨆ i, S ⊓ T i`.
  refine Subobject.le_of_comm β ?_
  have h2 := h1 =≫ (⨆ i, T i).arrow
  rw [Category.assoc, Subobject.ofLE_arrow, Subobject.ofLE_arrow] at h2
  exact h2

end

end IsGrothendieckAbelian

end CategoryTheory
end
end

/-! ### WeilConjectures.Mathlib.CategoryTheory.Generator.Abelian -/
section
section

universe w v u

namespace CategoryTheory

open Limits

variable {C : Type u} [Category.{v} C] [Abelian C] [LocallySmall.{w} C] [WellPowered.{w} C]
  [HasCoproducts.{w} C] [HasWidePullbacks.{w} C] (G : C)

lemma iSup_imageSubobject_eq_top_of_isSeparator (hG : IsSeparator G) (X : C) :
    ⨆ (f : G ⟶ X), Limits.imageSubobject f = ⊤ := by
  have hepi : Epi (⨆ (f : G ⟶ X), imageSubobject f).arrow := by
    constructor
    intro Z u v huv
    refine hG.def _ _ fun f ↦ ?_
    have hle : imageSubobject f ≤ ⨆ (f : G ⟶ X), imageSubobject f :=
      le_iSup (fun (f : G ⟶ X) ↦ imageSubobject f) f
    have hf : factorThruImageSubobject f ≫ Subobject.ofLE _ _ hle ≫
        (⨆ (f : G ⟶ X), imageSubobject f).arrow = f := by
      rw [Subobject.ofLE_arrow, imageSubobject_arrow_comp]
    rw [← hf]
    simp only [Category.assoc, huv]
  have : IsIso (⨆ (f : G ⟶ X), imageSubobject f).arrow := isIso_of_mono_of_epi _
  exact Subobject.eq_top_of_isIso_arrow _

end CategoryTheory
end
end

/-! ### WeilConjectures.Mathlib.CategoryTheory.Subobject.Lattice -/
section
section

universe w v u

namespace CategoryTheory.Subobject

open Limits

variable {C : Type u} [Category.{v} C] {X Y : C} [HasImages C] [HasPullbacks C]

lemma gc_exists_pullback (f : X ⟶ Y) :
    GaloisConnection («exists» f).obj (pullback f).obj :=
  (existsPullbackAdj f).gc

lemma exists_obj_mono (f : X ⟶ Y) : Monotone («exists» f).obj :=
  (gc_exists_pullback f).monotone_l

section

variable [HasBinaryCoproducts C]

lemma exists_obj_sup (f : X ⟶ Y) (S T : Subobject X) :
    («exists» f).obj (S ⊔ T) = («exists» f).obj S ⊔ («exists» f).obj T :=
  (gc_exists_pullback f).l_sup

end

section

variable [LocallySmall.{w} C] [WellPowered.{w} C] [HasWidePullbacks.{w} C]
  [HasCoproducts.{w} C] [InitialMonoClass C]

lemma exists_obj_iSup (f : X ⟶ Y) {ι : Type*} (S : ι → Subobject X) :
    («exists» f).obj (⨆ i, S i) = ⨆ i, («exists» f).obj (S i) :=
  (gc_exists_pullback f).l_iSup

end

end CategoryTheory.Subobject
end
end

/-! ### WeilConjectures.Mathlib.CategoryTheory.Subobject.FactorThru -/
section
section

universe v u

namespace CategoryTheory.Subobject

open Limits

variable {C : Type u} [Category.{v} C] {X Y Z : C}

theorem mk_le_iff_factors {A : C} (i : A ⟶ X) [Mono i] (T : Subobject X) :
    mk i ≤ T ↔ T.Factors i :=
  ⟨fun h => factors_of_le i h (mk_factors_self i),
    fun h => mk_le_of_comm (T.factorThru i h) (factorThru_arrow _ _ _)⟩

@[simp]
theorem map_obj_eq_mk (f : X ⟶ Y) [Mono f] (S : Subobject X) :
    (map f).obj S = mk (S.arrow ≫ f) := by
  conv_lhs => rw [← mk_arrow S]
  exact map_mk _ _

section Pullback

variable [HasPullbacks C]

theorem factors_pullback_obj_iff (f : X ⟶ Y) (T : Subobject Y) {A : C} (h : A ⟶ X) :
    ((pullback f).obj T).Factors h ↔ T.Factors (h ≫ f) := by
  constructor
  · intro hf
    rw [← factorThru_arrow _ _ hf, Category.assoc, ← (isPullback f T).w]
    exact factors_of_factors_right _ (factors_comp_arrow _)
  · intro hf
    refine (factors_iff _ _).2 ?_
    exact ⟨(isPullback f T).lift (T.factorThru _ hf) h (by simp), (isPullback f T).lift_snd _ _ _⟩

theorem map_obj_le_map_obj_iff (f : X ⟶ Y) [Mono f] (S T : Subobject X) :
    (map f).obj S ≤ (map f).obj T ↔ S ≤ T := by
  refine ⟨fun h => ?_, fun h => (map f).monotone h⟩
  simpa only [pullback_map_self] using (pullback f).monotone h

end Pullback

section Exists

variable [HasImages C]

theorem exists_le_iff (f : X ⟶ Y) (S : Subobject X) (T : Subobject Y) :
    («exists» f).obj S ≤ T ↔ T.Factors (S.arrow ≫ f) := by
  constructor
  · intro h
    refine factors_of_le _ h ?_
    rw [← (imageFactorisation f S).F.fac]
    exact factors_comp_arrow _
  · intro h
    exact le_of_comm ((imageFactorisation f S).isImage.lift
      { I := (T : C), m := T.arrow, e := T.factorThru _ h })
      ((imageFactorisation f S).isImage.lift_fac _)

variable [HasPullbacks C]

theorem exists_obj_comp (f : X ⟶ Y) (g : Y ⟶ Z) (S : Subobject X) :
    («exists» g).obj ((«exists» f).obj S) = («exists» (f ≫ g)).obj S := by
  have key : ∀ T : Subobject Z, («exists» g).obj ((«exists» f).obj S) ≤ T ↔
      («exists» (f ≫ g)).obj S ≤ T := fun T => by
    rw [exists_le_iff (f ≫ g) S T, ← Category.assoc]
    exact (gc_exists_pullback g _ T).trans
      ((exists_le_iff f S _).trans (factors_pullback_obj_iff g T _))
  exact le_antisymm ((key _).2 le_rfl) ((key _).1 le_rfl)

end Exists

end CategoryTheory.Subobject
end
end

/-! ### WeilConjectures.Mathlib.CategoryTheory.Subobject.Limits -/
section
section

universe v u

namespace CategoryTheory.Limits

open Subobject

variable {C : Type u} [Category.{v} C]

section

variable [Balanced C] [HasImages C] [HasEqualizers C] {A B X : C}

lemma imageSubobject_comp_of_epi (e : A ⟶ B) [Epi e] (m : B ⟶ X) :
    imageSubobject (e ≫ m) = imageSubobject m := by
  have : IsIso (image.preComp e m) := isIso_of_mono_of_epi _
  exact mk_eq_mk_of_comm _ _ (asIso (image.preComp e m)) (image.preComp_ι e m)

lemma epi_of_imageSubobject_comp_arrow_eq {T : Subobject X} (q : A ⟶ (T : C))
    (hq : imageSubobject (q ≫ T.arrow) = T) : Epi q := by
  have hfac : factorThruImageSubobject q ≫ (imageSubobject q).arrow = q :=
    imageSubobject_arrow_comp q
  have h₀ : imageSubobject (q ≫ T.arrow) =
      Subobject.mk ((imageSubobject q).arrow ≫ T.arrow) := by
    conv_lhs => rw [← hfac]
    rw [Category.assoc, imageSubobject_comp_of_epi, imageSubobject_mono]
  have h₁ : Subobject.mk ((imageSubobject q).arrow ≫ T.arrow) = Subobject.mk T.arrow := by
    rw [← h₀, hq, Subobject.mk_arrow]
  have h₂ : (Subobject.isoOfMkEqMk ((imageSubobject q).arrow ≫ T.arrow) T.arrow h₁).hom =
      (imageSubobject q).arrow := by
    rw [← cancel_mono T.arrow]
    simp
  have : IsIso (imageSubobject q).arrow :=
    h₂ ▸ (inferInstance :
      IsIso (Subobject.isoOfMkEqMk ((imageSubobject q).arrow ≫ T.arrow) T.arrow h₁).hom)
  rw [← hfac]
  infer_instance

end

end CategoryTheory.Limits

namespace CategoryTheory.Subobject

open Limits

variable {C : Type u} [Category.{v} C] {X Y : C}

theorem imageSubobject_le_iff (f : X ⟶ Y) [HasImage f] (T : Subobject Y) :
    imageSubobject f ≤ T ↔ T.Factors f := by
  rw [imageSubobject, mk_le_iff_factors]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [← image.fac f]
    exact factors_of_factors_right _ h
  · rw [← image.lift_fac (F' := { I := (T : C), m := T.arrow, e := T.factorThru f h })]
    exact factors_comp_arrow _

theorem imageSubobject_eq_mk [HasStrongEpiMonoFactorisations C] {I : C} (e : X ⟶ I) (i : I ⟶ Y)
    [StrongEpi e] [Mono i] : imageSubobject (e ≫ i) = mk i :=
  (mk_eq_mk_of_comm i (image.ι (e ≫ i)) (image.isoStrongEpiMono e i rfl) (by simp)).symm

variable [HasImages C]

theorem exists_obj_eq_imageSubobject (f : X ⟶ Y) (S : Subobject X) :
    («exists» f).obj S = imageSubobject (S.arrow ≫ f) :=
  le_antisymm ((exists_le_iff f S _).2 ((imageSubobject_le_iff _ _).1 le_rfl))
    ((imageSubobject_le_iff _ _).2 ((exists_le_iff f S _).1 le_rfl))

theorem exists_obj_top [HasEqualizers C] (f : X ⟶ Y) :
    («exists» f).obj ⊤ = imageSubobject f := by
  rw [exists_obj_eq_imageSubobject, imageSubobject_iso_comp]

end CategoryTheory.Subobject
end
end

/-! ### WeilConjectures.Mathlib.SetTheory.Cardinal.HasCardinalLT -/
section
section

universe w

lemma hasCardinalLT_finset {X : Type w} {κ : Cardinal.{w}} (hκ : Cardinal.aleph0 ≤ κ)
    (h : HasCardinalLT X κ) : HasCardinalLT (Finset X) κ := by
  rcases finite_or_infinite X with _ | hX
  · have : Fintype X := Fintype.ofFinite X
    exact hasCardinalLT_of_finite _ _ hκ
  · rw [hasCardinalLT_iff_cardinal_mk_lt] at h ⊢
    rwa [Cardinal.mk_finset_of_infinite]
end
end

/-! ### WeilConjectures.CategoryTheory.GrothendieckAbelian.CardinalGenerated -/
section
section

universe w v u

namespace CategoryTheory

open Limits

variable {C : Type u} [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{w} C]
  (G : C) (κ : Cardinal.{w})

def isCardinalGenerated (G : C) (κ : Cardinal.{w}) : ObjectProperty C :=
  fun X ↦ ∃ (ι : Type w) (_ : HasCardinalLT ι κ) (p : (∐ (fun (_ : ι) ↦ G)) ⟶ X), Epi p

lemma isCardinalGenerated_of_epi {X Y : C} (p : X ⟶ Y) [Epi p]
    (hX : isCardinalGenerated G κ X) : isCardinalGenerated G κ Y := by
  obtain ⟨ι, hι, q, hq⟩ := hX
  exact ⟨ι, hι, q ≫ p, epi_comp _ _⟩

instance : (isCardinalGenerated G κ).IsClosedUnderIsomorphisms where
  of_iso e hX := isCardinalGenerated_of_epi G κ e.hom hX

lemma isCardinalGenerated_of_hasCardinalLT_subobject (hG : IsSeparator G) {X : C}
    (hX : HasCardinalLT (Subobject X) κ) : isCardinalGenerated G κ X := by
  classical
  -- the subobjects of `X` which arise as the image of a morphism `G ⟶ X`
  let R : Type max u v := { T : Subobject X // ∃ f : G ⟶ X, imageSubobject f = T }
  have hR : HasCardinalLT R κ := hX.of_injective Subtype.val Subtype.val_injective
  have : Small.{w} R := hR.small
  choose g hg using fun (r : R) ↦ r.2
  refine ⟨Shrink.{w} R, (hasCardinalLT_iff_of_equiv (equivShrink.{w} R) κ).1 hR,
    Sigma.desc (fun s ↦ g ((equivShrink.{w} R).symm s)), ⟨fun {Z} u v huv ↦ ?_⟩⟩
  refine hG.def _ _ fun f ↦ ?_
  obtain ⟨s, hs⟩ : ∃ s, imageSubobject (g ((equivShrink.{w} R).symm s)) = imageSubobject f :=
    ⟨equivShrink.{w} R ⟨imageSubobject f, f, rfl⟩, by rw [Equiv.symm_apply_apply, hg]⟩
  have key : g ((equivShrink.{w} R).symm s) ≫ u = g ((equivShrink.{w} R).symm s) ≫ v := by
    simpa using Sigma.ι (fun (_ : Shrink.{w} R) ↦ G) s ≫= huv
  have h₁ : (imageSubobject f).arrow ≫ u = (imageSubobject f).arrow ≫ v := by
    rw [← hs, ← cancel_epi (factorThruImageSubobject (g ((equivShrink.{w} R).symm s))),
      ← Category.assoc, ← Category.assoc, imageSubobject_arrow_comp]
    exact key
  rw [← imageSubobject_arrow_comp f]
  simp only [Category.assoc, h₁]

lemma isCardinalGenerated_iSup [Fact κ.IsRegular] {X : C} {ι : Type w}
    (S : ι → Subobject X) (hι : HasCardinalLT ι κ)
    (hS : ∀ i, isCardinalGenerated G κ ((S i : C))) :
    isCardinalGenerated G κ ((⨆ i, S i : Subobject X) : C) := by
  choose α hα p hp using hS
  set T : Subobject X := ⨆ i, S i
  refine ⟨Σ (i : ι), α i, hasCardinalLT_sigma' α κ hι hα,
    Sigma.desc (fun x ↦ Sigma.ι (fun (_ : α x.1) ↦ G) x.2 ≫ p x.1 ≫
      Subobject.ofLE (S x.1) T (le_iSup S x.1)), ?_⟩
  refine epi_of_imageSubobject_comp_arrow_eq _ (le_antisymm (imageSubobject_le _ _ rfl) ?_)
  refine iSup_le fun i ↦ ?_
  have hcomp : Sigma.desc (fun (a : α i) ↦ Sigma.ι (fun (_ : Σ (i : ι), α i) ↦ G) ⟨i, a⟩) ≫
      (Sigma.desc (fun x ↦ Sigma.ι (fun (_ : α x.1) ↦ G) x.2 ≫ p x.1 ≫
        Subobject.ofLE (S x.1) T (le_iSup S x.1)) ≫ T.arrow) = p i ≫ (S i).arrow := by
    ext a
    simp
  calc S i = imageSubobject (S i).arrow := by rw [imageSubobject_mono, Subobject.mk_arrow]
    _ = imageSubobject (p i ≫ (S i).arrow) := (imageSubobject_comp_of_epi _ _).symm
    _ ≤ _ := by rw [← hcomp]; exact imageSubobject_comp_le _ _

lemma isCardinalGenerated_of_mono [Fact κ.IsRegular] (hκ : Cardinal.aleph0 < κ)
    (hG : IsSeparator G) (hsub : ∀ n : ℕ, HasCardinalLT (Subobject (∐ (fun (_ : Fin n) ↦ G))) κ)
    {X Y : C} (f : X ⟶ Y) [Mono f] (hY : isCardinalGenerated G κ Y) :
    isCardinalGenerated G κ X := by
  classical
  obtain ⟨ι, hι, p, hp⟩ := hY
  have := hp
  have : Epi (pullback.fst f p) := Abelian.epi_pullback_of_epi_g f p
  set M : Subobject (∐ fun (_ : ι) ↦ G) := Subobject.mk (pullback.snd f p)
  suffices h : isCardinalGenerated G κ ((M : C)) from
    isCardinalGenerated_of_epi G κ
      ((Subobject.underlyingIso (pullback.snd f p)).hom ≫ pullback.fst f p) h
  -- the directed family of the finite sub-coproducts of `∐ (fun (_ : ι) ↦ G)`
  let j : ∀ (s : Finset ι), (∐ fun (_ : { x : ι // x ∈ s }) ↦ G) ⟶ (∐ fun (_ : ι) ↦ G) :=
    fun s ↦ Sigma.desc (fun x ↦ Sigma.ι (fun (_ : ι) ↦ G) x.1)
  have hj : ∀ (s : Finset ι), IsSplitMono (j s) := fun s ↦
    ⟨⟨Sigma.desc (fun i ↦ if h : i ∈ s then
        Sigma.ι (fun (_ : { x : ι // x ∈ s }) ↦ G) ⟨i, h⟩ else 0), by ext x; simp [j, x.2]⟩⟩
  let F : Finset ι → Subobject (∐ fun (_ : ι) ↦ G) := fun s ↦ Subobject.mk (j s)
  have hFmono : Monotone F := fun s t hst ↦ Subobject.mk_le_mk_of_comm
    (Sigma.desc (fun x ↦ Sigma.ι (fun (_ : { y : ι // y ∈ t }) ↦ G) ⟨x.1, hst x.2⟩))
    (by ext x; simp [j])
  have hFtop : ⨆ (s : Finset ι), F s = ⊤ := by
    have : Epi (⨆ (s : Finset ι), F s).arrow := by
      refine ⟨fun {Z} u v huv ↦ ?_⟩
      ext i
      have hle : F {i} ≤ ⨆ (s : Finset ι), F s := le_iSup F {i}
      have key : Sigma.ι (fun (_ : ι) ↦ G) i =
          (Sigma.ι (fun (_ : { x : ι // x ∈ ({i} : Finset ι) }) ↦ G)
              ⟨i, Finset.mem_singleton_self i⟩ ≫
            (Subobject.underlyingIso (j {i})).inv ≫ Subobject.ofLE _ _ hle) ≫
              (⨆ (s : Finset ι), F s).arrow := by
        simp only [Category.assoc, Subobject.ofLE_arrow]
        rw [show (F {i}).arrow = (Subobject.mk (j {i})).arrow from rfl,
          Subobject.underlyingIso_arrow]
        simp [j]
      rw [key]
      simp only [Category.assoc, huv]
    have : IsIso (⨆ (s : Finset ι), F s).arrow := isIso_of_mono_of_epi _
    exact Subobject.eq_top_of_isIso_arrow _
  have : Nonempty (Finset ι) := ⟨∅⟩
  have hMeq : M = ⨆ (s : Finset ι), (M ⊓ F s) := by
    rw [← IsGrothendieckAbelian.inf_iSup_of_directed M F
      (fun s t ↦ ⟨s ∪ t, hFmono Finset.subset_union_left, hFmono Finset.subset_union_right⟩),
      hFtop, inf_top_eq]
  have hgen : ∀ (s : Finset ι), isCardinalGenerated G κ (((M ⊓ F s : Subobject _) : C)) := by
    intro s
    refine isCardinalGenerated_of_hasCardinalLT_subobject G κ hG
      (Subobject.hasCardinalLT_of_mono (hsub s.card)
        (Subobject.ofLE _ (F s) inf_le_right ≫ (Subobject.underlyingIso (j s)).hom ≫
          (Sigma.whiskerEquiv s.equivFin (fun _ ↦ Iso.refl G)).hom))
  have := isCardinalGenerated_iSup G κ (fun s ↦ M ⊓ F s) (hasCardinalLT_finset hκ.le hι) hgen
  rwa [← hMeq] at this

end CategoryTheory

namespace CochainComplex

open CategoryTheory Limits

variable {C : Type u} [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{w} C]
  (G : C) (κ : Cardinal.{w})

def degreewiseCardinalGenerated (G : C) (κ : Cardinal.{w}) :
    ObjectProperty (CochainComplex C ℤ) := fun T ↦ ∀ (n : ℤ), isCardinalGenerated G κ (T.X n)

lemma degreewiseCardinalGenerated_of_epi {T T' : CochainComplex C ℤ} (p : T ⟶ T')
    [Epi p] (hT : degreewiseCardinalGenerated G κ T) : degreewiseCardinalGenerated G κ T' :=
  fun n ↦ isCardinalGenerated_of_epi G κ (p.f n) (hT n)

end CochainComplex
end
end

/-! ### WeilConjectures.Mathlib.Algebra.Homology.Double -/
section
section

universe v u

open CategoryTheory Category Limits Opposite

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]
  {ι : Type*} (c : ComplexShape ι) [c.HasNoLoop] (X : C) (j : ι)

noncomputable def evalCompCoyonedaUnit :
    X ⟶ (evalCompCoyonedaCorepresentative c X j).X j :=
  (evalCompCoyonedaCorepresentable c X j).homEquiv (𝟙 _)

variable {c X j}

lemma evalCompCoyonedaUnit_comp {K : HomologicalComplex C c}
    (φ : evalCompCoyonedaCorepresentative c X j ⟶ K) :
    evalCompCoyonedaUnit c X j ≫ φ.f j =
      (evalCompCoyonedaCorepresentable c X j).homEquiv φ := by
  simpa [evalCompCoyonedaUnit] using
    ((evalCompCoyonedaCorepresentable c X j).homEquiv_comp φ (𝟙 _)).symm

lemma epi_f_homEquiv_symm {K : HomologicalComplex C c} (q : X ⟶ K.X j) [Epi q] :
    Epi (((evalCompCoyonedaCorepresentable c X j).homEquiv.symm q).f j) := by
  have h : evalCompCoyonedaUnit c X j ≫
      ((evalCompCoyonedaCorepresentable c X j).homEquiv.symm q).f j = q := by
    rw [evalCompCoyonedaUnit_comp, Equiv.apply_symm_apply]
  have : Epi (evalCompCoyonedaUnit c X j ≫
      ((evalCompCoyonedaCorepresentable c X j).homEquiv.symm q).f j) := by
    rw [h]; infer_instance
  exact epi_of_epi (evalCompCoyonedaUnit c X j) _

end HomologicalComplex
end
end

/-! ### WeilConjectures.Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms -/
section
section

universe v u

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

lemma isSplitMono_sigmaDesc_of_injective (X : C) {ι ι' : Type*} (f : ι → ι')
    (hf : Function.Injective f) [HasCoproduct (fun (_ : ι) ↦ X)]
    [HasCoproduct (fun (_ : ι') ↦ X)] :
    IsSplitMono (Sigma.desc (fun (i : ι) ↦ Sigma.ι (fun (_ : ι') ↦ X) (f i))) := by
  classical
  refine ⟨⟨Sigma.desc
    (fun s ↦ if h : ∃ i, f i = s then Sigma.ι (fun (_ : ι) ↦ X) h.choose else 0), ?_⟩⟩
  ext i
  have h : ∃ j, f j = f i := ⟨i, rfl⟩
  rw [← Category.assoc, Sigma.ι_desc, Sigma.ι_desc, dif_pos h, hf h.choose_spec,
    Category.comp_id]

lemma exists_epi_copower_of_injective (X : C) {ι ι' : Type*} (f : ι → ι')
    (hf : Function.Injective f) [HasCoproduct (fun (_ : ι) ↦ X)]
    [HasCoproduct (fun (_ : ι') ↦ X)] :
    ∃ (r : (∐ fun (_ : ι') ↦ X) ⟶ (∐ fun (_ : ι) ↦ X)), Epi r := by
  have := isSplitMono_sigmaDesc_of_injective X f hf
  refine ⟨retraction (Sigma.desc (fun (i : ι) ↦ Sigma.ι (fun (_ : ι') ↦ X) (f i))), ?_⟩
  have : IsSplitEpi (retraction (Sigma.desc
    (fun (i : ι) ↦ Sigma.ι (fun (_ : ι') ↦ X) (f i)))) := ⟨⟨_, IsSplitMono.id _⟩⟩
  infer_instance

@[simps hom]
noncomputable def Pi.isoOfIsZero {J : Type*} [DecidableEq J] (F : J → C) [HasProduct F] (j₀ : J)
    (hF : ∀ j, j ≠ j₀ → IsZero (F j)) : ∏ᶜ F ≅ F j₀ where
  hom := Pi.π F j₀
  inv := Pi.lift fun j ↦ if h : j = j₀ then eqToHom (by rw [h]) else 0
  hom_inv_id := by
    refine Pi.hom_ext _ _ fun j ↦ ?_
    by_cases h : j = j₀
    · subst h
      simp
    · exact (hF j h).eq_of_tgt _ _
  inv_hom_id := by simp

end CategoryTheory.Limits
end
end

/-! ### WeilConjectures.CategoryTheory.GrothendieckAbelian.GeneratingMonoQuasiIsos -/
section
section

universe w v u

namespace CochainComplex

open CategoryTheory Limits

variable {C : Type u} [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{w} C]
  (G : C) (κ : Cardinal.{w})

noncomputable def disk (G : C) (κ : Cardinal.{w}) (n : ℤ) : CochainComplex C ℤ :=
  HomologicalComplex.evalCompCoyonedaCorepresentative (ComplexShape.up ℤ)
    (∐ (fun (_ : κ.ord.ToType) ↦ G)) n

noncomputable def diskCopower (G : C) (κ : Cardinal.{w}) : CochainComplex C ℤ :=
  ∐ (fun (n : ℤ) ↦ disk G κ n)

structure GeneratingMonoQuasiIsosIndex (G : C) (κ : Cardinal.{w}) where
    V : Subobject (diskCopower G κ)
    K : Subobject (V : CochainComplex C ℤ)
    T : Subobject (cokernel K.arrow)
    quasiIso : QuasiIso T.arrow

def generatingMonoQuasiIsos (G : C) (κ : Cardinal.{w}) :
    MorphismProperty (CochainComplex C ℤ) :=
  MorphismProperty.ofHoms (fun (p : GeneratingMonoQuasiIsosIndex G κ) ↦ p.T.arrow)

@[simps]
def generatingMonoQuasiIsosIndexEquiv :
    GeneratingMonoQuasiIsosIndex G κ ≃
      Σ (V : Subobject (diskCopower G κ)) (K : Subobject (V : CochainComplex C ℤ)),
        { T : Subobject (cokernel K.arrow) // QuasiIso T.arrow } where
  toFun p := ⟨p.V, p.K, p.T, p.quasiIso⟩
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance small_generatingMonoQuasiIsosIndex : Small.{w} (GeneratingMonoQuasiIsosIndex G κ) :=
  small_of_injective (generatingMonoQuasiIsosIndexEquiv G κ).injective

instance isSmall_generatingMonoQuasiIsos :
    MorphismProperty.IsSmall.{w} (generatingMonoQuasiIsos G κ) := by
  dsimp only [generatingMonoQuasiIsos]
  infer_instance

lemma generatingMonoQuasiIsos_le :
    generatingMonoQuasiIsos G κ ≤
      MorphismProperty.monomorphisms (CochainComplex C ℤ) ⊓
        HomologicalComplex.quasiIso C (ComplexShape.up ℤ) := by
  rintro _ _ _ ⟨p⟩
  exact ⟨inferInstanceAs (Mono _), p.quasiIso⟩

section

variable {G κ}

lemma exists_epi_diskCopower {T : CochainComplex C ℤ}
    (hT : degreewiseCardinalGenerated G κ T) :
    ∃ (p : diskCopower G κ ⟶ T), Epi p := by
  -- in each degree `n`, the `κ`-fold copower of `G` surjects onto `T.X n`
  have H : ∀ (n : ℤ), ∃ (q : (∐ fun (_ : κ.ord.ToType) ↦ G) ⟶ T.X n), Epi q := by
    intro n
    obtain ⟨ι, hι, q, hq⟩ := hT n
    have hle : Cardinal.mk ι ≤ Cardinal.mk κ.ord.ToType := by
      rw [Cardinal.mk_ord_toType]
      exact ((hasCardinalLT_iff_cardinal_mk_lt ι κ).1 hι).le
    obtain ⟨e⟩ := (Cardinal.le_def _ _).1 hle
    obtain ⟨r, hr⟩ := exists_epi_copower_of_injective G e e.injective
    exact ⟨r ≫ q, epi_comp _ _⟩
  choose q hq using H
  -- by corepresentability, `q n` is the degree `n` part of a morphism `disk G κ n ⟶ T`
  let φ : ∀ (n : ℤ), disk G κ n ⟶ T := fun n ↦
    (HomologicalComplex.evalCompCoyonedaCorepresentable (ComplexShape.up ℤ) _ n).homEquiv.symm
      (q n)
  have hφ : ∀ (n : ℤ), Epi ((φ n).f n) := fun n ↦
    HomologicalComplex.epi_f_homEquiv_symm (q n)
  refine ⟨Sigma.desc φ, HomologicalComplex.epi_of_epi_f _ (fun n ↦ ?_)⟩
  exact epi_of_epi_fac (HomologicalComplex.congr_hom (Sigma.ι_desc φ n) n)

lemma exists_epi_from_subobject_diskCopower {T : CochainComplex C ℤ}
    (hT : degreewiseCardinalGenerated G κ T) :
    ∃ (V : Subobject (diskCopower G κ)) (p : (V : CochainComplex C ℤ) ⟶ T), Epi p := by
  obtain ⟨p, hp⟩ := exists_epi_diskCopower hT
  have : IsIso (⊤ : Subobject (diskCopower G κ)).arrow :=
    (Subobject.isIso_arrow_iff_eq_top ⊤).2 rfl
  exact ⟨⊤, (⊤ : Subobject (diskCopower G κ)).arrow ≫ p, epi_comp _ _⟩

lemma generatingMonoQuasiIsos_isoClosure {T₀ T : CochainComplex C ℤ} (i : T₀ ⟶ T)
    [Mono i] [QuasiIso i] (hT : degreewiseCardinalGenerated G κ T) :
    (generatingMonoQuasiIsos G κ).isoClosure i := by
  obtain ⟨V, p, hp⟩ := exists_epi_from_subobject_diskCopower hT
  -- `T` is the quotient of `V` by the kernel of `p`
  have hcomm : (kernelSubobject p).arrow ≫ p = 0 := kernelSubobject_arrow_comp p
  have hlim : IsLimit (KernelFork.ofι (kernelSubobject p).arrow hcomm) :=
    IsLimit.ofIsoLimit (kernelIsKernel p) (Fork.ext (kernelSubobjectIso p).symm (by simp))
  let ψ : cokernel (kernelSubobject p).arrow ≅ T :=
    IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel _)
      (Abelian.epiIsCokernelOfKernel _ hlim)
  -- we transport `T₀` to a subobject of that quotient
  have hqi : QuasiIso (Subobject.mk (i ≫ ψ.inv)).arrow := by
    rw [← Subobject.underlyingIso_hom_comp_eq_mk (i ≫ ψ.inv)]
    infer_instance
  have hmem : generatingMonoQuasiIsos G κ (Subobject.mk (i ≫ ψ.inv)).arrow :=
    ⟨(⟨V, kernelSubobject p, Subobject.mk (i ≫ ψ.inv), hqi⟩ : GeneratingMonoQuasiIsosIndex G κ)⟩
  have earr : Arrow.mk i ≅ Arrow.mk (Subobject.mk (i ≫ ψ.inv)).arrow :=
    Arrow.isoMk (Subobject.underlyingIso (i ≫ ψ.inv)).symm ψ.symm
      (Subobject.underlyingIso_arrow (i ≫ ψ.inv))
  exact (MorphismProperty.arrow_mk_iso_iff _ earr).2
    ((generatingMonoQuasiIsos G κ).le_isoClosure _ hmem)

end

end CochainComplex
end
end

/-! ### WeilConjectures.CategoryTheory.GrothendieckAbelian.SerpeCardinal -/
section
section

universe w v u

namespace CochainComplex

open CategoryTheory Limits

variable {C : Type u} [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{w} C]

variable (C) in
private def serpeFamily : Option (ULift.{w} ℕ) → Type w
  | none => ULift.{w} ℕ
  | some n => Shrink.{w} (Subobject (∐ (fun (_ : Fin n.down) ↦ separator C)))

variable (C) in
private lemma exists_serpeCardinal :
    ∃ (κ : Cardinal.{w}), κ.IsRegular ∧ Cardinal.aleph0 < κ ∧
      ∀ (n : ℕ), HasCardinalLT (Subobject (∐ (fun (_ : Fin n) ↦ separator C))) κ := by
  obtain ⟨κ, hκ, h⟩ := HasCardinalLT.exists_regular_cardinal_forall.{w} (serpeFamily.{w} C)
  refine ⟨κ, hκ, ?_, fun n ↦ ?_⟩
  · have h₀ : HasCardinalLT (ULift.{w} ℕ) κ := h none
    rw [hasCardinalLT_iff_cardinal_mk_lt] at h₀
    simpa using h₀
  · rw [hasCardinalLT_iff_of_equiv (equivShrink.{w} _)]
    exact h (some (ULift.up n))

variable (C) in
@[no_expose] noncomputable def serpeCardinal : Cardinal.{w} :=
  (exists_serpeCardinal.{w} C).choose

variable (C) in
theorem fact_isRegular_serpeCardinal : Fact (serpeCardinal.{w} C).IsRegular :=
  ⟨(exists_serpeCardinal.{w} C).choose_spec.1⟩

variable (C) in
lemma aleph0_lt_serpeCardinal : Cardinal.aleph0 < serpeCardinal.{w} C :=
  (exists_serpeCardinal.{w} C).choose_spec.2.1

variable (C) in
lemma hasCardinalLT_subobject_serpeCardinal (n : ℕ) :
    HasCardinalLT (Subobject (∐ (fun (_ : Fin n) ↦ separator C))) (serpeCardinal.{w} C) :=
  (exists_serpeCardinal.{w} C).choose_spec.2.2 n

variable (C) in
noncomputable def serpeGeneratingSet : MorphismProperty (CochainComplex C ℤ) :=
  generatingMonoQuasiIsos (separator C) (serpeCardinal.{w} C)

variable (C) in
lemma serpeGeneratingSet_le :
    serpeGeneratingSet C ≤ MorphismProperty.monomorphisms (CochainComplex C ℤ) ⊓
      HomologicalComplex.quasiIso C (ComplexShape.up ℤ) := by
  dsimp only [serpeGeneratingSet]
  exact generatingMonoQuasiIsos_le _ _

end CochainComplex
end
end

/-! ### WeilConjectures.CategoryTheory.GrothendieckAbelian.CardinalGeneratedCover -/
section
section

universe w v u

namespace CategoryTheory

open Limits

variable {C : Type u} [Category.{v} C] [Abelian C]

section Image

variable {A X Y : C}

private lemma imageSubobject_eq_top_of_epi (f : X ⟶ Y) [Epi f] : imageSubobject f = ⊤ := by
  have : Epi (image.ι f) := epi_of_epi_fac (image.fac f)
  exact (Subobject.epi_iff_mk_eq_top (image.ι f)).1 this

private lemma epi_of_imageSubobject_eq_top (f : X ⟶ Y) (hf : imageSubobject f = ⊤) : Epi f := by
  have : IsIso (imageSubobject f).arrow := (Subobject.isIso_arrow_iff_eq_top _).2 hf
  rw [← imageSubobject_arrow_comp f]
  infer_instance

private lemma exists_obj_eq_imageSubobject (p : X ⟶ Y) (S : Subobject X) :
    (Subobject.«exists» p).obj S = imageSubobject (S.arrow ≫ p) :=
  Subobject.exists_obj_eq_mk p S (factorThruImage _) (image.ι _) (image.fac _)

private lemma exists_obj_imageSubobject (f : A ⟶ X) (p : X ⟶ Y) :
    (Subobject.«exists» p).obj (imageSubobject f) = imageSubobject (f ≫ p) := by
  have h : factorThruImageSubobject f ≫ ((imageSubobject f).arrow ≫ p) = f ≫ p := by
    rw [← Category.assoc, imageSubobject_arrow_comp]
  rw [exists_obj_eq_imageSubobject, ← h, imageSubobject_comp_of_epi (factorThruImageSubobject f)]

variable [IsGrothendieckAbelian.{w} C]

private lemma imageSubobject_sigmaDesc {ι : Type w} (f : ι → (A ⟶ X)) :
    imageSubobject (Sigma.desc f) = ⨆ i, imageSubobject (f i) := by
  refine le_antisymm (imageSubobject_le _ (Sigma.desc (fun i ↦ factorThruImageSubobject (f i) ≫
    Subobject.ofLE _ _ (le_iSup (fun i ↦ imageSubobject (f i)) i))) ?_) (iSup_le fun i ↦ ?_)
  · ext i
    simp
  · simpa using imageSubobject_comp_le (Sigma.ι (fun (_ : ι) ↦ A) i) (Sigma.desc f)

end Image

variable [IsGrothendieckAbelian.{w} C] (G : C) (κ : Cardinal.{w})

private lemma exists_epi_comp_of_epi (hG : IsSeparator G)
    (hsubG : HasCardinalLT (Subobject G) κ) {E : C} (e : E ⟶ G) [Epi e] :
    ∃ (ι : Type w) (_ : HasCardinalLT ι κ) (ε : (∐ fun (_ : ι) ↦ G) ⟶ E), Epi (ε ≫ e) := by
  classical
  -- the subobjects of `G` which arise as the image of a composition `G ⟶ E ⟶ G`
  let R : Type max u v := { S : Subobject G // ∃ h : G ⟶ E, imageSubobject (h ≫ e) = S }
  have hR : HasCardinalLT R κ := hsubG.of_injective Subtype.val Subtype.val_injective
  have : Small.{w} R := hR.small
  choose hh hhe using fun (r : R) ↦ r.2
  refine ⟨Shrink.{w} R, (hasCardinalLT_iff_of_equiv (equivShrink.{w} R) κ).1 hR,
    Sigma.desc (fun s ↦ hh ((equivShrink.{w} R).symm s)), epi_of_imageSubobject_eq_top _ ?_⟩
  have hcomp : Sigma.desc (fun s ↦ hh ((equivShrink.{w} R).symm s)) ≫ e =
      Sigma.desc (fun s ↦ hh ((equivShrink.{w} R).symm s) ≫ e) := by
    ext s
    simp
  -- the images in `G` of all the morphisms `G ⟶ E` already join to the whole of `G`
  have htop : ⨆ (h : G ⟶ E), imageSubobject (h ≫ e) = ⊤ := by
    have h₁ : ∀ (h : G ⟶ E), imageSubobject (h ≫ e) =
        (Subobject.«exists» e).obj (imageSubobject h) :=
      fun h ↦ (exists_obj_imageSubobject h e).symm
    simp only [h₁]
    rw [← Subobject.exists_obj_iSup, iSup_imageSubobject_eq_top_of_isSeparator G hG E,
      exists_obj_eq_imageSubobject]
    exact imageSubobject_eq_top_of_epi _
  rw [hcomp, imageSubobject_sigmaDesc]
  refine le_antisymm le_top ?_
  rw [← htop]
  refine iSup_le fun h ↦ le_iSup_of_le (equivShrink.{w} R ⟨_, h, rfl⟩) (le_of_eq ?_)
  rw [Equiv.symm_apply_apply, hhe]

private lemma exists_isCardinalGenerated_subobject_imageSubobject (hG : IsSeparator G)
    (hsubG : HasCardinalLT (Subobject G) κ) {X Y : C} (p : X ⟶ Y) [Epi p] (g : G ⟶ Y) :
    ∃ (W : Subobject X), isCardinalGenerated G κ (W : C) ∧
      (Subobject.«exists» p).obj W = imageSubobject g := by
  obtain ⟨ι, hι, ε, hε⟩ := exists_epi_comp_of_epi G κ hG hsubG (pullback.snd p g)
  refine ⟨imageSubobject (ε ≫ pullback.fst p g),
    isCardinalGenerated_of_epi G κ (factorThruImageSubobject (ε ≫ pullback.fst p g))
      ⟨ι, hι, 𝟙 _, inferInstance⟩, ?_⟩
  rw [exists_obj_imageSubobject, Category.assoc, pullback.condition, ← Category.assoc,
    imageSubobject_comp_of_epi]

set_option linter.unusedVariables false in
lemma exists_isCardinalGenerated_subobject_of_epi [Fact κ.IsRegular]
    (hκ : Cardinal.aleph0 < κ) (hG : IsSeparator G)
    (hsub : ∀ n : ℕ, HasCardinalLT (Subobject (∐ (fun (_ : Fin n) ↦ G))) κ)
    {X Y : C} (p : X ⟶ Y) [Epi p] (V : Subobject Y)
    (hV : isCardinalGenerated G κ (V : C)) :
    ∃ (W : Subobject X), isCardinalGenerated G κ (W : C) ∧
      (Subobject.«exists» p).obj W = V := by
  classical
  have hsubG : HasCardinalLT (Subobject G) κ := by
    have : IsSplitMono (Sigma.ι (fun (_ : Fin 1) ↦ G) 0) :=
      ⟨⟨Sigma.desc (fun _ ↦ 𝟙 G), by simp⟩⟩
    exact Subobject.hasCardinalLT_of_mono (hsub 1) (Sigma.ι (fun (_ : Fin 1) ↦ G) 0)
  obtain ⟨ι, hι, q, hq⟩ := hV
  choose W hW hWe using fun (i : ι) ↦ exists_isCardinalGenerated_subobject_imageSubobject
    G κ hG hsubG p (Sigma.ι (fun (_ : ι) ↦ G) i ≫ q ≫ V.arrow)
  refine ⟨⨆ i, W i, isCardinalGenerated_iSup G κ W hι hW, ?_⟩
  have hdesc : Sigma.desc (fun (i : ι) ↦ Sigma.ι (fun (_ : ι) ↦ G) i ≫ q ≫ V.arrow) =
      q ≫ V.arrow := by
    ext i
    simp
  rw [Subobject.exists_obj_iSup]
  simp only [hWe]
  rw [← imageSubobject_sigmaDesc, hdesc, imageSubobject_comp_of_epi, imageSubobject_mono,
    Subobject.mk_arrow]

end CategoryTheory
end
end

/-! ### WeilConjectures.CategoryTheory.GrothendieckAbelian.Subcomplex -/
section
universe w v u

section

namespace HomologicalComplex

open CategoryTheory Limits Subobject

variable {C : Type u} [Category.{v} C] [Abelian C]

section Eval

variable (K : CochainComplex C ℤ) (n : ℤ)

noncomputable def monoOverEval : MonoOver K ⥤ MonoOver (K.X n) :=
  MonoOver.lift (Over.post (HomologicalComplex.eval C (ComplexShape.up ℤ) n))
    (fun f => by
      have := f.property
      exact inferInstanceAs (Mono (f.obj.hom.f n)))

noncomputable def subobjectEvalFunctor : Subobject K ⥤ Subobject (K.X n) :=
  Subobject.lower (monoOverEval K n)

noncomputable def subobjectEval : Subobject K → Subobject (K.X n) :=
  (subobjectEvalFunctor K n).obj

@[simp]
lemma subobjectEval_mk {L : CochainComplex C ℤ} (i : L ⟶ K) [Mono i] :
    subobjectEval K n (Subobject.mk i) = Subobject.mk (i.f n) :=
  rfl

lemma subobjectEval_eq_mk (S : Subobject K) :
    subobjectEval K n S = Subobject.mk (S.arrow.f n) := by
  simpa using subobjectEval_mk K n S.arrow

lemma monotone_subobjectEval : Monotone (subobjectEval K n) :=
  (subobjectEvalFunctor K n).monotone

variable {K n}

noncomputable def subobjectEvalUnderlyingIso (S : Subobject K) :
    ((subobjectEval K n S : C)) ≅ (S : CochainComplex C ℤ).X n :=
  eqToIso (congrArg (fun T : Subobject (K.X n) => (T : C)) (subobjectEval_eq_mk K n S)) ≪≫
    Subobject.underlyingIso _

@[reassoc (attr := simp)]
lemma subobjectEvalUnderlyingIso_hom_comp_arrow (S : Subobject K) :
    (subobjectEvalUnderlyingIso S).hom ≫ S.arrow.f n = (subobjectEval K n S).arrow := by
  rw [subobjectEvalUnderlyingIso, Iso.trans_hom, Category.assoc,
    underlyingIso_hom_comp_eq_mk, eqToIso.hom]
  exact Subobject.arrow_congr _ _ (subobjectEval_eq_mk K n S)

lemma le_iff_forall_subobjectEval_le (S T : Subobject K) :
    S ≤ T ↔ ∀ n, subobjectEval K n S ≤ subobjectEval K n T := by
  refine ⟨fun h n => monotone_subobjectEval K n h, fun h => ?_⟩
  have key : ∀ n, ∃ g : (S : CochainComplex C ℤ).X n ⟶ (T : CochainComplex C ℤ).X n,
      g ≫ T.arrow.f n = S.arrow.f n := fun n => by
    have hfac : (Subobject.mk (T.arrow.f n)).Factors (S.arrow.f n) := by
      rw [← mk_le_iff_factors, ← subobjectEval_eq_mk, ← subobjectEval_eq_mk]
      exact h n
    exact ⟨(Subobject.mk (T.arrow.f n)).factorThru _ hfac ≫ (underlyingIso (T.arrow.f n)).hom,
      by simp⟩
  choose g hg using key
  refine Subobject.le_of_comm { f := g, comm' := fun i j _ => ?_ } (by ext n; exact hg n)
  rw [← cancel_mono (T.arrow.f j), Category.assoc, ← (T.arrow).comm i j, ← Category.assoc,
    hg i, (S.arrow).comm i j, Category.assoc, hg j]

lemma subobjectEval_injective :
    Function.Injective (fun (S : Subobject K) (n : ℤ) => subobjectEval K n S) := by
  intro S T h
  exact le_antisymm ((le_iff_forall_subobjectEval_le S T).2 (fun n => (congrFun h n).le))
    ((le_iff_forall_subobjectEval_le T S).2 (fun n => (congrFun h n).ge))

lemma exists_subobjectEval_le (S : Subobject K) (i j : ℤ) :
    (Subobject.«exists» (K.d i j)).obj (subobjectEval K i S) ≤ subobjectEval K j S := by
  rw [exists_le_iff, subobjectEval_eq_mk, subobjectEval_eq_mk, ← underlyingIso_hom_comp_eq_mk,
    Category.assoc, (S.arrow).comm i j, ← Category.assoc]
  exact factors_of_factors_right _ (mk_factors_self _)

end Eval

section OfDegreewise

variable (K : CochainComplex C ℤ) (W : ∀ n : ℤ, Subobject (K.X n))
  (hW : ∀ i j, (Subobject.«exists» (K.d i j)).obj (W i) ≤ W j)

@[simps]
noncomputable def ofDegreewiseSubobjects : CochainComplex C ℤ where
  X n := (W n : C)
  d i j := (W j).factorThru ((W i).arrow ≫ K.d i j) ((exists_le_iff _ _ _).1 (hW i j))
  shape i j h := by
    rw [← cancel_mono (W j).arrow, factorThru_arrow, zero_comp, K.shape i j h, comp_zero]
  d_comp_d' i j k _ _ := by
    rw [← cancel_mono (W k).arrow, Category.assoc, factorThru_arrow, ← Category.assoc,
      factorThru_arrow, Category.assoc, K.d_comp_d, comp_zero, zero_comp]

noncomputable def ofDegreewiseSubobjectsι : ofDegreewiseSubobjects K W hW ⟶ K where
  f n := (W n).arrow
  comm' _ _ _ := by simp

@[simp]
lemma ofDegreewiseSubobjectsι_f (n : ℤ) : (ofDegreewiseSubobjectsι K W hW).f n = (W n).arrow := rfl

instance : Mono (ofDegreewiseSubobjectsι K W hW) :=
  mono_of_mono_f _ (fun n => inferInstanceAs (Mono (W n).arrow))

noncomputable def subcomplexOfDegreewise : Subobject K :=
  Subobject.mk (ofDegreewiseSubobjectsι K W hW)

@[simp]
lemma subobjectEval_subcomplexOfDegreewise (n : ℤ) :
    subobjectEval K n (subcomplexOfDegreewise K W hW) = W n := by
  rw [subcomplexOfDegreewise, subobjectEval_mk]
  exact Subobject.mk_arrow (W n)

lemma subcomplexOfDegreewise_le_iff (S : Subobject K) :
    subcomplexOfDegreewise K W hW ≤ S ↔ ∀ n, W n ≤ subobjectEval K n S := by
  rw [le_iff_forall_subobjectEval_le]
  simp

lemma le_subcomplexOfDegreewise_iff (S : Subobject K) :
    S ≤ subcomplexOfDegreewise K W hW ↔ ∀ n, subobjectEval K n S ≤ W n := by
  rw [le_iff_forall_subobjectEval_le]
  simp

end OfDegreewise

section Lattice

variable (K : CochainComplex C ℤ)

lemma subobjectEval_sup (S T : Subobject K) (n : ℤ) :
    subobjectEval K n (S ⊔ T) = subobjectEval K n S ⊔ subobjectEval K n T := by
  have hW : ∀ i j, (Subobject.«exists» (K.d i j)).obj
      (subobjectEval K i S ⊔ subobjectEval K i T) ≤
      subobjectEval K j S ⊔ subobjectEval K j T := fun i j => by
    rw [exists_obj_sup]
    exact sup_le_sup (exists_subobjectEval_le S i j) (exists_subobjectEval_le T i j)
  have h : subcomplexOfDegreewise K _ hW = S ⊔ T :=
    le_antisymm ((subcomplexOfDegreewise_le_iff K _ hW (S ⊔ T)).2 (fun m =>
        sup_le (monotone_subobjectEval K m le_sup_left)
          (monotone_subobjectEval K m le_sup_right)))
      (sup_le ((le_subcomplexOfDegreewise_iff K _ hW S).2 (fun _ => le_sup_left))
        ((le_subcomplexOfDegreewise_iff K _ hW T).2 (fun _ => le_sup_right)))
  rw [← h, subobjectEval_subcomplexOfDegreewise]

variable [IsGrothendieckAbelian.{w} C]

lemma subobjectEval_iSup {ι : Type*} (S : ι → Subobject K) (n : ℤ) :
    subobjectEval K n (⨆ a, S a) = ⨆ a, subobjectEval K n (S a) := by
  have hW : ∀ i j, (Subobject.«exists» (K.d i j)).obj (⨆ a, subobjectEval K i (S a)) ≤
      ⨆ a, subobjectEval K j (S a) := fun i j => by
    rw [exists_obj_iSup]
    exact iSup_le (fun a =>
      (exists_subobjectEval_le (S a) i j).trans (le_iSup (fun b => subobjectEval K j (S b)) a))
  have h : subcomplexOfDegreewise K _ hW = ⨆ a, S a :=
    le_antisymm ((subcomplexOfDegreewise_le_iff K _ hW _).2 (fun m =>
        iSup_le (fun a => monotone_subobjectEval K m (le_iSup S a))))
      (iSup_le (fun a => (le_subcomplexOfDegreewise_iff K _ hW (S a)).2
        (fun m => le_iSup (fun b => subobjectEval K m (S b)) a)))
  rw [← h, subobjectEval_subcomplexOfDegreewise]

end Lattice

section Functoriality

variable {K L : CochainComplex C ℤ} (φ : K ⟶ L)

lemma subobjectEval_imageSubobject (n : ℤ) :
    subobjectEval L n (imageSubobject φ) = imageSubobject (φ.f n) := by
  have := strongEpi_of_epi ((factorThruImage φ).f n)
  rw [show φ.f n = (factorThruImage φ).f n ≫ (image.ι φ).f n by
    rw [← HomologicalComplex.comp_f, image.fac], imageSubobject_eq_mk]
  exact subobjectEval_mk L n (image.ι φ)

lemma subobjectEval_exists (S : Subobject K) (n : ℤ) :
    subobjectEval L n ((Subobject.«exists» φ).obj S) =
      (Subobject.«exists» (φ.f n)).obj (subobjectEval K n S) := by
  rw [Subobject.exists_obj_eq_imageSubobject, Subobject.exists_obj_eq_imageSubobject, subobjectEval_imageSubobject,
    HomologicalComplex.comp_f]
  conv_rhs => rw [← subobjectEvalUnderlyingIso_hom_comp_arrow S, Category.assoc,
    imageSubobject_iso_comp]

end Functoriality

section Closure

variable (K : CochainComplex C ℤ) (W : ∀ n : ℤ, Subobject (K.X n))

lemma exists_sup_exists_le (i j : ℤ) :
    (Subobject.«exists» (K.d i j)).obj
        (W i ⊔ (Subobject.«exists» (K.d (i - 1) i)).obj (W (i - 1))) ≤
      W j ⊔ (Subobject.«exists» (K.d (j - 1) j)).obj (W (j - 1)) := by
  rw [exists_obj_sup]
  refine sup_le ?_ ?_
  · by_cases h : i + 1 = j
    · refine le_trans (le_of_eq ?_) le_sup_right
      obtain rfl : j - 1 = i := by omega
      rfl
    · have hd : K.d i j = 0 := K.shape i j (by simpa using h)
      exact (exists_le_iff _ _ _).2 (by rw [hd, comp_zero]; exact factors_zero)
  · rw [exists_obj_comp]
    exact (exists_le_iff _ _ _).2 (by rw [K.d_comp_d, comp_zero]; exact factors_zero)

noncomputable def subcomplexClosure : Subobject K :=
  subcomplexOfDegreewise K
    (fun n => W n ⊔ (Subobject.«exists» (K.d (n - 1) n)).obj (W (n - 1)))
    (exists_sup_exists_le K W)

@[simp]
lemma subobjectEval_subcomplexClosure (n : ℤ) :
    subobjectEval K n (subcomplexClosure K W) =
      W n ⊔ (Subobject.«exists» (K.d (n - 1) n)).obj (W (n - 1)) :=
  subobjectEval_subcomplexOfDegreewise K _ (exists_sup_exists_le K W) n

lemma le_subcomplexClosure (n : ℤ) : W n ≤ subobjectEval K n (subcomplexClosure K W) := by
  rw [subobjectEval_subcomplexClosure]
  exact le_sup_left

end Closure

section ExactAt

variable (K : CochainComplex C ℤ) (S : Subobject K) (n : ℤ)

lemma map_kernelSubobject_eq_inf :
    (Subobject.map (S.arrow.f n)).obj
        (kernelSubobject ((S : CochainComplex C ℤ).d n (n + 1))) =
      subobjectEval K n S ⊓ kernelSubobject (K.d n (n + 1)) := by
  rw [map_obj_eq_mk, subobjectEval_eq_mk]
  refine le_antisymm (le_inf (mk_le_mk_of_comm _ rfl) ((mk_le_iff_factors _ _).2 ?_)) ?_
  · refine kernelSubobject_factors _ _ ?_
    rw [Category.assoc, (S.arrow).comm n (n + 1), ← Category.assoc,
      kernelSubobject_arrow_comp, zero_comp]
  · obtain ⟨v, hv⟩ : ∃ v : ((Subobject.mk (S.arrow.f n) ⊓ kernelSubobject (K.d n (n + 1)) :
        Subobject (K.X n)) : C) ⟶ (S : CochainComplex C ℤ).X n, v ≫ S.arrow.f n =
          (Subobject.mk (S.arrow.f n) ⊓ kernelSubobject (K.d n (n + 1))).arrow :=
      ⟨(Subobject.mk (S.arrow.f n)).factorThru _ (inf_arrow_factors_left _ _) ≫
        (underlyingIso (S.arrow.f n)).hom, by
          rw [Category.assoc, underlyingIso_hom_comp_eq_mk, factorThru_arrow]⟩
    have h₂ : (Subobject.mk (S.arrow.f n) ⊓ kernelSubobject (K.d n (n + 1))).arrow ≫
        K.d n (n + 1) = 0 := by
      rw [← factorThru_arrow _ _ (inf_arrow_factors_right (Subobject.mk (S.arrow.f n))
        (kernelSubobject (K.d n (n + 1)))), Category.assoc, kernelSubobject_arrow_comp, comp_zero]
    have h₃ : v ≫ (S : CochainComplex C ℤ).d n (n + 1) = 0 := by
      rw [← cancel_mono (S.arrow.f (n + 1)), Category.assoc, ← (S.arrow).comm n (n + 1),
        ← Category.assoc, hv, h₂, zero_comp]
    exact Subobject.le_mk_of_comm (factorThruKernelSubobject _ v h₃)
      (by rw [← Category.assoc, factorThruKernelSubobject_comp_arrow, hv])

lemma map_imageSubobject_eq_exists :
    (Subobject.map (S.arrow.f n)).obj
        (imageSubobject ((S : CochainComplex C ℤ).d (n - 1) n)) =
      (Subobject.«exists» (K.d (n - 1) n)).obj (subobjectEval K (n - 1) S) := by
  rw [← exists_iso_map (S.arrow.f n), ← exists_obj_top ((S : CochainComplex C ℤ).d (n - 1) n),
    exists_obj_comp, ← (S.arrow).comm (n - 1) n, ← exists_obj_comp,
    exists_iso_map (S.arrow.f (n - 1)), Subobject.map_top, subobjectEval_eq_mk]

lemma exactAt_subobject_iff :
    (S : CochainComplex C ℤ).ExactAt n ↔
      subobjectEval K n S ⊓ kernelSubobject (K.d n (n + 1)) ≤
        (Subobject.«exists» (K.d (n - 1) n)).obj (subobjectEval K (n - 1) S) := by
  rw [exactAt_iff' _ (n - 1) n (n + 1) (by simp) (by simp),
    ShortComplex.exact_iff_image_eq_kernel]
  simp only [shortComplexFunctor'_obj_f, shortComplexFunctor'_obj_g]
  rw [eq_comm, le_antisymm_iff, and_iff_left
    (image_le_kernel _ _ ((S : CochainComplex C ℤ).d_comp_d _ _ _)),
    ← map_obj_le_map_obj_iff (S.arrow.f n), map_kernelSubobject_eq_inf,
    map_imageSubobject_eq_exists]

lemma acyclic_subobject_iff :
    (S : CochainComplex C ℤ).Acyclic ↔ ∀ n : ℤ,
      subobjectEval K n S ⊓ kernelSubobject (K.d n (n + 1)) ≤
        (Subobject.«exists» (K.d (n - 1) n)).obj (subobjectEval K (n - 1) S) :=
  forall_congr' (fun n => exactAt_subobject_iff K S n)

end ExactAt

end HomologicalComplex
end
end

/-! ### WeilConjectures.CategoryTheory.GrothendieckAbelian.AcyclicSwallowing -/
section
section

universe w v u

namespace CategoryTheory

open Limits

variable {C : Type u} [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{w} C]
  (G : C) (κ : Cardinal.{w})

section Sup

private lemma isCardinalGenerated_sup [Fact κ.IsRegular] {X : C} (S T : Subobject X)
    (hS : isCardinalGenerated G κ (S : C)) (hT : isCardinalGenerated G κ (T : C)) :
    isCardinalGenerated G κ ((S ⊔ T : Subobject X) : C) := by
  have h : ⨆ (b : ULift.{w} Bool), (cond b.down S T) = S ⊔ T := by
    refine le_antisymm (iSup_le ?_) (sup_le (le_iSup_of_le ⟨true⟩ le_rfl)
      (le_iSup_of_le ⟨false⟩ le_rfl))
    rintro ⟨(_ | _)⟩
    · exact le_sup_right
    · exact le_sup_left
  rw [← h]
  refine isCardinalGenerated_iSup G κ _
    (hasCardinalLT_of_finite _ _ (Fact.out (p := κ.IsRegular)).aleph0_le) ?_
  rintro ⟨(_ | _)⟩
  · exact hT
  · exact hS

end Sup

section Cover

variable {X Y : C}

omit [IsGrothendieckAbelian.{w} C] in
private lemma exists_obj_eq_map_obj (m : X ⟶ Y) [Mono m] (S : Subobject X) :
    (Subobject.«exists» m).obj S = (Subobject.map m).obj S := by
  rw [Subobject.exists_obj_eq_imageSubobject, Subobject.map_obj_eq_mk, imageSubobject_mono]

omit [IsGrothendieckAbelian.{w} C] in
private lemma exists_subobject_of_le (I Z : Subobject Y) (h : Z ≤ I) :
    ∃ Z' : Subobject (I : C), (Subobject.«exists» I.arrow).obj Z' = Z ∧
      Nonempty ((Z : C) ≅ (Z' : C)) := by
  refine ⟨(Subobject.pullback I.arrow).obj Z, ?_, ?_⟩
  · rw [exists_obj_eq_map_obj, ← Subobject.inf_eq_map_pullback, inf_eq_right.2 h]
  · have h₁ : (Subobject.map I.arrow).obj ((Subobject.pullback I.arrow).obj Z) = Z := by
      rw [← Subobject.inf_eq_map_pullback, inf_eq_right.2 h]
    have h₂ : Z = Subobject.mk (((Subobject.pullback I.arrow).obj Z).arrow ≫ I.arrow) :=
      h₁.symm.trans (Subobject.map_obj_eq_mk _ _)
    exact ⟨eqToIso (congrArg (fun T : Subobject Y ↦ (T : C)) h₂) ≪≫ Subobject.underlyingIso _⟩

private lemma exists_cover_of_le_imageSubobject [Fact κ.IsRegular] (hκ : Cardinal.aleph0 < κ)
    (hG : IsSeparator G) (hsub : ∀ n : ℕ, HasCardinalLT (Subobject (∐ (fun (_ : Fin n) ↦ G))) κ)
    (f : X ⟶ Y) (Z : Subobject Y) (hZle : Z ≤ imageSubobject f)
    (hZ : isCardinalGenerated G κ (Z : C)) :
    ∃ W : Subobject X, isCardinalGenerated G κ (W : C) ∧
      (Subobject.«exists» f).obj W = Z := by
  obtain ⟨Z', hZ'eq, ⟨e⟩⟩ := exists_subobject_of_le (imageSubobject f) Z hZle
  obtain ⟨W, hW, hWe⟩ := exists_isCardinalGenerated_subobject_of_epi G κ hκ hG hsub
    (factorThruImageSubobject f) Z' ((isCardinalGenerated G κ).prop_of_iso e hZ)
  refine ⟨W, hW, ?_⟩
  rw [← imageSubobject_arrow_comp f, ← Subobject.exists_obj_comp, hWe, hZ'eq]

end Cover

end CategoryTheory

namespace CochainComplex

open CategoryTheory Limits HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{w} C]
  (G : C) (κ : Cardinal.{w})

private lemma isCardinalGenerated_subobjectEval_iff {B : CochainComplex C ℤ} (S : Subobject B)
    (n : ℤ) :
    isCardinalGenerated G κ ((subobjectEval B n S : C)) ↔
      isCardinalGenerated G κ ((S : CochainComplex C ℤ).X n) :=
  ⟨fun h ↦ (isCardinalGenerated G κ).prop_of_iso (subobjectEvalUnderlyingIso S) h,
    fun h ↦ (isCardinalGenerated G κ).prop_of_iso (subobjectEvalUnderlyingIso S).symm h⟩

private lemma degreewiseCardinalGenerated_iff {B : CochainComplex C ℤ} (S : Subobject B) :
    degreewiseCardinalGenerated G κ ((S : CochainComplex C ℤ)) ↔
      ∀ n, isCardinalGenerated G κ ((subobjectEval B n S : C)) :=
  forall_congr' fun n ↦ (isCardinalGenerated_subobjectEval_iff G κ S n).symm

set_option linter.unusedVariables false in
lemma degreewiseCardinalGenerated_iSup [Fact κ.IsRegular] (hκ : Cardinal.aleph0 < κ)
    {B : CochainComplex C ℤ} {ι : Type w} (S : ι → Subobject B) (hι : HasCardinalLT ι κ)
    (hS : ∀ i, degreewiseCardinalGenerated G κ ((S i : CochainComplex C ℤ))) :
    degreewiseCardinalGenerated G κ ((⨆ i, S i : Subobject B) : CochainComplex C ℤ) := by
  refine (degreewiseCardinalGenerated_iff G κ _).2 fun n ↦ ?_
  rw [subobjectEval_iSup]
  exact isCardinalGenerated_iSup G κ _ hι
    fun i ↦ (degreewiseCardinalGenerated_iff G κ (S i)).1 (hS i) n

lemma degreewiseCardinalGenerated_subcomplexClosure [Fact κ.IsRegular]
    {B : CochainComplex C ℤ} (W : ∀ (n : ℤ), Subobject (B.X n))
    (hW : ∀ n, isCardinalGenerated G κ ((W n : C))) :
    degreewiseCardinalGenerated G κ ((subcomplexClosure B W :
      Subobject B) : CochainComplex C ℤ) := by
  refine (degreewiseCardinalGenerated_iff G κ _).2 fun n ↦ ?_
  rw [subobjectEval_subcomplexClosure]
  refine isCardinalGenerated_sup G κ _ _ (hW n) ?_
  rw [Subobject.exists_obj_eq_imageSubobject]
  exact isCardinalGenerated_of_epi G κ (factorThruImageSubobject _) (hW (n - 1))

section Swallowing

variable {Q : CochainComplex C ℤ}

omit [IsGrothendieckAbelian.{w} C] in
private lemma kernelSubobject_le_imageSubobject (hQ : Q.Acyclic) (n : ℤ) :
    kernelSubobject (Q.d n (n + 1)) ≤ imageSubobject (Q.d (n - 1) n) := by
  have h := hQ n
  rw [HomologicalComplex.exactAt_iff' _ (n - 1) n (n + 1) (by simp) (by simp),
    ShortComplex.exact_iff_image_eq_kernel] at h
  simp only [HomologicalComplex.shortComplexFunctor'_obj_f,
    HomologicalComplex.shortComplexFunctor'_obj_g] at h
  exact h.ge

private lemma exists_step [Fact κ.IsRegular] (hκ : Cardinal.aleph0 < κ) (hG : IsSeparator G)
    (hsub : ∀ n : ℕ, HasCardinalLT (Subobject (∐ (fun (_ : Fin n) ↦ G))) κ)
    (hQ : Q.Acyclic) (V : Subobject Q)
    (hV : degreewiseCardinalGenerated G κ (V : CochainComplex C ℤ)) :
    ∃ V' : Subobject Q, V ≤ V' ∧
      degreewiseCardinalGenerated G κ (V' : CochainComplex C ℤ) ∧
      ∀ n : ℤ, subobjectEval Q n V ⊓ kernelSubobject (Q.d n (n + 1)) ≤
        (Subobject.«exists» (Q.d (n - 1) n)).obj (subobjectEval Q (n - 1) V') := by
  have hgen : ∀ n : ℤ, isCardinalGenerated G κ
      ((subobjectEval Q n V ⊓ kernelSubobject (Q.d n (n + 1)) : Subobject (Q.X n)) : C) :=
    fun n ↦ isCardinalGenerated_of_mono G κ hκ hG hsub
      (Subobject.ofLE _ (subobjectEval Q n V) inf_le_left)
      ((degreewiseCardinalGenerated_iff G κ V).1 hV n)
  have hle : ∀ n : ℤ, subobjectEval Q (n + 1) V ⊓ kernelSubobject (Q.d (n + 1) (n + 1 + 1)) ≤
      imageSubobject (Q.d n (n + 1)) := by
    intro n
    have h : subobjectEval Q (n + 1) V ⊓ kernelSubobject (Q.d (n + 1) (n + 1 + 1)) ≤
        imageSubobject (Q.d (n + 1 - 1) (n + 1)) :=
      inf_le_right.trans (kernelSubobject_le_imageSubobject hQ (n + 1))
    rwa [show n + 1 - 1 = n by omega] at h
  choose W hW hWe using fun n : ℤ ↦ exists_cover_of_le_imageSubobject G κ hκ hG hsub
    (Q.d n (n + 1)) _ (hle n) (hgen (n + 1))
  refine ⟨V ⊔ subcomplexClosure Q W, le_sup_left, ?_, ?_⟩
  · refine (degreewiseCardinalGenerated_iff G κ _).2 fun n ↦ ?_
    rw [subobjectEval_sup]
    exact isCardinalGenerated_sup G κ _ _ ((degreewiseCardinalGenerated_iff G κ V).1 hV n)
      ((degreewiseCardinalGenerated_iff G κ _).1
        (degreewiseCardinalGenerated_subcomplexClosure G κ W hW) n)
  · intro n
    have h := hWe (n - 1)
    rw [show n - 1 + 1 = n by omega] at h
    rw [← h]
    exact Subobject.exists_obj_mono _
      ((le_subcomplexClosure Q W (n - 1)).trans
        (monotone_subobjectEval Q (n - 1) le_sup_right))

lemma exists_acyclic_degreewiseCardinalGenerated_le [Fact κ.IsRegular] (hκ : Cardinal.aleph0 < κ)
    (hG : IsSeparator G)
    (hsub : ∀ n : ℕ, HasCardinalLT (Subobject (∐ (fun (_ : Fin n) ↦ G))) κ)
    (hQ : Q.Acyclic) (S : Subobject Q)
    (hS : degreewiseCardinalGenerated G κ (S : CochainComplex C ℤ)) :
    ∃ (V : Subobject Q), S ≤ V ∧
      degreewiseCardinalGenerated G κ (V : CochainComplex C ℤ) ∧
      HomologicalComplex.Acyclic (V : CochainComplex C ℤ) := by
  classical
  have hcard : HasCardinalLT (ULift.{w} ℕ) κ := by
    rw [hasCardinalLT_iff_cardinal_mk_lt]
    simpa using hκ
  have key : ∀ V : { V : Subobject Q // degreewiseCardinalGenerated G κ
      (V : CochainComplex C ℤ) },
      ∃ V' : { V : Subobject Q // degreewiseCardinalGenerated G κ (V : CochainComplex C ℤ) },
        V.1 ≤ V'.1 ∧ ∀ n : ℤ, subobjectEval Q n V.1 ⊓ kernelSubobject (Q.d n (n + 1)) ≤
          (Subobject.«exists» (Q.d (n - 1) n)).obj (subobjectEval Q (n - 1) V'.1) := by
    rintro ⟨V, hV⟩
    obtain ⟨V', hle, hgen, hkey⟩ := exists_step G κ hκ hG hsub hQ V hV
    exact ⟨⟨V', hgen⟩, hle, hkey⟩
  choose F hF₁ hF₂ using key
  set A : ℕ → { V : Subobject Q // degreewiseCardinalGenerated G κ (V : CochainComplex C ℤ) } :=
    fun k ↦ Nat.rec ⟨S, hS⟩ (fun _ x ↦ F x) k with hA
  have hAsucc : ∀ k, A (k + 1) = F (A k) := fun _ ↦ rfl
  have hAmono : Monotone (fun k ↦ (A k).1) :=
    monotone_nat_of_le_succ (fun k ↦ by rw [hAsucc]; exact hF₁ (A k))
  refine ⟨⨆ k : ULift.{w} ℕ, (A k.down).1, le_iSup_of_le ⟨0⟩ le_rfl,
    degreewiseCardinalGenerated_iSup G κ hκ _ hcard (fun k ↦ (A k.down).2), ?_⟩
  refine (HomologicalComplex.acyclic_subobject_iff Q _).2 fun n ↦ ?_
  have hne : Nonempty (ULift.{w} ℕ) := ⟨⟨0⟩⟩
  have hdir : Directed (· ≤ ·) (fun k : ULift.{w} ℕ ↦ subobjectEval Q n (A k.down).1) :=
    fun i j ↦ ⟨⟨max i.down j.down⟩,
      monotone_subobjectEval Q n (hAmono (le_max_left _ _)),
      monotone_subobjectEval Q n (hAmono (le_max_right _ _))⟩
  have hinf : subobjectEval Q n (⨆ k : ULift.{w} ℕ, (A k.down).1) ⊓
      kernelSubobject (Q.d n (n + 1)) =
      ⨆ k : ULift.{w} ℕ, (subobjectEval Q n (A k.down).1 ⊓
        kernelSubobject (Q.d n (n + 1))) := by
    rw [subobjectEval_iSup, inf_comm, IsGrothendieckAbelian.inf_iSup_of_directed _ _ hdir]
    exact iSup_congr fun k ↦ inf_comm _ _
  rw [hinf]
  refine iSup_le fun k ↦ (hF₂ (A k.down) n).trans (Subobject.exists_obj_mono _ ?_)
  refine monotone_subobjectEval Q (n - 1) (le_iSup_of_le ⟨k.down + 1⟩ (le_of_eq ?_))
  rw [hAsucc]

end Swallowing

end CochainComplex
end
end

/-! ### WeilConjectures.FromJoel.Algebra.Homology.ShortComplex.HomologicalComplex -/
section
section

open CategoryTheory Limits

namespace HomologicalComplex

variable {C ι : Type*} [Category C] [HasZeroMorphisms C] {c : ComplexShape ι}
  {K : HomologicalComplex C c}

lemma Acyclic.of_iso (hK : K.Acyclic) {L : HomologicalComplex C c} (e : K ≅ L) :
    L.Acyclic := by
  rw [acyclic_iff]
  exact fun n ↦ (hK n).of_iso e

end HomologicalComplex
end
end

/-! ### WeilConjectures.FromJoel.Algebra.Homology.DerivedCategory.DerivabilityStructureKInjectives -/
section
section

universe w

open CategoryTheory Abelian Limits ZeroObject HomotopicalAlgebra

variable {C : Type*} [Category C] [Abelian C]

namespace CategoryTheory.Abelian

open HomologicalComplex in
lemma quasiIso_f_iff_of_shortExact {S : ShortComplex (CochainComplex C ℤ)} (hS : S.ShortExact) :
    QuasiIso S.f ↔ S.X₃.Acyclic := by
  refine ⟨fun _ n ↦ ?_, fun h ↦ ⟨fun n ↦ ?_⟩⟩
  · rw [HomologicalComplex.exactAt_iff_isZero_homology]
    refine (hS.homology_exact₃ n (n + 1) (by simp)).isZero_X₂ ?_ ?_
    · rw [← cancel_epi (homologyMap S.f n), comp_zero, ← homologyMap_comp,
        S.zero, homologyMap_zero]
    · simp [← cancel_mono (homologyMap S.f (n + 1))]
  · rw [quasiIsoAt_iff_isIso_homologyMap]
    have := (hS.homology_exact₂ n).epi_f (by
      apply IsZero.eq_of_tgt
      simpa [← exactAt_iff_isZero_homology] using h n)
    have := (hS.homology_exact₁ (n - 1) n (by simp)).mono_g (by
      apply IsZero.eq_of_src
      simpa [← exactAt_iff_isZero_homology] using h (n -1))
    exact Balanced.isIso_of_mono_of_epi _

instance :
    (HomologicalComplex.quasiIso C (.up ℤ) ⊓
      (MorphismProperty.monomorphisms _)).IsStableUnderCobaseChange where
  of_isPushout {K₁ K₂ L₁ L₂ t l b r} sq h := by
    have : Mono t := h.2
    have : Mono b := (MorphismProperty.monomorphisms _).of_isPushout sq h.2
    refine ⟨?_, by simpa⟩
    have hK : (ShortComplex.mk t (cokernel.π t) (by simp)).ShortExact :=
      { exact := ShortComplex.exact_cokernel t }
    have hL : (ShortComplex.mk b (cokernel.π b) (by simp)).ShortExact :=
      { exact := ShortComplex.exact_cokernel b }
    let e : cokernel t ≅ cokernel b :=
      { hom := cokernel.map _ _ l r sq.w.symm
        inv := cokernel.desc _ (sq.desc 0 (cokernel.π t) (by simp)) (by simp)
        hom_inv_id := coequalizer.hom_ext (by simp)
        inv_hom_id := coequalizer.hom_ext (by apply sq.hom_ext <;> simp ) }
    replace hK := quasiIso_f_iff_of_shortExact hK
    replace hL := quasiIso_f_iff_of_shortExact hL
    dsimp at hK hL
    simp only [HomologicalComplex.mem_quasiIso_iff]
    rw [hL]
    exact HomologicalComplex.Acyclic.of_iso (by simpa [← hK] using h.1) e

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

/-! ### WeilConjectures.CategoryTheory.GrothendieckAbelian.SerpeEnlargement -/
section
section

universe w v u

namespace CochainComplex

open CategoryTheory Limits HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{w} C]
  (G : C) (κ : Cardinal.{w})

section Generated

private lemma isCardinalGenerated_self (hκ : Cardinal.aleph0 < κ) :
    isCardinalGenerated G κ G := by
  have : IsSplitEpi (Sigma.desc (fun (_ : PUnit.{w + 1}) ↦ 𝟙 G)) :=
    ⟨⟨Sigma.ι (fun (_ : PUnit.{w + 1}) ↦ G) ⟨⟩, by simp⟩⟩
  exact ⟨PUnit.{w + 1}, hasCardinalLT_of_finite _ _ hκ.le,
    Sigma.desc (fun (_ : PUnit.{w + 1}) ↦ 𝟙 G), inferInstance⟩

private lemma exists_degreewiseCardinalGenerated_subobject [Fact κ.IsRegular]
    (hκ : Cardinal.aleph0 < κ) {B : CochainComplex C ℤ} {n : ℤ} (v : G ⟶ B.X n) :
    ∃ T : Subobject B, degreewiseCardinalGenerated G κ (T : CochainComplex C ℤ) ∧
      imageSubobject v ≤ subobjectEval B n T := by
  classical
  refine ⟨subcomplexClosure B (fun m ↦ imageSubobject
      (if h : m = n then v ≫ eqToHom (congrArg B.X h.symm) else 0)),
    degreewiseCardinalGenerated_subcomplexClosure G κ _ (fun m ↦ ?_), ?_⟩
  · exact isCardinalGenerated_of_epi G κ (factorThruImageSubobject _)
      (isCardinalGenerated_self G κ hκ)
  · refine le_trans (le_of_eq ?_) (le_subcomplexClosure B _ n)
    simp

end Generated

lemma exists_larger_subobject_quasiIso [Fact κ.IsRegular] (hκ : Cardinal.aleph0 < κ)
    (hG : IsSeparator G)
    (hsub : ∀ n : ℕ, HasCardinalLT (Subobject (∐ (fun (_ : Fin n) ↦ G))) κ)
    {B : CochainComplex C ℤ} (D : Subobject B) [QuasiIso D.arrow] (hD : D ≠ ⊤) :
    ∃ (D' : Subobject B) (h : D < D'), QuasiIso D'.arrow ∧
      (generatingMonoQuasiIsos G κ).pushouts (Subobject.ofLE D D' h.le) := by
  classical
  -- Step 1: the quotient `B / D` is acyclic.
  have hQ : (cokernel D.arrow).Acyclic :=
    (Abelian.quasiIso_f_iff_of_shortExact
      (S := ShortComplex.mk D.arrow (cokernel.π D.arrow) (cokernel.condition _))
      { exact := ShortComplex.exact_cokernel _ }).1 inferInstance
  -- Step 2: since `D ≠ ⊤`, some morphism `G ⟶ B.X n` has a nonzero image in `B / D`.
  have hπ : cokernel.π D.arrow ≠ 0 := fun h ↦ hD (by
    have := Abelian.epi_of_cokernel_π_eq_zero D.arrow h
    have : IsIso D.arrow := isIso_of_mono_of_epi _
    exact Subobject.eq_top_of_isIso_arrow D)
  obtain ⟨n, hn⟩ : ∃ n : ℤ, (cokernel.π D.arrow).f n ≠ 0 := by
    by_contra hc
    simp only [not_exists, ne_eq, not_not] at hc
    exact hπ (by ext m; simp [hc m])
  obtain ⟨v, hv⟩ : ∃ v : G ⟶ B.X n, v ≫ (cokernel.π D.arrow).f n ≠ 0 := by
    by_contra hc
    simp only [not_exists, ne_eq, not_not] at hc
    exact hn (hG.def _ _ (fun t ↦ by simp [hc t]))
  obtain ⟨T₀, hT₀gen, hT₀le⟩ := exists_degreewiseCardinalGenerated_subobject G κ hκ v
  have hT₀D : ¬ (T₀ ≤ D) := fun hle ↦ hv (by
    obtain ⟨a, ha⟩ : ∃ a, a ≫ (subobjectEval B n D).arrow = v :=
      ⟨_, Subobject.factorThru_arrow _ _ ((Subobject.imageSubobject_le_iff v _).1
        (hT₀le.trans (monotone_subobjectEval B n hle)))⟩
    rw [← ha, Category.assoc, ← subobjectEvalUnderlyingIso_hom_comp_arrow D, Category.assoc,
      ← HomologicalComplex.comp_f, cokernel.condition]
    simp)
  -- Step 3: the image of `T₀` in `B / D` is degreewise `κ`-generated.
  have hSgen : degreewiseCardinalGenerated G κ
      ((((Subobject.«exists» (cokernel.π D.arrow)).obj T₀ :
        Subobject (cokernel D.arrow)) : CochainComplex C ℤ)) := by
    obtain ⟨e, he, -⟩ := Subobject.exists_fac (cokernel.π D.arrow) T₀
    have := he
    exact degreewiseCardinalGenerated_of_epi G κ e hT₀gen
  -- Step 4: it is swallowed by an acyclic degreewise `κ`-generated subobject `V` of `B / D`.
  obtain ⟨V, hSV, hVgen, hVac⟩ :=
    exists_acyclic_degreewiseCardinalGenerated_le G κ hκ hG hsub hQ _ hSgen
  -- Step 5: cover `V` degreewise inside `B`, and close under the differential.
  have hVgen' : ∀ m : ℤ,
      isCardinalGenerated G κ ((subobjectEval (cokernel D.arrow) m V : C)) := fun m ↦
    (isCardinalGenerated G κ).prop_of_iso (subobjectEvalUnderlyingIso (n := m) V).symm (hVgen m)
  choose W hWgen hWe using fun m : ℤ ↦ exists_isCardinalGenerated_subobject_of_epi G κ hκ hG
    hsub ((cokernel.π D.arrow).f m) (subobjectEval (cokernel D.arrow) m V) (hVgen' m)
  obtain ⟨T, hTgen, hTV⟩ : ∃ T : Subobject B,
      degreewiseCardinalGenerated G κ (T : CochainComplex C ℤ) ∧
        (Subobject.«exists» (cokernel.π D.arrow)).obj T = V := by
    refine ⟨subcomplexClosure B W, degreewiseCardinalGenerated_subcomplexClosure G κ W hWgen,
      subobjectEval_injective (funext fun m ↦ ?_)⟩
    have key : (Subobject.«exists» ((cokernel.π D.arrow).f m)).obj
        ((Subobject.«exists» (B.d (m - 1) m)).obj (W (m - 1))) ≤
          subobjectEval (cokernel D.arrow) m V := by
      rw [Subobject.exists_obj_comp, ← (cokernel.π D.arrow).comm (m - 1) m,
        ← Subobject.exists_obj_comp, hWe]
      exact exists_subobjectEval_le V (m - 1) m
    change subobjectEval _ m _ = subobjectEval _ m V
    rw [subobjectEval_exists, subobjectEval_subcomplexClosure, Subobject.exists_obj_sup, hWe m]
    exact sup_eq_left.2 key
  -- Step 6: `D ⊔ T` is strictly larger than `D`.
  have hstrict : D ≠ D ⊔ T := by
    intro heq
    refine hT₀D ?_
    rw [heq]
    exact Subobject.le_sup_of_exists_obj_le D T₀ T (by rw [hTV]; exact hSV)
  -- Step 7: `D ⊓ T ⟶ T` is a mono quasi-isomorphism with degreewise `κ`-generated target.
  have hac : (cokernel (Subobject.ofLE (D ⊓ T) T inf_le_right)).Acyclic :=
    hVac.of_iso (Subobject.cokernelOfLEIsoExistsObj D T ≪≫ Subobject.isoOfEq _ _ hTV).symm
  have hqi₀ : QuasiIso (Subobject.ofLE (D ⊓ T) T inf_le_right) :=
    (Abelian.quasiIso_f_iff_of_shortExact
      (S := ShortComplex.mk (Subobject.ofLE (D ⊓ T) T inf_le_right)
        (cokernel.π _) (cokernel.condition _))
      { exact := ShortComplex.exact_cokernel _ }).2 hac
  obtain ⟨Y₁, Y₂, i₀, hi₀, ⟨e⟩⟩ := generatingMonoQuasiIsos_isoClosure
    (Subobject.ofLE (D ⊓ T) T inf_le_right) hTgen
  -- Step 8: the inf/sup square exhibits `D ⟶ D ⊔ T` as a pushout of `i₀`.
  have hpush : (generatingMonoQuasiIsos G κ).pushouts
      (Subobject.ofLE D (D ⊔ T) le_sup_left) := by
    have h₁ : IsIso e.hom.left := inferInstanceAs (IsIso (Arrow.leftFunc.mapIso e).hom)
    have h₂ : IsIso e.hom.right := inferInstanceAs (IsIso (Arrow.rightFunc.mapIso e).hom)
    refine ⟨Y₁, Y₂, i₀, e.hom.left ≫ Subobject.ofLE (D ⊓ T) D inf_le_left,
      e.hom.right ≫ Subobject.ofLE T (D ⊔ T) le_sup_right, hi₀, ?_⟩
    exact (Subobject.isPushout_inf_sup D T).of_iso' (asIso e.hom.left) (Iso.refl _)
      (asIso e.hom.right) (Iso.refl _) (by simp) (by simp) (by simp) (by simp)
  -- Step 9: the inclusion of `D ⊔ T` is again a quasi-isomorphism.
  have hqi₁ : QuasiIso (Subobject.ofLE D (D ⊔ T) le_sup_left) :=
    (Abelian.quasiIso_f_iff_of_shortExact
      (S := ShortComplex.mk (Subobject.ofLE D (D ⊔ T) le_sup_left)
        (cokernel.π _) (cokernel.condition _))
      { exact := ShortComplex.exact_cokernel _ }).2 (hac.of_iso (Subobject.noetherIso D T))
  have hqi₂ : QuasiIso (Subobject.ofLE D (D ⊔ T) le_sup_left ≫ (D ⊔ T).arrow) := by
    rw [Subobject.ofLE_arrow]
    infer_instance
  exact ⟨D ⊔ T, lt_of_le_of_ne le_sup_left hstrict,
    quasiIso_of_comp_left (Subobject.ofLE D (D ⊔ T) le_sup_left) _, hpush⟩

end CochainComplex
end
end

/-! ### WeilConjectures.Mathlib.CategoryTheory.Subobject.HasCardinalLT -/
section
section

universe w v u

namespace CategoryTheory.Subobject

open Limits

variable {C : Type u} [Category.{v} C] [Abelian C]

lemma hasCardinalLT_of_epi {X : C} {κ : Cardinal.{w}}
    (h : HasCardinalLT (Subobject X) κ) {Y : C} (p : X ⟶ Y) [Epi p] :
    HasCardinalLT (Subobject Y) κ :=
  h.of_injective (Subobject.pullback p).obj (fun T₁ T₂ e ↦ by
    rw [← exists_obj_pullback_obj p T₁, ← exists_obj_pullback_obj p T₂, e])

end CategoryTheory.Subobject
end
end

/-! ### WeilConjectures.CategoryTheory.GrothendieckAbelian.SerpeSmallObject -/
section
section

universe w v u

namespace CochainComplex

open CategoryTheory Limits MorphismProperty

variable {C : Type u} [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{w} C]
  (G : C) (κ : Cardinal.{w})

instance hasSmallObjectArgument_generatingMonoQuasiIsos :
    HasSmallObjectArgument.{w} (generatingMonoQuasiIsos G κ) := by
  obtain ⟨κ₂, hκ₂', hκ₂⟩ :=
    HasCardinalLT.exists_regular_cardinal.{w} (Subobject (diskCopower G κ))
  have : Fact κ₂.IsRegular := ⟨hκ₂'⟩
  have : Nonempty κ₂.ord.ToType := by simpa using hκ₂'.ne_zero
  have := WellFoundedLT.toOrderBot κ₂.ord.ToType
  exact ⟨κ₂, inferInstance, inferInstance,
    { preservesColimit {A B X Y} i hi f hf := by
        let hf' : (monomorphisms (CochainComplex C ℤ)).TransfiniteCompositionOfShape
            κ₂.ord.ToType f :=
          { toTransfiniteCompositionOfShape := hf.toTransfiniteCompositionOfShape
            map_mem j hj := by
              have := (hf.attachCells j hj).pushouts_coproducts
              simp only [ofHoms_homFamily] at this
              refine (?_ : _ ≤ monomorphisms _) _ this
              simp only [pushouts_le_iff, coproducts_le_iff]
              exact (generatingMonoQuasiIsos_le G κ).trans inf_le_left }
        have (j j' : κ₂.ord.ToType) (φ : j ⟶ j') : Mono (hf'.F.map φ) := hf'.mem_map φ
        apply IsGrothendieckAbelian.preservesColimit_coyoneda_obj_of_mono (Y := hf'.F) (κ := κ₂)
        obtain ⟨p⟩ := hi
        exact Subobject.hasCardinalLT_of_mono
          (Subobject.hasCardinalLT_of_epi (Subobject.hasCardinalLT_of_mono hκ₂ p.V.arrow)
            (cokernel.π p.K.arrow)) p.T.arrow }⟩

end CochainComplex
end
end

/-! ### WeilConjectures.FromJoel.Algebra.Homology.Double -/
section
section

open CategoryTheory Category Limits ZeroObject Opposite

namespace HomologicalComplex

variable {C : Type*} [Category* C] [HasZeroMorphisms C] [HasZeroObject C]
  {D : Type*} [Category* D] [HasZeroMorphisms D] [HasZeroObject D]

section

variable {X₀ X₁ : C} (f : X₀ ⟶ X₁) {ι : Type*} {c : ComplexShape ι}
  {i₀ i₁ : ι} (hi₀₁ : c.Rel i₀ i₁)

set_option backward.defeqAttrib.useBackward true in
@[simps!]
noncomputable def arrowIsoDoubleD (hi₀₁' : i₀ ≠ i₁) :
    Arrow.mk ((double f hi₀₁).d i₀ i₁) ≅ Arrow.mk f :=
  Arrow.isoMk (doubleXIso₀ f hi₀₁) (doubleXIso₁ f hi₀₁ hi₀₁') (by simp [double_d _ _ hi₀₁'])

section

variable (hi₀₁' : i₀ ≠ i₁) (F : C ⥤ D) [F.PreservesZeroMorphisms]

open Classical in
noncomputable def mapHomologicalComplexObjDoubleXIso (n : ι) :
    ((F.mapHomologicalComplex _).obj (double f hi₀₁)).X n ≅
      (double (F.map f) hi₀₁).X n :=
  if h₀ : n = i₀ then
      eqToIso (by subst h₀; rfl) ≪≫ F.mapIso (doubleXIso₀ f hi₀₁) ≪≫
        (doubleXIso₀ (F.map f) hi₀₁).symm ≪≫ eqToIso (by subst h₀; rfl)
    else if h₁ : n = i₁ then
      eqToIso (by subst h₁; rfl) ≪≫ F.mapIso (doubleXIso₁ f hi₀₁ hi₀₁') ≪≫
        (doubleXIso₁ (F.map f) hi₀₁ hi₀₁').symm ≪≫ eqToIso (by subst h₁; rfl)
      else IsZero.iso (F.map_isZero (isZero_double_X _ _ _ h₀ h₁))
        (isZero_double_X _ _ _ h₀ h₁)

set_option backward.defeqAttrib.useBackward true in
@[simps!]
noncomputable def mapHomologicalComplexObjDoubleIso :
    (F.mapHomologicalComplex _).obj (double f hi₀₁) ≅ double (F.map f) hi₀₁ :=
  Hom.isoOfComponents (mapHomologicalComplexObjDoubleXIso f hi₀₁ hi₀₁' F) (fun i j hij ↦ by
    dsimp
    by_cases h₀ : i = i₀
    · by_cases h₁ : j = i₁
      · subst h₀ h₁
        simp [double_d _ _ hi₀₁', mapHomologicalComplexObjDoubleXIso, dif_neg hi₀₁'.symm]
      · simp [double_d_eq_zero₁ _ _ _ _ h₁]
    · simp [double_d_eq_zero₀ _ _ _ _ h₀])

end

end

section

variable (C) {ι : Type*} {c : ComplexShape ι} {i₀ i₁ : ι} (hi₀₁ : c.Rel i₀ i₁) (hi₀₁' : i₀ ≠ i₁)

@[simps -isSimp obj map]
noncomputable def doubleFunctor : Arrow C ⥤ HomologicalComplex C c where
  obj f := double f.hom hi₀₁
  map {f f'} φ :=
    mkHomFromDouble _ hi₀₁' (φ.left ≫ (doubleXIso₀ f'.hom hi₀₁).inv)
      (φ.right ≫ (doubleXIso₁ f'.hom hi₀₁ hi₀₁').inv) (by simp [double_d _ hi₀₁ hi₀₁'])
        (fun _ _ ↦ by rw [double_d_eq_zero₀ _ _ _ _ hi₀₁'.symm, comp_zero])

attribute [simp] doubleFunctor_obj
attribute [local simp] doubleFunctor_map

variable {C} (F : C ⥤ D) [F.PreservesZeroMorphisms]

set_option backward.defeqAttrib.useBackward true in
@[simps!]
noncomputable def doubleFunctorCompMapHomologicalComplex :
    doubleFunctor C hi₀₁ hi₀₁' ⋙ F.mapHomologicalComplex c ≅
      F.mapArrow ⋙ doubleFunctor D hi₀₁ hi₀₁' :=
  NatIso.ofComponents (fun f ↦ mapHomologicalComplexObjDoubleIso f.hom hi₀₁ hi₀₁' F) (fun φ ↦ by
      dsimp
      apply to_double_hom_ext
      · simp [mapHomologicalComplexObjDoubleXIso]
      · simp [mapHomologicalComplexObjDoubleXIso, dif_neg hi₀₁'.symm])

end

end HomologicalComplex
end
end

/-! ### WeilConjectures.FromJoel.Algebra.Homology.DoubleHomology -/
section
section

namespace CategoryTheory

open Limits ZeroObject HomologicalComplex

variable {C : Type*} [Category C] [Abelian C]

namespace ShortComplex

variable (S : ShortComplex C)

set_option backward.defeqAttrib.useBackward true in
@[simps!]
noncomputable def arrowHomToG : Arrow.mk (0 : S.X₁ ⟶ 0) ⟶ Arrow.mk S.g :=
  Arrow.homMk S.f 0

variable {ι : Type*} {c : ComplexShape ι} {i₀ i₁ : ι} (hi₀₁ : c.Rel i₀ i₁) (hi₀₁' : i₀ ≠ i₁)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma mono_homologyMap₀_doubleFunctor_map_arrowHomToG_iff :
    Mono (HomologicalComplex.homologyMap ((doubleFunctor C hi₀₁ hi₀₁').map S.arrowHomToG) i₀) ↔
      Mono S.f := by
  let e₁ := doubleXIso₀ (0 : S.X₁ ⟶ 0) hi₀₁
  let e₂ := doubleXIso₀ S.g hi₀₁
  have h₀ : (double (0 : S.X₁ ⟶ 0) hi₀₁).d i₀ i₁ = 0 := by simp [double_d _ hi₀₁ hi₀₁']
  have hf : ((doubleFunctor C hi₀₁ hi₀₁').map S.arrowHomToG).f i₀ = e₁.hom ≫ S.f ≫ e₂.inv := by
    simp [e₁, e₂, doubleFunctor_map]
  rw [HomologicalComplex.mono_homologyMap_iff_up_to_refinements _ _ _ _ rfl (c.next_eq' hi₀₁)]
  dsimp
  simp only [hf, h₀, double_d_eq_zero₁ _ _ _ _ hi₀₁', comp_zero, exists_prop,
    forall_const, exists_const]
  constructor
  · intro h
    rw [Preadditive.mono_iff_cancel_zero]
    intro A x₁ hx₁
    have pif := h (x₁ ≫ e₁.inv) (by simp [reassoc_of% hx₁])
    obtain ⟨A', π, _, fac⟩ := h (x₁ ≫ e₁.inv) (by simp [reassoc_of% hx₁])
    rw [← cancel_mono e₁.inv, ← cancel_epi π, fac, zero_comp, comp_zero]
  · intro _ A x₁ hx₁
    refine ⟨A, 𝟙 _, inferInstance, ?_⟩
    rw [Category.id_comp, ← cancel_mono (e₁.hom ≫ S.f ≫ e₂.inv), hx₁, zero_comp]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma epi_homologyMap₀_doubleFunctor_map_arrowHomToG_iff :
    Epi (HomologicalComplex.homologyMap ((doubleFunctor C hi₀₁ hi₀₁').map S.arrowHomToG) i₀) ↔
      S.Exact := by
  let e₁ := doubleXIso₀ (0 : S.X₁ ⟶ 0) hi₀₁
  let e₂ := doubleXIso₀ S.g hi₀₁
  let e₃ := doubleXIso₁ S.g hi₀₁ hi₀₁'
  have h₀ : (double (0 : S.X₁ ⟶ 0) hi₀₁).d i₀ i₁ = 0 := by simp [double_d _ hi₀₁ hi₀₁']
  have hf : ((doubleFunctor C hi₀₁ hi₀₁').map S.arrowHomToG).f i₀ = e₁.hom ≫ S.f ≫ e₂.inv := by
    simp [e₁, e₂, doubleFunctor_map]
  have hg : (double S.g hi₀₁).d i₀ i₁ = e₂.hom ≫ S.g ≫ e₃.inv := by
    simp [e₂, e₃, double_d _ hi₀₁ hi₀₁']
  rw [HomologicalComplex.epi_homologyMap_iff_up_to_refinements _ _ _ _ rfl (c.next_eq' hi₀₁),
    exact_iff_exact_up_to_refinements]
  dsimp
  simp only [hf, hg, h₀, double_d_eq_zero₁ S.g hi₀₁ (c.prev i₀) i₀ hi₀₁',
    comp_zero, exists_const, exists_prop, add_zero]
  constructor
  · intro h A x₂ hx₂
    obtain ⟨A', π, _, x₁, fac⟩ := h (x₂ ≫ e₂.inv) (by simp [reassoc_of% hx₂])
    refine ⟨A', π, inferInstance, x₁ ≫ e₁.hom, ?_⟩
    rw [← cancel_mono (e₂.inv), Category.assoc, fac, Category.assoc, Category.assoc]
  · intro h A x₂ hx₂
    obtain ⟨A', π, _, x₁, fac⟩ := h (x₂ ≫ e₂.hom)
      (by simp only [Category.assoc, ← cancel_mono e₃.inv, hx₂, zero_comp])
    exact ⟨A', π, inferInstance, x₁ ≫ e₁.inv, by simp [← cancel_mono e₂.hom, fac]⟩

lemma quasiIsoAt₀_doubleFunctor_map_arrowHomToG_iff :
    _root_.QuasiIsoAt ((doubleFunctor C hi₀₁ hi₀₁').map S.arrowHomToG) i₀ ↔
      S.Exact ∧ Mono S.f := by
  rw [quasiIsoAt_iff_isIso_homologyMap,
    ← mono_homologyMap₀_doubleFunctor_map_arrowHomToG_iff _ hi₀₁ hi₀₁',
    ← epi_homologyMap₀_doubleFunctor_map_arrowHomToG_iff _ hi₀₁ hi₀₁']
  exact ⟨fun _ ↦ ⟨inferInstance, inferInstance⟩, fun ⟨_, _⟩ ↦ isIso_of_mono_of_epi _⟩

lemma quasiIsoAt₁_doubleFunctor_map_arrowHomToG_iff :
    _root_.QuasiIsoAt ((doubleFunctor C hi₀₁ hi₀₁').map S.arrowHomToG) i₁ ↔ Epi S.g := by
  rw [_root_.quasiIsoAt_iff_exactAt]; swap
  · apply ShortComplex.exact_of_isZero_X₂
    exact IsZero.of_iso (Limits.isZero_zero C) (doubleXIso₁ 0 hi₀₁ hi₀₁')
  rw [exactAt_iff' _ _ _ _ (c.prev_eq' hi₀₁) rfl,
    exact_iff_epi _ (double_d_eq_zero₀ S.g hi₀₁ _ _ hi₀₁'.symm)]
  exact (MorphismProperty.epimorphisms _).arrow_mk_iso_iff
    (arrowIsoDoubleD S.g hi₀₁ hi₀₁')

lemma quasiIso_doubleFunctor_map_arrowHomToG_iff_exact :
    _root_.QuasiIso ((doubleFunctor C hi₀₁ hi₀₁').map S.arrowHomToG) ↔ S.ShortExact := by
  let φ := ((doubleFunctor C hi₀₁ hi₀₁').map S.arrowHomToG)
  constructor
  · intro (h : _root_.QuasiIso φ)
    rw [_root_.quasiIso_iff] at h
    have h₀ := h i₀
    have h₁ := h i₁
    rw [quasiIsoAt₀_doubleFunctor_map_arrowHomToG_iff] at h₀
    rw [quasiIsoAt₁_doubleFunctor_map_arrowHomToG_iff] at h₁
    obtain ⟨h, _⟩ := h₀
    exact { exact := h }
  · intro hS
    rw [_root_.quasiIso_iff]
    intro i
    by_cases h₀ : i = i₀
    · subst h₀
      rw [quasiIsoAt₀_doubleFunctor_map_arrowHomToG_iff]
      exact ⟨hS.exact, hS.mono_f⟩
    · by_cases h₁ : i = i₁
      · subst h₁
        rw [quasiIsoAt₁_doubleFunctor_map_arrowHomToG_iff]
        exact hS.epi_g
      · rw [quasiIsoAt_iff_exactAt]
        all_goals
          apply ShortComplex.exact_of_isZero_X₂
          apply isZero_double_X 0 hi₀₁ i h₀ h₁

end ShortComplex

end CategoryTheory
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

/-! ### WeilConjectures.FromJoel.CategoryTheory.Localization.LocalizerMorphism -/
section
section

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory

open Localization _root_.CategoryTheory.Functor

variable {C₁ : Type u₁} {C₂ : Type u₂} {C₃ : Type u₃}
  [Category.{v₁} C₁] [Category.{v₂} C₂] [Category.{v₃} C₃]
  (W₁ : MorphismProperty C₁) (W₂ : MorphismProperty C₂) (W₃ : MorphismProperty C₃)

def ObjectProperty.localizerMorphism :
    ObjectProperty (C₁ ⥤ C₂) := fun F ↦ W₁ ≤ W₂.inverseImage F

variable {W₁ W₂ W₃} in
lemma ObjectProperty.localizerMorphism.comp {F : C₁ ⥤ C₂}
    (h : localizerMorphism W₁ W₂ F) {G : C₂ ⥤ C₃} (h' : localizerMorphism W₂ W₃ G) :
    localizerMorphism W₁ W₃ (F ⋙ G) :=
  fun _ _ _ hf ↦ h' _ (h _ hf)

set_option backward.defeqAttrib.useBackward true in
instance [W₂.RespectsIso] :
    (ObjectProperty.localizerMorphism W₁ W₂).IsClosedUnderIsomorphisms where
  of_iso e h _ _ f hf :=
    (W₂.arrow_mk_iso_iff (Arrow.isoMk (e.app _) (e.app _))).1 (h _ hf)

namespace LocalizerMorphism

variable {W₁ W₂ W₃} (Φ : LocalizerMorphism W₁ W₂)

lemma isLocalizedEquivalence_op_iff :
    Φ.op.IsLocalizedEquivalence ↔ Φ.IsLocalizedEquivalence := by
  constructor
  · intro
    have hG : (Φ.op.localizedFunctor W₁.Q.op W₂.Q.op).IsEquivalence := inferInstance
    let _ : CatCommSq Φ.op.functor W₁.Q.op W₂.Q.op (Φ.op.localizedFunctor W₁.Q.op W₂.Q.op) :=
      LocalizerMorphism.catCommSq _ _ _
    let _ : CatCommSq Φ.functor W₁.Q W₂.Q (Φ.op.localizedFunctor W₁.Q.op W₂.Q.op).unop :=
      ⟨NatIso.unop (F := W₁.Q.op ⋙ Φ.op.localizedFunctor W₁.Q.op W₂.Q.op)
        (G := Φ.op.functor ⋙ W₂.Q.op)
        (CatCommSq.iso Φ.op.functor W₁.Q.op W₂.Q.op
          (Φ.op.localizedFunctor W₁.Q.op W₂.Q.op)).symm⟩
    have : (Φ.op.localizedFunctor W₁.Q.op W₂.Q.op).unop.IsEquivalence :=
      ((Φ.op.localizedFunctor W₁.Q.op W₂.Q.op).asEquivalence.unop).isEquivalence_functor
    exact IsLocalizedEquivalence.mk' Φ W₁.Q W₂.Q
      (Φ.op.localizedFunctor W₁.Q.op W₂.Q.op).unop
  · intro
    infer_instance

end LocalizerMorphism

end CategoryTheory
end
end

/-! ### WeilConjectures.FromJoel.Algebra.Homology.PreservesQuasiIso -/
section
section

section

open CategoryTheory Limits ZeroObject

variable {C₁ C₂ C₃ : Type*} [Category C₁] [Category C₂] [Category C₃]
  {ι₁ ι₂ ι₃ : Type*} {c₁ : ComplexShape ι₁} {c₂ : ComplexShape ι₂} {c₃ : ComplexShape ι₃}

abbrev HomologicalComplex.preservesQuasiIso [HasZeroMorphisms C₁] [HasZeroMorphisms C₂]
    [CategoryWithHomology C₁] [CategoryWithHomology C₂] :
    ObjectProperty (HomologicalComplex C₁ c₁ ⥤ HomologicalComplex C₂ c₂) :=
  ObjectProperty.localizerMorphism
    (HomologicalComplex.quasiIso C₁ c₁) (HomologicalComplex.quasiIso C₂ c₂)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
instance [HasZeroMorphisms C₁] [HasZeroMorphisms C₂] [HasZeroObject C₂]
    [CategoryWithHomology C₁] [CategoryWithHomology C₂] :
    (HomologicalComplex.preservesQuasiIso (C₁ := C₁) (C₂ := C₂)
      (c₁ := c₁) (c₂ := c₂)).ContainsZero where
  exists_zero := ⟨(Functor.const _).obj 0, by
      rw [IsZero.iff_id_eq_zero]
      aesop, fun _ _ _ _ ↦ by
    rw [MorphismProperty.inverseImage_iff, Functor.const_obj_map,
      HomologicalComplex.mem_quasiIso_iff]
    infer_instance⟩

abbrev HomotopyCategory.preservesQuasiIso [Preadditive C₁] [Preadditive C₂]
    [CategoryWithHomology C₁] [CategoryWithHomology C₂] :
    ObjectProperty (HomotopyCategory C₁ c₁ ⥤ HomotopyCategory C₂ c₂) :=
  ObjectProperty.localizerMorphism
    (HomotopyCategory.quasiIso C₁ c₁) (HomotopyCategory.quasiIso C₂ c₂)

end

namespace CategoryTheory

open Limits ZeroObject

variable {C D : Type*} [Category C] [Category D]

section

variable [HasZeroMorphisms C] [HasZeroMorphisms D]
  [CategoryWithHomology C] [CategoryWithHomology D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms]

namespace ShortComplex

variable (C) in
protected def quasiIso : MorphismProperty (ShortComplex C) :=
  fun _ _ f ↦ QuasiIso f

@[simp]
lemma mem_quasiIso_iff {K L : ShortComplex C} (f : K ⟶ L) :
    ShortComplex.quasiIso C f ↔ QuasiIso f := Iff.rfl

end ShortComplex

namespace Functor

instance [F.PreservesHomology] {ι : Type*} (c : ComplexShape ι) {K L : HomologicalComplex C c}
    (f : K ⟶ L) (i : ι) [hf : QuasiIsoAt f i] :
        QuasiIsoAt ((F.mapHomologicalComplex c).map f) i := by
  rw [quasiIsoAt_iff] at hf ⊢
  change ShortComplex.QuasiIso (F.mapShortComplex.map
    ((HomologicalComplex.shortComplexFunctor C c i).map f))
  infer_instance

instance [F.PreservesHomology] {ι : Type*} (c : ComplexShape ι) {K L : HomologicalComplex C c}
    (f : K ⟶ L) [QuasiIso f] : QuasiIso ((F.mapHomologicalComplex c).map f) where

noncomputable def mapHomologicalComplexCompShortComplexFunctorIso
    {C D : Type*} [Category C] [Category D] [HasZeroMorphisms C] [HasZeroMorphisms D]
    (F : C ⥤ D) [F.PreservesZeroMorphisms] {ι : Type*} (c : ComplexShape ι) (i : ι) :
    F.mapHomologicalComplex c ⋙ HomologicalComplex.shortComplexFunctor D c i ≅
      HomologicalComplex.shortComplexFunctor C c i ⋙ F.mapShortComplex := Iso.refl _

noncomputable def mapHomologicalComplexHomologyIso [F.PreservesHomology]
    {ι : Type*} (c : ComplexShape ι) (i : ι) :
    F.mapHomologicalComplex c ⋙ HomologicalComplex.homologyFunctor D c i ≅
      HomologicalComplex.homologyFunctor C c i ⋙ F :=
  isoWhiskerLeft _ (HomologicalComplex.homologyFunctorIso D c i) ≪≫ (associator _ _ _).symm ≪≫
    isoWhiskerRight (F.mapHomologicalComplexCompShortComplexFunctorIso c i) _ ≪≫
    (associator _ _ _) ≪≫ isoWhiskerLeft _ (ShortComplex.homologyFunctorIso F) ≪≫
    (associator _ _ _).symm ≪≫
      isoWhiskerRight (HomologicalComplex.homologyFunctorIso C c i).symm _

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
open HomologicalComplex in
lemma preservesQuasiIso_mapHomologicalComplex_iff {C D : Type*} [Category C]
    [Category D] [Abelian C] [Abelian D] (F : C ⥤ D) [F.Additive]
    {ι : Type*} (c : ComplexShape ι)
    {i₀ i₁ : ι} (hi₀₁ : c.Rel i₀ i₁) (hi₀₁' : i₀ ≠ i₁) :
    preservesQuasiIso (F.mapHomologicalComplex c) ↔ F.PreservesHomology where
  mpr _ _ _ _ hf := by
    simp only [mem_quasiIso_iff, MorphismProperty.inverseImage_iff] at hf ⊢
    infer_instance
  mp h := by
    apply (F.exact_tfae.out 0 2).1
    intro S hS
    rw [← ShortComplex.quasiIso_doubleFunctor_map_arrowHomToG_iff_exact _ hi₀₁ hi₀₁'] at hS ⊢
    let e : Arrow.mk (F.map (0 : S.X₁ ⟶ 0)) ≅ Arrow.mk (0 : F.obj S.X₁ ⟶ 0) :=
      Arrow.isoMk (Iso.refl _) (IsZero.iso (F.map_isZero (isZero_zero C)) (isZero_zero D))
    refine ((quasiIso _ _).arrow_mk_iso_iff ?_).1 (h _ hS)
    refine Arrow.isoMk ((doubleFunctorCompMapHomologicalComplex hi₀₁ hi₀₁' F).app _ ≪≫
        (doubleFunctor D hi₀₁ hi₀₁').mapIso e)
      ((doubleFunctorCompMapHomologicalComplex hi₀₁ hi₀₁' F).app _) (by
        dsimp
        ext <;> simp [mapHomologicalComplexObjDoubleXIso, doubleFunctor_map, e])

lemma exactFunctor_iff_preservesQuasiIso {C D : Type*} [Category C]
    [Category D] [Abelian C] [Abelian D] (F : C ⥤ D) [F.Additive]
    {ι : Type*} (c : ComplexShape ι)
    {i₀ i₁ : ι} (hi₀₁ : c.Rel i₀ i₁) (hi₀₁' : i₀ ≠ i₁) :
    exactFunctor _ _ F ↔
      HomologicalComplex.preservesQuasiIso (F.mapHomologicalComplex c) := by
  rw [preservesQuasiIso_mapHomologicalComplex_iff _ c hi₀₁ hi₀₁',
    exactFunctor_iff]
  exact ⟨fun ⟨_, _⟩ ↦ inferInstance,
    fun _ ↦ ⟨preservesFiniteLimits_of_preservesHomology _,
      preservesFiniteColimits_of_preservesHomology _⟩⟩

end Functor

end

namespace Functor

variable [Preadditive C] [Preadditive D]
    [CategoryWithHomology C] [CategoryWithHomology D]

lemma preservesQuasiIso_iff_of_factors
    {ι₁ ι₂ : Type*} {c₁ : ComplexShape ι₁} {c₂ : ComplexShape ι₂}
    {F : HomologicalComplex C c₁ ⥤ HomologicalComplex D c₂}
    {F' : HomotopyCategory C c₁ ⥤ HomotopyCategory D c₂}
    (e : HomotopyCategory.quotient _ _ ⋙ F' ≅ F ⋙ HomotopyCategory.quotient _ _) :
    HomotopyCategory.preservesQuasiIso F' ↔ HomologicalComplex.preservesQuasiIso F := by
  refine ⟨fun h K₁ K₂ f hf ↦ ?_, fun h K₁ K₂ f hf ↦ ?_⟩
  · rw [MorphismProperty.inverseImage_iff, ← HomotopyCategory.quotient_map_mem_quasiIso_iff]
    replace h := h ((HomotopyCategory.quotient _ _).map f)
      (by rwa [HomotopyCategory.quotient_map_mem_quasiIso_iff])
    simp only [MorphismProperty.inverseImage_iff] at h
    exact (MorphismProperty.arrow_mk_iso_iff _
      (((Functor.mapArrowFunctor _ _).mapIso e).app (Arrow.mk f))).1 h
  · obtain ⟨K₁, rfl⟩ := K₁.quotient_obj_surjective
    obtain ⟨K₂, rfl⟩ := K₂.quotient_obj_surjective
    obtain ⟨f, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective f
    simp only [HomotopyCategory.quotient_map_mem_quasiIso_iff] at hf
    replace h := h _ hf
    simp only [MorphismProperty.inverseImage_iff] at h ⊢
    rw [← HomotopyCategory.quotient_map_mem_quasiIso_iff] at h
    exact (MorphismProperty.arrow_mk_iso_iff _
      (((Functor.mapArrowFunctor _ _).mapIso e).app (Arrow.mk f))).2 h

end Functor

end CategoryTheory
end
end

/-! ### WeilConjectures.FromJoel.Algebra.Homology.HomologicalComplexFunctorEquiv -/
section
section

open CategoryTheory Limits Functor

namespace HomologicalComplex

variable (C : Type*) [Category C] [HasZeroMorphisms C]
    {ι : Type*} (c : ComplexShape ι) (J : Type*) [Category J]

namespace functorEquivalence

@[simps]
def functor : HomologicalComplex (J ⥤ C) c ⥤ (J ⥤ HomologicalComplex C c) where
  obj K :=
    { obj j := (((evaluation J C).obj j).mapHomologicalComplex c).obj K
      map {j j'} f := (NatTrans.mapHomologicalComplex ((evaluation J C).map f) c).app K }
  map {K K'} φ :=
    { app j := (((evaluation J C).obj j).mapHomologicalComplex c).map φ }

set_option backward.isDefEq.respectTransparency false in
@[simps]
def inverse : (J ⥤ HomologicalComplex C c) ⥤ HomologicalComplex (J ⥤ C) c where
  obj F :=
    { X j := F ⋙ eval C c j
      d i j := whiskerLeft F (dNatTrans C c i j)
      shape i j hij := by
        ext K
        exact (F.obj K).shape i j hij
      d_comp_d' := by intros; ext; dsimp; simp }
  map {F G} τ :=
    { f j := whiskerRight τ (eval C c j)
      comm' := by intros; ext; dsimp; simp }

end functorEquivalence

set_option backward.defeqAttrib.useBackward true in
@[simps]
def functorEquivalence :
    HomologicalComplex (J ⥤ C) c ≌ (J ⥤ HomologicalComplex C c) where
  functor := functorEquivalence.functor C c J
  inverse := functorEquivalence.inverse C c J
  unitIso := Iso.refl _
  counitIso := Iso.refl _

end HomologicalComplex
end
end

/-! ### WeilConjectures.FromJoel.CategoryTheory.GradedObject.Bifunctor -/
section
section

namespace CategoryTheory

open Category Limits

variable {C₁ C₂ C₃ : Type*} [Category* C₁] [Category* C₂] [Category* C₃]
  (F : C₁ ⥤ C₂ ⥤ C₃)

namespace GradedObject

variable {I J K : Type*} (p : I × J → K)

set_option backward.isDefEq.respectTransparency false in
@[simps!]
noncomputable def mapBifunctorMapIso
    [∀ (j : K), HasColimitsOfShape (Discrete ↑(p ⁻¹' {j})) C₃] :
    mapBifunctorMap F p ≅
      mapBifunctor F I J ⋙ (Functor.whiskeringRight _ _ _).obj (map C₃ p) :=
  NatIso.ofComponents
    (fun X ↦ NatIso.ofComponents (fun Y ↦ Iso.refl _) (fun ψ ↦ by
      ext k
      simp [mapBifunctorMapMap]))
    (fun φ ↦ by
      ext Y k
      simp [mapBifunctorMapMap])

end GradedObject

end CategoryTheory
end
end

/-! ### WeilConjectures.FromJoel.CategoryTheory.GradedObject.Colimits -/
section
section

namespace CategoryTheory

open Limits

namespace GradedObject

section

variable {C : Type*} [Category C]

section HasColimitsOfShape

variable {I : Type*} {K : Type*} [Category K]

set_option backward.defeqAttrib.useBackward true in
def evalJointlyReflectsColimits {F : K ⥤ GradedObject I C} {c : Cocone F}
    (hc : ∀ i, IsColimit ((eval i).mapCocone c)) :
    IsColimit c where
  desc s i := (hc i).desc ((eval i).mapCocone s)
  fac s k := by
    ext i
    exact (hc i).fac ((eval i).mapCocone s) k
  uniq s m hm := by
    ext i
    apply (hc i).hom_ext (fun k ↦ ?_)
    replace hm := congr_fun (hm k) i
    dsimp at hm ⊢
    rw [hm]
    exact ((hc i).fac ((eval i).mapCocone s) k).symm

section

variable [HasColimitsOfShape K C]

set_option backward.defeqAttrib.useBackward true in
@[simps]
noncomputable def colimitCocone (F : K ⥤ GradedObject I C) :
    Cocone F where
  pt i := colimit (F ⋙ eval i)
  ι :=
    { app k i := colimit.ι (F ⋙ eval i) k
      naturality k k' f := by
        ext i
        simpa using  colimit.w (F ⋙ eval i) f }

noncomputable def isColimitColimitCocone (F : K ⥤ GradedObject I C) :
    IsColimit (colimitCocone F) :=
  evalJointlyReflectsColimits (fun _ ↦ colimit.isColimit _)

instance (i : I) : PreservesColimitsOfShape K (eval i : _ ⥤ C) where
  preservesColimit {F} :=
    preservesColimit_of_preserves_colimit_cocone
      (isColimitColimitCocone F) (colimit.isColimit _)

end

end HasColimitsOfShape

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
instance {I J : Type*} (p : I → J)
    [∀ (j : J), HasColimitsOfShape (Discrete (p ⁻¹' {j})) C]
    (K : Type*) [Category K] [HasColimitsOfShape K C] :
  PreservesColimitsOfShape K (map C p) where
  preservesColimit {F} :=
    preservesColimit_of_preserves_colimit_cocone
      (isColimitColimitCocone F)
        (evalJointlyReflectsColimits (fun j ↦
          { desc s := descMapObj _ _ (fun i hi ↦ colimit.desc _ (Cocone.mk _
                  { app k := (F.obj k).ιMapObj p i j hi ≫ s.ι.app k
                    naturality k k' f := by simp [← s.w f] }))
            fac s k := by aesop_cat
            uniq s m hm := mapObj_ext _ _ _ _ (fun i hi ↦ by
              dsimp at hm ⊢
              ext k
              simp [← hm] ) }))

end

section

variable {C₁ C₂ C₃ : Type*} [Category C₁] [Category C₂] [Category C₃]
  (F : C₁ ⥤ C₂ ⥤ C₃) {I J K : Type*} (p : I × J → K)
  [∀ (j : K), HasColimitsOfShape (Discrete ↑(p ⁻¹' {j})) C₃]
  (B : Type*) [Category B]

instance (X : GradedObject I C₁) [HasColimitsOfShape B C₂]
    [∀ i, PreservesColimitsOfShape B (F.obj (X i))] :
    PreservesColimitsOfShape B ((mapBifunctor F I J).obj X) where
  preservesColimit := ⟨fun hc ↦ ⟨evalJointlyReflectsColimits (fun ⟨i, j⟩ ↦
    isColimitOfPreserves (F.obj (X i)) (isColimitOfPreserves (eval j) hc))⟩⟩

instance (Y : GradedObject J C₂) [HasColimitsOfShape B C₁]
    [∀ j, PreservesColimitsOfShape B (F.flip.obj (Y j))] :
    PreservesColimitsOfShape B ((mapBifunctor F I J).flip.obj Y) where
  preservesColimit := ⟨fun hc ↦ ⟨evalJointlyReflectsColimits (fun ⟨i, j⟩ ↦
    isColimitOfPreserves (F.flip.obj (Y j)) (isColimitOfPreserves (eval i) hc))⟩⟩

variable [HasColimitsOfShape B C₃]

instance (X : GradedObject I C₁) [HasColimitsOfShape B C₂]
    [∀ i, PreservesColimitsOfShape B (F.obj (X i))] :
    PreservesColimitsOfShape B ((mapBifunctorMap F p).obj X) :=
  preservesColimitsOfShape_of_natIso
    (show (mapBifunctor F I J).obj X ⋙ map C₃ p ≅ _ from (mapBifunctorMapIso F p).symm.app X)

instance (Y : GradedObject J C₂) [HasColimitsOfShape B C₁]
    [∀ j, PreservesColimitsOfShape B (F.flip.obj (Y j))] :
    PreservesColimitsOfShape B ((mapBifunctorMap F p).flip.obj Y) :=
  preservesColimitsOfShape_of_natIso
    (show (mapBifunctor F I J).flip.obj Y ⋙ map C₃ p ≅ _ from
      ((flipFunctor _ _ _).mapIso (mapBifunctorMapIso F p).symm).app Y)

end

end GradedObject

end CategoryTheory
end
end

/-! ### WeilConjectures.FromJoel.Algebra.Homology.HomologicalComplexLimits -/
section
section

open CategoryTheory Category Limits

namespace HomologicalComplex

variable {C ι J : Type*} [Category C] [Category J] {c : ComplexShape ι} [HasZeroMorphisms C]

instance [HasColimitsOfShape J C] :
    ReflectsColimitsOfShape J (HomologicalComplex.forget C c) where
  reflectsColimit := ⟨fun hc ↦ ⟨isColimitOfEval _ _ (fun i ↦
    isColimitOfPreserves (GradedObject.eval i) hc)⟩⟩

instance [HasColimitsOfShape J C] :
    PreservesColimitsOfShape J (HomologicalComplex.forget C c) where
  preservesColimit := ⟨fun hc ↦ ⟨GradedObject.evalJointlyReflectsColimits
    (fun i ↦ isColimitOfPreserves (eval _ _ i) hc)⟩⟩

end HomologicalComplex
end
end

/-! ### WeilConjectures.FromJoel.CategoryTheory.Abelian.GrothendieckAxioms.Colim -/
section
section

open CategoryTheory Limits

namespace HomologicalComplex

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
noncomputable def functorEquivalenceInverseCompMapHomologicalComplexColim
    (C : Type*) [Category* C] [HasZeroMorphisms C]
    {ι : Type*} (c : ComplexShape ι) (J : Type*) [Category* J] [HasColimitsOfShape J C] :
    (functorEquivalence C c J).inverse ⋙ colim.mapHomologicalComplex c ≅ colim :=
  NatIso.ofComponents (fun F ↦
    (Hom.isoOfComponents (fun i ↦ IsColimit.coconePointUniqueUpToIso (colimit.isColimit _)
        (isColimitOfPreserves (eval C c i) (colimit.isColimit F))) (by aesop_cat))) (by
          intro F G f
          ext i
          dsimp
          ext j
          simp [← comp_f])

set_option backward.defeqAttrib.useBackward true in
lemma quasiIso_functorCategory_iff {C : Type*} [Category* C] [Abelian C]
    {ι : Type*} (c : ComplexShape ι) (J : Type*) [Category* J]
    {K L : HomologicalComplex (J ⥤ C) c} (f : K ⟶ L) :
    QuasiIso f ↔
      ∀ (j : J), QuasiIso ((((evaluation J C).obj j).mapHomologicalComplex c).map f) := by
  constructor
  · intro _ j
    infer_instance
  · intro h
    constructor
    intro i
    rw [quasiIsoAt_iff_isIso_homologyMap, NatTrans.isIso_iff_isIso_app]
    intro j
    apply ((MorphismProperty.isomorphisms C).arrow_mk_iso_iff
      (((Functor.mapArrowFunctor _ _).mapIso
        (((evaluation J C).obj j).mapHomologicalComplexHomologyIso c i)).app f)).1
    dsimp
    simp only [MorphismProperty.isomorphisms.iff]
    infer_instance

set_option backward.defeqAttrib.useBackward true in
instance isStableUnderColimitsOfShape_quasiIso
    (C : Type*) [Category* C] [Abelian C]
    {ι : Type*} (c : ComplexShape ι) (J : Type*) [Category* J]
    [HasColimitsOfShape J C] [HasExactColimitsOfShape J C] :
    (HomologicalComplex.quasiIso C c).IsStableUnderColimitsOfShape J := by
  suffices ∀ ⦃F₁ F₂ : J ⥤ HomologicalComplex C c⦄ (f : F₁ ⟶ F₂)
    (hf : (quasiIso C c).functorCategory J f), QuasiIso (colimMap f) from
      ⟨by
        intro F₁ F₂ c₁ c₂ h₁ h₂ f hf φ hφ
        refine ((quasiIso C c).arrow_mk_iso_iff
          (Arrow.isoMk (IsColimit.coconePointUniqueUpToIso (colimit.isColimit _) h₁)
            (IsColimit.coconePointUniqueUpToIso (colimit.isColimit _) h₂)
            (colimit.hom_ext (by aesop)))).1 (this f hf)⟩
  intro F₁ F₂ f hf
  have : QuasiIso ((functorEquivalence.inverse C c J).map f) := by
    rwa [quasiIso_functorCategory_iff]
  refine ((quasiIso C c).arrow_mk_iso_iff (((Functor.mapArrowFunctor _ _).mapIso
    ((functorEquivalenceInverseCompMapHomologicalComplexColim C c J))).app (Arrow.mk f))).1 ?_
  dsimp
  simp only [mem_quasiIso_iff]
  infer_instance

set_option backward.defeqAttrib.useBackward true in
lemma isStableUnderColimitsOfShape_preservesQuasiIso
    (C₁ C₂ : Type*) [Category* C₁] [Abelian C₁] [Category* C₂] [Abelian C₂]
    {ι₁ ι₂ : Type*} (c₁ : ComplexShape ι₁) (c₂ : ComplexShape ι₂)
    (J : Type*) [Category* J]
    [HasColimitsOfShape J C₂] [HasExactColimitsOfShape J C₂] :
    (preservesQuasiIso (C₁ := C₁) (C₂ := C₂)
      (c₁ := c₁) (c₂ := c₂)).IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le := by
    rintro G ⟨p⟩ K₁ L₁ f hf
    simp only [MorphismProperty.inverseImage_iff]
    let hcK := isColimitOfPreserves ((evaluation _ _).obj K₁) p.isColimit
    let hcL := isColimitOfPreserves ((evaluation _ _).obj L₁) p.isColimit
    exact MorphismProperty.colimitsOfShape_le _
      (MorphismProperty.colimitsOfShape.mk' _ _ _ _ hcK hcL
      ((Functor.whiskerLeft p.diag ((evaluation _ _).map f)))
      (fun j ↦ p.prop_diag_obj j _ hf) _ (fun j ↦ by simp))

end HomologicalComplex
end
end

/-! ### WeilConjectures.Mathlib.CategoryTheory.MorphismProperty.Limits -/
section
section

universe w w' v u

open CategoryTheory.Limits

namespace CategoryTheory.MorphismProperty

section Inf

variable {C : Type u} [Category.{v} C] (P Q : MorphismProperty C)

instance isStableUnderColimitsOfShape_inf (J : Type*) [Category* J]
    [P.IsStableUnderColimitsOfShape J] [Q.IsStableUnderColimitsOfShape J] :
    (P ⊓ Q).IsStableUnderColimitsOfShape J where
  condition X₁ X₂ c₁ c₂ h₁ h₂ f hf φ hφ :=
    ⟨IsStableUnderColimitsOfShape.condition X₁ X₂ c₁ c₂ h₁ h₂ f (fun j ↦ (hf j).1) φ hφ,
      IsStableUnderColimitsOfShape.condition X₁ X₂ c₁ c₂ h₁ h₂ f (fun j ↦ (hf j).2) φ hφ⟩

instance isStableUnderFilteredColimits_inf
    [IsStableUnderFilteredColimits.{w, w'} P] [IsStableUnderFilteredColimits.{w, w'} Q] :
    IsStableUnderFilteredColimits.{w, w'} (P ⊓ Q) where
  isStableUnderColimitsOfShape _ := inferInstance

instance isStableUnderCoproducts_inf
    [IsStableUnderCoproducts.{w} P] [IsStableUnderCoproducts.{w} Q] :
    IsStableUnderCoproducts.{w} (P ⊓ Q) where
  isStableUnderCoproductsOfShape _ := inferInstance

end Inf

attribute [local instance] Over.ConstructProducts.over_binaryProduct_of_pullback

variable {C : Type u} [Category.{v} C] [HasPullbacks C] (P : MorphismProperty C)
  [P.IsStableUnderBaseChange] {S : C} {A B B' : Over S}

variable [P.IsStableUnderComposition]

end CategoryTheory.MorphismProperty
end
end

/-! ### WeilConjectures.Mathlib.Algebra.Homology.GrothendieckAbelian -/
section
section

universe w v u t

open CategoryTheory Limits

namespace HomologicalComplex

variable (C : Type u) [Category.{v} C] [Abelian C] {ι : Type t} (c : ComplexShape ι)

section Colimits

variable [IsGrothendieckAbelian.{w} C]

instance isStableUnderFilteredColimits_quasiIso :
    MorphismProperty.IsStableUnderFilteredColimits.{w, w} (quasiIso C c) where
  isStableUnderColimitsOfShape _ := inferInstance

instance isStableUnderCoproducts_quasiIso :
    MorphismProperty.IsStableUnderCoproducts.{w} (quasiIso C c) where
  isStableUnderCoproductsOfShape _ := inferInstance

end Colimits

section MonoQuasiIso

def monoQuasiIso : MorphismProperty (HomologicalComplex C c) :=
  MorphismProperty.monomorphisms _ ⊓ quasiIso C c

variable {C c}

@[simp]
lemma monoQuasiIso_iff {K L : HomologicalComplex C c} (f : K ⟶ L) :
    monoQuasiIso C c f ↔ Mono f ∧ QuasiIso f := Iff.rfl

variable (C c)

instance monoQuasiIso.isStableUnderRetracts : (monoQuasiIso C c).IsStableUnderRetracts :=
  inferInstanceAs (MorphismProperty.monomorphisms _ ⊓ quasiIso C c).IsStableUnderRetracts

variable [IsGrothendieckAbelian.{w} C] [Small.{w} ι] [c.HasNoLoop]

instance monoQuasiIso.isStableUnderCoproducts :
    MorphismProperty.IsStableUnderCoproducts.{w} (monoQuasiIso C c) :=
  inferInstanceAs (MorphismProperty.IsStableUnderCoproducts.{w}
    (MorphismProperty.monomorphisms _ ⊓ quasiIso C c))

instance monoQuasiIso.isStableUnderTransfiniteComposition :
    MorphismProperty.IsStableUnderTransfiniteComposition.{w} (monoQuasiIso C c) :=
  inferInstanceAs (MorphismProperty.IsStableUnderTransfiniteComposition.{w}
    (MorphismProperty.monomorphisms _ ⊓ quasiIso C c))

end MonoQuasiIso

end HomologicalComplex

namespace CochainComplex

open HomologicalComplex

variable (C : Type u) [Category.{v} C] [Abelian C]

instance monoQuasiIso.isStableUnderCobaseChange :
    (monoQuasiIso C (ComplexShape.up ℤ)).IsStableUnderCobaseChange := by
  have h : monoQuasiIso C (ComplexShape.up ℤ) =
      quasiIso C (ComplexShape.up ℤ) ⊓ MorphismProperty.monomorphisms _ :=
    inf_comm _ _
  rw [h]
  infer_instance

variable [IsGrothendieckAbelian.{w} C]

theorem transfiniteCompositions_coproducts_pushouts_le :
    (MorphismProperty.transfiniteCompositions.{w}
        (MorphismProperty.coproducts.{w}
          (monoQuasiIso C (ComplexShape.up ℤ))).pushouts).retracts ≤
      monoQuasiIso C (ComplexShape.up ℤ) := by
  rw [MorphismProperty.retracts_le_iff, MorphismProperty.transfiniteCompositions_le_iff,
    MorphismProperty.pushouts_le_iff, MorphismProperty.coproducts_le_iff]

end CochainComplex
end
end

/-! ### WeilConjectures.CategoryTheory.GrothendieckAbelian.SerpeGeneratingSet -/
section
section

universe w v u

namespace CochainComplex

open CategoryTheory Category Limits MorphismProperty HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{w} C]
  (G : C) (κ : Cardinal.{w})

lemma isomorphisms_le_pushouts_generatingMonoQuasiIsos :
    MorphismProperty.isomorphisms (CochainComplex C ℤ) ≤
      (generatingMonoQuasiIsos G κ).pushouts := by
  refine MorphismProperty.isomorphisms_le_pushouts _ (fun X ↦ ?_)
  have h : IsIso (⊤ : Subobject (cokernel (⊤ : Subobject
      ((⊤ : Subobject (diskCopower G κ)) : CochainComplex C ℤ)).arrow)).arrow :=
    (Subobject.isIso_arrow_iff_eq_top _).2 rfl
  exact ⟨_, _, _, ⟨(⟨⊤, ⊤, ⊤, inferInstance⟩ : GeneratingMonoQuasiIsosIndex G κ)⟩, 0, h⟩

lemma pushouts_generatingMonoQuasiIsos_le :
    (generatingMonoQuasiIsos G κ).pushouts ≤
      HomologicalComplex.monoQuasiIso C (ComplexShape.up ℤ) := by
  rw [MorphismProperty.pushouts_le_iff]
  exact generatingMonoQuasiIsos_le G κ

namespace generatingMonoQuasiIsos

variable {B : CochainComplex C ℤ}

open scoped Classical in
noncomputable def largerSubobject (D : Subobject B) : Subobject B :=
  if hD : ∃ (D' : Subobject B) (h : D < D'), QuasiIso D'.arrow ∧
    (generatingMonoQuasiIsos G κ).pushouts (Subobject.ofLE D D' h.le) then hD.choose else ⊤

lemma le_largerSubobject (D : Subobject B) : D ≤ largerSubobject G κ D := by
  dsimp only [largerSubobject]
  split
  · next hD => exact hD.choose_spec.choose.le
  · exact le_top

lemma lt_largerSubobject (D : Subobject B) (hD : D ≠ ⊤) : D < largerSubobject G κ D := by
  dsimp only [largerSubobject]
  split
  · next hD' => exact hD'.choose_spec.choose
  · exact lt_top_iff_ne_top.2 hD

variable (B) in
@[simp]
lemma largerSubobject_top : largerSubobject G κ (⊤ : Subobject B) = ⊤ :=
  dif_neg (by rintro ⟨D', h, -⟩; exact absurd h not_top_lt)

lemma pushouts_ofLE_le_largerSubobject [Fact κ.IsRegular] (hκ : Cardinal.aleph0 < κ)
    (hG : IsSeparator G) (hsub : ∀ n : ℕ, HasCardinalLT (Subobject (∐ (fun (_ : Fin n) ↦ G))) κ)
    (D : Subobject B) [QuasiIso D.arrow] :
    (generatingMonoQuasiIsos G κ).pushouts
      (Subobject.ofLE _ _ (le_largerSubobject G κ D)) := by
  by_cases hD : ∃ (D' : Subobject B) (h : D < D'), QuasiIso D'.arrow ∧
      (generatingMonoQuasiIsos G κ).pushouts (Subobject.ofLE D D' h.le)
  · refine (MorphismProperty.arrow_mk_iso_iff _ ?_).1 hD.choose_spec.choose_spec.2
    exact Arrow.isoMk (Iso.refl _)
      (Subobject.isoOfEq _ _ (by simp [largerSubobject, dif_pos hD]))
  · have hDtop : D = ⊤ := by
      by_contra hD'
      exact hD (exists_larger_subobject_quasiIso G κ hκ hG hsub D hD')
    subst hDtop
    have := (Subobject.isIso_arrow_iff_eq_top (largerSubobject G κ (⊤ : Subobject B))).2 (by simp)
    exact (MorphismProperty.arrow_mk_iso_iff _
      (Arrow.isoMk (asIso (Subobject.arrow _)) (asIso (Subobject.arrow _)) (by simp))).2
        (isomorphisms_le_pushouts_generatingMonoQuasiIsos G κ (𝟙 B)
          (MorphismProperty.isomorphisms.infer_property _))

lemma top_mem_range (D₀ : Subobject B) {J : Type w} [LinearOrder J] [OrderBot J] [SuccOrder J]
    [WellFoundedLT J] (hJ : HasCardinalLT (Subobject B) (Cardinal.mk J)) :
    ∃ (j : J), transfiniteIterate (largerSubobject G κ) j D₀ = ⊤ :=
  top_mem_range_transfiniteIterate (largerSubobject G κ) D₀ (lt_largerSubobject G κ) (by simp)
    (fun h ↦ by simpa [hasCardinalLT_iff_cardinal_mk_lt] using hJ.of_injective _ h)

lemma exists_ordinal (D₀ : Subobject B) :
    ∃ (o : Ordinal.{w}) (j : o.ToType), transfiniteIterate (largerSubobject G κ) j D₀ = ⊤ := by
  let c := Order.succ (Cardinal.mk (Shrink.{w} (Subobject B)))
  have : Nonempty c.ord.ToType := by simp [c]
  have := WellFoundedLT.toOrderBot c.ord.ToType
  exact ⟨c.ord, top_mem_range G κ D₀ (lt_of_lt_of_le (Order.lt_succ _) (by simp [c]))⟩

section

variable (D₀ : Subobject B) (J : Type w) [LinearOrder J] [OrderBot J] [SuccOrder J]
  [WellFoundedLT J]

@[simps]
noncomputable def functorToMonoOver : J ⥤ MonoOver B where
  obj j := MonoOver.mk (transfiniteIterate (largerSubobject G κ) j D₀).arrow
  map {j j'} f := MonoOver.homMk (Subobject.ofLE _ _
      (monotone_transfiniteIterate _ _ (le_largerSubobject G κ) (leOfHom f)))

noncomputable abbrev functor : J ⥤ CochainComplex C ℤ :=
  functorToMonoOver G κ D₀ J ⋙ MonoOver.forget _ ⋙ Over.forget _

set_option backward.defeqAttrib.useBackward true in
instance : (functor G κ D₀ J).IsWellOrderContinuous where
  nonempty_isColimit m hm := ⟨by
    have := hm.nonempty_Iio.to_subtype
    let c := (Set.principalSegIio m).cocone (functorToMonoOver G κ D₀ J ⋙ MonoOver.forget _)
    have : Mono c.pt.hom := by dsimp [c]; infer_instance
    apply IsGrothendieckAbelian.isColimitMapCoconeOfSubobjectMkEqISup
      ((Set.principalSegIio m).monotone.functor ⋙ functorToMonoOver G κ D₀ J) c
    dsimp [c]
    simp only [Subobject.mk_arrow]
    exact transfiniteIterate_limit (largerSubobject G κ) D₀ m hm⟩

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
variable {J} in
noncomputable def transfiniteCompositionOfShapeMapFromBot [Fact κ.IsRegular]
    (hκ : Cardinal.aleph0 < κ) (hG : IsSeparator G)
    (hsub : ∀ n : ℕ, HasCardinalLT (Subobject (∐ (fun (_ : Fin n) ↦ G))) κ) (j : J)
    (hj : ∀ k : J, k < j → QuasiIso (transfiniteIterate (largerSubobject G κ) k D₀).arrow) :
    (generatingMonoQuasiIsos G κ).pushouts.TransfiniteCompositionOfShape (Set.Iic j)
    ((functor G κ D₀ J).map (homOfLE bot_le : ⊥ ⟶ j)) where
  F := (Set.initialSegIic j).monotone.functor ⋙ functor G κ D₀ J
  isoBot := Iso.refl _
  incl :=
    { app k := (functor G κ D₀ J).map (homOfLE k.2)
      naturality k k' h := by simp [MonoOver.forget] }
  isColimit := colimitOfDiagramTerminal isTerminalTop _
  map_mem k hk := by
    have hkj : (k : J) < j := by
      refine lt_of_le_of_ne k.2 (fun h ↦ hk (fun b _ ↦ ?_))
      change (b : J) ≤ (k : J)
      rw [h]
      exact b.2
    have := hj k.1 hkj
    dsimp [MonoOver.forget]
    convert!
      pushouts_ofLE_le_largerSubobject G κ hκ hG hsub
        (transfiniteIterate (largerSubobject G κ) k.1 D₀) using 2
    all_goals
      rw [Set.Iic.succ_eq_of_not_isMax hk,
        transfiniteIterate_succ _ _ _ (Set.not_isMax_coe _ hk)]

end

section

variable {A' : CochainComplex C ℤ} (i : A' ⟶ B) [Mono i] [QuasiIso i]

omit [IsGrothendieckAbelian.{w} C] in
private lemma quasiIso_arrow_mk : QuasiIso (Subobject.mk i).arrow := by
  have : QuasiIso ((Subobject.underlyingIso i).inv ≫ (Subobject.mk i).arrow) := by
    rw [Subobject.underlyingIso_arrow]
    infer_instance
  exact quasiIso_of_comp_left (Subobject.underlyingIso i).inv _

set_option backward.isDefEq.respectTransparency.types false in
lemma quasiIso_arrow_transfiniteIterate [Fact κ.IsRegular] (hκ : Cardinal.aleph0 < κ)
    (hG : IsSeparator G)
    (hsub : ∀ n : ℕ, HasCardinalLT (Subobject (∐ (fun (_ : Fin n) ↦ G))) κ)
    {J : Type w} [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J] (j : J) :
    QuasiIso (transfiniteIterate (largerSubobject G κ) j (Subobject.mk i)).arrow := by
  induction j using WellFoundedLT.induction with
  | ind j IH =>
    have hbot : QuasiIso
        (transfiniteIterate (largerSubobject G κ) (⊥ : J) (Subobject.mk i)).arrow := by
      rw [transfiniteIterate_bot]
      exact quasiIso_arrow_mk i
    have hc := (transfiniteCompositionOfShapeMapFromBot G κ (Subobject.mk i) hκ hG hsub j
      IH).ofLE (pushouts_generatingMonoQuasiIsos_le G κ)
    have hmem := MorphismProperty.transfiniteCompositionsOfShape_le _ _ _ hc.mem
    have heq : (functor G κ (Subobject.mk i) J).map (homOfLE bot_le : ⊥ ⟶ j) ≫
        (transfiniteIterate (largerSubobject G κ) j (Subobject.mk i)).arrow =
          (transfiniteIterate (largerSubobject G κ) (⊥ : J) (Subobject.mk i)).arrow :=
      Subobject.ofLE_arrow _
    have h₁ : QuasiIso ((functor G κ (Subobject.mk i) J).map (homOfLE bot_le : ⊥ ⟶ j)) := hmem.2
    have h₂ : QuasiIso ((functor G κ (Subobject.mk i) J).map (homOfLE bot_le : ⊥ ⟶ j) ≫
        (transfiniteIterate (largerSubobject G κ) j (Subobject.mk i)).arrow) := by
      rw [heq]; exact hbot
    exact quasiIso_of_comp_left
      ((functor G κ (Subobject.mk i) J).map (homOfLE bot_le : ⊥ ⟶ j)) _

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
noncomputable def transfiniteCompositionOfShapeOfEqTop [Fact κ.IsRegular]
    (hκ : Cardinal.aleph0 < κ) (hG : IsSeparator G)
    (hsub : ∀ n : ℕ, HasCardinalLT (Subobject (∐ (fun (_ : Fin n) ↦ G))) κ)
    {J : Type w} [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J] {j : J}
    (hj : transfiniteIterate (largerSubobject G κ) j (Subobject.mk i) = ⊤) :
    (generatingMonoQuasiIsos G κ).pushouts.TransfiniteCompositionOfShape (Set.Iic j) i := by
  let t := transfiniteIterate (largerSubobject G κ) j (Subobject.mk i)
  have := (Subobject.isIso_arrow_iff_eq_top t).2 hj
  apply (transfiniteCompositionOfShapeMapFromBot G κ (Subobject.mk i) hκ hG hsub j
    (fun k _ ↦ quasiIso_arrow_transfiniteIterate G κ i hκ hG hsub k)).ofArrowIso
  refine Arrow.isoMk ((Subobject.isoOfEq _ _ (transfiniteIterate_bot _ _) ≪≫
    Subobject.underlyingIso i)) (asIso t.arrow) ?_
  dsimp [MonoOver.forget]
  rw [assoc, Subobject.underlyingIso_hom_comp_eq_mk, Subobject.ofLE_arrow,
    Subobject.ofLE_arrow]

end

end generatingMonoQuasiIsos

lemma exists_transfiniteCompositionOfShape_generatingMonoQuasiIsos [Fact κ.IsRegular]
    (hκ : Cardinal.aleph0 < κ) (hG : IsSeparator G)
    (hsub : ∀ n : ℕ, HasCardinalLT (Subobject (∐ (fun (_ : Fin n) ↦ G))) κ)
    {A' B : CochainComplex C ℤ} (i : A' ⟶ B) [Mono i] [QuasiIso i] :
    ∃ (J : Type w) (_ : LinearOrder J) (_ : OrderBot J) (_ : SuccOrder J) (_ : WellFoundedLT J),
      Nonempty ((generatingMonoQuasiIsos G κ).pushouts.TransfiniteCompositionOfShape J i) := by
  obtain ⟨o, j, hj⟩ := generatingMonoQuasiIsos.exists_ordinal G κ (Subobject.mk i)
  have : Nonempty o.ToType := ⟨j⟩
  have : OrderBot o.ToType := WellFoundedLT.toOrderBot _
  exact ⟨_, _, _, _, _,
    ⟨generatingMonoQuasiIsos.transfiniteCompositionOfShapeOfEqTop G κ i hκ hG hsub hj⟩⟩

lemma generatingMonoQuasiIsos_rlp [Fact κ.IsRegular] (hκ : Cardinal.aleph0 < κ)
    (hG : IsSeparator G)
    (hsub : ∀ n : ℕ, HasCardinalLT (Subobject (∐ (fun (_ : Fin n) ↦ G))) κ) :
    (generatingMonoQuasiIsos G κ).rlp =
      (HomologicalComplex.monoQuasiIso C (ComplexShape.up ℤ)).rlp := by
  apply le_antisymm
  · intro X Y p hp A' B i hi
    have h₁ : Mono i := hi.1
    have h₂ : QuasiIso i := hi.2
    obtain ⟨J, _, _, _, _, ⟨h⟩⟩ :=
      exists_transfiniteCompositionOfShape_generatingMonoQuasiIsos G κ hκ hG hsub i
    exact MorphismProperty.transfiniteCompositionsOfShape_le_llp_rlp _ _ _ h.mem _ (by simpa)
  · exact MorphismProperty.antitone_rlp (generatingMonoQuasiIsos_le G κ)

attribute [local instance] fact_isRegular_serpeCardinal

variable (C) in
lemma serpeGeneratingSet_rlp :
    (serpeGeneratingSet C).rlp =
      (HomologicalComplex.monoQuasiIso C (ComplexShape.up ℤ)).rlp := by
  dsimp only [serpeGeneratingSet]
  exact generatingMonoQuasiIsos_rlp _ _ (aleph0_lt_serpeCardinal.{w} C)
    (isSeparator_separator C) (hasCardinalLT_subobject_serpeCardinal.{w} C)

variable (C) in
instance hasSmallObjectArgument_serpeGeneratingSet :
    MorphismProperty.HasSmallObjectArgument.{w} (serpeGeneratingSet C) := by
  dsimp only [serpeGeneratingSet]
  infer_instance

end CochainComplex
end
end

/-! ### WeilConjectures.Mathlib.Algebra.Homology.HomotopyCategory.KInjective -/
section
section

namespace CochainComplex

open CategoryTheory Category Limits HomComplex

variable {C : Type*} [Category* C] [Abelian C]

namespace mappingCone

variable {F G K : CochainComplex C ℤ}

instance (φ : F ⟶ G) : Mono (mappingCone.inr φ) :=
  HomologicalComplex.mono_of_mono_f _
    (fun n ↦ mono_of_mono_fac (mappingCone.inr_f_snd_v φ n))

noncomputable def homotopyIdZeroOfId : Homotopy (𝟙 (mappingCone (𝟙 K))) 0 :=
  mappingCone.liftHomotopy _ _ _ (mappingCone.snd _) 0 (by simp) (by simp)

lemma acyclic_of_id (K : CochainComplex C ℤ) : (mappingCone (𝟙 K)).Acyclic := by
  intro n
  rw [HomologicalComplex.exactAt_iff_isZero_homology, IsZero.iff_id_eq_zero,
    ← HomologicalComplex.homologyMap_id, homotopyIdZeroOfId.homologyMap_eq,
    HomologicalComplex.homologyMap_zero]

lemma quasiIso_inr_id (hK : K.Acyclic) : QuasiIso (mappingCone.inr (𝟙 K)) where
  quasiIsoAt n := by
    rw [quasiIsoAt_iff_exactAt _ _ (hK n)]
    exact acyclic_of_id K n

end mappingCone

theorem isKInjective_of_forall_exists_lift (L : CochainComplex C ℤ)
    (hL : ∀ {A B : CochainComplex C ℤ} (i : A ⟶ B), Mono i → QuasiIso i →
      ∀ (f : A ⟶ L), ∃ g : B ⟶ L, i ≫ g = f) :
    L.IsKInjective where
  nonempty_homotopy_zero {K} f hK := by
    obtain ⟨g, hg⟩ := hL (mappingCone.inr (𝟙 K)) inferInstance
      (mappingCone.quasiIso_inr_id hK) f
    refine ⟨(Cochain.equivHomotopy f 0).symm
      ⟨(mappingCone.inl (𝟙 K)).comp (Cochain.ofHom g) (add_zero (-1)), ?_⟩⟩
    rw [δ_comp_zero_cochain _ _ _ (by omega), δ_ofHom, Cochain.comp_zero,
      mappingCone.δ_inl, ← Cochain.ofHom_comp, assoc, hg]
    simp

theorem isKInjective_of_rlp {L Z : CochainComplex C ℤ} (p : L ⟶ Z) (hZ : IsZero Z)
    (hp : MorphismProperty.rlp (MorphismProperty.monomorphisms (CochainComplex C ℤ) ⊓
      HomologicalComplex.quasiIso C (ComplexShape.up ℤ)) p) :
    L.IsKInjective := by
  refine isKInjective_of_forall_exists_lift L (fun {A B} i hi hi' f ↦ ?_)
  have := hp i ⟨hi, hi'⟩
  have sq : CommSq f i p (0 : B ⟶ Z) := ⟨hZ.eq_of_tgt _ _⟩
  exact ⟨sq.lift, sq.fac_left⟩

end CochainComplex
end
end

/-! ### WeilConjectures.CategoryTheory.GrothendieckAbelian.KInjectiveResolution -/
section
section

universe w v u

open CategoryTheory Limits MorphismProperty HomologicalComplex ZeroObject

namespace CochainComplex

variable (C : Type u) [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{w} C]

lemma llp_rlp_monoQuasiIso :
    (monoQuasiIso C (ComplexShape.up ℤ)).rlp.llp = monoQuasiIso C (ComplexShape.up ℤ) := by
  refine le_antisymm ?_ (le_llp_rlp _)
  rw [← serpeGeneratingSet_rlp.{w} C, llp_rlp_of_hasSmallObjectArgument]
  exact le_trans (retracts_monotone (transfiniteCompositions_monotone
    (pushouts_monotone (coproducts_monotone (serpeGeneratingSet_le C)))))
    (transfiniteCompositions_coproducts_pushouts_le.{w} C)

instance hasFunctorialFactorization_monoQuasiIso :
    HasFunctorialFactorization (monoQuasiIso C (ComplexShape.up ℤ))
      (monoQuasiIso C (ComplexShape.up ℤ)).rlp := by
  -- It suffices to factor as `(serpeGeneratingSet C).rlp.llp` followed by
  -- `(serpeGeneratingSet C).rlp`, which is what the small object argument provides. The first
  -- rewrite handles the right hand class, the second the left hand one, and the third the
  -- occurrence of `.rlp` that the second rewrite has re-created.
  rw [← serpeGeneratingSet_rlp.{w} C, ← llp_rlp_monoQuasiIso.{w} C, ← serpeGeneratingSet_rlp.{w} C]
  infer_instance

@[simps]
noncomputable def toArrowZero : CochainComplex C ℤ ⥤ Arrow (CochainComplex C ℤ) where
  obj X := Arrow.mk (0 : X ⟶ (0 : CochainComplex C ℤ))
  map f := Arrow.homMk f (𝟙 _)

noncomputable def kInjectiveResolutionFunctor :
    CochainComplex C ℤ ⥤ CochainComplex C ℤ :=
  toArrowZero C ⋙ (functorialFactorizationData (monoQuasiIso C (ComplexShape.up ℤ))
    (monoQuasiIso C (ComplexShape.up ℤ)).rlp).Z

noncomputable def toKInjectiveResolution :
    𝟭 (CochainComplex C ℤ) ⟶ kInjectiveResolutionFunctor.{w} C where
  app X := (functorialFactorizationData (monoQuasiIso C (ComplexShape.up ℤ))
    (monoQuasiIso C (ComplexShape.up ℤ)).rlp).i.app ((toArrowZero C).obj X)
  naturality _ _ f := (functorialFactorizationData (monoQuasiIso C (ComplexShape.up ℤ))
    (monoQuasiIso C (ComplexShape.up ℤ)).rlp).i.naturality ((toArrowZero C).map f)

lemma monoQuasiIso_toKInjectiveResolution_app (K : CochainComplex C ℤ) :
    monoQuasiIso C (ComplexShape.up ℤ) ((toKInjectiveResolution.{w} C).app K) :=
  (functorialFactorizationData _ _).hi _

instance isKInjective_kInjectiveResolutionFunctor_obj (K : CochainComplex C ℤ) :
    CochainComplex.IsKInjective ((kInjectiveResolutionFunctor.{w} C).obj K) :=
  isKInjective_of_rlp ((functorialFactorizationData (monoQuasiIso C (ComplexShape.up ℤ))
    (monoQuasiIso C (ComplexShape.up ℤ)).rlp).p.app ((toArrowZero C).obj K))
    (isZero_zero _) ((functorialFactorizationData _ _).hp _)

end CochainComplex

namespace CategoryTheory.Abelian

instance hasKInjectiveResolutions_of_isGrothendieckAbelian
    {C : Type u} [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{w} C] :
    HasKInjectiveResolutions C where
  exists_isKInjective K :=
    ⟨(CochainComplex.kInjectiveResolutionFunctor.{w} C).obj K, inferInstance,
      (CochainComplex.toKInjectiveResolution.{w} C).app K,
      (CochainComplex.monoQuasiIso_toKInjectiveResolution_app.{w} C K).1,
      (CochainComplex.monoQuasiIso_toKInjectiveResolution_app.{w} C K).2⟩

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

noncomputable def quotientCompBifunctorMapHomotopyObjIso (K₁ : HomologicalComplex C₁ c₁) :
    HomotopyCategory.quotient _ _ ⋙ (F.bifunctorMapHomotopyCategory c₁ c₂ c).obj
      ((HomotopyCategory.quotient _ _).obj K₁) ≅
        (F.map₂HomologicalComplex c₁ c₂ c).obj K₁ ⋙
          HomotopyCategory.quotient _ _ := Iso.refl _

noncomputable def quotientCompBifunctorMapHomotopyFlipObjIso
    (K₂ : HomologicalComplex C₂ c₂) :
    HomotopyCategory.quotient _ _ ⋙ (F.bifunctorMapHomotopyCategory c₁ c₂ c).flip.obj
      ((HomotopyCategory.quotient _ _).obj K₂) ≅
        (F.map₂HomologicalComplex c₁ c₂ c).flip.obj K₂ ⋙
          HomotopyCategory.quotient _ _ := Iso.refl _

end CategoryTheory.Functor
end
end

/-! ### WeilConjectures.FromJoel.Algebra.Homology.Bifunctor -/
section
section

open CategoryTheory Category Limits

namespace HomologicalComplex

variable {D : Type*} [Category* D] [Preadditive D]

@[simp]
lemma mapBifunctorMap_map_add₁ {C₁ C₂ : Type*} [Category* C₁] [Category* C₂]
    [Preadditive C₁] [HasZeroMorphisms C₂]
    {I₁ I₂ : Type*} {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂}
    {K₁ L₁ : HomologicalComplex C₁ c₁} (f g : K₁ ⟶ L₁) {K₂ L₂ : HomologicalComplex C₂ c₂}
    (h : K₂ ⟶ L₂) (F : C₁ ⥤ C₂ ⥤ D) [F.Additive]
    [∀ X₁, (F.obj X₁).PreservesZeroMorphisms]
    {J : Type*} [DecidableEq J] (c : ComplexShape J) [TotalComplexShape c₁ c₂ c]
    [HasMapBifunctor K₁ K₂ F c] [HasMapBifunctor L₁ L₂ F c] :
    mapBifunctorMap (f + g) h F c = mapBifunctorMap f h F c + mapBifunctorMap g h F c := by
  aesop_cat

@[simp]
lemma mapBifunctorMap_map_add₂ {C₁ C₂ : Type*} [Category* C₁] [Category* C₂]
    [HasZeroMorphisms C₁] [Preadditive C₂]
    {I₁ I₂ : Type*} {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂}
    {K₁ L₁ : HomologicalComplex C₁ c₁} (f : K₁ ⟶ L₁) {K₂ L₂ : HomologicalComplex C₂ c₂}
    (g h : K₂ ⟶ L₂) (F : C₁ ⥤ C₂ ⥤ D) [F.PreservesZeroMorphisms]
    [∀ X₁, (F.obj X₁).Additive]
    {J : Type*} [DecidableEq J] (c : ComplexShape J) [TotalComplexShape c₁ c₂ c]
    [HasMapBifunctor K₁ K₂ F c] [HasMapBifunctor L₁ L₂ F c] :
    mapBifunctorMap f (g + h) F c = mapBifunctorMap f g F c + mapBifunctorMap f h F c := by
  aesop_cat

end HomologicalComplex

namespace CategoryTheory.Functor

open HomologicalComplex

variable {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D] [Preadditive D]

section

variable [Preadditive C₁] [HasZeroMorphisms C₂]
  (F : C₁ ⥤ C₂ ⥤ D) [F.Additive] [∀ X₁, (F.obj X₁).PreservesZeroMorphisms]
  {I₁ I₂ J : Type*} (c₁ : ComplexShape I₁) (c₂ : ComplexShape I₂) (c : ComplexShape J)
  [DecidableEq J] [TotalComplexShape c₁ c₂ c]
  [∀ (K₁ : HomologicalComplex C₁ c₁) (K₂ : HomologicalComplex C₂ c₂), HasMapBifunctor K₁ K₂ F c]

instance : (map₂HomologicalComplex F c₁ c₂ c).Additive where

instance (K₂ : HomologicalComplex C₂ c₂) :
    ((map₂HomologicalComplex F c₁ c₂ c).flip.obj K₂).Additive where

end

section

variable [HasZeroMorphisms C₁] [Preadditive C₂]
  (F : C₁ ⥤ C₂ ⥤ D) [F.PreservesZeroMorphisms] [∀ X₁, (F.obj X₁).Additive]
  {I₁ I₂ J : Type*} (c₁ : ComplexShape I₁) (c₂ : ComplexShape I₂)
  (c : ComplexShape J) [TotalComplexShape c₁ c₂ c] [DecidableEq J]
  [∀ (K₁ : HomologicalComplex C₁ c₁) (K₂ : HomologicalComplex C₂ c₂), HasMapBifunctor K₁ K₂ F c]

instance (K₁ : HomologicalComplex C₁ c₁) :
    ((map₂HomologicalComplex F c₁ c₂ c).obj K₁).Additive where

end

end CategoryTheory.Functor
end
end

/-! ### WeilConjectures.FromJoel.Algebra.Homology.Monoidal -/
section
section

open CategoryTheory Limits MonoidalCategory Category

namespace HomologicalComplex

variable {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C] [HasZeroObject C]
  [(curriedTensor C).Additive] [∀ (X₁ : C), ((curriedTensor C).obj X₁).Additive]
  {I : Type*} [AddMonoid I] {c : ComplexShape I} [c.TensorSigns]

variable (C c) [∀ (X₁ X₂ : GradedObject I C), GradedObject.HasTensor X₁ X₂]
  [∀ X₁, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X₁)]
  [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X₂)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject I C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject I C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject I C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [DecidableEq I]

instance (K : HomologicalComplex C c) :
    ((curriedTensor (HomologicalComplex C c)).obj K).Additive :=
  inferInstanceAs
    ((Functor.map₂HomologicalComplex (curriedTensor C) c c c).obj K).Additive

instance (K : HomologicalComplex C c) :
    ((curriedTensor (HomologicalComplex C c)).flip.obj K).Additive :=
  inferInstanceAs
    ((Functor.map₂HomologicalComplex (curriedTensor C) c c c).flip.obj K).Additive

instance : MonoidalPreadditive (HomologicalComplex C c) where
  whiskerLeft_zero {_ _ _} := ((curriedTensor (HomologicalComplex C c)).obj _).map_zero _ _
  zero_whiskerRight {_ _ _} := ((curriedTensor (HomologicalComplex C c)).flip.obj _).map_zero _ _
  whiskerLeft_add _ _ :=
    ((curriedTensor (HomologicalComplex C c)).obj _).map_add
  add_whiskerRight _ _ :=
    ((curriedTensor (HomologicalComplex C c)).flip.obj _).map_add

end HomologicalComplex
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

@[simps!]
def functor₁ : C ⥤ C ⥤ C ⥤ C ⥤ C :=
  trifunctorComp₁₂₃ (bifunctorComp₁₂ F F) F

@[simps!]
def functor₂ : C ⥤ C ⥤ C ⥤ C ⥤ C :=
  trifunctorComp₁₂₃ (bifunctorComp₂₃ F F) F

@[simps!]
def functor₃ : C ⥤ C ⥤ C ⥤ C ⥤ C :=
  trifunctorComp₂₃₄ F (bifunctorComp₁₂ F F)

@[simps!]
def functor₄ : C ⥤ C ⥤ C ⥤ C ⥤ C :=
  trifunctorComp₂₃₄ F (bifunctorComp₂₃ F F)

@[simps!]
def functor₅ : C ⥤ C ⥤ C ⥤ C ⥤ C :=
  bifunctorComp₁₂ F (bifunctorComp₂₃ F F)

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

variable {r₁} in
lemma functor_obj_surjective (X : Quotient r₁) :
    ∃ (Y : C₁), (functor r₁).obj Y = X :=
  ⟨X.as, rfl⟩

def natTransLift₂' {F G : Quotient r₁ ⥤ Quotient r₂ ⥤ C}
    (τ : (((whiskeringLeft₂ _).obj (functor r₁)).obj (functor r₂)).obj F ⟶
      (((whiskeringLeft₂ _).obj (functor r₁)).obj (functor r₂)).obj G) :
    F ⟶ G where
  app X₁ :=
    { app X₂ := (τ.app _).app _
      naturality := by
        rintro _ _ ⟨f₂⟩
        exact (τ.app X₁.as).naturality f₂ }
  naturality := by
    rintro _ _ ⟨f₁⟩
    ext ⟨X₂⟩
    exact congr_app (τ.naturality f₁) X₂

@[simp]
lemma natTransLift₂'_app_app {F G : Quotient r₁ ⥤ Quotient r₂ ⥤ C}
    (τ : (((whiskeringLeft₂ _).obj (functor r₁)).obj (functor r₂)).obj F ⟶
      (((whiskeringLeft₂ _).obj (functor r₁)).obj (functor r₂)).obj G)
    (X₁ : C₁) (X₂ : C₂) :
    ((natTransLift₂' r₁ r₂ τ).app ((functor r₁).obj X₁)).app ((functor r₂).obj X₂) =
      (τ.app X₁).app X₂ := rfl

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

protected noncomputable def op {E : RightExtension L F} (h : E.IsUniversal) :
    E.op.IsUniversal :=
  (initialOpOfTerminal h).isInitialObj
    ((rightExtensionOpEquivalence L F).functor)

end RightExtension.IsUniversal

namespace LeftExtension.IsUniversal

noncomputable def unop {E : LeftExtension L.op F.op} (h : E.IsUniversal) :
    E.unop.IsUniversal :=
  terminalUnopOfInitial
    (h.isInitialObj (rightExtensionOpEquivalence L F).inverse)

end LeftExtension.IsUniversal

end

section

variable {F' : D ⥤ H} {L : C ⥤ D} {F : C ⥤ H}

lemma isRightKanExtension_iff_op (α : L ⋙ F' ⟶ F) :
    F'.IsRightKanExtension α ↔
      F'.op.IsLeftKanExtension (F := F.op) (L := L.op) (NatTrans.op α) :=
  ⟨fun ⟨⟨(h)⟩⟩ ↦ ⟨⟨RightExtension.IsUniversal.op h⟩⟩,
    fun ⟨⟨(h)⟩⟩ ↦ ⟨⟨LeftExtension.IsUniversal.unop h⟩⟩⟩

end

section

variable
  (F' : H ⥤ D) {F : C ⥤ D} {L : C ⥤ H}
  (α : L ⋙ F' ⟶ F) (β : F ⟶ L ⋙ F')
  (W : MorphismProperty C) [L.IsLocalization W]

lemma isLeftDerivedFunctor_iff_op :
    F'.IsLeftDerivedFunctor α W ↔
      F'.op.IsRightDerivedFunctor (F := F.op) (L := L.op) (NatTrans.op α) W.op := by
  rw [isLeftDerivedFunctor_iff_isRightKanExtension,
    isRightDerivedFunctor_iff_isLeftKanExtension,
    isRightKanExtension_iff_op]

instance [F'.IsLeftDerivedFunctor α W] :
    F'.op.IsRightDerivedFunctor (F := F.op) (L := L.op) (NatTrans.op α) W.op := by
  rwa [← isLeftDerivedFunctor_iff_op]

end

section

variable (F : C ⥤ D) (W : MorphismProperty C)

lemma hasLeftDerivedFunctor_iff_op :
    F.HasLeftDerivedFunctor W ↔ F.op.HasRightDerivedFunctor W.op := by
  constructor
  · intro h
    exact HasRightDerivedFunctor.mk' (L := W.Q.op)
      (RF := (F.totalLeftDerived W.Q W).op)
      (α := NatTrans.op (F.totalLeftDerivedCounit W.Q W))
  · intro h
    have : (F.op.totalRightDerived W.Q.op W.op).unop.IsLeftDerivedFunctor
      (NatTrans.unop (F.op.totalRightDerivedUnit W.Q.op W.op)) W := by
      rw [isLeftDerivedFunctor_iff_op]
      exact inferInstanceAs ((F.op.totalRightDerived W.Q.op W.op).IsRightDerivedFunctor
        (F.op.totalRightDerivedUnit W.Q.op W.op) W.op)
    exact HasLeftDerivedFunctor.mk' (L := W.Q)
      (LF := (F.op.totalRightDerived W.Q.op W.op).unop)
      (α := NatTrans.unop (F.op.totalRightDerivedUnit W.Q.op W.op))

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

end

end Functor

end CategoryTheory
end
end

/-! ### WeilConjectures.FromJoel.CategoryTheory.Localization.DerivabilityStructure.Derives -/
section
section

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace CategoryTheory

open Limits Category

variable {C₁ : Type u₁} {C₂ : Type u₂} {H : Type u₃}
  [Category.{v₁} C₁] [Category.{v₂} C₂] [Category.{v₃} H]
  {D₂ : Type u₄} [Category.{v₄} D₂]
  {W₁ : MorphismProperty C₁} {W₂ : MorphismProperty C₂}

namespace LocalizerMorphism

variable {Φ : LocalizerMorphism W₁ W₂} {F : C₂ ⥤ H} (h : Φ.Derives F)

namespace Derives

set_option backward.defeqAttrib.useBackward true in
include h in
protected lemma op : Φ.op.Derives F.op := fun _ _ f hf ↦ by
  have := h f.unop hf
  dsimp at this ⊢
  infer_instance

include h in
lemma hasLeftDerivedFunctor [Φ.IsLeftDerivabilityStructure] :
    F.HasLeftDerivedFunctor W₂ := by
  rw [Functor.hasLeftDerivedFunctor_iff_op]
  have := h.op.hasPointwiseRightDerivedFunctor
  infer_instance

section

variable {L₂ : C₂ ⥤ D₂} [L₂.IsLocalization W₂] {RF : D₂ ⥤ H} (α : F ⟶ L₂ ⋙ RF)

end

section

variable {L₂ : C₂ ⥤ D₂} [L₂.IsLocalization W₂] {LF : D₂ ⥤ H} (α : L₂ ⋙ LF ⟶ F)

include h in
lemma isIso_of_isLeftDerivedFunctor
    [Φ.IsLeftDerivabilityStructure] (X₁ : C₁) [LF.IsLeftDerivedFunctor α W₂] :
    IsIso (α.app (Φ.functor.obj X₁)) := by
  have := h.op.isIso_of_isRightDerivedFunctor (RF := LF.op) (F := F.op)
    (L₂ := L₂.op) (NatTrans.op α) (Opposite.op X₁)
  rwa [← isIso_unop_iff] at this

set_option backward.isDefEq.respectTransparency false in
lemma of_isIso_app_functor_obj' (hα : ∀ (X₁ : C₁), IsIso (α.app (Φ.functor.obj X₁))) :
    Φ.Derives F := by
  intro X₁ X₂ f hf
  have := Localization.inverts L₂ W₂ _ (Φ.map f hf)
  rw [Functor.comp_map, ← isIso_comp_left_iff (α.app _),
    ← α.naturality (Φ.functor.map f), isIso_comp_right_iff, Functor.comp_map]
  infer_instance

include h in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma isLeftDerivedFunctor_of_isIso [Φ.IsLeftDerivabilityStructure]
    (hα : ∀ (X₁ : C₁), IsIso (α.app (Φ.functor.obj X₁))) :
    LF.IsLeftDerivedFunctor α W₂ := by
  rw [Functor.isLeftDerivedFunctor_iff_op]
  exact h.op.isRightDerivedFunctor_of_isIso _ (fun _ ↦ by dsimp; infer_instance)

end

end Derives

variable (Φ) in
lemma isLeftDerivedFunctor_of_isLeftDerivabilityStructure
    [Φ.IsLeftDerivabilityStructure]
    {L₂ : C₂ ⥤ D₂} [L₂.IsLocalization W₂] {LF : D₂ ⥤ H}
    (α : L₂ ⋙ LF ⟶ F) (hα : ∀ (X₁ : C₁), IsIso (α.app (Φ.functor.obj X₁))) :
    LF.IsLeftDerivedFunctor α W₂ :=
  (Derives.of_isIso_app_functor_obj' α hα).isLeftDerivedFunctor_of_isIso _ hα

end LocalizerMorphism

end CategoryTheory
end
end

/-! ### WeilConjectures.FromJoel.CategoryTheory.GuitartExact.Basic -/
section
set_option backward.defeqAttrib.useBackward true

section

universe v₁ v₂ v₃ v₄ v₁' v₂' v₃' v₄' u₁ u₂ u₃ u₄ u₁' u₂' u₃' u₄'

namespace CategoryTheory

open Limits

namespace IsConnected

variable {C D : Type*} [Category* C] [Category* D]

instance [IsConnected C] [IsConnected D] : IsConnected (C × D) := by
  apply zigzag_isConnected
  intro ⟨X₁, Y₁⟩ ⟨X₂, Y₂⟩
  exact (zigzag_obj_of_zigzag (Functor.prod' (𝟭 C) ((Functor.const C).obj Y₁))
      (isPreconnected_zigzag X₁ X₂)).trans
    (zigzag_obj_of_zigzag (Functor.prod' ((Functor.const D).obj X₂) (𝟭 D))
      (isPreconnected_zigzag Y₁ Y₂))

end IsConnected

open Category

namespace TwoSquare

variable {C₁ : Type u₁} {C₂ : Type u₂} {C₃ : Type u₃} {C₄ : Type u₄}
  [Category.{v₁} C₁] [Category.{v₂} C₂] [Category.{v₃} C₃] [Category.{v₄} C₄]
  {T : C₁ ⥤ C₂} {L : C₁ ⥤ C₃} {R : C₂ ⥤ C₄} {B : C₃ ⥤ C₄}
  (w : TwoSquare T L R B)

/- The instance `[L.IsEquivalence] [R.IsEquivalence] [IsIso w.natTrans] : GuitartExact w`
from the original branch is already available in mathlib as
`TwoSquare.guitartExact_of_isEquivalence_of_isIso`. -/

section prod

variable {C₁' : Type u₁'} {C₂' : Type u₂'} {C₃' : Type u₃'} {C₄' : Type u₄'}
  [Category.{v₁'} C₁'] [Category.{v₂'} C₂'] [Category.{v₃'} C₃'] [Category.{v₄'} C₄']
  {T' : C₁' ⥤ C₂'} {L' : C₁' ⥤ C₃'} {R' : C₂' ⥤ C₄'} {B' : C₃' ⥤ C₄'}
  (w' : TwoSquare T' L' R' B')

def prod : TwoSquare (T.prod T') (L.prod L') (R.prod R') (B.prod B') := NatTrans.prod w w'

section

variable {Y₂ : C₂ × C₂'} {Y₃ : C₃ × C₃'} (g : (R.prod R').obj Y₂ ⟶ (B.prod B').obj Y₃)

namespace JRightwardsProdEquivalence

@[simp]
def functorObj (X : StructuredArrowRightwards (w.prod w') g) :
    (StructuredArrowRightwards w g.1) × (StructuredArrowRightwards w' g.2) :=
  ⟨StructuredArrowRightwards.mk w g.1 _ X.hom.left.1 X.right.hom.1 (by
      have := congr_arg _root_.Prod.fst X.hom.w
      dsimp at this
      simp only [comp_id] at this
      exact this),
    StructuredArrowRightwards.mk w' g.2 _ X.hom.left.2 X.right.hom.2 (by
      have := congr_arg _root_.Prod.snd X.hom.w
      dsimp at this
      simp only [comp_id] at this
      exact this)⟩

set_option backward.isDefEq.respectTransparency false in
@[simps]
def functor : StructuredArrowRightwards (w.prod w') g ⥤
    (StructuredArrowRightwards w g.1) × (StructuredArrowRightwards w' g.2) where
  obj X := functorObj w w' g X
  map {X Y} f :=
    ⟨StructuredArrow.homMk (CostructuredArrow.homMk f.right.left.1) (by
          ext
          have eq := StructuredArrow.w f
          dsimp at eq ⊢
          rw [← eq]
          rfl),
      StructuredArrow.homMk (CostructuredArrow.homMk f.right.left.2) (by
          ext
          have eq := StructuredArrow.w f
          dsimp at eq ⊢
          rw [← eq]
          rfl)⟩
  map_id _ := rfl
  map_comp f g := rfl

@[simp]
def inverseObj (X : (StructuredArrowRightwards w g.1) × (StructuredArrowRightwards w' g.2)) :
  StructuredArrowRightwards (w.prod w') g :=
  StructuredArrowRightwards.mk _ _ ⟨X.1.right.left, X.2.right.left⟩
    ⟨X.1.hom.left, X.2.hom.left⟩ ⟨X.1.right.hom, X.2.right.hom⟩ (by
      dsimp
      ext
      · have := X.1.hom.w
        dsimp at this
        simp only [comp_id] at this
        exact this
      · have := X.2.hom.w
        dsimp at this
        simp only [comp_id] at this
        exact this)

@[simps]
def inverse : (StructuredArrowRightwards w g.1) × (StructuredArrowRightwards w' g.2) ⥤
    StructuredArrowRightwards (w.prod w') g where
  obj X := inverseObj w w' g X
  map {X Y} f := StructuredArrow.homMk
    (CostructuredArrow.homMk ⟨f.1.right.left, f.2.right.left⟩ (by
      dsimp
      ext
      · exact CostructuredArrow.w f.1.right
      · exact CostructuredArrow.w f.2.right)) (by
      dsimp
      ext
      · have eq := StructuredArrow.w f.1
        dsimp at eq ⊢
        rw [← eq]
        rfl
      · have eq := StructuredArrow.w f.2
        dsimp at eq ⊢
        rw [← eq]
        rfl)
  map_id _ := rfl
  map_comp _ _ := rfl

end JRightwardsProdEquivalence

set_option backward.isDefEq.respectTransparency false in
@[simps]
def StructuredArrowRightwardsProdEquivalence :
    StructuredArrowRightwards (w.prod w') g ≌
      (StructuredArrowRightwards w g.1) × (StructuredArrowRightwards w' g.2) where
  functor := JRightwardsProdEquivalence.functor w w' g
  inverse := JRightwardsProdEquivalence.inverse w w' g
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp X := by
    dsimp
    erw [comp_id, comp_id]
    rfl

end

instance GuitartExact.prod [w.GuitartExact] [w'.GuitartExact] :
    (w.prod w').GuitartExact := by
  rw [guitartExact_iff_isConnected_rightwards]
  rintro Y₂ Y₃ g
  exact isConnected_of_equivalent (StructuredArrowRightwardsProdEquivalence w w' g).symm

end prod

end TwoSquare

end CategoryTheory
end
end

/-! ### WeilConjectures.FromJoel.CategoryTheory.Localization.DerivabilityStructure.Product -/
section
section

namespace CategoryTheory

open Category Localization

variable {C₁ D₁ C₂ D₂ : Type*} {C₂ : Type*}
  [Category C₁] [Category C₂] [Category D₁] [Category D₂]
  {W₁ : MorphismProperty C₁} {W₁' : MorphismProperty D₁}
  {W₂ : MorphismProperty C₂} {W₂' : MorphismProperty D₂}

namespace LocalizerMorphism

variable (Φ₁ : LocalizerMorphism W₁ W₁') (Φ₂ : LocalizerMorphism W₂ W₂')

def prod : LocalizerMorphism (W₁.prod W₂) (W₁'.prod W₂') where
  functor := Φ₁.functor.prod Φ₂.functor
  map := fun _ _ ⟨f₁, f₂⟩ ⟨h₁, h₂⟩ => ⟨Φ₁.map f₁ h₁, Φ₂.map f₂ h₂⟩

variable {Φ₁ Φ₂}

def RightResolution.prod {X₁ : D₁} {X₂ : D₂} (R₁ : Φ₁.RightResolution X₁)
    (R₂ : Φ₂.RightResolution X₂) : (Φ₁.prod Φ₂).RightResolution ⟨X₁, X₂⟩ where
  X₁ := ⟨R₁.X₁, R₂.X₁⟩
  w := ⟨R₁.w, R₂.w⟩
  hw := ⟨R₁.hw, R₂.hw⟩

def LeftResolution.prod {X₁ : D₁} {X₂ : D₂} (R₁ : Φ₁.LeftResolution X₁)
    (R₂ : Φ₂.LeftResolution X₂) : (Φ₁.prod Φ₂).LeftResolution ⟨X₁, X₂⟩ where
  X₁ := ⟨R₁.X₁, R₂.X₁⟩
  w := ⟨R₁.w, R₂.w⟩
  hw := ⟨R₁.hw, R₂.hw⟩

variable (Φ₁ Φ₂)

instance [Φ₁.HasRightResolutions] [Φ₂.HasRightResolutions] :
    (Φ₁.prod Φ₂).HasRightResolutions := fun ⟨X₁, X₂⟩ => by
  refine ⟨RightResolution.prod ?_ ?_⟩
  all_goals apply Classical.arbitrary

instance [Φ₁.HasLeftResolutions] [Φ₂.HasLeftResolutions] :
    (Φ₁.prod Φ₂).HasLeftResolutions := fun ⟨X₁, X₂⟩ => by
  refine ⟨LeftResolution.prod ?_ ?_⟩
  all_goals apply Classical.arbitrary

variable [W₁.ContainsIdentities] [W₂.ContainsIdentities]
  [W₁'.ContainsIdentities] [W₂'.ContainsIdentities]

instance [Φ₁.IsRightDerivabilityStructure] [Φ₂.IsRightDerivabilityStructure] :
    (Φ₁.prod Φ₂).IsRightDerivabilityStructure := by
  rw [(Φ₁.prod Φ₂).isRightDerivabilityStructure_iff (W₁.Q.prod W₂.Q) (W₁'.Q.prod W₂'.Q)
    ((Φ₁.localizedFunctor W₁.Q W₁'.Q).prod (Φ₂.localizedFunctor W₂.Q W₂'.Q))
    (NatIso.prod (Φ₁.catCommSq W₁.Q W₁'.Q).iso (Φ₂.catCommSq W₂.Q W₂'.Q).iso)]
  have := Φ₁.guitartExact_of_isRightDerivabilityStructure W₁.Q W₁'.Q
  have := Φ₂.guitartExact_of_isRightDerivabilityStructure W₂.Q W₂'.Q
  apply TwoSquare.GuitartExact.prod

instance {D : Type*} [Category D] (L : C₁ᵒᵖ × C₂ᵒᵖ ⥤ D)
    [L.IsLocalization (W₁.op.prod W₂.op)] :
    ((prodOpEquiv C₁ (D := C₂)).functor ⋙ L).IsLocalization (W₁.prod W₂).op :=
  Functor.IsLocalization.of_equivalence_source L (W₁.op.prod W₂.op) _ (W₁.prod W₂).op
    (prodOpEquiv C₁ (D := C₂)).symm (by
      rintro _ _ _ ⟨h₁, h₂⟩
      simp only [Equivalence.symm_functor, MorphismProperty.inverseImage_iff]
      exact MorphismProperty.le_isoClosure _ _ ⟨h₁, h₂⟩) (by
      rintro _ _ _ ⟨h₁, h₂⟩
      exact Localization.inverts L (W₁.op.prod W₂.op) _ ⟨h₁, h₂⟩) (Iso.refl _)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
instance [Φ₁.IsLeftDerivabilityStructure] [Φ₂.IsLeftDerivabilityStructure] :
    (Φ₁.prod Φ₂).IsLeftDerivabilityStructure := by
  rw [isLeftDerivabilityStructure_iff_op]
  let L := W₁.op.Q.prod W₂.op.Q
  let L' := W₁'.op.Q.prod W₂'.op.Q
  let F := (Φ₁.op.prod Φ₂.op).functor
  let F' := (Φ₁.op.prod Φ₂.op).localizedFunctor L L'
  let e : F ⋙ L' ≅ L ⋙ F' := ((Φ₁.op.prod Φ₂.op).catCommSq L L').iso
  have he := (Φ₁.op.prod Φ₂.op).guitartExact_of_isRightDerivabilityStructure' _ _ _ e
  let E := prodOpEquiv C₁ (D := C₂)
  let E' := prodOpEquiv D₁ (D := D₂)
  let w : (Φ₁.prod Φ₂).op.functor ⋙ (prodOpEquiv D₁ (D := D₂)).functor ≅
    E.functor ⋙ F := Iso.refl _
  rw [isRightDerivabilityStructure_iff (Φ₁.prod Φ₂).op (E.functor ⋙ L)
    (E'.functor ⋙ L') _ (Functor.isoWhiskerLeft E.functor e)]
  have : (Functor.isoWhiskerLeft E.functor e).hom = TwoSquare.vComp w.hom e.hom := by
    ext ⟨X₁, X₂⟩ <;> simp [w, L']
  rw [this]
  infer_instance

end LocalizerMorphism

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

section

variable (LF' LF'' : D₁ ⥤ D₂ ⥤ H) {F' F'' : C₁ ⥤ C₂ ⥤ H}
  (α' : (((whiskeringLeft₂ H).obj L₁).obj L₂).obj LF' ⟶ F')
  (α'' : (((whiskeringLeft₂ H).obj L₁).obj L₂).obj LF'' ⟶ F'')
  [LF.IsLeftDerivedFunctor₂ α W₁ W₂]

noncomputable def leftDerived₂NatTrans (τ : F' ⟶ F) : LF' ⟶ LF :=
  leftDerived₂Lift LF α W₁ W₂ LF' (α' ≫ τ)

@[reassoc (attr := simp)]
lemma leftDerived₂NatTrans_fac (τ : F' ⟶ F) :
    (((whiskeringLeft₂ H).obj L₁).obj L₂).map (leftDerived₂NatTrans LF α W₁ W₂ LF' α' τ) ≫ α =
      α' ≫ τ := by
  simp [leftDerived₂NatTrans]

@[reassoc (attr := simp)]
lemma leftDerived₂NatTrans_app_app (τ : F' ⟶ F) (X₁ : C₁) (X₂ : C₂) :
    ((leftDerived₂NatTrans LF α W₁ W₂ LF' α' τ).app (L₁.obj X₁)).app (L₂.obj X₂) ≫
        (α.app X₁).app X₂ = (α'.app X₁).app X₂ ≫ (τ.app X₁).app X₂ := by
  simp [leftDerived₂NatTrans]

@[simp]
lemma leftDerived₂NatTrans_id :
    leftDerived₂NatTrans LF α W₁ W₂ LF α (𝟙 F) = 𝟙 LF :=
  leftDerived₂_ext LF α W₁ W₂ _ _ _ (by simp)

variable [LF'.IsLeftDerivedFunctor₂ α' W₁ W₂]

@[reassoc (attr := simp)]
lemma leftDerived₂NatTrans_comp (τ' : F'' ⟶ F') (τ : F' ⟶ F) :
    leftDerived₂NatTrans LF' α' W₁ W₂ LF'' α'' τ' ≫ leftDerived₂NatTrans LF α W₁ W₂ LF' α' τ =
      leftDerived₂NatTrans LF α W₁ W₂ LF'' α'' (τ' ≫ τ) :=
  leftDerived₂_ext LF α W₁ W₂ _ _ _ (by simp)

@[simps]
noncomputable def leftDerived₂NatIso (τ : F' ≅ F) : LF' ≅ LF where
  hom := leftDerived₂NatTrans LF α W₁ W₂ LF' α' τ.hom
  inv := leftDerived₂NatTrans LF' α' W₁ W₂ LF α τ.inv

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

/-! ### WeilConjectures.FromJoel.CategoryTheory.Localization.DerivabilityStructure.DerivesTwo -/
section
section

universe v₁₀ v₂₀ v₁ v₂ v₃ u₁₀ u₂₀ u₁ u₂ u₃

namespace CategoryTheory

open Limits Category _root_.CategoryTheory.Functor

namespace MorphismProperty

variable {C₁ C₂ D : Type*} [Category C₁] [Category C₂] [Category D]

set_option backward.defeqAttrib.useBackward true in
lemma prod_isInvertedBy_iff (W₁ : MorphismProperty C₁)
    (W₂ : MorphismProperty C₂) [W₁.ContainsIdentities] [W₂.ContainsIdentities]
    (F : C₁ × C₂ ⥤ D) :
    (W₁.prod W₂).IsInvertedBy F ↔
      (∀ (X₂ : C₂), W₁.IsInvertedBy (Functor.prod' (𝟭 _) ((Functor.const _).obj X₂) ⋙ F)) ∧
      (∀ (X₁ : C₁), W₂.IsInvertedBy (Functor.prod' ((Functor.const _).obj X₁) (𝟭 _) ⋙ F)) :=
  ⟨fun hF ↦ ⟨fun X₂ _ _ _ hf ↦ hF _ ⟨hf, by simpa using W₂.id_mem _⟩,
      fun X₁ _ _ _ hf ↦ hF _ ⟨by simpa using W₁.id_mem _, hf⟩⟩,
    fun ⟨hF₁, hF₂⟩ ⟨X₁, X₂⟩ ⟨Y₁, Y₂⟩ ⟨f₁, f₂⟩ ⟨hf₁, hf₂⟩ ↦ by
      let α : (X₁, X₂) ⟶ (Y₁, X₂) := (f₁, 𝟙 X₂)
      let β : (Y₁, X₂) ⟶ (Y₁, Y₂) := (𝟙 Y₁, f₂)
      have : IsIso (F.map α) := hF₁ X₂ _ hf₁
      have : IsIso (F.map β) := hF₂ Y₁ _ hf₂
      simpa only [← F.map_comp, prod_comp, comp_id, id_comp, α, β] using
        (inferInstance : IsIso (F.map α ≫ F.map β))⟩

end MorphismProperty

variable {C₁₀ : Type u₁₀} {C₂₀ : Type u₂₀}
  {C₁ : Type u₁} {C₂ : Type u₂} {H : Type u₃} {D₁ D₂ : Type*}
  [Category.{v₁₀} C₁₀] [Category.{v₂₀} C₂₀]
  [Category.{v₁} C₁] [Category.{v₂} C₂] [Category.{v₃} H]
  [Category D₁] [Category D₂]
  {W₁₀ : MorphismProperty C₁₀} {W₂₀ : MorphismProperty C₂₀}
  {W₁ : MorphismProperty C₁} {W₂ : MorphismProperty C₂}

namespace LocalizerMorphism

variable (Φ₁ : LocalizerMorphism W₁₀ W₁) (Φ₂ : LocalizerMorphism W₂₀ W₂)
  (F : C₁ ⥤ C₂ ⥤ H)

abbrev Derives₂ : Prop :=
  (Φ₁.prod Φ₂).Derives (uncurry.obj F)

variable [W₁₀.ContainsIdentities] [W₂₀.ContainsIdentities]

set_option backward.defeqAttrib.useBackward true in
lemma derives₂_iff :
    Derives₂ Φ₁ Φ₂ F ↔
      (∀ (X₂₀ : C₂₀), W₁₀.IsInvertedBy (Φ₁.functor ⋙ F.flip.obj (Φ₂.functor.obj X₂₀))) ∧
      (∀ (X₁₀ : C₁₀), W₂₀.IsInvertedBy (Φ₂.functor ⋙ F.obj (Φ₁.functor.obj X₁₀))) := by
  change (W₁₀.prod W₂₀).IsInvertedBy (Φ₁.functor.prod Φ₂.functor ⋙ uncurry.obj F) ↔ _
  simp only [MorphismProperty.prod_isInvertedBy_iff]
  apply and_congr <;> apply forall_congr' <;> intro <;>
    simp [MorphismProperty.IsInvertedBy]

namespace Derives₂

variable {Φ₁ Φ₂ F} (h : Derives₂ Φ₁ Φ₂ F)

variable [Φ₁.IsLeftDerivabilityStructure] [Φ₂.IsLeftDerivabilityStructure]
  [W₁.ContainsIdentities] [W₂.ContainsIdentities]

include h in
lemma hasLeftDerivedFunctor₂ : F.HasLeftDerivedFunctor₂ W₁ W₂ :=
  Derives.hasLeftDerivedFunctor h

include h in
lemma isIso_of_isLeftDerivabilityStructure
    {L₁ : C₁ ⥤ D₁} {L₂ : C₂ ⥤ D₂} [L₁.IsLocalization W₁]
    [L₂.IsLocalization W₂] {LF : D₁ ⥤ D₂ ⥤ H}
    (α : (((whiskeringLeft₂ H).obj L₁).obj L₂).obj LF ⟶ F)
    (X₁ : C₁₀) (X₂ : C₂₀) [LF.IsLeftDerivedFunctor₂ α W₁ W₂] :
    IsIso ((α.app (Φ₁.functor.obj X₁)).app (Φ₂.functor.obj X₂)) :=
  h.isIso_of_isLeftDerivedFunctor (Functor.whiskeringLeft₂Equiv α) ⟨X₁, X₂⟩

end Derives₂

end LocalizerMorphism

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

/-! ### WeilConjectures.FromJoel.CategoryTheory.Localization.DerivabilityStructure.DerivesThree -/
section
section

namespace CategoryTheory

open Limits Category _root_.CategoryTheory.Functor

variable {C₁₀ C₂₀ C₃₀ C₁ C₂ C₃ D₁ D₂ D₃ H : Type*}
  [Category C₁₀] [Category C₂₀] [Category C₃₀]
  [Category C₁] [Category C₂] [Category C₃]
  [Category D₁] [Category D₂] [Category D₃] [Category H]
  {W₁₀ : MorphismProperty C₁₀} {W₂₀ : MorphismProperty C₂₀} {W₃₀ : MorphismProperty C₃₀}
  {W₁ : MorphismProperty C₁} {W₂ : MorphismProperty C₂} {W₃ : MorphismProperty C₃}

namespace LocalizerMorphism

variable (Φ₁ : LocalizerMorphism W₁₀ W₁) (Φ₂ : LocalizerMorphism W₂₀ W₂)
  (Φ₃ : LocalizerMorphism W₃₀ W₃) (F : C₁ ⥤ C₂ ⥤ C₃ ⥤ H)

abbrev Derives₃ : Prop :=
  (Φ₁.prod (Φ₂.prod Φ₃)).Derives (uncurry₃.obj F)

variable [W₁₀.ContainsIdentities] [W₂₀.ContainsIdentities] [W₃₀.ContainsIdentities]

namespace Derives₃

variable {Φ₁ Φ₂ Φ₃ F} (h : Derives₃ Φ₁ Φ₂ Φ₃ F)
  [Φ₁.IsLeftDerivabilityStructure] [Φ₂.IsLeftDerivabilityStructure]
  [Φ₃.IsLeftDerivabilityStructure] [W₁.ContainsIdentities] [W₂.ContainsIdentities]
  [W₃.ContainsIdentities]

include h in
lemma isIso_of_isLeftDerivabilityStructure
    {L₁ : C₁ ⥤ D₁} {L₂ : C₂ ⥤ D₂} {L₃ : C₃ ⥤ D₃} [L₁.IsLocalization W₁]
    [L₂.IsLocalization W₂] [L₃.IsLocalization W₃] {LF : D₁ ⥤ D₂ ⥤ D₃ ⥤ H}
    (α : ((((whiskeringLeft₃ H).obj L₁).obj L₂).obj L₃).obj LF ⟶ F)
    (X₁ : C₁₀) (X₂ : C₂₀) (X₃ : C₃₀) [LF.IsLeftDerivedFunctor₃ α W₁ W₂ W₃] :
    IsIso (((α.app (Φ₁.functor.obj X₁)).app (Φ₂.functor.obj X₂)).app (Φ₃.functor.obj X₃)) :=
  h.isIso_of_isLeftDerivedFunctor (Functor.whiskeringLeft₃Equiv α) ⟨X₁, X₂, X₃⟩

end Derives₃

variable {F} in
lemma isLeftDerivedFunctor₃_of_isLeftDerivabilityStructure
    [W₁.ContainsIdentities] [W₂.ContainsIdentities] [W₃.ContainsIdentities]
    [Φ₁.IsLeftDerivabilityStructure] [Φ₂.IsLeftDerivabilityStructure]
    [Φ₃.IsLeftDerivabilityStructure]
    {L₁ : C₁ ⥤ D₁} {L₂ : C₂ ⥤ D₂} {L₃ : C₃ ⥤ D₃} [L₁.IsLocalization W₁]
    [L₂.IsLocalization W₂] [L₃.IsLocalization W₃] {LF : D₁ ⥤ D₂ ⥤ D₃ ⥤ H}
    (α : ((((whiskeringLeft₃ H).obj L₁).obj L₂).obj L₃).obj LF ⟶ F)
    (hα : ∀ (X₁₀ : C₁₀) (X₂₀ : C₂₀) (X₃₀ : C₃₀),
      IsIso (((α.app (Φ₁.functor.obj X₁₀)).app (Φ₂.functor.obj X₂₀)).app (Φ₃.functor.obj X₃₀))) :
    LF.IsLeftDerivedFunctor₃ α W₁ W₂ W₃ := by
  apply (Φ₁.prod (Φ₂.prod Φ₃)).isLeftDerivedFunctor_of_isLeftDerivabilityStructure
  rintro ⟨X₁, X₂, X₃⟩
  apply hα

end LocalizerMorphism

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

/-! ### WeilConjectures.FromJoel.CategoryTheory.Localization.DerivabilityStructure.DerivesFour -/
section
section

namespace CategoryTheory

open Limits Category

variable {C₁₀ C₂₀ C₃₀ C₄₀ C₁ C₂ C₃ C₄ D₁ D₂ D₃ D₄ H : Type*}
  [Category C₁₀] [Category C₂₀] [Category C₃₀] [Category C₄₀]
  [Category C₁] [Category C₂] [Category C₃] [Category C₄]
  [Category D₁] [Category D₂] [Category D₃] [Category D₄] [Category H]
  {W₁₀ : MorphismProperty C₁₀} {W₂₀ : MorphismProperty C₂₀} {W₃₀ : MorphismProperty C₃₀}
  {W₄₀ : MorphismProperty C₄₀} {W₁ : MorphismProperty C₁} {W₂ : MorphismProperty C₂}
  {W₃ : MorphismProperty C₃} {W₄ : MorphismProperty C₄}

namespace LocalizerMorphism

variable (Φ₁ : LocalizerMorphism W₁₀ W₁) (Φ₂ : LocalizerMorphism W₂₀ W₂)
  (Φ₃ : LocalizerMorphism W₃₀ W₃) (Φ₄ : LocalizerMorphism W₄₀ W₄)
  (F : C₁ ⥤ C₂ ⥤ C₃ ⥤ C₄ ⥤ H)

abbrev Derives₄ : Prop :=
  (Φ₁.prod (Φ₂.prod (Φ₃.prod Φ₄))).Derives (uncurry₄.obj F)

variable [W₁₀.ContainsIdentities] [W₂₀.ContainsIdentities] [W₃₀.ContainsIdentities]
  [W₄₀.ContainsIdentities]

namespace Derives₄

variable {Φ₁ Φ₂ Φ₃ Φ₄ F} (h : Derives₄ Φ₁ Φ₂ Φ₃ Φ₄ F)
  [Φ₁.IsLeftDerivabilityStructure] [Φ₂.IsLeftDerivabilityStructure]
  [Φ₃.IsLeftDerivabilityStructure] [Φ₄.IsLeftDerivabilityStructure]
  [W₁.ContainsIdentities] [W₂.ContainsIdentities]
  [W₃.ContainsIdentities] [W₄.ContainsIdentities]

include h in
lemma isIso_of_isLeftDerivabilityStructure
    {L₁ : C₁ ⥤ D₁} {L₂ : C₂ ⥤ D₂} {L₃ : C₃ ⥤ D₃} {L₄ : C₄ ⥤ D₄} [L₁.IsLocalization W₁]
    [L₂.IsLocalization W₂] [L₃.IsLocalization W₃] [L₄.IsLocalization W₄]
    {LF : D₁ ⥤ D₂ ⥤ D₃ ⥤ D₄ ⥤ H}
    (α : (((((whiskeringLeft₄ H).obj L₁).obj L₂).obj L₃).obj L₄).obj LF ⟶ F)
    (X₁ : C₁₀) (X₂ : C₂₀) (X₃ : C₃₀) (X₄ : C₄₀) [LF.IsLeftDerivedFunctor₄ α W₁ W₂ W₃ W₄] :
    IsIso ((((α.app (Φ₁.functor.obj X₁)).app (Φ₂.functor.obj X₂)).app
      (Φ₃.functor.obj X₃)).app (Φ₄.functor.obj X₄)) :=
  h.isIso_of_isLeftDerivedFunctor (Functor.whiskeringLeft₄Equiv α) ⟨X₁, X₂, X₃, X₄⟩

end Derives₄

variable {F} in
lemma isLeftDerivedFunctor₄_of_isLeftDerivabilityStructure
    [W₁.ContainsIdentities] [W₂.ContainsIdentities] [W₃.ContainsIdentities] [W₄.ContainsIdentities]
    [Φ₁.IsLeftDerivabilityStructure] [Φ₂.IsLeftDerivabilityStructure]
    [Φ₃.IsLeftDerivabilityStructure] [Φ₄.IsLeftDerivabilityStructure]
    {L₁ : C₁ ⥤ D₁} {L₂ : C₂ ⥤ D₂} {L₃ : C₃ ⥤ D₃} {L₄ : C₄ ⥤ D₄} [L₁.IsLocalization W₁]
    [L₂.IsLocalization W₂] [L₃.IsLocalization W₃] [L₄.IsLocalization W₄]
    {LF : D₁ ⥤ D₂ ⥤ D₃ ⥤ D₄ ⥤ H}
    (α : (((((whiskeringLeft₄ H).obj L₁).obj L₂).obj L₃).obj L₄).obj LF ⟶ F)
    (hα : ∀ (X₁₀ : C₁₀) (X₂₀ : C₂₀) (X₃₀ : C₃₀) (X₄₀ : C₄₀),
      IsIso ((((α.app (Φ₁.functor.obj X₁₀)).app (Φ₂.functor.obj X₂₀)).app
        (Φ₃.functor.obj X₃₀)).app (Φ₄.functor.obj X₄₀))) :
    LF.IsLeftDerivedFunctor₄ α W₁ W₂ W₃ W₄ := by
  apply (Φ₁.prod (Φ₂.prod (Φ₃.prod Φ₄))).isLeftDerivedFunctor_of_isLeftDerivabilityStructure
  rintro ⟨X₁, X₂, X₃, X₄⟩
  apply hα

end LocalizerMorphism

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

end LaxMonoidal

namespace OplaxMonoidal

variable (F : C ⥤ D) [F.OplaxMonoidal]

set_option backward.defeqAttrib.useBackward true in
@[simps!]
noncomputable def δNatTrans :
    (Functor.postcompose₂.obj F).obj (curriedTensor C) ⟶
      (((whiskeringLeft₂ D).obj F).obj F).obj (curriedTensor D) where
  app X₁ := { app X₂ := δ F X₁ X₂ }

end OplaxMonoidal

namespace LaxMonoidal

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

/-! ### WeilConjectures.FromJoel.CategoryTheory.Localization.DerivabilityStructure.Monoidal -/
section
section

namespace CategoryTheory

open _root_.CategoryTheory.Functor

namespace NatTrans

set_option backward.defeqAttrib.useBackward true in
lemma isIso_app_app_iff_of_iso
    {C₁ C₂ D : Type*} [Category C₁] [Category C₂] [Category D] {F G : C₁ ⥤ C₂ ⥤ D}
    (τ : F ⟶ G) {X₁ Y₁ : C₁} (e₁ : X₁ ≅ Y₁) {X₂ Y₂ : C₂} (e₂ : X₂ ≅ Y₂) :
    IsIso ((τ.app X₁).app X₂) ↔ IsIso ((τ.app Y₁).app Y₂) := by
  apply (MorphismProperty.isomorphisms D).arrow_mk_iso_iff
  refine Arrow.isoMk ((F.mapIso e₁).app X₂ ≪≫ (F.obj Y₁).mapIso e₂)
    ((G.mapIso e₁).app X₂ ≪≫ (G.obj Y₁).mapIso e₂) ?_
  dsimp
  rw [Category.assoc, naturality, ← NatTrans.comp_app_assoc, naturality,
    NatTrans.comp_app_assoc]

end NatTrans

open MonoidalCategory

namespace LocalizerMorphism

variable {C₀ C D : Type*} [Category C₀] [Category C] [Category D]
  [MonoidalCategory C₀] [MonoidalCategory C]
  {W₀ : MorphismProperty C₀} {W : MorphismProperty C} (Φ : LocalizerMorphism W₀ W)
  [W₀.ContainsIdentities] [W.ContainsIdentities]
  [Φ.IsLeftDerivabilityStructure] [Φ.functor.Monoidal] (L : C ⥤ D)

abbrev DerivesMonoidalStructure [L.IsLocalization W] : Prop :=
  Derives₂ Φ Φ (curriedTensor C ⋙ (whiskeringRight C C D).obj L)

namespace DerivesMonoidalStructure

variable [L.IsLocalization W] (h : Φ.DerivesMonoidalStructure L)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
open Functor.Monoidal DerivedMonoidal in
include h in
lemma hasDerivedMonoidalCategory : L.HasDerivedMonoidalCategory W := by
  have : (curriedTensor C ⋙ (whiskeringRight C C (DerivedMonoidal L W)).obj
    (toDerivedMonoidal L W)).HasLeftDerivedFunctor₂ W W := h.hasLeftDerivedFunctor₂
  have : (bifunctor L W).IsLeftDerivedFunctor₂ (counit L W) W W := inferInstance
  have := h.isIso_of_isLeftDerivabilityStructure (counit L W)
  have isIso (X₁ X₂ : C) {X₁₀ X₂₀ : C₀} (e₁ : X₁ ≅ Φ.functor.obj X₁₀)
    (e₂ : X₂ ≅ Φ.functor.obj X₂₀) :
      IsIso (((counit L W).app X₁).app X₂) := by
    rw [NatTrans.isIso_app_app_iff_of_iso (counit L W) e₁ e₂]
    apply h.isIso_of_isLeftDerivabilityStructure (counit L W)
  exact {
    curriedTensor_hasLeftDerivedFunctor₂ := by infer_instance
    bifunctorFlipObjUnit_isLeftDerivedFunctor := by
      apply Φ.isLeftDerivedFunctor_of_isLeftDerivabilityStructure
      intro X₀
      exact isIso _ _ (Iso.refl _) (Functor.Monoidal.εIso Φ.functor)
    bifunctorObjUnit_isLeftDerivedFunctor := by
      apply Φ.isLeftDerivedFunctor_of_isLeftDerivabilityStructure
      intro X₀
      exact isIso _ _ (εIso Φ.functor) (Iso.refl _)
    trifunctor₁₂_isLeftDerivedFunctor₃ := by
      apply isLeftDerivedFunctor₃_of_isLeftDerivabilityStructure Φ Φ Φ
      intro X₁₀ X₂₀ X₃₀
      have := isIso _ (Φ.functor.obj X₃₀) (μIso Φ.functor X₁₀ X₂₀) (Iso.refl _)
      dsimp [counit₁₂]
      infer_instance
    trifunctor₂₃_isLeftDerivedFunctor₃ := by
      apply isLeftDerivedFunctor₃_of_isLeftDerivabilityStructure Φ Φ Φ
      intro X₁₀ X₂₀ X₃₀
      have := isIso (Φ.functor.obj X₁₀) _ (Iso.refl _) (μIso Φ.functor X₂₀ X₃₀)
      dsimp [counit₂₃]
      infer_instance
    quadrifunctorRight_isLeftDerivedFunctor₄ := by
      apply isLeftDerivedFunctor₄_of_isLeftDerivabilityStructure Φ Φ Φ Φ
      intro X₁₀ X₂₀ X₃₀ X₄₀
      have := isIso (Φ.functor.obj X₂₀) _ (Iso.refl _)
        (μIso Φ.functor X₃₀ X₄₀)
      have := isIso (Φ.functor.obj X₁₀) _ (Iso.refl _) (X₂₀ := X₂₀ ⊗ X₃₀ ⊗ X₄₀)
        ((Iso.refl _ ⊗ᵢ μIso _ _ _) ≪≫ μIso Φ.functor X₂₀ (X₃₀ ⊗ X₄₀))
      dsimp
      infer_instance }

noncomputable example : MonoidalCategory D :=
  have := h.hasDerivedMonoidalCategory
  inferInstanceAs (MonoidalCategory (DerivedMonoidal L W))

end DerivesMonoidalStructure

end LocalizerMorphism

end CategoryTheory
end
end

/-! ### WeilConjectures.FromJoel.CategoryTheory.Monoidal.KFlat -/
section
section

namespace CategoryTheory

variable {C D : Type*} [Category C] [MonoidalCategory C] [Category D]

open MonoidalCategory _root_.CategoryTheory.Functor

namespace MorphismProperty

variable (W : MorphismProperty C) (L : C ⥤ D)

def kFlat : ObjectProperty C := fun X ↦
  ObjectProperty.localizerMorphism W W (tensorLeft X) ∧
    ObjectProperty.localizerMorphism W W (tensorRight X)

instance [W.RespectsIso] : W.kFlat.IsClosedUnderIsomorphisms where
  of_iso := by
    rintro _ _ e ⟨h₁, h₂⟩
    exact ⟨(ObjectProperty.localizerMorphism W W).prop_of_iso ((curriedTensor C).mapIso e) h₁,
      (ObjectProperty.localizerMorphism W W).prop_of_iso ((curriedTensor C).flip.mapIso e) h₂⟩

section

variable {W}

lemma kFlat.whiskerLeft {X Y₁ Y₂ : C} (hX : W.kFlat X)
    {f : Y₁ ⟶ Y₂} (hf : W f) : W (X ◁ f) :=
  hX.1 _ hf

lemma kFlat.whiskerRight {Y X₁ X₂ : C} (hY : W.kFlat Y)
    {f : X₁ ⟶ X₂} (hf : W f) : W (f ▷ Y) :=
  hY.2 _ hf

end

set_option backward.defeqAttrib.useBackward true in
instance [W.RespectsIso] : W.kFlat.IsMonoidal where
  prop_unit :=
    ⟨fun _ _ _ hf ↦ (W.arrow_mk_iso_iff (CategoryTheory.Arrow.isoMk (λ_ _) (λ_ _))).2 hf,
      fun _ _ _ hf ↦ (W.arrow_mk_iso_iff (CategoryTheory.Arrow.isoMk (ρ_ _) (ρ_ _))).2 hf⟩
  prop_tensor X₁ X₂ hX₁ hX₂ :=
    ⟨fun _ _ _ hf ↦ (W.arrow_mk_iso_iff
        (CategoryTheory.Arrow.isoMk (α_ _ _ _) (α_ _ _ _))).2 (hX₁.whiskerLeft (hX₂.whiskerLeft hf)),
      fun _ _ _ hf ↦ (W.arrow_mk_iso_iff
        (CategoryTheory.Arrow.isoMk (α_ _ _ _) (α_ _ _ _))).1 (hX₂.whiskerRight (hX₁.whiskerRight hf))⟩

abbrev KFlat := W.kFlat.FullSubcategory

abbrev ιKFlat : W.KFlat ⥤ C := W.kFlat.ι

def WKFlat : MorphismProperty W.KFlat := W.inverseImage W.ιKFlat

instance [W.ContainsIdentities] : W.WKFlat.ContainsIdentities := by
  dsimp only [WKFlat]
  infer_instance

@[simps]
def localizerMorphismKFlat :
    LocalizerMorphism W.WKFlat W where
  functor := W.ιKFlat
  map := by rfl

set_option backward.defeqAttrib.useBackward true in
instance : W.localizerMorphismKFlat.functor.Faithful := by dsimp; infer_instance
set_option backward.defeqAttrib.useBackward true in
instance : W.localizerMorphismKFlat.functor.Full := by dsimp; infer_instance

instance [W.RespectsIso] :
    W.localizerMorphismKFlat.functor.Monoidal :=
  inferInstanceAs W.ιKFlat.Monoidal

instance : W.localizerMorphismKFlat.IsInduced where
  inverseImage_eq := rfl

lemma whiskerRight_of_kFlat [W.HasTwoOutOfThreeProperty]
    [W.localizerMorphismKFlat.HasLeftResolutions]
    {X₁ X₂ : C} (f : X₁ ⟶ X₂) (hf : W f) (hX₁ : W.kFlat X₁) (hX₂ : W.kFlat X₂) (Y : C) :
    W (f ▷ Y) := by
  obtain ⟨Y', hY', g, hg⟩ : ∃ (Y' : C) (hY : W.kFlat Y') (g : Y' ⟶ Y), W g := by
    have R : W.localizerMorphismKFlat.LeftResolution Y := Classical.arbitrary _
    exact ⟨R.X₁.obj, R.X₁.property, R.w, R.hw⟩
  rw [← W.precomp_iff _ _ (hX₁.whiskerLeft hg), whisker_exchange f g]
  exact W.comp_mem _ _ (hY'.whiskerRight hf) (hX₂.whiskerLeft hg)

lemma whiskerLeft_of_kFlat [W.HasTwoOutOfThreeProperty]
    [W.localizerMorphismKFlat.HasLeftResolutions]
    {Y₁ Y₂ : C} (g : Y₁ ⟶ Y₂) (hg : W g) (hY₁ : W.kFlat Y₁) (hY₂ : W.kFlat Y₂) (X : C) :
    W (X ◁ g) := by
  obtain ⟨X', hX', f, hf⟩ : ∃ (X' : C) (hX : W.kFlat X') (f : X' ⟶ X), W f := by
    have R : W.localizerMorphismKFlat.LeftResolution X := Classical.arbitrary _
    exact ⟨R.X₁.obj, R.X₁.property, R.w, R.hw⟩
  rw [← W.precomp_iff _ _ (hY₁.whiskerRight hf), ← whisker_exchange f g]
  exact W.comp_mem _ _ (hX'.whiskerLeft hg) (hY₂.whiskerRight hf)

lemma kFlat_derivesMonoidal [W.ContainsIdentities] [L.IsLocalization W] :
    W.localizerMorphismKFlat.DerivesMonoidalStructure L := by
  dsimp only [LocalizerMorphism.DerivesMonoidalStructure]
  rw [LocalizerMorphism.derives₂_iff]
  exact ⟨fun X _ _ _ hf ↦ Localization.inverts L W _ (X.2.whiskerRight hf),
    fun X _ _ _ hf ↦ Localization.inverts L W _ (X.2.whiskerLeft hf)⟩

instance [W.RespectsIso] [W.localizerMorphismKFlat.IsLeftDerivabilityStructure]
    [L.IsLocalization W] [W.ContainsIdentities] :
    L.HasDerivedMonoidalCategory W :=
  (W.kFlat_derivesMonoidal L).hasDerivedMonoidalCategory

lemma kFlat_prod_id_derives_curriedTensor [W.ContainsIdentities] [W.HasTwoOutOfThreeProperty]
    [W.localizerMorphismKFlat.HasLeftResolutions] [L.IsLocalization W] :
    LocalizerMorphism.Derives₂ W.localizerMorphismKFlat (LocalizerMorphism.id W)
      (curriedTensor C ⋙ (whiskeringRight C C D).obj L) := by
  rw [LocalizerMorphism.derives₂_iff]
  exact ⟨fun X₂ X₁ Y₁ f hf ↦ by dsimp; exact Localization.inverts L W _ (W.whiskerRight_of_kFlat _
      hf X₁.property Y₁.property _),
    fun X₁ X₂ Y₂ g hg ↦ Localization.inverts L W _ (X₁.property.whiskerLeft hg)⟩

lemma id_prod_kFlat_derives_curriedTensor [W.ContainsIdentities] [W.HasTwoOutOfThreeProperty]
    [W.localizerMorphismKFlat.HasLeftResolutions] [L.IsLocalization W] :
    LocalizerMorphism.Derives₂ (LocalizerMorphism.id W) W.localizerMorphismKFlat
      (curriedTensor C ⋙ (whiskeringRight C C D).obj L) := by
  rw [LocalizerMorphism.derives₂_iff]
  exact ⟨fun X₂ X₁ Y₁ f hf ↦ Localization.inverts L W _ (X₂.property.whiskerRight hf),
    fun X₁ X₂ Y₂ g hg ↦ Localization.inverts L W _
      (W.whiskerLeft_of_kFlat _ hg X₂.property Y₂.property _)⟩

end MorphismProperty

namespace DerivedMonoidal

variable (L : C ⥤ D) (W : MorphismProperty C) [W.RespectsIso]
  [W.localizerMorphismKFlat.IsLeftDerivabilityStructure]
  [L.IsLocalization W] [W.ContainsIdentities]
  [W.HasTwoOutOfThreeProperty]

set_option backward.isDefEq.respectTransparency false in
lemma isIso_counit_app_app_of_kFlat_right (X Y : C) (hY : W.kFlat Y) :
    IsIso (((counit L W).app X).app Y) :=
  have : (bifunctor L W).IsLeftDerivedFunctor₂ (counit L W) W W := inferInstance
  (W.id_prod_kFlat_derives_curriedTensor L).isIso_of_isLeftDerivabilityStructure _ X ⟨Y, hY⟩

set_option backward.isDefEq.respectTransparency false in
lemma isIso_counit_app_app_of_kFlat_left (X Y : C) (hX : W.kFlat X) :
    IsIso (((counit L W).app X).app Y) :=
  have : (bifunctor L W).IsLeftDerivedFunctor₂ (counit L W) W W := inferInstance
  (W.kFlat_prod_id_derives_curriedTensor L).isIso_of_isLeftDerivabilityStructure _ ⟨X, hX⟩ Y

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

/-! ### WeilConjectures.FromJoel.Algebra.Homology.BifunctorSingle -/
section
section

open CategoryTheory Limits HomologicalComplex ZeroObject

namespace CochainComplex

variable {C₁ C₂ D : Type*} [Category C₁] [Category C₂] [Category D]
  [HasZeroMorphisms C₁] [HasZeroMorphisms C₂] [Preadditive D] [HasZeroObject D]
  (F : C₁ ⥤ C₂ ⥤ D) [F.PreservesZeroMorphisms]
  [∀ (X₁ : C₁), (F.obj X₁).PreservesZeroMorphisms]

set_option backward.defeqAttrib.useBackward true in
instance [HasZeroObject C₁] (X₁ : C₁) (K₂ : CochainComplex C₂ ℤ) (x₁ : ℤ) :
    HomologicalComplex.HasMapBifunctor ((single C₁ (ComplexShape.up ℤ) x₁).obj X₁) K₂ F (.up ℤ) :=
  fun n ↦ by
    obtain ⟨x₂, rfl⟩ : ∃ (x₂ : ℤ), n = x₁ + x₂ := ⟨n - x₁, by simp⟩
    refine ⟨⟨Cofan.mk ((F.obj X₁).obj (K₂.X x₂)) (fun ⟨⟨p, q⟩, hpq⟩ ↦
      if hpq : p = x₁ ∧ q = x₂ then
        (F.map (singleObjXIsoOfEq (.up ℤ) x₁ X₁ p hpq.1).hom).app _ ≫ (F.obj X₁).map
          (eqToHom (by
            obtain rfl := hpq.2
            rfl))
        else 0), {
          desc s :=
            (F.map (singleObjXIsoOfEq (.up ℤ) x₁ X₁ x₁ rfl).inv).app _ ≫ s.ι.app ⟨⟨x₁, x₂⟩, by simp⟩
          fac s := by
            rintro ⟨⟨p, q⟩, hpq⟩
            simp only [Set.mem_preimage, Set.mem_singleton_iff, ComplexShape.π_def] at hpq
            by_cases hp : p = x₁
            · subst hp
              obtain rfl : q = x₂ := by omega
              simp
            · apply IsZero.eq_of_src
              dsimp
              apply IsZero.obj
              apply Functor.map_isZero
              exact isZero_single_obj_X _ _ _ _ hp
          uniq s m hm := by
            have := hm ⟨⟨x₁, x₂⟩, by simp⟩
            dsimp at this
            simp only [and_self, reduceDIte, CategoryTheory.Functor.map_id,
              Category.comp_id] at this
            simp [← this]
        }⟩⟩

instance [HasZeroObject C₂] (X₂ : C₂) (K₁ : CochainComplex C₁ ℤ) (x₂ : ℤ) :
    HomologicalComplex.HasMapBifunctor K₁ ((single C₂ (ComplexShape.up ℤ) x₂).obj X₂) F (.up ℤ) := by
  rw [← hasMapBifunctor_flip_iff]
  infer_instance

set_option backward.defeqAttrib.useBackward true in
@[simps inv]
noncomputable def mapBifunctorSingle₁XIso
    [HasZeroObject C₁] (X₁ : C₁) (K₂ : CochainComplex C₂ ℤ) (n : ℤ) :
    (HomologicalComplex.mapBifunctor ((single C₁ (.up ℤ) 0).obj X₁) K₂ F (.up ℤ)).X n ≅
      (((F.obj X₁).mapHomologicalComplex (.up ℤ)).obj K₂).X n where
  hom := mapBifunctorDesc (fun p q hpq ↦
    if hpq : p = 0 ∧ q = n then
      (F.map (singleObjXIsoOfEq (.up ℤ) 0 X₁ p hpq.1).hom).app _ ≫
        (F.obj X₁).map (eqToHom (by obtain rfl := hpq.2; rfl)) else 0)
  inv := (F.map (singleObjXSelf (.up ℤ) 0 X₁).inv).app _ ≫
      HomologicalComplex.ιMapBifunctor ((single C₁ (.up ℤ) 0).obj X₁) K₂ F (.up ℤ) 0 n n (by simp)
  hom_inv_id := by
    ext p q hpq
    simp only [ComplexShape.π_def] at hpq
    by_cases hp : p = 0
    · subst hp
      obtain rfl : n = q := by omega
      simp [singleObjXSelf]
    · apply IsZero.eq_of_src
      apply IsZero.obj
      apply Functor.map_isZero
      exact isZero_single_obj_X _ _ _ _ hp
  inv_hom_id := by simp [singleObjXSelf]

section
variable [HasZeroObject C₁] (X₁ : C₁)

set_option backward.defeqAttrib.useBackward true in
@[simps! inv_f]
noncomputable def mapBifunctorSingle₁Iso (K₂ : CochainComplex C₂ ℤ) :
    HomologicalComplex.mapBifunctor ((single C₁ (.up ℤ) 0).obj X₁) K₂ F (.up ℤ) ≅
      ((F.obj X₁).mapHomologicalComplex (.up ℤ)).obj K₂ :=
  (Hom.isoOfComponents (fun n ↦ (mapBifunctorSingle₁XIso F X₁ K₂ n).symm) (by
    rintro n _ rfl
    dsimp
    simp only [Category.assoc, NatTrans.naturality_assoc]
    congr 1
    rw [mapBifunctor.d_eq, Preadditive.comp_add, mapBifunctor.ι_D₁, mapBifunctor.ι_D₂,
      mapBifunctor.d₁_eq _ _ F _ (i₁' := 1) (by simp) _ _ (by dsimp; omega),
      single_obj_d, Functor.map_zero, zero_app, zero_comp, smul_zero, zero_add,
      mapBifunctor.d₂_eq _ _ F _ _ (i₂' := n + 1) (by simp) _ (by dsimp; omega)]
    dsimp
    simp only [one_smul])).symm

set_option backward.defeqAttrib.useBackward true in
@[reassoc (attr := simp)]
lemma mapBifunctorSingle₁Iso_inv_naturality {K₂ K₂' : CochainComplex C₂ ℤ} (φ : K₂ ⟶ K₂') :
    (mapBifunctorSingle₁Iso F X₁ K₂).inv ≫ mapBifunctorMap (𝟙 _) φ F (.up ℤ) =
      ((F.obj X₁).mapHomologicalComplex _).map φ ≫ (mapBifunctorSingle₁Iso F X₁ K₂').inv := by
  aesop_cat

@[reassoc (attr := simp)]
lemma mapBifunctorSingle₁Iso_hom_naturality {K₂ K₂' : CochainComplex C₂ ℤ} (φ : K₂ ⟶ K₂') :
    mapBifunctorMap (𝟙 _) φ F (.up ℤ) ≫ (mapBifunctorSingle₁Iso F X₁ K₂').hom =
      (mapBifunctorSingle₁Iso F X₁ K₂).hom ≫ ((F.obj X₁).mapHomologicalComplex _).map φ  := by
  rw [← cancel_epi (mapBifunctorSingle₁Iso F X₁ K₂).inv, Iso.inv_hom_id_assoc,
    mapBifunctorSingle₁Iso_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]

end

section

variable [HasZeroObject C₂] (X₂ : C₂)

@[simps! -isSimp hom inv]
noncomputable def mapBifunctorSingle₂Iso
    (K₁ : CochainComplex C₁ ℤ) :
    HomologicalComplex.mapBifunctor K₁ ((single C₂ (.up ℤ) 0).obj X₂) F (.up ℤ) ≅
      ((F.flip.obj X₂).mapHomologicalComplex (.up ℤ)).obj K₁ :=
  (mapBifunctorFlipIso _ _ _ _).symm ≪≫ mapBifunctorSingle₁Iso F.flip X₂ K₁

attribute [local simp] mapBifunctorSingle₂Iso_inv

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
lemma mapBifunctorSingle₂Iso_inv_naturality {K₁ K₁' : CochainComplex C₁ ℤ} (φ : K₁ ⟶ K₁') :
    (mapBifunctorSingle₂Iso F X₂ K₁).inv ≫ mapBifunctorMap φ (𝟙 _) F (.up ℤ) =
      ((F.flip.obj X₂).mapHomologicalComplex _).map φ ≫ (mapBifunctorSingle₂Iso F X₂ K₁').inv := by
  aesop_cat

@[reassoc (attr := simp)]
lemma mapBifunctorSingle₂Iso_hom_naturality {K₁ K₁' : CochainComplex C₁ ℤ} (φ : K₁ ⟶ K₁') :
    mapBifunctorMap φ (𝟙 _) F (.up ℤ) ≫ (mapBifunctorSingle₂Iso F X₂ K₁').hom =
      (mapBifunctorSingle₂Iso F X₂ K₁).hom ≫ ((F.flip.obj X₂).mapHomologicalComplex _).map φ := by
  rw [← cancel_epi (mapBifunctorSingle₂Iso F X₂ K₁).inv, Iso.inv_hom_id_assoc,
    mapBifunctorSingle₂Iso_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]

end

variable [∀ (K₁ : CochainComplex C₁ ℤ) (K₂ : CochainComplex C₂ ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂ F (.up ℤ)]

set_option backward.defeqAttrib.useBackward true in
@[simps! hom_app inv_app]
noncomputable def map₂HomologicalComplexObjSingleIso
    [HasZeroObject C₁] (X₁ : C₁) :
    (F.map₂HomologicalComplex (.up ℤ) (.up ℤ) (.up ℤ)).obj
        ((single C₁ (.up ℤ) 0).obj X₁) ≅
          (F.obj X₁).mapHomologicalComplex (.up ℤ) :=
  NatIso.ofComponents (mapBifunctorSingle₁Iso F X₁)

set_option backward.defeqAttrib.useBackward true in
@[simps! hom_app inv_app]
noncomputable def map₂HomologicalComplexFlipObjSingleIso
    [HasZeroObject C₂] (X₂ : C₂) :
    (F.map₂HomologicalComplex (.up ℤ) (.up ℤ) (.up ℤ)).flip.obj
        ((single C₂ (.up ℤ) 0).obj X₂) ≅
          (F.flip.obj X₂).mapHomologicalComplex (.up ℤ) :=
  NatIso.ofComponents (mapBifunctorSingle₂Iso F X₂)

end CochainComplex
end
end

/-! ### WeilConjectures.FromJoel.Algebra.Homology.BifunctorCommShift -/
section
section

open CategoryTheory Category Limits

namespace CategoryTheory.Quotient

/- The following declarations are adapted from the end of
`Mathlib/CategoryTheory/Shift/Quotient.lean` on the branch `jriou_localization`
of Joël Riou's mathlib fork (leanprover-community/mathlib4#25848): this final
block of that file is not yet in the pinned mathlib `v4.33.1`. -/

variable {C : Type*} [Category C] {D : Type*} [Category D]
  {r : HomRel C} (A : Type*) [AddMonoid A] [HasShift C A] [HasShift D A]
  [r.IsCompatibleWithShift A]

lemma commShiftOfFac_aux {F : Quotient r ⥤ D} {G : C ⥤ D}
    (e : functor r ⋙ F ≅ G) (x y : C) (f₁ f₂ : x ⟶ y)
    (h : r f₁ f₂) : G.map f₁ = G.map f₂ := by
  simp only [← NatIso.naturality_1 e]
  dsimp
  rw [Quotient.sound r h]

@[implicit_reducible]
noncomputable def commShiftOfFac {F : Quotient r ⥤ D} {G : C ⥤ D}
    (e : functor r ⋙ F ≅ G) [G.CommShift A] : F.CommShift A :=
  letI := liftCommShift G r A (commShiftOfFac_aux e)
  Functor.CommShift.ofIso (Quotient.natIsoLift _
    (lift.isLift r G (commShiftOfFac_aux e) ≪≫ e.symm)) A

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma natTransCommshift_of_fac {F : Quotient r ⥤ D} {G : C ⥤ D}
    (e : functor r ⋙ F ≅ G) [G.CommShift A] :
    letI := commShiftOfFac A e
    NatTrans.CommShift e.hom A := by
  let _ : F.CommShift A := commShiftOfFac A e
  let iso := lift.isLift r G (commShiftOfFac_aux e)
  let iso' := Quotient.natIsoLift _ (iso ≪≫ e.symm)
  have he (X : C) : e.hom.app X = iso'.inv.app ((functor r).obj X) :=
    (Category.comp_id _).symm
  have := Functor.CommShift.ofIso_compatibility iso' A
  constructor
  intro a
  ext X
  have h₁ := NatTrans.shift_app iso'.inv a ((functor r).obj X)
  have h₂ := NatTrans.shift_app_comm iso.inv a X
  dsimp [iso] at h₁ h₂ ⊢
  simpa [Functor.commShiftIso_comp_hom_app, he, h₁] using h₂.symm

end CategoryTheory.Quotient

variable {C₁ C₂ D : Type*} [Category C₁] [Category C₂] [Category D]

namespace CochainComplex

section

variable [Preadditive C₁] [Preadditive C₂] [Preadditive D]
  (F : C₁ ⥤ C₂ ⥤ D) [F.Additive]
  [∀ (X₁ : C₁), (F.obj X₁).Additive]
  [∀ (K₁ : CochainComplex C₁ ℤ) (K₂ : CochainComplex C₂ ℤ), HasMapBifunctor K₁ K₂ F]

lemma map₂CochainComplex_obj_commShiftIso_hom_app
    (K₁ : CochainComplex C₁ ℤ) (K₂ : CochainComplex C₂ ℤ) (y : ℤ) :
    ((F.map₂CochainComplex.obj K₁).commShiftIso y).hom.app K₂ =
      (mapBifunctorShift₂Iso K₁ K₂ F y).hom := rfl

lemma map₂CochainComplex_flip_obj_commShiftIso_hom_app
    (K₁ : CochainComplex C₁ ℤ) (K₂ : CochainComplex C₂ ℤ) (x : ℤ) :
    ((F.map₂CochainComplex.flip.obj K₂).commShiftIso x).hom.app K₁ =
      (mapBifunctorShift₁Iso K₁ K₂ F x).hom := rfl

end

end CochainComplex

namespace HomotopyCategory

variable [Preadditive C₁] [Preadditive C₂] [Preadditive D]
  (F : C₁ ⥤ C₂ ⥤ D) [F.Additive]
  [∀ (X₁ : C₁), (F.obj X₁).Additive]
  [∀ (K₁ : CochainComplex C₁ ℤ) (K₂ : CochainComplex C₂ ℤ),
    CochainComplex.HasMapBifunctor K₁ K₂ F]

noncomputable instance (K₁ : HomotopyCategory C₁ (.up ℤ)) :
    ((F.bifunctorMapHomotopyCategory (.up ℤ) (.up ℤ) (.up ℤ)).obj K₁).CommShift ℤ :=
  Quotient.commShiftOfFac ℤ (F.quotientCompBifunctorMapHomotopyObjIso
    (.up ℤ) (.up ℤ) (.up ℤ) K₁.as)

instance (K₁ : CochainComplex C₁ ℤ) :
    NatTrans.CommShift (F.quotientCompBifunctorMapHomotopyObjIso
      (.up ℤ) (.up ℤ) (.up ℤ) K₁).hom ℤ := by
  apply Quotient.natTransCommshift_of_fac

noncomputable instance (K₂ : HomotopyCategory C₂ (.up ℤ)) :
    ((F.bifunctorMapHomotopyCategory (.up ℤ) (.up ℤ) (.up ℤ)).flip.obj K₂).CommShift ℤ :=
  Quotient.commShiftOfFac ℤ (F.quotientCompBifunctorMapHomotopyFlipObjIso
    (.up ℤ) (.up ℤ) (.up ℤ) K₂.as)

instance (K₂ : CochainComplex C₂ ℤ) :
    NatTrans.CommShift (F.quotientCompBifunctorMapHomotopyFlipObjIso
      (.up ℤ) (.up ℤ) (.up ℤ) K₂).hom ℤ := by
  apply Quotient.natTransCommshift_of_fac

end HomotopyCategory
end
end

/-! ### WeilConjectures.FromJoel.Algebra.Homology.BifunctorMappingCone -/
section
section

open CategoryTheory Limits HomologicalComplex

variable {C₁ C₂ D : Type*} [Category C₁] [Category C₂] [Category D] [Preadditive D]

namespace CochainComplex

section

variable
  [Preadditive C₁] [HasZeroMorphisms C₂]
  {K₁ L₁ : CochainComplex C₁ ℤ} (φ : K₁ ⟶ L₁) (K₂ : CochainComplex C₂ ℤ)
  (F : C₁ ⥤ C₂ ⥤ D) [F.Additive]
  [∀ (X₁ : C₁), (F.obj X₁).PreservesZeroMorphisms]
  [HasHomotopyCofiber φ]

open HomComplex mappingCone

namespace mapBifunctorMappingCone₁Iso

variable [HomologicalComplex.HasMapBifunctor (mappingCone φ) K₂ F (ComplexShape.up ℤ)]

section

variable [HomologicalComplex.HasMapBifunctor K₁ K₂ F (ComplexShape.up ℤ)]

noncomputable def ι₁ : Cochain (HomologicalComplex.mapBifunctor K₁ K₂ F (.up ℤ))
    (HomologicalComplex.mapBifunctor (mappingCone φ) K₂ F (.up ℤ)) (-1) :=
  Cochain.mk (fun n m hnm ↦ mapBifunctorDesc (fun p q hpq ↦
    (F.map ((inl φ).v p (p - 1) (by omega))).app _ ≫
      HomologicalComplex.ιMapBifunctor _ _ _ _ _ _ _ (by dsimp at hpq ⊢; omega)))

@[reassoc]
lemma ι_ι₁ (p q n : ℤ) (hpq : p + q = n) (m : ℤ) (hnm : n + (-1) = m)
    (p' : ℤ) (hp' : p' + 1 = p) :
    HomologicalComplex.ιMapBifunctor K₁ K₂ F (.up ℤ) p q n hpq ≫ (ι₁ φ K₂ F).v n m hnm =
      (F.map ((inl φ).v p p' (by omega))).app _ ≫
        HomologicalComplex.ιMapBifunctor _ _ _ _ _ _ _ (by dsimp; omega) := by
  obtain rfl : p' = p - 1 := by omega
  simp [ι₁]

noncomputable def p₁₀ : Cochain (HomologicalComplex.mapBifunctor (mappingCone φ) K₂ F (.up ℤ))
    (HomologicalComplex.mapBifunctor K₁ K₂ F (.up ℤ)) 1 :=
  Cochain.mk (fun n m hnm ↦ mapBifunctorDesc (fun p q hpq ↦
    (F.map ((fst φ).1.v p _ rfl)).app _ ≫
      HomologicalComplex.ιMapBifunctor _ _ _ _ _ _ _ (by dsimp at hpq ⊢; omega)))

@[reassoc]
lemma ι_p₁₀_v (p q n : ℤ) (hpq : p + q = n) (m : ℤ) (hnm : n + 1 = m)
    (p' : ℤ) (hp' : p + 1 = p') :
   HomologicalComplex.ιMapBifunctor (mappingCone φ) K₂ F (.up ℤ) p q n hpq ≫
      (p₁₀ φ K₂ F).v n m hnm = (F.map ((fst φ).1.v p p' hp')).app _ ≫
        HomologicalComplex.ιMapBifunctor _ _ _ _ _ _ _ (by dsimp; omega) := by
  subst hp'
  simp [p₁₀]

@[simp]
lemma ι₁_p₁₀ : (ι₁ φ K₂ F).comp (p₁₀ φ K₂ F) (neg_add_cancel 1) = Cochain.ofHom (𝟙 _) := by
  ext n p q hpq
  dsimp at hpq
  simp [Cochain.comp_v _ _ (neg_add_cancel 1) n (n - 1) n (by omega) (by omega),
    ι_ι₁_assoc _ _ _ p q n hpq (n - 1) (by omega) (p - 1) (by omega),
    ι_p₁₀_v _ _ _ (p - 1) q (n - 1) (by omega) n (by omega) p (by omega),
    ← Functor.map_comp, ← NatTrans.comp_app_assoc]

@[simp]
lemma inr_p₁₀ [HomologicalComplex.HasMapBifunctor L₁ K₂ F (ComplexShape.up ℤ)] :
    (Cochain.ofHom (mapBifunctorMap (inr φ) (𝟙 K₂) F (.up ℤ))).comp
    (p₁₀ φ K₂ F) (zero_add 1) = 0 := by
  ext n _ rfl p q hpq
  dsimp at hpq
  simp [ι_p₁₀_v _ _ _ p q n hpq _ rfl _ rfl, ← Functor.map_comp,
      ← NatTrans.comp_app_assoc]

set_option backward.defeqAttrib.useBackward true in
@[simps!]
noncomputable def p₁ : Cocycle (HomologicalComplex.mapBifunctor (mappingCone φ) K₂ F (.up ℤ))
    (HomologicalComplex.mapBifunctor K₁ K₂ F (.up ℤ)) 1 :=
  Cocycle.mk (p₁₀ φ K₂ F) 2 (by omega) (by
    ext n _ rfl p q hpq
    dsimp at hpq
    have h₁ : (ComplexShape.up ℤ).Rel (p + 1) (p + 2) := by dsimp; omega
    have h₂ : (ComplexShape.up ℤ).Rel q (q + 1) := rfl
    have h₃ : (ComplexShape.up ℤ).Rel p (p + 1) := rfl
    simp [δ_v 1 2 rfl _ n (n + 2) rfl (n + 1) (n + 1) (by omega) rfl,
      ι_p₁₀_v_assoc _ _ _ p q n hpq (n + 1) rfl (p + 1) rfl,
      ι_p₁₀_v _ _ _ p (q + 1) (n + 1) (by omega) (n + 2) (by omega) (p + 1) rfl,
      ι_p₁₀_v _ _ _ (p + 1) q (n + 1) (by omega) (n + 2) (by omega) (p + 2) (by omega),
      mapBifunctor.d_eq, Int.negOnePow_even 2 ⟨1, rfl⟩,
      mapBifunctor.d₁_eq K₁ K₂ F (.up ℤ) h₁ q (n + 2) (by dsimp; omega),
      mapBifunctor.d₂_eq K₁ K₂ F (.up ℤ) (p + 1) h₂ (n + 2) (by dsimp; omega),
      mapBifunctor.d₁_eq (mappingCone φ) K₂ F (.up ℤ) h₃ q (n + 1) (by dsimp; omega),
      mapBifunctor.d₂_eq (mappingCone φ) K₂ F (.up ℤ) p h₂ (n + 1) (by dsimp; omega),
      Int.negOnePow_succ, ← Functor.map_comp, ← NatTrans.comp_app_assoc,
      d_fst_v φ p (p + 1) (p + 2) rfl (by omega)]
    abel)

end

section

variable [HomologicalComplex.HasMapBifunctor L₁ K₂ F (ComplexShape.up ℤ)]

noncomputable def p₂ : Cochain (HomologicalComplex.mapBifunctor (mappingCone φ) K₂ F (.up ℤ))
    (HomologicalComplex.mapBifunctor L₁ K₂ F (.up ℤ)) 0 :=
  Cochain.ofHoms (fun _ ↦ mapBifunctorDesc (fun _ _ hpq ↦
    (F.map ((snd φ).v _ _ (add_zero _))).app _ ≫
      HomologicalComplex.ιMapBifunctor _ _ _ _ _ _ _ hpq))

@[reassoc (attr := simp)]
lemma ι_p₂_v (p q n : ℤ) (hpq : p + q = n) :
    HomologicalComplex.ιMapBifunctor (mappingCone φ) K₂ F (.up ℤ) p q n hpq ≫ (p₂ φ K₂ F).v n n (add_zero n) =
      (F.map ((snd φ).v _ _ (add_zero _))).app _ ≫
        HomologicalComplex.ιMapBifunctor _ _ _ _ _ _ _ hpq := by
  simp [p₂]

@[simp]
lemma inr_p₂ : (Cochain.ofHom (mapBifunctorMap (inr φ) (𝟙 K₂) F (.up ℤ))).comp
    (p₂ φ K₂ F) (zero_add 0) = Cochain.ofHom (𝟙 _) := by
  ext n p q hpq
  dsimp at hpq
  simp [← Functor.map_comp, ← NatTrans.comp_app_assoc]

@[simp]
lemma ι₁_p₂ [HomologicalComplex.HasMapBifunctor K₁ K₂ F (ComplexShape.up ℤ)] :
    (ι₁ φ K₂ F).comp (p₂ φ K₂ F) (add_zero _) = 0 := by
  ext n m hnm p q hpq
  obtain rfl : m = n - 1 := by omega
  dsimp at hpq
  simp [ι_ι₁_assoc _ _ _ p q n hpq (n - 1) (by omega) (p - 1) (by omega),
    ← Functor.map_comp, ← NatTrans.comp_app_assoc]

end

variable [HomologicalComplex.HasMapBifunctor K₁ K₂ F (ComplexShape.up ℤ)]
  [HomologicalComplex.HasMapBifunctor L₁ K₂ F (ComplexShape.up ℤ)]
  [HasHomotopyCofiber (mapBifunctorMap φ (𝟙 K₂) F (.up ℤ))]

noncomputable def hom : HomologicalComplex.mapBifunctor (mappingCone φ) K₂ F (.up ℤ) ⟶
      mappingCone (mapBifunctorMap φ (𝟙 K₂) F (.up ℤ)) :=
  mappingCone.lift _ (p₁ φ K₂ F) (p₂ φ K₂ F) (by
    ext n _ rfl p q hpq
    dsimp at hpq
    have h₁ : (ComplexShape.up ℤ).Rel q (q + 1) := rfl
    have h₂ : (ComplexShape.up ℤ).Rel p (p + 1) := rfl
    simp [mapBifunctor.d_eq, ι_p₁₀_v_assoc _ _ _ p q n _ _ rfl _ rfl,
      mapBifunctor.d₁_eq (mappingCone φ) K₂ F (.up ℤ) h₂ q (n + 1) (by dsimp; omega),
      mapBifunctor.d₂_eq (mappingCone φ) K₂ F (.up ℤ) p h₁ (n + 1) (by dsimp; omega),
      mapBifunctor.d₁_eq L₁ K₂ F (.up ℤ) h₂ q (n + 1) (by dsimp; omega),
      mapBifunctor.d₂_eq L₁ K₂ F (.up ℤ) p h₁ (n + 1) (by dsimp; omega),
      ← Functor.map_comp, ← NatTrans.comp_app_assoc, d_snd_v])

set_option backward.defeqAttrib.useBackward true in
noncomputable def inv :
    mappingCone (mapBifunctorMap φ (𝟙 K₂) F (.up ℤ)) ⟶
      HomologicalComplex.mapBifunctor (mappingCone φ) K₂ F (.up ℤ) :=
  mappingCone.desc _ (ι₁ φ K₂ F) (mapBifunctorMap (inr φ) (𝟙 K₂) F (.up ℤ)) (by
    ext n p q hpq
    dsimp at hpq
    have h₁ : (ComplexShape.up ℤ).Rel p (p + 1) := rfl
    have h₂ : (ComplexShape.up ℤ).Rel q (q + 1) := rfl
    have h₃ : (ComplexShape.up ℤ).Rel (p - 1) p := by dsimp; omega
    rw [δ_v (-1) 0 (neg_add_cancel 1) _ _ _ (add_zero n) (n - 1) (n + 1) rfl rfl]
    simp [ι_ι₁_assoc φ K₂ F p q n hpq (n - 1) (by omega) (p - 1) (by omega),
      mapBifunctor.d_eq, mapBifunctor.d₁_eq K₁ K₂ F (.up ℤ) h₁ q (n + 1) (by dsimp; omega),
      mapBifunctor.d₂_eq K₁ K₂ F (.up ℤ) p h₂ (n + 1) (by dsimp; omega),
      mapBifunctor.d₁_eq (mappingCone φ) K₂ F (.up ℤ) h₃ q n (by dsimp; omega),
      mapBifunctor.d₂_eq (mappingCone φ) K₂ F (.up ℤ) (p - 1) h₂ n (by dsimp; omega),
      ι_ι₁ _ _ _ (p + 1) q (n + 1) (by omega) n (by omega) p (by omega),
      ι_ι₁ _ _ _ p (q + 1) (n + 1) (by omega) n (by omega) (p - 1) (by omega),
      Int.negOnePow_sub, inl_v_d φ p (p - 1) (p + 1) (by omega) (by omega),
      ← Functor.map_comp, ← NatTrans.comp_app_assoc, ]
    abel)

@[reassoc (attr := simp)]
lemma inr_inv : inr _ ≫ inv φ K₂ F = mapBifunctorMap (inr φ) (𝟙 K₂) F (.up ℤ) := by
  simp [inv]

@[simp]
lemma inl_inv : (inl _).comp (Cochain.ofHom (inv φ K₂ F)) (add_zero _) = ι₁ φ K₂ F  := by
  simp [inv]

@[simp]
lemma hom_fst :
    (Cochain.ofHom (hom φ K₂ F)).comp (fst _).1 (zero_add 1) =
      p₁₀ φ K₂ F := by
  simp [hom]

@[simp]
lemma hom_snd :
    (Cochain.ofHom (hom φ K₂ F)).comp (snd _) (zero_add 0) = p₂ φ K₂ F := by
  simp [hom]

@[reassoc (attr := simp)]
lemma hom_inv_id : hom φ K₂ F ≫ inv φ K₂ F = 𝟙 _ := by
  ext n p q hpq
  dsimp [hom, inv] at hpq ⊢
  simp only [lift_f _ _ _ _ _ _ rfl, p₁_coe, desc_f _ _ _ _ _ _ rfl,
    Preadditive.comp_add, Preadditive.add_comp, Category.assoc, inl_v_fst_v_assoc,
    inr_f_fst_v_assoc, zero_comp, comp_zero, add_zero, inl_v_snd_v_assoc, inr_f_snd_v_assoc,
    zero_add, ι_p₁₀_v_assoc _ _ _ p q n hpq _ rfl _ rfl,
    ι_ι₁ _ _ _ (p + 1) q (n + 1) (by omega) n (by omega) p (by omega), ι_p₂_v_assoc,
    ι_mapBifunctorMap, id_f, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  simp only [← NatTrans.comp_app_assoc, ← Functor.map_comp, ← Preadditive.add_comp,
    ← NatTrans.app_add, ← Functor.map_add, mappingCone.id_X,
    CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]

set_option backward.defeqAttrib.useBackward true in
@[reassoc (attr := simp)]
lemma inv_hom_id : inv φ K₂ F ≫ hom φ K₂ F = 𝟙 _ := by
  apply (Cocycle.equivHom _ _).injective
  ext : 1
  rw [ext_cochain_from_iff _ (-1) 0 (neg_add_cancel 1),
    ext_cochain_to_iff _ 0 1 (zero_add 1),
    mappingCone.ext_cochain_to_iff _ (-1) 0 (neg_add_cancel 1)]
  dsimp
  simp only [Cochain.ofHom_comp, Cochain.comp_assoc_of_second_is_zero_cochain,
    hom_fst, Cochain.comp_id, inl_fst, hom_snd,
    inl_snd, inr_fst, inr_snd]
  simp only [← Cochain.comp_assoc_of_second_is_zero_cochain, ← Cochain.ofHom_comp,
    inl_inv, inr_inv, inr_p₁₀, inr_p₂, ι₁_p₁₀, ι₁_p₂, and_self]

end mapBifunctorMappingCone₁Iso

variable [HomologicalComplex.HasMapBifunctor (mappingCone φ) K₂ F (ComplexShape.up ℤ)]
  [HomologicalComplex.HasMapBifunctor K₁ K₂ F (ComplexShape.up ℤ)]
  [HomologicalComplex.HasMapBifunctor L₁ K₂ F (ComplexShape.up ℤ)]
  [HasHomotopyCofiber (mapBifunctorMap φ (𝟙 K₂) F (.up ℤ))]

open mapBifunctorMappingCone₁Iso in
@[simps]
noncomputable def mapBifunctorMappingCone₁Iso :
    HomologicalComplex.mapBifunctor (mappingCone φ) K₂ F (.up ℤ) ≅
      mappingCone (mapBifunctorMap φ (𝟙 K₂) F (.up ℤ)) where
  hom := hom φ K₂ F
  inv := inv φ K₂ F

@[reassoc (attr := simp)]
lemma mapBifunctorMap_inr_mapBifunctorMappingCone₁Iso_hom :
    mapBifunctorMap (mappingCone.inr φ) (𝟙 K₂) F (.up ℤ) ≫
      mapBifunctorMappingCone₁Iso.hom φ K₂ F =
    inr (mapBifunctorMap φ (𝟙 K₂) F (.up ℤ)) := by
  apply (Cocycle.equivHom _ _).injective
  ext : 1
  simp [ext_cochain_to_iff _ 0 1 (zero_add 1)]

end

/- -/

section

variable
  [HasZeroMorphisms C₁] [Preadditive C₂]
  (K₁ : CochainComplex C₁ ℤ) {K₂ L₂ : CochainComplex C₂ ℤ} (φ : K₂ ⟶ L₂)
  (F : C₁ ⥤ C₂ ⥤ D) [F.PreservesZeroMorphisms]
  [∀ (X₁ : C₁), (F.obj X₁).Additive]
  [HasHomotopyCofiber φ]

open HomComplex mappingCone

namespace mapBifunctorMappingCone₂Iso

variable [HomologicalComplex.HasMapBifunctor K₁ (mappingCone φ) F (ComplexShape.up ℤ)]

section

variable [HomologicalComplex.HasMapBifunctor K₁ K₂ F (ComplexShape.up ℤ)]

noncomputable def ι₁ : Cochain (HomologicalComplex.mapBifunctor K₁ K₂ F (.up ℤ))
    (HomologicalComplex.mapBifunctor K₁ (mappingCone φ) F (.up ℤ)) (-1) :=
  Cochain.mk (fun n m hnm ↦ mapBifunctorDesc (fun p q hpq ↦
    p.negOnePow • (F.obj (K₁.X p)).map ((inl φ).v q (q - 1) (by omega)) ≫
      HomologicalComplex.ιMapBifunctor _ _ _ _ _ _ _ (by dsimp at hpq ⊢; omega)))

@[reassoc]
lemma ι_ι₁ (p q n : ℤ) (hpq : p + q = n) (m : ℤ) (hnm : n + (-1) = m)
    (q' : ℤ) (hq' : q' + 1 = q) :
    HomologicalComplex.ιMapBifunctor K₁ K₂ F (.up ℤ) p q n hpq ≫ (ι₁ K₁ φ F).v n m hnm =
      p.negOnePow • (F.obj (K₁.X p)).map ((inl φ).v q q' (by omega)) ≫
        HomologicalComplex.ιMapBifunctor _ _ _ _ _ _ _ (by dsimp; omega) := by
  obtain rfl : q' = q - 1 := by omega
  simp [ι₁]

noncomputable def p₁₀ : Cochain (HomologicalComplex.mapBifunctor K₁ (mappingCone φ) F (.up ℤ))
    (HomologicalComplex.mapBifunctor K₁ K₂ F (.up ℤ)) 1 :=
  Cochain.mk (fun n m hnm ↦ mapBifunctorDesc (fun p q hpq ↦
    p.negOnePow • (F.obj (K₁.X p)).map ((fst φ).1.v q _ rfl) ≫
      HomologicalComplex.ιMapBifunctor _ _ _ _ _ _ _ (by dsimp at hpq ⊢; omega)))

@[reassoc]
lemma ι_p₁₀_v (p q n : ℤ) (hpq : p + q = n) (m : ℤ) (hnm : n + 1 = m)
    (q' : ℤ) (hq' : q + 1 = q') :
   HomologicalComplex.ιMapBifunctor K₁ (mappingCone φ) F (.up ℤ) p q n hpq ≫
      (p₁₀ K₁ φ F).v n m hnm = p.negOnePow • (F.obj (K₁.X p)).map ((fst φ).1.v q q' hq') ≫
        HomologicalComplex.ιMapBifunctor _ _ _ _ _ _ _ (by dsimp; omega) := by
  subst hq'
  simp [p₁₀]

@[simp]
lemma ι₁_p₁₀ : (ι₁ K₁ φ F).comp (p₁₀ K₁ φ F) (neg_add_cancel 1) = Cochain.ofHom (𝟙 _) := by
  ext n p q hpq
  dsimp at hpq
  simp [Cochain.comp_v _ _ (neg_add_cancel 1) n (n - 1) n (by omega) (by omega),
    ι_ι₁_assoc _ _ _ p q n hpq (n - 1) (by omega) (q - 1) (by omega),
    ι_p₁₀_v _ _ _ p (q - 1) (n - 1) (by omega) n (by omega) q (by omega),
    ← Functor.map_comp_assoc, smul_smul]

@[simp]
lemma inr_p₁₀ [HomologicalComplex.HasMapBifunctor K₁ L₂ F (ComplexShape.up ℤ)] :
    (Cochain.ofHom (mapBifunctorMap (𝟙 K₁) (inr φ) F (.up ℤ))).comp
    (p₁₀ K₁ φ F) (zero_add 1) = 0 := by
  ext n _ rfl p q hpq
  dsimp at hpq
  simp [ι_p₁₀_v _ _ _ p q n hpq _ rfl _ rfl, ← Functor.map_comp_assoc]

set_option backward.defeqAttrib.useBackward true in
@[simps!]
noncomputable def p₁ : Cocycle (HomologicalComplex.mapBifunctor K₁ (mappingCone φ) F (.up ℤ))
    (HomologicalComplex.mapBifunctor K₁ K₂ F (.up ℤ)) 1 :=
  Cocycle.mk (p₁₀ K₁ φ F) 2 (by omega) (by
    ext n _ rfl p q hpq
    dsimp at hpq
    have h₁ : (ComplexShape.up ℤ).Rel (q + 1) (q + 2) := by dsimp; omega
    have h₂ : (ComplexShape.up ℤ).Rel p (p + 1) := rfl
    have h₃ : (ComplexShape.up ℤ).Rel q (q + 1) := rfl
    simp [δ_v 1 2 rfl _ n (n + 2) rfl (n + 1) (n + 1) (by omega) rfl,
      ι_p₁₀_v_assoc _ _ _ p q n hpq (n + 1) rfl (q + 1) rfl,
      ι_p₁₀_v _ _ _ p (q + 1) (n + 1) (by omega) (n + 2) (by omega) (q + 2) (by omega),
      ι_p₁₀_v _ _ _ (p + 1) q (n + 1) (by omega) (n + 2) (by omega) (q + 1) (by omega),
      mapBifunctor.d_eq, Int.negOnePow_even 2 ⟨1, rfl⟩,
      mapBifunctor.d₁_eq K₁ K₂ F (.up ℤ) h₂ (q + 1) (n + 2) (by dsimp; omega),
      mapBifunctor.d₂_eq K₁ K₂ F (.up ℤ) p h₁ (n + 2) (by dsimp; omega),
      mapBifunctor.d₂_eq K₁ (mappingCone φ) F (.up ℤ) p h₃ (n + 1) (by dsimp; omega),
      mapBifunctor.d₁_eq K₁ (mappingCone φ) F (.up ℤ) h₂ q (n + 1) (by dsimp; omega),
      -Functor.map_comp, ← Functor.map_comp_assoc,
      d_fst_v φ q (q + 1) (q + 2) rfl (by omega), smul_smul,
      Int.negOnePow_succ]
    abel)

end

section

variable [HomologicalComplex.HasMapBifunctor K₁ L₂ F (ComplexShape.up ℤ)]

noncomputable def p₂ : Cochain (HomologicalComplex.mapBifunctor K₁ (mappingCone φ) F (.up ℤ))
    (HomologicalComplex.mapBifunctor K₁ L₂ F (.up ℤ)) 0 :=
  Cochain.ofHoms (fun _ ↦ mapBifunctorDesc (fun _ _ hpq ↦
    (F.obj (K₁.X _)).map ((snd φ).v _ _ (add_zero _)) ≫
      HomologicalComplex.ιMapBifunctor _ _ _ _ _ _ _ hpq))

@[reassoc (attr := simp)]
lemma ι_p₂_v (p q n : ℤ) (hpq : p + q = n) :
    HomologicalComplex.ιMapBifunctor K₁ (mappingCone φ) F (.up ℤ) p q n hpq ≫ (p₂ K₁ φ F).v n n (add_zero n) =
    (F.obj (K₁.X _)).map ((snd φ).v _ _ (add_zero _)) ≫
      HomologicalComplex.ιMapBifunctor _ _ _ _ _ _ _ hpq := by
  simp [p₂]

@[simp]
lemma inr_p₂ : (Cochain.ofHom (mapBifunctorMap (𝟙 K₁) (inr φ) F (.up ℤ))).comp
    (p₂ K₁ φ F) (zero_add 0) = Cochain.ofHom (𝟙 _) := by
  ext n p q hpq
  simp [← Functor.map_comp_assoc]

@[simp]
lemma ι₁_p₂ [HomologicalComplex.HasMapBifunctor K₁ K₂ F (ComplexShape.up ℤ)] :
    (ι₁ K₁ φ F).comp (p₂ K₁ φ F) (add_zero _) = 0 := by
  ext n m hnm p q hpq
  obtain rfl : m = n - 1 := by omega
  dsimp at hpq
  simp [ι_ι₁_assoc _ _ _ p q n hpq (n - 1) (by omega) (q - 1) (by omega),
    ← Functor.map_comp_assoc]

end

variable [HomologicalComplex.HasMapBifunctor K₁ K₂ F (ComplexShape.up ℤ)]
  [HomologicalComplex.HasMapBifunctor K₁ L₂ F (ComplexShape.up ℤ)]
  [HasHomotopyCofiber (mapBifunctorMap (𝟙 K₁) φ F (.up ℤ))]

noncomputable def hom : HomologicalComplex.mapBifunctor K₁ (mappingCone φ) F (.up ℤ) ⟶
      mappingCone (mapBifunctorMap (𝟙 K₁) φ F (.up ℤ)) :=
  mappingCone.lift _ (p₁ K₁ φ F) (p₂ K₁ φ F) (by
    ext n _ rfl p q hpq
    dsimp at hpq
    have h₁ : (ComplexShape.up ℤ).Rel p (p + 1) := rfl
    have h₂ : (ComplexShape.up ℤ).Rel q (q + 1) := rfl
    simp [mapBifunctor.d_eq, ι_p₁₀_v_assoc _ _ _ p q n _ _ rfl _ rfl,
      mapBifunctor.d₂_eq K₁ (mappingCone φ) F (.up ℤ) p h₂ (n + 1) (by dsimp; omega),
      mapBifunctor.d₁_eq K₁ (mappingCone φ) F (.up ℤ) h₁ q (n + 1) (by dsimp; omega),
      mapBifunctor.d₂_eq K₁ L₂ F (.up ℤ) p h₂ (n + 1) (by dsimp; omega),
      mapBifunctor.d₁_eq K₁ L₂ F (.up ℤ) h₁ q (n + 1) (by dsimp; omega),
      -Functor.map_comp, ← Functor.map_comp_assoc, d_snd_v])

set_option backward.defeqAttrib.useBackward true in
noncomputable def inv :
    mappingCone (mapBifunctorMap (𝟙 K₁) φ F (.up ℤ)) ⟶
      HomologicalComplex.mapBifunctor K₁ (mappingCone φ) F (.up ℤ) :=
  mappingCone.desc _ (ι₁ K₁ φ F) (mapBifunctorMap (𝟙 K₁) (inr φ) F (.up ℤ)) (by
    ext n p q hpq
    dsimp at hpq
    have h₁ : (ComplexShape.up ℤ).Rel q (q + 1) := rfl
    have h₂ : (ComplexShape.up ℤ).Rel p (p + 1) := rfl
    have h₃ : (ComplexShape.up ℤ).Rel (q - 1) q := by dsimp; omega
    rw [δ_v (-1) 0 (neg_add_cancel 1) _ _ _ (add_zero n) (n - 1) (n + 1) rfl rfl]
    simp [ι_ι₁_assoc K₁ φ F p q n hpq (n - 1) (by omega) (q - 1) (by omega),
      ι_ι₁ _ _ _ p (q + 1) (n + 1) (by omega) n (by omega) q (by omega),
      ι_ι₁ _ _ _ (p + 1) q (n + 1) (by omega) n (by omega) (q - 1) (by omega),
      mapBifunctor.d_eq,
      mapBifunctor.d₂_eq K₁ K₂ F (.up ℤ) p h₁ (n + 1) (by dsimp; omega),
      mapBifunctor.d₁_eq K₁ K₂ F (.up ℤ) h₂ q (n + 1) (by dsimp; omega),
      mapBifunctor.d₂_eq K₁ (mappingCone φ) F (.up ℤ) p h₃ n (by dsimp; omega),
      mapBifunctor.d₁_eq K₁ (mappingCone φ) F (.up ℤ) h₂ (q - 1) n (by dsimp; omega),
      inl_v_d φ q (q - 1) (q + 1) (by omega) (by omega),
      smul_smul, -Functor.map_comp, ← Functor.map_comp_assoc,
      Int.negOnePow_succ]
    abel)

@[reassoc (attr := simp)]
lemma inr_inv : inr _ ≫ inv K₁ φ F = mapBifunctorMap (𝟙 K₁) (inr φ) F (.up ℤ) := by
  simp [inv]

@[simp]
lemma inl_inv : (inl _).comp (Cochain.ofHom (inv K₁ φ F)) (add_zero _) = ι₁ K₁ φ F  := by
  simp [inv]

@[simp]
lemma hom_fst :
    (Cochain.ofHom (hom K₁ φ F)).comp (fst _).1 (zero_add 1) =
      p₁₀ K₁ φ F := by
  simp [hom]

@[simp]
lemma hom_snd :
    (Cochain.ofHom (hom K₁ φ F)).comp (snd _) (zero_add 0) = p₂ K₁ φ F := by
  simp [hom]

@[reassoc (attr := simp)]
lemma hom_inv_id : hom K₁ φ F ≫ inv K₁ φ F = 𝟙 _ := by
  ext n p q hpq
  dsimp [hom, inv] at hpq ⊢
  simp only [lift_f _ _ _ _ _ _ rfl, p₁_coe, Preadditive.add_comp, Category.assoc,
    inl_v_desc_f, inr_f_desc_f, Preadditive.comp_add, ι_p₁₀_v_assoc _ _ _ p q n hpq _ rfl _ rfl,
    Linear.units_smul_comp, ι_ι₁ _ _ _ p (q + 1) (n + 1) (by omega) n (by omega) q (by omega),
    Linear.comp_units_smul, smul_smul, Int.units_mul_self, one_smul, ι_p₂_v_assoc,
    ι_mapBifunctorMap, id_f, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
    Category.comp_id]
  simp only [← Functor.map_comp_assoc, ← Preadditive.add_comp, ← Functor.map_add,
    mappingCone.id_X, CategoryTheory.Functor.map_id, Category.id_comp]

set_option backward.defeqAttrib.useBackward true in
@[reassoc (attr := simp)]
lemma inv_hom_id : inv K₁ φ F ≫ hom K₁ φ F = 𝟙 _ := by
  apply (Cocycle.equivHom _ _).injective
  ext : 1
  rw [ext_cochain_from_iff _ (-1) 0 (neg_add_cancel 1),
    ext_cochain_to_iff _ 0 1 (zero_add 1),
    mappingCone.ext_cochain_to_iff _ (-1) 0 (neg_add_cancel 1)]
  dsimp
  simp only [Cochain.ofHom_comp, Cochain.comp_assoc_of_second_is_zero_cochain,
    hom_fst, Cochain.comp_id, inl_fst, hom_snd, inl_snd, inr_fst, inr_snd]
  simp only [← Cochain.comp_assoc_of_second_is_zero_cochain, ← Cochain.ofHom_comp,
    inl_inv, inr_inv, inr_p₁₀, inr_p₂, ι₁_p₁₀, ι₁_p₂, and_self]

end mapBifunctorMappingCone₂Iso

variable [HomologicalComplex.HasMapBifunctor K₁ (mappingCone φ) F (ComplexShape.up ℤ)]
  [HomologicalComplex.HasMapBifunctor K₁ K₂ F (ComplexShape.up ℤ)]
  [HomologicalComplex.HasMapBifunctor K₁ L₂ F (ComplexShape.up ℤ)]
  [HasHomotopyCofiber (mapBifunctorMap (𝟙 K₁) φ F (.up ℤ))]

open mapBifunctorMappingCone₂Iso in
@[simps]
noncomputable def mapBifunctorMappingCone₂Iso :
    HomologicalComplex.mapBifunctor K₁ (mappingCone φ) F (.up ℤ) ≅
      mappingCone (mapBifunctorMap (𝟙 K₁) φ F (.up ℤ)) where
  hom := hom K₁ φ F
  inv := inv K₁ φ F

@[reassoc (attr := simp)]
lemma mapBifunctorMap_inr_mapBifunctorMappingCone₂Iso_hom :
    mapBifunctorMap (𝟙 K₁) (mappingCone.inr φ) F (.up ℤ) ≫
      mapBifunctorMappingCone₂Iso.hom K₁ φ F =
    inr (mapBifunctorMap (𝟙 K₁) φ F (.up ℤ)) := by
  apply (Cocycle.equivHom _ _).injective
  ext : 1
  simp [ext_cochain_to_iff _ 0 1 (zero_add 1)]

end

end CochainComplex
end
end

/-! ### WeilConjectures.FromJoel.Algebra.Homology.HomotopyCategory.Pretriangulated -/
section
section

open CategoryTheory Category Limits Pretriangulated

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

namespace HomotopyCategory

lemma functor_from_isTriangulated_iff {D : Type*} [Category* D] [HasZeroObject D]
    [HasShift D ℤ] [Preadditive D] [∀ (n : ℤ), (shiftFunctor D n).Additive]
    [Pretriangulated D] (F : HomotopyCategory C (.up ℤ) ⥤ D) [F.CommShift ℤ] :
    F.IsTriangulated ↔ ∀ ⦃K L : CochainComplex C ℤ⦄ (f : K ⟶ L),
      F.mapTriangle.obj (CochainComplex.mappingCone.triangleh f) ∈ distTriang D := by
  constructor
  · intro _ _ _ f
    exact F.map_distinguished _ (mappingCone_triangleh_distinguished f)
  · intro hF
    constructor
    rintro T ⟨K, L, f, ⟨e⟩⟩
    exact isomorphic_distinguished _ (hF f) _ (F.mapTriangle.mapIso e)

end HomotopyCategory
end
end

/-! ### WeilConjectures.FromJoel.Algebra.Homology.BifunctorTriangulated -/
section
section

open CategoryTheory Category Limits Pretriangulated

variable {C₁ C₂ D : Type*} [Category C₁] [Category C₂] [Category D]

namespace CochainComplex

open HomComplex

section

variable [Preadditive C₁] [HasBinaryBiproducts C₁]
  [Preadditive C₂] [HasBinaryBiproducts C₂] [Preadditive D] [HasBinaryBiproducts D]
  (F : C₁ ⥤ C₂ ⥤ D) [F.Additive]
  [∀ (X₁ : C₁), (F.obj X₁).Additive]
  [∀ (K₁ : CochainComplex C₁ ℤ) (K₂ : CochainComplex C₂ ℤ), HasMapBifunctor K₁ K₂ F]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
noncomputable def map₂CochainComplexFlipObjMapMappingConeTriangleIso
    {K₁ L₁ : CochainComplex C₁ ℤ} (f : K₁ ⟶ L₁) (K₂ : CochainComplex C₂ ℤ) :
    (F.map₂CochainComplex.flip.obj K₂).mapTriangle.obj (mappingCone.triangle f) ≅
      mappingCone.triangle (HomologicalComplex.mapBifunctorMap f (𝟙 K₂) F (.up ℤ)) :=
  Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (mapBifunctorMappingCone₁Iso f K₂ F)
    (by simp) (by simp) (by
      dsimp
      ext n p q hpq
      dsimp at hpq
      simp [mappingCone.triangle, Cochain.rightShift_v _ _ _ (zero_add 1) p p (add_zero p) _ rfl,
        Cochain.rightShift_v _ _ _ (zero_add 1) n n (add_zero n) _ rfl,
        mapBifunctorMappingCone₁Iso.hom,
        mapBifunctorMappingCone₁Iso.ι_p₁₀_v _ _ _ p q n hpq _ rfl _ rfl,
        map₂CochainComplex_flip_obj_commShiftIso_hom_app,
        mapBifunctorShift₁Iso, HomologicalComplex₂.totalShift₁Iso,
        HomologicalComplex₂.totalShift₁XIso])

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
noncomputable def bifunctorMapCochainComplexObjMapMappingConeTriangleIso
    (K₁ : CochainComplex C₁ ℤ) {K₂ L₂ : CochainComplex C₂ ℤ} (f : K₂ ⟶ L₂) :
    (F.map₂CochainComplex.obj K₁).mapTriangle.obj (mappingCone.triangle f) ≅
      mappingCone.triangle (HomologicalComplex.mapBifunctorMap (𝟙 K₁) f F (.up ℤ)) :=
  Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (mapBifunctorMappingCone₂Iso K₁ f F)
    (by simp) (by simp) (by
      dsimp
      ext n p q hpq
      dsimp at hpq
      simp [mappingCone.triangle, Cochain.rightShift_v _ _ _ (zero_add 1) q q (add_zero q) _ rfl,
        Cochain.rightShift_v _ _ _ (zero_add 1) n n (add_zero n) _ rfl,
        mapBifunctorMappingCone₂Iso.hom,
        mapBifunctorMappingCone₂Iso.ι_p₁₀_v _ _ _ p q n hpq _ rfl _ rfl,
        map₂CochainComplex_obj_commShiftIso_hom_app,
        mapBifunctorShift₂Iso, HomologicalComplex₂.totalShift₂Iso,
        HomologicalComplex₂.totalShift₂XIso])

end

end CochainComplex

namespace HomotopyCategory

section

variable [Preadditive C₁] [Preadditive C₂] [Preadditive D] [HasBinaryBiproducts D]
  [HasZeroObject D]
   (F : C₁ ⥤ C₂ ⥤ D) [F.Additive]
  [∀ (X₁ : C₁), (F.obj X₁).Additive]
  [∀ (K₁ : CochainComplex C₁ ℤ) (K₂ : CochainComplex C₂ ℤ), CochainComplex.HasMapBifunctor K₁ K₂ F]

instance (K₁ : HomotopyCategory C₁ (.up ℤ)) [HasZeroObject C₂] [HasBinaryBiproducts C₂] :
    ((F.bifunctorMapHomotopyCategory (.up ℤ) (.up ℤ) (.up ℤ)).obj K₁).IsTriangulated := by
  obtain ⟨K₁, rfl⟩ := K₁.quotient_obj_surjective
  rw [functor_from_isTriangulated_iff]
  intro K₂ L₂ f
  exact isomorphic_distinguished _ (mappingCone_triangleh_distinguished
    (HomologicalComplex.mapBifunctorMap (𝟙 K₁) f F (ComplexShape.up ℤ))) _
      ((Functor.mapTriangleCompIso _ _).symm.app _ ≪≫
        (Functor.mapTriangleIso
          (F.quotientCompBifunctorMapHomotopyObjIso (.up ℤ) (.up ℤ) (.up ℤ) K₁)).app _ ≪≫
        (Functor.mapTriangleCompIso _ _).app _ ≪≫ (quotient D (.up ℤ)).mapTriangle.mapIso
        (CochainComplex.bifunctorMapCochainComplexObjMapMappingConeTriangleIso F K₁ f))

instance (K₂ : HomotopyCategory C₂ (.up ℤ)) [HasZeroObject C₁] [HasBinaryBiproducts C₁] :
    ((F.bifunctorMapHomotopyCategory (.up ℤ) (.up ℤ) (.up ℤ)).flip.obj K₂).IsTriangulated := by
  obtain ⟨K₂, rfl⟩ := K₂.quotient_obj_surjective
  rw [functor_from_isTriangulated_iff]
  intro K₁ L₁ f
  exact isomorphic_distinguished _ (mappingCone_triangleh_distinguished
    (HomologicalComplex.mapBifunctorMap f (𝟙 K₂) F (ComplexShape.up ℤ))) _
      ((Functor.mapTriangleCompIso _ _).symm.app _ ≪≫
        (Functor.mapTriangleIso
          (F.quotientCompBifunctorMapHomotopyFlipObjIso (.up ℤ) (.up ℤ) (.up ℤ) K₂)).app _ ≪≫
        (Functor.mapTriangleCompIso _ _).app _  ≪≫ (quotient D (.up ℤ)).mapTriangle.mapIso
        (CochainComplex.map₂CochainComplexFlipObjMapMappingConeTriangleIso F f K₂))

end

end HomotopyCategory
end
end

/-! ### WeilConjectures.FromJoel.Algebra.Homology.BifunctorColimits -/
section
section

open CategoryTheory Limits HomologicalComplex

variable {C₁ C₂ D : Type*} [Category C₁] [Category C₂] [Category D]

namespace CategoryTheory

namespace Functor

variable [HasZeroMorphisms C₁] [HasZeroMorphisms C₂] [Preadditive D]
  (F : C₁ ⥤ C₂ ⥤ D) [F.PreservesZeroMorphisms] [∀ X₁, (F.obj X₁).PreservesZeroMorphisms]
  {I₁ I₂ J : Type*} (c₁ : ComplexShape I₁) (c₂ : ComplexShape I₂)
  (c : ComplexShape J) [TotalComplexShape c₁ c₂ c] [DecidableEq J]
  (B : Type*) [Category B] [HasColimitsOfShape B D]
  [∀ (j : J), HasColimitsOfShape (Discrete (ComplexShape.π c₁ c₂ c ⁻¹' {j})) D]

instance (K₁ : HomologicalComplex C₁ c₁) [HasColimitsOfShape B C₂]
    [∀ i₁, PreservesColimitsOfShape B (F.obj (K₁.X i₁))] :
    PreservesColimitsOfShape B ((map₂HomologicalComplex F c₁ c₂ c).obj K₁) := by
  have e : (map₂HomologicalComplex F c₁ c₂ c).obj K₁ ⋙ HomologicalComplex.forget _ _ ≅
      HomologicalComplex.forget _ _ ⋙
        (GradedObject.mapBifunctorMap F (ComplexShape.π c₁ c₂ c)).obj K₁.X := Iso.refl _
  have := preservesColimitsOfShape_of_natIso (J := B) e.symm
  exact preservesColimitsOfShape_of_reflects_of_preserves _
    (HomologicalComplex.forget D c)

instance (K₂ : HomologicalComplex C₂ c₂) [HasColimitsOfShape B C₁]
    [∀ i₂, PreservesColimitsOfShape B (F.flip.obj (K₂.X i₂))] :
    PreservesColimitsOfShape B ((map₂HomologicalComplex F c₁ c₂ c).flip.obj K₂) := by
  have e : (map₂HomologicalComplex F c₁ c₂ c).flip.obj K₂ ⋙ HomologicalComplex.forget _ _ ≅
      HomologicalComplex.forget _ _ ⋙
        (GradedObject.mapBifunctorMap F (ComplexShape.π c₁ c₂ c)).flip.obj K₂.X := Iso.refl _
  have := preservesColimitsOfShape_of_natIso (J := B) e.symm
  exact preservesColimitsOfShape_of_reflects_of_preserves _
    (HomologicalComplex.forget D c)

instance [HasColimitsOfShape B C₁]
    [∀ X, PreservesColimitsOfShape B (F.flip.obj X)] :
    PreservesColimitsOfShape B (map₂HomologicalComplex F c₁ c₂ c) where
  preservesColimit := ⟨fun hc ↦ ⟨evaluationJointlyReflectsColimits _ (fun K₂ ↦
    isColimitOfPreserves ((map₂HomologicalComplex F c₁ c₂ c).flip.obj K₂) hc)⟩⟩

instance [HasColimitsOfShape B C₂]
    [∀ X, PreservesColimitsOfShape B (F.obj X)] :
    PreservesColimitsOfShape B (map₂HomologicalComplex F c₁ c₂ c).flip where
  preservesColimit := ⟨fun hc ↦ ⟨evaluationJointlyReflectsColimits _ (fun K₁ ↦
    isColimitOfPreserves ((map₂HomologicalComplex F c₁ c₂ c).obj K₁) hc)⟩⟩

end Functor

end CategoryTheory
end
end

/-! ### WeilConjectures.FromJoel.Algebra.Homology.HomotopyCategory.MonoidalTriangulated -/
section
section

open CategoryTheory Category Limits MonoidalCategory HomologicalComplex

namespace HomotopyCategory

variable (C : Type*) [Category C] [Preadditive C] [MonoidalCategory C] [HasZeroObject C]
  [HasBinaryBiproducts C] [MonoidalPreadditive C]
  [∀ (X₁ X₂ : GradedObject ℤ C), X₁.HasTensor X₂]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]

variable (K : HomotopyCategory C (.up ℤ))

noncomputable instance : ((curriedTensor _).obj K).CommShift ℤ :=
  inferInstanceAs ((((curriedTensor C).bifunctorMapHomotopyCategory
    (.up ℤ) (.up ℤ) (.up ℤ)).obj K).CommShift ℤ)

noncomputable instance : ((curriedTensor _).flip.obj K).CommShift ℤ :=
  inferInstanceAs ((((curriedTensor C).bifunctorMapHomotopyCategory
    (.up ℤ) (.up ℤ) (.up ℤ)).flip.obj K).CommShift ℤ)

noncomputable instance : ((curriedTensor _).obj K).IsTriangulated :=
  inferInstanceAs ((((curriedTensor C).bifunctorMapHomotopyCategory
    (.up ℤ) (.up ℤ) (.up ℤ)).obj K).IsTriangulated)

noncomputable instance : ((curriedTensor _).flip.obj K).IsTriangulated :=
  inferInstanceAs ((((curriedTensor C).bifunctorMapHomotopyCategory
    (.up ℤ) (.up ℤ) (.up ℤ)).flip.obj K).IsTriangulated)

end HomotopyCategory
end
end

/-! ### WeilConjectures.FromJoel.Algebra.Homology.HomotopyCategory.DegreewiseSplit -/
section
section

open CategoryTheory Category Limits Pretriangulated Preadditive

variable {C : Type*} [Category C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

namespace HomotopyCategory

lemma trianglehOfDegreewiseSplit_distinguished (S : ShortComplex (CochainComplex C ℤ))
  (σ : ∀ n, (S.map (HomologicalComplex.eval C _ n)).Splitting) :
    CochainComplex.trianglehOfDegreewiseSplit S σ ∈ distTriang _ := by
  rw [distinguished_iff_iso_trianglehOfDegreewiseSplit]
  exact ⟨S, σ, ⟨Iso.refl _⟩⟩

end HomotopyCategory
end
end

/-! ### WeilConjectures.FromJoel.Algebra.Homology.Embedding.StupidTrunc -/
section
section

open CategoryTheory Category Limits ZeroObject

variable {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}

namespace HomologicalComplex

variable {C : Type*} [Category* C] [HasZeroMorphisms C] [HasZeroObject C]

section

variable (K L : HomologicalComplex C c') (φ : K ⟶ L)
  (e : c.Embedding c')

open Classical in
noncomputable def ιStupidTruncf [e.IsRelIff] (i' : ι') : (K.stupidTrunc e).X i' ⟶ K.X i' :=
  if h : ∃ (i : ι), e.f i = i'
  then (K.stupidTruncXIso e h.choose_spec).hom
  else 0

set_option backward.isDefEq.respectTransparency false in
lemma ιStupidTruncf_eq [e.IsRelIff] (i : ι) :
    K.ιStupidTruncf e (e.f i) = ((K.restriction e).extendXIso e rfl).hom := by
  dsimp [ιStupidTruncf]
  rw [dif_pos ⟨i, rfl⟩]
  simp [extendXIso, extend.XIso, stupidTruncXIso]

set_option backward.defeqAttrib.useBackward true in
lemma ιStupidTruncf'_eq [e.IsRelIff] {i : ι} {i' : ι'} (h : e.f i = i') :
    K.ιStupidTruncf e i' = ((K.restriction e).extendXIso e h).hom ≫
      (K.restrictionXIso e h).hom := by
  subst h
  simp [ιStupidTruncf_eq, restrictionXIso]

variable [e.IsTruncGE]

set_option backward.defeqAttrib.useBackward true in
noncomputable def ιStupidTrunc : K.stupidTrunc e ⟶ K where
  f := K.ιStupidTruncf e
  comm' i' j' hij' := by
    by_cases hi' : ∃ i, e.f i = i'
    · obtain ⟨i, rfl⟩ := hi'
      obtain ⟨j, rfl⟩ := e.mem_next hij'
      simp [ιStupidTruncf_eq, stupidTrunc, (K.restriction e).extend_d_eq e rfl rfl]
    · apply (K.isZero_stupidTrunc_X e i' (fun i hi => hi' ⟨i, hi⟩)).eq_of_src

lemma isIso_ιStupidTrunc_f {i' : ι'} {i : ι} (h : e.f i = i') :
    IsIso ((K.ιStupidTrunc e).f i') := by
  subst h
  dsimp [ιStupidTrunc]
  rw [ιStupidTruncf_eq]
  infer_instance

instance (i : ι) : IsIso ((K.ιStupidTrunc e).f (e.f i)) :=
  K.isIso_ιStupidTrunc_f e rfl

instance (i' : ι') : Mono ((K.ιStupidTrunc e).f i') := by
  by_cases hi' : ∃ i, e.f i = i'
  · obtain ⟨i, rfl⟩ := hi'
    infer_instance
  · constructor
    intros
    apply IsZero.eq_of_tgt
    apply HomologicalComplex.isZero_extend_X
    simpa using hi'

instance : Mono (K.ιStupidTrunc e) := mono_of_mono_f _ inferInstance

lemma isIso_ιStupidTrunc_iff :
    IsIso (K.ιStupidTrunc e) ↔ K.IsStrictlySupported e := by
  constructor
  · intro
    apply isStrictlySupported_of_iso (asIso (K.ιStupidTrunc e))
  · intro
    have : ∀ i', IsIso ((K.ιStupidTrunc e).f i') := fun i' => by
      by_cases hi' : ∃ i, e.f i = i'
      · obtain ⟨i, rfl⟩ := hi'
        infer_instance
      · refine ⟨0, ?_, ?_⟩
        all_goals
          apply IsZero.eq_of_src
          apply isZero_X_of_isStrictlySupported _ e
          simpa using hi'
    apply Hom.isIso_of_components

instance [K.IsStrictlySupported e] : IsIso (K.ιStupidTrunc e) := by
  rw [isIso_ιStupidTrunc_iff]
  infer_instance

variable {K L}

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
lemma ιStupidTrunc_naturality :
    stupidTruncMap φ e ≫ L.ιStupidTrunc e = K.ιStupidTrunc e ≫ φ := by
  ext i'
  by_cases hi' : ∃ i, e.f i = i'
  · obtain ⟨i, rfl⟩ := hi'
    simp [ιStupidTrunc, ιStupidTruncf_eq, stupidTruncMap, extendMap_f _ e rfl]
  · apply (K.isZero_stupidTrunc_X e i' (fun i hi => hi' ⟨i, hi⟩)).eq_of_src

@[reassoc (attr := simp)]
lemma ιStupidTrunc_f_naturality (i' : ι') :
    (stupidTruncMap φ e).f i' ≫ (L.ιStupidTrunc e).f i' = (K.ιStupidTrunc e).f i' ≫ φ.f i' := by
  simp only [← comp_f, ιStupidTrunc_naturality]

end

section

variable (K L : HomologicalComplex C c') (φ : K ⟶ L)
  (e : c.Embedding c')

open Classical in
noncomputable def πStupidTruncf [e.IsRelIff] (i' : ι') : K.X i' ⟶ (K.stupidTrunc e).X i' :=
  if h : ∃ (i : ι), e.f i = i'
  then (K.stupidTruncXIso e h.choose_spec).inv
  else 0

set_option backward.isDefEq.respectTransparency false in
lemma πStupidTruncf_eq [e.IsRelIff] (i : ι) :
    K.πStupidTruncf e (e.f i) = ((K.restriction e).extendXIso e rfl).inv := by
  dsimp [πStupidTruncf]
  rw [dif_pos ⟨i, rfl⟩]
  simp [extendXIso, extend.XIso, stupidTruncXIso]

set_option backward.defeqAttrib.useBackward true in
lemma πStupidTruncf_eq' [e.IsRelIff] {i : ι} {i' : ι'} (h : e.f i = i') :
    K.πStupidTruncf e i' = (K.restrictionXIso e h).inv ≫
      ((K.restriction e).extendXIso e h).inv := by
  subst h
  simp [πStupidTruncf_eq, restrictionXIso]

variable [e.IsTruncLE]

set_option backward.defeqAttrib.useBackward true in
noncomputable def πStupidTrunc : K ⟶ K.stupidTrunc e where
  f := K.πStupidTruncf e
  comm' i' j' hij' := by
    by_cases hj' : ∃ j, e.f j = j'
    · obtain ⟨j, rfl⟩ := hj'
      obtain ⟨i, rfl⟩ := e.mem_prev hij'
      simp [πStupidTruncf_eq, stupidTrunc, (K.restriction e).extend_d_eq e rfl rfl]
    · apply (K.isZero_stupidTrunc_X e j' (fun j hj => hj' ⟨j, hj⟩)).eq_of_tgt

lemma isIso_πStupidTrunc_f {i' : ι'} {i : ι} (h : e.f i = i') :
    IsIso ((K.πStupidTrunc e).f i') := by
  subst h
  dsimp [πStupidTrunc]
  rw [πStupidTruncf_eq]
  infer_instance

instance (i : ι) : IsIso ((K.πStupidTrunc e).f (e.f i)) :=
  K.isIso_πStupidTrunc_f e rfl

instance (i' : ι') : Epi ((K.πStupidTrunc e).f i') := by
  by_cases hi' : ∃ i, e.f i = i'
  · obtain ⟨i, rfl⟩ := hi'
    infer_instance
  · constructor
    intros
    apply IsZero.eq_of_src
    apply HomologicalComplex.isZero_extend_X
    simpa using hi'

instance : Epi (K.πStupidTrunc e) := epi_of_epi_f _ inferInstance

variable {K L}

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
lemma πStupidTrunc_naturality :
    K.πStupidTrunc e ≫ stupidTruncMap φ e = φ ≫ L.πStupidTrunc e := by
  ext i'
  by_cases hi' : ∃ i, e.f i = i'
  · obtain ⟨i, rfl⟩ := hi'
    simp [πStupidTrunc, πStupidTruncf_eq, stupidTruncMap, extendMap_f _ e rfl]
  · apply (L.isZero_stupidTrunc_X e i' (fun i hi => hi' ⟨i, hi⟩)).eq_of_tgt

@[reassoc (attr := simp)]
lemma πStupidTrunc_f_naturality (i' : ι') :
    (K.πStupidTrunc e).f i' ≫ (stupidTruncMap φ e).f i' = φ.f i' ≫ (L.πStupidTrunc e).f i' := by
  simp only [← comp_f, πStupidTrunc_naturality]

end

section

variable (K : HomologicalComplex C c') (e : c.Embedding c') [e.IsRelIff] (i' : ι')

@[reassoc (attr := simp)]
lemma ιStupidTruncf_πStupidTruncf :
    K.ιStupidTruncf e i' ≫ K.πStupidTruncf e i' = 𝟙 _ := by
  by_cases hi' : ∃ i, e.f i = i'
  · obtain ⟨i, rfl⟩ := hi'
    rw [ιStupidTruncf_eq, πStupidTruncf_eq, Iso.hom_inv_id]
  · apply IsZero.eq_of_src
    apply isZero_stupidTrunc_X
    simpa using hi'

noncomputable def stupidTruncRetract :
    Retract ((K.stupidTrunc e).X i') (K.X i') where
  i := K.ιStupidTruncf e i'
  r := K.πStupidTruncf e i'

end

end HomologicalComplex

namespace ComplexShape.Embedding

variable (e : Embedding c c') (C : Type*) [Category* C] [HasZeroMorphisms C] [HasZeroObject C]

set_option backward.defeqAttrib.useBackward true in
@[simps]
noncomputable def ιStupidTruncNatTrans [e.IsTruncGE] :
    e.stupidTruncFunctor C ⟶ 𝟭 _ where
  app K := K.ιStupidTrunc e

set_option backward.defeqAttrib.useBackward true in
@[simps]
noncomputable def πStupidTruncNatTrans [e.IsTruncLE] :
    𝟭 _ ⟶ e.stupidTruncFunctor C  where
  app K := K.πStupidTrunc e

end ComplexShape.Embedding
end
end

/-! ### WeilConjectures.FromJoel.Algebra.Homology.Embedding.ComplementaryTrunc -/
section
section

open CategoryTheory Limits

variable {ι ι₁ ι₂ : Type*} {c : ComplexShape ι} {c₁ : ComplexShape ι₁} {c₂ : ComplexShape ι₂}

namespace HomologicalComplex

section

variable {C : Type*} [Category C] [Preadditive C] [HasZeroObject C]

variable (K : HomologicalComplex C c) {e₁ : c₁.Embedding c} {e₂ : c₂.Embedding c}
  [e₁.IsTruncLE] [e₂.IsTruncGE] (ac : e₁.AreComplementary e₂)

include ac

lemma ιStupidTrunc_πStupidTrunc :
    K.ιStupidTrunc e₂ ≫ K.πStupidTrunc e₁ = 0 := by
  ext n
  have h₁ : (K.stupidTrunc e₂).IsStrictlySupportedOutside e₁ := by
    rw [ac.isStrictlySupportedOutside₁_iff]
    infer_instance
  have h₂ : (K.stupidTrunc e₁).IsStrictlySupportedOutside e₂ := by
    rw [ac.isStrictlySupportedOutside₂_iff]
    infer_instance
  obtain ⟨i₁, rfl⟩ | ⟨i₂, rfl⟩ := ac.union n
  · apply IsZero.eq_of_src
    apply h₁.isZero
  · apply IsZero.eq_of_tgt
    apply h₂.isZero

@[simps]
noncomputable def shortComplexStupidTrunc : ShortComplex (HomologicalComplex C c) :=
  ShortComplex.mk (K.ιStupidTrunc e₂) (K.πStupidTrunc e₁) (K.ιStupidTrunc_πStupidTrunc ac)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
noncomputable def shortComplexStupidTruncSplitting₁ (n : ι₁) :
    ((K.shortComplexStupidTrunc ac).map (eval C _ (e₁.f n))).Splitting where
  r := 0
  s := (asIso ((K.πStupidTrunc e₁).f (e₁.f n))).inv
  f_r := by
    apply IsZero.eq_of_src
    dsimp
    apply IsStrictlySupportedOutside.isZero (e := e₁)
    rw [ac.isStrictlySupportedOutside₁_iff]
    infer_instance

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
noncomputable def shortComplexStupidTruncSplitting₂ (n : ι₂) :
    ((K.shortComplexStupidTrunc ac).map (eval C _ (e₂.f n))).Splitting where
  r := (asIso ((K.ιStupidTrunc e₂).f (e₂.f n))).inv
  s := 0
  s_g := by
    apply IsZero.eq_of_src
    dsimp
    apply IsStrictlySupportedOutside.isZero (e := e₂)
    rw [ac.isStrictlySupportedOutside₂_iff]
    infer_instance

noncomputable def shortComplexStupidTruncSplitting (n : ι) :
    ((K.shortComplexStupidTrunc ac).map (eval C _ n)).Splitting := by
  apply ac.desc (K.shortComplexStupidTruncSplitting₁ ac)
    (K.shortComplexStupidTruncSplitting₂ ac) n

end

end HomologicalComplex

namespace ComplexShape.Embedding.AreComplementary

variable {C : Type*} [Category C] [Preadditive C] [HasZeroObject C]

variable {e₁ : c₁.Embedding c} {e₂ : c₂.Embedding c} (ac : e₁.AreComplementary e₂)
  (K : HomologicalComplex C c)

include ac

lemma isZero_stupidTrunc_iff [e₁.IsRelIff] :
    IsZero (K.stupidTrunc e₁) ↔ K.IsStrictlySupported e₂ := by
  rw [K.isZero_stupidTrunc_iff, ac.isStrictlySupportedOutside₁_iff]

lemma isZero_stupidTrunc [e₁.IsRelIff] [K.IsStrictlySupported e₂] :
    IsZero (K.stupidTrunc e₁) := by
  rw [ac.isZero_stupidTrunc_iff]
  infer_instance

end ComplexShape.Embedding.AreComplementary
end
end

/-! ### WeilConjectures.FromJoel.Algebra.Homology.Single -/
section
section

open CategoryTheory Category Limits ZeroObject

universe v u

variable (V : Type u) [Category.{v} V] [HasZeroMorphisms V] [HasZeroObject V]

namespace HomologicalComplex

variable {ι : Type*} [DecidableEq ι] (c : ComplexShape ι)

variable {V c}

noncomputable def toSingleEquiv (A : V) (K : HomologicalComplex V c) (i j : ι) (hij : c.Rel i j) :
    (K ⟶ (single V c j).obj A) ≃ { f : K.X j ⟶ A // K.d i j ≫ f = 0 } where
  toFun f := ⟨f.f j ≫ (singleObjXSelf c j A).hom, by
    rw [← Hom.comm_assoc, single_obj_d, zero_comp, comp_zero]⟩
  invFun f := HomologicalComplex.mkHomToSingle f (fun k hk => by
    obtain rfl := (c.prev_eq' hij).symm.trans (c.prev_eq' hk)
    simpa using f.2)
  left_inv := by aesop_cat
  right_inv := by aesop_cat

noncomputable def fromSingleEquiv (A : V) (K : HomologicalComplex V c) (i j : ι) (hij : c.Rel i j) :
    ((single V c i).obj A ⟶ K) ≃ { f : A ⟶ K.X i // f ≫ K.d i j = 0 } where
  toFun f := ⟨(singleObjXSelf c i A).inv ≫ f.f i, by simp⟩
  invFun f := HomologicalComplex.mkHomFromSingle f (fun k hk => by
    obtain rfl := (c.next_eq' hij).symm.trans (c.next_eq' hk)
    simpa using f.2)
  left_inv f := by aesop_cat
  right_inv f := by aesop_cat

end HomologicalComplex
end
end

/-! ### WeilConjectures.FromJoel.Algebra.Homology.HomotopyCategory.Devissage -/
section
section

open CategoryTheory Limits

noncomputable abbrev CategoryTheory.Iso.ofIsIso {C : Type*} [Category C]
    {X Y : C} {f : X ⟶ Y} (_ : IsIso f) : X ≅ Y := asIso f

variable {C : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C] [HasZeroObject C]

namespace CochainComplex

open HomologicalComplex in
noncomputable def isoSingle (K : CochainComplex C ℤ) (n : ℤ)
    [K.IsStrictlyGE n] [K.IsStrictlyLE n] :
    K ≅ (singleFunctor C n).obj (K.X n) where
  hom := (toSingleEquiv (K.X n) K (n-1) n (by simp)).symm ⟨𝟙 _, by
    apply (isZero_of_isStrictlyGE _ n _ (by omega)).eq_of_src⟩
  inv := (fromSingleEquiv (K.X n) K n (n + 1) (by simp)).symm ⟨𝟙 _, by
    apply (isZero_of_isStrictlyLE _ n _ (by omega)).eq_of_tgt⟩
  hom_inv_id := by
    ext i
    by_cases h₁ : i ≤ n
    · obtain h₂ | rfl := h₁.lt_or_eq
      · apply (isZero_of_isStrictlyGE _ _ _ h₂).eq_of_src
      · simp [toSingleEquiv, fromSingleEquiv]
    · simp only [not_le] at h₁
      apply (isZero_of_isStrictlyLE _ _ _ h₁).eq_of_src
  inv_hom_id := by
    apply from_single_hom_ext
    simp [toSingleEquiv, fromSingleEquiv, singleFunctor, singleFunctors]

variable {ι : Type*} {c : ComplexShape ι} (e : c.Embedding (ComplexShape.up ℤ))
  [e.IsRelIff]

instance (K : CochainComplex C ℤ) (n : ℤ) [K.IsStrictlyGE n] :
    IsStrictlyGE (K.stupidTrunc e) n := by
  rw [isStrictlyGE_iff]
  intro j hj
  by_cases hj' : ∃ i, e.f i = j
  · obtain ⟨i, hi⟩ := hj'
    exact IsZero.of_iso (K.isZero_of_isStrictlyGE n _ hj) (K.stupidTruncXIso e hi)
  · apply K.isZero_stupidTrunc_X e _ (by simpa using hj')

instance (K : CochainComplex C ℤ) (n : ℤ) [K.IsStrictlyLE n] :
    IsStrictlyLE (K.stupidTrunc e) n := by
  rw [isStrictlyLE_iff]
  intro j hj
  by_cases hj' : ∃ i, e.f i = j
  · obtain ⟨i, hi⟩ := hj'
    exact IsZero.of_iso (K.isZero_of_isStrictlyLE n _ hj) (K.stupidTruncXIso e hi)
  · apply K.isZero_stupidTrunc_X e _ (by simpa using hj')

end CochainComplex

namespace HomotopyCategory

variable (S : ObjectProperty (HomotopyCategory C (ComplexShape.up ℤ))) [S.IsTriangulated]
  [S.IsClosedUnderIsomorphisms]

set_option backward.defeqAttrib.useBackward true in
lemma mem_subcategory_of_strictly_bounded (K : CochainComplex C ℤ) (a b : ℤ)
    [ha : K.IsStrictlyGE a] [hb : K.IsStrictlyLE b]
    (hK : ∀ (n : ℤ), a ≤ n → n ≤ b → S ((singleFunctor C 0).obj (K.X n))) :
    S ((quotient C _).obj K) := by
  by_cases h₀ : a ≤ b; swap
  · simp only [not_le] at h₀
    have hK' : 𝟙 K = 0 := by
      ext n
      apply IsZero.eq_of_src
      by_cases hn : a ≤ n
      · apply K.isZero_of_isStrictlyLE b _ (by omega)
      · simp only [not_le] at hn
        exact K.isZero_of_isStrictlyGE a _ hn
    apply S.prop_of_isZero
    rw [IsZero.iff_id_eq_zero, ← CategoryTheory.Functor.map_id, hK', Functor.map_zero]
  · replace h₀ := Int.le.dest h₀
    obtain ⟨n, hn⟩ := h₀
    revert K hn a b
    induction n with
    | zero =>
        intro K a b _ _ hK ha
        obtain rfl : a = b := by simpa using ha
        exact S.prop_of_iso (((singleFunctors C).shiftIso (-a) a 0 (neg_add_cancel a)).app _ ≪≫
          (singleFunctorPostcompQuotientIso C a).app _ ≪≫
          ((quotient _ _).mapIso (K.isoSingle a)).symm)
            (S.le_shift (-a) _ (hK a (by rfl) (by rfl)))
    | succ n h =>
        intro K a b _ _ hK hab
        apply S.ext_of_isTriangulatedClosed₂ _ (trianglehOfDegreewiseSplit_distinguished _
          (K.shortComplexStupidTruncSplitting
            (ComplexShape.Embedding.embeddingUpInt_areComplementary (a + n) b (by omega))))
        · dsimp
          refine @h _ (a + 1) b (CochainComplex.isStrictlyGE_of_ge _ _ b (by omega))
            inferInstance (fun m h₁ h₂ => ?_) (by omega)
          obtain h₃ | rfl := h₂.lt_or_eq
          · apply S.prop_of_isZero
            apply Functor.map_isZero
            exact CochainComplex.isZero_of_isStrictlyGE _ b _ h₃
          · obtain ⟨k, hk⟩ := Int.le.dest h₂
            exact S.prop_of_iso ((singleFunctor C 0).mapIso
              ((Iso.ofIsIso (K.isIso_ιStupidTrunc_f (ComplexShape.embeddingUpIntGE m) (i := k)
                  (by dsimp; omega))).symm))
                (hK m (by omega) h₂)
        · dsimp
          refine @h _ a (a + n) inferInstance inferInstance (fun m h₁ h₂ => ?_) rfl
          obtain ⟨k, hk⟩ := Int.le.dest h₂
          exact S.prop_of_iso ((singleFunctor C 0).mapIso
            (Iso.ofIsIso (K.isIso_πStupidTrunc_f (ComplexShape.embeddingUpIntLE (a + n)) (i := k)
            (by dsimp; omega)))) (hK m h₁ (by omega))

end HomotopyCategory
end
end

/-! ### WeilConjectures.FromJoel.Algebra.Homology.HomotopyCategory.PreservesQuasiIso -/
section
section

open CategoryTheory Limits ZeroObject Pretriangulated

namespace HomotopyCategory

variable {C₁ C₂ : Type*} [Category C₁] [Category C₂] [Abelian C₁] [Abelian C₂]
  (F : HomotopyCategory C₁ (.up ℤ) ⥤ HomotopyCategory C₂ (.up ℤ))
  [F.CommShift ℤ] [F.IsTriangulated]

set_option backward.defeqAttrib.useBackward true in
lemma preservesQuasiIso_iff_preserves_acyclic :
    preservesQuasiIso F ↔
      subcategoryAcyclic C₁ ≤ (subcategoryAcyclic C₂).inverseImage F := by
  constructor
  · intro hF K hK
    have hf : quasiIso _ _ (0 : 0 ⟶ K) := by
      rw [quasiIso_eq_trW_subcategoryAcyclic, ObjectProperty.trW_iff]
      refine ⟨K, 𝟙 K, 0, isomorphic_distinguished _
        (inv_rot_of_distTriang _ (contractible_distinguished K)) _ ?_, hK⟩
      exact Triangle.isoMk _ _ ((Functor.mapZeroObject _).symm)
        (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp)
    replace hf := hF _ hf
    simp only [MorphismProperty.inverseImage_iff,
      quasiIso_eq_trW_subcategoryAcyclic] at hf
    rw [ObjectProperty.trW_iff] at hf
    obtain ⟨Z, g, h, hT, hZ⟩ := hf
    simp only [ObjectProperty.prop_inverseImage_iff]
    have := (subcategoryAcyclic C₂).ext_of_isTriangulatedClosed₂ _ hT
    exact (subcategoryAcyclic C₂).ext_of_isTriangulatedClosed₂ _ hT
      (ObjectProperty.prop_of_isZero _ (F.map_isZero (isZero_zero _))) hZ
  · intro hF K L f hf
    simp only [MorphismProperty.inverseImage_iff,
      quasiIso_eq_trW_subcategoryAcyclic] at hf ⊢
    rw [ObjectProperty.trW_iff] at hf
    obtain ⟨Z, g, h, hT, hZ⟩ := hf
    exact ObjectProperty.trW.mk _ (F.map_distinguished _ hT) (hF _ hZ)

end HomotopyCategory
end
end

/-! ### WeilConjectures.FromJoel.Algebra.Homology.Embedding.ExtendMap -/
section
section

open CategoryTheory Category Limits ZeroObject

variable {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
variable {C D : Type*} [Category C] [HasZeroObject C] [HasZeroMorphisms C]
  [Category D] [HasZeroObject D] [HasZeroMorphisms D]

namespace HomologicalComplex

variable (K L : HomologicalComplex C c) (φ : K ⟶ L) (e : c.Embedding c') (F : C ⥤ D)
  [F.PreservesZeroMorphisms]

noncomputable def mapExtendX :
    ∀ (i : Option ι), F.obj (extend.X K i) ≅ extend.X ((F.mapHomologicalComplex c).obj K) i
  | none => F.mapZeroObject
  | some _ => Iso.refl _

lemma mapExtendX_hom_eq {i : Option ι} {j : ι} (hj : i = some j) :
    mapExtendX K F i = eqToIso (by
      subst hj
      rfl) := by
  subst hj
  rfl

set_option backward.isDefEq.respectTransparency false in
noncomputable def mapExtendIso :
    (F.mapHomologicalComplex c').obj (K.extend e) ≅
      ((F.mapHomologicalComplex c).obj K).extend e :=
  Hom.isoOfComponents (fun _ => mapExtendX _ _ _) (fun i' j' h => by
    by_cases hi' : ∃ i, e.f i = i'
    · by_cases hj' : ∃ j, e.f j = j'
      · obtain ⟨i, rfl⟩ := hi'
        obtain ⟨j, rfl⟩ := hj'
        simp [mapExtendX_hom_eq _ _ (e.r_f _), extend_d_eq _ e rfl rfl, extendXIso,
          extend.XIso, eqToHom_map]
      · apply IsZero.eq_of_tgt
        apply isZero_extend_X
        simpa using hj'
    · apply IsZero.eq_of_src
      apply Functor.map_isZero
      apply isZero_extend_X
      simpa using hi')

variable {K L}

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
lemma mapExtensIso_hom_f_naturality (i' : ι') :
    F.map ((extendMap φ e).f i') ≫ (L.mapExtendIso e F).hom.f i' =
    (K.mapExtendIso e F).hom.f i' ≫ (extendMap ((F.mapHomologicalComplex c).map φ) e).f i' := by
  by_cases hi' : ∃ i, e.f i = i'
  · obtain ⟨i, rfl⟩ := hi'
    simp [extendMap_f _ _ rfl, extendXIso, mapExtendIso, extend.XIso, eqToHom_map,
      mapExtendX_hom_eq _ _ (e.r_f i)]
  · apply IsZero.eq_of_tgt
    apply isZero_extend_X
    simpa using hi'

end HomologicalComplex

namespace ComplexShape

namespace Embedding

variable (e : c.Embedding c') (F : C ⥤ D) [F.PreservesZeroMorphisms]

set_option backward.defeqAttrib.useBackward true in
noncomputable def mapExtendFunctorNatIso :
    e.extendFunctor C ⋙ F.mapHomologicalComplex c' ≅
      F.mapHomologicalComplex c ⋙ e.extendFunctor D :=
  NatIso.ofComponents (fun K => K.mapExtendIso e F)

end Embedding

end ComplexShape
end
end

/-! ### WeilConjectures.FromJoel.Algebra.Homology.LeftResolution.Basic -/
section
section

namespace CategoryTheory.Abelian

open Category Limits Preadditive ZeroObject

variable {A C : Type*} [Category* C] [Category* A] {ι : C ⥤ A}

namespace LeftResolution

variable (Λ : LeftResolution ι) (X : A)
  [ι.Full] [ι.Faithful] [HasZeroMorphisms C] [Abelian A]

variable {X}

variable [HasZeroObject C]

noncomputable def cochainComplexFunctor : A ⥤ CochainComplex C ℤ :=
  Λ.chainComplexFunctor ⋙ ComplexShape.embeddingDownNat.extendFunctor _

variable (X)

noncomputable abbrev cochainComplex : CochainComplex C ℤ := Λ.cochainComplexFunctor.obj X

set_option backward.defeqAttrib.useBackward true in
noncomputable def cochainComplexXZeroIso : (Λ.cochainComplex X).X 0 ≅ Λ.F.obj X :=
  (Λ.chainComplex X).extendXIso _ (by dsimp) ≪≫ Λ.chainComplexXZeroIso X

set_option backward.defeqAttrib.useBackward true in
noncomputable def cochainComplexXNegOneIso :
    (Λ.cochainComplex X).X (-1) ≅ Λ.F.obj (kernel (Λ.π.app X)) :=
  (Λ.chainComplex X).extendXIso _ (by dsimp) ≪≫ Λ.chainComplexXOneIso X

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma cochainComplex_d_neg_one_zero :
    ι.map ((cochainComplex Λ X).d (-1) 0) = ι.map (cochainComplexXNegOneIso Λ X).hom ≫
      Λ.π.app (kernel (Λ.π.app X)) ≫ kernel.ι (Λ.π.app X) ≫
        ι.map (cochainComplexXZeroIso Λ X).inv := by
  dsimp [cochainComplex, cochainComplexFunctor, chainComplexFunctor,
    cochainComplexXNegOneIso]
  rw [(Λ.chainComplex X).extend_d_eq ComplexShape.embeddingDownNat (i := 1) (j := 0)
      (by simp) (by simp), ι.map_comp, ι.map_comp, map_chainComplex_d_1_0,
      ι.map_comp, Category.assoc, Category.assoc, Category.assoc, Category.assoc, ← ι.map_comp]
  rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
noncomputable def cochainComplexπ :
    (ι.mapHomologicalComplex _).obj (Λ.cochainComplex X) ⟶
      (HomologicalComplex.single A (ComplexShape.up ℤ) 0).obj X :=
  HomologicalComplex.mkHomToSingle (ι.map (Λ.cochainComplexXZeroIso X).hom ≫ Λ.π.app X) (by
    rintro i hi
    dsimp at hi
    obtain rfl : i = -1 := by omega
    dsimp
    rw [cochainComplex_d_neg_one_zero, assoc, assoc, assoc, ← ι.map_comp_assoc,
      Iso.inv_hom_id, ι.map_id, id_comp, kernel.condition, comp_zero, comp_zero])

set_option backward.defeqAttrib.useBackward true in
lemma cochainComplexπ_f_0 :
    (Λ.cochainComplexπ X).f 0 = ι.map (Λ.cochainComplexXZeroIso X).hom ≫ Λ.π.app X ≫
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 X).inv := by
  simp [cochainComplexπ ]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
@[simps]
noncomputable def cochainComplexNatTransπ :
    Λ.cochainComplexFunctor ⋙ ι.mapHomologicalComplex _ ⟶
      HomologicalComplex.single A (ComplexShape.up ℤ) 0 where
  app _ := Λ.cochainComplexπ _
  naturality X Y f := by
    ext
    dsimp [cochainComplexFunctor, cochainComplexπ, cochainComplexXZeroIso, chainComplexFunctor]
    simp only [Functor.map_comp, assoc, HomologicalComplex.mkHomToSingle_f,
      Functor.mapHomologicalComplex_obj_X]
    rw [HomologicalComplex.extendMap_f _ _ (i := 0) (by dsimp)]
    dsimp
    rw [← ι.map_comp_assoc, assoc, assoc, Iso.inv_hom_id, comp_id,
      HomologicalComplex.single_map_f_self, Iso.inv_hom_id_assoc]
    erw [← Λ.π.naturality_assoc f]
    dsimp
    rw [← ι.map_comp_assoc, assoc, assoc, assoc, Iso.inv_hom_id, comp_id,
      ι.map_comp, ι.map_comp, assoc, assoc]

instance : (Λ.cochainComplex X).IsStrictlyLE 0 where
  isZero i hi := by
    dsimp [cochainComplex, cochainComplexFunctor]
    apply HomologicalComplex.isZero_extend_X
    intro j
    simpa using hi j

set_option backward.defeqAttrib.useBackward true in
instance : CochainComplex.IsGE
    ((ι.mapHomologicalComplex _).obj (Λ.cochainComplex X)) 0 where
  exactAt i hi := by
    apply HomologicalComplex.ExactAt.of_iso _
      ((ComplexShape.embeddingDownNat.mapExtendFunctorNatIso ι).symm.app (Λ.chainComplex X))
    dsimp
    obtain ⟨j, hj⟩ : ∃ (j : ℕ), (ComplexShape.embeddingDownNat).f (j + 1) = i := by
      have : i ≤ -1 := by
        by_contra!
        obtain ⟨k, hk⟩ := @Int.eq_ofNat_of_zero_le (a := i) (by omega)
        exact hi k (by dsimp; omega)
      obtain ⟨j, hj⟩ := Int.le.dest this
      exact ⟨j, by dsimp; omega⟩
    rw [HomologicalComplex.extend_exactAt_iff _ _ hj]
    apply exactAt_map_chainComplex_succ

open CochainComplex

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
instance : QuasiIsoAt (Λ.cochainComplexπ X) 0 := by
  rw [quasiIsoAt_iff' _ (-1) 0 1 (by simp) (by simp),
    ShortComplex.quasiIso_iff_of_zeros' _ _ (by rfl) (by rfl)]; swap
  · apply (ι.map_isZero (isZero_of_isStrictlyLE _ 0 _ (by omega))).eq_of_tgt
  let S := ShortComplex.mk (Λ.π.app (kernel (Λ.π.app X)) ≫ kernel.ι _) (Λ.π.app X) (by simp)
  have hS : S.Exact := by
    rw [S.exact_iff_epi_kernel_lift,
      show kernel.lift S.g S.f S.zero = Λ.π.app (kernel (Λ.π.app X)) by
        rw [← cancel_mono (kernel.ι _), kernel.lift_ι]]
    infer_instance
  refine (ShortComplex.exact_and_epi_g_iff_of_iso ?_).2 ⟨hS, by infer_instance⟩
  refine ShortComplex.isoMk (ι.mapIso (Λ.cochainComplexXNegOneIso X))
    (ι.mapIso (Λ.cochainComplexXZeroIso X))
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 X) ?_ ?_
  · dsimp
    rw [cochainComplex_d_neg_one_zero, assoc, assoc, assoc, ← ι.map_comp,
      Iso.inv_hom_id, ι.map_id]
    dsimp
    rw [comp_id]
  · simp [cochainComplexπ_f_0, S]

instance : QuasiIso (Λ.cochainComplexπ X) where
  quasiIsoAt i := by
    by_cases hi : i = 0
    · subst hi
      infer_instance
    · rw [quasiIsoAt_iff_exactAt]
      · exact HomologicalComplex.exactAt_single_obj _ _ _ _ hi
      · by_cases hi' : 0 < i
        · exact exactAt_of_isLE _ 0 _ hi'
        · exact exactAt_of_isGE _ 0 _ (by omega)

end LeftResolution

end CategoryTheory.Abelian
end
end

/-! ### WeilConjectures.FromJoel.Algebra.Homology.Embedding.HomEquiv -/
section
section

open CategoryTheory Category Limits

namespace ComplexShape

variable {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'} (e : Embedding c c')
  {C : Type*} [Category* C] [HasZeroMorphisms C] [HasZeroObject C]

namespace Embedding

open HomologicalComplex

variable {K K' : HomologicalComplex C c'} {L L' : HomologicalComplex C c}
  [e.IsRelIff]

section

def HasDesc (φ : L ⟶ K.restriction e) : Prop :=
  ∀ (i : ι) (_ : e.BoundaryLE i) (j' : ι')
    (_ : c'.Rel (e.f i) j' ), φ.f i ≫ K.d _ j' = 0

namespace descExtend

variable (φ : L ⟶ K.restriction e) (hφ : e.HasDesc φ)

variable {e}

open Classical in
noncomputable def f (i' : ι') : (L.extend e).X i' ⟶ K.X i' :=
  if hi' : ∃ i, e.f i = i'
  then (L.extendXIso e hi'.choose_spec).hom ≫ φ.f hi'.choose ≫
    (K.restrictionXIso e hi'.choose_spec).hom
  else 0

lemma f_eq {i' : ι'} {i : ι} (hi : e.f i = i') :
    f φ i' = (L.extendXIso e hi).hom ≫ φ.f i ≫ (K.restrictionXIso e hi).hom := by
  have hi' : ∃ k, e.f k = i' := ⟨i, hi⟩
  have : hi'.choose = i := e.injective_f (by rw [hi'.choose_spec, hi])
  dsimp [f]
  rw [dif_pos ⟨i, hi⟩]
  subst this
  rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
include hφ in
@[reassoc (attr := simp)]
lemma comm (i' j' : ι') : f φ i' ≫ K.d i' j' = (L.extend e).d i' j' ≫ f φ j' := by
  by_cases hij' : c'.Rel i' j'
  · by_cases hj' : ∃ j, e.f j = j'
    · obtain ⟨j, hj⟩ := hj'
      rw [f_eq φ hj]
      by_cases hi' : ∃ i, e.f i = i'
      · obtain ⟨i, hi⟩ := hi'
        rw [f_eq φ hi, L.extend_d_eq e hi hj]
        subst hi hj
        simpa [HomologicalComplex.restrictionXIso] using φ.comm i j
      · apply (L.isZero_extend_X e i' (by simpa using hi')).eq_of_src
    · have : (L.extend e).d i' j' = 0 := by
        apply (L.isZero_extend_X e j' (by simpa using hj')).eq_of_tgt
      rw [this, zero_comp]
      by_cases hi' : ∃ i, e.f i = i'
      · obtain ⟨i, rfl⟩ := hi'
        rw [f_eq φ rfl]
        dsimp [restrictionXIso]
        rw [comp_id, Category.assoc, hφ i (e.boundaryLE hij' (by simpa using hj')) j' hij', comp_zero]
      · have : f φ i' = 0 := by
          apply (L.isZero_extend_X e i' (by simpa using hi')).eq_of_src
        rw [this, zero_comp]
  · simp [HomologicalComplex.shape _ _ _ hij']

end descExtend

variable (φ : L ⟶ K.restriction e) (hφ : e.HasDesc φ)

noncomputable def descExtend :
    L.extend e ⟶ K where
  f i' := descExtend.f φ i'
  comm' _ _ _ := descExtend.comm φ hφ _ _

variable {i' : ι'} {i : ι} (hi : e.f i = i')

lemma descExtend_f :
    (e.descExtend φ hφ).f i' = (L.extendXIso e hi).hom ≫ φ.f i ≫(K.restrictionXIso e hi).hom := by
  apply descExtend.f_eq

include hi

end

namespace homRestrict'

variable {e}
variable (ψ : L.extend e ⟶ K)

noncomputable def f (i : ι) : L.X i ⟶ (K.restriction e).X i :=
  (L.extendXIso e rfl).inv ≫ ψ.f (e.f i)

set_option backward.defeqAttrib.useBackward true in
lemma f_eq {i : ι} {i' : ι'} (h : e.f i = i') :
    f ψ i = (L.extendXIso e h).inv ≫ ψ.f i' ≫ (K.restrictionXIso e h).inv := by
  subst h
  simp [f, restrictionXIso]

set_option backward.defeqAttrib.useBackward true in
@[reassoc (attr := simp)]
lemma comm (i j : ι) :
    f ψ i ≫ K.d (e.f i) (e.f j) = L.d i j ≫ f ψ j := by
  dsimp [f]
  rw [Category.assoc, Hom.comm, L.extend_d_eq e rfl rfl, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]

end homRestrict'

set_option backward.isDefEq.respectTransparency false in
noncomputable def homRestrict' (ψ : L.extend e ⟶ K) : L ⟶ K.restriction e where
  f i := homRestrict'.f ψ i

lemma homRestrict'_f (ψ : L.extend e ⟶ K) {i : ι} {i' : ι'} (h : e.f i = i') :
    (e.homRestrict' ψ).f i = (L.extendXIso e h).inv ≫ ψ.f i'≫ (K.restrictionXIso e h).inv :=
  homRestrict'.f_eq ψ h

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma homRestrict'_hasDesc (ψ : L.extend e ⟶ K) :
    e.HasDesc (e.homRestrict' ψ) := by
  intro i hi j' hij'
  have : (L.extend e).d (e.f i) j' = 0 := by
    apply (L.isZero_extend_X e j' (hi.notMem hij')).eq_of_tgt
  dsimp [homRestrict']
  rw [homRestrict'.f_eq ψ rfl, restrictionXIso, eqToIso_refl, Iso.refl_inv, Category.assoc, Category.assoc]
  dsimp
  rw [id_comp, ψ.comm, this, zero_comp, comp_zero]

@[simp]
lemma descExtend_homRestrict' (ψ : L.extend e ⟶ K) :
    e.descExtend (e.homRestrict' ψ) (e.homRestrict'_hasDesc ψ) = ψ := by
  ext i'
  by_cases hi' : ∃ i, e.f i = i'
  · obtain ⟨i, rfl⟩ := hi'
    simp [e.homRestrict'_f _ rfl, e.descExtend_f _ _ rfl]
  · apply (L.isZero_extend_X e i' (by simpa using hi')).eq_of_src

@[simp]
lemma homRestrict'_descExtend (φ : L ⟶ K.restriction e) (hφ : e.HasDesc φ) :
    e.homRestrict' (e.descExtend φ hφ) = φ := by
  ext i
  simp [e.homRestrict'_f _ rfl, e.descExtend_f _ _ rfl]

set_option backward.defeqAttrib.useBackward true in
@[reassoc]
lemma homRestrict'_postcomp (α : K ⟶ K') (ψ : L.extend e ⟶ K) :
    e.homRestrict' (ψ ≫ α) = e.homRestrict' ψ ≫ restrictionMap α e:= by
  ext i
  simp [homRestrict'_f _ _ rfl, restrictionXIso]

@[reassoc]
lemma extend_comp_homRestrict' (ψ : L.extend e ⟶ K) (β : L' ⟶ L) :
    e.homRestrict' (extendMap β e ≫ ψ) =
      β ≫ e.homRestrict' ψ := by
  ext i
  simp [homRestrict'_f _ _ rfl, extendMap_f β e rfl]

@[simps]
noncomputable def homEquiv' (L : HomologicalComplex C c) (K : HomologicalComplex C c') :
    (L.extend e ⟶ K) ≃ { φ : L ⟶ K.restriction e // e.HasDesc φ } where
  toFun ψ := ⟨e.homRestrict' ψ, e.homRestrict'_hasDesc ψ⟩
  invFun φ := e.descExtend φ.1 φ.2
  left_inv ψ := by simp
  right_inv φ := by simp

end Embedding

end ComplexShape
end
end

/-! ### WeilConjectures.FromJoel.Algebra.Homology.Embedding.StupidFiltration -/
section
section

open CategoryTheory Category Limits

namespace ComplexShape

namespace Embedding

variable {ι₁ : Type*} {c₁ : ComplexShape ι₁} {ι : Type*} {c : ComplexShape ι}
  (e₁ : Embedding c₁ c)
  {ι₂ : Type*} {c₂ : ComplexShape ι₂} (e₂ : Embedding c₂ c)
  {ι₃ : Type*} {c₃ : ComplexShape ι₃} (e₃ : Embedding c₃ c)

structure Subset : Prop where
  subset : Set.range e₁.f ⊆ Set.range e₂.f

namespace Subset

lemma refl : e₁.Subset e₁ where
  subset := by rfl

variable {e₁ e₂ e₃}

lemma trans (h₁₂ : e₁.Subset e₂) (h₂₃ : e₂.Subset e₃) : e₁.Subset e₃ where
  subset := h₁₂.subset.trans h₂₃.subset

section

variable (h : e₁.Subset e₂)
include h
lemma exists_index (i₁ : ι₁) : ∃ (i₂ : ι₂), e₂.f i₂ = e₁.f i₁ := h.subset ⟨i₁, rfl⟩

noncomputable def index (i₁ : ι₁) : ι₂ := (h.exists_index i₁).choose

lemma f_index (i₁ : ι₁) : e₂.f (h.index i₁) = e₁.f i₁ := (h.exists_index i₁).choose_spec

end

end Subset

end Embedding

end ComplexShape

namespace HomologicalComplex

variable {C : Type*} [Category C] [HasZeroMorphisms C] [HasZeroObject C]
variable {ι ι₁ ι₂ ι₃ : Type*} {c₁ : ComplexShape ι₁} {c₂ : ComplexShape ι₂}
  {c₃ : ComplexShape ι₃} {c : ComplexShape ι}
  (K L : HomologicalComplex C c) (φ : K ⟶ L)
  {e₁ : c₁.Embedding c} {e₂ : c₂.Embedding c} {e₃ : c₃.Embedding c} (h : e₁.Subset e₂)

set_option backward.defeqAttrib.useBackward true in
noncomputable def restrictionStupidTruncIso [e₁.IsRelIff] [e₂.IsRelIff] :
    (K.stupidTrunc e₂).restriction e₁ ≅ K.restriction e₁ :=
  Hom.isoOfComponents (fun i₁ => K.stupidTruncXIso e₂ (h.f_index i₁)) (fun i₁ j₁ _ => by
    dsimp [stupidTrunc, stupidTruncXIso]
    rw [(K.restriction e₂).extend_d_eq e₂ (h.f_index i₁) (h.f_index j₁),
      K.restriction_d_eq e₂ (h.f_index i₁) (h.f_index j₁)]
    simp [restrictionXIso])

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
variable {K L} in
@[reassoc (attr := simp)]
lemma restrictionStupidTruncIso_hom_naturality [e₁.IsRelIff] [e₂.IsRelIff] :
    restrictionMap (stupidTruncMap φ e₂) e₁ ≫ (L.restrictionStupidTruncIso h).hom =
      (K.restrictionStupidTruncIso h).hom ≫ restrictionMap φ e₁ := by
  ext i₁
  dsimp [stupidTruncMap, restrictionStupidTruncIso, stupidTruncXIso]
  rw [extendMap_f _ e₂ (h.f_index i₁), restrictionMap_f' _ e₂ (h.f_index i₁)]
  simp [restrictionXIso]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
variable {K L} in
@[reassoc (attr := simp)]
lemma restrictionStupidTruncIso_inv_naturality [e₁.IsRelIff] [e₂.IsRelIff] :
    (K.restrictionStupidTruncIso h).inv ≫ restrictionMap (stupidTruncMap φ e₂) e₁ =
       restrictionMap φ e₁ ≫ (L.restrictionStupidTruncIso h).inv := by
  ext i₁
  dsimp [stupidTruncMap, restrictionStupidTruncIso, stupidTruncXIso]
  rw [extendMap_f _ e₂ (h.f_index i₁), restrictionMap_f' _ e₂ (h.f_index i₁)]
  simp [restrictionXIso]

noncomputable def mapStupidTruncLE [e₁.IsTruncLE] [e₂.IsRelIff] :
    K.stupidTrunc e₂ ⟶ K.stupidTrunc e₁ :=
  e₁.liftExtend ((K.restrictionStupidTruncIso h).hom)
    (fun _ hi₁ _ _ => hi₁.false_of_isTruncLE.elim)

noncomputable def mapStupidTruncGE [e₁.IsTruncGE] [e₂.IsRelIff] :
    K.stupidTrunc e₁ ⟶ K.stupidTrunc e₂ :=
  e₁.descExtend ((K.restrictionStupidTruncIso h).inv)
    (fun _ hi₁ _ _ => hi₁.false_of_isTruncGE.elim)

open ComplexShape.Embedding

set_option backward.isDefEq.respectTransparency false in
variable {K L} in
@[reassoc (attr := simp)]
lemma mapStupidTruncLE_naturality [e₁.IsTruncLE] [e₂.IsRelIff] :
    stupidTruncMap φ e₂ ≫ L.mapStupidTruncLE h =
      K.mapStupidTruncLE h ≫ stupidTruncMap φ e₁ := by
  apply (e₁.homEquiv _ _).injective
  ext1
  dsimp [homEquiv, mapStupidTruncLE, stupidTruncMap]
  rw [homRestrict_precomp, homRestrict_comp_extendMap, homRestrict_liftExtend,
    homRestrict_liftExtend]
  apply restrictionStupidTruncIso_hom_naturality

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
lemma mapStupidTruncLE_fac [e₁.IsTruncLE] [e₂.IsTruncLE] :
    K.πStupidTrunc e₂ ≫ K.mapStupidTruncLE h = K.πStupidTrunc e₁ := by
  apply (e₁.homEquiv _ _).injective
  ext i₁ : 2
  dsimp [mapStupidTruncLE]
  rw [homRestrict_precomp, homRestrict_liftExtend, homRestrict_f e₁ _ rfl]
  dsimp [πStupidTrunc]
  rw [πStupidTruncf_eq, πStupidTruncf_eq' _ _ (h.f_index i₁)]
  simp [restrictionStupidTruncIso, stupidTruncXIso, extendXIso, extend.XIso, restrictionXIso]

variable (e₁) in
@[simp]
theorem mapStupidTruncLE_refl [e₁.IsTruncLE] :
    K.mapStupidTruncLE (Subset.refl e₁) = 𝟙 _ := by
  rw [← cancel_epi (K.πStupidTrunc e₁), mapStupidTruncLE_fac, comp_id]

@[reassoc (attr := simp)]
theorem mapStupidTruncLE_trans [e₁.IsTruncLE] [e₂.IsTruncLE] [e₃.IsTruncLE]
    (h' : e₂.Subset e₃) :
    K.mapStupidTruncLE h' ≫ K.mapStupidTruncLE h = K.mapStupidTruncLE (h.trans h') := by
  rw [← cancel_epi (K.πStupidTrunc e₃), mapStupidTruncLE_fac_assoc,
    mapStupidTruncLE_fac, mapStupidTruncLE_fac]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
variable {K L} in
@[reassoc (attr := simp)]
lemma mapStupidTruncGE_naturality [e₁.IsTruncGE] [e₂.IsRelIff] :
    K.mapStupidTruncGE h ≫ stupidTruncMap φ e₂ =
      stupidTruncMap φ e₁ ≫ L.mapStupidTruncGE h := by
  apply (e₁.homEquiv' _ _).injective
  ext1
  dsimp [homEquiv, mapStupidTruncGE, stupidTruncMap]
  rw [homRestrict'_postcomp, extend_comp_homRestrict', homRestrict'_descExtend,
    homRestrict'_descExtend]
  apply restrictionStupidTruncIso_inv_naturality

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
lemma mapStupidTruncGE_fac [e₁.IsTruncGE] [e₂.IsTruncGE] :
    K.mapStupidTruncGE h ≫ K.ιStupidTrunc e₂ = K.ιStupidTrunc e₁ := by
  apply (e₁.homEquiv' _ _).injective
  ext i₁ : 2
  dsimp [mapStupidTruncGE]
  rw [homRestrict'_postcomp, homRestrict'_descExtend, homRestrict'_f e₁ _ rfl]
  dsimp [ιStupidTrunc]
  rw [ιStupidTruncf_eq, ιStupidTruncf'_eq _ _ (h.f_index i₁)]
  simp [restrictionStupidTruncIso, stupidTruncXIso, extendXIso, extend.XIso, restrictionXIso]

set_option backward.defeqAttrib.useBackward true in
lemma isIso_mapStupidTruncGE_f [e₁.IsTruncGE] [e₂.IsTruncGE] (i : ι)
    (hi : (∃ i₁, e₁.f i₁ = i) ∨ (∀ i₂, e₂.f i₂ ≠ i)) :
    IsIso ((K.mapStupidTruncGE h).f i) := by
  obtain ⟨i₁, hi₁⟩ | hi := hi
  · have fac := (eval _ _ i).congr_map (K.mapStupidTruncGE_fac h)
    dsimp at fac
    obtain ⟨i₂, hi₂⟩ := h.subset ⟨_, hi₁⟩
    have := K.isIso_ιStupidTrunc_f e₁ hi₁
    have := K.isIso_ιStupidTrunc_f e₂ hi₂
    exact IsIso.of_isIso_fac_right fac
  · refine ⟨0, ?_, ?_⟩
    · apply IsZero.eq_of_src
      apply isZero_stupidTrunc_X
      intro i₁ hi₁
      obtain ⟨i₂, hi₂⟩ := h.subset ⟨_, hi₁⟩
      exact hi i₂ hi₂
    · apply IsZero.eq_of_src
      apply isZero_stupidTrunc_X
      exact hi

variable (e₁) in
@[simp]
theorem mapStupidTruncGE_refl [e₁.IsTruncGE] :
    K.mapStupidTruncGE (Subset.refl e₁) = 𝟙 _ := by
  rw [← cancel_mono (K.ιStupidTrunc e₁), mapStupidTruncGE_fac, id_comp]

@[reassoc (attr := simp)]
theorem mapStupidTruncGE_trans [e₁.IsTruncGE] [e₂.IsTruncGE] [e₃.IsTruncGE]
    (h' : e₂.Subset e₃) :
    K.mapStupidTruncGE h ≫ K.mapStupidTruncGE h' = K.mapStupidTruncGE (h.trans h') := by
  rw [← cancel_mono (K.ιStupidTrunc e₃), assoc, mapStupidTruncGE_fac,
    mapStupidTruncGE_fac, mapStupidTruncGE_fac]

end HomologicalComplex

namespace ComplexShape

namespace Embedding

namespace Subset

variable {ι ι₁ ι₂ ι₃ : Type*} {c₁ : ComplexShape ι₁} {c₂ : ComplexShape ι₂}
  {c₃ : ComplexShape ι₃} {c : ComplexShape ι}
  {e₁ : c₁.Embedding c} {e₂ : c₂.Embedding c} (h : e₁.Subset e₂)
variable (C : Type*) [Category C] [HasZeroMorphisms C] [HasZeroObject C]

set_option backward.defeqAttrib.useBackward true in
@[simps!]
noncomputable def restrictionStupidTruncNatIso [e₁.IsRelIff] [e₂.IsRelIff] :
    e₂.stupidTruncFunctor C ⋙ e₁.restrictionFunctor C ≅ e₁.restrictionFunctor C :=
  NatIso.ofComponents (fun K => K.restrictionStupidTruncIso h)

section

variable [e₁.IsTruncLE] [e₂.IsRelIff] (h : e₁.Subset e₂)
variable (C : Type*) [Category C] [HasZeroMorphisms C] [HasZeroObject C]

set_option backward.defeqAttrib.useBackward true in
@[simps]
noncomputable def mapStupidTruncLE :
    e₂.stupidTruncFunctor C ⟶ e₁.stupidTruncFunctor C where
  app K := K.mapStupidTruncLE h

end

section

variable [e₁.IsTruncGE] [e₂.IsRelIff] (h : e₁.Subset e₂)
variable (C : Type*) [Category C] [HasZeroMorphisms C] [HasZeroObject C]

set_option backward.defeqAttrib.useBackward true in
@[simps]
noncomputable def mapStupidTruncGE :
    e₁.stupidTruncFunctor C ⟶ e₂.stupidTruncFunctor C where
  app K := K.mapStupidTruncGE h

end

end Subset

section

variable {ι' : Type*} {c' : ComplexShape ι'} {α : Type*} [Category α] {ι : α → Type*}
  {c : Π (a : α), ComplexShape (ι a)} (e : Π (a : α), Embedding (c a) c')
  (he : ∀ ⦃a a' : α⦄ (_ : a' ⟶ a), (e a).Subset (e a'))
  [∀ a, (e a).IsTruncLE]
  (C : Type*) [Category C] [HasZeroMorphisms C] [HasZeroObject C]

set_option backward.defeqAttrib.useBackward true in
@[simps]
noncomputable def stupidTruncLEFiltration :
    α ⥤ (HomologicalComplex C c' ⥤ HomologicalComplex C c') where
  obj a := (e a).stupidTruncFunctor C
  map {a a'} φ := (he φ).mapStupidTruncLE C

end

section

variable {ι' : Type*} {c' : ComplexShape ι'} {α : Type*} [Category α] {ι : α → Type*}
  {c : Π (a : α), ComplexShape (ι a)} (e : Π (a : α), Embedding (c a) c')
  (he : ∀ ⦃a a' : α⦄ (_ : a ⟶ a'), (e a).Subset (e a'))
  [∀ a, (e a).IsTruncGE]
  (C : Type*) [Category C] [HasZeroMorphisms C] [HasZeroObject C]

set_option backward.defeqAttrib.useBackward true in
@[simps]
noncomputable def stupidTruncGEFiltration :
    α ⥤ (HomologicalComplex C c' ⥤ HomologicalComplex C c') where
  obj a := (e a).stupidTruncFunctor C
  map {a a'} φ := (he φ).mapStupidTruncGE C

end

end Embedding

end ComplexShape
end
end

/-! ### WeilConjectures.FromJoel.Algebra.Homology.TotalComplex -/
section
section

open CategoryTheory Category Limits Preadditive

namespace HomologicalComplex₂

variable {C : Type*} [Category C] [Preadditive C]
  {I₁ I₂ I₁₂ : Type*} {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂}
  {K L : HomologicalComplex₂ C c₁ c₂} (φ φ' : K ⟶ L)
  (c₁₂ : ComplexShape I₁₂) [DecidableEq I₁₂] [TotalComplexShape c₁ c₂ c₁₂]
  [K.HasTotal c₁₂] [L.HasTotal c₁₂]

namespace total

variable (K L) in
@[simp]
lemma map_add : map (φ + φ') c₁₂ = map φ c₁₂ + map φ' c₁₂ := by
  ext i₁₂ i₁ i₂ h
  simp [HomologicalComplex.add_f_apply]

variable (K L) in
@[simp]
lemma map_zero : map (0 : K ⟶ L) c₁₂ = 0 := by
  ext i₁₂ i₁ i₂ h
  simp

variable (K) in
lemma isZero (hK : IsZero K) : IsZero (K.total c₁₂) := by
  rw [IsZero.iff_id_eq_zero, ← map_id, hK.eq_of_src (𝟙 K) 0,
    map_zero]

end total

end HomologicalComplex₂
end
end

/-! ### WeilConjectures.FromJoel.Algebra.Homology.HomologicalBicomplex -/
section
section

open CategoryTheory Limits

variable {C D : Type*} [Category* C] [Category* D] [HasZeroMorphisms C] [HasZeroMorphisms D]
  (F : C ⥤ D)
  {I₁ I₂ : Type*} (c₁ : ComplexShape I₁) (c₂ : ComplexShape I₂)

namespace CategoryTheory

namespace Functor

abbrev mapHomologicalComplex₂ [F.PreservesZeroMorphisms] :
    HomologicalComplex₂ C c₁ c₂ ⥤ HomologicalComplex₂ D c₁ c₂ :=
  (F.mapHomologicalComplex c₂).mapHomologicalComplex c₁

end Functor

end CategoryTheory
end
end

/-! ### WeilConjectures.FromJoel.Algebra.Homology.TotalComplexMap -/
section
section

open CategoryTheory Category Limits

namespace HomologicalComplex₂

variable {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]
  (F : C ⥤ D) [F.Additive]
  {I₁ I₂ I : Type*} {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂}
  [DecidableEq I] (K L : HomologicalComplex₂ C c₁ c₂) (φ : K ⟶ L) (c : ComplexShape I)
  [TotalComplexShape c₁ c₂ c]

abbrev _root_.CategoryTheory.Functor.PreservesTotalComplex :=
  ∀ n, PreservesColimit (Discrete.functor
    (K.toGradedObject.mapObjFun (ComplexShape.π c₁ c₂ c) n)) F

variable [K.HasTotal c] [L.HasTotal c] [F.PreservesTotalComplex K c]
  [F.PreservesTotalComplex L c]

instance hasTotalOfPreserves : ((F.mapHomologicalComplex₂ c₁ c₂).obj K).HasTotal c := fun n =>
  hasColimit_of_iso (F := (Discrete.functor (K.toGradedObject.mapObjFun
    (ComplexShape.π c₁ c₂ c) n)) ⋙ F) (Discrete.natIso (fun _ => Iso.refl _))

set_option backward.isDefEq.respectTransparency false in
noncomputable def mapTotalXIso (n : I) :
    (((F.mapHomologicalComplex₂ c₁ c₂).obj K).total c).X n ≅ F.obj ((K.total c).X n) := by
  let s := (K.toGradedObject.mapObjFun (ComplexShape.π c₁ c₂ c) n)
  have : HasCoproduct (fun x => s x) := inferInstanceAs (HasCoproduct s)
  letI : PreservesColimit (Discrete.functor s) F :=
    inferInstanceAs (PreservesColimit (Discrete.functor
    (K.toGradedObject.mapObjFun (ComplexShape.π c₁ c₂ c) n)) F)
  have : HasCoproduct (fun x => F.obj (s x)) :=
    inferInstanceAs (HasCoproduct
      (((F.mapHomologicalComplex₂ c₁ c₂).obj K).toGradedObject.mapObjFun
        (ComplexShape.π c₁ c₂ c) n))
  exact asIso (Limits.sigmaComparison F s)

section

variable (i₁ : I₁) (i₂ : I₂) (n : I)

@[reassoc (attr := simp)]
lemma ι_mapTotalXIso_hom (h : ComplexShape.π c₁ c₂ c ⟨i₁, i₂⟩ = n) :
    ((F.mapHomologicalComplex₂ c₁ c₂).obj K).ιTotal c i₁ i₂ n h ≫ (mapTotalXIso F K c n).hom =
      F.map (K.ιTotal c i₁ i₂ n h) := by
  let s := (K.toGradedObject.mapObjFun (ComplexShape.π c₁ c₂ c) n)
  have : HasCoproduct (fun x => F.obj (s x)) :=
    inferInstanceAs (HasCoproduct
      (((F.mapHomologicalComplex₂ c₁ c₂).obj K).toGradedObject.mapObjFun
        (ComplexShape.π c₁ c₂ c) n))
  apply ι_comp_sigmaComparison F s

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
lemma map_ι_mapTotalXIso_inv (h : ComplexShape.π c₁ c₂ c ⟨i₁, i₂⟩ = n) :
    F.map (K.ιTotal c i₁ i₂ n h) ≫ (mapTotalXIso F K c n).inv =
      ((F.mapHomologicalComplex₂ c₁ c₂).obj K).ιTotal c i₁ i₂ n h := by
  rw [← ι_mapTotalXIso_hom, assoc, Iso.hom_inv_id, comp_id]

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
lemma mapHomologicalComplex₂_d₁ :
    ((F.mapHomologicalComplex₂ c₁ c₂).obj K).d₁ c i₁ i₂ n =
      F.map (K.d₁ c i₁ i₂ n) ≫ (mapTotalXIso F K c n).inv := by
  by_cases h₁ : c₁.Rel i₁ (c₁.next i₁)
  · by_cases h₂ : ComplexShape.π c₁ c₂ c (c₁.next i₁, i₂) = n
    · simp [d₁_eq _ _ h₁ _ _ h₂]
    · simp [d₁_eq_zero' _ _ h₁ _ _ h₂]
  · simp [d₁_eq_zero _ _ _ _ _ h₁]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
lemma mapHomologicalComplex₂_d₂ :
    ((F.mapHomologicalComplex₂ c₁ c₂).obj K).d₂ c i₁ i₂ n =
      F.map (K.d₂ c i₁ i₂ n) ≫ (mapTotalXIso F K c n).inv := by
  by_cases h₁ : c₂.Rel i₂ (c₂.next i₂)
  · by_cases h₂ : ComplexShape.π c₁ c₂ c (i₁, c₂.next i₂) = n
    · simp [d₂_eq _ _ _ h₁ _ h₂]
    · simp [d₂_eq_zero' _ _ _ h₁ _ h₂]
  · simp [d₂_eq_zero _ _ _ _ _ h₁]

end

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
variable {K L} in
@[reassoc (attr := simp)]
lemma mapTotalXIso_hom_naturality (n : I) :
    (total.map ((F.mapHomologicalComplex₂ c₁ c₂).map φ) c).f n ≫ (mapTotalXIso F L c n).hom =
      (mapTotalXIso F K c n).hom ≫ F.map ((total.map φ c).f n) := by
  ext i₁ i₂ h
  dsimp
  simp only [ιTotal_map_assoc, Functor.mapHomologicalComplex_map_f,
    ι_mapTotalXIso_hom, ι_mapTotalXIso_hom_assoc, ← F.map_comp, ιTotal_map]

set_option backward.isDefEq.respectTransparency false in
noncomputable def mapTotalIso : ((F.mapHomologicalComplex₂ c₁ c₂).obj K).total c ≅
    (F.mapHomologicalComplex c).obj (K.total c) :=
  HomologicalComplex.Hom.isoOfComponents (mapTotalXIso F K c) (by
    intros
    ext
    simp only [Functor.mapHomologicalComplex_obj_d, total_d,
      Functor.map_add, Preadditive.comp_add, ι_mapTotalXIso_hom_assoc, ← F.map_comp, ι_D₁, ι_D₂,
      Preadditive.add_comp, ι_D₁_assoc, mapHomologicalComplex₂_d₁, assoc, Iso.inv_hom_id, comp_id,
      ι_D₂_assoc, mapHomologicalComplex₂_d₂])

variable {K L}

set_option backward.defeqAttrib.useBackward true in
@[reassoc]
lemma mapTotalIso_hom_naturality :
    total.map ((F.mapHomologicalComplex₂ c₁ c₂).map φ) c ≫ (mapTotalIso F L c).hom =
      (mapTotalIso F K c).hom ≫ (F.mapHomologicalComplex c).map (total.map φ c) := by
  ext1 n
  dsimp [mapTotalIso]
  rw [mapTotalXIso_hom_naturality]

@[reassoc]
lemma mapTotalIso_inv_naturality :
    (F.mapHomologicalComplex c).map (total.map φ c) ≫ (mapTotalIso F L c).inv =
    (mapTotalIso F K c).inv ≫ total.map ((F.mapHomologicalComplex₂ c₁ c₂).map φ) c := by
  rw [← cancel_epi (mapTotalIso F K c).hom, Iso.hom_inv_id_assoc,
    ← mapTotalIso_hom_naturality_assoc, Iso.hom_inv_id, comp_id]

end HomologicalComplex₂
end
end

/-! ### WeilConjectures.FromJoel.CategoryTheory.Idempotents.Basic -/
section
section

namespace CategoryTheory

variable {C : Type*} [Category* C]

lemma retract_of_isIdempotentComplete [IsIdempotentComplete C]
    (Y : C) (p : Y ⟶ Y) (hp : p ≫ p = p) :
    ∃ (X : C) (e : Retract X Y), e.r ≫ e.i = p := by
  obtain ⟨X, j, q, hjq, hqj⟩ := IsIdempotentComplete.idempotents_split _ _ hp
  exact ⟨X, Retract.mk j q hjq, hqj⟩

end CategoryTheory
end
end

/-! ### WeilConjectures.FromJoel.Algebra.Homology.BicomplexColumns -/
section
section

open CategoryTheory Category Limits ComplexShape

instance {C ι : Type*} [Category C] [HasZeroMorphisms C]
    {c : ComplexShape ι} (i : ι) :
    (HomologicalComplex.eval C c i).PreservesZeroMorphisms where

namespace CategoryTheory

variable {C : Type*} [Category C]

namespace GradedObject

instance {I : Type*} (i : I) [HasZeroMorphisms C] :
    (GradedObject.eval i : GradedObject I C ⥤ C).PreservesZeroMorphisms where

section Preadditive

variable {I : Type*} [Preadditive C] {X Y : GradedObject I C}

instance : Add (X ⟶ Y) where
  add φ₁ φ₂ i := φ₁ i + φ₂ i

instance : Neg (X ⟶ Y) where
  neg φ i := -φ i

@[simp]
theorem add_apply (φ₁ φ₂ : X ⟶ Y) (i : I) : (φ₁ + φ₂) i = φ₁ i + φ₂ i := rfl

@[simp]
theorem neg_apply (φ : X ⟶ Y) (i : I) : (-φ) i = -φ i := rfl

instance : AddCommGroup (X ⟶ Y) where
  add_assoc _ _ _ := by ext; dsimp; rw [add_assoc]
  zero_add _ := by ext; dsimp; rw [zero_add]
  add_zero _ := by ext; dsimp; rw [add_zero]
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext; dsimp; rw [neg_add_cancel]
  add_comm _ _ := by ext; dsimp; rw [add_comm]

instance : Preadditive (GradedObject I C) where

end Preadditive

section

variable {I J : Type*} {X Y : GradedObject I C} (φ φ' : X ⟶ Y) (p : I → J)
  [X.HasMap p] [Y.HasMap p]

variable (X Y) in
@[simp]
lemma mapMap_zero [HasZeroMorphisms C] : mapMap (0 : X ⟶ Y) p = 0 := by aesop_cat

@[simp]
lemma mapMap_add [Preadditive C] : mapMap (φ + φ') p = mapMap φ p + mapMap φ' p := by aesop_cat

lemma isIso_mapMap_apply (j : J) (h : ∀ (i : I) (_ : p i = j), IsIso (φ i)) :
    IsIso (mapMap φ p j) :=
  ⟨Y.descMapObj p (fun i hi => (letI := h i hi; inv (φ i)) ≫ X.ιMapObj p i j hi),
    by aesop_cat, by aesop_cat⟩

end

instance {I : Type*} (i : I) [Preadditive C] :
    (GradedObject.eval i : GradedObject I C ⥤ C).Additive where

variable [Preadditive C]
variable {I : Type*} (S : ShortComplex (GradedObject I C))
  {J : Type*} (p : I → J)
  [S.X₁.HasMap p] [S.X₂.HasMap p] [S.X₃.HasMap p]

@[simps]
noncomputable def mapShortComplex : ShortComplex (GradedObject J C) where
  f := mapMap S.f p
  g := mapMap S.g p
  zero := by rw [← mapMap_comp, S.zero, mapMap_zero]

@[simps]
def shortComplexSplittingEquiv :
    S.Splitting ≃ (∀ (i : I), (S.map (eval i)).Splitting) where
  toFun σ i := σ.map (eval i)
  invFun τ :=
    { r := fun i => (τ i).r
      s := fun i => (τ i).s
      s_g := by ext i; exact (τ i).s_g
      f_r := by ext i; exact (τ i).f_r
      id := by ext i; exact (τ i).id }
  left_inv _ := rfl
  right_inv _ := rfl

set_option backward.isDefEq.respectTransparency false in
@[simps]
noncomputable def mapShortComplexSplitting (σ : S.Splitting) :
    (mapShortComplex S p).Splitting where
  r := mapMap σ.r p
  s := mapMap σ.s p
  s_g := by
    dsimp only [mapShortComplex]
    rw [← mapMap_comp, σ.s_g, mapMap_id]
  f_r := by
    dsimp only [mapShortComplex]
    rw [← mapMap_comp, σ.f_r, mapMap_id]
  id := by
    dsimp only [mapShortComplex]
    rw [← mapMap_comp, ← mapMap_comp, ← mapMap_add, σ.id, mapMap_id]

end GradedObject

namespace Limits

section

variable [IsIdempotentComplete C] {I : Type*}
  {X : I → C} (Y : I → C)
  (hX : ∀ (i : I), Retract (X i) (Y i))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
include hX in
lemma hasCoproduct_of_direct_factor [HasCoproduct Y] : HasCoproduct X := by
  let p : ∐ Y ⟶ ∐ Y := Sigma.map (fun i => (hX i).r ≫ (hX i).i)
  obtain ⟨S, h, fac⟩ := retract_of_isIdempotentComplete _ p (by aesop_cat)
  refine ⟨Cofan.mk S (fun i => (hX i).i ≫ Sigma.ι Y i ≫ h.r),
    Cofan.IsColimit.mk _ (fun c => h.i ≫ Sigma.desc (fun i => (hX i).r ≫ c.inj i))
      (fun c i => by simp [p, reassoc_of% fac])
      (fun c m hm => ?_)⟩
  dsimp at m ⊢
  rw [← cancel_epi h.r]
  ext i
  simp only [← dsimp% hm, reassoc_of% fac]
  dsimp [p]
  simp only [Category.assoc, Sigma.ι_map_assoc, colimit.ι_desc, Cofan.mk_pt, Cofan.mk_ι_app,
    Retract.retract_assoc]
  simp only [← Category.assoc]
  congr 1
  rw [← cancel_mono h.i]
  simp [fac, p]

end

section

variable [HasZeroMorphisms C] {I : Type*} (X : I → C) {J : Type*} (ι : J → I)
  [HasCoproduct (X ∘ ι)] (hι : Function.Injective ι)
  (hX : ∀ (i : I), ¬ i ∈ Set.range ι → IsZero (X i))

open Classical in
@[simps! pt]
noncomputable def cofanOfIsZero : Cofan X := Cofan.mk (∐ (X ∘ ι)) (fun i =>
  if hi : i ∈ Set.range ι
  then eqToHom (by
    congr
    exact hi.choose_spec.symm) ≫ Sigma.ι _ hi.choose
  else 0)

include hι in
lemma cofanOfIsZero_inj (j : J) :
    (cofanOfIsZero X ι).inj (ι j) = Sigma.ι (X ∘ ι) j := by
  dsimp [cofanOfIsZero]
  have hi : ι j ∈ Set.range ι := ⟨j, rfl⟩
  rw [dif_pos hi]
  apply Sigma.eqToHom_comp_ι (X ∘ ι)
  exact (hι hi.choose_spec).symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
include hι in
noncomputable def isColimitCofanOfIsZero : IsColimit (cofanOfIsZero X ι) :=
  Cofan.IsColimit.mk _ (fun s => Sigma.desc (f := X ∘ ι) (fun j => s.inj (ι j)))
    (fun s i => by
      by_cases hi : i ∈ Set.range ι
      · obtain ⟨j, rfl⟩ := hi
        dsimp
        rw [cofanOfIsZero_inj _ _ hι]
        simp
      · apply (hX i hi).eq_of_src)
    (fun s m hm => by
      dsimp
      apply Limits.Sigma.hom_ext (f := X ∘ ι)
      intro j
      simp only [colimit.ι_desc, Cofan.mk_ι_app, ← hm]
      rw [cofanOfIsZero_inj _ _ hι])

section

variable {D : Type*} [Category D] [HasZeroMorphisms D] (F : C ⥤ D) [F.PreservesZeroMorphisms]
  [PreservesColimit (Discrete.functor (X ∘ ι)) F]

set_option backward.isDefEq.respectTransparency false in
include hι hX in
lemma preservesColimitOfIsZero : PreservesColimit (Discrete.functor X) F := by
  have : HasCoproduct ((F.obj ∘ X) ∘ ι) := by
    let h := isColimitOfPreserves F (coproductIsCoproduct (X ∘ ι))
    exact ⟨_, (isColimitMapCoconeCofanMkEquiv _ _ _).1 h⟩
  have : HasCoproduct fun b ↦ F.obj ((X ∘ ι) b) := by assumption
  apply preservesColimit_of_preserves_colimit_cocone (isColimitCofanOfIsZero X ι hι hX)
  refine (isColimitMapCoconeCofanMkEquiv _ _ _).2
    (IsColimit.ofIsoColimit (isColimitCofanOfIsZero (F.obj ∘ X) ι hι
      (fun i hi => F.map_isZero (hX i hi)))
      (Cofan.ext (asIso (sigmaComparison F (X ∘ ι))) ?_))
  intro i
  by_cases hi : i ∈ Set.range ι
  · obtain ⟨j, rfl⟩ := hi
    change _ = F.map ((cofanOfIsZero X ι).inj (ι j))
    rw [cofanOfIsZero_inj _ _ hι, cofanOfIsZero_inj _ _ hι]
    erw [ι_comp_sigmaComparison]
    rfl
  · apply (F.map_isZero (hX _ hi)).eq_of_src

end

end

section

variable {I : Type*} (X : I → C) (i : I)
    (hX : ∀ j, j ≠ i → IsZero (X j))

open Classical in
@[simp]
noncomputable def cofanOfIsZeroButOne : Cofan X := Cofan.mk (X i)
  (fun j => if h : j = i then eqToHom (by rw [h]) else (hX _ h).to_ _)

@[simp]
lemma cofanOfIsZeroButOne_ι_self :
    (cofanOfIsZeroButOne X i hX).inj i = 𝟙 _ :=
  dif_pos rfl

set_option backward.defeqAttrib.useBackward true in
noncomputable def isColimitCofanOfIsZeroButOne :
    IsColimit (cofanOfIsZeroButOne X i hX) :=
  Cofan.IsColimit.mk _ (fun s => s.inj i) (fun s j => by
    by_cases hj : j = i
    · subst hj
      simp
    · apply (hX _ hj).eq_of_src) (fun s m hm => by
      dsimp
      simpa using hm i)

include hX in
lemma hasCoproduct_of_isZero_but_one : HasCoproduct X :=
  ⟨⟨_, isColimitCofanOfIsZeroButOne X i hX⟩⟩

end

end Limits

end CategoryTheory

section

open HomologicalComplex

variable {ι : Type*} {C : Type*} [Category C] [HasZeroMorphisms C]
  {c : ComplexShape ι} {K L : HomologicalComplex C c}

lemma quasiIso_iff_acyclic (f : K ⟶ L) [∀ i, K.HasHomology i] [∀ i, L.HasHomology i]
    (hK : K.Acyclic) :
    QuasiIso f ↔ L.Acyclic := by
  simp only [quasiIso_iff, acyclic_iff, fun i => quasiIsoAt_iff_exactAt f i (hK i)]

end

namespace HomologicalComplex

namespace HomologySequence

open ComposableArrows Abelian

section

variable {C ι : Type*} [Category C] [Abelian C] {c : ComplexShape ι}
  {S₁ S₂ : ShortComplex (HomologicalComplex C c)} (φ : S₁ ⟶ S₂)
  (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact)

include hS₁ hS₂

lemma mono_homologyMap_τ₂ (j : ι)
    (h₁ : Mono (homologyMap φ.τ₁ j))
    (h₂ : Mono (homologyMap φ.τ₃ j))
    (h₃ : ∀ i, c.Rel i j → Epi (homologyMap φ.τ₃ i)) :
    Mono (homologyMap φ.τ₂ j) := by
  by_cases hj : ∃ i, c.Rel i j
  · obtain ⟨i, hij⟩ := hj
    apply mono_of_epi_of_mono_of_mono
        ((δ₀Functor ⋙ δ₀Functor).map (mapComposableArrows₅ φ hS₁ hS₂ i j hij))
    · exact (composableArrows₅_exact hS₁ i j hij).δ₀.δ₀
    · exact (composableArrows₅_exact hS₂ i j hij).δ₀.δ₀
    · exact h₃ i hij
    · exact h₁
    · exact h₂
  · have := hS₂.mono_f
    exact mono_of_mono_of_mono_of_mono (mapComposableArrows₂ φ j)
      (composableArrows₂_exact hS₁ j)
      (mono_homologyMap_of_mono_of_not_rel S₂.f j (by simpa using hj)) h₁ h₂

lemma epi_homologyMap_τ₂ (i : ι)
    (h₁ : Epi (homologyMap φ.τ₁ i))
    (h₂ : Epi (homologyMap φ.τ₃ i))
    (h₃ : ∀ j, c.Rel i j → Mono (homologyMap φ.τ₁ j)) :
    Epi (homologyMap φ.τ₂ i) := by
  by_cases hi : ∃ j, c.Rel i j
  · obtain ⟨j, hij⟩ := hi
    apply epi_of_epi_of_epi_of_mono
        ((δlastFunctor ⋙ δlastFunctor).map (mapComposableArrows₅ φ hS₁ hS₂ i j hij))
    · exact (composableArrows₅_exact hS₁ i j hij).δlast.δlast
    · exact (composableArrows₅_exact hS₂ i j hij).δlast.δlast
    · exact h₁
    · exact h₂
    · exact h₃ j hij
  · have := hS₁.epi_g
    exact epi_of_epi_of_epi_of_epi (mapComposableArrows₂ φ i)
      (composableArrows₂_exact hS₂ i)
      (epi_homologyMap_of_epi_of_not_rel S₁.g i (by simpa using hi)) h₁ h₂

lemma isIso_homologyMap_τ₂ (j : ι)
    (h₁ : IsIso (homologyMap φ.τ₁ j))
    (h₂ : IsIso (homologyMap φ.τ₃ j))
    (h₃ : ∀ i, c.Rel i j → Epi (homologyMap φ.τ₃ i))
    (h₄ : ∀ k, c.Rel j k → Mono (homologyMap φ.τ₁ k)) :
    IsIso (homologyMap φ.τ₂ j) := by
  have := mono_homologyMap_τ₂ φ hS₁ hS₂ j inferInstance inferInstance h₃
  have := epi_homologyMap_τ₂ φ hS₁ hS₂ j inferInstance inferInstance h₄
  apply isIso_of_mono_of_epi

lemma quasiIso_τ₂ (h₁ : QuasiIso φ.τ₁) (h₃ : QuasiIso φ.τ₃) :
    QuasiIso φ.τ₂ := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  apply isIso_homologyMap_τ₂ φ hS₁ hS₂
  all_goals infer_instance

end

end HomologySequence

end HomologicalComplex

namespace HomologicalComplex₂

variable {C : Type*} [Category C] [Preadditive C]
  {ι₁ ι₂ ι : Type*} {c₁ : ComplexShape ι₁} {c₂ : ComplexShape ι₂}

section

variable [IsIdempotentComplete C]
  {K : HomologicalComplex₂ C c₁ c₂} (L : HomologicalComplex₂ C c₁ c₂)
  (c : ComplexShape ι) [TotalComplexShape c₁ c₂ c]
  (h : ∀ i₁ i₂, Retract ((K.X i₁).X i₂) ((L.X i₁).X i₂))

include h in
lemma hasTotal_of_retract [L.HasTotal c] : K.HasTotal c :=
  fun i => hasCoproduct_of_direct_factor
    (GradedObject.mapObjFun L.toGradedObject (π c₁ c₂ c) i) (fun _ => h _ _)

variable {ι₁' : Type*} {c₁' : ComplexShape ι₁'} (e : c₁'.Embedding c₁) [e.IsRelIff]
  [HasZeroObject C]

instance [K.HasTotal c] : HomologicalComplex₂.HasTotal (K.stupidTrunc e) c :=
  hasTotal_of_retract K c
    (fun i₁ i₂ => (K.stupidTruncRetract e i₁).map (HomologicalComplex.eval _ _ i₂))

end

section

variable (K : HomologicalComplex₂ C c₁ c₂)
  (c : ComplexShape ι) [TotalComplexShape c₁ c₂ c]
  (n : ι)

structure CoreHasTotal where
  J : Type*
  φ₁ : J → ι₁
  φ₂ : J → ι₂
  π_φ (j : J) : ComplexShape.π c₁ c₂ c ⟨φ₁ j, φ₂ j⟩ = n
  hφ : Function.Injective (fun j ↦ (φ₁ j, φ₂ j))
  isZero (i₁ : ι₁) (i₂ : ι₂) (hi : ComplexShape.π c₁ c₂ c ⟨i₁, i₂⟩ = n)
    (h : ¬ IsZero ((K.X i₁).X i₂)) : ∃ j, φ₁ j = i₁ ∧ φ₂ j = i₂
  hasCoproduct' : HasCoproduct (fun j => (K.X (φ₁ j)).X (φ₂ j)) := by infer_instance

namespace CoreHasTotal

variable {K c n}
variable (κ : K.CoreHasTotal c n)

@[simps]
def φ : κ.J → π c₁ c₂ c ⁻¹' {n} := fun j => ⟨⟨κ.φ₁ j, κ.φ₂ j⟩, κ.π_φ j⟩

lemma injective_φ : Function.Injective κ.φ := by
  intro j₁ j₂ h
  apply κ.hφ
  rwa [Subtype.ext_iff] at h

attribute [instance] hasCoproduct'

instance : HasCoproduct (K.toGradedObject.mapObjFun (π c₁ c₂ c) n ∘ κ.φ) := κ.hasCoproduct'

lemma isZero' (i : π c₁ c₂ c ⁻¹' {n}) (hi : i ∉ Set.range κ.φ) :
    IsZero ((K.X i.1.1).X i.1.2) := by
  obtain ⟨⟨i₁, i₂⟩, hi₁₂⟩ := i
  by_contra h
  apply hi
  obtain ⟨j, rfl, rfl⟩ := κ.isZero i₁ i₂ hi₁₂ h
  exact ⟨j, rfl⟩

noncomputable def cofan : Cofan (K.toGradedObject.mapObjFun (ComplexShape.π c₁ c₂ c) n) :=
  cofanOfIsZero (K.toGradedObject.mapObjFun (ComplexShape.π c₁ c₂ c) n) κ.φ

noncomputable def isColimit : IsColimit κ.cofan :=
  isColimitCofanOfIsZero (K.toGradedObject.mapObjFun (ComplexShape.π c₁ c₂ c) n) κ.φ
    κ.injective_φ κ.isZero'

include κ in
theorem hasCoproduct :
    HasCoproduct (K.toGradedObject.mapObjFun (ComplexShape.π c₁ c₂ c) n) :=
  ⟨_, κ.isColimit⟩

section

variable {D : Type*} [Category D] [Preadditive D] (F : C ⥤ D) [F.PreservesZeroMorphisms]
  [PreservesColimit (Discrete.functor (fun j => (K.X (κ.φ₁ j)).X (κ.φ₂ j))) F]

include κ in
lemma preserves : PreservesColimit (Discrete.functor
    (K.toGradedObject.mapObjFun (ComplexShape.π c₁ c₂ c) n)) F := by
  have : PreservesColimit (Discrete.functor (K.toGradedObject.mapObjFun (π c₁ c₂ c) n ∘ φ κ)) F :=
    by assumption
  exact preservesColimitOfIsZero (X := (K.toGradedObject.mapObjFun (ComplexShape.π c₁ c₂ c) n))
    κ.φ κ.injective_φ κ.isZero' F

end

end CoreHasTotal

end

section

instance : (toGradedObjectFunctor C c₁ c₂).Additive where

variable (S S' : ShortComplex (HomologicalComplex₂ C c₁ c₂)) (φ : S ⟶ S')
  (c : ComplexShape ι) [DecidableEq ι] [TotalComplexShape c₁ c₂ c]
  [S.X₁.HasTotal c] [S.X₂.HasTotal c] [S.X₃.HasTotal c]
  [S'.X₁.HasTotal c] [S'.X₂.HasTotal c] [S'.X₃.HasTotal c]

@[simps]
noncomputable def total.shortComplex : ShortComplex (HomologicalComplex C c) where
  f := total.map S.f c
  g := total.map S.g c
  zero := by rw [← total.map_comp, S.zero, total.map_zero]

set_option backward.defeqAttrib.useBackward true in
noncomputable def total.shortComplexSplitting
    (σ : (S.map (toGradedObjectFunctor C c₁ c₂)).Splitting) (i : ι) :
    ((total.shortComplex S c).map (HomologicalComplex.eval _ _ i)).Splitting := by
  have : (ShortComplex.map S (toGradedObjectFunctor C c₁ c₂)).X₁.HasMap (π c₁ c₂ c) := by
    dsimp
    infer_instance
  have : (ShortComplex.map S (toGradedObjectFunctor C c₁ c₂)).X₂.HasMap (π c₁ c₂ c) := by
    dsimp
    infer_instance
  have : (ShortComplex.map S (toGradedObjectFunctor C c₁ c₂)).X₃.HasMap (π c₁ c₂ c) := by
    dsimp
    infer_instance
  exact GradedObject.shortComplexSplittingEquiv _
    (GradedObject.mapShortComplexSplitting _ _ σ) i

variable {S S'}

set_option backward.defeqAttrib.useBackward true in
@[simps]
noncomputable def total.mapShortComplex : total.shortComplex S c ⟶ total.shortComplex S' c where
  τ₁ := total.map φ.τ₁ _
  τ₂ := total.map φ.τ₂ _
  τ₃ := total.map φ.τ₃ _
  comm₁₂ := by
    dsimp
    simp only [← total.map_comp, φ.comm₁₂]
  comm₂₃ := by
    dsimp
    simp only [← total.map_comp, φ.comm₂₃]

end

end HomologicalComplex₂

namespace ComplexShape

open Embedding

set_option backward.defeqAttrib.useBackward true in
lemma embeddingUpIntGE_monotone (a a' : ℤ) (h : a' ≤ a) :
    (embeddingUpIntGE a).Subset (embeddingUpIntGE a') where
  subset := by
    obtain ⟨k, rfl⟩ := Int.le.dest h
    rintro _ ⟨l, rfl⟩
    exact ⟨k + l, by dsimp; omega⟩

end ComplexShape

namespace CochainComplex

section

variable (C : Type*) [Category C] [HasZeroMorphisms C] [HasZeroObject C]

noncomputable abbrev stupidFiltrationGEFunctor :
    ℤᵒᵖ ⥤ CochainComplex C ℤ ⥤ CochainComplex C ℤ :=
  ComplexShape.Embedding.stupidTruncGEFiltration
    (fun n => ComplexShape.embeddingUpIntGE n.unop)
      (fun _ _ φ => ComplexShape.embeddingUpIntGE_monotone _ _ (leOfHom φ.unop)) C

variable {C}
variable (K L : CochainComplex C ℤ)

noncomputable abbrev stupidFiltrationGE : ℤᵒᵖ ⥤ CochainComplex C ℤ :=
  stupidFiltrationGEFunctor C ⋙ ((evaluation _ _).obj K)

set_option backward.defeqAttrib.useBackward true in
noncomputable def stupidFiltrationGEObjToSingle (n : ℤ) :
    K.stupidFiltrationGE.obj ⟨n⟩ ⟶ (HomologicalComplex.single C (up ℤ) n).obj (K.X n) :=
  HomologicalComplex.mkHomToSingle
    (K.stupidTruncXIso (embeddingUpIntGE n) (add_zero n)).hom (by
      rintro k hk
      apply IsZero.eq_of_src
      apply K.isZero_stupidTrunc_X
      dsimp at hk ⊢
      omega)

set_option backward.defeqAttrib.useBackward true in
@[reassoc]
lemma stupidFiltrationGE_map_to_single (n₀ n₁ : ℤ) (h : n₀ < n₁) :
    K.stupidFiltrationGE.map (homOfLE h.le).op ≫
      K.stupidFiltrationGEObjToSingle n₀ = 0 := by
  apply HomologicalComplex.to_single_hom_ext
  apply IsZero.eq_of_src
  apply K.isZero_stupidTrunc_X
  intros
  dsimp
  omega

@[simps]
noncomputable def shortComplexStupidFiltrationGE (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁) :
    ShortComplex (CochainComplex C ℤ) :=
  ShortComplex.mk _ _ (K.stupidFiltrationGE_map_to_single n₀ n₁ (by omega))

set_option backward.defeqAttrib.useBackward true in
lemma isIso_stupidFiltrationGE_map_f (n₀ n₁ : ℤ) (h : n₀ ≤ n₁) (k : ℤ) (hk : n₁ ≤ k ∨ k < n₀) :
    IsIso ((K.stupidFiltrationGE.map (homOfLE h).op).f k) := by
  apply HomologicalComplex.isIso_mapStupidTruncGE_f
  obtain hk|hk := hk
  · obtain ⟨j, hj⟩ := Int.le.dest hk
    exact Or.inl ⟨j, by dsimp; omega⟩
  · exact Or.inr (fun i₂ => by dsimp; omega)

set_option backward.defeqAttrib.useBackward true in
variable {K L} in
@[simps]
noncomputable def mapShortComplexStupidFiltrationGE (φ : K ⟶ L) (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁) :
    K.shortComplexStupidFiltrationGE n₀ n₁ h ⟶ L.shortComplexStupidFiltrationGE n₀ n₁ h where
  τ₁ := ((stupidFiltrationGEFunctor C).obj ⟨n₁⟩).map φ
  τ₂ := ((stupidFiltrationGEFunctor C).obj ⟨n₀⟩).map φ
  τ₃ := (HomologicalComplex.single C (up ℤ) n₀).map (φ.f n₀)
  comm₁₂ := by dsimp; simp
  comm₂₃ := by
    apply HomologicalComplex.to_single_hom_ext
    simp [stupidFiltrationGEObjToSingle, HomologicalComplex.single_map_f_self]

end

section

variable {C : Type*} [Category C] [Preadditive C] [HasZeroObject C]
  (K L : CochainComplex C ℤ) (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
noncomputable def shortComplexStupidFiltrationGESplitting (k : ℤ) :
    ((K.shortComplexStupidFiltrationGE n₀ n₁ h).map
      (HomologicalComplex.eval _ _ k)).Splitting :=
  if hk : k = n₀
  then
    { s := eqToHom (by dsimp; rw [hk]) ≫
          (HomologicalComplex.singleObjXSelf (up ℤ) n₀ (K.X n₀)).hom ≫
          eqToHom (by rw [hk]) ≫ (K.stupidTruncXIso (embeddingUpIntGE n₀)
            (i := 0) (by dsimp; omega)).inv
      s_g := by
        subst hk
        simp [stupidFiltrationGEObjToSingle]
      r := 0
      f_r := by
        apply IsZero.eq_of_src
        apply K.isZero_stupidTrunc_X
        intro
        dsimp
        omega
      id := by
        subst hk
        simp [stupidFiltrationGEObjToSingle] }
  else
    have := K.isIso_stupidFiltrationGE_map_f n₀ n₁ (by omega) k (by omega)
    { r := inv ((K.stupidFiltrationGE.map (homOfLE (show n₀ ≤ n₁ by omega)).op).f k)
      s := 0
      s_g := by
        apply IsZero.eq_of_tgt
        exact HomologicalComplex.isZero_single_obj_X (up ℤ) _ _ _ hk }

end

end CochainComplex

namespace HomologicalComplex₂

section

variable (C : Type*) [Category C] [HasZeroMorphisms C] [HasZeroObject C]
  {ι₁ ι₂ : Type*} [DecidableEq ι₁] (c₁ : ComplexShape ι₁) (c₂ : ComplexShape ι₂)

noncomputable abbrev singleColumn (i₁ : ι₁) :
    HomologicalComplex C c₂ ⥤ HomologicalComplex₂ C c₁ c₂ :=
  HomologicalComplex.single (HomologicalComplex C c₂) c₁ i₁

variable {C c₂}

lemma isZero_singleColumn_X (K : HomologicalComplex C c₂)
    (i₁ i₁' : ι₁) (h : i₁' ≠ i₁) :
    IsZero (((singleColumn C c₁ c₂ i₁).obj K).X i₁') :=
  HomologicalComplex.isZero_single_obj_X _ _ _ _ h

lemma isZero_singleColumn_X_X (K : HomologicalComplex C c₂)
    (i₁ i₁' : ι₁) (h : i₁' ≠ i₁) (i₂ : ι₂) :
    IsZero ((((singleColumn C c₁ c₂ i₁).obj K).X i₁').X i₂) :=
  (HomologicalComplex.eval C c₂ i₂).map_isZero (isZero_singleColumn_X c₁ K i₁ i₁' h)

noncomputable def singleColumnXIso (K : HomologicalComplex C c₂) (i₁ : ι₁) :
    ((singleColumn C c₁ c₂ i₁).obj K).X i₁ ≅ K := by
  apply HomologicalComplex.singleObjXSelf

noncomputable def singleColumnXXIso (K : HomologicalComplex C c₂) (i₁ : ι₁) (i₂ : ι₂) :
    (((singleColumn C c₁ c₂ i₁).obj K).X i₁).X i₂ ≅ K.X i₂ :=
  (HomologicalComplex.eval C c₂ i₂).mapIso (singleColumnXIso c₁ K i₁)

@[reassoc]
lemma singleColumn_obj_X_d (K : HomologicalComplex C c₂) (i₁ : ι₁) (i₂ i₂' : ι₂) :
    (((singleColumn C c₁ c₂ i₁).obj K).X i₁).d i₂ i₂' =
      (singleColumnXXIso c₁ K i₁ i₂).hom ≫ K.d i₂ i₂' ≫
        (singleColumnXXIso c₁ K i₁ i₂').inv := by
  dsimp only [singleColumn, singleColumnXXIso]
  simp only [Functor.mapIso_hom, HomologicalComplex.eval_map,
    Functor.mapIso_inv, HomologicalComplex.Hom.comm_assoc]
  rw [← HomologicalComplex.comp_f, Iso.hom_inv_id, HomologicalComplex.id_f,
    comp_id]

end

section

variable (C : Type*) [Category C] [Preadditive C] [HasZeroObject C]
  {ι₁ ι₂ ι : Type*} [DecidableEq ι₁] [DecidableEq ι] (c₁ : ComplexShape ι₁) (c₂ : ComplexShape ι₂)
  (K : HomologicalComplex C c₂) (i₁ : ι₁) (c : ComplexShape ι)
  [TotalComplexShape c₁ c₂ c]
  [((singleColumn C c₁ c₂ i₁).obj K).HasTotal c]

set_option backward.isDefEq.respectTransparency false in
@[simp]
lemma singleColumn_d₁ (x : ι₁) (y : ι₂) (n : ι) :
    ((singleColumn C c₁ c₂ i₁).obj K).d₁ c x y n = 0 := by
  by_cases hx : c₁.Rel x (c₁.next x)
  · by_cases hx' : π c₁ c₂ c (next c₁ x, y) = n
    · rw [d₁_eq _ _ hx _ _ hx']
      simp [singleColumn]
    · rw [d₁_eq_zero' _ _ hx _ _ hx']
  · rw [d₁_eq_zero _ _ _ _ _ hx]

lemma singleColumn_d₂ (y y' : ι₂) (hy : c₂.Rel y y') (n : ι)
    (hn : π c₁ c₂ c (i₁, y') = n) :
    ((singleColumn C c₁ c₂ i₁).obj K).d₂ c i₁ y n =
      ε₂ c₁ c₂ c (i₁, y) • (singleColumnXXIso c₁ K i₁ y).hom ≫ K.d y y' ≫
        (singleColumnXXIso c₁ K i₁ y').inv ≫
        ((singleColumn C c₁ c₂ i₁).obj K).ιTotal c i₁ y' n hn := by
  simp [d₂_eq _ _ _ hy _ hn, singleColumn_obj_X_d]

end

end HomologicalComplex₂

namespace HomologicalComplex₂

variable (C : Type*) [Category C] [Abelian C]
  {D : Type*} [Category D] [Preadditive D] [HasFiniteCoproducts D]
  {ι : Type*} (c : ComplexShape ι)

noncomputable abbrev rowFiltrationGEFunctor :
    ℤᵒᵖ ⥤ HomologicalComplex₂ C (up ℤ) c ⥤ HomologicalComplex₂ C (up ℤ) c :=
  CochainComplex.stupidFiltrationGEFunctor _

variable {C c}

set_option backward.defeqAttrib.useBackward true in
noncomputable abbrev rowFiltrationGE (K : HomologicalComplex₂ C (up ℤ) c) :
    ℤᵒᵖ ⥤ HomologicalComplex₂ C (up ℤ) c :=
  rowFiltrationGEFunctor C c ⋙ ((evaluation _ _).obj K)

set_option backward.defeqAttrib.useBackward true in
instance (K : HomologicalComplex₂ C (up ℤ) c) (n : ℤ) :
    CochainComplex.IsStrictlyGE ((rowFiltrationGE K).obj ⟨n⟩) n := by
  dsimp
  infer_instance

set_option backward.defeqAttrib.useBackward true in
instance (K : HomologicalComplex₂ C (up ℤ) c) (n x : ℤ) [CochainComplex.IsStrictlyLE K x] :
    CochainComplex.IsStrictlyLE ((rowFiltrationGE K).obj ⟨n⟩) x := by
  dsimp
  infer_instance

noncomputable abbrev rowFiltrationGEMap {K L : HomologicalComplex₂ C (up ℤ) c} (φ : K ⟶ L) :
    K.rowFiltrationGE ⟶ L.rowFiltrationGE :=
  Functor.whiskerLeft _ ((evaluation _ _).map φ)

variable (K : HomologicalComplex₂ C (up ℤ) (up ℤ))
variable [K.HasTotal (up ℤ)]

set_option backward.defeqAttrib.useBackward true in
instance (n : ℤᵒᵖ) : (K.rowFiltrationGE.obj n).HasTotal (up ℤ) := by
  dsimp [rowFiltrationGE]
  infer_instance

instance (L : CochainComplex C ℤ) (i₂ : ℤ) :
    ((singleColumn C (up ℤ) (up ℤ) i₂).obj L).HasTotal (up ℤ) :=
  fun n => hasCoproduct_of_isZero_but_one _ ⟨⟨i₂, n - i₂⟩, by simp⟩ (by
    rintro ⟨⟨x, y⟩, hxy⟩ h
    apply isZero_singleColumn_X_X
    simp at hxy h
    omega)

@[simp]
noncomputable def cofanSingleColumnObjTotal (L : CochainComplex C ℤ) (x y n : ℤ) (h : x + y = n) :
  GradedObject.CofanMapObjFun (((singleColumn C (up ℤ) (up ℤ) x).obj L).toGradedObject)
    (π (up ℤ) (up ℤ) (up ℤ)) n :=
  cofanOfIsZeroButOne  _ ⟨⟨x, y⟩, h⟩ (by
    rintro ⟨⟨x', y'⟩, hxy⟩ h'
    apply isZero_singleColumn_X_X
    simp at hxy h'
    omega)

noncomputable def isColimitCofanSingleColumnObjTotal
    (L : CochainComplex C ℤ) (x y n : ℤ) (h : x + y = n) :
    IsColimit (cofanSingleColumnObjTotal L x y n h) := by
  apply isColimitCofanOfIsZeroButOne

noncomputable def singleColumnObjTotalXIso
    (L : CochainComplex C ℤ) (x y n : ℤ) (h : x + y = n) :
    (((singleColumn C (up ℤ) (up ℤ) x).obj L).total (up ℤ)).X n ≅ L.X y :=
  ((cofanSingleColumnObjTotal L x y n h).iso
    (isColimitCofanSingleColumnObjTotal L x y n h)).symm ≪≫ (singleColumnXXIso (up ℤ) L x y)

lemma singleColumnObjTotalXIso_inv
    (L : CochainComplex C ℤ) (x y n : ℤ) (h : x + y = n) :
    (singleColumnObjTotalXIso L x y n h).inv =
      (singleColumnXXIso (up ℤ) L x y).inv ≫
        ((singleColumn C (up ℤ) (up ℤ) x).obj L).ιTotal (up ℤ) x y n h := by
  rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
noncomputable def singleColumnObjTotal (L : CochainComplex C ℤ) (x x' : ℤ) (h : x + x' = 0) :
    ((singleColumn C (up ℤ) (up ℤ) x).obj L).total (up ℤ) ≅ L⟦x'⟧ :=
  Iso.symm (HomologicalComplex.Hom.isoOfComponents
    (fun n => (singleColumnObjTotalXIso L _ _ _ (by dsimp; omega)).symm) (by
      intro y y' h
      dsimp at h ⊢
      simp only [singleColumnObjTotalXIso_inv, total_d, Preadditive.comp_add, Category.assoc, ι_D₁,
        singleColumn_d₁, comp_zero, ι_D₂, zero_add, Linear.units_smul_comp]
      rw [singleColumn_d₂ _ _ _ _ _ _ _ (y' + x')
        (by dsimp; omega) _ (by dsimp; omega)]
      obtain rfl : x' = -x := by omega
      simp))

set_option backward.defeqAttrib.useBackward true in
@[reassoc (attr := simp)]
theorem singleColumnObjTotal_inv_naturality {K L : CochainComplex C ℤ} (φ : K ⟶ L)
    (x x' : ℤ) (h : x + x' = 0) :
    (singleColumnObjTotal K x x' h).inv ≫
      total.map ((HomologicalComplex.single _ (up ℤ) x).map φ) (up ℤ) =
      φ⟦x'⟧' ≫ (singleColumnObjTotal L x x' h).inv := by
  ext n
  dsimp [singleColumnObjTotal]
  rw [singleColumnObjTotalXIso_inv, singleColumnObjTotalXIso_inv, Category.assoc, ιTotal_map,
    HomologicalComplex.single_map_f_self]
  simp [singleColumnXXIso, singleColumnXIso, HomologicalComplex.singleObjXSelf,
    HomologicalComplex.singleObjXIsoOfEq]

@[reassoc (attr := simp)]
theorem singleColumnObjTotal_hom_naturality {K L : CochainComplex C ℤ} (φ : K ⟶ L)
    (x x' : ℤ) (h : x + x' = 0) :
    total.map ((HomologicalComplex.single _ (up ℤ) x).map φ) (up ℤ) ≫
      (singleColumnObjTotal L x x' h).hom =
      (singleColumnObjTotal K x x' h).hom ≫ φ⟦x'⟧' := by
  rw [← cancel_epi (singleColumnObjTotal K x x' h).inv,
    singleColumnObjTotal_inv_naturality_assoc, Iso.inv_hom_id, comp_id, Iso.inv_hom_id_assoc]

section

variable (K : HomologicalComplex₂ D (up ℤ) (up ℤ)) (x₀ y₀ : ℤ)
    [CochainComplex.IsStrictlyLE K x₀] [∀ x, CochainComplex.IsStrictlyLE (K.X x) y₀] (n : ℤ)

def coreHasTotalOfIsStrictlyLE :
    K.CoreHasTotal (up ℤ) n where
  J := Fin (Int.toNat (x₀ + y₀ - n + 1))
  φ₁ := fun ⟨k, _⟩ => x₀ - k
  φ₂ := fun ⟨k, _⟩ => n - x₀ + k
  π_φ _ := by simp
  hφ j₁ j₂ h := by aesop
  isZero i₁ i₂ h h' := by
    dsimp at h
    have h₁ : i₁ ≤ x₀ := by
      by_contra!
      exact h' ((HomologicalComplex.eval _ _ i₂).map_isZero
        (CochainComplex.isZero_of_isStrictlyLE K _ _ this))
    have h₂ : i₂ ≤ y₀ := by
      by_contra!
      exact h' (CochainComplex.isZero_of_isStrictlyLE (K.X i₁) _ _ this)
    obtain ⟨k, hk⟩ := Int.le.dest h₁
    refine ⟨⟨k, ?_⟩, by dsimp; omega, by dsimp; omega⟩
    rw [Int.lt_toNat]
    omega

instance : Fintype (K.coreHasTotalOfIsStrictlyLE x₀ y₀ n).J := by
  dsimp [coreHasTotalOfIsStrictlyLE]
  infer_instance

lemma hasTotal_of_isStrictlyLE (K : HomologicalComplex₂ D (up ℤ) (up ℤ)) (x₀ y₀ : ℤ)
    [CochainComplex.IsStrictlyLE K x₀] [∀ x, CochainComplex.IsStrictlyLE (K.X x) y₀] :
    K.HasTotal (up ℤ) := fun n => (K.coreHasTotalOfIsStrictlyLE x₀ y₀ n).hasCoproduct

lemma preservesTotal_of_isStrictlyLE
    (K : HomologicalComplex₂ D (up ℤ) (up ℤ)) (x₀ y₀ : ℤ)
    [CochainComplex.IsStrictlyLE K x₀] [∀ x, CochainComplex.IsStrictlyLE (K.X x) y₀]
    {E : Type*} [Category E] [Preadditive E] (F : D ⥤ E) [F.Additive] :
    F.PreservesTotalComplex K (up ℤ) := fun n =>
  (K.coreHasTotalOfIsStrictlyLE x₀ y₀ n).preserves F

end

set_option backward.defeqAttrib.useBackward true in
lemma total.quasiIso_map_of_finitely_many_columns {K L : HomologicalComplex₂ C (up ℤ) (up ℤ)}
    (φ : K ⟶ L) [K.HasTotal (up ℤ)] [L.HasTotal (up ℤ)] (x₀ x₁ : ℤ)
    [CochainComplex.IsStrictlyGE K x₀] [CochainComplex.IsStrictlyLE K x₁]
    [CochainComplex.IsStrictlyGE L x₀] [CochainComplex.IsStrictlyLE L x₁]
    (hφ : ∀ (i : ℤ), x₀ ≤ i → i ≤ x₁ → QuasiIso (φ.f i)) :
    QuasiIso (total.map φ (up ℤ)) := by
  suffices hφ' : ∀ (k : ℕ) (x : ℤ) (_ : x₁ + 1 - k = x),
      QuasiIso (total.map ((rowFiltrationGEMap φ).app ⟨x⟩) (up ℤ)) by
    obtain ⟨k, x, hx, hx'⟩ : ∃ (k : ℕ) (x : ℤ) (_ : x₁ + 1 - k = x), x ≤ x₀ := by
      by_cases h : x₀ ≤ x₁
      · obtain ⟨k, hk⟩ := Int.le.dest h
        exact ⟨k + 1, _, rfl, by omega⟩
      · exact ⟨0, _, rfl, by omega⟩
    have := CochainComplex.isStrictlyGE_of_ge K _ _ hx'
    have := CochainComplex.isStrictlyGE_of_ge L _ _ hx'
    refine (quasiIso_iff_of_arrow_mk_iso _ _ ?_).1 (hφ' k x hx)
    refine Arrow.isoMk
      (total.mapIso (asIso (HomologicalComplex.ιStupidTrunc K (embeddingUpIntGE x))) _)
      (total.mapIso (asIso (HomologicalComplex.ιStupidTrunc L (embeddingUpIntGE x))) _) ?_
    dsimp
    simp only [← map_comp, HomologicalComplex.ιStupidTrunc_naturality]
  intro k
  induction k with
  | zero =>
      intro x hx
      obtain rfl : x₁ + 1 = x := by simpa using hx
      dsimp
      rw [quasiIso_iff_acyclic]
      all_goals
        apply HomologicalComplex.acyclic_of_isZero
        apply total.isZero
        apply (Embedding.embeddingUpInt_areComplementary x₁ (x₁ + 1) rfl).symm.isZero_stupidTrunc
  | succ k hk =>
      intro x hx
      replace hx : x₁ = x + k := by omega
      replace hk := hk (x + 1) (by omega)
      let S₁ := CochainComplex.shortComplexStupidFiltrationGE K x _ rfl
      let S₂ := CochainComplex.shortComplexStupidFiltrationGE L x _ rfl
      have : HasTotal S₁.X₁ (up ℤ) := by dsimp [S₁]; infer_instance
      have : HasTotal S₁.X₂ (up ℤ) := by dsimp [S₁]; infer_instance
      have : HasTotal S₁.X₃ (up ℤ) := by dsimp [S₁]; infer_instance
      have : HasTotal S₂.X₁ (up ℤ) := by dsimp [S₂]; infer_instance
      have : HasTotal S₂.X₂ (up ℤ) := by dsimp [S₂]; infer_instance
      have : HasTotal S₂.X₃ (up ℤ) := by dsimp [S₂]; infer_instance
      let ψ : S₁ ⟶ S₂ := CochainComplex.mapShortComplexStupidFiltrationGE φ x _ rfl
      apply HomologicalComplex.HomologySequence.quasiIso_τ₂ (total.mapShortComplex ψ (up ℤ))
      · apply HomologicalComplex.shortExact_of_degreewise_shortExact
        intro i
        apply ShortComplex.Splitting.shortExact
        apply total.shortComplexSplitting
        refine (GradedObject.shortComplexSplittingEquiv _).symm ?_
        rintro ⟨a, b⟩
        exact (CochainComplex.shortComplexStupidFiltrationGESplitting K x _ rfl a).map
          (HomologicalComplex.eval _ _ b)
      · apply HomologicalComplex.shortExact_of_degreewise_shortExact
        intro i
        apply ShortComplex.Splitting.shortExact
        apply total.shortComplexSplitting
        refine (GradedObject.shortComplexSplittingEquiv _).symm ?_
        rintro ⟨a, b⟩
        exact (CochainComplex.shortComplexStupidFiltrationGESplitting L x _ rfl a).map
          (HomologicalComplex.eval _ _ b)
      · exact hk
      · have : QuasiIso (φ.f x) := by
          by_cases hx : x₀ ≤ x
          · exact hφ x hx (by omega)
          · simp only [not_le] at hx
            rw [quasiIso_iff_acyclic]
            all_goals
              apply HomologicalComplex.acyclic_of_isZero
              exact CochainComplex.isZero_of_isStrictlyGE _ x₀ _ hx
        dsimp [ψ]
        refine (quasiIso_iff_of_arrow_mk_iso _ _ ?_).2 (inferInstance : QuasiIso ((φ.f x)⟦-x⟧'))
        exact Arrow.isoMk (singleColumnObjTotal _ _ _ (by simp))
          (singleColumnObjTotal _ _ _ (by simp))

set_option backward.defeqAttrib.useBackward true in
lemma total.isIso_ιStupidTrunc_map_f
    (K : HomologicalComplex₂ C (up ℤ) (up ℤ)) [K.HasTotal (up ℤ)] (y₀ x n : ℤ) (hn : x + y₀ ≤ n)
    [∀ x, CochainComplex.IsStrictlyLE (K.X x) y₀] :
    IsIso ((total.map (HomologicalComplex.ιStupidTrunc K (embeddingUpIntGE x)) (up ℤ)).f n) := by
  apply GradedObject.isIso_mapMap_apply
  rintro ⟨p, q⟩ (hpq : p + q = n)
  dsimp
  by_cases hp : x ≤ p
  · obtain ⟨j, hj⟩ : ∃ j, (embeddingUpIntGE x).f j = p := by
      obtain ⟨k, rfl⟩ := Int.le.dest hp
      exact ⟨k, rfl⟩
    have := HomologicalComplex.isIso_ιStupidTrunc_f K (embeddingUpIntGE x) hj
    change IsIso ((HomologicalComplex.eval _ _ q).map _)
    infer_instance
  · simp only [not_le] at hp
    refine ⟨0, ?_, ?_⟩
    · apply IsZero.eq_of_src
      apply (HomologicalComplex.eval _ _ q).map_isZero
      apply HomologicalComplex.isZero_stupidTrunc_X
      intro i hi
      dsimp at hi
      omega
    · apply IsZero.eq_of_src
      exact CochainComplex.isZero_of_isStrictlyLE _ y₀ _ (by lia)

lemma total.quasiIsoAt_ιStupidTrunc_map
    (K : HomologicalComplex₂ C (up ℤ) (up ℤ)) [K.HasTotal (up ℤ)] (y₀ x n : ℤ) (hn : x + y₀ < n)
    [∀ x, CochainComplex.IsStrictlyLE (K.X x) y₀] :
    QuasiIsoAt (total.map (HomologicalComplex.ιStupidTrunc K (embeddingUpIntGE x)) (up ℤ)) n := by
  rw [quasiIsoAt_iff' _ (n - 1) n (n + 1) (by simp) (by simp)]
  have : IsIso ((HomologicalComplex.shortComplexFunctor' C (up ℤ) (n - 1) n (n + 1)).map
      (map (HomologicalComplex.ιStupidTrunc K (embeddingUpIntGE x)) (up ℤ))) := by
    rw [ShortComplex.isIso_iff]
    refine ⟨?_, ?_, ?_⟩
    all_goals exact total.isIso_ιStupidTrunc_map_f K y₀ x _ (by omega)
  apply ShortComplex.quasiIso_of_isIso

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma total.quasiIso_map_of_isStrictlyGE_of_isStrictlyLE
    {K L : HomologicalComplex₂ C (up ℤ) (up ℤ)}
    (φ : K ⟶ L) [K.HasTotal (up ℤ)] [L.HasTotal (up ℤ)] (x₀ y₀ : ℤ)
    [CochainComplex.IsStrictlyLE K x₀] [CochainComplex.IsStrictlyLE L x₀]
    [∀ x, CochainComplex.IsStrictlyLE (K.X x) y₀]
    [∀ x, CochainComplex.IsStrictlyLE (L.X x) y₀]
    (hφ : ∀ (i : ℤ), QuasiIso (φ.f i)) :
    QuasiIso (total.map φ (up ℤ)) := by
  have hφ' : ∀ x, QuasiIso (total.map ((rowFiltrationGEMap φ).app ⟨x⟩) (up ℤ)) := fun x =>
    total.quasiIso_map_of_finitely_many_columns ((rowFiltrationGEMap φ).app ⟨x⟩) x x₀ (by
      intro i hi₁ hi₂
      obtain ⟨j, hj⟩ : ∃ j, (embeddingUpIntGE x).f j = i := by
        obtain ⟨k, rfl⟩ := Int.le.dest hi₁
        exact ⟨k, rfl⟩
      have := fun (K : HomologicalComplex₂ C (up ℤ) (up ℤ)) =>
        HomologicalComplex.isIso_ιStupidTrunc_f K (embeddingUpIntGE x) hj
      apply (quasiIso_iff_of_arrow_mk_iso _ _ _).2 (hφ i)
      exact Arrow.isoMk (asIso ((HomologicalComplex.ιStupidTrunc K (embeddingUpIntGE x)).f i))
        (asIso ((HomologicalComplex.ιStupidTrunc L (embeddingUpIntGE x)).f i)))
  rw [quasiIso_iff]
  intro n
  let x := n - y₀ - 1
  have := total.quasiIsoAt_ιStupidTrunc_map K y₀ x n (by omega)
  have := total.quasiIsoAt_ιStupidTrunc_map L y₀ x n (by omega)
  rw [← quasiIsoAt_iff_comp_left
    (total.map (HomologicalComplex.ιStupidTrunc K (embeddingUpIntGE x)) (up ℤ)),
    ← map_comp, ← HomologicalComplex.ιStupidTrunc_naturality, map_comp,
    quasiIsoAt_iff_comp_right]
  dsimp at hφ'
  infer_instance

end HomologicalComplex₂
end
end

/-! ### WeilConjectures.FromJoel.Algebra.Homology.BicomplexRows -/
section
section

open CategoryTheory Limits ComplexShape Category

namespace HomologicalComplex₂

section

variable (C : Type*) [Category C] [HasZeroMorphisms C] [HasZeroObject C]
  {ι₁ ι₂ : Type*} [DecidableEq ι₂] (c₁ : ComplexShape ι₁) (c₂ : ComplexShape ι₂)

noncomputable abbrev singleRow (i₂ : ι₂) :
    HomologicalComplex C c₁ ⥤ HomologicalComplex₂ C c₁ c₂ :=
  (HomologicalComplex.single C c₂ i₂).mapHomologicalComplex c₁

variable {C c₁}

lemma isZero_singleRow_X_X (K : HomologicalComplex C c₁)
    (i₁ : ι₁) (i₂ i₂' : ι₂) (h : i₂' ≠ i₂) :
    IsZero ((((singleRow C c₁ c₂ i₂).obj K).X i₁).X i₂') :=
  HomologicalComplex.isZero_single_obj_X _ _ _ _ h

noncomputable def singleRowXXIso (K : HomologicalComplex C c₁) (i₁ : ι₁) (i₂ : ι₂) :
    (((singleRow C c₁ c₂ i₂).obj K).X i₁).X i₂ ≅ K.X i₁ :=
  HomologicalComplex.singleObjXSelf _ _ _

@[reassoc]
lemma singleRow_obj_d_f (K : HomologicalComplex C c₁) (i₁ i₁' : ι₁) (i₂ : ι₂) :
    (((singleRow C c₁ c₂ i₂).obj K).d i₁ i₁').f i₂ =
      (singleRowXXIso c₂ K i₁ i₂).hom ≫ K.d i₁ i₁' ≫
        (singleRowXXIso c₂ K i₁' i₂).inv := by
    apply HomologicalComplex.single_map_f_self

end

section

variable (C : Type*) [Category C] [Preadditive C] [HasZeroObject C]
  {ι₁ ι₂ ι : Type*} [DecidableEq ι₂] [DecidableEq ι] (c₁ : ComplexShape ι₁) (c₂ : ComplexShape ι₂)
  (K : HomologicalComplex C c₁) (i₂ : ι₂) (c : ComplexShape ι)
  [TotalComplexShape c₁ c₂ c]
  [((singleRow C c₁ c₂ i₂).obj K).HasTotal c]

set_option backward.isDefEq.respectTransparency false in
@[simp]
lemma singleRow_d₁ (x x' : ι₁) (hx : c₁.Rel x x') (n : ι)
    (hn : π c₁ c₂ c (x', i₂) = n) :
    ((singleRow C c₁ c₂ i₂).obj K).d₁ c x i₂ n =
      ε₁ c₁ c₂ c (x, i₂) • (singleRowXXIso c₂ K x i₂).hom ≫ K.d x x' ≫
        (singleRowXXIso c₂ K x' i₂).inv ≫
        ((singleRow C c₁ c₂ i₂).obj K).ιTotal c x' i₂ n hn := by
  simp [d₁_eq _ _ hx _ _ hn, ← singleRow_obj_d_f_assoc]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
@[simp]
lemma singleRow_d₂ (x : ι₁) (y : ι₂) (n : ι) :
    ((singleRow C c₁ c₂ i₂).obj K).d₂ c x y n = 0 := by
  by_cases hy : c₂.Rel y (c₂.next y)
  · by_cases hx' : π c₁ c₂ c (x, c₂.next y) = n
    · rw [d₂_eq _ _ _ hy _ hx']
      simp
    · rw [d₂_eq_zero' _ _ _ hy _ hx']
  · rw [d₂_eq_zero _ _ _ _ _ hy]

end

variable {C : Type*} [Category C] [Preadditive C] [HasZeroObject C]

@[simp]
noncomputable def cofanSingleRowObjTotal (K : CochainComplex C ℤ) (x y n : ℤ) (h : x + y = n) :
  GradedObject.CofanMapObjFun (((singleRow C (up ℤ) (up ℤ) y).obj K).toGradedObject)
    (π (up ℤ) (up ℤ) (up ℤ)) n :=
  cofanOfIsZeroButOne  _ ⟨⟨x, y⟩, h⟩ (by
    rintro ⟨⟨x', y'⟩, hxy⟩ h'
    apply isZero_singleRow_X_X
    simp at hxy h'
    omega)

noncomputable def isColimitCofanSingleRowObjTotal
    (K : CochainComplex C ℤ) (x y n : ℤ) (h : x + y = n) :
    IsColimit (cofanSingleRowObjTotal K x y n h) := by
  apply isColimitCofanOfIsZeroButOne

instance (K : CochainComplex C ℤ) (y : ℤ) :
    ((singleRow C (up ℤ) (up ℤ) y).obj K).HasTotal (up ℤ) := fun n =>
  ⟨_, isColimitCofanSingleRowObjTotal K (n - y) y n (by omega)⟩

noncomputable def singleRowObjTotalXIso
    (K : CochainComplex C ℤ) (x y n : ℤ) (h : x + y = n) :
    (((singleRow C (up ℤ) (up ℤ) y).obj K).total (up ℤ)).X n ≅ K.X x :=
  ((cofanSingleRowObjTotal K x y n h).iso
    (isColimitCofanSingleRowObjTotal K x y n h)).symm ≪≫ singleRowXXIso (up ℤ) K x y

lemma singleRowObjTotalXIso_inv
    (K : CochainComplex C ℤ) (x y n : ℤ) (h : x + y = n) :
    (singleRowObjTotalXIso K x y n h).inv =
      (singleRowXXIso (up ℤ) K x y).inv ≫
        ((singleRow C (up ℤ) (up ℤ) y).obj K).ιTotal (up ℤ) x y n h := by
  rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
noncomputable def singleRowObjTotal (L : CochainComplex C ℤ) (y y' : ℤ) (h : y + y' = 0) :
    ((singleRow C (up ℤ) (up ℤ) y).obj L).total (up ℤ) ≅ L⟦y'⟧ :=
  Iso.symm (HomologicalComplex.Hom.isoOfComponents
    (fun n => (Int.negOnePow (n • y) • singleRowObjTotalXIso L _ _ _ (by dsimp; omega)).symm) (by
      intro x x' h'
      dsimp at h' ⊢
      simp only [Int.units_inv_eq_self, singleRowObjTotalXIso_inv,
        Functor.mapHomologicalComplex_obj_X, total_d, Preadditive.comp_add, Linear.units_smul_comp,
        Category.assoc, ι_D₁, ι_D₂, singleRow_d₂, comp_zero, smul_zero, add_zero,
        Linear.comp_units_smul]
      rw [singleRow_d₁ _ _ _ _ _ _ _ (x' + y') (by dsimp; omega) _ (by dsimp; omega)]
      dsimp
      obtain rfl : y = -y' := by omega
      simp only [mul_neg, Int.negOnePow_neg, one_smul, Iso.inv_hom_id_assoc, smul_smul]
      subst h'
      congr 1
      rw [add_mul, Int.negOnePow_add, one_mul, mul_assoc, Int.units_mul_self, mul_one]))

set_option backward.defeqAttrib.useBackward true in
@[reassoc (attr := simp)]
theorem singleRowObjTotal_inv_naturality {K L : CochainComplex C ℤ} (φ : K ⟶ L)
    (y y' : ℤ) (h : y + y' = 0) :
    (singleRowObjTotal K y y' h).inv ≫ total.map ((singleRow C (up ℤ) (up ℤ) y).map φ) (up ℤ) =
      φ⟦y'⟧' ≫ (singleRowObjTotal L y y' h).inv := by
  ext n
  dsimp [singleRowObjTotal]
  rw [Int.units_inv_eq_self, Linear.units_smul_comp, Linear.comp_units_smul,
    smul_left_cancel_iff]
  rw [singleRowObjTotalXIso_inv, singleRowObjTotalXIso_inv, Category.assoc, ιTotal_map]
  simp [HomologicalComplex.single_map_f_self, HomologicalComplex.singleObjXSelf,
    HomologicalComplex.singleObjXIsoOfEq, singleRowXXIso]

@[reassoc (attr := simp)]
theorem singleRowObjTotal_hom_naturality {K L : CochainComplex C ℤ} (φ : K ⟶ L)
    (y y' : ℤ) (h : y + y' = 0) :
    total.map ((singleRow C (up ℤ) (up ℤ) y).map φ) (up ℤ) ≫
      (singleRowObjTotal L y y' h).hom =
      (singleRowObjTotal K y y' h).hom ≫ φ⟦y'⟧' := by
  rw [← cancel_epi (singleRowObjTotal K y y' h).inv,
    singleRowObjTotal_inv_naturality_assoc, Iso.inv_hom_id, comp_id, Iso.inv_hom_id_assoc]

noncomputable def singleRow₀ObjTotal (L : CochainComplex C ℤ) :
    ((singleRow C (up ℤ) (up ℤ) 0).obj L).total (up ℤ) ≅ L :=
  singleRowObjTotal L 0 0 (add_zero 0) ≪≫ (shiftFunctorZero _ _).app L

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
lemma singleRow₀ObjTotal_hom_naturality {K L : CochainComplex C ℤ} (φ : K ⟶ L) :
    total.map ((singleRow C (up ℤ) (up ℤ) 0).map φ) (up ℤ) ≫ (singleRow₀ObjTotal L).hom =
      (singleRow₀ObjTotal K).hom ≫ φ := by
  dsimp [singleRow₀ObjTotal]
  rw [singleRowObjTotal_hom_naturality_assoc, Category.assoc, NatTrans.naturality]
  rfl

end HomologicalComplex₂
end
end

/-! ### WeilConjectures.FromJoel.Algebra.Homology.CochainComplexMinus -/
section
section

open CategoryTheory Limits

namespace CochainComplex

variable (C : Type*) [Category C]

protected def minus [HasZeroMorphisms C] : ObjectProperty (CochainComplex C ℤ) :=
  fun K ↦ ∃ (n : ℤ), K.IsStrictlyLE n

instance [HasZeroMorphisms C] : (CochainComplex.minus C).IsClosedUnderIsomorphisms where
  of_iso := by
    rintro _ _ e ⟨n, _⟩
    exact ⟨n, isStrictlyLE_of_iso e n⟩

abbrev Minus [HasZeroMorphisms C] :=
  (CochainComplex.minus C).FullSubcategory

namespace Minus

section

variable [HasZeroMorphisms C]

abbrev ι : Minus C ⥤ CochainComplex C ℤ := ObjectProperty.ι _

def fullyFaithfulι : (ι C).FullyFaithful :=
  ObjectProperty.fullyFaithfulι _

def quasiIso [CategoryWithHomology C] : MorphismProperty (Minus C) :=
  (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)).inverseImage (ι C)

end

end Minus

end CochainComplex

namespace CategoryTheory

namespace Functor

variable {C D : Type*} [Category C] [Category D] (F : C ⥤ D)

section

variable [HasZeroMorphisms C] [HasZeroMorphisms D] [F.PreservesZeroMorphisms]

set_option backward.defeqAttrib.useBackward true in
@[simps!]
def mapCochainComplexMinus : CochainComplex.Minus C ⥤ CochainComplex.Minus D :=
  ObjectProperty.lift _ (CochainComplex.Minus.ι C ⋙ F.mapHomologicalComplex _) (fun K => by
    obtain ⟨i, hi⟩ := K.2
    refine ⟨i, ?_⟩
    dsimp [CochainComplex.Minus.ι]
    infer_instance)

@[simps!]
def mapCochainComplexMinusCompι :
    F.mapCochainComplexMinus ⋙ CochainComplex.Minus.ι D ≅
      CochainComplex.Minus.ι C ⋙ F.mapHomologicalComplex _ := Iso.refl _

end

end Functor

end CategoryTheory
end
end

/-! ### WeilConjectures.FromJoel.Algebra.Homology.LeftResolution.CochainComplexMinus -/
section
section

namespace CategoryTheory

open Category Limits CochainComplex

namespace Abelian

namespace LeftResolution

variable {A C : Type*} [Category C] [Category A] {ι : C ⥤ A}
  [ι.Full] [ι.Faithful] [Preadditive C] [HasZeroObject C]
  [Abelian A] (Λ : LeftResolution ι)

variable [Λ.F.PreservesZeroMorphisms]

set_option backward.isDefEq.respectTransparency false in
instance : Λ.chainComplexFunctor.PreservesZeroMorphisms where
  map_zero _ _ := by
    simp [chainComplexFunctor]

set_option backward.isDefEq.respectTransparency false in
instance : Λ.cochainComplexFunctor.PreservesZeroMorphisms where
  map_zero _ _ := by
    simp [cochainComplexFunctor]

noncomputable def bicomplexFunctor :
    CochainComplex A ℤ ⥤ HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ) :=
      Λ.cochainComplexFunctor.mapHomologicalComplex (ComplexShape.up ℤ)

set_option backward.defeqAttrib.useBackward true in
instance (K : CochainComplex A ℤ) (i : ℤ) :
    CochainComplex.IsStrictlyLE ((Λ.bicomplexFunctor.obj K).X i) 0 := by
  dsimp [bicomplexFunctor]
  infer_instance

set_option backward.defeqAttrib.useBackward true in
instance (K : CochainComplex A ℤ) (i : ℤ) :
    IsStrictlyLE (((bicomplexFunctor Λ ⋙
      Functor.mapHomologicalComplex₂ ι (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj K).X i) 0 := by
  dsimp [Functor.mapHomologicalComplex₂]
  infer_instance

instance (K : CochainComplex A ℤ) (i : ℤ) [K.IsStrictlyLE i] :
    CochainComplex.IsStrictlyLE (Λ.bicomplexFunctor.obj K) i := by
  dsimp [bicomplexFunctor]
  infer_instance

instance (K : CochainComplex A ℤ) (i : ℤ) [K.IsStrictlyLE i] :
    CochainComplex.IsStrictlyLE ((ι.mapHomologicalComplex₂ _ _).obj
      (Λ.bicomplexFunctor.obj K)) i := by
  dsimp [bicomplexFunctor, Functor.mapHomologicalComplex₂]
  infer_instance

set_option backward.defeqAttrib.useBackward true in
instance (K : CochainComplex A ℤ) (i : ℤ) [K.IsStrictlyLE i] :
    IsStrictlyLE ((bicomplexFunctor Λ ⋙
      Functor.mapHomologicalComplex₂ ι (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj K) i := by
  dsimp
  infer_instance

set_option backward.defeqAttrib.useBackward true in
instance (K : CochainComplex A ℤ) (i : ℤ) :
    CochainComplex.IsStrictlyLE (((ι.mapHomologicalComplex₂ _ _).obj
      (Λ.bicomplexFunctor.obj K)).X i) 0 := by
  dsimp [bicomplexFunctor, Functor.mapHomologicalComplex₂]
  infer_instance

variable [HasFiniteCoproducts C]

instance (K : CochainComplex.Minus A) :
    (Λ.bicomplexFunctor.obj K.obj).HasTotal (ComplexShape.up ℤ) := by
  obtain ⟨i, hi⟩ := K.2
  exact HomologicalComplex₂.hasTotal_of_isStrictlyLE _ i 0

instance (K : CochainComplex.Minus A) :
    ((ι.mapHomologicalComplex₂ _ _).obj (Λ.bicomplexFunctor.obj K.obj)).HasTotal
      (ComplexShape.up ℤ) := by
  obtain ⟨i, hi⟩ := K.2
  exact HomologicalComplex₂.hasTotal_of_isStrictlyLE _ i 0

set_option backward.defeqAttrib.useBackward true in
instance (K : CochainComplex.Minus A) :
    ((Λ.bicomplexFunctor ⋙ ι.mapHomologicalComplex₂ _ _).obj K.obj).HasTotal
      (ComplexShape.up ℤ) := by
  dsimp
  infer_instance

set_option backward.defeqAttrib.useBackward true in
instance (K : CochainComplex C ℤ) (i : ℤ) :
    IsStrictlyLE (((HomologicalComplex₂.singleRow C
      (ComplexShape.up ℤ) (ComplexShape.up ℤ) 0).obj K).X i) 0 := by
  dsimp [HomologicalComplex₂.singleRow]
  infer_instance

instance (K : CochainComplex C ℤ) (i : ℤ) [K.IsStrictlyLE i] :
    IsStrictlyLE ((HomologicalComplex₂.singleRow C (ComplexShape.up ℤ)
      (ComplexShape.up ℤ) 0).obj K) i := by
  dsimp [HomologicalComplex₂.singleRow]
  infer_instance

instance (K : CochainComplex C ℤ) :
    ((HomologicalComplex₂.singleRow C (ComplexShape.up ℤ)
      (ComplexShape.up ℤ) 0).obj K).HasTotal (ComplexShape.up ℤ) := fun i =>
  hasCoproduct_of_isZero_but_one _ ⟨⟨i, 0⟩, by simp⟩ (by
    rintro ⟨⟨p, q⟩, hpq⟩ h
    apply HomologicalComplex.isZero_single_obj_X
    rintro rfl
    obtain rfl : p = i := by simpa using hpq
    exact h rfl)

set_option backward.defeqAttrib.useBackward true in
instance (K : CochainComplex A ℤ) (i : ℤ) [K.IsStrictlyLE i]
    [(Λ.bicomplexFunctor.obj K).HasTotal (ComplexShape.up ℤ)] :
    CochainComplex.IsStrictlyLE ((Λ.bicomplexFunctor.obj K).total (ComplexShape.up ℤ)) i where
  isZero n hn := by
    rw [IsZero.iff_id_eq_zero]
    ext i₁ i₂ h
    dsimp at h hn
    apply IsZero.eq_of_src
    by_cases hi₂ : 0 < i₂
    · exact CochainComplex.isZero_of_isStrictlyLE _ 0 _ hi₂
    · have : IsZero (((Λ.bicomplexFunctor).obj K).X i₁) := by
        refine CochainComplex.isZero_of_isStrictlyLE _ i _ ?_
        by_contra!
        obtain ⟨k, hk⟩ := Int.le.dest (show n ≤ i by omega)
        exact hn k (by omega)
      exact (HomologicalComplex.eval _ _ i₂).map_isZero this

noncomputable abbrev bicomplexπ :
    Λ.bicomplexFunctor ⋙ ι.mapHomologicalComplex₂ (ComplexShape.up ℤ) (ComplexShape.up ℤ) ⟶
      HomologicalComplex₂.singleRow A (ComplexShape.up ℤ) (ComplexShape.up ℤ) 0 :=
  NatTrans.mapHomologicalComplex Λ.cochainComplexNatTransπ (ComplexShape.up ℤ)

section

variable (K L : CochainComplex.Minus A) (φ : K ⟶ L)

noncomputable def totalπ' :
    ((ι.mapHomologicalComplex₂ _ _).obj (Λ.bicomplexFunctor.obj K.obj)).total (ComplexShape.up ℤ) ⟶
      ((HomologicalComplex₂.singleRow A
        (ComplexShape.up ℤ) (ComplexShape.up ℤ) 0).obj K.obj).total (ComplexShape.up ℤ) :=
  HomologicalComplex₂.total.map (Λ.bicomplexπ.app K.obj) (ComplexShape.up ℤ)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
omit [HasFiniteCoproducts C] in
variable {K L} in
@[reassoc (attr := simp)]
lemma totalπ'_naturality :
    (HomologicalComplex₂.total.map
      ((ι.mapHomologicalComplex₂ (ComplexShape.up ℤ) (ComplexShape.up ℤ)).map
        (Λ.bicomplexFunctor.map φ.hom)) (ComplexShape.up ℤ)) ≫ Λ.totalπ' L =
      Λ.totalπ' K ≫ HomologicalComplex₂.total.map
        ((HomologicalComplex₂.singleRow A (ComplexShape.up ℤ)
          (ComplexShape.up ℤ) 0).map φ.hom) (ComplexShape.up ℤ) := by
  dsimp [totalπ']
  simp only [← HomologicalComplex₂.total.map_comp]
  congr 1
  ext x y
  by_cases hy : y = 0
  · subst hy
    have eq := Λ.π.naturality (φ.hom.f x)
    dsimp at eq
    dsimp [cochainComplexπ, bicomplexFunctor, cochainComplexFunctor]
    simp only [HomologicalComplex.mkHomToSingle_f, Functor.mapHomologicalComplex_obj_X, assoc,
      HomologicalComplex.single_map_f_self, Iso.inv_hom_id_assoc, ← reassoc_of% eq,
      ← ι.map_comp_assoc]
    simp only [← assoc]
    congr 3
    rw [HomologicalComplex.extendMap_f (i := 0) (h := by rfl)]
    dsimp [cochainComplexXZeroIso, chainComplexFunctor]
    simp
  · apply IsZero.eq_of_tgt
    apply HomologicalComplex₂.isZero_singleRow_X_X
    exact hy

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
instance : QuasiIso (Λ.totalπ' K) := by
  obtain ⟨i, hi⟩ := K.2
  apply HomologicalComplex₂.total.quasiIso_map_of_isStrictlyGE_of_isStrictlyLE _ i 0
  dsimp [bicomplexπ]
  infer_instance

variable [ι.Additive]

noncomputable instance : ι.PreservesTotalComplex ((bicomplexFunctor Λ).obj K.obj)
    (ComplexShape.up ℤ) := by
  apply Nonempty.some
  have ⟨i, hi⟩ := K.2
  exact ⟨HomologicalComplex₂.preservesTotal_of_isStrictlyLE _ i 0 ι⟩

noncomputable def totalπ :
    (ι.mapHomologicalComplex _).obj ((Λ.bicomplexFunctor.obj K.obj).total
      (ComplexShape.up ℤ)) ⟶ K.obj :=
  (HomologicalComplex₂.mapTotalIso _ _ _).inv ≫ Λ.totalπ' K ≫
    (HomologicalComplex₂.singleRow₀ObjTotal K.obj).hom

instance : QuasiIso (Λ.totalπ K) := by
  dsimp only [totalπ]
  infer_instance

noncomputable def minusResolutionFunctor : CochainComplex.Minus A ⥤ CochainComplex.Minus C where
  obj K := ⟨((Λ.bicomplexFunctor.obj K.obj).total (ComplexShape.up ℤ)), by
    obtain ⟨i, hi⟩ := K.2
    exact ⟨i, inferInstance⟩⟩
  map {K L} φ := ObjectProperty.homMk
    (HomologicalComplex₂.total.map (Λ.bicomplexFunctor.map φ.hom) (ComplexShape.up ℤ))
  map_id K := by
    erw [Λ.bicomplexFunctor.map_id, HomologicalComplex₂.total.map_id]
    rfl
  map_comp φ ψ := by
    erw [Λ.bicomplexFunctor.map_comp, HomologicalComplex₂.total.map_comp]
    rfl

noncomputable def minusResolutionNatTrans :
    Λ.minusResolutionFunctor ⋙ ι.mapCochainComplexMinus ⟶ 𝟭 _ where
  app _ := ObjectProperty.homMk (Λ.totalπ _)
  naturality {K L} f := by
    ext : 1
    dsimp [minusResolutionFunctor, totalπ]
    erw [HomologicalComplex₂.mapTotalIso_inv_naturality_assoc]
    rw [totalπ'_naturality_assoc]
    erw [assoc ((HomologicalComplex₂.mapTotalIso ι _ (ComplexShape.up ℤ)).inv), assoc]
    rw [HomologicalComplex₂.singleRow₀ObjTotal_hom_naturality]

lemma quasiIso_minusResolutionNatTrans_app (K : CochainComplex.Minus A) :
    Minus.quasiIso _ (Λ.minusResolutionNatTrans.app K) :=
  inferInstanceAs (QuasiIso (Λ.totalπ K))

instance (K : CochainComplex.Minus A) :
    QuasiIso (Λ.minusResolutionNatTrans.app K).hom :=
  Λ.quasiIso_minusResolutionNatTrans_app K

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
instance (K : Minus A) :
    QuasiIso ((Functor.whiskerRight Λ.minusResolutionNatTrans (Minus.ι A)).app K) := by
  dsimp; infer_instance

end

end LeftResolution

end Abelian

end CategoryTheory
end
end

/-! ### WeilConjectures.FromJoel.Algebra.Homology.Embedding.TruncGE -/
section
section

open CategoryTheory Limits ZeroObject Category

variable {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
  {C : Type*} [Category* C] [HasZeroMorphisms C]

namespace HomologicalComplex

variable (K : HomologicalComplex C c')
  (e : c.Embedding c') [e.IsTruncGE]
  [∀ i', K.HasHomology i'] [HasZeroObject C]

set_option backward.isDefEq.respectTransparency false in
lemma isIso_πTruncGE_f (i : ι) (hi : ¬ e.BoundaryGE i) :
    IsIso ((K.πTruncGE e).f (e.f i)) := by
  dsimp [πTruncGE]
  rw [e.isIso_liftExtend_f_iff _ _ rfl,
    restrictionToTruncGE'_f_eq_iso_hom_iso_inv _ _ rfl hi]
  infer_instance

end HomologicalComplex
end
end

/-! ### WeilConjectures.FromJoel.Algebra.Homology.Embedding.TruncLE -/
section
section

open CategoryTheory Limits ZeroObject Category

variable {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
  {C : Type*} [Category* C] [HasZeroMorphisms C]

namespace HomologicalComplex

variable (K : HomologicalComplex C c')
  (e : c.Embedding c') [e.IsTruncLE]
  [∀ i', K.HasHomology i'] [HasZeroObject C]

lemma isIso_ιTruncLE_f (i : ι) (hi : ¬ e.BoundaryLE i) :
    IsIso ((K.ιTruncLE e).f (e.f i)) := by
  rw [← isIso_op_iff]
  exact K.op.isIso_πTruncGE_f e.op i hi

end HomologicalComplex
end
end

/-! ### WeilConjectures.FromJoel.Algebra.Homology.Embedding.CochainComplex -/
section
section

open CategoryTheory Category Limits ComplexShape ZeroObject

namespace CochainComplex

variable {C : Type*} [Category* C]

open HomologicalComplex

variable [HasZeroMorphisms C] (K : CochainComplex C ℤ)
  [HasZeroObject C] [∀ i, K.HasHomology i]

set_option backward.defeqAttrib.useBackward true in
lemma isIso_ιTruncLE_f (n m : ℤ) (h : m < n) : IsIso ((K.ιTruncLE n).f m) := by
  obtain ⟨a, rfl⟩ : ∃ a, (embeddingUpIntLE n).f a = m := by
    obtain ⟨a, ha⟩ := Int.le.dest h.le
    exact ⟨a, by dsimp; omega⟩
  apply HomologicalComplex.isIso_ιTruncLE_f
  simp only [ComplexShape.boundaryLE_embeddingUpIntLE_iff]
  rintro rfl
  simp at h

set_option backward.defeqAttrib.useBackward true in
lemma isIso_πTruncGE_f (n m : ℤ) (h : n < m) : IsIso ((K.πTruncGE n).f m) := by
  obtain ⟨a, rfl⟩ : ∃ a, (embeddingUpIntGE n).f a = m := by
    obtain ⟨a, ha⟩ := Int.le.dest h.le
    exact ⟨a, by dsimp; omega⟩
  apply HomologicalComplex.isIso_πTruncGE_f
  simp only [ComplexShape.boundaryGE_embeddingUpIntGE_iff]
  rintro rfl
  simp at h

end CochainComplex
end
end

/-! ### WeilConjectures.FromJoel.CategoryTheory.Limits.Constructions.EventuallyConstant -/
section
section

namespace CategoryTheory

open Category Limits

variable {J C : Type*} [Category* J] [Category* C] (F : J ⥤ C)

namespace IsCofiltered

end IsCofiltered

namespace IsFiltered

end IsFiltered

namespace Limits

open CategoryTheory.IsFiltered

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
noncomputable def isColimitOfIsEventuallyConstant {F : J ⥤ C} [IsFiltered J] (c : Cocone F)
    (i : J) (hi : ∀ ⦃j : J⦄ (_ : i ⟶ j), IsIso (c.ι.app j)) :
    IsColimit c := by
  have := hi (𝟙 i)
  have hF : F.IsEventuallyConstantFrom i := fun j f ↦ by
    have := hi f
    exact IsIso.of_isIso_fac_right (c.w f)
  exact IsColimit.ofIsoColimit hF.isColimitCocone
    (Cocone.ext (asIso (c.ι.app i)) (fun j ↦ by
      dsimp
      have hα := hF.cocone.w (leftToMax i j)
      have hβ := hF.cocone.w (rightToMax i j)
      dsimp at hα hβ
      have : hF.coconeιApp (IsFiltered.max i j) ≫ F.map (leftToMax i j) = 𝟙 _ := by
        rw [hF.coconeιApp_eq (IsFiltered.max i j) _ (𝟙 _) (leftToMax i j)]
        simp
      rw [← c.w (rightToMax i j), ← hβ, assoc, ← c.w (leftToMax i j), reassoc_of% this]))

end Limits

end CategoryTheory
end
end

/-! ### WeilConjectures.FromJoel.Algebra.Homology.Embedding.CochainComplexTrunc -/
section
section

open CategoryTheory Category Limits Functor

namespace CochainComplex

variable {C : Type*} [Category C] [Abelian C]
  (K L : CochainComplex C ℤ)

instance (n : ℤ) : Mono (K.ιTruncLE n) := by
  dsimp only [ιTruncLE]
  infer_instance

namespace truncLELEIsoOfLE

lemma isIso (n m : ℤ) (h : n ≤ m := by omega) :
    IsIso ((K.truncLE n).ιTruncLE m) := by
  rw [isIso_ιTruncLE_iff]
  exact isStrictlyLE_of_le _ _ _ h

end truncLELEIsoOfLE

@[simps! hom]
noncomputable def truncLELEIsoOfLE (n m : ℤ) (h : n ≤ m := by omega) :
    (K.truncLE n).truncLE m ≅ K.truncLE n :=
  have := truncLELEIsoOfLE.isIso K n m h
  asIso ((K.truncLE n).ιTruncLE m)

noncomputable def truncLEMapOfLE (n m : ℤ) (h : n ≤ m := by omega) :
    K.truncLE n ⟶ K.truncLE m :=
  (K.truncLELEIsoOfLE n m h).inv ≫
    HomologicalComplex.truncLEMap
      (K.ιTruncLE n) (ComplexShape.embeddingUpIntLE m)

@[reassoc (attr := simp)]
lemma truncLEMapOfLE_ι (n m : ℤ) (h : n ≤ m) :
    K.truncLEMapOfLE n m h ≫ K.ιTruncLE m = K.ιTruncLE n := by
  dsimp only [truncLEMapOfLE]
  rw [← cancel_epi (K.truncLELEIsoOfLE n m h).hom, assoc,
    ιTruncLE_naturality, Iso.hom_inv_id_assoc]
  simp only [truncLELEIsoOfLE_hom]

variable {K L} in
@[reassoc (attr := simp)]
lemma truncLEMapOfLE_naturality (f : K ⟶ L) (n m : ℤ) (h : n ≤ m) :
    truncLEMap f n ≫ L.truncLEMapOfLE n m h =
      K.truncLEMapOfLE n m h ≫ truncLEMap f m := by
  simp [← cancel_mono (L.ιTruncLE _)]

@[simps]
noncomputable def filtrationLE : ℤ ⥤ CochainComplex C ℤ where
  obj n := K.truncLE n
  map f := K.truncLEMapOfLE _ _ (leOfHom f)
  map_id _ := by simp [← cancel_mono (K.ιTruncLE _)]
  map_comp _ _ := by simp [← cancel_mono (K.ιTruncLE _), assoc]

set_option backward.defeqAttrib.useBackward true in
noncomputable def filtrationLEMinus : ℤ ⥤ CochainComplex.Minus C :=
  ObjectProperty.lift _ K.filtrationLE
    (fun n ↦ ⟨n, by dsimp; infer_instance⟩)

@[simp]
lemma ι_obj_filtrationLEMinus_obj (n : ℤ) :
    (Minus.ι _).obj (K.filtrationLEMinus.obj n) = K.truncLE n := rfl

@[simp]
lemma ι_map_filtrationLEMinus_map {n m : ℤ} (h : n ⟶ m) :
    (Minus.ι _).map (K.filtrationLEMinus.map h) =
      K.filtrationLE.map h := rfl

@[simps!]
noncomputable def filtrationLEMinusCompιIso :
    K.filtrationLEMinus ⋙ Minus.ι _ ≅ K.filtrationLE := Iso.refl _

set_option backward.defeqAttrib.useBackward true in
@[simps]
noncomputable def filtrationLECocone :
    Cocone K.filtrationLE where
  pt := K
  ι := { app := K.ιTruncLE }

noncomputable def isColimitFiltrationLECocone :
    IsColimit K.filtrationLECocone :=
  HomologicalComplex.isColimitOfEval _ _ (fun n ↦
    isColimitOfIsEventuallyConstant _ (n + 1) (by
      intro m h
      replace h := leOfHom h
      exact isIso_ιTruncLE_f _ _ _ (by omega)))

set_option backward.defeqAttrib.useBackward true in
variable (C) in
@[simps]
noncomputable def filtrationLEFunctor :
    CochainComplex C ℤ ⥤ ℤ ⥤ CochainComplex C ℤ where
  obj K := K.filtrationLE
  map {K L} f := { app n := truncLEMap f n }

variable {K L} in
noncomputable def mapFiltrationLEMinus (f : K ⟶ L) :
    K.filtrationLEMinus ⟶ L.filtrationLEMinus :=
  ((Minus.fullyFaithfulι C).whiskeringRight ℤ).preimage ((filtrationLEFunctor C).map f)

variable {K L} in
@[simp]
lemma mapFiltrationLEMinus_app_hom (f : K ⟶ L) (n : ℤ) :
    ((mapFiltrationLEMinus f).app n).hom = truncLEMap f n := rfl

variable (C)

@[simps]
noncomputable def filtrationLEMinusFunctor :
    CochainComplex C ℤ ⥤ ℤ ⥤ Minus C where
  obj K := K.filtrationLEMinus
  map {K L} f := mapFiltrationLEMinus f

@[simps!]
noncomputable def filtrationLEMinusFunctorCompWhiskeringRightObjιIso :
  filtrationLEMinusFunctor C ⋙ (whiskeringRight _ _ _).obj (Minus.ι C) ≅
    filtrationLEFunctor C := Iso.refl _

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
noncomputable def filtrationLEFunctorCompColimIso [HasColimitsOfShape ℤ C] :
    filtrationLEFunctor C ⋙ colim ≅ 𝟭 (CochainComplex C ℤ) :=
  NatIso.ofComponents
    (fun K ↦ IsColimit.coconePointUniqueUpToIso (colimit.isColimit _)
      K.isColimitFiltrationLECocone) (fun f ↦ colimit.hom_ext (by simp))

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
lemma ι_filtrationLEFunctorCompColimIso_hom_app (n : ℤ) [HasColimitsOfShape ℤ C] :
    colimit.ι K.filtrationLE n ≫ (filtrationLEFunctorCompColimIso C).hom.app K =
      K.ιTruncLE n := by
  simp [filtrationLEFunctorCompColimIso]

end CochainComplex
end
end

/-! ### WeilConjectures.FromJoel.Algebra.Homology.ObjectProperty -/
section
section

namespace CategoryTheory

open Limits

namespace ObjectProperty

variable {C : Type*} [Category C] [HasZeroMorphisms C]
  (P : ObjectProperty C)

def homologicalComplex {ι : Type*} (c : ComplexShape ι) :
    ObjectProperty (HomologicalComplex C c) :=
  fun K ↦ ∀ i, P (K.X i)

lemma monotone_homologicalComplex {ι : Type*} (c : ComplexShape ι) :
    Monotone (fun (P : ObjectProperty C) ↦ P.homologicalComplex c) :=
  fun _ _ h _ hK i ↦ h _ (hK i)

instance {ι : Type*} (c : ComplexShape ι) [P.IsClosedUnderIsomorphisms] :
    (P.homologicalComplex c).IsClosedUnderIsomorphisms where
  of_iso e h n := P.prop_of_iso ((HomologicalComplex.eval C c n).mapIso e) (h n)

abbrev cochainComplex : ObjectProperty (CochainComplex C ℤ) :=
    P.homologicalComplex (.up ℤ)

def cochainComplexMinus : ObjectProperty (CochainComplex C ℤ) :=
    P.cochainComplex ⊓ CochainComplex.minus C

lemma monotone_cochainComplexMinus : Monotone (cochainComplexMinus (C := C)) :=
  fun _ _ h ↦ by
    dsimp only [cochainComplexMinus]
    simp only [le_inf_iff, inf_le_right, and_true]
    exact inf_le_left.trans (monotone_homologicalComplex _ h)

instance [P.IsClosedUnderIsomorphisms] :
    P.cochainComplexMinus.IsClosedUnderIsomorphisms := by
  dsimp [cochainComplexMinus]
  infer_instance

end ObjectProperty

end CategoryTheory
end
end

/-! ### WeilConjectures.FromJoel.Algebra.Homology.LeftResolution.CochainComplex -/
section
section

open CategoryTheory Limits Functor

namespace CochainComplex

variable {A : Type*} [Category A] [Abelian A]
  [HasColimitsOfShape ℤ A]
  (L : Minus A ⥤ CochainComplex A ℤ)

noncomputable def leftResolution : CochainComplex A ℤ ⥤ CochainComplex A ℤ :=
  filtrationLEMinusFunctor A ⋙ (whiskeringRight _ _ _).obj L ⋙ colim

noncomputable def objectPropertyColimitOfShapeLeftResolutionObj
    (P : ObjectProperty (CochainComplex A ℤ)) (hP : L.essImage ≤ P)
    (K : CochainComplex A ℤ) :
    P.ColimitOfShape ℤ ((leftResolution L).obj K) where
  toColimitPresentation := .colimit _
  prop_diag_obj _ := hP _ (L.obj_mem_essImage _)

variable {L} (α : L ⟶ Minus.ι _)

noncomputable def leftResolutionπ :
    leftResolution L ⟶ 𝟭 _ :=
  whiskerLeft _ (whiskerRight ((whiskeringRight _ _ _).map α) _) ≫
    (Functor.associator _ _ _).inv ≫
    whiskerRight (filtrationLEMinusFunctorCompWhiskeringRightObjιIso A).hom _ ≫
    (filtrationLEFunctorCompColimIso A).hom

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
instance quasiIso_leftResolutionπ_app [HasExactColimitsOfShape ℤ A]
    [∀ K, QuasiIso (α.app K)] (K : CochainComplex A ℤ) :
    QuasiIso ((leftResolutionπ α).app K) := by
  let φ := colimMap (((whiskeringRight _ _ _).map α).app K.filtrationLEMinus)
  have : QuasiIso φ := (HomologicalComplex.quasiIso A (.up ℤ)).colimMap _ (fun n ↦ by
    dsimp
    simp only [HomologicalComplex.mem_quasiIso_iff]
    infer_instance)
  dsimp only [leftResolutionπ]
  change QuasiIso (φ ≫ _)
  infer_instance

end CochainComplex

namespace CategoryTheory

open CochainComplex

namespace Abelian

namespace LeftResolution

variable {A C : Type*} [Category C] [Category A]
  [Preadditive C] [HasZeroObject C] [Abelian A] {ι : C ⥤ A}
  [ι.Full] [ι.Faithful] [ι.Additive]
  (Λ : LeftResolution ι) [Λ.F.PreservesZeroMorphisms]
  [HasFiniteCoproducts C] [HasColimitsOfShape ℤ A]

noncomputable def resolutionFunctor : CochainComplex A ℤ ⥤ CochainComplex A ℤ :=
  CochainComplex.leftResolution (Λ.minusResolutionFunctor ⋙
    ι.mapCochainComplexMinus ⋙ Minus.ι A)

noncomputable def resolutionNatTrans : Λ.resolutionFunctor ⟶ 𝟭 _ :=
  CochainComplex.leftResolutionπ
    (whiskerRight Λ.minusResolutionNatTrans (Minus.ι A))

set_option backward.isDefEq.respectTransparency false in
instance quasiIso_resolutionNatTrans_app
    [HasExactColimitsOfShape ℤ A] (K : CochainComplex A ℤ) :
    QuasiIso (Λ.resolutionNatTrans.app K) := by
  dsimp [resolutionNatTrans]
  infer_instance

noncomputable def colimitOfShapeResolutionFunctorObj (K : CochainComplex A ℤ) :
    ι.essImage.cochainComplexMinus.ColimitOfShape ℤ (Λ.resolutionFunctor.obj K) :=
  objectPropertyColimitOfShapeLeftResolutionObj _ _ (by
    rintro M ⟨X, ⟨e⟩⟩
    rw [← ι.essImage.cochainComplexMinus.prop_iff_of_iso e]
    exact ⟨fun _ ↦ Functor.obj_mem_essImage _ _, ObjectProperty.prop_ι_obj _ _⟩) K

end LeftResolution

end Abelian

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

/-! ### WeilConjectures.FromJoel.CategoryTheory.Localization.DerivabilityStructure.OfFunctorialResolutions -/
section
section

namespace CategoryTheory

variable {C₁ C₂ : Type*} [Category* C₁] [Category* C₂]
  {W₁ : MorphismProperty C₁} {W₂ : MorphismProperty C₂}

namespace LocalizerMorphism

variable (Φ : LocalizerMorphism W₁ W₂)
  {ρ : C₂ ⥤ C₁} (p : ρ ⋙ Φ.functor ⟶ 𝟭 C₂) (hp : ∀ X₂, W₂ (p.app X₂))
  (hW₁ : W₁ = W₂.inverseImage Φ.functor)

variable [Φ.functor.Full] [Φ.functor.Faithful] [W₂.HasTwoOutOfThreeProperty]

include hp

include hW₁ in
set_option backward.defeqAttrib.useBackward true in
lemma isLocalizedEquivalence_of_functorial_left_resolutions [Φ.IsInduced] :
    Φ.IsLocalizedEquivalence := by
  rw [← Φ.isLocalizedEquivalence_op_iff]
  have : Φ.op.functor.Full := by dsimp; infer_instance
  have : Φ.op.functor.Faithful := by dsimp; infer_instance
  apply Φ.op.isLocalizedEquivalence_of_functorial_right_resolutions (ρ := ρ.op)
    (NatTrans.op p) (fun _ ↦ hp _) (by simp only [hW₁]; rfl)

include hW₁ in
set_option backward.defeqAttrib.useBackward true in
lemma isLeftDerivabilityStructure_of_functorial_resolutions [W₂.IsMultiplicative]
    [Φ.IsInduced] :
    Φ.IsLeftDerivabilityStructure := by
  rw [isLeftDerivabilityStructure_iff_op]
  have : Φ.op.functor.Full := by dsimp; infer_instance
  have : Φ.op.functor.Faithful := by dsimp; infer_instance
  exact Φ.op.isRightDerivabilityStructure_of_functorial_resolutions (ρ := ρ.op)
    (NatTrans.op p) (fun _ ↦ hp _) (by simp only [hW₁]; rfl)

end LocalizerMorphism

end CategoryTheory
end
end

/-! ### WeilConjectures.FromJoel.Algebra.Homology.BifunctorShift -/
section
section

open CategoryTheory Category Limits

namespace CochainComplex

open HomologicalComplex

variable {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D]

section

variable [Preadditive C₁] [HasZeroMorphisms C₂] [Preadditive D]
  (K₁ : CochainComplex C₁ ℤ)
  {K₂ L₂ : CochainComplex C₂ ℤ} (ψ : K₂ ⟶ L₂)
  (F : C₁ ⥤ C₂ ⥤ D) [F.Additive] [∀ (X₁ : C₁), (F.obj X₁).PreservesZeroMorphisms] (x : ℤ)
  [HasMapBifunctor K₁ K₂ F] [HasMapBifunctor K₁ L₂ F]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
lemma mapBifunctorShift₁Iso_hom_naturality₂ :
    mapBifunctorMap (𝟙 (K₁⟦x⟧)) ψ F _ ≫ (mapBifunctorShift₁Iso K₁ L₂ F x).hom =
    (mapBifunctorShift₁Iso K₁ K₂ F x).hom ≫ (mapBifunctorMap (𝟙 K₁) ψ F _)⟦x⟧' := by
  ext n p q h
  simp [mapBifunctorShift₁Iso, HomologicalComplex₂.ι_totalShift₁Iso_hom_f _ _ _ _ _ _ _ rfl _ rfl,
   HomologicalComplex₂.ι_totalShift₁Iso_hom_f_assoc _ _ _ _ _ _ _ rfl _ rfl]

end

section

variable [HasZeroMorphisms C₁] [Preadditive C₂] [Preadditive D]
  {K₁ L₁ : CochainComplex C₁ ℤ} (φ : K₁ ⟶ L₁)
  (K₂ : CochainComplex C₂ ℤ)
  (F : C₁ ⥤ C₂ ⥤ D) [F.PreservesZeroMorphisms] [∀ (X₁ : C₁), (F.obj X₁).Additive] (y : ℤ)
  [HasMapBifunctor K₁ K₂ F] [HasMapBifunctor L₁ K₂ F]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
lemma mapBifunctorShift₂Iso_hom_naturality₁ :
    mapBifunctorMap φ (𝟙 (K₂⟦y⟧)) F _ ≫ (mapBifunctorShift₂Iso L₁ K₂ F y).hom =
      (mapBifunctorShift₂Iso K₁ K₂ F y).hom ≫ (mapBifunctorMap φ (𝟙 (K₂)) F _)⟦y⟧' := by
  ext n p q h
  simp [mapBifunctorShift₂Iso, HomologicalComplex₂.ι_totalShift₂Iso_hom_f _ _ _ _ _ _ _ rfl _ rfl,
    HomologicalComplex₂.ι_totalShift₂Iso_hom_f_assoc _ _ _ _ _ _ _ rfl _ rfl]

end

end CochainComplex

namespace CategoryTheory.Functor

open HomologicalComplex

variable {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D]
  [Preadditive C₁] [Preadditive C₂] [Preadditive D]

open CochainComplex in
set_option backward.defeqAttrib.useBackward true in
noncomputable def map₂CochainComplexObjShiftIso (F : C₁ ⥤ C₂ ⥤ D)
    [F.Additive] [∀ (X₁ : C₁), (F.obj X₁).PreservesZeroMorphisms]
      [∀ (K₁ : CochainComplex C₁ ℤ) (K₂ : CochainComplex C₂ ℤ), HasMapBifunctor K₁ K₂ F]
    (K₁ : CochainComplex C₁ ℤ) (n : ℤ) :
    F.map₂CochainComplex.obj (K₁⟦n⟧) ≅ (F.map₂CochainComplex).obj K₁ ⋙ shiftFunctor _ n :=
  NatIso.ofComponents (fun K₂ ↦ mapBifunctorShift₁Iso K₁ K₂ F n)

open CochainComplex in
set_option backward.defeqAttrib.useBackward true in
noncomputable def map₂CochainComplexFlipObjShiftIso (F : C₁ ⥤ C₂ ⥤ D)
    [F.PreservesZeroMorphisms] [∀ (X₁ : C₁), (F.obj X₁).Additive]
      [∀ (K₁ : CochainComplex C₁ ℤ) (K₂ : CochainComplex C₂ ℤ), HasMapBifunctor K₁ K₂ F]
    (K₂ : CochainComplex C₂ ℤ) (n : ℤ) :
    F.map₂CochainComplex.flip.obj (K₂⟦n⟧) ≅
      F.map₂CochainComplex.flip.obj K₂ ⋙ shiftFunctor _ n :=
  NatIso.ofComponents (fun K₁ ↦ mapBifunctorShift₂Iso K₁ K₂ F n)

end CategoryTheory.Functor
end
end

/-! ### WeilConjectures.FromJoel.Algebra.Homology.HomotopyCategory.ShiftSequence -/
section
section

open CategoryTheory

namespace CochainComplex

open HomologicalComplex

variable (C : Type*) [Category* C] [Preadditive C] [CategoryWithHomology C]

lemma preservesQuasiIso_shiftFunctor (n : ℤ) :
    preservesQuasiIso (CategoryTheory.shiftFunctor (CochainComplex C ℤ) n) := by
  rintro _ _ _ hf
  simp only [mem_quasiIso_iff, MorphismProperty.inverseImage_iff] at hf ⊢
  infer_instance

end CochainComplex
end
end

/-! ### WeilConjectures.FromJoel.CategoryTheory.Triangulated.HomologicalFunctor -/
section
section

namespace CategoryTheory

open Category Limits Pretriangulated ZeroObject Preadditive

lemma Retract.isZero {C : Type*} [Category* C] {X Y : C}
    (e : Retract X Y) (hY : IsZero Y) : IsZero X := by
  constructor
  · intro Z
    rw [unique_iff_existsUnique]
    refine ⟨e.i ≫ hY.to_ Z, by simp, fun f _ ↦ ?_⟩
    rw [← cancel_epi e.r]
    apply hY.eq_of_src
  · intro Z
    rw [unique_iff_existsUnique]
    refine ⟨hY.from_ Z ≫ e.r, by simp, fun f _ ↦ ?_⟩
    rw [← cancel_mono e.i]
    apply hY.eq_of_tgt

namespace Functor

variable {C A : Type*} [Category* C] [HasShift C ℤ] [Category* A]
  [HasZeroObject C] [Preadditive C] [∀ (n : ℤ), (CategoryTheory.shiftFunctor C n).Additive]
  [Pretriangulated C] [Abelian A]
  (F : C ⥤ A) [F.IsHomological]

instance : F.homologicalKernel.IsStableUnderRetracts where
  of_retract e h n := (e.map (shiftFunctor _ n ⋙ F)).isZero (h n)

end Functor

end CategoryTheory
end
end

/-! ### WeilConjectures.FromJoel.Algebra.Homology.HomotopyCategory.Acyclic -/
section
section

open CategoryTheory Limits

universe v u

variable (C : Type u) [Category.{v} C] [Abelian C]

namespace HomotopyCategory

instance : (subcategoryAcyclic C).IsStableUnderRetracts := by
  dsimp only [subcategoryAcyclic]
  infer_instance

instance quasiIso_respectsIso : (quasiIso C (ComplexShape.up ℤ)).RespectsIso := by
  rw [quasiIso_eq_trW_subcategoryAcyclic]
  infer_instance

end HomotopyCategory
end
end

/-! ### WeilConjectures.FromJoel.CategoryTheory.Localization.Composition -/
section
section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

variable {C₁ : Type u₁} {C₂ : Type u₂}
  [Category.{v₁} C₁] [Category.{v₂} C₂]
  {W₁ : MorphismProperty C₁} {W₂ : MorphismProperty C₂}

namespace LocalizerMorphism

lemma isLocalizedEquivalence_of_isLocalization (Φ : LocalizerMorphism W₁ W₂)
    (W : MorphismProperty C₁) [Φ.functor.IsLocalization W] (hW : W ≤ W₁)
    (hW' : W₂ ≤ W₁.map Φ.functor) :
    Φ.IsLocalizedEquivalence := by
  have : (Φ.functor ⋙ W₂.Q).IsLocalization W₁ :=
    Functor.IsLocalization.comp Φ.functor W₂.Q W W₂ W₁
      (fun _ _ _ h ↦ Localization.inverts W₂.Q W₂ _ (Φ.map _ h)) hW hW'
  exact IsLocalizedEquivalence.of_isLocalization_of_isLocalization Φ W₂.Q

end LocalizerMorphism

end CategoryTheory
end
end

/-! ### WeilConjectures.FromJoel.CategoryTheory.ObjectProperty.Retract -/
section
section

universe v u

namespace CategoryTheory.ObjectProperty

variable {C : Type u} [Category.{v} C] (P : ObjectProperty C)

instance [IsIdempotentComplete C] [P.IsStableUnderRetracts] :
    IsIdempotentComplete P.FullSubcategory where
  idempotents_split := by
    rintro X p hp
    obtain ⟨Y, e, he⟩ := retract_of_isIdempotentComplete X.1 p.hom
      ((ObjectProperty.ι _).congr_map hp)
    exact ⟨⟨Y, P.prop_of_retract e X.2⟩, homMk e.i, homMk e.r,
      by cat_disch, by cat_disch⟩

end CategoryTheory.ObjectProperty
end
end

/-! ### WeilConjectures.Mathlib.CategoryTheory.MorphismProperty.Composition -/
section
section

namespace CategoryTheory.MorphismProperty

variable {C : Type*} [Category* C]

instance HasTwoOutOfThreeProperty.iInf {ι : Type*} {W : ι → MorphismProperty C}
    [∀ i, (W i).HasTwoOutOfThreeProperty] : (⨅ i, W i).HasTwoOutOfThreeProperty where
  of_postcomp f g hg hfg := by
    rw [iInf_iff] at hg hfg ⊢
    exact fun i ↦ (W i).of_postcomp f g (hg i) (hfg i)
  of_precomp f g hf hfg := by
    rw [iInf_iff] at hf hfg ⊢
    exact fun i ↦ (W i).of_precomp f g (hf i) (hfg i)

end CategoryTheory.MorphismProperty
end
end

/-! ### WeilConjectures.Mathlib.Algebra.Homology.Localization -/
section
section

open CategoryTheory

namespace HomotopyCategory

variable (C : Type*) [Category C] {ι : Type*} (c : ComplexShape ι) [Preadditive C]
  [CategoryWithHomology C]

lemma quasiIso_eq_iInf : quasiIso C c =
    ⨅ n, (MorphismProperty.isomorphisms C).inverseImage (homologyFunctor C c n) := by
  ext X Y f
  simp [mem_quasiIso_iff, MorphismProperty.iInf_iff]

instance hasTwoOutOfThreeProperty_quasiIso : (quasiIso C c).HasTwoOutOfThreeProperty := by
  rw [quasiIso_eq_iInf]
  infer_instance

abbrev quotientLocalizerMorphism :
    LocalizerMorphism (HomologicalComplex.quasiIso C c) (quasiIso C c) where
  functor := quotient _ _
  map _ _ _ _ := by simpa [quotient_map_mem_quasiIso_iff]

variable (A : Type*) [Category A] [Abelian A]

instance : (quotientLocalizerMorphism A (.up ℤ)).IsLocalizedEquivalence := by
  have : (HomologicalComplex.quasiIso A (.up ℤ)).HasLocalization := .standard _
  exact LocalizerMorphism.IsLocalizedEquivalence.of_isLocalization_of_isLocalization
    (quotientLocalizerMorphism A (.up ℤ)) HomologicalComplexUpToQuasiIso.Qh

instance : (quotientLocalizerMorphism A (.up ℤ)).functor.EssSurj :=
  inferInstanceAs (quotient A (.up ℤ)).EssSurj

end HomotopyCategory
end
end

/-! ### WeilConjectures.Algebra.Homology.HomotopyCategory.DerivabilityStructure -/
section
section

open CategoryTheory Limits HomologicalComplex HomotopicalAlgebra

namespace HomotopyCategory

variable {A : Type*} [Category A] [Abelian A]
  (P : ObjectProperty (HomotopyCategory A (.up ℤ)))

@[simps]
def quasiIsoLocalizerMorphism :
    LocalizerMorphism ((quasiIso A (.up ℤ)).inverseImage P.ι) (quasiIso A (.up ℤ)) where
  functor := P.ι
  map := by rfl

instance : (quasiIsoLocalizerMorphism P).functor.Full := inferInstanceAs P.ι.Full

instance : (quasiIsoLocalizerMorphism P).functor.Faithful := inferInstanceAs P.ι.Faithful

namespace quasiIsoLocalizerMorphism

@[simps]
def cochainComplexLocalizerMorphism : LocalizerMorphism
    ((HomologicalComplex.quasiIso A (.up ℤ)).inverseImage
      (P.inverseImage (quotient A (.up ℤ))).ι)
    (HomologicalComplex.quasiIso A (.up ℤ)) where
  functor := (P.inverseImage (quotient A (.up ℤ))).ι
  map := by rfl

instance : (cochainComplexLocalizerMorphism P).functor.Full :=
  inferInstanceAs (P.inverseImage (quotient A (.up ℤ))).ι.Full

instance : (cochainComplexLocalizerMorphism P).functor.Faithful :=
  inferInstanceAs (P.inverseImage (quotient A (.up ℤ))).ι.Faithful

def quotientRestrictLocalizerMorphism : LocalizerMorphism
    ((HomologicalComplex.quasiIso A (.up ℤ)).inverseImage
      (P.inverseImage (quotient A (.up ℤ))).ι)
    ((quasiIso A (.up ℤ)).inverseImage P.ι) where
  functor := ObjectProperty.lift _
    ((P.inverseImage (quotient A (.up ℤ))).ι ⋙ quotient _ _) (fun K ↦ K.2)
  map := by
    rintro ⟨K, hK⟩ ⟨L, hL⟩ ⟨f : K ⟶ L⟩ hf
    simpa [quotient_map_mem_quasiIso_iff] using hf

def quotientSquareIso :
    (cochainComplexLocalizerMorphism P).functor ⋙ (quotientLocalizerMorphism A (.up ℤ)).functor ≅
      (quotientRestrictLocalizerMorphism P).functor ⋙ (quasiIsoLocalizerMorphism P).functor :=
  Iso.refl _

def homotopyEquivalencesRestrict :
    MorphismProperty (P.inverseImage (quotient A (.up ℤ))).FullSubcategory :=
  (homotopyEquivalences A (.up ℤ)).inverseImage (cochainComplexLocalizerMorphism P).functor

instance : (quotientRestrictLocalizerMorphism P).functor.EssSurj where
  mem_essImage := by
    rintro ⟨K, hK⟩
    obtain ⟨K, rfl⟩ := K.quotient_obj_surjective
    exact ⟨⟨K, hK⟩, ⟨Iso.refl _⟩⟩

instance : (quotientRestrictLocalizerMorphism P).functor.Full where
  map_surjective {K L} f := by
    obtain ⟨g, hg⟩ := (quotient _ _).map_surjective f.hom
    exact ⟨ObjectProperty.homMk g, by cat_disch⟩

end quasiIsoLocalizerMorphism

variable [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]

variable {P} in
lemma prop_quotient_obj_cylinder {K : CochainComplex A ℤ} (hK : P ((quotient A (.up ℤ)).obj K)) :
    P ((quotient A (.up ℤ)).obj K.cylinder) := by
  apply ObjectProperty.ext_of_isTriangulatedClosed₃ _ _ (mappingCone_triangleh_distinguished _)
  · exact hK
  · have := preservesBinaryBiproducts_of_preservesBiproducts (quotient A (.up ℤ))
    refine P.prop_of_iso ((biprod.isoProd _ _).symm ≪≫ ((quotient _ _).mapBiprod K K).symm) ?_
    exact P.prop_prod _ _ hK hK

namespace quasiIsoLocalizerMorphism

instance : (quotientRestrictLocalizerMorphism P).functor.IsLocalization
    (homotopyEquivalencesRestrict P) :=
  Functor.isLocalization_of_essSurj_of_full_of_exists_cylinders _ _
    (fun _ _ f hf ↦ by
      have := (NatIso.isIso_map_iff (quotientSquareIso P) f).1
        (quotient_inverts_homotopyEquivalences _ _ _ hf)
      dsimp only [Functor.comp_map] at this
      exact isIso_of_reflects_iso _ (quasiIsoLocalizerMorphism P).functor) (by
      rintro ⟨K₁, hK₁⟩ ⟨K₂, hK₂⟩ (f₀ f₁) hf
      refine ⟨K₁.precylinder.toFullSubcategory
        (by exact prop_quotient_obj_cylinder hK₁), ?_, ?_⟩
      · exact Precylinder.LeftHomotopy.fullSubcategoryEquiv.symm
          { h := cylinder.desc _ _
                (homotopyOfEq _ _ ((ObjectProperty.ι _).congr_map hf)) }
      · exact ⟨cylinder.homotopyEquiv K₁ (fun n ↦ ⟨n - 1, by simp⟩), rfl⟩)

instance : (quotientRestrictLocalizerMorphism P).IsLocalizedEquivalence :=
  (quotientRestrictLocalizerMorphism P).isLocalizedEquivalence_of_isLocalization
    (homotopyEquivalencesRestrict P)
    (fun _ _ _ hf ↦ homotopyEquivalences_le_quasiIso _ _ _ hf) (by
      rintro ⟨K, hK⟩ ⟨L, hL⟩ f hf
      obtain ⟨K, rfl⟩ := quotient_obj_surjective K
      obtain ⟨L, rfl⟩ := quotient_obj_surjective L
      obtain ⟨f, rfl⟩ := ObjectProperty.homMk_surjective f
      obtain ⟨f, rfl⟩ := (quotient _ _).map_surjective f
      refine ⟨⟨K, hK⟩, ⟨L, hL⟩, ObjectProperty.homMk f, ?_, ⟨Iso.refl _⟩⟩
      simpa [quotient_map_mem_quasiIso_iff] using hf)

set_option backward.defeqAttrib.useBackward true in
instance : TwoSquare.GuitartExact (quotientSquareIso P).inv :=
  TwoSquare.GuitartExact.quotient_of_nonempty_leftHomotopy (quotientSquareIso P).symm (by
    rintro ⟨K₁, hK₁⟩ K₂ (f₀ f₁ : K₁ ⟶ K₂) hf
    refine ⟨K₁.precylinder.toFullSubcategory
        (by exact prop_quotient_obj_cylinder hK₁), ?_, ⟨?_⟩⟩
    · ext : 1
      exact eq_of_homotopy _ _
        (cylinder.homotopy₀₁ _ (fun n ↦ ⟨n - 1, by simp⟩))
    · exact { h := cylinder.desc _ _ (homotopyOfEq _ _ hf) })

end quasiIsoLocalizerMorphism

open quasiIsoLocalizerMorphism in
lemma isLeftDerivabilityStructure_quasiIsoLocalizerMorphism
    {ρ : CochainComplex A ℤ ⥤ CochainComplex A ℤ} (p : ρ ⟶ 𝟭 _)
    (hp : ∀ K, QuasiIso (p.app K)) (hρ : ∀ K, P ((quotient A (.up ℤ)).obj (ρ.obj K))) :
    (quasiIsoLocalizerMorphism P).IsLeftDerivabilityStructure := by
  have : (cochainComplexLocalizerMorphism P).IsInduced := ⟨rfl⟩
  have : (cochainComplexLocalizerMorphism P).IsLeftDerivabilityStructure :=
    (cochainComplexLocalizerMorphism P).isLeftDerivabilityStructure_of_functorial_resolutions
      (ρ := ObjectProperty.lift _ ρ hρ) p
      (fun K ↦ by rw [HomologicalComplex.mem_quasiIso_iff]; exact hp K) rfl
  exact LocalizerMorphism.isLeftDerivabilityStructure_of_isLocalizedEquivalence
    (quotientSquareIso P)

end HomotopyCategory
end
end

/-! ### WeilConjectures.Mathlib.CategoryTheory.EssentialImage -/
section
section

namespace CategoryTheory.ObjectProperty

variable {C : Type*} [Category* C] (P : ObjectProperty C)

lemma essImage_ι : P.ι.essImage = P.isoClosure := by
  ext X
  constructor
  · rintro ⟨Y, ⟨e⟩⟩
    exact ⟨Y.1, Y.2, ⟨e.symm⟩⟩
  · rintro ⟨Y, hY, ⟨e⟩⟩
    exact ⟨⟨Y, hY⟩, ⟨e.symm⟩⟩

lemma essImage_ι_le [P.IsClosedUnderIsomorphisms] : P.ι.essImage ≤ P := by
  rw [essImage_ι, isoClosure_eq_self]

end CategoryTheory.ObjectProperty

namespace CategoryTheory.NatTrans

end CategoryTheory.NatTrans
end
end

/-! ### WeilConjectures.FromJoel.CategoryTheory.Abelian.Flat.KFlat -/
section
section

open CategoryTheory MonoidalCategory Limits Opposite ZeroObject
  HomotopicalAlgebra

section

@[simps obj]
def Antitone.functor {α β : Type*} [Preorder α] [Preorder β]
    {f : α → β} (hf : Antitone f) :
    αᵒᵖ ⥤ β where
  obj a := f a.unop
  map φ := homOfLE (hf (leOfHom φ.unop))

lemma Int.antitone_neg : Antitone (fun (n : ℤ) ↦ -n) := fun _ _ _ ↦ by dsimp; omega

@[simps]
noncomputable def Int.opEquivalence : ℤᵒᵖ ≌ ℤ where
  functor := Int.antitone_neg.functor
  inverse := Int.antitone_neg.functor.rightOp
  unitIso := NatIso.ofComponents (fun n ↦ eqToIso (by simp))
  counitIso := NatIso.ofComponents (fun n ↦ eqToIso (by simp))

end

universe v u

variable (A : Type u) [Category.{v} A] [Abelian A]
  [MonoidalCategory A] [MonoidalPreadditive A]
  [∀ (j : ℤ), HasColimitsOfShape
    (Discrete ((ComplexShape.up ℤ).π (ComplexShape.up ℤ) (ComplexShape.up ℤ) ⁻¹' {j})) A]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ A), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ A), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ A), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]

namespace CochainComplex

open HomologicalComplex

abbrev KFlat := (quasiIso A (.up ℤ)).KFlat
noncomputable abbrev ιKFlat : KFlat A ⥤ CochainComplex A ℤ := MorphismProperty.ιKFlat _

variable {A}

lemma kFlat_iff_preservesQuasiIso (K : CochainComplex A ℤ) :
    (quasiIso A (.up ℤ)).kFlat K ↔
      preservesQuasiIso (tensorLeft K) ∧ preservesQuasiIso (tensorRight K) := Iff.rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
instance : (quasiIso A (.up ℤ)).kFlat.ContainsZero where
  exists_zero := ⟨_, isZero_zero _, by
    rw [kFlat_iff_preservesQuasiIso]
    constructor
    · apply ObjectProperty.prop_of_isZero
      rw [IsZero.iff_id_eq_zero]
      ext K : 2
      dsimp
      rw [← id_tensorHom_id, id_zero, MonoidalPreadditive.zero_tensor]
    · apply ObjectProperty.prop_of_isZero
      rw [IsZero.iff_id_eq_zero]
      ext K : 2
      dsimp
      rw [← id_tensorHom_id, id_zero, MonoidalPreadditive.tensor_zero]⟩

instance : (quasiIso A (.up ℤ)).kFlat.IsStableUnderShift ℤ where
  isStableUnderShiftBy n := ⟨fun K hK ↦ by
    rw [ObjectProperty.prop_shift_iff, kFlat_iff_preservesQuasiIso]
    constructor
    · exact (preservesQuasiIso.prop_iff_of_iso
        ((curriedTensor A).map₂CochainComplexObjShiftIso _ _)).2
        (hK.1.comp (preservesQuasiIso_shiftFunctor A n))
    · exact (preservesQuasiIso.prop_iff_of_iso
        ((curriedTensor A).map₂CochainComplexFlipObjShiftIso _ _)).2
        (hK.2.comp (preservesQuasiIso_shiftFunctor A n))⟩

lemma kFlat_shift_iff (K : CochainComplex A ℤ) (n : ℤ) :
    (quasiIso A (.up ℤ)).kFlat (K⟦n⟧) ↔ (quasiIso A (.up ℤ)).kFlat K := by
  apply ObjectProperty.prop_shift_iff_of_isStableUnderShift

variable (A) in
instance closedUnderColimitsOfShape_kFlat (J : Type*) [Category J]
    [HasColimitsOfShape J A] [HasExactColimitsOfShape J A]
    [∀ (X : A), PreservesColimitsOfShape J ((curriedTensor A).flip.obj X)]
    [∀ (X : A), PreservesColimitsOfShape J ((curriedTensor A).obj X)] :
    (quasiIso A (.up ℤ)).kFlat.IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le := by
    rintro X ⟨p⟩
    rw [kFlat_iff_preservesQuasiIso]
    have hJ := isStableUnderColimitsOfShape_preservesQuasiIso A A (.up ℤ) (.up ℤ) J
    constructor
    · have : PreservesColimitsOfShape J (curriedTensor (CochainComplex A ℤ)) :=
        inferInstanceAs (PreservesColimitsOfShape _
          (Functor.map₂CochainComplex _))
      exact ObjectProperty.prop_of_isColimit _
        ((isColimitOfPreserves (curriedTensor _) p.isColimit))
        (fun j ↦ (p.prop_diag_obj j).1)
    · have : PreservesColimitsOfShape J (curriedTensor (CochainComplex A ℤ)).flip :=
        inferInstanceAs (PreservesColimitsOfShape _
          (Functor.map₂CochainComplex _).flip)
      exact ObjectProperty.prop_of_isColimit _
        ((isColimitOfPreserves (curriedTensor _).flip p.isColimit))
        (fun j ↦ (p.prop_diag_obj j).2)

end CochainComplex

namespace HomotopyCategory

variable {A}

lemma kFlat_iff_preservesQuasiIso (K : HomotopyCategory A (.up ℤ)) :
    (quasiIso A (.up ℤ)).kFlat K ↔
      preservesQuasiIso (tensorLeft K) ∧ preservesQuasiIso (tensorRight K) := Iff.rfl

lemma kFlat_quotient_obj_iff (K : CochainComplex A ℤ) :
    (quasiIso A (.up ℤ)).kFlat ((quotient _ _).obj K) ↔
      (HomologicalComplex.quasiIso A (.up ℤ)).kFlat K := by
  rw [kFlat_iff_preservesQuasiIso, CochainComplex.kFlat_iff_preservesQuasiIso]
  apply and_congr <;> exact Functor.preservesQuasiIso_iff_of_factors (Iso.refl _)

instance : (quasiIso A (.up ℤ)).kFlat.ContainsZero where
  exists_zero := ⟨(quotient _ _).obj 0, Functor.map_isZero _ (isZero_zero _), by
    rw [kFlat_quotient_obj_iff]
    exact ObjectProperty.prop_zero _⟩

set_option backward.defeqAttrib.useBackward true in
instance : (quasiIso A (.up ℤ)).kFlat.IsStableUnderShift ℤ where
  isStableUnderShiftBy n := ⟨fun K hK ↦ by
    obtain ⟨K, rfl⟩ := K.quotient_obj_surjective
    rw [kFlat_quotient_obj_iff] at hK
    rw [ObjectProperty.prop_shift_iff]
    refine ((quasiIso A (ComplexShape.up ℤ)).kFlat.prop_iff_of_iso
      (((quotient A (.up ℤ)).commShiftIso n).app K)).1 ?_
    dsimp
    rw [kFlat_quotient_obj_iff]
    exact (HomologicalComplex.quasiIso A (.up ℤ)).kFlat.le_shift n _ hK⟩

lemma kFlat_iff_preserves_acyclic (K : HomotopyCategory A (.up ℤ)) :
    (quasiIso A (.up ℤ)).kFlat K ↔ ∀ (Z : HomotopyCategory A (.up ℤ))
        (_ : subcategoryAcyclic A Z), subcategoryAcyclic A (K ⊗ Z) ∧
          subcategoryAcyclic A (Z ⊗ K) := by
  rw [kFlat_iff_preservesQuasiIso]
  simp only [preservesQuasiIso_iff_preserves_acyclic]
  constructor
  · rintro ⟨h₁, h₂⟩ Z hZ
    exact ⟨h₁ _ hZ, h₂ _ hZ⟩
  · rintro hZ
    exact ⟨fun _ hX ↦ (hZ _ hX).1, fun _ hX ↦ (hZ _ hX).2⟩

instance : (HomotopyCategory.quasiIso A (.up ℤ)).kFlat.IsTriangulated where
  toIsTriangulatedClosed₂ := .mk' (fun T hT h₁ h₃ ↦ by
    simp only [HomotopyCategory.kFlat_iff_preserves_acyclic] at h₁ h₃ ⊢
    intro Z hZ
    exact ⟨(HomotopyCategory.subcategoryAcyclic A).ext_of_isTriangulatedClosed₂ _
      (((curriedTensor _).flip.obj Z).map_distinguished _ hT) (h₁ Z hZ).1 (h₃ Z hZ).1,
        (HomotopyCategory.subcategoryAcyclic A).ext_of_isTriangulatedClosed₂ _
      (((curriedTensor _).obj Z).map_distinguished _ hT) (h₁ Z hZ).2 (h₃ Z hZ).2⟩)

instance : (quasiIso A (.up ℤ)).kFlat.IsStableUnderRetracts where
  of_retract {K L} e hL := by
    have : (subcategoryAcyclic A).IsStableUnderRetracts := inferInstance
    rw [kFlat_iff_preserves_acyclic] at hL ⊢
    intro Z hZ
    exact ⟨ObjectProperty.prop_of_retract _ (e.map (tensorRight Z)) (hL Z hZ).1,
      ObjectProperty.prop_of_retract _ (e.map (tensorLeft Z)) (hL Z hZ).2⟩

end HomotopyCategory

namespace CochainComplex

variable {A}

open HomologicalComplex

instance : (quasiIso A (.up ℤ)).kFlat.IsStableUnderRetracts where
  of_retract e h := by
    rw [← HomotopyCategory.kFlat_quotient_obj_iff] at h ⊢
    exact ObjectProperty.prop_of_retract _ (e.map (HomotopyCategory.quotient _ _)) h

set_option backward.defeqAttrib.useBackward true in
variable (A) in
instance closedUnderLimitsOfShape_discrete_kFlat (J : Type) [Finite J] :
    (quasiIso A (.up ℤ)).kFlat.IsClosedUnderLimitsOfShape (Discrete J) where
  limitsOfShape_le := by
    rintro X ⟨p⟩
    rw [← HomotopyCategory.kFlat_quotient_obj_iff]
    refine ObjectProperty.prop_of_isLimit _
      ((isLimitOfPreserves (HomotopyCategory.quotient _ _) p.isLimit)) (fun j ↦ ?_)
    dsimp
    rw [HomotopyCategory.kFlat_quotient_obj_iff]
    apply p.prop_diag_obj

lemma kFlat_single_obj_iff_flat (X : A) (n : ℤ) :
    (quasiIso A (.up ℤ)).kFlat ((single _ _ n).obj X) ↔ ObjectProperty.flat X := by
  trans (quasiIso A (.up ℤ)).kFlat ((single _ _ 0).obj X)
  · rw [← kFlat_shift_iff ((single _ _ 0).obj X) (-n)]
    exact ((quasiIso A (ComplexShape.up ℤ)).kFlat.prop_iff_of_iso
      (((CochainComplex.singleFunctors A).shiftIso (-n) n 0 (by simp)).app X).symm)
  · simp only [kFlat_iff_preservesQuasiIso, ObjectProperty.flat,
      Functor.exactFunctor_iff_preservesQuasiIso _ (.up ℤ) (i₀ := 0) rfl (by simp)]
    apply and_congr
    · exact preservesQuasiIso.prop_iff_of_iso
        (map₂HomologicalComplexObjSingleIso (curriedTensor A) X)
    · exact preservesQuasiIso.prop_iff_of_iso
        (map₂HomologicalComplexFlipObjSingleIso (curriedTensor A) X)

instance : (ObjectProperty.flat (A := A)).ContainsZero where
  exists_zero := ⟨0, isZero_zero A, by
    rw [← kFlat_single_obj_iff_flat _ 0]
    apply ObjectProperty.prop_of_isZero
    apply Functor.map_isZero
    apply Limits.isZero_zero⟩

variable (A) in
instance closedUnderLimitsOfShape_discrete_flat (J : Type) [Finite J] :
    (ObjectProperty.flat (A := A)).IsClosedUnderLimitsOfShape (Discrete J) where
  limitsOfShape_le := by
    rintro X ⟨p⟩
    rw [← kFlat_single_obj_iff_flat _ 0]
    refine ObjectProperty.prop_of_isLimit _
      (isLimitOfPreserves (single _ (.up ℤ) 0) p.isLimit) (fun j ↦ ?_)
    have := p.prop_diag_obj j
    rwa [← kFlat_single_obj_iff_flat _ 0] at this

instance : HasFiniteProducts (ObjectProperty.flat (A := A)).FullSubcategory where
  out n := by
    apply hasLimitsOfShape_of_closedUnderLimits

instance : HasFiniteBiproducts (ObjectProperty.flat (A := A)).FullSubcategory :=
  HasFiniteBiproducts.of_hasFiniteProducts

instance : (ObjectProperty.flat (A := A)).IsStableUnderRetracts where
  of_retract e h := by
    rw [← kFlat_single_obj_iff_flat _ 0] at h ⊢
    exact ObjectProperty.prop_of_retract _ (e.map ((single _ (.up ℤ) 0))) h

lemma kFlat_of_bounded_of_flat (K : CochainComplex A ℤ) (a b : ℤ)
    [K.IsStrictlyGE a] [K.IsStrictlyLE b]
    (hK : ∀ n, ObjectProperty.flat (K.X n)) :
    (quasiIso A (.up ℤ)).kFlat K := by
  rw [← HomotopyCategory.kFlat_quotient_obj_iff]
  apply HomotopyCategory.mem_subcategory_of_strictly_bounded _ K a b
  intro n _ _
  replace hK := hK n
  rw [← kFlat_single_obj_iff_flat _ 0,
    ← HomotopyCategory.kFlat_quotient_obj_iff] at hK
  exact ObjectProperty.prop_of_iso _
    ((HomotopyCategory.singleFunctorPostcompQuotientIso A 0).symm.app (K.X n)) hK

section

variable (K : CochainComplex A ℤ)

set_option backward.defeqAttrib.useBackward true in
@[simps]
noncomputable def coconeStupidFiltrationGE :
    Cocone K.stupidFiltrationGE where
  pt := K
  ι := { app n := K.ιStupidTrunc _ }

noncomputable def isColimitCoconeStupidFiltrationGE :
    IsColimit K.coconeStupidFiltrationGE :=
  HomologicalComplex.isColimitOfEval _ _ (fun n ↦ by
    apply isColimitOfIsEventuallyConstant _ (op n)
    rintro ⟨j⟩ ⟨h⟩
    obtain ⟨i, rfl⟩ := Int.le.dest (leOfHom h)
    exact isIso_ιStupidTrunc_f _ _ rfl)

variable [∀ (X : A), PreservesColimitsOfShape ℤ ((curriedTensor A).flip.obj X)]
  [∀ (X : A), PreservesColimitsOfShape ℤ ((curriedTensor A).obj X)]

set_option backward.defeqAttrib.useBackward true in
lemma kFlat_of_isStrictlyLE_of_flat (b : ℤ) [K.IsStrictlyLE b]
    [HasColimitsOfShape ℤ A] [HasExactColimitsOfShape ℤ A]
    (hK : ∀ n, ObjectProperty.flat (K.X n)) :
    (quasiIso A (.up ℤ)).kFlat K := by
  refine ObjectProperty.prop_of_isColimit _
    (K.isColimitCoconeStupidFiltrationGE.whiskerEquivalence Int.opEquivalence.symm)
    (fun i ↦ kFlat_of_bounded_of_flat
      (K.stupidTrunc (ComplexShape.embeddingUpIntGE (-i))) (-i) b (fun n ↦ ?_))
  by_cases hn : -i ≤ n
  · obtain ⟨k, hk⟩ := Int.le.dest hn
    let φ := (ιStupidTrunc K (ComplexShape.embeddingUpIntGE (-i))).f n
    have : IsIso φ := isIso_ιStupidTrunc_f K _ (i := k) (by dsimp; omega)
    exact ObjectProperty.prop_of_iso _ (asIso φ).symm (hK n)
  · apply ObjectProperty.prop_of_isZero
    apply isZero_stupidTrunc_X K (ComplexShape.embeddingUpIntGE (-i)) n
    intro
    dsimp
    lia

variable (A) in
lemma cochainComplexMinus_flat_le_kFlat
    [HasColimitsOfShape ℤ A] [HasExactColimitsOfShape ℤ A] :
    ObjectProperty.flat.cochainComplexMinus ≤ (quasiIso A (.up ℤ)).kFlat := by
  rintro K ⟨hK, n, h₂⟩
  exact kFlat_of_isStrictlyLE_of_flat K n hK

end

end CochainComplex

namespace CategoryTheory.Abelian

variable {A} {C : Type*} [Category C] [Preadditive C] [HasZeroObject C] [HasFiniteCoproducts C]
  {ι : C ⥤ A} [ι.Full] [ι.Faithful] [ι.Additive]
  (Λ : LeftResolution ι) [Λ.F.PreservesZeroMorphisms]
  (hι : ι.essImage ≤ ObjectProperty.flat)

namespace LeftResolution

variable [HasColimitsOfShape ℤ A] [HasExactColimitsOfShape ℤ A]
  [∀ (X : A), PreservesColimitsOfShape ℤ ((curriedTensor A).flip.obj X)]
  [∀ (X : A), PreservesColimitsOfShape ℤ ((curriedTensor A).obj X)]

include hι in
lemma kFlat_resolutionFunctor_obj (K : CochainComplex A ℤ) :
    (HomologicalComplex.quasiIso A (.up ℤ)).kFlat (Λ.resolutionFunctor.obj K) := by
  let e := (Λ.colimitOfShapeResolutionFunctorObj K).ofLE
    ((ObjectProperty.monotone_cochainComplexMinus hι).trans
      (CochainComplex.cochainComplexMinus_flat_le_kFlat A))
  exact ObjectProperty.prop_of_isColimit _ e.isColimit e.prop_diag_obj

noncomputable def kFlatResolutionFunctor : CochainComplex A ℤ ⥤ CochainComplex.KFlat A :=
  ObjectProperty.lift _ Λ.resolutionFunctor (Λ.kFlat_resolutionFunctor_obj hι)

noncomputable def kFlatResolutionNatTrans :
    Λ.kFlatResolutionFunctor hι ⋙ CochainComplex.ιKFlat A ⟶ 𝟭 _ :=
  Λ.resolutionNatTrans

set_option backward.isDefEq.respectTransparency false in
instance (K : CochainComplex A ℤ) : QuasiIso ((Λ.kFlatResolutionNatTrans hι).app K) := by
  dsimp [kFlatResolutionNatTrans]
  infer_instance

include Λ hι in
lemma homotopyCategory_kFlat_isLeftDerivabilityStructure :
    (HomotopyCategory.quasiIso A (.up ℤ)).localizerMorphismKFlat.IsLeftDerivabilityStructure :=
  HomotopyCategory.isLeftDerivabilityStructure_quasiIsoLocalizerMorphism _
    Λ.resolutionNatTrans (fun _ ↦ inferInstance)
    (fun K ↦ (HomotopyCategory.kFlat_quotient_obj_iff _).2 (Λ.kFlat_resolutionFunctor_obj hι K))

end LeftResolution

variable [HasColimitsOfShape ℤ A] [HasExactColimitsOfShape ℤ A]
  [∀ (X : A), PreservesColimitsOfShape ℤ ((curriedTensor A).flip.obj X)]
  [∀ (X : A), PreservesColimitsOfShape ℤ ((curriedTensor A).obj X)]

instance [HasFunctorialFlatResolution A] :
    (HomotopyCategory.quasiIso A (.up ℤ)).localizerMorphismKFlat.IsLeftDerivabilityStructure := by
  let Λ : LeftResolution (ObjectProperty.flat.ι : _ ⥤ A) := Classical.arbitrary _
  exact Λ.reduced.homotopyCategory_kFlat_isLeftDerivabilityStructure
    ObjectProperty.flat.essImage_ι_le

noncomputable example [HasFunctorialFlatResolution A] [HasDerivedCategory A] :
    MonoidalCategory (DerivedCategory A) := inferInstance

end CategoryTheory.Abelian
end
end

/-! ### WeilConjectures.CategoryTheory.GrothendieckAbelian.HasColimitsOfSize -/
section
section

universe w v u' u

namespace CategoryTheory.Limits

instance hasExactColimitsOfShape_int (A : Type u') [Category.{v} A] [Abelian A]
    [IsGrothendieckAbelian.{w} A] [HasColimitsOfShape ℤ A] : HasExactColimitsOfShape ℤ A :=
  have := AB5OfSize_of_univLE.{0, 0, w, w} A
  inferInstance

end CategoryTheory.Limits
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

/-! ### WeilConjectures.Mathlib.CategoryTheory.Shift.Localization -/
section
section

namespace CategoryTheory

open Category Localization

section OneVariable

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] (L : C ⥤ D)
  (W : MorphismProperty C) [L.IsLocalization W] {A : Type*} [AddMonoid A] [HasShift C A]
  [HasShift D A] [HasShift E A] [L.CommShift A]

include W in
lemma Functor.CommShift.eq_of_natTransCommShift {F' : D ⥤ E} {G : C ⥤ E} [G.CommShift A]
    (S₁ S₂ : F'.CommShift A) (e : L ⋙ F' ≅ G)
    (h₁ : letI := S₁; NatTrans.CommShift e.hom A)
    (h₂ : letI := S₂; NatTrans.CommShift e.hom A) : S₁ = S₂ := by
  have key (a : A) : S₁.commShiftIso a = S₂.commShiftIso a := by
    ext1
    apply natTrans_ext L W
    intro X
    have e₁ := (letI := S₁; NatTrans.shift_app_comm e.hom a X)
    have e₂ := (letI := S₂; NatTrans.shift_app_comm e.hom a X)
    dsimp at e₁ e₂
    simp only [Functor.commShiftIso_comp_hom_app, assoc] at e₁ e₂
    rw [← cancel_epi (F'.map ((L.commShiftIso a).hom.app X)),
      ← cancel_mono ((e.hom.app X)⟦a⟧')]
    simpa only [assoc] using e₁.trans e₂.symm
  cases S₁
  cases S₂
  congr
  funext a
  exact key a

end OneVariable

variable {C₁ C₂ D₁ D₂ E : Type*} [Category* C₁] [Category* C₂] [Category* D₁] [Category* D₂]
  [Category* E] {M : Type*} [AddCommMonoid M]
  (L₁ : C₁ ⥤ D₁) (L₂ : C₂ ⥤ D₂) (W₁ : MorphismProperty C₁) (W₂ : MorphismProperty C₂)
  [L₁.IsLocalization W₁] [L₂.IsLocalization W₂] [W₁.ContainsIdentities] [W₂.ContainsIdentities]
  (F : C₁ ⥤ C₂ ⥤ E) (G : D₁ ⥤ D₂ ⥤ E) [Lifting₂ L₁ L₂ W₁ W₂ F G]

namespace Functor

namespace CommShift₂OfLocalization

section Obj

variable [HasShift C₂ M] [HasShift D₂ M] [HasShift E M] [L₂.CommShift M]
  [∀ X₁, (F.obj X₁).CommShift M]
  [∀ {X₁ Y₁ : C₁} (f : X₁ ⟶ Y₁), NatTrans.CommShift (F.map f) M]

@[simps!]
noncomputable def isoOfComponents (m : M) :
    F ⋙ (whiskeringLeft C₂ C₂ E).obj (shiftFunctor C₂ m) ≅
      F ⋙ (whiskeringRight C₂ E E).obj (shiftFunctor E m) :=
  NatIso.ofComponents (fun X₁ ↦ (F.obj X₁).commShiftIso m) (fun f ↦ by
    ext X₂
    exact (NatTrans.shift_app_comm (F.map f) m X₂).symm)

@[instance_reducible]
noncomputable def liftingShift (m : M) :
    Lifting₂ L₁ L₂ W₁ W₂ (F ⋙ (whiskeringLeft C₂ C₂ E).obj (shiftFunctor C₂ m))
      (G ⋙ (whiskeringLeft D₂ D₂ E).obj (shiftFunctor D₂ m)) where
  iso := NatIso.ofComponents (fun X₁ ↦
    isoWhiskerRight (L₂.commShiftIso m).symm (G.obj (L₁.obj X₁)) ≪≫
      Functor.associator _ _ _ ≪≫
      isoWhiskerLeft (shiftFunctor C₂ m) ((Lifting₂.iso L₁ L₂ W₁ W₂ F G).app X₁)) (fun f ↦ by
    ext X₂
    have := congr_app ((Lifting₂.iso L₁ L₂ W₁ W₂ F G).hom.naturality f) (X₂⟦m⟧)
    dsimp at this ⊢
    simp only [id_comp]
    rw [assoc, ← this, NatTrans.naturality_assoc])

noncomputable def iso (m : M) :
    G ⋙ (whiskeringLeft D₂ D₂ E).obj (shiftFunctor D₂ m) ≅
      G ⋙ (whiskeringRight D₂ E E).obj (shiftFunctor E m) :=
  letI := liftingShift L₁ L₂ W₁ W₂ F G m
  lift₂NatIso L₁ L₂ W₁ W₂ (F ⋙ (whiskeringLeft C₂ C₂ E).obj (shiftFunctor C₂ m))
    (F ⋙ (whiskeringRight C₂ E E).obj (shiftFunctor E m)) _ _ (isoOfComponents F m)

set_option backward.isDefEq.respectTransparency false in
omit [∀ X₁, (F.obj X₁).CommShift M]
  [∀ {X₁ Y₁ : C₁} (f : X₁ ⟶ Y₁), NatTrans.CommShift (F.map f) M] in
lemma iso_hom_app_app [∀ X₁, (F.obj X₁).CommShift M]
    [∀ {X₁ Y₁ : C₁} (f : X₁ ⟶ Y₁), NatTrans.CommShift (F.map f) M] (m : M) (Y₁ : C₁)
    (Y₂ : C₂) :
    ((iso L₁ L₂ W₁ W₂ F G m).hom.app (L₁.obj Y₁)).app (L₂.obj Y₂) =
      (G.obj (L₁.obj Y₁)).map ((L₂.commShiftIso m).inv.app Y₂) ≫
        ((Lifting₂.iso L₁ L₂ W₁ W₂ F G).hom.app Y₁).app (Y₂⟦m⟧) ≫
        ((F.obj Y₁).commShiftIso m).hom.app Y₂ ≫
        (((Lifting₂.iso L₁ L₂ W₁ W₂ F G).inv.app Y₁).app Y₂)⟦m⟧' := by
  simp [iso, liftingShift]
  rfl

@[instance_reducible]
noncomputable def liftingObj (Y₁ : C₁) : Lifting L₂ W₂ (F.obj Y₁) (G.obj (L₁.obj Y₁)) :=
  Lifting₂.fst L₁ L₂ W₁ W₂ F G Y₁

lemma iso_app_eq (m : M) (Y₁ : C₁) :
    letI := liftingObj L₁ L₂ W₁ W₂ F G Y₁
    (iso L₁ L₂ W₁ W₂ F G m).app (L₁.obj Y₁) =
      commShiftOfLocalization.iso L₂ W₂ (F.obj Y₁) (G.obj (L₁.obj Y₁)) m := by
  let := liftingObj L₁ L₂ W₁ W₂ F G Y₁
  ext1
  apply natTrans_ext L₂ W₂
  intro Y₂
  rw [Iso.app_hom, iso_hom_app_app, commShiftOfLocalization.iso_hom_app]
  rfl

variable (M) in
@[instance_reducible]
noncomputable def commShiftObj (X₁ : D₁) : (G.obj X₁).CommShift M where
  commShiftIso m := (iso L₁ L₂ W₁ W₂ F G m).app X₁
  commShiftIso_zero := by
    have : iso L₁ L₂ W₁ W₂ F G 0 = NatIso.ofComponents
        (fun X₁ ↦ CommShift.isoZero (G.obj X₁) M) (fun f ↦ by
          ext X₂
          dsimp
          simp only [CommShift.isoZero_hom_app, assoc]
          rw [← NatTrans.naturality_assoc]
          congr 1
          simpa using ((shiftFunctorZero E M).inv.naturality ((G.map f).app X₂))) := by
      ext1
      apply natTrans₂_ext L₁ L₂ W₁ W₂
      intro Y₁ Y₂
      let := liftingObj L₁ L₂ W₁ W₂ F G Y₁
      have h := (commShiftOfLocalization L₂ W₂ M (F.obj Y₁) (G.obj (L₁.obj Y₁))).commShiftIso_zero
      exact (congr_app (congr_arg Iso.hom ((iso_app_eq L₁ L₂ W₁ W₂ F G 0 Y₁).trans h)) _ :)
    rw [this]
    rfl
  commShiftIso_add a b := by
    have : iso L₁ L₂ W₁ W₂ F G (a + b) = NatIso.ofComponents
        (fun X₁ ↦ CommShift.isoAdd ((iso L₁ L₂ W₁ W₂ F G a).app X₁)
          ((iso L₁ L₂ W₁ W₂ F G b).app X₁)) (fun f ↦ by
            ext X₂
            have ha := congr_app ((iso L₁ L₂ W₁ W₂ F G a).hom.naturality f) X₂
            have hb := congr_app ((iso L₁ L₂ W₁ W₂ F G b).hom.naturality f) (X₂⟦a⟧)
            dsimp at ha hb ⊢
            simp only [CommShift.isoAdd_hom_app, assoc, ← NatTrans.naturality_assoc, Iso.app_hom]
            congr 1
            simp only [Functor.comp_obj] at hb ⊢
            rw [reassoc_of% hb, ← Functor.map_comp_assoc, ha, Functor.map_comp, assoc]
            congr 2
            exact (shiftFunctorAdd E a b).inv.naturality ((G.map f).app X₂)) := by
      ext1
      apply natTrans₂_ext L₁ L₂ W₁ W₂
      intro Y₁ Y₂
      let := liftingObj L₁ L₂ W₁ W₂ F G Y₁
      have h :=
        (commShiftOfLocalization L₂ W₂ M (F.obj Y₁) (G.obj (L₁.obj Y₁))).commShiftIso_add a b
      have hab := (congr_app (congr_arg Iso.hom ((iso_app_eq L₁ L₂ W₁ W₂ F G (a + b) Y₁).trans h))
        (L₂.obj Y₂) :)
      let := commShiftOfLocalization L₂ W₂ M (F.obj Y₁) (G.obj (L₁.obj Y₁))
      have ea : (G.obj (L₁.obj Y₁)).commShiftIso a = (iso L₁ L₂ W₁ W₂ F G a).app (L₁.obj Y₁) :=
        (iso_app_eq L₁ L₂ W₁ W₂ F G a Y₁).symm
      have eb : (G.obj (L₁.obj Y₁)).commShiftIso b = (iso L₁ L₂ W₁ W₂ F G b).app (L₁.obj Y₁) :=
        (iso_app_eq L₁ L₂ W₁ W₂ F G b Y₁).symm
      rw [ea, eb] at hab
      exact hab
    rw [this]
    rfl

lemma commShiftObj_commShiftIso (X₁ : D₁) (m : M) :
    letI := commShiftObj M L₁ L₂ W₁ W₂ F G X₁
    (G.obj X₁).commShiftIso m = (iso L₁ L₂ W₁ W₂ F G m).app X₁ := rfl

lemma commShift_map {X₁ X₁' : D₁} (f : X₁ ⟶ X₁') :
    letI := commShiftObj M L₁ L₂ W₁ W₂ F G X₁
    letI := commShiftObj M L₁ L₂ W₁ W₂ F G X₁'
    NatTrans.CommShift (G.map f) M := by
  let := commShiftObj M L₁ L₂ W₁ W₂ F G X₁
  let := commShiftObj M L₁ L₂ W₁ W₂ F G X₁'
  refine ⟨fun m ↦ ?_⟩
  ext X₂
  exact (congr_app ((iso L₁ L₂ W₁ W₂ F G m).hom.naturality f) X₂).symm

noncomputable def liftingIsoApp (Y₁ : C₁) : L₂ ⋙ G.obj (L₁.obj Y₁) ⟶ F.obj Y₁ :=
  (Lifting₂.iso L₁ L₂ W₁ W₂ F G).hom.app Y₁

lemma commShift_liftingIsoApp (Y₁ : C₁) :
    letI := commShiftObj M L₁ L₂ W₁ W₂ F G (L₁.obj Y₁)
    NatTrans.CommShift (liftingIsoApp L₁ L₂ W₁ W₂ F G Y₁) M := by
  let := commShiftObj M L₁ L₂ W₁ W₂ F G (L₁.obj Y₁)
  refine ⟨fun m ↦ ?_⟩
  ext Y₂
  dsimp [liftingIsoApp]
  simp only [commShiftIso_comp_hom_app, commShiftObj_commShiftIso, Iso.app_hom,
    iso_hom_app_app, assoc, ← Functor.map_comp_assoc, Functor.comp_obj,
    Functor.map_id, id_comp, ← Functor.map_comp, ← NatTrans.comp_app, Iso.inv_hom_id,
    Iso.hom_inv_id, NatTrans.id_app, comp_id]

end Obj

end CommShift₂OfLocalization

section

variable [HasShift C₁ M] [HasShift C₂ M] [HasShift D₁ M] [HasShift D₂ M] [HasShift E M]
  [L₁.CommShift M] [L₂.CommShift M] (h : CommShift₂Setup E M) [F.CommShift₂ h]

namespace CommShift₂OfLocalization

omit [HasShift C₁ M] [HasShift C₂ M] [HasShift D₁ M] [HasShift D₂ M] [HasShift E M]
  [L₁.CommShift M] [L₂.CommShift M] [F.CommShift₂ h] [L₁.IsLocalization W₁]
  [L₂.IsLocalization W₂] [W₁.ContainsIdentities] [W₂.ContainsIdentities] in
lemma liftingIso_flip_app_app (Y₁ : C₁) (Y₂ : C₂) :
    ((Lifting₂.iso L₂ L₁ W₂ W₁ F.flip G.flip).hom.app Y₂).app Y₁ =
      ((Lifting₂.iso L₁ L₂ W₁ W₂ F G).hom.app Y₁).app Y₂ := rfl

omit [HasShift C₁ M] [HasShift C₂ M] [HasShift D₁ M] [HasShift D₂ M] [HasShift E M]
  [L₁.CommShift M] [L₂.CommShift M] [F.CommShift₂ h] [L₁.IsLocalization W₁]
  [L₂.IsLocalization W₂] [W₁.ContainsIdentities] [W₂.ContainsIdentities] in
lemma liftingIso_flip_inv_app_app (Y₁ : C₁) (Y₂ : C₂) :
    ((Lifting₂.iso L₂ L₁ W₂ W₁ F.flip G.flip).inv.app Y₂).app Y₁ =
      ((Lifting₂.iso L₁ L₂ W₁ W₂ F G).inv.app Y₁).app Y₂ := rfl

lemma comm_aux_obj (Y₁ : C₁) (Y₂ : C₂) (m n : M) :
    ((iso L₁ L₂ W₁ W₂ F G n).hom.app ((L₁.obj Y₁)⟦m⟧)).app (L₂.obj Y₂) ≫
      (((iso L₂ L₁ W₂ W₁ F.flip G.flip m).hom.app (L₂.obj Y₂)).app (L₁.obj Y₁))⟦n⟧' =
    ((iso L₂ L₁ W₂ W₁ F.flip G.flip m).hom.app ((L₂.obj Y₂)⟦n⟧)).app (L₁.obj Y₁) ≫
      (((iso L₁ L₂ W₁ W₂ F G n).hom.app (L₁.obj Y₁)).app (L₂.obj Y₂))⟦m⟧' ≫
      (shiftComm ((G.obj (L₁.obj Y₁)).obj (L₂.obj Y₂)) m n).inv ≫ (h.ε m n).val.app _ := by
  have nα := congr_app ((iso L₁ L₂ W₁ W₂ F G n).hom.naturality
    ((L₁.commShiftIso m).hom.app Y₁)) (L₂.obj Y₂)
  have nβ := congr_app ((iso L₂ L₁ W₂ W₁ F.flip G.flip m).hom.naturality
    ((L₂.commShiftIso n).hom.app Y₂)) (L₁.obj Y₁)
  dsimp at nα nβ
  rw [← cancel_epi ((G.map ((L₁.commShiftIso m).hom.app Y₁)).app ((L₂.obj Y₂)⟦n⟧)), reassoc_of% nα]
  have nat := (G.map ((L₁.commShiftIso m).hom.app Y₁)).naturality
    ((L₂.commShiftIso n).hom.app Y₂)
  rw [← cancel_epi ((G.obj (L₁.obj (Y₁⟦m⟧))).map ((L₂.commShiftIso n).hom.app Y₂)),
    reassoc_of% nat, reassoc_of% nβ]
  simp only [iso_hom_app_app, liftingIso_flip_app_app, liftingIso_flip_inv_app_app,
    Functor.map_comp, assoc, Functor.flip_obj_map]
  simp only [← Functor.map_comp_assoc, ← NatTrans.comp_app, Iso.hom_inv_id,
    NatTrans.id_app, Functor.map_id, id_comp, ← Functor.map_comp, Functor.comp_obj]
  have hG (X₂ : D₂) : (G.map ((L₁.commShiftIso m).hom.app Y₁)).app X₂ ≫
      (G.map ((L₁.commShiftIso m).inv.app Y₁)).app X₂ = 𝟙 _ := by
    rw [← NatTrans.comp_app, ← G.map_comp, Iso.hom_inv_id_app, G.map_id, NatTrans.id_app]
  simp only [reassoc_of% hG, Iso.inv_hom_id_app_app_assoc, Functor.map_comp]
  congr 1
  rw [F.commShift₂_comm_assoc h Y₁ Y₂ m n]
  have h₁ := (shiftFunctorComm E m n).inv.naturality
    (((Lifting₂.iso L₁ L₂ W₁ W₂ F G).inv.app Y₁).app Y₂)
  have h₂ := (h.ε m n).val.naturality
    ((((Lifting₂.iso L₁ L₂ W₁ W₂ F G).inv.app Y₁).app Y₂)⟦m⟧'⟦n⟧')
  dsimp at h₁ h₂
  rw [← h₂]
  simp only [assoc]
  erw [reassoc_of% h₁]
  rfl

lemma comm_aux_naturality_left {X₁ X₁' : D₁} {X₂ X₂' : D₂} (f₁ : X₁ ⟶ X₁') (f₂ : X₂ ⟶ X₂')
    (m n : M) :
    (((iso L₁ L₂ W₁ W₂ F G n).hom.app (X₁⟦m⟧)).app X₂ ≫
      (((iso L₂ L₁ W₂ W₁ F.flip G.flip m).hom.app X₂).app X₁)⟦n⟧') ≫
      (((G.map f₁).app X₂ ≫ (G.obj X₁').map f₂)⟦m⟧')⟦n⟧' =
    ((G.map (f₁⟦m⟧')).app (X₂⟦n⟧) ≫ (G.obj (X₁'⟦m⟧)).map (f₂⟦n⟧')) ≫
      ((iso L₁ L₂ W₁ W₂ F G n).hom.app (X₁'⟦m⟧)).app X₂' ≫
      (((iso L₂ L₁ W₂ W₁ F.flip G.flip m).hom.app X₂').app X₁')⟦n⟧' := by
  have a₁ := congr_app ((iso L₁ L₂ W₁ W₂ F G n).hom.naturality (f₁⟦m⟧')) X₂
  have a₂ := ((iso L₁ L₂ W₁ W₂ F G n).hom.app (X₁'⟦m⟧)).naturality f₂
  have b₁ := ((iso L₂ L₁ W₂ W₁ F.flip G.flip m).hom.app X₂).naturality f₁
  have b₂ := congr_app ((iso L₂ L₁ W₂ W₁ F.flip G.flip m).hom.naturality f₂) X₁'
  dsimp at a₁ a₂ b₁ b₂
  simp only [assoc]
  rw [reassoc_of% a₂, reassoc_of% a₁]
  simp only [← Functor.map_comp, b₂, reassoc_of% b₁]

lemma comm_aux_naturality_right {X₁ X₁' : D₁} {X₂ X₂' : D₂} (f₁ : X₁ ⟶ X₁') (f₂ : X₂ ⟶ X₂')
    (m n : M) :
    (((iso L₂ L₁ W₂ W₁ F.flip G.flip m).hom.app (X₂⟦n⟧)).app X₁ ≫
      (((iso L₁ L₂ W₁ W₂ F G n).hom.app X₁).app X₂)⟦m⟧' ≫
      (shiftComm ((G.obj X₁).obj X₂) m n).inv ≫ (h.ε m n).val.app _) ≫
      (((G.map f₁).app X₂ ≫ (G.obj X₁').map f₂)⟦m⟧')⟦n⟧' =
    ((G.map (f₁⟦m⟧')).app (X₂⟦n⟧) ≫ (G.obj (X₁'⟦m⟧)).map (f₂⟦n⟧')) ≫
      ((iso L₂ L₁ W₂ W₁ F.flip G.flip m).hom.app (X₂'⟦n⟧)).app X₁' ≫
      (((iso L₁ L₂ W₁ W₂ F G n).hom.app X₁').app X₂')⟦m⟧' ≫
      (shiftComm ((G.obj X₁').obj X₂') m n).inv ≫ (h.ε m n).val.app _ := by
  have a₁ := congr_app ((iso L₁ L₂ W₁ W₂ F G n).hom.naturality f₁) X₂
  have a₂ := ((iso L₁ L₂ W₁ W₂ F G n).hom.app X₁').naturality f₂
  have b₁ := ((iso L₂ L₁ W₂ W₁ F.flip G.flip m).hom.app (X₂⟦n⟧)).naturality f₁
  have b₂ := congr_app ((iso L₂ L₁ W₂ W₁ F.flip G.flip m).hom.naturality (f₂⟦n⟧')) X₁'
  have c := (shiftFunctorComm E m n).inv.naturality ((G.map f₁).app X₂ ≫ (G.obj X₁').map f₂)
  have e := (h.ε m n).val.naturality
    ((((G.map f₁).app X₂ ≫ (G.obj X₁').map f₂)⟦m⟧')⟦n⟧')
  dsimp at a₁ a₂ b₁ b₂ c e
  simp only [assoc]
  rw [reassoc_of% b₂, reassoc_of% b₁, ← Functor.map_comp_assoc,
    ← Functor.map_comp_assoc]
  simp only [assoc]
  rw [a₂, reassoc_of% a₁, ← e]
  erw [← reassoc_of% c]
  simp only [Functor.map_comp, assoc]
  rfl

end CommShift₂OfLocalization

open CommShift₂OfLocalization in
@[instance_reducible]
noncomputable def commShift₂OfLocalization : G.CommShift₂ h where
  commShiftObj X₁ := commShiftObj M L₁ L₂ W₁ W₂ F G X₁
  commShift_map f := commShift_map L₁ L₂ W₁ W₂ F G f
  commShiftFlipObj X₂ := commShiftObj M L₂ L₁ W₂ W₁ F.flip G.flip X₂
  commShift_flip_map g := commShift_map L₂ L₁ W₂ W₁ F.flip G.flip g
  comm X₁ X₂ m n := by
    have := Localization.essSurj L₁ W₁
    have := Localization.essSurj L₂ W₂
    let e₁ := L₁.objObjPreimageIso X₁
    let e₂ := L₂.objObjPreimageIso X₂
    change ((iso L₁ L₂ W₁ W₂ F G n).hom.app (X₁⟦m⟧)).app X₂ ≫
      (((iso L₂ L₁ W₂ W₁ F.flip G.flip m).hom.app X₂).app X₁)⟦n⟧' =
      ((iso L₂ L₁ W₂ W₁ F.flip G.flip m).hom.app (X₂⟦n⟧)).app X₁ ≫
      (((iso L₁ L₂ W₁ W₂ F G n).hom.app X₁).app X₂)⟦m⟧' ≫
      (shiftComm ((G.obj X₁).obj X₂) m n).inv ≫ (h.ε m n).val.app _
    rw [← cancel_mono ((((G.map e₁.inv).app X₂ ≫ (G.obj _).map e₂.inv)⟦m⟧')⟦n⟧'),
      comm_aux_naturality_left, comm_aux_naturality_right, assoc, assoc,
      comm_aux_obj L₁ L₂ W₁ W₂ F G h]

end

end Functor

end CategoryTheory
end
end

/-! ### WeilConjectures.Mathlib.CategoryTheory.Shift.CommShiftTwo -/
section
section

namespace CategoryTheory

open Category

variable {C₁ C₂ D D' : Type*} [Category* C₁] [Category* C₂] [Category* D] [Category* D']
  [HasShift C₁ ℤ] [HasShift C₂ ℤ] [Preadditive D] [Preadditive D'] [HasShift D ℤ]
  [HasShift D' ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [∀ n : ℤ, (shiftFunctor D' n).Additive]

namespace Functor

namespace CommShift₂

set_option backward.isDefEq.respectTransparency false in
@[instance_reducible]
noncomputable def postcompInt (G : C₁ ⥤ C₂ ⥤ D) [G.CommShift₂Int] (H : D ⥤ D')
    [H.CommShift ℤ] [H.Additive] :
    (G ⋙ (whiskeringRight _ _ _).obj H).CommShift₂Int where
  commShiftObj X₁ := CommShift.comp (G.obj X₁) H
  commShift_map f := inferInstanceAs (NatTrans.CommShift (whiskerRight (G.map f) H) ℤ)
  commShiftFlipObj X₂ := CommShift.comp (G.flip.obj X₂) H
  commShift_flip_map g := inferInstanceAs (NatTrans.CommShift (whiskerRight (G.flip.map g) H) ℤ)
  comm X₁ X₂ m n := by
    have h := H.congr_map (G.commShift₂_comm .int X₁ X₂ m n)
    dsimp at h ⊢
    simp only [Functor.map_comp, commShiftIso_comp_hom_app, CommShift₂Setup.int_ε] at h ⊢
    erw [commShiftIso_comp_hom_app (G.flip.obj X₂) H,
      commShiftIso_comp_hom_app (G.flip.obj (X₂⟦n⟧)) H]
    dsimp
    simp only [CatCenter.app_neg_one_zpow, Functor.map_units_smul, Functor.map_id] at h ⊢
    simp only [Functor.map_comp, assoc]
    rw [← H.commShiftIso_hom_naturality_assoc, reassoc_of% h]
    congr 1
    rw [← H.commShiftIso_hom_naturality_assoc]
    congr 1
    simp only [Units.smul_def, Preadditive.zsmul_comp, Preadditive.comp_zsmul, id_comp, comp_id]
    congr 1
    rw [← cancel_epi (H.map ((shiftFunctorComm D m n).hom.app _)), ← H.map_comp_assoc,
      Iso.hom_inv_id_app, H.map_id, id_comp, H.map_shiftFunctorComm_hom_app]
    simp only [assoc, Iso.inv_hom_id_app_assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id_app,
      Functor.comp_obj, Functor.map_id, id_comp, Iso.hom_inv_id_app, comp_id]

end CommShift₂

end Functor

end CategoryTheory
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

namespace CategoryTheory

open MonoidalCategory

variable {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]

end CategoryTheory
end
end

/-! ### WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.Defs -/
section
section

open CategoryTheory Abelian Limits

variable {C H : Type*} [Category C] [Abelian C] [Category H]

namespace HomotopyCategory

namespace KInjectives

variable [HasKInjectiveResolutions C]

section

variable (F : HomotopyCategory C (ComplexShape.up ℤ) ⥤ H)

variable [HasDerivedCategory C] (F' : DerivedCategory C ⥤ H)
  (α : F ⟶ DerivedCategory.Qh ⋙ F')
  [F'.IsRightDerivedFunctor α (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))]

end

end KInjectives

end HomotopyCategory

namespace CategoryTheory

namespace Functor

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]
  (F : C ⥤ D) [F.Additive] [HasKInjectiveResolutions C]

end Functor

end CategoryTheory
end
end

/-! ### WeilConjectures.Mathlib.CategoryTheory.Monoidal.Braided.Basic -/
section
section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Adjunction

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]
  {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [F.Braided] [G.LaxMonoidal] [adj.IsMonoidal]

section

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]
  {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [F.Braided]

end

section LeftAdjoint

open MonoidalCategory

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Monoidal] [G.LaxBraided]

end LeftAdjoint

end CategoryTheory.Adjunction

namespace CategoryTheory.BraidedCategory

open Limits MonoidalCategory

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {J : Type*} [Category* J]

instance preservesColimitsOfShape_flip_curriedTensor_obj
    [∀ X : C, PreservesColimitsOfShape J (tensorLeft X)] (X : C) :
    PreservesColimitsOfShape J ((curriedTensor C).flip.obj X) :=
  preservesColimitsOfShape_of_natIso (tensorLeftIsoTensorRight X)

end CategoryTheory.BraidedCategory

namespace CategoryTheory.MonoidalCategory

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]

end CategoryTheory.MonoidalCategory
end
end

/-! ### WeilConjectures.CategoryTheory.DerivedCategory.Monoidal.Shift -/
section
section

open CategoryTheory Limits MonoidalCategory

universe w v u s

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ (X₁ X₂ : GradedObject ℤ C), X₁.HasTensor X₂]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [(HomotopyCategory.quasiIso C
    (ComplexShape.up ℤ)).localizerMorphismKFlat.IsLeftDerivabilityStructure]

lemma exists_kFlat_iso (K : DerivedCategory C) :
    ∃ (P : HomotopyCategory C (ComplexShape.up ℤ)),
      (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)).kFlat P ∧
        Nonempty (Qh.obj P ≅ K) := by
  have R : (HomotopyCategory.quasiIso C
    (ComplexShape.up ℤ)).localizerMorphismKFlat.LeftResolution (Qh.objPreimage K) :=
    Classical.arbitrary _
  have := Localization.inverts Qh (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)) _ R.hw
  exact ⟨R.X₁.obj, R.X₁.property, ⟨asIso (Qh.map R.w) ≪≫ Qh.objObjPreimageIso K⟩⟩

variable (P : HomotopyCategory C (ComplexShape.up ℤ))

noncomputable def tensorLeftCounit :
    Qh ⋙ (curriedTensor _).obj (Qh.obj P) ⟶ (curriedTensor _).obj P ⋙ Qh :=
  Functor.bifunctorCounit₁ (Functor.LaxMonoidal.μNatTrans Qh) P

noncomputable def tensorRightCounit :
    Qh ⋙ (curriedTensor _).flip.obj (Qh.obj P) ⟶ (curriedTensor _).flip.obj P ⋙ Qh :=
  Functor.bifunctorCounit₂ (Functor.LaxMonoidal.μNatTrans Qh) P

lemma isIso_tensorLeftCounit (hP : (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)).kFlat P) :
    IsIso (tensorLeftCounit P) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro Z
  exact DerivedMonoidal.isIso_counit_app_app_of_kFlat_left Qh _ P Z hP

lemma isIso_tensorRightCounit (hP : (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)).kFlat P) :
    IsIso (tensorRightCounit P) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro Z
  exact DerivedMonoidal.isIso_counit_app_app_of_kFlat_right Qh _ Z P hP

@[instance_reducible]
noncomputable def commShiftTensorLeftQhObj
    (hP : (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)).kFlat P) :
    ((curriedTensor (DerivedCategory C)).obj (Qh.obj P)).CommShift ℤ :=
  have := isIso_tensorLeftCounit P hP
  letI : Localization.Lifting Qh (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))
      ((curriedTensor _).obj P ⋙ Qh) ((curriedTensor _).obj (Qh.obj P)) :=
    ⟨asIso (tensorLeftCounit P)⟩
  Functor.commShiftOfLocalization Qh (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)) ℤ
    ((curriedTensor _).obj P ⋙ Qh) _

@[instance_reducible]
noncomputable def commShiftTensorRightQhObj
    (hP : (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)).kFlat P) :
    ((curriedTensor (DerivedCategory C)).flip.obj (Qh.obj P)).CommShift ℤ :=
  have := isIso_tensorRightCounit P hP
  letI : Localization.Lifting Qh (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))
      ((curriedTensor _).flip.obj P ⋙ Qh) ((curriedTensor _).flip.obj (Qh.obj P)) :=
    ⟨asIso (tensorRightCounit P)⟩
  Functor.commShiftOfLocalization Qh (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)) ℤ
    ((curriedTensor _).flip.obj P ⋙ Qh) _

lemma isTriangulated_tensorRightQhObj
    (hP : (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)).kFlat P) :
    letI := commShiftTensorRightQhObj P hP
    ((curriedTensor (DerivedCategory C)).flip.obj (Qh.obj P)).IsTriangulated := by
  let := commShiftTensorRightQhObj P hP
  have := isIso_tensorRightCounit P hP
  let : Localization.Lifting Qh (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))
      ((curriedTensor _).flip.obj P ⋙ Qh) ((curriedTensor _).flip.obj (Qh.obj P)) :=
    ⟨asIso (tensorRightCounit P)⟩
  have := Localization.essSurj_mapArrow Qh (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))
  exact Functor.isTriangulated_of_precomp_iso
    (Localization.Lifting.iso Qh (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))
      ((curriedTensor _).flip.obj P ⋙ Qh) ((curriedTensor _).flip.obj (Qh.obj P)))

lemma isTriangulated_tensorLeftQhObj
    (hP : (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)).kFlat P) :
    letI := commShiftTensorLeftQhObj P hP
    ((curriedTensor (DerivedCategory C)).obj (Qh.obj P)).IsTriangulated := by
  let := commShiftTensorLeftQhObj P hP
  have := isIso_tensorLeftCounit P hP
  let : Localization.Lifting Qh (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))
      ((curriedTensor _).obj P ⋙ Qh) ((curriedTensor _).obj (Qh.obj P)) :=
    ⟨asIso (tensorLeftCounit P)⟩
  have := Localization.essSurj_mapArrow Qh (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))
  exact Functor.isTriangulated_of_precomp_iso
    (Localization.Lifting.iso Qh (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))
      ((curriedTensor _).obj P ⋙ Qh) ((curriedTensor _).obj (Qh.obj P)))

end DerivedCategory

namespace DerivedCategory

section GrothendieckAbelian

variable (C : Type u) [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{s} C]
  [HasDerivedCategory.{w} C]
  [MonoidalCategory C] [MonoidalClosed C] [MonoidalPreadditive C] [BraidedCategory C]
  [Abelian.HasFunctorialFlatResolution C]

local instance localInstance_Shift_1 : HasColimitsOfSize.{0, 0} C := hasColimitsOfSizeShrink C

instance isLocalizedEquivalence_localizerMorphismKFlat :
    (HomologicalComplex.quasiIso C (.up ℤ)).localizerMorphismKFlat.IsLocalizedEquivalence := by
  let Λ : Abelian.LeftResolution (ObjectProperty.flat.ι : _ ⥤ C) := Classical.arbitrary _
  exact LocalizerMorphism.isLocalizedEquivalence_of_functorial_left_resolutions _
    (Λ.reduced.kFlatResolutionNatTrans ObjectProperty.flat.essImage_ι_le)
    (fun _ ↦ by rw [HomologicalComplex.mem_quasiIso_iff]; dsimp; infer_instance) rfl

variable [Qh.HasDerivedMonoidalCategory (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))]

namespace TensorCommShift₂

noncomputable abbrev L : CochainComplex C ℤ ⥤ DerivedCategory C :=
  HomotopyCategory.quotient C (.up ℤ) ⋙ Qh

instance : (L C).IsLocalization (HomologicalComplex.quasiIso C (.up ℤ)) :=
  Functor.IsLocalization.of_iso _ (quotientCompQhIso C).symm

noncomputable abbrev LKFlat : CochainComplex.KFlat C ⥤ DerivedCategory C :=
  CochainComplex.ιKFlat C ⋙ L C

instance : (LKFlat C).IsLocalization (HomologicalComplex.quasiIso C (.up ℤ)).WKFlat :=
  inferInstanceAs (((HomologicalComplex.quasiIso C (.up ℤ)).localizerMorphismKFlat.functor ⋙
    L C).IsLocalization _)

noncomputable instance : (curriedTensor (CochainComplex C ℤ)).CommShift₂Int :=
  inferInstanceAs ((curriedTensor C).map₂CochainComplex.CommShift₂Int)

noncomputable abbrev F : CochainComplex.KFlat C ⥤ CochainComplex C ℤ ⥤ DerivedCategory C :=
  (CochainComplex.ιKFlat C ⋙ curriedTensor (CochainComplex C ℤ)) ⋙
    (Functor.whiskeringRight _ _ _).obj (L C)

noncomputable instance : (F C).CommShift₂Int := Functor.CommShift₂.postcompInt _ _

noncomputable def liftingIsoHom :
    (((Functor.whiskeringLeft₂ _).obj (LKFlat C)).obj (L C)).obj
      (curriedTensor (DerivedCategory C)) ⟶ F C :=
  (((Functor.whiskeringLeft₂ (DerivedCategory C)).obj
    (CochainComplex.ιKFlat C ⋙ HomotopyCategory.quotient C _)).obj
      (HomotopyCategory.quotient C _)).map (Functor.LaxMonoidal.μNatTrans Qh)

instance : IsIso (liftingIsoHom C) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro P
  rw [NatTrans.isIso_iff_isIso_app]
  intro K
  exact DerivedMonoidal.isIso_counit_app_app_of_kFlat_left Qh _ _ _
    ((HomotopyCategory.kFlat_quotient_obj_iff _).2 P.2)

noncomputable instance lifting :
    Localization.Lifting₂ (LKFlat C) (L C) (HomologicalComplex.quasiIso C (.up ℤ)).WKFlat
      (HomologicalComplex.quasiIso C (.up ℤ)) (F C) (curriedTensor (DerivedCategory C)) where
  iso := asIso (liftingIsoHom C)

end TensorCommShift₂

open TensorCommShift₂ in
noncomputable instance commShift₂CurriedTensor :
    (curriedTensor (DerivedCategory C)).CommShift₂Int :=
  Functor.commShift₂OfLocalization (LKFlat C) (L C) (HomologicalComplex.quasiIso C (.up ℤ)).WKFlat
    (HomologicalComplex.quasiIso C (.up ℤ)) (F C) _ .int

noncomputable instance commShiftTensorLeft (K : DerivedCategory C) :
    ((curriedTensor (DerivedCategory C)).obj K).CommShift ℤ :=
  Functor.CommShift₂.commShiftObj (h := .int) K

noncomputable instance commShiftTensorRight (K : DerivedCategory C) :
    ((curriedTensor (DerivedCategory C)).flip.obj K).CommShift ℤ :=
  Functor.CommShift₂.commShiftFlipObj (h := .int) K

open TensorCommShift₂ in
lemma commShiftTensorLeft_eq (P : CochainComplex.KFlat C) :
    commShiftTensorLeft C ((LKFlat C).obj P) =
      commShiftTensorLeftQhObj ((HomotopyCategory.quotient C _).obj P.obj)
        ((HomotopyCategory.kFlat_quotient_obj_iff _).2 P.2) := by
  have hP := (HomotopyCategory.kFlat_quotient_obj_iff _).2 P.2
  refine Functor.CommShift.eq_of_natTransCommShift (L C) (HomologicalComplex.quasiIso C (.up ℤ))
    _ _ ((Localization.Lifting₂.iso (LKFlat C) (L C) _ _ (F C)
      (curriedTensor (DerivedCategory C))).app P)
    (Functor.CommShift₂OfLocalization.commShift_liftingIsoApp (LKFlat C) (L C) _ _ (F C) _ P) ?_
  let := commShiftTensorLeftQhObj ((HomotopyCategory.quotient C _).obj P.obj) hP
  have := isIso_tensorLeftCounit ((HomotopyCategory.quotient C _).obj P.obj) hP
  let : Localization.Lifting Qh (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))
      ((curriedTensor _).obj ((HomotopyCategory.quotient C _).obj P.obj) ⋙ Qh)
      ((curriedTensor _).obj (Qh.obj ((HomotopyCategory.quotient C _).obj P.obj))) :=
    ⟨asIso (tensorLeftCounit _)⟩
  have h := NatTrans.commShift_iso_hom_of_localization Qh (HomotopyCategory.quasiIso C (.up ℤ)) ℤ
    ((curriedTensor _).obj ((HomotopyCategory.quotient C _).obj P.obj) ⋙ Qh)
    ((curriedTensor (DerivedCategory C)).obj
      (Qh.obj ((HomotopyCategory.quotient C _).obj P.obj)))
  have : NatTrans.CommShift (tensorLeftCounit ((HomotopyCategory.quotient C _).obj P.obj)) ℤ :=
    h
  change NatTrans.CommShift (F₁ := L C ⋙ (curriedTensor _).obj
    (Qh.obj ((HomotopyCategory.quotient C _).obj P.obj)))
    (Functor.CommShift₂OfLocalization.liftingIsoApp (LKFlat C) (L C)
    (HomologicalComplex.quasiIso C (.up ℤ)).WKFlat (HomologicalComplex.quasiIso C (.up ℤ)) (F C)
    (curriedTensor (DerivedCategory C)) P) ℤ
  have eq : (Functor.CommShift₂OfLocalization.liftingIsoApp (LKFlat C) (L C)
      (HomologicalComplex.quasiIso C (.up ℤ)).WKFlat (HomologicalComplex.quasiIso C (.up ℤ)) (F C)
      (curriedTensor (DerivedCategory C)) P : L C ⋙ (curriedTensor _).obj
        (Qh.obj ((HomotopyCategory.quotient C _).obj P.obj)) ⟶ _) =
      (Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft (HomotopyCategory.quotient C _)
          (tensorLeftCounit ((HomotopyCategory.quotient C _).obj P.obj)) ≫
        (Functor.associator _ _ _).inv ≫
        Functor.whiskerRight ((curriedTensor C).quotientCompBifunctorMapHomotopyObjIso
          (.up ℤ) (.up ℤ) (.up ℤ) P.obj).hom Qh ≫
        (Functor.associator _ _ _).hom := by
    rw [show ((curriedTensor C).quotientCompBifunctorMapHomotopyObjIso
      (.up ℤ) (.up ℤ) (.up ℤ) P.obj).hom = 𝟙 _ from rfl, Functor.whiskerRight_id']
    ext K
    dsimp
    simp only [Category.id_comp, Category.comp_id]
    exact (Category.comp_id ((tensorLeftCounit ((HomotopyCategory.quotient C _).obj P.obj)).app
      ((HomotopyCategory.quotient C _).obj K))).symm
  rw [eq]
  infer_instance

open TensorCommShift₂ in
lemma commShiftTensorRight_eq (P : CochainComplex.KFlat C) :
    commShiftTensorRight C ((LKFlat C).obj P) =
      commShiftTensorRightQhObj ((HomotopyCategory.quotient C _).obj P.obj)
        ((HomotopyCategory.kFlat_quotient_obj_iff _).2 P.2) := by
  have hP := (HomotopyCategory.kFlat_quotient_obj_iff _).2 P.2
  refine Functor.CommShift.eq_of_natTransCommShift (LKFlat C)
    (HomologicalComplex.quasiIso C (.up ℤ)).WKFlat _ _
    ((Localization.Lifting₂.iso (L C) (LKFlat C) _ _ (F C).flip
      (curriedTensor (DerivedCategory C)).flip).app P.obj)
    (Functor.CommShift₂OfLocalization.commShift_liftingIsoApp (L C) (LKFlat C) _ _ (F C).flip _
      P.obj) ?_
  let := commShiftTensorRightQhObj ((HomotopyCategory.quotient C _).obj P.obj) hP
  have := isIso_tensorRightCounit ((HomotopyCategory.quotient C _).obj P.obj) hP
  let : Localization.Lifting Qh (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))
      ((curriedTensor _).flip.obj ((HomotopyCategory.quotient C _).obj P.obj) ⋙ Qh)
      ((curriedTensor _).flip.obj (Qh.obj ((HomotopyCategory.quotient C _).obj P.obj))) :=
    ⟨asIso (tensorRightCounit _)⟩
  have h := NatTrans.commShift_iso_hom_of_localization Qh (HomotopyCategory.quasiIso C (.up ℤ)) ℤ
    ((curriedTensor _).flip.obj ((HomotopyCategory.quotient C _).obj P.obj) ⋙ Qh)
    ((curriedTensor (DerivedCategory C)).flip.obj
      (Qh.obj ((HomotopyCategory.quotient C _).obj P.obj)))
  have : NatTrans.CommShift (tensorRightCounit ((HomotopyCategory.quotient C _).obj P.obj)) ℤ :=
    h
  change NatTrans.CommShift (F₁ := LKFlat C ⋙ (curriedTensor _).flip.obj
    (Qh.obj ((HomotopyCategory.quotient C _).obj P.obj)))
    (Functor.CommShift₂OfLocalization.liftingIsoApp (L C) (LKFlat C)
    (HomologicalComplex.quasiIso C (.up ℤ)) (HomologicalComplex.quasiIso C (.up ℤ)).WKFlat
    (F C).flip (curriedTensor (DerivedCategory C)).flip P.obj) ℤ
  have eq : (Functor.CommShift₂OfLocalization.liftingIsoApp (L C) (LKFlat C)
      (HomologicalComplex.quasiIso C (.up ℤ)) (HomologicalComplex.quasiIso C (.up ℤ)).WKFlat
      (F C).flip (curriedTensor (DerivedCategory C)).flip P.obj : LKFlat C ⋙
        (curriedTensor _).flip.obj (Qh.obj ((HomotopyCategory.quotient C _).obj P.obj)) ⟶ _) =
      (Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft (CochainComplex.ιKFlat C) ((Functor.associator _ _ _).hom ≫
          Functor.whiskerLeft (HomotopyCategory.quotient C _)
            (tensorRightCounit ((HomotopyCategory.quotient C _).obj P.obj)) ≫
          (Functor.associator _ _ _).inv ≫
          Functor.whiskerRight ((curriedTensor C).quotientCompBifunctorMapHomotopyFlipObjIso
            (.up ℤ) (.up ℤ) (.up ℤ) P.obj).hom Qh ≫
          (Functor.associator _ _ _).hom) ≫
        (Functor.associator _ _ _).inv := by
    rw [show ((curriedTensor C).quotientCompBifunctorMapHomotopyFlipObjIso
      (.up ℤ) (.up ℤ) (.up ℤ) P.obj).hom = 𝟙 _ from rfl, Functor.whiskerRight_id']
    ext K
    dsimp
    simp only [Category.id_comp, Category.comp_id]
    exact (Category.comp_id ((tensorRightCounit ((HomotopyCategory.quotient C _).obj P.obj)).app
      ((HomotopyCategory.quotient C _).obj K.obj))).symm
  rw [eq]
  infer_instance

open TensorCommShift₂ in
instance isTriangulated_tensorLeft (K : DerivedCategory C) :
    ((curriedTensor (DerivedCategory C)).obj K).IsTriangulated := by
  have := Localization.essSurj (LKFlat C) (HomologicalComplex.quasiIso C (.up ℤ)).WKFlat
  let P := (LKFlat C).objPreimage K
  have hP : ((curriedTensor (DerivedCategory C)).obj ((LKFlat C).obj P)).IsTriangulated := by
    have h := isTriangulated_tensorLeftQhObj ((HomotopyCategory.quotient C _).obj P.obj)
      ((HomotopyCategory.kFlat_quotient_obj_iff _).2 P.2)
    rw [← commShiftTensorLeft_eq] at h
    exact h
  have : NatTrans.CommShift ((curriedTensor (DerivedCategory C)).mapIso
      ((LKFlat C).objObjPreimageIso K)).hom ℤ :=
    Functor.CommShift₂.commShift_map (G := curriedTensor (DerivedCategory C)) (h := .int) _
  exact Functor.isTriangulated_of_iso
    ((curriedTensor (DerivedCategory C)).mapIso ((LKFlat C).objObjPreimageIso K))

open TensorCommShift₂ in
instance isTriangulated_tensorRight (K : DerivedCategory C) :
    ((curriedTensor (DerivedCategory C)).flip.obj K).IsTriangulated := by
  have := Localization.essSurj (LKFlat C) (HomologicalComplex.quasiIso C (.up ℤ)).WKFlat
  let P := (LKFlat C).objPreimage K
  have hP : ((curriedTensor (DerivedCategory C)).flip.obj ((LKFlat C).obj P)).IsTriangulated := by
    have h := isTriangulated_tensorRightQhObj ((HomotopyCategory.quotient C _).obj P.obj)
      ((HomotopyCategory.kFlat_quotient_obj_iff _).2 P.2)
    rw [← commShiftTensorRight_eq] at h
    exact h
  have : NatTrans.CommShift ((curriedTensor (DerivedCategory C)).flip.mapIso
      ((LKFlat C).objObjPreimageIso K)).hom ℤ :=
    Functor.CommShift₂.commShift_flip_map (G := curriedTensor (DerivedCategory C)) (h := .int) _
  exact Functor.isTriangulated_of_iso
    ((curriedTensor (DerivedCategory C)).flip.mapIso ((LKFlat C).objObjPreimageIso K))

end GrothendieckAbelian

end DerivedCategory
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
    Qh.HasDerivedMonoidalCategory (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) := by
  have (X : A) : PreservesColimitsOfShape ℤ ((curriedTensor A).flip.obj X) :=
    preservesColimitsOfShape_of_natIso (F := tensorLeft X)
      (NatIso.ofComponents (fun Y ↦ β_ X Y) (by intros; simp [curriedTensor]))
  exact ((HomotopyCategory.quasiIso A (ComplexShape.up ℤ)).kFlat_derivesMonoidal
    Qh).hasDerivedMonoidalCategory

variable {A} [Abelian.HasFunctorialFlatResolution A]

lemma additive_tensorLeft (K : DerivedCategory A) :
    ((curriedTensor (DerivedCategory A)).obj K).Additive := by
  obtain ⟨P, hP, ⟨e⟩⟩ := exists_kFlat_iso K
  have := isIso_tensorLeftCounit P hP
  have : (Qh ⋙ (curriedTensor (DerivedCategory A)).obj (Qh.obj P)).Additive :=
    Functor.additive_of_iso (asIso (tensorLeftCounit P)).symm
  have : ((curriedTensor (DerivedCategory A)).obj (Qh.obj P)).Additive :=
    (Localization.functor_additive_iff Qh (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))
      _).2 this
  exact Functor.additive_of_iso ((curriedTensor _).mapIso e)

lemma additive_tensorRight (K : DerivedCategory A) :
    ((curriedTensor (DerivedCategory A)).flip.obj K).Additive := by
  obtain ⟨P, hP, ⟨e⟩⟩ := exists_kFlat_iso K
  have := isIso_tensorRightCounit P hP
  have : (Qh ⋙ (curriedTensor (DerivedCategory A)).flip.obj (Qh.obj P)).Additive :=
    Functor.additive_of_iso (asIso (tensorRightCounit P)).symm
  have : ((curriedTensor (DerivedCategory A)).flip.obj (Qh.obj P)).Additive :=
    (Localization.functor_additive_iff Qh (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))
      _).2 this
  exact Functor.additive_of_iso ((curriedTensor _).flip.mapIso e)

instance monoidalPreadditive : MonoidalPreadditive (DerivedCategory A) where
  whiskerLeft_zero {K _ _} := by
    have := additive_tensorLeft K
    exact ((curriedTensor (DerivedCategory A)).obj K).map_zero _ _
  zero_whiskerRight {K _ _} := by
    have := additive_tensorRight K
    exact ((curriedTensor (DerivedCategory A)).flip.obj K).map_zero _ _
  whiskerLeft_add {K _ _} _ _ := by
    have := additive_tensorLeft K
    exact ((curriedTensor (DerivedCategory A)).obj K).map_add
  add_whiskerRight {K _ _} _ _ := by
    have := additive_tensorRight K
    exact ((curriedTensor (DerivedCategory A)).flip.obj K).map_add

variable (Λ : Type*) [Ring Λ] [Linear Λ A] [MonoidalLinear Λ A]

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

/-! ### WeilConjectures.Mathlib.CategoryTheory.Sites.LeftExact -/
section
section

open CategoryTheory Limits Opposite

universe s t w v u

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

noncomputable section

namespace CategoryTheory.GrothendieckTopology

variable {D : Type w} [Category.{t} D]
variable [∀ (P : Cᵒᵖ ⥤ D) (X : C) (S : J.Cover X), HasMultiequalizer (S.index P)]
variable [∀ X : C, HasColimitsOfShape (J.Cover X)ᵒᵖ D]

set_option backward.isDefEq.respectTransparency false in
def liftToPlusObjLimitObj' {K : Type s} [SmallCategory K] [HasLimitsOfShape K D]
    [∀ X : C, PreservesLimitsOfShape K (colim (J := (J.Cover X)ᵒᵖ) (C := D))]
    (F : K ⥤ Cᵒᵖ ⥤ D) (X : C)
    (S : Cone (F ⋙ J.plusFunctor D ⋙ (evaluation Cᵒᵖ D).obj (op X))) :
    S.pt ⟶ (J.plusObj (limit F)).obj (op X) :=
  let F' := F ⋙ J.diagramFunctor D X
  let e := colimitLimitIso (F ⋙ J.diagramFunctor D X)
  let t : J.diagram (limit F) X ≅ limit (F ⋙ J.diagramFunctor D X) :=
    (isLimitOfPreserves (J.diagramFunctor D X) (limit.isLimit F)).conePointUniqueUpToIso
      (limit.isLimit _)
  let p : (J.plusObj (limit F)).obj (op X) ≅ colimit (limit (F ⋙ J.diagramFunctor D X)) :=
    HasColimit.isoOfNatIso t
  let s :
    colimit (F ⋙ J.diagramFunctor D X).flip ≅ F ⋙ J.plusFunctor D ⋙ (evaluation Cᵒᵖ D).obj (op X) :=
    NatIso.ofComponents (fun k => colimitObjIsoColimitCompEvaluation _ k)
      (by
        intro i j f
        rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq]
        refine colimit.hom_ext (fun w => ?_)
        dsimp [plusMap]
        erw [colimit.ι_map_assoc,
          colimitObjIsoColimitCompEvaluation_ι_inv (F ⋙ J.diagramFunctor D X).flip w j,
          colimitObjIsoColimitCompEvaluation_ι_inv_assoc (F ⋙ J.diagramFunctor D X).flip w i]
        rw [← (colimit.ι (F ⋙ J.diagramFunctor D X).flip w).naturality]
        rfl)
  limit.lift _ S ≫ (HasLimit.isoOfNatIso s.symm).hom ≫ e.inv ≫ p.inv

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem liftToPlusObjLimitObj'_fac {K : Type s} [SmallCategory K] [HasLimitsOfShape K D]
    [∀ X : C, PreservesLimitsOfShape K (colim (J := (J.Cover X)ᵒᵖ) (C := D))]
    (F : K ⥤ Cᵒᵖ ⥤ D) (X : C)
    (S : Cone (F ⋙ J.plusFunctor D ⋙ (evaluation Cᵒᵖ D).obj (op X))) (k) :
    liftToPlusObjLimitObj' F X S ≫ (J.plusMap (limit.π F k)).app (op X) = S.π.app k := by
  dsimp only [liftToPlusObjLimitObj']
  rw [← (limit.isLimit (F ⋙ J.plusFunctor D ⋙ (evaluation Cᵒᵖ D).obj (op X))).fac S k,
    Category.assoc]
  congr 1
  dsimp
  rw [Category.assoc, Category.assoc, ← Iso.eq_inv_comp, Iso.inv_comp_eq, Iso.inv_comp_eq]
  refine colimit.hom_ext (fun j => ?_)
  dsimp [plusMap]
  simp only [HasColimit.isoOfNatIso_ι_hom_assoc, ι_colimMap]
  dsimp [IsLimit.conePointUniqueUpToIso, HasLimit.isoOfNatIso, IsLimit.map]
  rw [limit.lift_π]
  dsimp
  rw [ι_colimitLimitIso_limit_π_assoc]
  simp_rw [← Category.assoc, ← NatTrans.comp_app]
  rw [limit.lift_π, Category.assoc]
  congr 1
  rw [← Iso.comp_inv_eq]
  erw [colimit.ι_desc]
  rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
instance preservesLimitsOfShape_plusFunctor'
    (K : Type t) [SmallCategory K] [HasLimitsOfShape K D]
    [∀ X : C, PreservesLimitsOfShape K (colim (J := (J.Cover X)ᵒᵖ) (C := D))] :
    PreservesLimitsOfShape K (J.plusFunctor D) := by
  constructor; intro F; apply preservesLimit_of_evaluation; intro X
  apply preservesLimit_of_preserves_limit_cone (limit.isLimit F)
  refine ⟨fun S => liftToPlusObjLimitObj' F X.unop S, ?_, ?_⟩
  · intro S k
    apply liftToPlusObjLimitObj'_fac
  · intro S m hm
    dsimp [liftToPlusObjLimitObj']
    simp_rw [← Category.assoc, Iso.eq_comp_inv, ← Iso.comp_inv_eq]
    refine limit.hom_ext (fun k => ?_)
    simp only [limit.lift_π, Category.assoc, ← hm]
    congr 1
    refine colimit.hom_ext (fun k => ?_)
    dsimp [plusMap, plusObj]
    erw [colimit.ι_map, colimit.ι_desc_assoc, limit.lift_π]
    conv_lhs => dsimp
    simp only [Category.assoc]
    rw [ι_colimitLimitIso_limit_π_assoc]
    simp only [colimitObjIsoColimitCompEvaluation_ι_app_hom]
    conv_lhs =>
      dsimp [IsLimit.conePointUniqueUpToIso]
    rw [← Category.assoc, ← NatTrans.comp_app, limit.lift_π]
    rfl

instance preservesFiniteLimits_plusFunctor' [HasFiniteLimits D]
    [∀ X : C, HasExactColimitsOfShape (J.Cover X)ᵒᵖ D] :
    PreservesFiniteLimits (J.plusFunctor D) := by
  have (X : C) : PreservesFiniteLimits (colim (J := (J.Cover X)ᵒᵖ) (C := D)) :=
    HasExactColimitsOfShape.preservesFiniteLimits
  apply preservesFiniteLimits_of_preservesFiniteLimitsOfSize.{t}
  intro K _ _
  apply preservesLimitsOfShape_plusFunctor'

section IsGrothendieckAbelian

end IsGrothendieckAbelian

end CategoryTheory.GrothendieckTopology

end

end

namespace CategoryTheory

end CategoryTheory
end

/-! ### WeilConjectures.Mathlib.CategoryTheory.Sites.Localization -/
section
section

universe w' w v u

open CategoryTheory Limits

namespace CategoryTheory.GrothendieckTopology

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  {D : Type w} [Category.{w'} D]
  [∀ (P : Cᵒᵖ ⥤ D) (X : C) (S : J.Cover X), HasMultiequalizer (S.index P)]
  [∀ X : C, HasColimitsOfShape (J.Cover X)ᵒᵖ D]

lemma W_toPlus (P : Cᵒᵖ ⥤ D) : J.W (J.toPlus P) := by
  intro Q hQ
  refine ⟨fun g₁ g₂ h ↦ ?_, fun g ↦ ⟨J.plusLift g hQ, J.toPlus_plusLift g hQ⟩⟩
  exact (J.plusLift_unique _ hQ g₁ h).trans (J.plusLift_unique _ hQ g₂ rfl).symm

end CategoryTheory.GrothendieckTopology
end
end

/-! ### WeilConjectures.Mathlib.CategoryTheory.SmallObject.TransfiniteIteration -/
section
section

universe w v u

namespace CategoryTheory.SmallObject.SuccStruct

open Limits

variable {C : Type u} [Category.{v} C] (Φ : SuccStruct C)
  (J : Type w) [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J]
  [HasIterationOfShape J C] (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms]

lemma prop_iterationFunctor_obj (h₀ : P Φ.X₀) (hsucc : ∀ X, P X → P (Φ.succ X))
    (hlim : ∀ j : J, Order.IsSuccLimit j → P.IsClosedUnderColimitsOfShape (Set.Iio j))
    (j : J) : P ((Φ.iterationFunctor J).obj j) := by
  induction j using SuccOrder.limitRecOn with
  | isMin j hj =>
    obtain rfl := hj.eq_bot
    exact P.prop_of_iso (Φ.iterationFunctorObjBotIso J).symm h₀
  | succ j hj ih =>
    exact P.prop_of_iso (Φ.iterationFunctorObjSuccIso j hj).symm (hsucc _ ih)
  | isSuccLimit j hj ih =>
    have := hlim j hj
    exact P.prop_of_isColimit ((Φ.iterationFunctor J).isColimitOfIsWellOrderContinuous j hj)
      fun i ↦ ih i.1 i.2

lemma prop_iteration [P.IsClosedUnderColimitsOfShape J] (h₀ : P Φ.X₀)
    (hsucc : ∀ X, P X → P (Φ.succ X))
    (hlim : ∀ j : J, Order.IsSuccLimit j → P.IsClosedUnderColimitsOfShape (Set.Iio j)) :
    P (Φ.iteration J) :=
  P.prop_of_isColimit (Φ.isColimitIterationCocone J)
    (Φ.prop_iterationFunctor_obj J P h₀ hsucc hlim)

end CategoryTheory.SmallObject.SuccStruct
end
end

/-! ### WeilConjectures.CategoryTheory.Sites.TransfinitePlus -/
section
section

universe u v

open CategoryTheory Limits Opposite

namespace CategoryTheory.GrothendieckTopology

variable {C : Type v} [SmallCategory C] (J : GrothendieckTopology C)
  (A : Type u) [Category.{v} A]
  [∀ (P : Cᵒᵖ ⥤ A) (X : C) (S : J.Cover X), HasMultiequalizer (S.index P)]
  [∀ X : C, HasColimitsOfShape (J.Cover X)ᵒᵖ A]

noncomputable def plusSuccStruct : SmallObject.SuccStruct ((Cᵒᵖ ⥤ A) ⥤ (Cᵒᵖ ⥤ A)) :=
  SmallObject.SuccStruct.ofNatTrans (J.toPlusNatTrans A)

variable (κ : Cardinal.{v}) [OrderBot κ.ord.ToType]
  [HasIterationOfShape κ.ord.ToType A]

noncomputable def transfinitePlusDiagram : κ.ord.ToType ⥤ (Cᵒᵖ ⥤ A) ⥤ (Cᵒᵖ ⥤ A) :=
  (J.plusSuccStruct A).iterationFunctor κ.ord.ToType

noncomputable abbrev transfinitePlusStage (j : κ.ord.ToType) : (Cᵒᵖ ⥤ A) ⥤ (Cᵒᵖ ⥤ A) :=
  (J.transfinitePlusDiagram A κ).obj j

noncomputable def transfinitePlus : (Cᵒᵖ ⥤ A) ⥤ (Cᵒᵖ ⥤ A) :=
  (J.plusSuccStruct A).iteration κ.ord.ToType

noncomputable def toTransfinitePlus : 𝟭 (Cᵒᵖ ⥤ A) ⟶ J.transfinitePlus A κ :=
  (J.plusSuccStruct A).ιIteration κ.ord.ToType

variable [Fact κ.IsRegular] in
noncomputable def transfinitePlusStageSuccIso (j : κ.ord.ToType) :
    J.transfinitePlusStage A κ (Order.succ j) ≅ J.transfinitePlusStage A κ j ⋙ J.plusFunctor A :=
  have := Cardinal.noMaxOrder (Fact.out : κ.IsRegular).aleph0_le
  (J.plusSuccStruct A).iterationFunctorObjSuccIso j (not_isMax j)

variable [Fact κ.IsRegular] in
@[reassoc]
lemma transfinitePlusDiagram_map_succ (j : κ.ord.ToType) :
    (J.transfinitePlusDiagram A κ).map (homOfLE (Order.le_succ j)) =
      Functor.whiskerLeft (J.transfinitePlusStage A κ j) (J.toPlusNatTrans A) ≫
        (J.transfinitePlusStageSuccIso A κ j).inv :=
  have := Cardinal.noMaxOrder (Fact.out : κ.IsRegular).aleph0_le
  (J.plusSuccStruct A).iterationFunctor_map_succ j (not_isMax j)

variable [Fact κ.IsRegular] in
@[reassoc]
lemma transfinitePlusDiagram_map_succ_app (j : κ.ord.ToType) (P : Cᵒᵖ ⥤ A) :
    ((J.transfinitePlusDiagram A κ).map (homOfLE (Order.le_succ j))).app P =
      J.toPlus ((J.transfinitePlusStage A κ j).obj P) ≫
        (J.transfinitePlusStageSuccIso A κ j).inv.app P :=
  NatTrans.congr_app (J.transfinitePlusDiagram_map_succ A κ j) P

noncomputable def transfinitePlusCocone : Cocone (J.transfinitePlusDiagram A κ) :=
  (J.plusSuccStruct A).iterationCocone κ.ord.ToType

@[simp]
lemma transfinitePlusCocone_pt : (J.transfinitePlusCocone A κ).pt = J.transfinitePlus A κ :=
  rfl

noncomputable def isColimitTransfinitePlusCocone : IsColimit (J.transfinitePlusCocone A κ) :=
  (J.plusSuccStruct A).isColimitIterationCocone κ.ord.ToType

noncomputable def isColimitTransfinitePlusObj (P : Cᵒᵖ ⥤ A) :
    IsColimit (((evaluation _ _).obj P).mapCocone (J.transfinitePlusCocone A κ)) :=
  isColimitOfPreserves _ (J.isColimitTransfinitePlusCocone A κ)

section LeftExact

variable [HasFiniteLimits A] [HasFilteredColimitsOfSize.{v, v} A] [AB5OfSize.{v, v} A]

instance preservesFiniteLimits_transfinitePlus :
    PreservesFiniteLimits (J.transfinitePlus A κ) :=
  (J.plusSuccStruct A).prop_iteration κ.ord.ToType
    ObjectProperty.preservesFiniteLimits (inferInstanceAs (PreservesFiniteLimits (𝟭 _)))
    (fun F (_ : PreservesFiniteLimits F) ↦
      inferInstanceAs (PreservesFiniteLimits (F ⋙ J.plusFunctor A)))
    (fun j hj ↦ have : Nonempty (Set.Iio j) := ⟨⟨⊥, hj.bot_lt⟩⟩; inferInstance)

end LeftExact

lemma W_toTransfinitePlus_app (P : Cᵒᵖ ⥤ A) : J.W ((J.toTransfinitePlus A κ).app P) := by
  have h : (J.W.inverseImage ((evaluation _ _).obj P)).TransfiniteCompositionOfShape
      κ.ord.ToType (J.toTransfinitePlus A κ) :=
    ((J.plusSuccStruct A).transfiniteCompositionOfShapeιIteration κ.ord.ToType).ofLE
      (by rintro _ _ _ ⟨F⟩; exact J.W_toPlus _)
  exact J.W.transfiniteCompositionsOfShape_le κ.ord.ToType _ h.map.mem

end CategoryTheory.GrothendieckTopology
end
end

/-! ### WeilConjectures.Mathlib.CategoryTheory.Limits.Shapes.Preorder.Basic -/
section
section

universe w u v

namespace CategoryTheory.Limits

variable {A : Type u} [Category.{v} A] {ι : Type w} [PartialOrder ι] [SuccOrder ι]
  {F₁ F₂ : ι ⥤ A}

namespace IsColimit

variable {c₁ : Cocone F₁} {c₂ : Cocone F₂}

lemma isIso_of_interleave (h₁ : IsColimit c₁) (h₂ : IsColimit c₂)
    (u : F₁ ⟶ F₂) (v : ∀ i, F₂.obj i ⟶ F₁.obj (Order.succ i))
    (hu : ∀ i, u.app i ≫ v i = F₁.map (homOfLE (Order.le_succ i)))
    (hv : ∀ i, v i ≫ u.app (Order.succ i) = F₂.map (homOfLE (Order.le_succ i)))
    (f : c₁.pt ⟶ c₂.pt) (hf : ∀ i, c₁.ι.app i ≫ f = u.app i ≫ c₂.ι.app i) : IsIso f := by
  let g : c₂.pt ⟶ c₁.pt := h₂.desc
    { pt := c₁.pt
      ι :=
        { app i := v i ≫ c₁.ι.app (Order.succ i)
          naturality i j hij := by
            simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id]
            obtain h | h := (leOfHom hij).eq_or_lt
            · subst h
              rw [Subsingleton.elim hij (𝟙 i), F₂.map_id, Category.id_comp]
            · rw [Subsingleton.elim hij
                  (homOfLE (Order.le_succ i) ≫ homOfLE (Order.succ_le_of_lt h)),
                F₂.map_comp, ← hv, Category.assoc, Category.assoc, ← u.naturality_assoc,
                reassoc_of% (hu j), c₁.w, c₁.w] } }
  refine ⟨g, h₁.hom_ext fun i ↦ ?_, h₂.hom_ext fun i ↦ ?_⟩
  · rw [reassoc_of% (hf i), h₂.fac, reassoc_of% (hu i), c₁.w, Category.comp_id]
  · rw [reassoc_of% (h₂.fac _ i), Category.assoc, hf, reassoc_of% (hv i), c₂.w,
      Category.comp_id]

end IsColimit

end CategoryTheory.Limits
end
end

/-! ### WeilConjectures.Mathlib.CategoryTheory.Localization.Bousfield -/
section
section

namespace CategoryTheory.ObjectProperty

variable {C : Type*} [Category* C] (P : ObjectProperty C) {L : C ⥤ C} (hL : ∀ X, P (L.obj X))
  {η : 𝟭 C ⟶ L} (hη : ∀ X, P.isLocal (η.app X))

noncomputable def adjunctionOfIsLocal : P.lift L hL ⊣ P.ι :=
  Adjunction.mkOfHomEquiv
    { homEquiv X Y := (P.fullyFaithfulι.homEquiv (X := (P.lift L hL).obj X) (Y := Y)).trans
        ((hη X).homEquiv (P.ι.obj Y) Y.property)
      homEquiv_naturality_left_symm {X X'} Y f g := by
        rw [Equiv.symm_apply_eq]
        simp only [Equiv.trans_apply, Equiv.symm_trans_apply, Functor.FullyFaithful.homEquiv,
          Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, ι_map, lift_map, FullSubcategory.comp_hom,
          homMk_hom]
        change f ≫ g = η.app X ≫ L.map f ≫ _
        rw [← η.naturality_assoc]
        exact congrArg (f ≫ ·) (((hη X').homEquiv _ Y.property).apply_symm_apply g).symm
      homEquiv_naturality_right f g := (Category.assoc _ _ _).symm }

@[simp]
lemma adjunctionOfIsLocal_unit_app (X : C) :
    (P.adjunctionOfIsLocal hL hη).unit.app X = η.app X := by
  change η.app X ≫ 𝟙 _ = _
  exact Category.comp_id _

end CategoryTheory.ObjectProperty
end
end

/-! ### WeilConjectures.Mathlib.CategoryTheory.Limits.FunctorCategory.Basic -/
section
section

universe v' v u' u

namespace CategoryTheory.Limits

variable (K : Type u') [Category.{v'} K] (C : Type u) [Category.{v} C] [HasLimitsOfShape K C]

@[simps]
noncomputable def limConeEvaluation : Cone (evaluation K C) where
  pt := lim
  π := { app k := { app F := limit.π F k } }

noncomputable def isLimitLimConeEvaluation : IsLimit (limConeEvaluation K C) :=
  evaluationJointlyReflectsLimits _ fun F ↦ limit.isLimit F

end CategoryTheory.Limits
end
end

/-! ### WeilConjectures.Mathlib.CategoryTheory.Presentable.Limits -/
section
section

universe w v u u' v'

namespace CategoryTheory

open Limits Opposite

lemma hasLimitsOfShape_type_of_hasCardinalLT_arrow {K : Type u'} [Category.{v'} K]
    {κ : Cardinal.{w}} (hK : HasCardinalLT (Arrow K) κ) : HasLimitsOfShape K (Type w) := by
  have := hK.small
  have := small_of_small_arrow.{w} K
  have := locallySmall_of_small_arrow.{w} K
  exact hasLimitsOfShape_of_essentiallySmall K (Type w)

lemma Functor.isCardinalAccessible_lim {K : Type u'} [Category.{v'} K]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] (hK : HasCardinalLT (Arrow K) κ) :
    letI := hasLimitsOfShape_type_of_hasCardinalLT_arrow hK
    (lim : (K ⥤ Type w) ⥤ Type w).IsCardinalAccessible κ :=
  letI := hasLimitsOfShape_type_of_hasCardinalLT_arrow hK
  Functor.isCardinalAccessible_of_isLimit _ (isLimitLimConeEvaluation K (Type w)) κ hK

lemma preservesColimitsOfShape_lim_of_isDetector {A : Type u} [Category.{v} A]
    {G : A} (hG : IsDetector G) (κ : Cardinal.{v}) [Fact κ.IsRegular]
    [IsCardinalPresentable G κ]
    (J : Type v) [SmallCategory J] [IsCardinalFiltered J κ] [HasColimitsOfShape J A]
    {K : Type u'} [Category.{v'} K] [HasLimitsOfShape K A] (hK : HasCardinalLT (Arrow K) κ) :
    PreservesColimitsOfShape J (lim : (K ⥤ A) ⥤ A) := by
  have := hasLimitsOfShape_type_of_hasCardinalLT_arrow hK
  have := (Functor.isCardinalAccessible_lim κ hK).preservesColimitOfShape J
  have := preservesColimitsOfShape_of_isCardinalPresentable G κ J
  have : PreservesColimitsOfShape J ((lim : (K ⥤ A) ⥤ A) ⋙ coyoneda.obj (op G)) :=
    preservesColimitsOfShape_of_natIso (preservesLimitNatIso (coyoneda.obj (op G))).symm
  have := (isDetector_iff_reflectsIsomorphisms_coyoneda_obj G).1 hG
  have : ReflectsColimitsOfShape J (coyoneda.obj (op G)) :=
    reflectsColimitsOfShape_of_reflectsIsomorphisms
  exact preservesColimitsOfShape_of_reflects_of_preserves (lim : (K ⥤ A) ⥤ A)
    (coyoneda.obj (op G))

end CategoryTheory
end
end

/-! ### WeilConjectures.Mathlib.CategoryTheory.Comma.CardinalArrow -/
section
section

universe w v u

namespace CategoryTheory

lemma hasCardinalLT_hom_of_hasCardinalLT_arrow
    {C : Type u} [Category.{v} C] {κ : Cardinal.{w}} (h : HasCardinalLT (Arrow C) κ)
    (X Y : C) : HasCardinalLT (X ⟶ Y) κ :=
  h.of_injective Arrow.mk (Arrow.mk_injective X Y)

end CategoryTheory
end
end

/-! ### WeilConjectures.Mathlib.CategoryTheory.Limits.Shapes.Multiequalizer -/
section
section

universe w w' u

namespace CategoryTheory.Limits

lemma hasCardinalLT_arrow_walkingMulticospan {J : MulticospanShape.{w, w'}}
    {κ : Cardinal.{u}} (hL : HasCardinalLT J.L κ) (hR : HasCardinalLT J.R κ)
    (hκ : Cardinal.aleph0 ≤ κ) :
    HasCardinalLT (Arrow (WalkingMulticospan J)) κ := by
  have : HasCardinalLT (J.L ⊕ J.R ⊕ J.R ⊕ J.R) κ := by
    simpa only [hasCardinalLT_sum_iff _ _ _ hκ] using ⟨hL, hR, hR, hR⟩
  refine this.of_surjective (Sum.elim (fun a ↦ Arrow.mk (𝟙 (WalkingMulticospan.left a)))
    (Sum.elim (fun b ↦ Arrow.mk (𝟙 (WalkingMulticospan.right b)))
      (Sum.elim (fun b ↦ Arrow.mk (WalkingMulticospan.Hom.fst b))
        (fun b ↦ Arrow.mk (WalkingMulticospan.Hom.snd b))))) ?_
  rintro ⟨a, b, f⟩
  cases f with
  | id a =>
    cases a with
    | left a => exact ⟨Sum.inl a, rfl⟩
    | right b => exact ⟨Sum.inr (Sum.inl b), rfl⟩
  | fst b => exact ⟨Sum.inr (Sum.inr (Sum.inl b)), rfl⟩
  | snd b => exact ⟨Sum.inr (Sum.inr (Sum.inr b)), rfl⟩

end CategoryTheory.Limits
end
end

/-! ### WeilConjectures.Mathlib.CategoryTheory.Sites.Grothendieck -/
section
section

universe w v u

namespace CategoryTheory.GrothendieckTopology.Cover

open Limits

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {X : C}

@[simps]
def arrowEquivSigma (S : J.Cover X) :
    S.Arrow ≃ Σ Y : C, { f : Y ⟶ X // S f } where
  toFun I := ⟨I.Y, I.f, I.hf⟩
  invFun p := ⟨p.1, p.2.1, p.2.2⟩

@[simps]
def Arrow.relationEquivSigma {S : J.Cover X} (I₁ I₂ : S.Arrow) :
    I₁.Relation I₂ ≃
      Σ Z : C, { g : (Z ⟶ I₁.Y) × (Z ⟶ I₂.Y) // g.1 ≫ I₁.f = g.2 ≫ I₂.f } where
  toFun r := ⟨r.Z, (r.g₁, r.g₂), r.w⟩
  invFun p := ⟨p.1, p.2.1.1, p.2.1.2, p.2.2⟩

@[simps]
def relationEquivSigma (S : J.Cover X) :
    S.Relation ≃ Σ I : S.Arrow × S.Arrow, I.1.Relation I.2 where
  toFun r := ⟨(r.fst, r.snd), r.r⟩
  invFun p := ⟨p.2⟩

lemma hasCardinalLT_arrow (S : J.Cover X) {κ : Cardinal.{w}} [Fact κ.IsRegular]
    (hC : HasCardinalLT (CategoryTheory.Arrow C) κ) : HasCardinalLT S.Arrow κ :=
  (hasCardinalLT_iff_of_equiv S.arrowEquivSigma κ).2
    (hasCardinalLT_sigma _ κ (hasCardinalLT_of_hasCardinalLT_arrow hC) fun Y ↦
      (hasCardinalLT_hom_of_hasCardinalLT_arrow hC Y X).of_injective _ Subtype.val_injective)

lemma hasCardinalLT_relation (S : J.Cover X) {κ : Cardinal.{w}} [Fact κ.IsRegular]
    (hC : HasCardinalLT (CategoryTheory.Arrow C) κ) : HasCardinalLT S.Relation κ := by
  have hκ : Cardinal.aleph0 ≤ κ := (Fact.out : κ.IsRegular).aleph0_le
  have hS := S.hasCardinalLT_arrow hC
  refine (hasCardinalLT_iff_of_equiv S.relationEquivSigma κ).2
    (hasCardinalLT_sigma _ κ (hasCardinalLT_prod hκ hS hS) fun I ↦ ?_)
  refine (hasCardinalLT_iff_of_equiv (Arrow.relationEquivSigma I.1 I.2) κ).2
    (hasCardinalLT_sigma _ κ (hasCardinalLT_of_hasCardinalLT_arrow hC) fun Z ↦ ?_)
  exact (hasCardinalLT_prod hκ (hasCardinalLT_hom_of_hasCardinalLT_arrow hC _ _)
    (hasCardinalLT_hom_of_hasCardinalLT_arrow hC _ _)).of_injective _ Subtype.val_injective

lemma hasCardinalLT_arrow_walkingMulticospan (S : J.Cover X)
    {κ : Cardinal.{w}} [Fact κ.IsRegular] (hC : HasCardinalLT (CategoryTheory.Arrow C) κ) :
    HasCardinalLT (CategoryTheory.Arrow (WalkingMulticospan S.shape)) κ :=
  Limits.hasCardinalLT_arrow_walkingMulticospan (S.hasCardinalLT_arrow hC)
    (S.hasCardinalLT_relation hC) (Fact.out : κ.IsRegular).aleph0_le

@[reassoc (attr := simp)]
lemma toMultiequalizer_ι {D : Type*} [Category* D] (S : J.Cover X) (P : Cᵒᵖ ⥤ D)
    [HasMultiequalizer (S.index P)] (I : S.Arrow) :
    S.toMultiequalizer P ≫ Multiequalizer.ι (S.index P) I = P.map I.f.op :=
  Multiequalizer.lift_ι _ _ _ _ _

end CategoryTheory.GrothendieckTopology.Cover
end
end

/-! ### WeilConjectures.Mathlib.CategoryTheory.Sites.Plus -/
section
section

universe w w' u v

open CategoryTheory Limits Opposite

namespace CategoryTheory.GrothendieckTopology

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {D : Type w} [Category.{w'} D]
  [∀ (P : Cᵒᵖ ⥤ D) (X : C) (S : J.Cover X), HasMultiequalizer (S.index P)]

namespace Cover

variable {X : C} (S : J.Cover X)

variable (D) in
@[simps obj]
noncomputable def multiequalizerFunctor : (Cᵒᵖ ⥤ D) ⥤ D where
  obj P := multiequalizer (S.index P)
  map η := (J.diagramNatTrans η X).app (op S)

@[reassoc (attr := simp)]
lemma multiequalizerFunctor_map_ι {P Q : Cᵒᵖ ⥤ D} (η : P ⟶ Q) (I : S.Arrow) :
    (S.multiequalizerFunctor D).map η ≫ Multiequalizer.ι (S.index Q) I =
      Multiequalizer.ι (S.index P) I ≫ η.app (op I.Y) :=
  Multiequalizer.lift_ι _ _ _ _ _

@[reassoc]
lemma toMultiequalizer_naturality {P Q : Cᵒᵖ ⥤ D} (η : P ⟶ Q) :
    η.app (op X) ≫ S.toMultiequalizer Q =
      S.toMultiequalizer P ≫ (S.multiequalizerFunctor D).map η :=
  Multiequalizer.hom_ext _ _ _ fun I ↦ by simp

variable (D) in
@[simps]
noncomputable def toMultiequalizerNatTrans :
    (evaluation Cᵒᵖ D).obj (op X) ⟶ S.multiequalizerFunctor D where
  app P := S.toMultiequalizer P
  naturality _ _ η := S.toMultiequalizer_naturality η

end Cover

variable [∀ X : C, HasColimitsOfShape (J.Cover X)ᵒᵖ D]

lemma plusObj_map (P : Cᵒᵖ ⥤ D) {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    (J.plusObj P).map f = colimMap (J.diagramPullback P f.unop) ≫ colimit.pre _ _ :=
  rfl

lemma toPlus_app (P : Cᵒᵖ ⥤ D) (X : Cᵒᵖ) :
    (J.toPlus P).app X =
      (⊤ : J.Cover X.unop).toMultiequalizer P ≫ colimit.ι (J.diagram P X.unop) (op ⊤) :=
  rfl

@[reassoc]
lemma toMultiequalizer_ι_diagram (P : Cᵒᵖ ⥤ D) {X : C} (S : J.Cover X) :
    S.toMultiequalizer P ≫ colimit.ι (J.diagram P X) (op S) = (J.toPlus P).app (op X) := by
  rw [toPlus_app, ← colimit.w _ (homOfLE (le_top : S ≤ ⊤)).op, ← Category.assoc]
  congr 1
  exact Multiequalizer.hom_ext _ _ _ fun I ↦ by simp [Cover.Arrow.map]

@[reassoc]
lemma ι_diagram_toMultiequalizer_plusObj (P : Cᵒᵖ ⥤ D) {X : C} (S : J.Cover X) :
    colimit.ι (J.diagram P X) (op S) ≫ S.toMultiequalizer (J.plusObj P) =
      (S.multiequalizerFunctor D).map (J.toPlus P) := by
  refine Multiequalizer.hom_ext _ _ _ fun (I : S.Arrow) ↦ ?_
  simp only [Category.assoc, Cover.toMultiequalizer_ι, plusObj_map, ι_colimMap_assoc,
    colimit.ι_pre, Cover.multiequalizerFunctor_map_ι, toPlus_app, Quiver.Hom.unop_op,
    Functor.op_obj, unop_op]
  rw [← colimit.w (J.diagram P I.Y)
    (homOfLE (x := ⊤) (y := (J.pullback I.f).obj S) (S.1.pullback_eq_top_of_mem I.hf).ge).op,
    ← Category.assoc, ← Category.assoc]
  congr 1
  refine Multiequalizer.hom_ext _ _ _ fun K ↦ ?_
  have := Multiequalizer.condition (S.index P)
    { fst := ⟨K.Y, K.f ≫ I.f, S.1.downward_closed I.hf K.f⟩, snd := I, r.Z := K.Y,
      r.g₁ := 𝟙 K.Y, r.g₂ := K.f }
  simp only [Cover.index_fst, Cover.index_snd, Cover.shape, op_id, P.map_id] at this
  simp only [Functor.comp_obj, Functor.op_obj, diagramPullback_app, Cover.Arrow.base,
    homOfLE_leOfHom, diagram_map, Quiver.Hom.unop_op, Cover.Arrow.map, Category.assoc,
    limit.lift_π, Multifork.ofι_π_app]
  exact (Category.comp_id _).symm.trans this

end CategoryTheory.GrothendieckTopology
end
end

/-! ### WeilConjectures.Mathlib.CategoryTheory.Sites.CompatiblePlus -/
section
section

universe w w' u v

open CategoryTheory Limits Opposite

namespace CategoryTheory.GrothendieckTopology.Cover

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (D : Type w) [Category.{w'} D]
  [∀ (P : Cᵒᵖ ⥤ D) (X : C) (S : J.Cover X), HasMultiequalizer (S.index P)]
  {X : C} (S : J.Cover X) [HasLimitsOfShape (WalkingMulticospan S.shape) D]

noncomputable def multiequalizerFunctorIso :
    S.multiequalizerFunctor D ≅
      (Functor.whiskeringLeft _ _ D).obj (S.index (𝟭 Cᵒᵖ)).multicospan ⋙ lim :=
  NatIso.ofComponents (fun P ↦ HasLimit.isoOfNatIso (S.multicospanComp P (𝟭 Cᵒᵖ))) fun η ↦
    limit.hom_ext fun j ↦ by
      rcases j with I | I
      · simp only [Functor.whiskeringLeft_obj_obj, Functor.comp_obj,
          MulticospanIndex.multicospan_obj_left, lim_obj, Category.assoc,
          HasLimit.isoOfNatIso_hom_π, multicospanComp_hom_app, Functor.id_obj, Iso.refl_hom,
          multiequalizerFunctor_map_ι_assoc, Functor.comp_map, Functor.whiskeringLeft_obj_map,
          lim_map, limMap_π, Functor.whiskerLeft_app, HasLimit.isoOfNatIso_hom_π_assoc]
        exact (congrArg (_ ≫ ·) (Category.comp_id _)).trans
          (congrArg (_ ≫ ·) (Category.id_comp _)).symm
      · simp only [Functor.whiskeringLeft_obj_obj, Functor.comp_obj,
          MulticospanIndex.multicospan_obj_right, lim_obj, Category.assoc,
          HasLimit.isoOfNatIso_hom_π, multicospanComp_hom_app, Functor.id_obj, Iso.refl_hom,
          Functor.comp_map, Functor.whiskeringLeft_obj_map, lim_map, limMap_π,
          Functor.whiskerLeft_app, HasLimit.isoOfNatIso_hom_π_assoc]
        refine ((congrArg (_ ≫ ·) (Category.comp_id _)).trans ?_).trans
          (congrArg (_ ≫ ·) (Category.id_comp _)).symm
        rw [← limit.w _ (WalkingMulticospan.Hom.fst I),
          ← limit.w (S.index _).multicospan (WalkingMulticospan.Hom.fst I)]
        simp only [MulticospanIndex.multicospan_obj_left, MulticospanIndex.multicospan_obj_right,
          MulticospanIndex.multicospan_map_fst, index_fst, multiequalizerFunctor_map_ι_assoc,
          Category.assoc]
        exact congrArg (_ ≫ ·) (η.naturality I.r.g₁.op).symm

end CategoryTheory.GrothendieckTopology.Cover
end
end

/-! ### WeilConjectures.CategoryTheory.Sites.TransfinitePlusSheaf -/
section
section

universe w w' u v

open CategoryTheory Limits Opposite

namespace CategoryTheory.GrothendieckTopology

lemma Cover.preservesColimitsOfShape_multiequalizerFunctor
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {D : Type w} [Category.{w'} D]
    [∀ (P : Cᵒᵖ ⥤ D) (X : C) (S : J.Cover X), HasMultiequalizer (S.index P)]
    {X : C} (S : J.Cover X) [HasLimitsOfShape (WalkingMulticospan S.shape) D]
    {G : D} (hG : IsDetector G) (κ : Cardinal.{w'}) [Fact κ.IsRegular]
    [IsCardinalPresentable G κ] (K : Type w') [SmallCategory K] [IsCardinalFiltered K κ]
    [HasColimitsOfShape K D] (hC : HasCardinalLT (CategoryTheory.Arrow C) κ) :
    PreservesColimitsOfShape K (S.multiequalizerFunctor D) := by
  have := preservesColimitsOfShape_lim_of_isDetector hG κ K
    (S.hasCardinalLT_arrow_walkingMulticospan hC)
  have : PreservesColimitsOfShape K
      ((Functor.whiskeringLeft _ _ D).obj (S.index (𝟭 Cᵒᵖ)).multicospan) :=
    preservesColimitsOfShape_of_evaluation _ _ fun j ↦
      inferInstanceAs (PreservesColimitsOfShape K ((evaluation _ D).obj _))
  exact preservesColimitsOfShape_of_natIso (S.multiequalizerFunctorIso D).symm

variable {C : Type v} [SmallCategory C] (J : GrothendieckTopology C)
  {A : Type u} [Category.{v} A] (κ : Cardinal.{v}) [Fact κ.IsRegular] [OrderBot κ.ord.ToType]

theorem isSheaf_transfinitePlus_obj
    [∀ (P : Cᵒᵖ ⥤ A) (X : C) (S : J.Cover X), HasMultiequalizer (S.index P)]
    [∀ X : C, HasColimitsOfShape (J.Cover X)ᵒᵖ A] [HasIterationOfShape κ.ord.ToType A]
    [HasColimitsOfShape κ.ord.ToType A]
    [∀ (X : C) (S : J.Cover X), HasLimitsOfShape (WalkingMulticospan S.shape) A]
    {G : A} (hG : IsDetector G) [IsCardinalPresentable G κ] (hC : HasCardinalLT (Arrow C) κ)
    (P : Cᵒᵖ ⥤ A) :
    Presheaf.IsSheaf J ((J.transfinitePlus A κ).obj P) := by
  rw [Presheaf.isSheaf_iff_multiequalizer]
  intro X S
  let F := J.transfinitePlusDiagram A κ ⋙ (evaluation _ _).obj P
  have := S.preservesColimitsOfShape_multiequalizerFunctor hG κ κ.ord.ToType hC
  have hc := J.isColimitTransfinitePlusObj A κ P
  let e (i : κ.ord.ToType) := (J.transfinitePlusStageSuccIso A κ i).app P
  refine IsColimit.isIso_of_interleave (isColimitOfPreserves ((evaluation _ _).obj (op X)) hc)
    (isColimitOfPreserves (S.multiequalizerFunctor A) hc)
    (Functor.whiskerLeft F (S.toMultiequalizerNatTrans A))
    (fun i ↦ colimit.ι (J.diagram (F.obj i) X) (op S) ≫ (e i).inv.app (op X)) (fun i ↦ ?_)
    (fun i ↦ ?_) _ (fun i ↦ ?_)
  · simp [F, e, transfinitePlusDiagram_map_succ_app, toMultiequalizer_ι_diagram_assoc]
  · rw [Functor.comp_map, Functor.comp_map, evaluation_obj_map,
      transfinitePlusDiagram_map_succ_app, Functor.map_comp,
      ← ι_diagram_toMultiequalizer_plusObj ((J.transfinitePlusStage A κ i).obj P),
      Functor.whiskerLeft_app, Cover.toMultiequalizerNatTrans_app, Category.assoc,
      Category.assoc]
    exact congrArg (_ ≫ ·) (S.toMultiequalizer_naturality (e i).inv)
  · exact (S.toMultiequalizerNatTrans A).naturality _

section Sheafification

variable (A) [∀ (P : Cᵒᵖ ⥤ A) (X : C) (S : J.Cover X), HasMultiequalizer (S.index P)]
  [∀ X : C, HasColimitsOfShape (J.Cover X)ᵒᵖ A] [HasIterationOfShape κ.ord.ToType A]
  [HasColimitsOfShape κ.ord.ToType A]
  [∀ (X : C) (S : J.Cover X), HasLimitsOfShape (WalkingMulticospan S.shape) A]
  {G : A} (hG : IsDetector G) [IsCardinalPresentable G κ] (hC : HasCardinalLT (Arrow C) κ)

noncomputable def transfinitePlusSheaf : (Cᵒᵖ ⥤ A) ⥤ Sheaf J A :=
  ObjectProperty.lift (Presheaf.IsSheaf J (A := A)) (J.transfinitePlus A κ)
    (J.isSheaf_transfinitePlus_obj κ hG hC)

noncomputable def transfinitePlusAdjunction :
    J.transfinitePlusSheaf A κ hG hC ⊣ sheafToPresheaf J A :=
  ObjectProperty.adjunctionOfIsLocal _ _ (J.W_toTransfinitePlus_app A κ)

variable [HasFiniteLimits A] [HasFilteredColimitsOfSize.{v, v} A] [AB5OfSize.{v, v} A]

instance preservesFiniteLimits_transfinitePlusSheaf :
    PreservesFiniteLimits (J.transfinitePlusSheaf A κ hG hC) := by
  have : PreservesFiniteLimits (J.transfinitePlusSheaf A κ hG hC ⋙ sheafToPresheaf J A) :=
    inferInstanceAs (PreservesFiniteLimits (J.transfinitePlus A κ))
  exact ⟨fun K _ _ ↦ preservesLimitsOfShape_of_reflects_of_preserves _ (sheafToPresheaf J A)⟩

end Sheafification

variable (A) in
theorem hasSheafify_of_isDetector [HasLimitsOfSize.{v, v} A] [HasColimitsOfSize.{v, v} A]
    [AB5OfSize.{v, v} A] {G : A} (hG : IsDetector G) [IsPresentable.{v} G] :
    HasSheafify J A := by
  obtain ⟨κ₀, _, _⟩ := Functor.IsAccessible.exists_cardinal (F := coyoneda.obj (Opposite.op G))
  let κ := Order.succ (max (max κ₀ (Cardinal.mk (Arrow C))) Cardinal.aleph0)
  have hκ : κ.IsRegular := Cardinal.isRegular_succ (le_max_right _ _)
  have : Fact κ.IsRegular := ⟨hκ⟩
  have hle : max (max κ₀ (Cardinal.mk (Arrow C))) Cardinal.aleph0 < κ :=
    Order.lt_succ_of_not_isMax (not_isMax _)
  have : IsCardinalPresentable G κ :=
    isCardinalPresentable_of_le G ((le_max_left _ _).trans (le_max_left _ _) |>.trans hle.le)
  have hC : HasCardinalLT (Arrow C) κ := (hasCardinalLT_iff_cardinal_mk_lt _ _).2
    (((le_max_right _ _).trans (le_max_left _ _)).trans_lt hle)
  have : Nonempty κ.ord.ToType := by simpa using hκ.ne_zero
  have := WellFoundedLT.toOrderBot κ.ord.ToType
  exact HasSheafify.mk' J A (J.transfinitePlusAdjunction A κ hG hC)

end CategoryTheory.GrothendieckTopology
end
end

/-! ### WeilConjectures.Mathlib.Algebra.Category.ModuleCat.FilteredColimits -/
section
section

universe u

open CategoryTheory Limits

namespace ModuleCat

variable {R : Type u} [Ring R] {κ : Cardinal.{u}} [Fact κ.IsRegular]

instance : (forget (ModuleCat.{u} R)).IsCardinalAccessible κ where
  preservesColimitOfShape J _ _ := by
    have := isFiltered_of_isCardinalFiltered J κ
    infer_instance

lemma isCardinalPresentable_free_obj {S : Type u} (hS : HasCardinalLT S κ) :
    IsCardinalPresentable ((free R).obj S) κ :=
  have := hS.isCardinalPresentable
  (adj R).isCardinalPresentable_leftAdjoint_obj κ S

lemma isCardinalPresentable_of_isColimit_cokernelCofork {S S' : Type u}
    (hS : HasCardinalLT S κ) (hS' : HasCardinalLT S' κ) {f : (free R).obj S' ⟶ (free R).obj S}
    {c : CokernelCofork f} (hc : IsColimit c) :
    IsCardinalPresentable c.pt κ := by
  have := isCardinalPresentable_free_obj (R := R) hS
  have := isCardinalPresentable_free_obj (R := R) hS'
  have (j : WalkingParallelPair) : IsCardinalPresentable ((parallelPair f 0).obj j) κ := by
    cases j <;> assumption
  exact isCardinalPresentable_of_isColimit _ hc κ
    (hasCardinalLT_of_finite _ _ (Cardinal.IsRegular.aleph0_le Fact.out))

lemma isCardinalPresentable_of_hasCardinalLT {M : ModuleCat.{u} R}
    (hR : HasCardinalLT R κ) (hM : HasCardinalLT M κ) :
    IsCardinalPresentable M κ := by
  have hκ : Cardinal.aleph0 ≤ κ := Cardinal.IsRegular.aleph0_le Fact.out
  -- `M` is the cokernel of `R^(K) ⟶ R^(M)`, where `K` is the kernel of `R^(M) ⟶ M`
  let p : (free R).obj M ⟶ M := freeDesc (𝟙 _)
  have : Epi p := (epi_iff_surjective p).2 fun x ↦ ⟨freeMk x, freeDesc_apply _ x⟩
  let q : (free R).obj ↑(kernel p : ModuleCat.{u} R) ⟶ kernel p := freeDesc (𝟙 _)
  have : Epi q := (epi_iff_surjective q).2 fun x ↦ ⟨freeMk x, freeDesc_apply _ x⟩
  have hK : HasCardinalLT (kernel p : ModuleCat.{u} R) κ :=
    (hasCardinalLT_finset hκ (hasCardinalLT_prod' hκ hM hR)).of_injective _
      ((Finsupp.graph_injective _ _).comp
        ((mono_iff_injective (kernel.ι p)).1 inferInstance))
  exact isCardinalPresentable_of_isColimit_cokernelCofork hM hK
    (isCokernelEpiComp (Abelian.epiIsCokernelOfKernel _ (kernelIsKernel p)) q rfl)

section FiniteSystems

universe w r v

variable {J : Type w} [Category.{r} J] [IsFiltered J]
  {D : J ⥤ ModuleCat.{v} R} [PreservesColimit D (forget (ModuleCat.{v} R))]

end FiniteSystems

end ModuleCat
end
end

/-! ### WeilConjectures.Mathlib.CategoryTheory.Adjunction.Limits -/
section
section

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Adjunction

open Limits

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {F : C ⥤ D} {G : D ⥤ C}

lemma isIso_map_colimitDesc_mapCocone (adj : F ⊣ G) [IsIso adj.counit] {J : Type u₃}
    [Category.{v₃} J] {Y : J ⥤ D} [HasColimit (Y ⋙ G)] [PreservesColimit (Y ⋙ G) F]
    {c : Cocone Y} (hc : IsColimit c) :
    IsIso (F.map (colimit.desc (Y ⋙ G) (G.mapCocone c))) := by
  have hF := isColimitOfPreserves F (colimit.isColimit (Y ⋙ G))
  have hc' := (IsColimit.precomposeHomEquiv
    (asIso (Functor.whiskerLeft Y adj.counit)) c).symm hc
  have : F.map (colimit.desc _ (G.mapCocone c)) ≫ adj.counit.app c.pt =
      (hF.coconePointUniqueUpToIso hc').hom :=
    hF.hom_ext fun j ↦ by
      rw [IsColimit.comp_coconePointUniqueUpToIso_hom]
      dsimp
      rw [← F.map_comp_assoc, colimit.ι_desc]
      exact adj.counit.naturality (c.ι.app j)
  rw [← isIso_comp_right_iff _ (adj.counit.app c.pt), this]
  infer_instance

end CategoryTheory.Adjunction

namespace CategoryTheory.Adjunction

open Limits

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {F : C ⥤ D} {G : D ⥤ C}

end CategoryTheory.Adjunction
end
end

/-! ### WeilConjectures.Mathlib.CategoryTheory.Generator.StrongGenerator -/
section
section

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Balanced C]

lemma ObjectProperty.IsSeparating.isStrongGenerator {P : ObjectProperty C}
    (hP : P.IsSeparating) : P.IsStrongGenerator := by
  refine isStrongGenerator_iff.2 ⟨hP, fun X Y i _ hi ↦ ?_⟩
  have : Epi i := ⟨fun u v huv ↦ hP _ _ fun G hG g ↦ by
    obtain ⟨f, rfl⟩ := hi G hG g
    simp [huv]⟩
  exact isIso_of_mono_of_epi i

lemma IsSeparator.isStrongGenerator {G : C} (hG : IsSeparator G) :
    (ObjectProperty.singleton G).IsStrongGenerator :=
  ObjectProperty.IsSeparating.isStrongGenerator hG

end CategoryTheory
end
end

/-! ### WeilConjectures.Mathlib.CategoryTheory.Abelian.GrothendieckCategory.ModuleEmbedding.GabrielPopescu -/
section
section

universe v u

open CategoryTheory Limits

namespace CategoryTheory.IsGrothendieckAbelian

variable {C : Type u} [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{v} C]

namespace IsPresentable

lemma mono_colimitDesc_preadditiveCoyonedaObj {G : C} {κ : Cardinal.{v}} [Fact κ.IsRegular]
    (hSub : HasCardinalLT (Subobject G) κ) {J : Type v} [SmallCategory J]
    [IsCardinalFiltered J κ] {Y : J ⥤ C} {c : Cocone Y} (hc : IsColimit c) :
    Mono (colimit.desc (Y ⋙ preadditiveCoyonedaObj G)
      ((preadditiveCoyonedaObj G).mapCocone c)) := by
  have := isFiltered_of_isCardinalFiltered J κ
  rw [ModuleCat.mono_iff_injective, injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨j, y, rfl⟩ := Concrete.colimit_exists_rep (Y ⋙ preadditiveCoyonedaObj G) x
  have hy : colimit.desc _ ((preadditiveCoyonedaObj G).mapCocone c)
      (colimit.ι (Y ⋙ preadditiveCoyonedaObj G) j y) = y ≫ c.ι.app j :=
    ConcreteCategory.congr_hom (colimit.ι_desc ((preadditiveCoyonedaObj G).mapCocone c) j) y
  obtain ⟨k, a, ha⟩ := injectivity₀ hc hSub y (hy.symm.trans hx)
  rw [← ConcreteCategory.congr_hom (colimit.w (Y ⋙ preadditiveCoyonedaObj G) a) y]
  exact (congr_arg (colimit.ι (Y ⋙ preadditiveCoyonedaObj G) k) ha).trans (map_zero _)

lemma surjectivity_of_isSeparator {G : C} (hG : IsSeparator G) {κ : Cardinal.{v}}
    [Fact κ.IsRegular] (hSub : HasCardinalLT (Subobject G) κ) (hEnd : HasCardinalLT (G ⟶ G) κ)
    {J : Type v} [SmallCategory J] [IsCardinalFiltered J κ] {Y : J ⥤ C} {c : Cocone Y}
    (hc : IsColimit c) (f : G ⟶ c.pt) :
    ∃ (j : J) (y : G ⟶ Y.obj j), f = y ≫ c.ι.app j := by
  let U := preadditiveCoyonedaObj G
  let adj : tensorObj G ⊣ U := tensorObjPreadditiveCoyonedaObjAdjunction G
  have : U.Faithful := (isSeparator_iff_faithful_preadditiveCoyonedaObj G).1 hG
  have : U.Full := GabrielPopescu.full G hG
  have := GabrielPopescu.preservesFiniteLimits G hG
  have hR : HasCardinalLT (End G)ᵐᵒᵖ κ := hEnd.of_injective _ MulOpposite.unop_injective
  -- the comparison map `colim (Y ⋙ U) ⟶ U c.pt`
  let φ : colimit (Y ⋙ U) ⟶ U.obj c.pt := colimit.desc _ (U.mapCocone c)
  have : Mono φ := mono_colimitDesc_preadditiveCoyonedaObj hSub hc
  have : IsIso ((tensorObj G).map φ) := adj.isIso_map_colimitDesc_mapCocone hc
  -- the linear map `r ↦ r • f` and the pullback of `φ` along it
  let g : ModuleCat.of (End G)ᵐᵒᵖ (End G)ᵐᵒᵖ ⟶ U.obj c.pt :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton _ _ f)
  have hP := IsPullback.of_hasPullback φ g
  have : IsIso ((tensorObj G).map (pullback.snd φ g)) := (hP.map _).isIso_snd_of_isIso
  have : IsCardinalPresentable (pullback φ g) κ :=
    ModuleCat.isCardinalPresentable_of_hasCardinalLT hR
      (hR.of_injective _ ((ModuleCat.mono_iff_injective (pullback.snd φ g)).1 inferInstance))
  -- `pullback.fst φ g = ψ₁ ≫ colimit.ι _ j`
  obtain ⟨j, ψ₁, hψ₁⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ
    (colimit.isColimit (Y ⋙ U)) (pullback.fst φ g)
  -- extend `ψ₁` along `pullback.snd φ g`, using the adjunction
  let ψ : ModuleCat.of (End G)ᵐᵒᵖ (End G)ᵐᵒᵖ ⟶ U.obj (Y.obj j) :=
    adj.homEquiv _ _ (inv ((tensorObj G).map (pullback.snd φ g)) ≫ (adj.homEquiv _ _).symm ψ₁)
  have hψ : pullback.snd φ g ≫ ψ = ψ₁ := by
    rw [← adj.homEquiv_naturality_left, IsIso.hom_inv_id_assoc, Equiv.apply_symm_apply]
  have key : g = ψ ≫ U.map (c.ι.app j) := by
    apply (adj.homEquiv _ _).symm.injective
    rw [← cancel_epi ((tensorObj G).map (pullback.snd φ g)),
      ← adj.homEquiv_naturality_left_symm, ← adj.homEquiv_naturality_left_symm,
      reassoc_of% hψ, ← hP.w, ← hψ₁]
    dsimp only [φ, colimit.cocone_ι]
    rw [Category.assoc, colimit.ι_desc]
    rfl
  exact ⟨j, ψ 1, (one_smul _ f).symm.trans (ConcreteCategory.congr_hom key 1)⟩

end IsPresentable

open IsPresentable in
theorem isCardinalPresentable_of_isSeparator {G : C} (hG : IsSeparator G)
    {κ : Cardinal.{v}} [Fact κ.IsRegular] (hSub : HasCardinalLT (Subobject G) κ)
    (hEnd : HasCardinalLT (G ⟶ G) κ) : IsCardinalPresentable G κ where
  preservesColimitOfShape J _ _ := ⟨fun {_} ↦ ⟨fun {_} hc ↦ ⟨
    have := isFiltered_of_isCardinalFiltered J κ
    Types.FilteredColimit.isColimitOf' _ _
      (surjectivity_of_isSeparator hG hSub hEnd hc) (injectivity hc hSub)⟩⟩⟩

theorem isCardinalLocallyPresentable_of_isSeparator {G : C} (hG : IsSeparator G)
    {κ : Cardinal.{v}} [Fact κ.IsRegular] (hSub : HasCardinalLT (Subobject G) κ)
    (hEnd : HasCardinalLT (G ⟶ G) κ) : IsCardinalLocallyPresentable C κ := by
  rw [IsCardinalLocallyPresentable.iff_exists_isStrongGenerator]
  exact ⟨.singleton G, inferInstance, hG.isStrongGenerator, by
    simpa [ObjectProperty.singleton_le_iff, isCardinalPresentable_iff] using
      isCardinalPresentable_of_isSeparator hG hSub hEnd⟩

instance isLocallyPresentable : IsLocallyPresentable.{v} C where
  exists_cardinal := by
    obtain ⟨κ, hκ, h⟩ := HasCardinalLT.exists_regular_cardinal.{v}
      (Subobject (separator C) ⊕ (separator C ⟶ separator C))
    have : Fact κ.IsRegular := ⟨hκ⟩
    exact ⟨κ, this, isCardinalLocallyPresentable_of_isSeparator (isSeparator_separator C)
      (h.of_injective _ Sum.inl_injective) (h.of_injective _ Sum.inr_injective)⟩

end CategoryTheory.IsGrothendieckAbelian
end
end

/-! ### WeilConjectures.CategoryTheory.GrothendieckAbelian.HasSheafify -/
section
section

universe u' v u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme

namespace CategoryTheory.GrothendieckTopology

theorem hasSheafify_of_isGrothendieckAbelian {C : Type v} [SmallCategory C]
    (J : GrothendieckTopology C) (A : Type u') [Category.{v} A] [Abelian A]
    [IsGrothendieckAbelian.{v} A] :
    HasSheafify J A :=
  hasSheafify_of_isDetector J A (isSeparator_separator A).isDetector

instance (priority := high) hasSheafify_of_essentiallySmall (A : Type u')
    [Category.{u + 1} A] [Abelian A] [IsGrothendieckAbelian.{u + 1} A]
    {C : Type*} [Category* C] [EssentiallySmall.{u + 1} C] (J : GrothendieckTopology C) :
    HasSheafify J A :=
  have : HasSheafify ((equivSmallModel C).inverse.inducedTopology J) A :=
    hasSheafify_of_isGrothendieckAbelian _ A
  hasSheafifyEssentiallySmallSite J A

end CategoryTheory.GrothendieckTopology

namespace CategoryTheory

end CategoryTheory

namespace CategoryTheory.GrothendieckTopology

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

/-! ### WeilConjectures.Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic -/
section
section

universe u' u

namespace CategoryTheory.IsGrothendieckAbelian

open Limits

section Discrete

universe w v w'

variable (C : Type u') [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{w} C]
  (J : Type w') [Small.{w} J]

lemma hasColimitsOfShape_discrete : HasColimitsOfShape (Discrete J) C :=
  hasColimitsOfShape_of_equivalence (Discrete.equivalence (equivShrink.{w} J).symm)

end Discrete

end CategoryTheory.IsGrothendieckAbelian
end
end

/-! ### WeilConjectures.Mathlib.CategoryTheory.Functor.KanExtension.Adjunction -/
section
section

namespace CategoryTheory.Functor

open Limits

universe vC uC vD uD vH uH w₁ w₂

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  {H : Type uH} [Category.{vH} H] {L : C ⥤ D} {R : D ⥤ C}

section Adjunction

variable [∀ F : C ⥤ H, L.HasLeftKanExtension F]

end Adjunction

section IsLeftAdjoint

variable (L) [L.IsLeftAdjoint] [∀ F : C ⥤ H, L.HasLeftKanExtension F]

end IsLeftAdjoint

section Monoidal

open MonoidalCategory Limits

variable (L) (H) [MonoidalCategory H] [∀ F : C ⥤ H, L.HasPointwiseLeftKanExtension F]

noncomputable instance lanOplaxMonoidal : (L.lan : (C ⥤ H) ⥤ (D ⥤ H)).OplaxMonoidal :=
  (L.lanAdjunction H).leftAdjointOplaxMonoidal

instance isMonoidal_lanAdjunction : (L.lanAdjunction H).IsMonoidal := by
  let := (L.lanAdjunction H).leftAdjointOplaxMonoidal
  infer_instance

variable {H}

@[reassoc (attr := simp)]
lemma lanUnit_app_app_δ_app (P Q : C ⥤ H) (c : C) :
    (L.lanUnit.app (P ⊗ Q)).app c ≫ (OplaxMonoidal.δ L.lan P Q).app (L.obj c) =
      (L.lanUnit.app P).app c ⊗ₘ (L.lanUnit.app Q).app c := by
  simpa using congr_app (Adjunction.unit_app_tensor_comp_map_δ (L.lanAdjunction H) P Q) c

@[reassoc (attr := simp)]
lemma lanUnit_app_app_η_app (c : C) :
    (L.lanUnit.app (𝟙_ (C ⥤ H))).app c ≫ (OplaxMonoidal.η (L.lan (H := H))).app (L.obj c) =
      𝟙 _ := by
  simpa using congr_app (Adjunction.unit_app_unit_comp_map_η (L.lanAdjunction H)) c

instance isIso_lan_δ [∀ X : D, IsSifted (CostructuredArrow L X)]
    [∀ (X : D) (M : H), PreservesColimitsOfShape (CostructuredArrow L X) (tensorLeft M)]
    [∀ (X : D) (M : H), PreservesColimitsOfShape (CostructuredArrow L X) (tensorRight M)]
    (P Q : C ⥤ H) : IsIso (OplaxMonoidal.δ L.lan P Q) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro X
  have : PreservesColimit₂ (CostructuredArrow.proj L X ⋙ P) (CostructuredArrow.proj L X ⋙ Q)
      (curriedTensor H) :=
    PreservesColimit₂.of_preservesColimits_in_each_variable _
  let φ : (LeftExtension.mk _ (L.leftKanExtensionUnit (P ⊗ Q))).coconeAt X ⟶
      ((LeftExtension.mk _ (L.leftKanExtensionUnit P)).coconeAt X).tensor
        ((LeftExtension.mk _ (L.leftKanExtensionUnit Q)).coconeAt X) :=
    { hom := (OplaxMonoidal.δ L.lan P Q).app X
      w f := by
        -- `LeftExtension.coconeAt_ι_app` produces a goal that is not type correct at reducible
        -- transparency, since `L.leftKanExtension P` is only defeq to `L.lan.obj P`
        change ((L.lanUnit.app (P ⊗ Q)).app f.left ≫ (L.lan.obj (P ⊗ Q)).map f.hom) ≫
            (OplaxMonoidal.δ L.lan P Q).app X =
          ((L.lanUnit.app P).app f.left ≫ (L.lan.obj P).map f.hom) ⊗ₘ
            ((L.lanUnit.app Q).app f.left ≫ (L.lan.obj Q).map f.hom)
        rw [Category.assoc, (OplaxMonoidal.δ L.lan P Q).naturality f.hom,
          lanUnit_app_app_δ_app_assoc]
        exact tensorHom_comp_tensorHom _ _ _ _ }
  have := IsColimit.hom_isIso (L.isPointwiseLeftKanExtensionLeftKanExtensionUnit (P ⊗ Q) X)
    ((L.isPointwiseLeftKanExtensionLeftKanExtensionUnit P X).tensor
      (L.isPointwiseLeftKanExtensionLeftKanExtensionUnit Q X)) φ
  exact (Cocone.forget _).map_isIso φ

instance isIso_lan_η [∀ X : D, IsConnected (CostructuredArrow L X)] :
    IsIso (OplaxMonoidal.η (L.lan (H := H))) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro X
  let φ : (LeftExtension.mk _ (L.leftKanExtensionUnit (𝟙_ (C ⥤ H)))).coconeAt X ⟶
      constCocone (CostructuredArrow L X) (𝟙_ H) :=
    { hom := (OplaxMonoidal.η (L.lan (H := H))).app X
      w f := by
        change ((L.lanUnit.app (𝟙_ (C ⥤ H))).app f.left ≫
            (L.lan.obj (𝟙_ (C ⥤ H))).map f.hom) ≫ (OplaxMonoidal.η (L.lan (H := H))).app X =
          𝟙 (𝟙_ H)
        rw [Category.assoc, (OplaxMonoidal.η (L.lan (H := H))).naturality f.hom,
          lanUnit_app_app_η_app_assoc]
        rfl }
  have := IsColimit.hom_isIso (L.isPointwiseLeftKanExtensionLeftKanExtensionUnit _ X)
    (isColimitConstCocone _ _) φ
  exact (Cocone.forget _).map_isIso φ

end Monoidal

end CategoryTheory.Functor
end
end

/-! ### WeilConjectures.Mathlib.CategoryTheory.Monoidal.FunctorCategory -/
section
section

namespace CategoryTheory

variable {C D : Type*} [Category* C] [Category* D]

instance Functor.Braided.whiskeringLeft (E : Type*) [Category* E] [MonoidalCategory E]
    [BraidedCategory E] (F : C ⥤ D) : ((whiskeringLeft _ _ E).obj F).Braided where
  braided X Y := by
    ext c
    exact (Category.id_comp _).trans (Category.comp_id _).symm

end CategoryTheory
end
end

/-! ### WeilConjectures.Mathlib.CategoryTheory.Monoidal.Functor -/
section
section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor.LaxMonoidal

open MonoidalCategory

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

@[instance_reducible]
def transport {F G : C ⥤ D} [F.LaxMonoidal] (i : F ≅ G) : G.LaxMonoidal where
  ε := ε F ≫ i.hom.app _
  μ X Y := (i.inv.app X ⊗ₘ i.inv.app Y) ≫ μ F X Y ≫ i.hom.app (X ⊗ Y)
  μ_natural_left f X' := by
    simp only [Category.assoc, NatTrans.whiskerRight_app_tensor_app_assoc i.inv i.inv,
      μ_natural_left_assoc, ← i.hom.naturality]
  μ_natural_right X' f := by
    simp only [Category.assoc, NatTrans.whiskerLeft_app_tensor_app_assoc i.inv i.inv,
      μ_natural_right_assoc, ← i.hom.naturality]
  associativity X Y Z := by
    rw [comp_whiskerRight, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
      MonoidalCategory.whiskerLeft_comp, ← tensorHom_id (i.hom.app (X ⊗ Y)),
      ← id_tensorHom (G.obj X) (i.hom.app (Y ⊗ Z))]
    simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id_app,
      Category.id_comp]
    rw [id_tensorHom, tensorHom_id, ← whisker_exchange_assoc (μ F X Y) (i.inv.app Z),
      whisker_exchange_assoc (i.inv.app X) (μ F Y Z), ← tensorHom_def_assoc,
      whisker_exchange_assoc (i.inv.app X) (i.inv.app Y ⊗ₘ i.inv.app Z),
      ← tensorHom_def_assoc, ← i.hom.naturality, associativity_assoc,
      associator_naturality_assoc]
  left_unitality X := by
    rw [comp_whiskerRight, ← tensorHom_id (i.hom.app (𝟙_ C)), Category.assoc, Category.assoc,
      tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id_app, Category.id_comp, id_tensorHom,
      ← whisker_exchange_assoc, Category.assoc, ← i.hom.naturality, ← left_unitality_assoc]
    simp
  right_unitality X := by
    rw [MonoidalCategory.whiskerLeft_comp, ← id_tensorHom (G.obj X) (i.hom.app (𝟙_ C)),
      Category.assoc, Category.assoc, tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id_app,
      Category.id_comp, tensorHom_id, whisker_exchange_assoc, Category.assoc, ← i.hom.naturality,
      ← right_unitality_assoc]
    simp

@[reassoc]
lemma transport_μ {F G : C ⥤ D} [F.LaxMonoidal] (i : F ≅ G) (X Y : C) :
    letI := transport i
    μ G X Y = (i.inv.app X ⊗ₘ i.inv.app Y) ≫ μ F X Y ≫ i.hom.app (X ⊗ Y) :=
  rfl

variable (F : C ⥤ D) [F.LaxMonoidal] [IsIso (ε F)]

end CategoryTheory.Functor.LaxMonoidal

namespace CategoryTheory.Adjunction

open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {F : C ⥤ D} {G : D ⥤ C} [F.OplaxMonoidal] [G.LaxMonoidal] (adj : F ⊣ G) [adj.IsMonoidal]

end CategoryTheory.Adjunction

namespace CategoryTheory.Functor

open MonoidalCategory

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] {F : D ⥤ C}

end CategoryTheory.Functor
end
end

/-! ### WeilConjectures.Mathlib.CategoryTheory.Monoidal.NaturalTransformation -/
section
section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor.LaxMonoidal

open MonoidalCategory

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

lemma natTransIsMonoidal_of_transport {F G : C ⥤ D} [F.LaxMonoidal] (i : F ≅ G) :
    letI := transport i
    i.hom.IsMonoidal := by
  let := transport i
  refine ⟨rfl, fun X Y ↦ ?_⟩
  simp [transport_μ, tensorHom_comp_tensorHom_assoc]

end CategoryTheory.Functor.LaxMonoidal

namespace CategoryTheory

open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal Adjunction

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {L₁ L₂ : C ⥤ D} {R₁ R₂ : D ⥤ C}
  (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
  [L₁.OplaxMonoidal] [L₂.OplaxMonoidal] [R₁.LaxMonoidal] [R₂.LaxMonoidal]
  [adj₁.IsMonoidal] [adj₂.IsMonoidal]

@[reassoc]
lemma conjugateEquiv_symm_app_unit_comp_η (e : R₁ ⟶ R₂) [NatTrans.IsMonoidal e] :
    ((conjugateEquiv adj₁ adj₂).symm e).app (𝟙_ C) ≫ η L₁ = η L₂ := by
  apply (adj₂.homEquiv _ _).injective
  rw [homEquiv_unit, homEquiv_unit, Functor.map_comp, ← Category.assoc,
    ← unit_conjugateEquiv_symm, Category.assoc, ← e.naturality,
    unit_app_unit_comp_map_η_assoc, NatTrans.IsMonoidal.unit,
    unit_app_unit_comp_map_η]

@[reassoc]
lemma conjugateEquiv_symm_app_tensor_comp_δ (e : R₁ ⟶ R₂) [NatTrans.IsMonoidal e]
    (X Y : C) :
    ((conjugateEquiv adj₁ adj₂).symm e).app (X ⊗ Y) ≫ δ L₁ X Y =
      δ L₂ X Y ≫ (((conjugateEquiv adj₁ adj₂).symm e).app X ⊗ₘ
        ((conjugateEquiv adj₁ adj₂).symm e).app Y) := by
  apply (adj₂.homEquiv _ _).injective
  rw [homEquiv_unit, homEquiv_unit, Functor.map_comp, Functor.map_comp, ← Category.assoc,
    ← unit_conjugateEquiv_symm, Category.assoc, ← e.naturality,
    unit_app_tensor_comp_map_δ_assoc, NatTrans.IsMonoidal.tensor,
    tensorHom_comp_tensorHom_assoc, unit_conjugateEquiv_symm adj₁ adj₂ e X,
    unit_conjugateEquiv_symm adj₁ adj₂ e Y, ← tensorHom_comp_tensorHom_assoc,
    Functor.LaxMonoidal.μ_natural, unit_app_tensor_comp_map_δ_assoc]

include adj₁ adj₂ in
lemma isIso_η_of_conjugateIso (e : R₂ ≅ R₁) [NatTrans.IsMonoidal e.hom] [IsIso (η L₂)] :
    IsIso (η L₁) := by
  have : IsIso (((conjugateEquiv adj₁ adj₂).symm e.inv).app (𝟙_ C) ≫ η L₁) := by
    rw [conjugateEquiv_symm_app_unit_comp_η]
    infer_instance
  exact IsIso.of_isIso_comp_left (((conjugateEquiv adj₁ adj₂).symm e.inv).app (𝟙_ C)) _

include adj₁ adj₂ in
lemma isIso_δ_of_conjugateIso (e : R₂ ≅ R₁) [NatTrans.IsMonoidal e.hom] (X Y : C)
    [IsIso (δ L₂ X Y)] : IsIso (δ L₁ X Y) := by
  have : IsIso (((conjugateEquiv adj₁ adj₂).symm e.inv).app (X ⊗ Y) ≫ δ L₁ X Y) := by
    rw [conjugateEquiv_symm_app_tensor_comp_δ]
    infer_instance
  exact IsIso.of_isIso_comp_left (((conjugateEquiv adj₁ adj₂).symm e.inv).app (X ⊗ Y)) _

end CategoryTheory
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

noncomputable instance sheafToPresheafLaxMonoidal : (sheafToPresheaf J A).LaxMonoidal :=
  (sheafificationAdjunction J A).rightAdjointLaxMonoidal

namespace Functor

variable [F.IsContinuous J K] [(K.W (A := A)).IsMonoidal] [HasWeakSheafify K A]

noncomputable def sheafToPresheafCompWhiskeringLeftCompPresheafToSheafIso :
    sheafToPresheaf K A ⋙ (whiskeringLeft _ _ A).obj F.op ⋙ presheafToSheaf J A ≅
      F.sheafPushforwardContinuous A J K :=
  isoWhiskerLeft (F.sheafPushforwardContinuous A J K)
      (asIso (sheafificationAdjunction J A).counit) ≪≫
    (F.sheafPushforwardContinuous A J K).rightUnitor

noncomputable instance sheafPushforwardContinuousLaxMonoidal :
    (F.sheafPushforwardContinuous A J K).LaxMonoidal :=
  LaxMonoidal.transport (sheafToPresheafCompWhiskeringLeftCompPresheafToSheafIso F A J K)

end Functor

namespace Functor.sheafPullbackConstruction

open Limits MonoidalCategory OplaxMonoidal

variable [F.IsContinuous J K] [(K.W (A := A)).IsMonoidal] [HasWeakSheafify K A]
  [∀ P : Cᵒᵖ ⥤ A, F.op.HasPointwiseLeftKanExtension P]

noncomputable instance sheafPullbackOplaxMonoidal : (sheafPullback F A J K).OplaxMonoidal :=
  (sheafAdjunctionContinuous F A J K).leftAdjointOplaxMonoidal

instance isMonoidal_sheafAdjunctionContinuous :
    (sheafAdjunctionContinuous F A J K).IsMonoidal := by
  let := (sheafAdjunctionContinuous F A J K).leftAdjointOplaxMonoidal
  infer_instance

noncomputable def sheafToPresheafCompWhiskeringLeftIsoPushforward :
    sheafToPresheaf K A ⋙ (whiskeringLeft _ _ A).obj F.op ≅
      F.sheafPushforwardContinuous A J K ⋙ sheafToPresheaf J A :=
  have : IsIso (whiskerLeft (sheafToPresheaf K A ⋙ (whiskeringLeft _ _ A).obj F.op)
      (sheafificationAdjunction J A).unit) := by
    rw [NatTrans.isIso_iff_isIso_app]
    exact fun P ↦ isIso_toSheafify J ((F.sheafPushforwardContinuous A J K).obj P).property
  (sheafToPresheaf K A ⋙ (whiskeringLeft _ _ A).obj F.op).rightUnitor.symm ≪≫
    asIso (whiskerLeft _ (sheafificationAdjunction J A).unit) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    isoWhiskerRight (Functor.associator _ _ _) _ ≪≫
    isoWhiskerRight (sheafToPresheafCompWhiskeringLeftCompPresheafToSheafIso F A J K) _

instance : NatTrans.IsMonoidal (sheafToPresheafCompWhiskeringLeftIsoPushforward F A J K).hom := by
  have := LaxMonoidal.natTransIsMonoidal_of_transport
    (sheafToPresheafCompWhiskeringLeftCompPresheafToSheafIso F A J K)
  dsimp only [sheafToPresheafCompWhiskeringLeftIsoPushforward, Iso.trans_hom, Iso.symm_hom,
    asIso_hom, isoWhiskerRight_hom]
  infer_instance

section Connected

variable [∀ X : Dᵒᵖ, IsConnected (CostructuredArrow F.op X)]

instance isIso_η_sheafPullback : IsIso (η (sheafPullback F A J K)) := by
  have : IsIso (η (F.op.lan ⋙ presheafToSheaf K A)) := by
    rw [comp_η]
    infer_instance
  have := isIso_η_of_conjugateIso
    ((sheafificationAdjunction J A).comp (sheafAdjunctionContinuous F A J K))
    ((F.op.lanAdjunction A).comp (sheafificationAdjunction K A))
    (sheafToPresheafCompWhiskeringLeftIsoPushforward F A J K)
  rw [comp_η] at this
  exact IsIso.of_isIso_comp_left ((sheafPullback F A J K).map (η (presheafToSheaf J A))) _

end Connected

section Sifted

variable [∀ X : Dᵒᵖ, IsSifted (CostructuredArrow F.op X)]
  [∀ (X : Dᵒᵖ) (M : A), PreservesColimitsOfShape (CostructuredArrow F.op X) (tensorLeft M)]

instance isIso_δ_sheafPullback (S T : Sheaf J A) : IsIso (δ (sheafPullback F A J K) S T) := by
  have (X : Dᵒᵖ) (M : A) : PreservesColimitsOfShape (CostructuredArrow F.op X) (tensorRight M) :=
    preservesColimitsOfShape_of_natIso (BraidedCategory.tensorLeftIsoTensorRight M)
  have : IsIso (δ (F.op.lan ⋙ presheafToSheaf K A) S.obj T.obj) := by
    rw [comp_δ]
    infer_instance
  have := isIso_δ_of_conjugateIso
    ((sheafificationAdjunction J A).comp (sheafAdjunctionContinuous F A J K))
    ((F.op.lanAdjunction A).comp (sheafificationAdjunction K A))
    (sheafToPresheafCompWhiskeringLeftIsoPushforward F A J K) S.obj T.obj
  rw [comp_δ] at this
  have : IsIso (δ (sheafPullback F A J K) ((presheafToSheaf J A).obj S.obj)
      ((presheafToSheaf J A).obj T.obj)) :=
    IsIso.of_isIso_comp_left ((sheafPullback F A J K).map (δ (presheafToSheaf J A) S.obj T.obj)) _
  let εS : (presheafToSheaf J A).obj S.obj ⟶ S := (sheafificationAdjunction J A).counit.app S
  let εT : (presheafToSheaf J A).obj T.obj ⟶ T := (sheafificationAdjunction J A).counit.app T
  have : IsIso ((sheafPullback F A J K).map (εS ⊗ₘ εT) ≫ δ (sheafPullback F A J K) S T) := by
    rw [← δ_natural]
    infer_instance
  exact IsIso.of_isIso_comp_left ((sheafPullback F A J K).map (εS ⊗ₘ εT)) _

end Sifted

noncomputable instance sheafPullbackMonoidal
    [∀ X : Dᵒᵖ, IsSifted (CostructuredArrow F.op X)]
    [∀ (X : Dᵒᵖ) (M : A), PreservesColimitsOfShape (CostructuredArrow F.op X) (tensorLeft M)] :
    (sheafPullback F A J K).Monoidal :=
  .ofOplaxMonoidal _

end Functor.sheafPullbackConstruction

section PushforwardUnit

open MonoidalCategory

namespace Functor

open LaxMonoidal

variable {C : Type*} [Category C] {D : Type*} [Category D] (F : C ⥤ D)
  (A : Type*) [Category A] [MonoidalCategory A] [BraidedCategory A]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  [(J.W (A := A)).IsMonoidal] [HasWeakSheafify J A] [F.IsContinuous J K]
  [(K.W (A := A)).IsMonoidal] [HasWeakSheafify K A]

attribute [local instance] Sheaf.monoidalCategory

end Functor

namespace Sheaf

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C : Type*} [Category C] {A : Type*} [Category A] [MonoidalCategory A]
  {J : GrothendieckTopology C} [(J.W (A := A)).IsMonoidal] [HasWeakSheafify J A]

attribute [local instance] Sheaf.monoidalCategory

end Sheaf

namespace Functor

open LaxMonoidal

attribute [local instance] Sheaf.monoidalCategory

variable {C : Type*} [Category C] (A : Type*) [Category A] [MonoidalCategory A]
  [BraidedCategory A] (J : GrothendieckTopology C) [(J.W (A := A)).IsMonoidal]
  [HasWeakSheafify J A]

end Functor

end PushforwardUnit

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

omit [MonoidalPreadditive A] in
lemma flat_presheafToSheaf_obj (P : Cᵒᵖ ⥤ A) (hP : ∀ U, ObjectProperty.flat (P.obj U)) :
    ObjectProperty.flat ((presheafToSheaf J A).obj P) := by
  rw [ObjectProperty.flat_iff_preservesFiniteLimits]
  have (U : Cᵒᵖ) : PreservesFiniteLimits (tensorLeft (P.obj U)) :=
    (ObjectProperty.flat_iff_preservesFiniteLimits _).1 (hP U)
  have : PreservesFiniteLimits (tensorLeft P) :=
    preservesFiniteLimits_of_evaluation _ fun U ↦
      inferInstanceAs (PreservesFiniteLimits ((evaluation Cᵒᵖ A).obj U ⋙ tensorLeft (P.obj U)))
  let e : tensorLeft ((presheafToSheaf J A).obj P) ≅
      sheafToPresheaf J A ⋙ tensorLeft P ⋙ presheafToSheaf J A :=
    (Functor.leftUnitor _).symm ≪≫
      Functor.isoWhiskerRight (asIso (sheafificationAdjunction J A).counit).symm _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (sheafToPresheaf J A) (Sheaf.presheafToSheafCompTensorLeftIso P)
  exact preservesFiniteLimits_of_natIso e.symm

omit [MonoidalPreadditive A] in
theorem exists_flat_separator_sheaf_of_essentiallySmall
    (hA : ∃ G : A, IsSeparator G ∧ ObjectProperty.flat G) :
    ∃ G : Sheaf J A, IsSeparator G ∧ ObjectProperty.flat G := by
  obtain ⟨G, hG, hG'⟩ := hA
  have : HasCoproducts.{u} A := hasCoproducts_shrink.{u, u + 1}
  have := IsGrothendieckAbelian.hasColimitsOfShape_discrete.{_, _, u + 1} (Sheaf J A) (C × Unit)
  have hflat (U : C) (V : Cᵒᵖ) : ObjectProperty.flat ((Presheaf.freeYoneda U G).obj V) := by
    have := IsGrothendieckAbelian.hasColimitsOfShape_discrete.{_, _, u + 1} A
      (ULift.{u + 1} (V.unop ⟶ U))
    exact ObjectProperty.prop_of_iso _
      (Sigma.whiskerEquiv (f := fun _ : ULift.{u + 1} (V.unop ⟶ U) ↦ G) Equiv.ulift
        fun _ ↦ Iso.refl G)
      (ObjectProperty.flat_coproduct _ fun _ ↦ hG')
  exact ⟨_, Sheaf.isSeparator J (S := fun _ : Unit ↦ G) (by simpa using! hG),
    ObjectProperty.flat_coproduct _ fun _ ↦ flat_presheafToSheaf_obj A J _ (hflat _)⟩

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

/-! ### WeilConjectures.CategoryTheory.Monoidal.DerivedBraided -/
section
section

namespace CategoryTheory

open MonoidalCategory _root_.CategoryTheory.Functor

variable {C D : Type*} [Category C] [Category D] [MonoidalCategory C] [BraidedCategory C]
  (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W] [W.ContainsIdentities]

namespace DerivedMonoidal

local notation "L'" => toDerivedMonoidal L W

variable [L.HasDerivedMonoidalCategory W]

section Transfer

variable {L W}

end Transfer

section KFlat

variable [W.RespectsIso] [W.localizerMorphismKFlat.IsLeftDerivabilityStructure]
  [W.HasTwoOutOfThreeProperty]

open Functor.LaxMonoidal

end KFlat

end DerivedMonoidal

end CategoryTheory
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

section

variable [MonoidalCategory C] [MonoidalClosed C] [MonoidalPreadditive C] [BraidedCategory C]
  [Qh.HasDerivedMonoidalCategory (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))]

noncomputable instance monoidalCategoryOfMonoidalClosedBraidedCategory :
  MonoidalCategory (DerivedCategory C) := inferInstance

end

variable [MonoidalCategory C] [MonoidalClosed C] [MonoidalPreadditive C] [BraidedCategory C]

end DerivedCategory
end
end

/-! ### WeilConjectures.CategoryTheory.DerivedCategory.Complete.DefsOld -/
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

#print axioms realInlineCone
