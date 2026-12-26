/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.Tactic.HEqCongr
public import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.UniformizerSquareData.DiagonalCoefficientRouteEquations
public import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.DiagonalExtMateSquare

/-! # The proved endpoint criterion for the concrete coefficient routes
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option genSizeOf false
set_option genInjectivity false
set_option synthInstance.maxSize 4096
universe u v u' v'
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite
open scoped CategoryTheory.Obj CategoryTheory.Functor
namespace AlgebraicGeometry.ProEtale.DiagonalCoefficients

-- Use the module-sheaf abelian structure of GeoCartierClass.
attribute [local instance 100000] sheafIsAbelian
attribute [local instance 200000] AlgebraicGeometry.ProEtale.diagonalAbSheafAbelian
attribute [local instance 300000] CommRing.toRing
attribute [local instance 400000] AlgebraicGeometry.ProEtale.diagonalModuleSheafAbelian

attribute [local irreducible] geoCartierConstant geoCartierLine
  quotientLine quotientLineMap cyclicLine cyclicLineMap
  derivedScalars QuotientLineRealization finiteRealizedClass CyclicCartierFrame.reduce
  Functor.mapDerivedCategory Functor.mapDerivedCategorySingleFunctor Endpoint.shift
  Functor.leftDerivedFunctor Mod.derivedExtendMapDerivedCategoryAdjunction
  DerivedCategory.singleFunctorIsoCompQ
  DerivedCategory HasDerivedCategory.ofHasKInjectiveResolutions
  CondensedRing.lowerStar Profinite.continuousMapRingSheaf
  HasDerivedCategory.standard HasDerivedCategory.ofIsGrothendieckAbelian
  DerivedCategory.singleFunctors HomotopyCategory.singleFunctors

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

attribute [local irreducible] Ext.homEquiv Ext.comp Ext.mk₀ Ext.mapExactFunctor
attribute [local semireducible] CyclicCartierFrame.reduce

section Generic

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory C] [HasExt C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory D] [HasExt D]
  (H : D ⥤ C) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  {B : Type*} [Category B]
  (F : B ⥤ DerivedCategory C) (G : B ⥤ DerivedCategory D)
  {I : Type*} (τ : I → (F ⟶ G ⋙ H.mapDerivedCategory)) (P : I → Prop)
  {S T : B} {X Y : C} {X' Y' : D}
  (sR : F.obj S ≅ (DerivedCategory.singleFunctor C 0).obj X)
  (sA : G.obj S ≅ (DerivedCategory.singleFunctor D 0).obj X')
  (tR : F.obj T ⟶ ((DerivedCategory.singleFunctor C 0).obj Y)⟦(2 : ℤ)⟧)
  (tA : G.obj T ⟶ ((DerivedCategory.singleFunctor D 0).obj Y')⟦(2 : ℤ)⟧)
  (β : S ⟶ T) (r : Ext X Y 2) (a : Ext X' Y' 2)
  (η : X ⟶ H.obj X') (θ : Y ⟶ H.obj Y')

/-- The source hypothesis of `finiteCoefficient_extSquare_of_endpoints`. -/
private def SourceHyp : Prop :=
  ∃! i : I, P i ∧ (τ i).app S ≫ H.mapDerivedCategory.map sA.hom ≫
      (H.mapDerivedCategorySingleFunctor 0).hom.app X' =
    sR.hom ≫ (DerivedCategory.singleFunctor C 0).map η

/-- The target hypothesis of `finiteCoefficient_extSquare_of_endpoints`. -/
private def TargetHyp : Prop :=
  ∀ i : I, P i → (τ i).app T ≫ H.mapDerivedCategory.map tA ≫
      (H.mapDerivedCategory.commShiftIso (2 : ℤ)).hom.app _ ≫
      ((H.mapDerivedCategorySingleFunctor 0).hom.app Y')⟦(2 : ℤ)⟧' =
    tR ≫ ((DerivedCategory.singleFunctor C 0).map θ)⟦(2 : ℤ)⟧'

/-- The realization hypothesis of `finiteCoefficient_extSquare_of_endpoints` for `F`. -/
private def RealizedHyp : Prop :=
  sR.hom ≫ r.hom = F.map β ≫ tR

/-- The realization hypothesis of `finiteCoefficient_extSquare_of_endpoints` for `G`. -/
private def AlgebraicHyp : Prop :=
  sA.hom ≫ a.hom = G.map β ≫ tA

/-- The conclusion of `finiteCoefficient_extSquare_of_endpoints`. -/
private def ExtSquare : Prop :=
  (Ext.mk₀ η).comp (a.mapExactFunctor H) (zero_add 2) = r.comp (Ext.mk₀ θ) (add_zero 2)

private theorem extSquare_of_hyps
    (hs : SourceHyp H F G τ P sR sA η) (ht : TargetHyp H F G τ P tR tA θ)
    (hr : RealizedHyp F sR tR β r) (ha : AlgebraicHyp G sA tA β a) :
    ExtSquare H r a η θ :=
  finiteCoefficient_extSquare_of_endpoints H F G τ P sR sA tR tA β r a η θ hs ht hr ha

end Generic

private theorem endpointSquare_instance
    (l : ℕ) [Fact l.Prime] (Y : Scheme.{u})
    (E : PadicAlgCl.FiniteIntermediateField l) (π : PadicAlgCl.integers l E) (n : ℕ)
    (A : Type (u + 1)) [CommRing A]
    (hA : ((l ^ (n + 1) : ℕ) : A) = 0)
    (q : UniformizerSquareData l Y E π n A hA) :
    SourceHyp q.restriction q.cyclicFunctor q.quotientFunctor
      (fun s : q.quotientRight ≅ q.restriction ⋙ q.cyclicRight ↦ q.comparison s)
      (fun s ↦ q.RestrictionNormalized s) q.cyclicSource q.quotientSource q.sourceMap →
    TargetHyp q.restriction q.cyclicFunctor q.quotientFunctor
      (fun s : q.quotientRight ≅ q.restriction ⋙ q.cyclicRight ↦ q.comparison s)
      (fun s ↦ q.RestrictionNormalized s) q.cyclicTarget q.quotientTarget q.lineMap →
    RealizedHyp (F := q.cyclicFunctor) q.cyclicSource q.cyclicTarget q.route.initial.delta
      (q.cyclic.reduce l Y n q.route.initial.delta) →
    AlgebraicHyp (G := q.quotientFunctor) q.quotientSource q.quotientTarget
      q.route.initial.delta
      (finiteRealizedClass (L := quotientLine l E π n) (l ^ (n + 1)) hA Y
        q.eW q.lineW.endpoint.iso q.sourceComparison.iso q.route.final.delta) →
    ExtSquare q.restriction (q.cyclic.reduce l Y n q.route.initial.delta)
      (finiteRealizedClass (L := quotientLine l E π n) (l ^ (n + 1)) hA Y
        q.eW q.lineW.endpoint.iso q.sourceComparison.iso q.route.final.delta)
      q.sourceMap q.lineMap :=
  extSquare_of_hyps q.restriction q.cyclicFunctor q.quotientFunctor
    (fun s : q.quotientRight ≅ q.restriction ⋙ q.cyclicRight ↦ q.comparison s)
    (fun s ↦ q.RestrictionNormalized s)
    q.cyclicSource q.quotientSource q.cyclicTarget q.quotientTarget q.route.initial.delta
    (q.cyclic.reduce l Y n q.route.initial.delta)
    (finiteRealizedClass (L := quotientLine l E π n) (l ^ (n + 1)) hA Y
      q.eW q.lineW.endpoint.iso q.sourceComparison.iso q.route.final.delta)
    q.sourceMap q.lineMap

private theorem endpointSquare_source
    (l : ℕ) [Fact l.Prime] (Y : Scheme.{u})
    (E : PadicAlgCl.FiniteIntermediateField l) (π : PadicAlgCl.integers l E) (n : ℕ)
    (A : Type (u + 1)) [CommRing A]
    (hA : ((l ^ (n + 1) : ℕ) : A) = 0)
    (q : UniformizerSquareData l Y E π n A hA)
    (h :
    (∃! i : q.quotientRight ≅ q.restriction ⋙ q.cyclicRight,
        q.RestrictionNormalized i ∧
          (q.comparison i).app
                ((DerivedCategory.singleFunctor
                    (Modules (Profinite.continuousMapRingObj ℤ_[l]) (diagonalSurface Y)) 0).obj
                  (source (Profinite.continuousMapRingObj ℤ_[l]) Y)) ≫
              q.restriction.mapDerivedCategory.map q.quotientSource.hom ≫
                (q.restriction.mapDerivedCategorySingleFunctor 0).hom.app
                  ((diagonalImmersion Y)_*[ModuleCat A].obj
                    (geoCartierConstant A (ProjectiveLine Y))) =
            q.cyclicSource.hom ≫
              (DerivedCategory.singleFunctor (Sheaf (Scheme.ProEt.topology (diagonalSurface Y))
                  (ModuleCat (diagonalResidue l n))) 0).map q.sourceMap)) :
    SourceHyp (H := q.restriction) (F := q.cyclicFunctor) (G := q.quotientFunctor)
      (fun s : q.quotientRight ≅ q.restriction ⋙ q.cyclicRight ↦ q.comparison s)
      (fun s ↦ q.RestrictionNormalized s) q.cyclicSource q.quotientSource q.sourceMap := by
  delta SourceHyp; exact cast (by heq_congr) h

private theorem endpointSquare_target
    (l : ℕ) [Fact l.Prime] (Y : Scheme.{u})
    (E : PadicAlgCl.FiniteIntermediateField l) (π : PadicAlgCl.integers l E) (n : ℕ)
    (A : Type (u + 1)) [CommRing A]
    (hA : ((l ^ (n + 1) : ℕ) : A) = 0)
    (q : UniformizerSquareData l Y E π n A hA)
    (h :
      (∀ i : q.quotientRight ≅ q.restriction ⋙ q.cyclicRight,
          q.RestrictionNormalized i →
            (q.comparison i).app
                  ((shiftFunctor (DerivedCategory
                      (Modules (Profinite.continuousMapRingObj ℤ_[l]) (diagonalSurface Y))) 2).obj
                    ((DerivedCategory.singleFunctor
                        (Modules (Profinite.continuousMapRingObj ℤ_[l]) (diagonalSurface Y)) 0).obj
                      (zlLine l (diagonalSurface Y)))) ≫
                q.restriction.mapDerivedCategory.map q.quotientTarget ≫
                  (q.restriction.mapDerivedCategory.commShiftIso (2 : ℤ)).hom.app
                      ((DerivedCategory.singleFunctor
                          (Sheaf (Scheme.ProEt.topology (diagonalSurface Y)) (ModuleCat A)) 0).obj
                        (geoCartierLine A (l ^ (n + 1)) hA (diagonalSurface Y))) ≫
                    (shiftFunctor (DerivedCategory
                        (Sheaf (Scheme.ProEt.topology (diagonalSurface Y))
                          (ModuleCat (diagonalResidue l n)))) 2).map
                      ((q.restriction.mapDerivedCategorySingleFunctor 0).hom.app
                        (geoCartierLine A (l ^ (n + 1)) hA (diagonalSurface Y))) =
              q.cyclicTarget ≫
                (shiftFunctor (DerivedCategory (Sheaf (Scheme.ProEt.topology (diagonalSurface Y))
                    (ModuleCat (diagonalResidue l n)))) 2).map
                  ((DerivedCategory.singleFunctor (Sheaf (Scheme.ProEt.topology (diagonalSurface Y))
                      (ModuleCat (diagonalResidue l n))) 0).map q.lineMap))) :
    TargetHyp (H := q.restriction) (F := q.cyclicFunctor) (G := q.quotientFunctor)
      (fun s : q.quotientRight ≅ q.restriction ⋙ q.cyclicRight ↦ q.comparison s)
      (fun s ↦ q.RestrictionNormalized s) q.cyclicTarget q.quotientTarget q.lineMap := by
  delta TargetHyp; intro i hi; exact cast (by heq_congr) (h i hi)

private theorem endpointSquare_realized
    (l : ℕ) [Fact l.Prime] (Y : Scheme.{u})
    (E : PadicAlgCl.FiniteIntermediateField l) (π : PadicAlgCl.integers l E) (n : ℕ)
    (A : Type (u + 1)) [CommRing A]
    (hA : ((l ^ (n + 1) : ℕ) : A) = 0)
    (q : UniformizerSquareData l Y E π n A hA)
    (h :
        q.cyclicSource.hom ≫
              Ext.hom (CyclicCartierFrame.reduce l Y n q.cyclic q.route.initial.delta) =
            q.cyclicFunctor.map q.route.initial.delta ≫ q.cyclicTarget) :
    RealizedHyp (F := q.cyclicFunctor) q.cyclicSource q.cyclicTarget q.route.initial.delta
      (q.cyclic.reduce l Y n q.route.initial.delta) := h

private theorem endpointSquare_algebraic
    (l : ℕ) [Fact l.Prime] (Y : Scheme.{u})
    (E : PadicAlgCl.FiniteIntermediateField l) (π : PadicAlgCl.integers l E) (n : ℕ)
    (A : Type (u + 1)) [CommRing A]
    (hA : ((l ^ (n + 1) : ℕ) : A) = 0)
    (q : UniformizerSquareData l Y E π n A hA)
    (h :
          q.quotientSource.hom ≫
                Ext.hom
                  (finiteRealizedClass (l ^ (n + 1)) hA Y q.eW q.lineW.endpoint.iso
                    q.sourceComparison.iso q.route.final.delta) =
              q.quotientFunctor.map q.route.initial.delta ≫ q.quotientTarget) :
    AlgebraicHyp (G := q.quotientFunctor) q.quotientSource q.quotientTarget
      q.route.initial.delta
      (finiteRealizedClass (L := quotientLine l E π n) (l ^ (n + 1)) hA Y
        q.eW q.lineW.endpoint.iso q.sourceComparison.iso q.route.final.delta) := h

private theorem endpointSquare_conclusion
    (l : ℕ) [Fact l.Prime] (Y : Scheme.{u})
    (E : PadicAlgCl.FiniteIntermediateField l) (π : PadicAlgCl.integers l E) (n : ℕ)
    (A : Type (u + 1)) [CommRing A]
    (hA : ((l ^ (n + 1) : ℕ) : A) = 0)
    (q : UniformizerSquareData l Y E π n A hA)
    (h : ExtSquare q.restriction (q.cyclic.reduce l Y n q.route.initial.delta)
      (finiteRealizedClass (L := quotientLine l E π n) (l ^ (n + 1)) hA Y
        q.eW q.lineW.endpoint.iso q.sourceComparison.iso q.route.final.delta)
      q.sourceMap q.lineMap) :
            (Ext.mk₀ q.sourceMap).comp
                (Ext.mapExactFunctor q.restriction
                  (finiteRealizedClass (l ^ (n + 1)) hA Y q.eW q.lineW.endpoint.iso
                    q.sourceComparison.iso q.route.final.delta))
                (zero_add 2) =
              Ext.comp (CyclicCartierFrame.reduce l Y n q.cyclic q.route.initial.delta)
                (Ext.mk₀ q.lineMap) (add_zero 2) := h

/-- The fully proved endpoint criterion specialized to the supplied coefficient
routes. Its four arguments are the independent source comparison, target
comparison, and two realization identities. -/
theorem UniformizerSquareData.endpointSquare
    (l : ℕ) [Fact l.Prime] (Y : Scheme.{u})
    (E : PadicAlgCl.FiniteIntermediateField l) (π : PadicAlgCl.integers l E) (n : ℕ)
    (A : Type (u + 1)) [CommRing A]
    (hA : ((l ^ (n + 1) : ℕ) : A) = 0)
    (q : UniformizerSquareData l Y E π n A hA) :
    (∃! i : q.quotientRight ≅ q.restriction ⋙ q.cyclicRight,
        q.RestrictionNormalized i ∧
          (q.comparison i).app
                ((DerivedCategory.singleFunctor
                    (Modules (Profinite.continuousMapRingObj ℤ_[l]) (diagonalSurface Y)) 0).obj
                  (source (Profinite.continuousMapRingObj ℤ_[l]) Y)) ≫
              q.restriction.mapDerivedCategory.map q.quotientSource.hom ≫
                (q.restriction.mapDerivedCategorySingleFunctor 0).hom.app
                  ((diagonalImmersion Y)_*[ModuleCat A].obj
                    (geoCartierConstant A (ProjectiveLine Y))) =
            q.cyclicSource.hom ≫
              (DerivedCategory.singleFunctor (Sheaf (Scheme.ProEt.topology (diagonalSurface Y))
                  (ModuleCat (diagonalResidue l n))) 0).map q.sourceMap) →
      (∀ i : q.quotientRight ≅ q.restriction ⋙ q.cyclicRight,
          q.RestrictionNormalized i →
            (q.comparison i).app
                  ((shiftFunctor (DerivedCategory
                      (Modules (Profinite.continuousMapRingObj ℤ_[l]) (diagonalSurface Y))) 2).obj
                    ((DerivedCategory.singleFunctor
                        (Modules (Profinite.continuousMapRingObj ℤ_[l]) (diagonalSurface Y)) 0).obj
                      (zlLine l (diagonalSurface Y)))) ≫
                q.restriction.mapDerivedCategory.map q.quotientTarget ≫
                  (q.restriction.mapDerivedCategory.commShiftIso (2 : ℤ)).hom.app
                      ((DerivedCategory.singleFunctor
                          (Sheaf (Scheme.ProEt.topology (diagonalSurface Y)) (ModuleCat A)) 0).obj
                        (geoCartierLine A (l ^ (n + 1)) hA (diagonalSurface Y))) ≫
                    (shiftFunctor (DerivedCategory
                        (Sheaf (Scheme.ProEt.topology (diagonalSurface Y))
                          (ModuleCat (diagonalResidue l n)))) 2).map
                      ((q.restriction.mapDerivedCategorySingleFunctor 0).hom.app
                        (geoCartierLine A (l ^ (n + 1)) hA (diagonalSurface Y))) =
              q.cyclicTarget ≫
                (shiftFunctor (DerivedCategory (Sheaf (Scheme.ProEt.topology (diagonalSurface Y))
                    (ModuleCat (diagonalResidue l n)))) 2).map
                  ((DerivedCategory.singleFunctor (Sheaf (Scheme.ProEt.topology (diagonalSurface Y))
                      (ModuleCat (diagonalResidue l n))) 0).map q.lineMap)) →
        q.cyclicSource.hom ≫
              Ext.hom (CyclicCartierFrame.reduce l Y n q.cyclic q.route.initial.delta) =
            q.cyclicFunctor.map q.route.initial.delta ≫ q.cyclicTarget →
          q.quotientSource.hom ≫
                Ext.hom
                  (finiteRealizedClass (l ^ (n + 1)) hA Y q.eW q.lineW.endpoint.iso
                    q.sourceComparison.iso q.route.final.delta) =
              q.quotientFunctor.map q.route.initial.delta ≫ q.quotientTarget →
            (Ext.mk₀ q.sourceMap).comp
                (Ext.mapExactFunctor q.restriction
                  (finiteRealizedClass (l ^ (n + 1)) hA Y q.eW q.lineW.endpoint.iso
                    q.sourceComparison.iso q.route.final.delta))
                (zero_add 2) =
              Ext.comp (CyclicCartierFrame.reduce l Y n q.cyclic q.route.initial.delta)
                (Ext.mk₀ q.lineMap) (add_zero 2) :=
  fun hs ht hr ha ↦ endpointSquare_conclusion l Y E π n A hA q
    (endpointSquare_instance l Y E π n A hA q
      (endpointSquare_source l Y E π n A hA q hs) (endpointSquare_target l Y E π n A hA q ht)
      (endpointSquare_realized l Y E π n A hA q hr)
      (endpointSquare_algebraic l Y E π n A hA q ha))

end AlgebraicGeometry.ProEtale.DiagonalCoefficients
