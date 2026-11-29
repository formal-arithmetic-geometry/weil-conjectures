/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.Rational.RationalScalarBalancedLocalization
public import WeilConjectures.AlgebraicGeometry.Rational.RationalScalarCompletionUnitSquare
public import WeilConjectures.AlgebraicGeometry.Rational.RationalPullComputation
import all WeilConjectures.AlgebraicGeometry.Rational.RationalOrdinaryPullbackComposition
import WeilConjectures.AlgebraicGeometry.ProEtale.Canonical.ProEtaleCanonicalAdjunctionUnit
import all WeilConjectures.AlgebraicGeometry.Pbc.PbcActualScalarPullbackSupplement
import WeilConjectures.Algebra.Homology.KFlatResolutionIndependentCoefficients

/-! # The ordinary and derived comparisons of the mixed rational square

Scalar extension along the coefficient embedding commutes with ordinary rational pullback.
The ordinary comparison is the conjugate of the identity-on-sections comparison of the right
adjoints, and the derived comparison is descended from K-flat representatives.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open CategoryTheory CategoryTheory.Limits Opposite
namespace AlgebraicGeometry.Scheme

attribute [local irreducible] Functor.sheafPullbackConstruction.sheafPullback
  proEtaleRingInverseImageComp LocallyRingedSpace.comp PresheafedSpace.comp

variable (l : ℕ) [Fact l.Prime]
variable (E F : Type u) [Field E] [Field F]
  [Algebra ℚ_[l] E] [Algebra ℚ_[l] F]
  [FiniteDimensional ℚ_[l] E] [FiniteDimensional ℚ_[l] F]
variable (i : E →ₐ[ℚ_[l]] F)

section Coefficient

variable {X Y : Scheme.{u}} (g : X ⟶ Y)
  (cE : (proEtaleSheafInverseImage g CommRingCat.{u + 1}).obj
    (rationalCoefficientSheaf l Y E) ⟶ rationalCoefficientSheaf l X E)
  (cF : (proEtaleSheafInverseImage g CommRingCat.{u + 1}).obj
    (rationalCoefficientSheaf l Y F) ⟶ rationalCoefficientSheaf l X F)

/-- Normalized rational coefficient pullbacks commute with the coefficient embedding. -/
theorem rationalMixedCoefficient_square
    (hE : rationalCoefficientRestrictionNormalized l E g cE)
    (hF : rationalCoefficientRestrictionNormalized l F g cF) :
    (proEtaleSheafInverseImage g CommRingCat.{u + 1}).map
        (rationalBalancedCoefficient l E F i Y) ≫ cF =
      cE ≫ rationalBalancedCoefficient l E F i X := by
  apply ((proEtaleSheafAdjunction g CommRingCat.{u + 1}).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  apply Sheaf.hom_ext
  ext U s
  apply rationalCoefficientValue_ext l F X
  intro x
  let := coefficientExtensionNormedField l E
  let := coefficientExtensionNormedField l F
  have h1 := hF U.unop ((rationalBalancedCoefficient l E F i Y).hom.app U s) x
  have h2 := hE U.unop s x
  exact (congrArg ULift.down h1).trans (congrArg (fun t ↦ i (ULift.down t)) h2).symm


omit [Fact l.Prime] in
/-- A threefold composite of scalar restrictions and a pushforward depends only on the
composite ring map, with identity maps on sections. -/
def rationalMixedPushforwardIso
    {RA RB : Sheaf (ProEt.topology Y) RingCat.{u + 1}}
    {SA SB SC SD : Sheaf (ProEt.topology X) RingCat.{u + 1}}
    (bY : RA ⟶ RB) (ρA : RA ⟶ (proEtaleSheafDirectImage g RingCat.{u + 1}).obj SA)
    (ρB : RB ⟶ (proEtaleSheafDirectImage g RingCat.{u + 1}).obj SB)
    (cA : SA ⟶ SC) (cB : SB ⟶ SD) (bX : SC ⟶ SD)
    (h : bY ≫ ρB ≫ (proEtaleSheafDirectImage g RingCat.{u + 1}).map cB =
      ρA ≫ (proEtaleSheafDirectImage g RingCat.{u + 1}).map cA ≫
        (proEtaleSheafDirectImage g RingCat.{u + 1}).map bX) :
    (SheafOfModules.restrictScalars.{u + 1} cB ⋙
        SheafOfModules.pushforward.{u + 1} (F := proEtaleBaseChange g) ρB) ⋙
      SheafOfModules.restrictScalars.{u + 1} bY ≅
    SheafOfModules.restrictScalars.{u + 1} bX ⋙
      (SheafOfModules.restrictScalars.{u + 1} cA ⋙
        SheafOfModules.pushforward.{u + 1} (F := proEtaleBaseChange g) ρA) :=
  SheafOfModules.pushforwardCongr (F := proEtaleBaseChange g) h

omit [Fact l.Prime] in
/-- The threefold comparison is the identity on sections. -/
theorem rationalMixedPushforwardIso_hom_app
    {RA RB : Sheaf (ProEt.topology Y) RingCat.{u + 1}}
    {SA SB SC SD : Sheaf (ProEt.topology X) RingCat.{u + 1}}
    (bY : RA ⟶ RB) (ρA : RA ⟶ (proEtaleSheafDirectImage g RingCat.{u + 1}).obj SA)
    (ρB : RB ⟶ (proEtaleSheafDirectImage g RingCat.{u + 1}).obj SB)
    (cA : SA ⟶ SC) (cB : SB ⟶ SD) (bX : SC ⟶ SD)
    (h : bY ≫ ρB ≫ (proEtaleSheafDirectImage g RingCat.{u + 1}).map cB =
      ρA ≫ (proEtaleSheafDirectImage g RingCat.{u + 1}).map cA ≫
        (proEtaleSheafDirectImage g RingCat.{u + 1}).map bX)
    (N : SheafOfModules.{u + 1} SD) (U : Y.ProEtᵒᵖ)
    (x : N.val.obj (op ((proEtaleBaseChange g).obj U.unop))) :
    ((rationalMixedPushforwardIso g bY ρA ρB cA cB bX h).hom.app N).val.app U x = x :=
  rfl

/-- The two right adjoints agree on sections, by the coefficient square. -/
def rationalMixedRightIso (hc : (proEtaleSheafInverseImage g CommRingCat.{u + 1}).map
    (rationalBalancedCoefficient l E F i Y) ≫ cF = cE ≫ rationalBalancedCoefficient l E F i X) :
    (pbcRestrict cF ⋙ proEtaleRingModuleDirectImage g (rationalCoefficientSheaf l Y F)
        ((proEtaleSheafInverseImage g CommRingCat.{u + 1}).obj
          (rationalCoefficientSheaf l Y F)) (Iso.refl _)) ⋙
      pbcRestrict (rationalBalancedCoefficient l E F i Y) ≅
    pbcRestrict (rationalBalancedCoefficient l E F i X) ⋙
      (pbcRestrict cE ⋙ proEtaleRingModuleDirectImage g (rationalCoefficientSheaf l Y E)
        ((proEtaleSheafInverseImage g CommRingCat.{u + 1}).obj
          (rationalCoefficientSheaf l Y E)) (Iso.refl _)) := by
  let L := proEtaleSheafInverseImage g CommRingCat.{u + 1}
  let D := proEtaleSheafDirectImage g CommRingCat.{u + 1}
  let ρE := proEtaleRingDirectImageMap g (rationalCoefficientSheaf l Y E)
    (L.obj (rationalCoefficientSheaf l Y E)) (Iso.refl _)
  let ρF := proEtaleRingDirectImageMap g (rationalCoefficientSheaf l Y F)
    (L.obj (rationalCoefficientSheaf l Y F)) (Iso.refl _)
  have hh : rationalBalancedCoefficient l E F i Y ≫ ρF ≫ D.map cF =
      ρE ≫ D.map cE ≫ D.map (rationalBalancedCoefficient l E F i X) := by
    have hn := (proEtaleSheafAdjunction g CommRingCat.{u + 1}).unit.naturality
      (rationalBalancedCoefficient l E F i Y)
    dsimp only [ρE, ρF, proEtaleRingDirectImageMap, Iso.refl_hom]
    erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id,
      Category.comp_id, reassoc_of% hn]
    rw [← D.map_comp, ← D.map_comp]
    exact congrArg (fun k ↦ _ ≫ D.map k) hc
  exact rationalMixedPushforwardIso g
    ((adicLisseForget Y).map (rationalBalancedCoefficient l E F i Y))
    ((adicLisseForget Y).map ρE) ((adicLisseForget Y).map ρF)
    (SA := (adicLisseForget X).obj (L.obj (rationalCoefficientSheaf l Y E)))
    (SB := (adicLisseForget X).obj (L.obj (rationalCoefficientSheaf l Y F)))
    ((adicLisseForget X).map cE) ((adicLisseForget X).map cF)
    ((adicLisseForget X).map (rationalBalancedCoefficient l E F i X))
    (congrArg ((adicLisseForget Y).map) hh)

/-- Scalar extension along the coefficient embedding commutes with ordinary rational pullback:
the conjugate of the identity-on-sections comparison of right adjoints. -/
def rationalMixedOrdinary (hc : (proEtaleSheafInverseImage g CommRingCat.{u + 1}).map
    (rationalBalancedCoefficient l E F i Y) ≫ cF = cE ≫ rationalBalancedCoefficient l E F i X) :
    pbcExtend (rationalBalancedCoefficient l E F i Y) ⋙ rationalPullModule l F g cF ≅
      rationalPullModule l E g cE ⋙ pbcExtend (rationalBalancedCoefficient l E F i X) :=
  ((conjugateIsoEquiv
    ((pbcScalarAdjunction (rationalBalancedCoefficient l E F i Y)).comp
      (rationalPullModuleAdjunction l F g cF))
    ((rationalPullModuleAdjunction l E g cE).comp
      (pbcScalarAdjunction (rationalBalancedCoefficient l E F i X)))).symm
    (rationalMixedRightIso l E F i g cE cF hc)).symm


attribute [local irreducible] rationalCoefficientSheaf in
/-- The ordinary comparison sends the pulled-back unit tensor to the unit tensor of the
pulled-back generator. -/
theorem rationalMixedOrdinary_unit (hc : (proEtaleSheafInverseImage g CommRingCat.{u + 1}).map
    (rationalBalancedCoefficient l E F i Y) ≫ cF = cE ≫ rationalBalancedCoefficient l E F i X)
    (M : pbcModules Y (rationalCoefficientSheaf l Y E)) (V : Y.ProEt) (m : M.val.obj (op V)) :
    ((rationalMixedOrdinary l E F i g cE cF hc).hom.app M).val.app
        (op ((proEtaleBaseChange g).obj V))
      (rationalCoherenceUnit l F g cF _ V
        (pbcTensorSection (rationalBalancedCoefficient l E F i Y) M (op V) 1 m)) =
    pbcTensorSection (rationalBalancedCoefficient l E F i X)
      ((rationalPullModule l E g cE).obj M) (op ((proEtaleBaseChange g).obj V)) 1
      (rationalCoherenceUnit l E g cE M V m) := by
  have h := unit_conjugateEquiv_symm
    ((rationalPullModuleAdjunction l E g cE).comp
      (pbcScalarAdjunction (rationalBalancedCoefficient l E F i X)))
    ((pbcScalarAdjunction (rationalBalancedCoefficient l E F i Y)).comp
      (rationalPullModuleAdjunction l F g cF))
    (rationalMixedRightIso l E F i g cE cF hc).inv M
  have h' := congrArg (fun f ↦ f.val.app (op V) m) h
  change ((rationalMixedRightIso l E F i g cE cF hc).inv.app _).val.app (op V)
      (((pbcScalarAdjunction (rationalBalancedCoefficient l E F i X)).unit.app _).val.app
        (op ((proEtaleBaseChange g).obj V))
        (((rationalPullModuleAdjunction l E g cE).unit.app M).val.app (op V) m)) =
    ((rationalMixedOrdinary l E F i g cE cF hc).hom.app M).val.app
      (op ((proEtaleBaseChange g).obj V))
      (((rationalPullModuleAdjunction l F g cF).unit.app _).val.app (op V)
        (((pbcScalarAdjunction (rationalBalancedCoefficient l E F i Y)).unit.app M).val.app
          (op V) m)) at h'
  have hδ (N : pbcModules X (rationalCoefficientSheaf l X F))
      (x : ((pbcRestrict (rationalBalancedCoefficient l E F i X) ⋙
        (pbcRestrict cE ⋙ proEtaleRingModuleDirectImage g (rationalCoefficientSheaf l Y E)
          ((proEtaleSheafInverseImage g CommRingCat.{u + 1}).obj
            (rationalCoefficientSheaf l Y E)) (Iso.refl _))).obj N).val.obj (op V)) :
      ((rationalMixedRightIso l E F i g cE cF hc).inv.app N).val.app (op V) x = x := rfl
  rw [hδ, WeilConjectures.FdIntegralScalarForward.pbcScalarAdjunction_unit,
    WeilConjectures.FdIntegralScalarForward.pbcScalarAdjunction_unit,
    rationalPullModule_unit, rationalPullModule_unit] at h'
  exact h'.symm

end Coefficient

section Descent

/-- Two derived functors whose computation maps are invertible on a resolving class of
complexes are isomorphic, compatibly with a given comparison of the computations. -/
theorem exists_derivedIso_of_resolutions
    {C D : Type*} [Category C] [Category D] [Abelian C] [HasDerivedCategory C]
    (P : ObjectProperty (CochainComplex C ℤ))
    (hres : ∀ K : CochainComplex C ℤ, ∃ (L : CochainComplex C ℤ) (s : L ⟶ K),
      P L ∧ QuasiIso s)
    (F G : DerivedCategory C ⥤ D) (U V : CochainComplex C ℤ ⥤ D)
    (l : DerivedCategory.Q ⋙ F ⟶ U) (r : DerivedCategory.Q ⋙ G ⟶ V)
    (b : U ≅ V) (hl : ∀ K, P K → IsIso (l.app K)) (hr : ∀ K, P K → IsIso (r.app K)) :
    ∃ e : F ≅ G, ∀ K : CochainComplex C ℤ,
      e.hom.app (DerivedCategory.Q.obj K) ≫ r.app K = l.app K ≫ b.hom.app K := by
  have hres' : ∀ K : HomotopyCategory C (.up ℤ),
      ∃ (L : ObjectProperty.FullSubcategory
          (show ObjectProperty (HomotopyCategory C (.up ℤ)) from fun K ↦ P K.as))
        (s : L.obj ⟶ K), HomotopyCategory.quasiIso C (.up ℤ) s := by
    intro K
    obtain ⟨L, s, hL, hs⟩ := hres K.as
    exact ⟨⟨(HomotopyCategory.quotient C (.up ℤ)).obj L, hL⟩,
      (HomotopyCategory.quotient C (.up ℤ)).map s,
      (HomotopyCategory.quotient_map_mem_quasiIso_iff s).2 hs⟩
  obtain ⟨e, he, -⟩ := comparison_on_resolutions P hres' F G U V l r b
    (fun K ↦ hl K.obj K.property) (fun K ↦ hr K.obj K.property)
  refine ⟨e, fun K ↦ ?_⟩
  obtain ⟨L, s, hL, hs⟩ := hres K
  have : IsIso (DerivedCategory.Q.map s) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso (C := C) s).2 hs
  rw [← cancel_epi (F.map (DerivedCategory.Q.map s))]
  have hn := e.hom.naturality (DerivedCategory.Q.map s)
  have hrn := r.naturality s
  have hln := l.naturality s
  have hbn := b.hom.naturality s
  dsimp only [Functor.comp_map] at hrn hln
  rw [reassoc_of% hn, hrn, ← Category.assoc, he L hL, Category.assoc, ← hbn,
    ← Category.assoc, ← Category.assoc, hln, Category.assoc]

end Descent

section Zeta

variable {X Y : Scheme.{u}} (g : X ⟶ Y)
  (cE : (proEtaleSheafInverseImage g CommRingCat.{u + 1}).obj
    (rationalCoefficientSheaf l Y E) ⟶ rationalCoefficientSheaf l X E)
  (cF : (proEtaleSheafInverseImage g CommRingCat.{u + 1}).obj
    (rationalCoefficientSheaf l Y F) ⟶ rationalCoefficientSheaf l X F)

/-- Computation of scalar extension followed by derived rational pullback. -/
def rationalMixedExtendPullCounit :
    DerivedCategory.Q ⋙ (pbcDerivedExtend (rationalBalancedCoefficient l E F i Y) ⋙
      rationalPullDerived l F g cF) ⟶
    (pbcExtend (rationalBalancedCoefficient l E F i Y) ⋙
      rationalPullModule l F g cF).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q where
  app P := (rationalPullDerived l F g cF).map
      (pbcComplexCounit (rationalBalancedCoefficient l E F i Y) P) ≫
    rationalPullComplexCounit l F g cF
      (((pbcExtend (rationalBalancedCoefficient l E F i Y)).mapHomologicalComplex (.up ℤ)).obj P)
  naturality P' P p := by
    have h₁ := pbcComplexCounit_naturality (rationalBalancedCoefficient l E F i Y) p
    have h₂ := rationalPullComplexCounit_naturality l F g cF
      (((pbcExtend (rationalBalancedCoefficient l E F i Y)).mapHomologicalComplex (.up ℤ)).map p)
    dsimp only [Functor.comp_map]
    rw [← Functor.map_comp_assoc, h₁, Functor.map_comp_assoc, h₂, Category.assoc]
    rfl

/-- Computation of derived rational pullback followed by scalar extension. -/
def rationalMixedPullExtendCounit :
    DerivedCategory.Q ⋙ (rationalPullDerived l E g cE ⋙
      pbcDerivedExtend (rationalBalancedCoefficient l E F i X)) ⟶
    (rationalPullModule l E g cE ⋙
      pbcExtend (rationalBalancedCoefficient l E F i X)).mapHomologicalComplex (.up ℤ) ⋙
        DerivedCategory.Q where
  app P := (pbcDerivedExtend (rationalBalancedCoefficient l E F i X)).map
      (rationalPullComplexCounit l E g cE P) ≫
    pbcComplexCounit (rationalBalancedCoefficient l E F i X)
      (((rationalPullModule l E g cE).mapHomologicalComplex (.up ℤ)).obj P)
  naturality P' P p := by
    have h₁ := rationalPullComplexCounit_naturality l E g cE p
    have h₂ := pbcComplexCounit_naturality (rationalBalancedCoefficient l E F i X)
      (((rationalPullModule l E g cE).mapHomologicalComplex (.up ℤ)).map p)
    dsimp only [Functor.comp_map]
    rw [← Functor.map_comp_assoc, h₁, Functor.map_comp_assoc, h₂, Category.assoc]
    rfl


/-- The derived mixed comparison, descended from K-flat representatives. -/
theorem rationalMixedZeta_exists (hE : rationalCoefficientRestrictionNormalized l E g cE)
    (hF : rationalCoefficientRestrictionNormalized l F g cF)
    (hc : (proEtaleSheafInverseImage g CommRingCat.{u + 1}).map
      (rationalBalancedCoefficient l E F i Y) ≫ cF =
        cE ≫ rationalBalancedCoefficient l E F i X) :
    ∃ e : pbcDerivedExtend (rationalBalancedCoefficient l E F i Y) ⋙
        rationalPullDerived l F g cF ≅
      rationalPullDerived l E g cE ⋙ pbcDerivedExtend (rationalBalancedCoefficient l E F i X),
      ∀ P : CochainComplex (pbcModules Y (rationalCoefficientSheaf l Y E)) ℤ,
        e.hom.app (DerivedCategory.Q.obj P) ≫
            (rationalMixedPullExtendCounit l E F i g cE).app P =
          (rationalMixedExtendPullCounit l E F i g cF).app P ≫
            DerivedCategory.Q.map ((NatIso.mapHomologicalComplex
              (rationalMixedOrdinary l E F i g cE cF hc) (.up ℤ)).hom.app P) := by
  let : HasSheafify (ProEt.topology Y) AddCommGrpCat.{u + 1} :=
    WeilConjectures.integralCoefficientAbSheafify.{u, 0} Y
  let : (ProEt.topology Y).WEqualsLocallyBijective AddCommGrpCat.{u + 1} :=
    WeilConjectures.integralCoefficientAbLocallyBijective.{u, 0} Y
  let : EssentiallySmall.{u + 1} Y.ProEt := essentiallySmallSelf.{0, u, u + 1} _
  refine exists_derivedIso_of_resolutions
    (fun P ↦ CochainComplex.IsKFlatIndependentCoefficients (J := ProEt.topology Y)
      (R := rationalCoefficientSheaf l Y E) P) ?_ _ _ _ _ _ _
    (Functor.isoWhiskerRight (NatIso.mapHomologicalComplex
      (rationalMixedOrdinary l E F i g cE cF hc) (.up ℤ)) DerivedCategory.Q) ?_ ?_
  · intro K
    obtain ⟨L, s, hL, -, hs, -⟩ :=
      CochainComplex.exists_isKFlatResolutionIndependentCoefficients K
    exact ⟨L, s, hL, hs⟩
  · intro P hP
    have := pbcComplexCounit_isIso (rationalBalancedCoefficient l E F i Y) P hP
    have := rationalPullComplexCounit_isIso l F g cF hF
      (((pbcExtend (rationalBalancedCoefficient l E F i Y)).mapHomologicalComplex (.up ℤ)).obj P)
    dsimp only [rationalMixedExtendPullCounit]
    infer_instance
  · intro P hP
    have := rationalPullComplexCounit_isIso l E g cE hE P
    have := pbcComplexCounit_isIso (rationalBalancedCoefficient l E F i X) _
      (rationalPullModule_isKFlat l E g cE P hP)
    dsimp only [rationalMixedPullExtendCounit]
    infer_instance

/-- The derived mixed comparison. -/
def rationalMixedZeta (hE : rationalCoefficientRestrictionNormalized l E g cE)
    (hF : rationalCoefficientRestrictionNormalized l F g cF)
    (hc : (proEtaleSheafInverseImage g CommRingCat.{u + 1}).map
      (rationalBalancedCoefficient l E F i Y) ≫ cF =
        cE ≫ rationalBalancedCoefficient l E F i X) :
    rationalPullDerived l E g cE ⋙ pbcDerivedExtend (rationalBalancedCoefficient l E F i X) ≅
      pbcDerivedExtend (rationalBalancedCoefficient l E F i Y) ⋙ rationalPullDerived l F g cF :=
  (rationalMixedZeta_exists l E F i g cE cF hE hF hc).choose.symm

/-- The derived mixed comparison is computed by the ordinary one on every complex. -/
theorem rationalMixedZeta_normalization (hE : rationalCoefficientRestrictionNormalized l E g cE)
    (hF : rationalCoefficientRestrictionNormalized l F g cF)
    (hc : (proEtaleSheafInverseImage g CommRingCat.{u + 1}).map
      (rationalBalancedCoefficient l E F i Y) ≫ cF = cE ≫ rationalBalancedCoefficient l E F i X)
    (P : CochainComplex (pbcModules Y (rationalCoefficientSheaf l Y E)) ℤ) :
    (rationalMixedZeta l E F i g cE cF hE hF hc).inv.app (DerivedCategory.Q.obj P) ≫
        (pbcDerivedExtend (rationalBalancedCoefficient l E F i X)).map
          (rationalPullComplexCounit l E g cE P) ≫
        pbcComplexCounit (rationalBalancedCoefficient l E F i X)
          (((rationalPullModule l E g cE).mapHomologicalComplex (.up ℤ)).obj P) =
      (rationalPullDerived l F g cF).map
          (pbcComplexCounit (rationalBalancedCoefficient l E F i Y) P) ≫
        rationalPullComplexCounit l F g cF
          (((pbcExtend (rationalBalancedCoefficient l E F i Y)).mapHomologicalComplex
            (.up ℤ)).obj P) ≫
        DerivedCategory.Q.map ((NatIso.mapHomologicalComplex
          (rationalMixedOrdinary l E F i g cE cF hc) (.up ℤ)).hom.app P) := by
  have h := (rationalMixedZeta_exists l E F i g cE cF hE hF hc).choose_spec P
  exact h.trans (Category.assoc _ _ _)

end Zeta

end AlgebraicGeometry.Scheme
