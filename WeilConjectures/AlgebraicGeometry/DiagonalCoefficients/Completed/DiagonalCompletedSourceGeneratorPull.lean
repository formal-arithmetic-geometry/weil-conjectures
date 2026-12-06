/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Completed.DiagonalCompletedSourceBoundaryTranspose
public import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Completed.DiagonalCompletedSourceRealizationTranspose
public import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Supported.DiagonalSupportedPullbackScalarNormalization
import all WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Supported.DiagonalSupportedPullbackScalarNormalization
public import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Completed.DiagonalCompletedRestrictionPull
public import WeilConjectures.Mathlib.CategoryTheory.Sites.Monoidal
import all WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Completed.DiagonalCompletedOrdinaryUnit
import all WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Cyclic.DiagonalCyclicQuotientNormalizedSourceEndpointLemmas

/-! # The generator transport of the completed supported-source pullback

The adjoint transpose of the canonical ordinary supported-source map `sourcePullbackMap` is, on
underlying sheaves, the direct image along the diagonal of the coefficient direct-image map
along `baseP g`, followed by the composition comparisons of direct images. Consequently, the
adjoint transpose of a completed supported-source comparison realizing `sourcePullbackMap` sends
the integral generator on `W` to the transpose of the abelian closed exchange followed by the
integral generator on `W'`.

## Main statements

* `sourcePullbackMap_homEquiv_hom`: the underlying adjoint transpose of `sourcePullbackMap`.
* `completedRestrictionPull_homEquiv_comp`: the adjoint transpose of the comparison of
  restriction with inverse image.
* `diagonalGeneratorPull`: the generator transport.

## Implementation details

The lemmas are stated so that the kernel only compares syntactically equal instance terms: the
congruence isomorphism of direct images of module objects is restated here
(`condensedLowerStarCongr_hom_app_hom`), the exchange is matched through `lowerStarCongr_hom_eq`,
and the generator transport is proved directly by rewriting rather than by instantiating a
generic chase with hypotheses elaborated in other files.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
set_option synthInstance.maxSize 4096
universe u
open CategoryTheory CategoryTheory.Limits Opposite
open scoped CategoryTheory.Obj
namespace AlgebraicGeometry.ProEtale.DiagonalCoefficients

/-- On underlying sheaves, the inverse of the composition comparison of direct images of module
objects is that of the direct images of sheaves. -/
theorem condensedLowerStarComp_inv_app_hom
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
    {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (M : Modules Λ X) :
    ((CondensedRing.lowerStarComp Λ f g).inv.app M).hom =
      (lowerStarComp Ab.{u + 1} f g).inv.app M.X := by
  apply (cancel_mono ((lowerStarComp Ab.{u + 1} f g).hom.app M.X)).1
  rw [Iso.inv_hom_id_app, ← CondensedRing.lowerStarComp_hom_app_hom, ← Mod.comp_hom',
    Iso.inv_hom_id_app]
  rfl

/-- On underlying sheaves, the congruence isomorphism of direct images of module objects is that
of the direct images of sheaves. -/
theorem condensedLowerStarCongr_hom_app_hom
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
    {X Y : Scheme.{u}} {g g' : X ⟶ Y} (p : g = g') (M : Modules Λ X) :
    ((CondensedRing.lowerStarCongr Λ p).hom.app M).hom =
      (lowerStarCongr Ab.{u + 1} p).hom.app M.X := by
  subst p
  rfl

/-- The underlying map of a composite of four maps of module objects, given the underlying maps
of the factors. -/
theorem Mod.comp₄_hom_eq
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
    {X : Scheme.{u}} {A B C D E : Modules Λ X} (a : A ⟶ B) (b : B ⟶ C) (c : C ⟶ D) (d : D ⟶ E)
    {a' : A.X ⟶ B.X} {b' : B.X ⟶ C.X} {c' : C.X ⟶ D.X} {d' : D.X ⟶ E.X}
    (ha : a.hom = a') (hb : b.hom = b') (hc : c.hom = c') (hd : d.hom = d') :
    (a ≫ b ≫ c ≫ d).hom = a' ≫ b' ≫ c' ≫ d' := by
  subst ha hb hc hd
  rfl

/-- The adjoint transpose of an ordinary exchange followed by the direct image of a map `ψ` is
the direct image of the adjoint transpose of `ψ`, followed by the composition comparisons of
direct images. -/
theorem ordinaryExchange_homEquiv
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
    {X S X' S' : Scheme.{u}} (f : X ⟶ S) (f' : X' ⟶ S') (hX : X' ⟶ X) (hS : S' ⟶ S)
    (h : f' ≫ hS = hX ≫ f) {K : Modules Λ X} {K' : Modules Λ X'}
    (ψ : (CondensedRing.upperStar Λ hX).obj K ⟶ K') :
    (CondensedRing.upperStarLowerStarAdjunction Λ hS).homEquiv
        ((CondensedRing.lowerStar Λ f).obj K) _
        ((ordinaryExchange Λ f f' hX hS h).app K ≫ (CondensedRing.lowerStar Λ f').map ψ) =
      (CondensedRing.lowerStar Λ f).map
          ((CondensedRing.upperStarLowerStarAdjunction Λ hX).homEquiv _ _ ψ) ≫
        (CondensedRing.lowerStarComp Λ hX f).hom.app K' ≫
        (CondensedRing.lowerStarCongr Λ h.symm).hom.app K' ≫
        (CondensedRing.lowerStarComp Λ f' hS).inv.app K' := by
  rw [ordinaryExchange_eq_exchangeRight, homEquiv_exchangeRight_app_comp _ _ _
    (CondensedRing.upperStarLowerStarAdjunction Λ hX), conjugateEquiv_upperStarSquare_app]

/-- On underlying sheaves, the adjoint transpose of an ordinary exchange followed by the direct
image of a map `ψ` is the direct image of the underlying adjoint transpose of `ψ`, followed by
the composition comparisons of direct images. -/
theorem ordinaryExchange_homEquiv_hom
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
    {X S X' S' : Scheme.{u}} (f : X ⟶ S) (f' : X' ⟶ S') (hX : X' ⟶ X) (hS : S' ⟶ S)
    (h : f' ≫ hS = hX ≫ f) {K : Modules Λ X} {K' : Modules Λ X'}
    (ψ : (CondensedRing.upperStar Λ hX).obj K ⟶ K') :
    ((CondensedRing.upperStarLowerStarAdjunction Λ hS).homEquiv
        ((CondensedRing.lowerStar Λ f).obj K) _
        ((ordinaryExchange Λ f f' hX hS h).app K ≫ (CondensedRing.lowerStar Λ f').map ψ)).hom =
      (lowerStar Ab.{u + 1} f).map
          ((CondensedRing.upperStarLowerStarAdjunction Λ hX).homEquiv _ _ ψ).hom ≫
        (lowerStarComp Ab.{u + 1} hX f).hom.app K'.X ≫
        (lowerStarCongr Ab.{u + 1} h.symm).hom.app K'.X ≫
        (lowerStarComp Ab.{u + 1} f' hS).inv.app K'.X := by
  rw [ordinaryExchange_homEquiv]
  exact Mod.comp₄_hom_eq Λ _ _ _ _ (CondensedRing.lowerStar_map_hom _ _)
    (CondensedRing.lowerStarComp_hom_app_hom _ _ _ _)
    (condensedLowerStarCongr_hom_app_hom Λ h.symm K') (condensedLowerStarComp_inv_app_hom _ _ _ _)

/-- On underlying sheaves, the adjoint transpose of the canonical ordinary supported-source map
is the direct image of the underlying adjoint of the coefficient-unit endpoint along `baseP g`,
followed by the composition comparisons of direct images. -/
theorem sourcePullbackMap_homEquiv_hom
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
    {Y Y' : Scheme.{u}} (g : Y' ⟶ Y)
    (h : diagonalImmersion Y' ≫ baseW g = baseP g ≫ diagonalImmersion Y)
    (cP : UnitPullEndpoint Λ (baseP g)) :
    ((CondensedRing.upperStarLowerStarAdjunction Λ (baseW g)).homEquiv _ _
        (sourcePullbackMap Λ g h cP)).hom =
      (lowerStar Ab.{u + 1} (diagonalImmersion Y)).map
          ((CondensedRing.upperStarLowerStarAdjunction Λ (baseP g)).homEquiv _ _ cP.iso.hom).hom ≫
        (lowerStarComp Ab.{u + 1} (baseP g) (diagonalImmersion Y)).hom.app
          (Mod.regular (condensedRingObj Λ (ProjectiveLine Y'))).X ≫
        (lowerStarCongr Ab.{u + 1} h.symm).hom.app
          (Mod.regular (condensedRingObj Λ (ProjectiveLine Y'))).X ≫
        (lowerStarComp Ab.{u + 1} (diagonalImmersion Y') (baseW g)).inv.app
          (Mod.regular (condensedRingObj Λ (ProjectiveLine Y'))).X := by
  unfold sourcePullbackMap
  exact ordinaryExchange_homEquiv_hom Λ (diagonalImmersion Y) (diagonalImmersion Y') (baseP g)
    (baseW g) h cP.iso.hom

open MonObj in
/-- The underlying adjoint of a coefficient-unit pullback endpoint preserves the unit. -/
theorem UnitPullEndpoint.one_homEquiv_iso_hom
    {Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ] [IsCommMonObj Λ]
    {X S : Scheme.{u}} {p : X ⟶ S} (c : UnitPullEndpoint Λ p) :
    η[condensedRingObj Λ S] ≫
        (((CondensedRing.upperStarLowerStarAdjunction Λ p).homEquiv _ _) c.iso.hom).hom =
      Functor.LaxMonoidal.ε (lowerStar Ab.{u + 1} p) ≫
        (lowerStar Ab.{u + 1} p).map η[condensedRingObj Λ X] := by
  rw [UnitPullEndpoint.homEquiv_iso_hom_hom]
  exact IsMonHom.one_hom (f := condensedPushforwardHom Λ p)

variable (l : ℕ) [Fact l.Prime]

/-- The adjoint transpose of the restriction/inverse-image comparison followed by the direct
image of a restricted map `φ` is the restriction of the adjoint transpose of `φ` for the
completed inverse-image adjunction, followed by the section-preserving comparison of completed
direct image with restriction. -/
theorem completedRestrictionPull_homEquiv_comp {X S : Scheme.{u}} (f : X ⟶ S)
    [DiagonalTraceLocalizations l X] [DiagonalTraceLocalizations l S]
    (M : DiagonalCompleted l S) (N : DiagonalCompleted l X)
    (φ : (diagonalRealizationPull l f).obj M ⟶ N) :
    (upperStarLowerStarAdjunction (ModuleCat.{u + 1} (ULift.{u + 1} ℤ_[l])) f).homEquiv _ _
        ((diagonalCompletedRestrictionPull l f).hom.app M) ≫
      (lowerStar (ModuleCat.{u + 1} (ULift.{u + 1} ℤ_[l])) f).map
        ((diagonalCompletedRestriction l X).map φ) =
    (diagonalCompletedRestriction l S).map
      ((Scheme.proEtaleRingModuleAdjunction f (Scheme.purTwistZlCompletion S l)
        (Scheme.purTwistZlCompletion X l) (asIso (diagonalCompletedCoefficientMap l f))).homEquiv
          _ _ φ) ≫ (DiagonalTrace.diagonalCompletedScalarPush_exists l f).choose.hom.app N := by
  have hP := (DiagonalTrace.diagonalCompletedScalarPush_exists l f).choose.hom.naturality φ
  simp only [Functor.comp_map] at hP
  rw [diagonalCompletedRestrictionPull_homEquiv, Category.assoc, ← hP, Adjunction.homEquiv_unit,
    Functor.map_comp, Category.assoc]

/-- The constant direct-image map of the integral constants is the unit of the lax monoidal
structure of the direct image. -/
theorem constantDirectImageMap_eq_ε {X Y : Scheme.{u}} (f : X ⟶ Y) :
    Scheme.proEtaleConstantDirectImageMap f Ab.{u + 1} (AddCommGrpCat.of (ULift.{u + 1} ℤ)) =
      Functor.LaxMonoidal.ε (lowerStar Ab.{u + 1} f) := by
  apply ((sheafificationAdjunction (Scheme.ProEt.topology Y) Ab.{u + 1}).homEquiv _ _).injective
  rw [Scheme.proEtaleConstantDirectImageMap, Equiv.apply_symm_apply]
  rw [Adjunction.homEquiv_unit]
  apply NatTrans.ext
  funext T
  exact (Functor.ε_sheafToPresheaf_app_comp_ε_sheafPushforwardContinuous_app
    (Scheme.proEtaleBaseChange f) Ab.{u + 1}
      (Scheme.ProEt.topology Y) (Scheme.ProEt.topology X) T).symm

/-- A chase through a natural transformation `Φ : Fw ⋙ I ⟶ J ⋙ Ff`: a unit-compatible map
followed by `Φ` and the image of a map compatible with the units is the image of the unit
followed by `Φ`. -/
theorem generator_chase {C₁ C₂ D₁ D₂ : Type*} [Category C₁] [Category C₂] [Category D₁]
    [Category D₂] {I : C₁ ⥤ D₁} {Fw : C₂ ⥤ C₁} {J : C₂ ⥤ D₂} {Ff : D₂ ⥤ D₁} {G₁ G₂ : C₂ ⥤ D₁}
    (α : Fw ⋙ I ⟶ G₁) (β : G₁ ⟶ G₂) (δ : G₂ ⟶ J ⋙ Ff) {U B : C₁} {O B' : C₂} {Z₁ Z₂ : D₂}
    {ηB : U ⟶ B} {T : B ⟶ Fw.obj B'} {ε : U ⟶ Fw.obj O} {ηB' : O ⟶ B'}
    (h₁ : ηB ≫ T = ε ≫ Fw.map ηB') {a : J.obj B' ⟶ Z₁} {b : Z₁ ⟶ Z₂} {g : J.obj O ⟶ Z₂}
    (h₂ : J.map ηB' ≫ a ≫ b = g) :
    I.map ηB ≫ (I.map T ≫ α.app B' ≫ β.app B' ≫ δ.app B') ≫ Ff.map a ≫ Ff.map b =
      I.map ε ≫ (α.app O ≫ β.app O ≫ δ.app O) ≫ Ff.map g := by
  have hα := α.naturality ηB'
  have hβ := β.naturality ηB'
  have hδ := δ.naturality ηB'
  simp only [Functor.comp_map] at hα hδ
  rw [← h₂, Ff.map_comp, Ff.map_comp]
  simp only [Category.assoc]
  rw [← I.map_comp_assoc, h₁, I.map_comp_assoc, reassoc_of% hα, reassoc_of% hβ, reassoc_of% hδ]

/-- `generator_chase`, with the right-hand composite given by a map `Ψ` and the middle
transformation given up to equality. -/
theorem generator_chase' {C₁ C₂ D₁ D₂ : Type*} [Category C₁] [Category C₂] [Category D₁]
    [Category D₂] {I : C₁ ⥤ D₁} {Fw : C₂ ⥤ C₁} {J : C₂ ⥤ D₂} {Ff : D₂ ⥤ D₁} {G₁ G₂ : C₂ ⥤ D₁}
    (α : Fw ⋙ I ⟶ G₁) (β β' : G₁ ⟶ G₂) (hβ : β' = β) (δ : G₂ ⟶ J ⋙ Ff) {U B : C₁}
    {O B' : C₂} {Z₁ Z₂ : D₂} {Ψ : I.obj U ⟶ Ff.obj (J.obj O)} {ε : U ⟶ Fw.obj O}
    (hΨ : Ψ = I.map ε ≫ α.app O ≫ β'.app O ≫ δ.app O)
    {ηB : U ⟶ B} {T : B ⟶ Fw.obj B'} {ηB' : O ⟶ B'}
    (h₁ : ηB ≫ T = ε ≫ Fw.map ηB') {a : J.obj B' ⟶ Z₁} {b : Z₁ ⟶ Z₂} {g : J.obj O ⟶ Z₂}
    (h₂ : J.map ηB' ≫ a ≫ b = g) :
    I.map ηB ≫ (I.map T ≫ α.app B' ≫ β.app B' ≫ δ.app B') ≫ Ff.map a ≫ Ff.map b =
      Ψ ≫ Ff.map g := by
  subst hβ hΨ
  rw [generator_chase α β' δ h₁ h₂]
  simp only [Category.assoc]

open MonObj in
/-- The unit of an abelian ring sheaf, out of the integral constant sheaf. -/
def constantUnit {X : Scheme.{u}} (B : Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) [MonObj B] :
    IntegralSourceExchange.integralConstant X ⟶ B :=
  η[B]

open MonObj in
/-- The underlying adjoint of a coefficient-unit pullback endpoint preserves the unit, written
with the constant direct-image map. -/
theorem UnitPullEndpoint.constantUnit_homEquiv_iso_hom
    {Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ] [IsCommMonObj Λ]
    {X S : Scheme.{u}} {p : X ⟶ S} (c : UnitPullEndpoint Λ p) :
    constantUnit (condensedRingObj Λ S) ≫
        (((CondensedRing.upperStarLowerStarAdjunction Λ p).homEquiv _ _) c.iso.hom).hom =
      integralConstantDirectImageMap p ≫
        (lowerStar Ab.{u + 1} p).map (constantUnit (condensedRingObj Λ X)) := by
  rw [integralConstantDirectImageMap, constantDirectImageMap_eq_ε]
  exact UnitPullEndpoint.one_homEquiv_iso_hom c

/-- The completed unit of `P`, restricted along the completed coefficient map of `i` and pushed
forward along `i`. -/
def completedSupportedSourceOf {P W : Scheme.{u}} (i : P ⟶ W) : DiagonalCompleted l W :=
  (Scheme.proEtaleRingedDirectImage i (Scheme.purTwistZlCompletion W l)).obj
    ((SheafOfModules.restrictScalars
      ((sheafCompose (Scheme.ProEt.topology P)
        (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map
          (diagonalCompletedCoefficientMap l i))).obj
            (SheafOfModules.unit
              (Scheme.purTwistRing P (Scheme.purTwistZlCompletion P l))))

/-- The completed supported source of the diagonal is the general construction. -/
theorem diagonalCompletedSource_eq (Y : Scheme.{u}) :
    diagonalCompletedSource l Y = completedSupportedSourceOf l (diagonalImmersion Y) :=
  rfl

open MonObj in
/-- A realized identification of the completed supported source which is the direct image of the
realized unit sends the integral generator to the unit of the condensed coefficient ring. -/
private theorem generator_units_of_heq {P W : Scheme.{u}} (i : P ⟶ W)
    (eP : CompletedRealization l P) (eW : CompletedRealization l W) {M : DiagonalCompleted l W}
    (hM : completedSupportedSourceOf l i = M)
    (s : eW.F.obj M ≅
      (CondensedRing.lowerStar (Profinite.continuousMapRingObj.{u} ℤ_[l]) i).obj
        (Mod.regular (condensedRingObj (Profinite.continuousMapRingObj.{u} ℤ_[l]) P)))
    (hs : HEq (eW.underlying.inv.app M ≫ s.hom.hom)
      ((lowerStar Ab.{u + 1} i).map
        (eP.underlying.inv.app (SheafOfModules.unit
          (Scheme.purTwistRing P (Scheme.purTwistZlCompletion P l))) ≫ eP.unitIso.hom.hom)))
    (gen : (lowerStar Ab.{u + 1} i).obj (IntegralSourceExchange.integralConstant P) ⟶
      (diagonalForget l W).obj ((diagonalCompletedRestriction l W).obj M))
    (hγ : HEq gen ((lowerStar Ab.{u + 1} i).map
      η[(completedAbFunctor P).obj (Scheme.purTwistZlCompletion P l)])) :
    gen ≫ eW.underlying.inv.app M ≫ s.hom.hom =
      (lowerStar Ab.{u + 1} i).map
        (constantUnit (condensedRingObj (Profinite.continuousMapRingObj.{u} ℤ_[l]) P)) := by
  subst hM
  rw [eq_of_heq hs, eq_of_heq hγ, ← Functor.map_comp]
  exact congrArg _ (unitRealization_one l P eP)

open MonObj in
/-- The inverse of a realized identification of the completed supported source which is the
direct image of the realized unit sends the unit of the condensed coefficient ring to the
integral generator. -/
private theorem units_generator_of_heq {P W : Scheme.{u}} (i : P ⟶ W)
    (eP : CompletedRealization l P) (eW : CompletedRealization l W) {M : DiagonalCompleted l W}
    (hM : completedSupportedSourceOf l i = M)
    (s : eW.F.obj M ≅
      (CondensedRing.lowerStar (Profinite.continuousMapRingObj.{u} ℤ_[l]) i).obj
        (Mod.regular (condensedRingObj (Profinite.continuousMapRingObj.{u} ℤ_[l]) P)))
    (hs : HEq (eW.underlying.inv.app M ≫ s.hom.hom)
      ((lowerStar Ab.{u + 1} i).map
        (eP.underlying.inv.app (SheafOfModules.unit
          (Scheme.purTwistRing P (Scheme.purTwistZlCompletion P l))) ≫ eP.unitIso.hom.hom)))
    (gen : (lowerStar Ab.{u + 1} i).obj (IntegralSourceExchange.integralConstant P) ⟶
      (diagonalForget l W).obj ((diagonalCompletedRestriction l W).obj M))
    (hγ : HEq gen ((lowerStar Ab.{u + 1} i).map
      η[(completedAbFunctor P).obj (Scheme.purTwistZlCompletion P l)])) :
    (lowerStar Ab.{u + 1} i).map
        (constantUnit (condensedRingObj (Profinite.continuousMapRingObj.{u} ℤ_[l]) P)) ≫
      s.inv.hom ≫ eW.underlying.hom.app M = gen := by
  subst hM
  let a := (eW.underlying.app (completedSupportedSourceOf l i)).symm ≪≫ (Mod.forget _).mapIso s
  let b := (lowerStar Ab.{u + 1} i).mapIso (unitRealizationIso l P eP)
  have hab : a = b := Iso.ext (eq_of_heq hs)
  have hinv : s.inv.hom ≫ eW.underlying.hom.app (completedSupportedSourceOf l i) =
      (lowerStar Ab.{u + 1} i).map (unitRealizationIso l P eP).inv :=
    congrArg Iso.inv hab
  rw [hinv, ← Functor.map_comp, eq_of_heq hγ]
  exact congrArg _ (unitRealization_inv_one l P eP)

/-- A realized identification of the completed supported source of the diagonal which is the
direct image of the realized unit sends the integral generator to the unit of the condensed
coefficient ring. -/
theorem diagonalCompletedGenerator_units (Y : Scheme.{u})
    (eP : CompletedRealization l (ProjectiveLine Y))
    (eW : CompletedRealization l (diagonalSurface Y))
    (s : eW.F.obj (diagonalCompletedSource l Y) ≅
      source (Profinite.continuousMapRingObj.{u} ℤ_[l]) Y)
    (hs : HEq (eW.underlying.inv.app (diagonalCompletedSource l Y) ≫ s.hom.hom)
      ((lowerStar Ab.{u + 1} (diagonalImmersion Y)).map
        (eP.underlying.inv.app (SheafOfModules.unit
          (Scheme.purTwistRing (ProjectiveLine Y)
            (Scheme.purTwistZlCompletion (ProjectiveLine Y) l))) ≫ eP.unitIso.hom.hom))) :
    diagonalCompletedGenerator l Y ≫ eW.underlying.inv.app (diagonalCompletedSource l Y) ≫
        s.hom.hom =
      (lowerStar Ab.{u + 1} (diagonalImmersion Y)).map
        (constantUnit (condensedRingObj (Profinite.continuousMapRingObj.{u} ℤ_[l])
          (ProjectiveLine Y))) :=
  generator_units_of_heq l (diagonalImmersion Y) eP eW rfl s hs _
    (heq_of_eq (completed_generator_unit l Y))

/-- The inverse of a realized identification of the completed supported source of the diagonal
which is the direct image of the realized unit sends the unit of the condensed coefficient ring
to the integral generator. -/
theorem units_diagonalCompletedGenerator (Y : Scheme.{u})
    (eP : CompletedRealization l (ProjectiveLine Y))
    (eW : CompletedRealization l (diagonalSurface Y))
    (s : eW.F.obj (diagonalCompletedSource l Y) ≅
      source (Profinite.continuousMapRingObj.{u} ℤ_[l]) Y)
    (hs : HEq (eW.underlying.inv.app (diagonalCompletedSource l Y) ≫ s.hom.hom)
      ((lowerStar Ab.{u + 1} (diagonalImmersion Y)).map
        (eP.underlying.inv.app (SheafOfModules.unit
          (Scheme.purTwistRing (ProjectiveLine Y)
            (Scheme.purTwistZlCompletion (ProjectiveLine Y) l))) ≫ eP.unitIso.hom.hom))) :
    (lowerStar Ab.{u + 1} (diagonalImmersion Y)).map
        (constantUnit (condensedRingObj (Profinite.continuousMapRingObj.{u} ℤ_[l])
          (ProjectiveLine Y))) ≫
      s.inv.hom ≫ eW.underlying.hom.app (diagonalCompletedSource l Y) =
    diagonalCompletedGenerator l Y :=
  units_generator_of_heq l (diagonalImmersion Y) eP eW rfl s hs _
    (heq_of_eq (completed_generator_unit l Y))

/-- The generator transport of a completed supported pullback comparison: if the realization of
the comparison `cs` is the canonical ordinary supported-source map, read through realized
identifications which send the integral generators to the units of the condensed coefficient
rings, then the adjoint transpose of `cs`, followed by the section-preserving comparison of
completed direct image with restriction, sends the generator on `W` to the transpose of the
abelian closed exchange followed by the generator on `W'`. -/
theorem diagonalGeneratorPull {Y Y' : Scheme.{u}} (g : Y' ⟶ Y)
    (h : diagonalImmersion Y' ≫ baseW g = baseP g ≫ diagonalImmersion Y)
    (cP : UnitPullEndpoint (Profinite.continuousMapRingObj.{u} ℤ_[l]) (baseP g))
    (eP : CompletedRealization l (ProjectiveLine Y))
    (eW : CompletedRealization l (diagonalSurface Y))
    (eP' : CompletedRealization l (ProjectiveLine Y'))
    (eW' : CompletedRealization l (diagonalSurface Y'))
    (s : eW.F.obj (diagonalCompletedSource l Y) ≅
      source (Profinite.continuousMapRingObj.{u} ℤ_[l]) Y)
    (s' : eW'.F.obj (diagonalCompletedSource l Y') ≅
      source (Profinite.continuousMapRingObj.{u} ℤ_[l]) Y')
    (hs : HEq (eW.underlying.inv.app (diagonalCompletedSource l Y) ≫ s.hom.hom)
      ((lowerStar Ab.{u + 1} (diagonalImmersion Y)).map
        (eP.underlying.inv.app (SheafOfModules.unit
          (Scheme.purTwistRing (ProjectiveLine Y)
            (Scheme.purTwistZlCompletion (ProjectiveLine Y) l))) ≫ eP.unitIso.hom.hom)))
    (hs' : HEq (eW'.underlying.inv.app (diagonalCompletedSource l Y') ≫ s'.hom.hom)
      ((lowerStar Ab.{u + 1} (diagonalImmersion Y')).map
        (eP'.underlying.inv.app (SheafOfModules.unit
          (Scheme.purTwistRing (ProjectiveLine Y')
            (Scheme.purTwistZlCompletion (ProjectiveLine Y') l))) ≫ eP'.unitIso.hom.hom)))
    (cs : (diagonalRealizationPull l (baseW g)).obj (diagonalCompletedSource l Y) ≅
      diagonalCompletedSource l Y')
    (hcs : (diagonalPullbackOrdinaryComparison l (baseW g) eW' eW).hom.app
          (diagonalCompletedSource l Y) ≫
        (CondensedRing.upperStar (Profinite.continuousMapRingObj.{u} ℤ_[l]) (baseW g)).map
          s.hom ≫ sourcePullbackMap _ g h cP = eW'.F.map cs.hom ≫ s'.hom) :
    diagonalCompletedGenerator l Y ≫ (diagonalForget l (diagonalSurface Y)).map
        ((diagonalCompletedRestriction l (diagonalSurface Y)).map
        ((Scheme.proEtaleRingModuleAdjunction (baseW g)
          (Scheme.purTwistZlCompletion (diagonalSurface Y) l)
          (Scheme.purTwistZlCompletion (diagonalSurface Y') l)
          (diagonalPullbackCoefficientIso l (baseW g))).homEquiv _ _ cs.hom)) ≫
        (diagonalForget l (diagonalSurface Y)).map
          ((DiagonalTrace.diagonalCompletedScalarPush_exists l (baseW g)).choose.hom.app
            (diagonalCompletedSource l Y')) =
      (upperStarLowerStarAdjunction Ab.{u + 1} (baseW g)).homEquiv
          ((lowerStar Ab.{u + 1} (diagonalImmersion Y)).obj
            (IntegralSourceExchange.integralConstant (ProjectiveLine Y)))
          ((lowerStar Ab.{u + 1} (diagonalImmersion Y')).obj
            (IntegralSourceExchange.integralConstant (ProjectiveLine Y')))
          (IntegralSourceExchange.integralExchange (diagonalImmersion Y) (diagonalImmersion Y')
            (baseW g) (baseP g) ⟨h.symm⟩) ≫
        (lowerStar Ab.{u + 1} (baseW g)).map (diagonalCompletedGenerator l Y') := by
  rw [completedPull_transpose_underlying l (baseW g) eW' eW s s' _ cs hcs,
    reassoc_of% (diagonalCompletedGenerator_units l Y eP eW s hs),
    sourcePullbackMap_homEquiv_hom, integralExchange_homEquiv]
  exact generator_chase' _ _ _ (lowerStarCongr_hom_eq _ _) _ rfl
    (UnitPullEndpoint.constantUnit_homEquiv_iso_hom cP)
    (units_diagonalCompletedGenerator l Y' eP' eW' s' hs')

end AlgebraicGeometry.ProEtale.DiagonalCoefficients
