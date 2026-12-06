/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.SixFunctors.Regular.RegularQuotientTraceData
public import WeilConjectures.SixFunctors.Integral.IntegralScalarExtensionWellDefined
public import WeilConjectures.SmoothPurity.Sf.SfDerivedDirectImage
public import WeilConjectures.SmoothPurity.PurCompactSupport.IntegralCompactSupportCoefficientData

/-! # Direct image commutes with the uniformizer scalar

## References

* [Stacks, Tag 03EK](https://stacks.math.columbia.edu/tag/03EK)
* [Stacks, Tag 0H7J](https://stacks.math.columbia.edu/tag/0H7J)
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ProEtale
open SheafOfModules SheafOfModules.RegularQuotientCone
namespace WeilConjectures

attribute [-instance] PrincipalKoszulStrictReplacement.siteSmall
  PrincipalKoszulStrictReplacement.abSheafify PrincipalKoszulStrictReplacement.abLocallyBijective
  integralCoefficientAbSheafify integralCoefficientAbLocallyBijective
  scalarReductionSourceDerived scalarReductionTargetDerived
  GrothendieckTopology.hasSheafify_of_essentiallySmall
attribute [local instance] HasDerivedCategory.standard
attribute [local irreducible] HasDerivedCategory.standard

private local instance (T : Scheme.{u}) : EssentiallySmall.{u+1} T.ProEt :=
  essentiallySmallSelf.{0,u,u+1} _
private local instance (T : Scheme.{u}) :
    HasSheafify (Scheme.ProEt.topology T) AddCommGrpCat.{u+1} :=
  integralCoefficientAbSheafify.{u,u} T
private local instance (T : Scheme.{u}) :
    (Scheme.ProEt.topology T).WEqualsLocallyBijective AddCommGrpCat.{u+1} :=
  integralCoefficientAbLocallyBijective.{u,u} T
attribute [local instance] scalarReductionRestrictionLimits scalarReductionRestrictionColimits

section Injective

variable {X Y : Scheme.{u}} (f : X ⟶ Y)
  (R : Sheaf (Scheme.ProEt.topology Y) CommRingCat.{u + 1})
  (S : Sheaf (Scheme.ProEt.topology X) CommRingCat.{u + 1})
  (c : (Scheme.proEtaleSheafInverseImage f CommRingCat.{u + 1}).obj R ≅ S)

/-- Direct image of modules preserves injective objects, its left adjoint being exact. -/
theorem injective_proEtaleRingModuleDirectImage_obj (M : Scheme.proEtaleRingModules X S)
    [Injective M] : Injective ((Scheme.proEtaleRingModuleDirectImage f R S c).obj M) :=
  Injective.injective_of_adjoint
    (Scheme.proEtaleRingModuleOperations_properties f R S c).2.2.2.2.some M

/-- Termwise direct image of a complex of injectives is a complex of injectives. -/
theorem injective_mapHomologicalComplex_proEtaleRingModuleDirectImage
    (K : CochainComplex (Scheme.proEtaleRingModules X S) ℤ) (hK : ∀ i, Injective (K.X i))
    (i : ℤ) :
    Injective ((((Scheme.proEtaleRingModuleDirectImage f R S c).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj K).X i) :=
  have := hK i
  injective_proEtaleRingModuleDirectImage_obj f R S c (K.X i)

end Injective

/-- Constant sections are carried to constant sections by the constant-sheaf direct-image
comparison. -/
theorem toSheafify_comp_proEtaleConstantDirectImageMap_app {X Y : Scheme.{u}} (f : X ⟶ Y)
    (D : Type*) [Category.{u + 1} D]
    [HasWeakSheafify (Scheme.ProEt.topology Y) D] [HasWeakSheafify (Scheme.ProEt.topology X) D]
    (A : D) (W : Y.ProEtᵒᵖ) :
    (toSheafify (Scheme.ProEt.topology Y) ((Functor.const Y.ProEtᵒᵖ).obj A)).app W ≫
        (Scheme.proEtaleConstantDirectImageMap f D A).hom.app W =
      (toSheafify (Scheme.ProEt.topology X) ((Functor.const X.ProEtᵒᵖ).obj A)).app
        ((Scheme.proEtaleBaseChange f).op.obj W) := by
  have h := ((sheafificationAdjunction (Scheme.ProEt.topology Y) D).homEquiv
    ((Functor.const Y.ProEtᵒᵖ).obj A) ((Scheme.proEtaleSheafDirectImage f D).obj
      ((constantSheaf (Scheme.ProEt.topology X) D).obj A))).apply_symm_apply
    (Functor.whiskerLeft (Scheme.proEtaleBaseChange f).op
      (toSheafify (Scheme.ProEt.topology X) ((Functor.const X.ProEtᵒᵖ).obj A)))
  rw [Adjunction.homEquiv_unit] at h
  exact congrArg (fun t ↦ t.app W) h

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E] [Algebra (Padic l) E]
  [FiniteDimensional (Padic l) E] (T : Scheme.{u}) {U V : Scheme.{u}} (g : U ⟶ V) (n : ℕ)

/-- The finite residues of the constant uniformizer are the constant residues. -/
theorem uniformizer_projection (W : T.ProEtᵒᵖ) (k : ℕ) :
    (limit.π (integralCoefficientSheafSystem l E T) (Opposite.op k)).hom.app W
        ((PrincipalKoszulStrictReplacement.uniformizer l E T).val W) =
      integralScalarFiniteConstant l E T k W (Padic.coefficientExtensionUniformizer l E) := by
  have hc := congrArg (fun f ↦ f.hom.app W
    ((toSheafify (Scheme.ProEt.topology T)
      ((Functor.const T.ProEtᵒᵖ).obj
        (CommRingCat.of (ULift.{u + 1} (Padic.coefficientExtensionIntegers l E))))).app W
          (ULift.up (Padic.coefficientExtensionUniformizer l E))))
    (limit.lift_π (integralConstantConeOfUniverses l E T) (Opposite.op k))
  let q : CommRingCat.of (ULift.{u + 1} (Padic.coefficientExtensionIntegers l E)) ⟶
      CommRingCat.of (ULift.{u + 1} (Padic.coefficientExtensionRing l E (k + 1))) :=
    CommRingCat.ofHom
      (RingHom.ulift (Ideal.Quotient.mk (Padic.coefficientExtensionIdeal l E (k + 1))))
  have hn := congrArg (fun f ↦ f.app W (ULift.up (Padic.coefficientExtensionUniformizer l E)))
    (toSheafify_naturality (Scheme.ProEt.topology T) ((Functor.const T.ProEtᵒᵖ).map q))
  exact hc.trans hn.symm

/-- The positive uniformizer power is the `(n + 1)`-st power of the constant uniformizer. -/
theorem reductionScalarSection_val (W : T.ProEtᵒᵖ) :
    @id ((completedIntegralCommRingSheafUnrestricted l E T).obj.obj W)
        ((reductionScalarSection l E T n).val W) =
      (@id ((completedIntegralCommRingSheafUnrestricted l E T).obj.obj W)
        ((PrincipalKoszulStrictReplacement.uniformizer l E T).val W)) ^ (n + 1) := by
  have hp (k : ℕ) :
      @id ((completedIntegralCommRingSheafUnrestricted l E T).obj.obj W)
          ((endoPow (globalSectionMultiplication (completedIntegralCommRingSheafUnrestricted l E T)
            (PrincipalKoszulStrictReplacement.uniformizer l E T)) k).val.app W
            (@id ((completedIntegralCommRingSheafUnrestricted l E T).obj.obj W) 1)) =
        (@id ((completedIntegralCommRingSheafUnrestricted l E T).obj.obj W)
          ((PrincipalKoszulStrictReplacement.uniformizer l E T).val W)) ^ k := by
    induction k with
    | zero =>
      rw [pow_zero]
      rfl
    | succ k ih =>
      rw [pow_succ, ← ih]
      rfl
  exact hp (n + 1)

/-- The completed coefficient direct-image map carries the constant uniformizer to the
constant uniformizer. -/
theorem uniformizer_directImageMap (W : V.ProEtᵒᵖ) :
    (Scheme.proEtaleRingDirectImageMap g ((PurCompactSupport.completed l E).ring V)
      ((PurCompactSupport.completed l E).ring U)
        ((PurCompactSupport.completed l E).pull g)).hom.app W
        ((PrincipalKoszulStrictReplacement.uniformizer l E V).val W) =
      (PrincipalKoszulStrictReplacement.uniformizer l E U).val
        ((Scheme.proEtaleBaseChange g).op.obj W) := by
  have hφ : Scheme.proEtaleRingDirectImageMap g ((PurCompactSupport.completed l E).ring V)
      ((PurCompactSupport.completed l E).ring U) ((PurCompactSupport.completed l E).pull g) =
        sfCompletedCoefficientMap l E g := by
    rw [Scheme.proEtaleRingDirectImageMap, ← Adjunction.homEquiv_unit]
    exact Equiv.apply_symm_apply _ _
  rw [hφ]
  apply (integralScalarConstant_existsUnique l E U ((Scheme.proEtaleBaseChange g).op.obj W)
    (Padic.coefficientExtensionUniformizer l E)).unique
  · intro k
    have h := congrArg
      (fun f ↦ f.hom.app W ((PrincipalKoszulStrictReplacement.uniformizer l E V).val W))
      ((sfCompletedCoefficientMap_existsUnique l E g).exists.choose_spec k)
    have hc := ConcreteCategory.congr_hom (toSheafify_comp_proEtaleConstantDirectImageMap_app g
      CommRingCat.{u + 1}
      (CommRingCat.of (ULift.{u + 1} (Padic.coefficientExtensionRing l E (k + 1)))) W)
      (ULift.up ((Ideal.Quotient.mk (Padic.coefficientExtensionIdeal l E (k + 1)))
        (Padic.coefficientExtensionUniformizer l E)))
    exact h.trans ((congrArg ((Scheme.proEtaleCoefficientDirectImageMap g
      (Padic.coefficientExtensionRing l E (k + 1))).hom.app W)
        (uniformizer_projection l E V W k)).trans hc)
  · exact uniformizer_projection l E U _

/-- The completed coefficient direct-image map carries the positive uniformizer power to the
positive uniformizer power over the base change. -/
theorem reductionScalarSection_directImageMap (W : V.ProEtᵒᵖ) :
    (Scheme.proEtaleRingDirectImageMap g ((PurCompactSupport.completed l E).ring V)
      ((PurCompactSupport.completed l E).ring U)
        ((PurCompactSupport.completed l E).pull g)).hom.app W
        ((reductionScalarSection l E V n).val W) =
      (reductionScalarSection l E U n).val ((Scheme.proEtaleBaseChange g).op.obj W) :=
  (congrArg ((Scheme.proEtaleRingDirectImageMap g ((PurCompactSupport.completed l E).ring V)
      ((PurCompactSupport.completed l E).ring U)
        ((PurCompactSupport.completed l E).pull g)).hom.app W)
      (reductionScalarSection_val l E V n W)).trans
    ((map_pow _ _ _).trans ((congrArg (· ^ (n + 1)) (uniformizer_directImageMap l E g W)).trans
      (reductionScalarSection_val l E U n _).symm))

/-- Direct image of completed coefficient modules commutes with the uniformizer-power
scalar. -/
theorem scalar_directImage (M : scalarReductionSource.{u, u} l E U) :
    (scalar (completedIntegralCommRingSheafUnrestricted l E V)
        (reductionScalarSection l E V n)).app
        ((Scheme.proEtaleRingModuleDirectImage g ((PurCompactSupport.completed l E).ring V)
          ((PurCompactSupport.completed l E).ring U)
            ((PurCompactSupport.completed l E).pull g)).obj M) =
      (Scheme.proEtaleRingModuleDirectImage g ((PurCompactSupport.completed l E).ring V)
          ((PurCompactSupport.completed l E).ring U) ((PurCompactSupport.completed l E).pull g)).map
        ((scalar (completedIntegralCommRingSheafUnrestricted l E U)
          (reductionScalarSection l E U n)).app M) := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro W
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact congrArg (fun a : ((sheafCompose _ (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).obj
    (completedIntegralCommRingSheafUnrestricted l E U)).obj.obj
    ((Scheme.proEtaleBaseChange g).op.obj W) ↦
      a • @id (M.val.obj ((Scheme.proEtaleBaseChange g).op.obj W)) x)
    (reductionScalarSection_directImageMap l E g n W)

/-- Termwise direct image of complexes commutes with the uniformizer-power scalar. -/
theorem complexScalar_directImage (X : CochainComplex (scalarReductionSource.{u, u} l E U) ℤ) :
    (complexScalar (completedIntegralCommRingSheafUnrestricted l E V)
        (reductionScalarSection l E V n)).app
        (((Scheme.proEtaleRingModuleDirectImage g ((PurCompactSupport.completed l E).ring V)
          ((PurCompactSupport.completed l E).ring U)
            ((PurCompactSupport.completed l E).pull g)).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj X) =
      ((Scheme.proEtaleRingModuleDirectImage g ((PurCompactSupport.completed l E).ring V)
          ((PurCompactSupport.completed l E).ring U)
            ((PurCompactSupport.completed l E).pull g)).mapHomologicalComplex
              (ComplexShape.up ℤ)).map
        ((complexScalar (completedIntegralCommRingSheafUnrestricted l E U)
          (reductionScalarSection l E U n)).app X) := by
  ext i : 1
  exact scalar_directImage l E g n (X.X i)

end WeilConjectures
