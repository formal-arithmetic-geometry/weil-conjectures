/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module
public import WeilConjectures.CategoryTheory.RingObjects.Condensed.IntegersModPow
public import
  WeilConjectures.CategoryTheory.ProEtaleCoefficients.InternalModuleSectionwiseShortExact
public import WeilConjectures.CategoryTheory.Sites.ConstantRingSheafMonObj
public import WeilConjectures.AlgebraicGeometry.InternalScalarMateProjection
public import WeilConjectures.AlgebraicGeometry.CondensedClosedSupportAdjunction
public import
  WeilConjectures.CategoryTheory.DerivedCategory.Monoidal.DualizableShortExactIndependent
import all WeilConjectures.CategoryTheory.ProEtaleCoefficients.InternalModuleSectionwiseShortExact
import all WeilConjectures.CategoryTheory.Sites.ConstantRingSheafMonObj

/-! # Dualizability of the finite quotient coefficient -/

@[expose] public section
open CategoryTheory Limits MonoidalCategory MonObj
open scoped CategoryTheory.Obj CategoryTheory.Functor
open AlgebraicGeometry Scheme
namespace AlgebraicGeometry.ProEtale
namespace CondensedRing
open QuotientChange
open Profinite
universe u
attribute [local instance high] GrothendieckTopology.W.monoidal
variable (ℓ : ℕ) [Fact ℓ.Prime] (E : Type) [Field E] [Algebra E (PadicAlgCl ℓ)] (n : ℕ)
/-- The integral condensed coefficient as a monoid object. -/
@[instance_reducible]
noncomputable def integralMonObj : MonObj (Profinite.padicIntegersRingObj.{u} ℓ E) :=
  Sheaf.monObj_sheafCompose_obj _ (Profinite.padicIntegersCondensedRing ℓ E)
/-- The finite quotient condensed coefficient as a monoid object. -/
@[instance_reducible]
noncomputable def quotientMonObj : MonObj (Profinite.integersModPowRingObj.{u} ℓ E n) :=
  Sheaf.monObj_sheafCompose_obj _
    (Profinite.continuousMapRingSheaf (PadicAlgCl.integersModPow ℓ E n))
attribute [local instance] integralMonObj quotientMonObj
attribute [local instance] Mod.monoidalClosed
attribute [local instance] Mod.braidedCategory Mod.symmetricCategory
attribute [local instance] sectionwiseShortExactSheafPreadditive sectionwiseShortExactSheafClosed
/-- Commutativity of the integral coefficient. -/
noncomputable local instance commR : IsCommMonObj (Profinite.padicIntegersRingObj.{u} ℓ E) :=
  Profinite.isCommMonObj_padicIntegersRingObj ℓ E
/-- Commutativity of the finite quotient coefficient. -/
noncomputable local instance commA : IsCommMonObj (Profinite.integersModPowRingObj.{u} ℓ E n) :=
  Profinite.isCommMonObj_integersModPowRingObj ℓ E n
/-- The point pullback respects the braiding. -/
noncomputable local instance laxBraidedF (T : Scheme.{u}) :
    (upperStarFromPoint T).LaxBraided := laxBraided_upperStarFromPoint T
/-- The point pullback is lax monoidal. -/
noncomputable local instance monoidalF (T : Scheme.{u}) :
    (upperStarFromPoint T).LaxMonoidal :=
  (laxBraided_upperStarFromPoint T).toLaxMonoidal
/-- The point pullback preserves finite limits. -/
noncomputable local instance preservesLimitsF (T : Scheme.{u}) :
    PreservesFiniteLimits (upperStarFromPoint T) := by
  dsimp [upperStarFromPoint, pointUpperStar]
  infer_instance
/-- The point pullback preserves binary biproducts. -/
noncomputable local instance preservesBiproductsF (T : Scheme.{u}) :
    PreservesBinaryBiproducts (upperStarFromPoint T) := by
  have : (upperStarFromPoint T).IsLeftAdjoint :=
    (pointUpperStarLowerStarAdjunction.comp
      (ProEtale.upperStarLowerStarAdjunction Ab.{u + 1} (toSpecZ T))).isLeftAdjoint
  exact preservesBinaryBiproducts_of_preservesBinaryCoproducts _
/-- The point pullback is additive. -/
noncomputable local instance additiveF (T : Scheme.{u}) :
    (upperStarFromPoint T).Additive :=
  Functor.additive_of_preservesBinaryBiproducts _
/-- The point pullback preserves zero morphisms. -/
noncomputable local instance zeroF (T : Scheme.{u}) :
    Functor.PreservesZeroMorphisms (upperStarFromPoint T) :=
  Functor.preservesZeroMorphisms_of_additive _
/-- The pulled back integral coefficient is commutative. -/
noncomputable local instance commF (T : Scheme.{u}) :
    IsCommMonObj ((upperStarFromPoint T).obj (Profinite.padicIntegersRingObj.{u} ℓ E)) :=
  @Functor.isCommMonObj_obj _ _ _ _ _ _ _ _ (upperStarFromPoint T)
    (laxBraided_upperStarFromPoint T) _ _ _
/-- The target sheaf category is monoidal closed. -/
noncomputable local instance targetSheafClosed (T : Scheme.{u}) :
    MonoidalClosed (Sheaf (Scheme.ProEt.topology T) Ab.{u + 1}) :=
  sectionwiseShortExactSheafClosed.{u + 1, u, u + 1} (Scheme.ProEt.topology T)
/-- The target sheaf tensor is additive. -/
noncomputable local instance targetSheafPreadditive (T : Scheme.{u}) :
    MonoidalPreadditive (Sheaf (Scheme.ProEt.topology T) Ab.{u + 1}) :=
  sectionwiseShortExactSheafPreadditive.{u + 1, u, u + 1} (Scheme.ProEt.topology T)
/-- The target sheaf tensor is symmetric. -/
noncomputable local instance targetSheafSymmetric (T : Scheme.{u}) :
    SymmetricCategory (Sheaf (Scheme.ProEt.topology T) Ab.{u + 1}) :=
  sectionwiseShortExactSheafSymmetric.{u + 1, u, u + 1} (Scheme.ProEt.topology T)
/-- Modules over the pulled back integral coefficient are monoidal closed. -/
noncomputable local instance targetModClosed (T : Scheme.{u}) :
    MonoidalClosed (Mod (Sheaf (Scheme.ProEt.topology T) Ab.{u + 1})
      ((upperStarFromPoint T).obj (Profinite.padicIntegersRingObj ℓ E))) := by
  exact @Mod.monoidalClosed _ _ _ _ _ _ _ (R :=
    (upperStarFromPoint T).obj (Profinite.padicIntegersRingObj ℓ E)) _ (commF ℓ E T)
/-- Modules over the pulled back integral coefficient are braided. -/
noncomputable local instance targetModBraided (T : Scheme.{u}) :
    BraidedCategory (Mod (Sheaf (Scheme.ProEt.topology T) Ab.{u + 1})
      ((upperStarFromPoint T).obj (Profinite.padicIntegersRingObj ℓ E))) :=
  @Mod.braidedCategory _ _ _ _ _ _ _ (R :=
    (upperStarFromPoint T).obj (Profinite.padicIntegersRingObj ℓ E)) _ (commF ℓ E T)
/-- Modules over the pulled back integral coefficient are symmetric. -/
noncomputable local instance targetModSymmetric (T : Scheme.{u}) :
    SymmetricCategory (Mod (Sheaf (Scheme.ProEt.topology T) Ab.{u + 1})
      ((upperStarFromPoint T).obj (Profinite.padicIntegersRingObj ℓ E))) :=
  @Mod.symmetricCategory _ _ _ _ _ _ _ (R :=
    (upperStarFromPoint T).obj (Profinite.padicIntegersRingObj ℓ E)) _ (commF ℓ E T)
/-- The module category has its canonical derived localization. -/
@[instance_reducible]
noncomputable def targetDerived (T : Scheme.{u}) :
    HasDerivedCategory.{u + 1, u + 1, u + 2}
      (QuotientChange.Modules (Profinite.padicIntegersRingObj ℓ E) T) :=
  @HasDerivedCategory.ofIsGrothendieckAbelian _ _ _
    (AlgebraicGeometry.ProEtale.CondensedRing.supportModules_grothendieck
      (Profinite.padicIntegersRingObj ℓ E) T)
attribute [local instance] targetDerived
/-- The module categories of both coefficients have derived localizations. -/
noncomputable local instance targetModDerivedAny (T : Scheme.{u})
    (R : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj R]
    [IsCommMonObj R] :
    HasDerivedCategory (Mod (Sheaf (Scheme.ProEt.topology T) Ab.{u + 1})
      ((upperStarFromPoint T).obj R)) :=
  HasDerivedCategory.standard _
/-- Finite quotient reduction is multiplicative. -/
noncomputable local instance mapMonHom :
    IsMonHom (Profinite.padicIntegersRingObjToIntegersModPow.{u} ℓ E n) := by
  change IsMonHom ((sheafCompose (coherentTopology Profinite.{u})
    (forget₂ RingCat.{u + 1} Ab.{u + 1})).map
      (Profinite.padicIntegersCondensedRingToIntegersModPow.{u} ℓ E n))
  exact Sheaf.isMonHom_sheafCompose_map (coherentTopology Profinite.{u})
    (Profinite.padicIntegersCondensedRingToIntegersModPow ℓ E n)
/-- Point pullback preserves the finite quotient ring map. -/
theorem mapFMonHom (T : Scheme.{u}) :
    IsMonHom ((upperStarFromPoint T).map
      (Profinite.padicIntegersRingObjToIntegersModPow ℓ E n)) :=
  Functor.isMonHom_map_of_monObj (upperStarFromPoint T)
    (integralMonObj ℓ E) (quotientMonObj ℓ E n)
    _ (mapMonHom ℓ E n)
attribute [local instance] mapFMonHom
/-- The pointwise quotient map is multiplicative. -/
noncomputable local instance mapFMonHomInst (T : Scheme.{u}) :
    IsMonHom ((upperStarFromPoint T).map
      (Profinite.padicIntegersRingObjToIntegersModPow ℓ E n)) :=
  mapFMonHom ℓ E n T
/-- Point pullback is additive on integral modules. -/
noncomputable local instance mapModAdditive (T : Scheme.{u}) :
    ((upperStarFromPoint T).mapMod (Profinite.padicIntegersRingObj ℓ E)).Additive :=
  ⟨Mod.hom_ext _ _ (upperStarFromPoint T).map_add⟩
/-- Point pullback preserves zero morphisms on integral modules. -/
noncomputable local instance mapModZero (T : Scheme.{u}) :
    Functor.PreservesZeroMorphisms
      ((upperStarFromPoint T).mapMod (Profinite.padicIntegersRingObj ℓ E)) :=
  Functor.preservesZeroMorphisms_of_additive _
/-- The quotient map as a morphism of integral modules. -/
noncomputable def quotientLinear (_T : Scheme.{u}) :
    Mod.regular (Profinite.padicIntegersRingObj ℓ E) ⟶
      (Mod.comap (Profinite.padicIntegersRingObjToIntegersModPow ℓ E n)).obj
        (Mod.regular (Profinite.integersModPowRingObj ℓ E n)) :=
  Mod.homMk (Profinite.padicIntegersRingObjToIntegersModPow ℓ E n) (by
    change μ[Profinite.padicIntegersRingObj ℓ E] ≫
        Profinite.padicIntegersRingObjToIntegersModPow ℓ E n =
      (Profinite.padicIntegersRingObj ℓ E) ◁
          Profinite.padicIntegersRingObjToIntegersModPow ℓ E n ≫
        (Profinite.padicIntegersRingObjToIntegersModPow ℓ E n ▷ _) ≫ μ[_]
    rw [IsMonHom.mul_hom, tensorHom_def']
    exact Category.assoc _ _ _)
/-- The short complex presenting the finite quotient coefficient. -/
noncomputable def quotientSequence (T : Scheme.{u}) : ShortComplex
    (Mod (Sheaf (coherentTopology Profinite.{u}) Ab.{u+1})
      (Profinite.padicIntegersRingObj ℓ E)) :=
  ShortComplex.mk (((ℓ : ℤ) ^ n) • 𝟙 (Mod.regular (Profinite.padicIntegersRingObj ℓ E)))
    (quotientLinear ℓ E n T) (by
      apply (Mod.forget (Profinite.padicIntegersRingObj ℓ E)).map_injective
      dsimp [quotientLinear]
      change ((ℓ : ℤ)^n • 𝟙 (Profinite.padicIntegersRingObj ℓ E)) ≫
        Profinite.padicIntegersRingObjToIntegersModPow ℓ E n = 0
      exact Profinite.zsmul_id_comp_padicIntegersRingObjToIntegersModPow ℓ E n)
/-- The finite quotient sequence is short exact. -/
theorem quotientSequence_exact (T : Scheme.{u}) : (quotientSequence ℓ E n T).ShortExact := by
  dsimp [quotientSequence]
  apply ShortExact.reflects_shortExact_of_faithful
    (Mod.forget (Profinite.padicIntegersRingObj ℓ E))
  dsimp [quotientLinear]
  change (ShortComplex.mk _ _
    (Profinite.zsmul_id_comp_padicIntegersRingObjToIntegersModPow ℓ E n)).ShortExact
  exact Profinite.shortExact_padicIntegersRingObjToIntegersModPow ℓ E n
/-- The finite quotient coefficient is dualizable in the derived module category. -/
theorem isDualizable_integersModPowReduction (T : Scheme.{u}) :
    IsDualizable (QuotientChange.B (Profinite.padicIntegersRingObjToIntegersModPow ℓ E n) T) := by
  have : (upperStarFromPoint T).IsLeftAdjoint :=
    (pointUpperStarLowerStarAdjunction.comp
      (ProEtale.upperStarLowerStarAdjunction Ab.{u+1} (toSpecZ T))).isLeftAdjoint
  have : ((upperStarFromPoint T).mapMod
      (Profinite.padicIntegersRingObj ℓ E)).Additive :=
    ⟨Mod.hom_ext _ _ (upperStarFromPoint T).map_add⟩
  have : Functor.PreservesZeroMorphisms ((upperStarFromPoint T).mapMod
      (Profinite.padicIntegersRingObj ℓ E)) :=
    Functor.preservesZeroMorphisms_of_additive _
  let SM := @ShortComplex.map _ _ _ _ _ _ (quotientSequence ℓ E n T)
    ((upperStarFromPoint T).mapMod (Profinite.padicIntegersRingObj ℓ E)) this
  have hs := (quotientSequence_exact ℓ E n T).map_of_exact
    ((upperStarFromPoint T).mapMod (Profinite.padicIntegersRingObj ℓ E))
  have hR : IsDualizable (((upperStarFromPoint T).mapMod
      (Profinite.padicIntegersRingObj ℓ E)).obj
      (Mod.regular (Profinite.padicIntegersRingObj ℓ E))) :=
    isDualizable_unit.of_iso
      ((upperStarFromPoint T).mapModRegularIso _).symm
  have : IsMonHom ((upperStarFromPoint T).map
      (Profinite.padicIntegersRingObjToIntegersModPow ℓ E n)) :=
    Functor.isMonHom_map_of_monObj (upperStarFromPoint T)
      _ _ _ (mapMonHom ℓ E n)
  have hA := @DerivedCategory.isDualizable_singleFunctor_obj_of_shortExact
    (Mod (Sheaf (Scheme.ProEt.topology T) Ab.{u + 1})
      ((upperStarFromPoint T).obj (Profinite.padicIntegersRingObj ℓ E)))
    (inferInstance) (inferInstance) (inferInstance) (inferInstance) (inferInstance)
    (targetModClosed ℓ E T) (targetModBraided ℓ E T) (targetDerived ℓ E T)
    (inferInstance)
    SM hs hR hR
  let e' :=
    (@Functor.mapModComapIso _ _ _ _ _ _ (upperStarFromPoint T) _
      (Profinite.padicIntegersRingObj ℓ E) (integralMonObj ℓ E)
      (Profinite.integersModPowRingObj ℓ E n) (quotientMonObj ℓ E n)
      (Profinite.padicIntegersRingObjToIntegersModPow ℓ E n)
      (mapMonHom ℓ E n)).app
      (Mod.regular (Profinite.integersModPowRingObj ℓ E n))
  let e'' :=
    (@DerivedCategory.singleFunctor
      (Mod (Sheaf (Scheme.ProEt.topology T) Ab.{u + 1})
        ((upperStarFromPoint T).obj (Profinite.padicIntegersRingObj ℓ E)))
      (inferInstance) (inferInstance) (targetDerived ℓ E T) 0).mapIso e'
  exact hA.of_iso e''

/-- The ambient module category has a standard derived localization. -/
noncomputable local instance targetDerivedAmbient (T : Scheme.{u}) :
    HasDerivedCategory.{u + 2} (QuotientChange.Modules
      (Profinite.padicIntegersRingObj ℓ E) T) :=
  HasDerivedCategory.standard _

/-- The ambient derived category has its standard monoidal structure. -/
@[instance_reducible]
noncomputable def ambientMonoidal (T : Scheme.{u}) :
    MonoidalCategory (DerivedCategory (QuotientChange.Modules
      (Profinite.padicIntegersRingObj ℓ E) T)) :=
  inferInstance

/-- The quotient coefficient is dualizable in the ambient derived localization. -/
theorem isDualizable_integersModPowReduction_ambient (T : Scheme.{u}) :
    @IsDualizable _ _ (ambientMonoidal ℓ E T)
      (QuotientChange.B (Profinite.padicIntegersRingObjToIntegersModPow ℓ E n) T) := by
  have : (upperStarFromPoint T).IsLeftAdjoint :=
    (pointUpperStarLowerStarAdjunction.comp
      (ProEtale.upperStarLowerStarAdjunction Ab.{u + 1} (toSpecZ T))).isLeftAdjoint
  have : ((upperStarFromPoint T).mapMod
      (Profinite.padicIntegersRingObj ℓ E)).Additive :=
    ⟨Mod.hom_ext _ _ (upperStarFromPoint T).map_add⟩
  have : Functor.PreservesZeroMorphisms ((upperStarFromPoint T).mapMod
      (Profinite.padicIntegersRingObj ℓ E)) :=
    Functor.preservesZeroMorphisms_of_additive _
  let SM := @ShortComplex.map _ _ _ _ _ _ (quotientSequence ℓ E n T)
    ((upperStarFromPoint T).mapMod (Profinite.padicIntegersRingObj ℓ E)) this
  have hs := (quotientSequence_exact ℓ E n T).map_of_exact
    ((upperStarFromPoint T).mapMod (Profinite.padicIntegersRingObj ℓ E))
  have hR : IsDualizable (((upperStarFromPoint T).mapMod
      (Profinite.padicIntegersRingObj ℓ E)).obj
      (Mod.regular (Profinite.padicIntegersRingObj ℓ E))) :=
    isDualizable_unit.of_iso
      ((upperStarFromPoint T).mapModRegularIso _).symm
  have : IsMonHom ((upperStarFromPoint T).map
      (Profinite.padicIntegersRingObjToIntegersModPow ℓ E n)) :=
    Functor.isMonHom_map_of_monObj (upperStarFromPoint T)
      _ _ _ (mapMonHom ℓ E n)
  have hA := @DerivedCategory.isDualizable_singleFunctor_obj_of_shortExact_independent
    (Mod (Sheaf (Scheme.ProEt.topology T) Ab.{u + 1})
      ((upperStarFromPoint T).obj (Profinite.padicIntegersRingObj ℓ E)))
    (inferInstance) (inferInstance) (inferInstance) (inferInstance) (inferInstance)
    (targetModClosed ℓ E T) (targetModBraided ℓ E T)
    (HasDerivedCategory.standard _) (inferInstance) SM hs hR hR
  let e' :=
    (@Functor.mapModComapIso _ _ _ _ _ _ (upperStarFromPoint T) _
      (Profinite.padicIntegersRingObj ℓ E) (integralMonObj ℓ E)
      (Profinite.integersModPowRingObj ℓ E n) (quotientMonObj ℓ E n)
      (Profinite.padicIntegersRingObjToIntegersModPow ℓ E n)
      (mapMonHom ℓ E n)).app
      (Mod.regular (Profinite.integersModPowRingObj ℓ E n))
  let e'' :=
    (@DerivedCategory.singleFunctor
      (Mod (Sheaf (Scheme.ProEt.topology T) Ab.{u + 1})
        ((upperStarFromPoint T).obj (Profinite.padicIntegersRingObj ℓ E)))
      (inferInstance) (inferInstance) (HasDerivedCategory.standard _) 0).mapIso e'
  exact hA.of_iso e''
end CondensedRing
end AlgebraicGeometry.ProEtale
