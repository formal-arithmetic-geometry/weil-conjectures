/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Sites.KilledSheafModule
public import WeilConjectures.CategoryTheory.Abelian.CokernelEndPowTowerLimits
public import WeilConjectures.CategoryTheory.ModuleObjects.FreeSMulNatTrans
public import WeilConjectures.CategoryTheory.Sites.ConstantSheafCompose
public import WeilConjectures.ConstructibleSheaf.ProEtaleModule.LocallyFree
public import WeilConjectures.NumberTheory.Padics.IntegersModElemPowFinite
public import WeilConjectures.SixFunctors.ProEtale.Comparison.ConstantSheaf
public import WeilConjectures.SixFunctors.ProEtale.FiniteLocallyConstantCokernel.ConstantPullback
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.PadicIntegersSmulRegularLimit
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.UniformizerReduction

/-!
# Local structure of the reductions of a locally free `𝒪_{E,X}`-module

Let `E ⊆ ℚ̄_ℓ` be a finite extension of `ℚ_ℓ` with uniformiser `ϖ`, `X` a scheme and `M` an
`𝒪_{E,X}`-module on `X_proét`. Write `M/ϖⁿM` for the reduction
`(cokernelEndPowTower (padicIntegersSmul ϖ M)).obj (op n)`.

## Main results

- `AlgebraicGeometry.ProEtale.nsmul_id_cokernelEndPowTower_padicIntegersSmul_eq_zero`: the
  abelian sheaf `M/ϖⁿM` is killed by `ℓⁿ`.
- `AlgebraicGeometry.ProEtale.isFiniteConstantZModSheaf_upperStar_cokernelEndPowTower`: if
  `g^* M ≅ (g^* 𝒪_{E,X})ʳ` for a morphism `g : W ⟶ X`, then `g^*(M/ϖⁿM)` is the underlying
  abelian sheaf of a constant sheaf of finite `ℤ/ℓⁿ`-modules
  (`AlgebraicGeometry.ProEtale.IsFiniteConstantZModSheaf`).

## Implementation details

The pullback `g^*(M/ϖⁿM)` is the reduction of `g^* M ≅ ⨁ (g^* 𝒪_{E,X})` modulo `ϖⁿ`, the
biproduct of the reductions of the summands. The reduction of `𝒪_{E,X}` is
`C(-, 𝒪_E ⧸ ϖⁿ)`, the constant sheaf with value the finite ring `𝒪_E ⧸ ϖⁿ`, and pullbacks of
constant sheaves are constant.
-/

@[expose] public section

universe u

open CategoryTheory Limits Opposite

open scoped CategoryTheory.Obj

attribute [local instance] Abelian.hasFiniteBiproducts

namespace AlgebraicGeometry.ProEtale

open Scheme PadicAlgCl CondensedRing

section FiniteConstant

variable (N : ℕ) {W : Scheme.{u}}

/-- An abelian sheaf on `W_proét` is the underlying sheaf of a constant sheaf of finite
`ULift (ℤ/N)`-modules. -/
def IsFiniteConstantZModSheaf (P : Sheaf (ProEt.topology W) Ab.{u + 1}) : Prop :=
  ∃ A : ModuleCat.{u + 1} (ULift.{u + 1} (ZMod N)), Finite A ∧
    Nonempty (P ≅ (sheafCompose (ProEt.topology W)
      (forget₂ (ModuleCat.{u + 1} (ULift.{u + 1} (ZMod N))) Ab.{u + 1})).obj
        ((constantSheaf (ProEt.topology W) _).obj A))

variable {N}

/-- Being the underlying sheaf of a constant sheaf of finite modules is invariant under
isomorphism. -/
lemma IsFiniteConstantZModSheaf.of_iso {P P' : Sheaf (ProEt.topology W) Ab.{u + 1}}
    (e : P ≅ P') (h : IsFiniteConstantZModSheaf N P) : IsFiniteConstantZModSheaf N P' :=
  let ⟨A, hA, ⟨e'⟩⟩ := h
  ⟨A, hA, ⟨e.symm ≪≫ e'⟩⟩

/-- The constant abelian sheaf with value a finite abelian group killed by `N` is the underlying
sheaf of a constant sheaf of finite `ULift (ℤ/N)`-modules. -/
lemma isFiniteConstantZModSheaf_constantSheaf (Q : Type) [AddCommGroup Q] [Finite Q]
    (hQ : ∀ x : Q, N • x = 0) :
    IsFiniteConstantZModSheaf N ((constantSheaf (ProEt.topology W) Ab.{u + 1}).obj
      (AddCommGrpCat.of (ULift.{u + 1} Q))) := by
  let : Module (ZMod N) Q := AddCommGroup.zmodModule hQ
  let : Module (ULift.{u + 1} (ZMod N)) (ULift.{u + 1} Q) :=
    Module.compHom _ (ULift.ringEquiv : ULift.{u + 1} (ZMod N) ≃+* ZMod N).toRingHom
  have : (ProEt.topology W).PreservesSheafification
      (forget₂ (ModuleCat.{u + 1} (ULift.{u + 1} (ZMod N))) Ab.{u + 1}) :=
    GrothendieckTopology.instPreservesSheafification _ _
  exact ⟨ModuleCat.of _ (ULift.{u + 1} Q), inferInstanceAs (Finite (ULift Q)),
    ⟨((constantSheafCompSheafComposeIso (ProEt.topology W)
      (forget₂ (ModuleCat.{u + 1} (ULift.{u + 1} (ZMod N))) Ab.{u + 1})).app
        (ModuleCat.of _ (ULift.{u + 1} Q))).symm⟩⟩

/-- Underlying sheaves of constant sheaves of finite modules are stable under finite biproducts. -/
lemma IsFiniteConstantZModSheaf.biproduct {r : ℕ}
    (P : Fin r → Sheaf (ProEt.topology W) Ab.{u + 1})
    (h : ∀ i, IsFiniteConstantZModSheaf N (P i)) : IsFiniteConstantZModSheaf N (⨁ P) := by
  choose A hA e using h
  let Φ := sheafCompose (ProEt.topology W)
    (forget₂ (ModuleCat.{u + 1} (ULift.{u + 1} (ZMod N))) Ab.{u + 1})
  let K := constantSheaf (ProEt.topology W) (ModuleCat.{u + 1} (ULift.{u + 1} (ZMod N)))
  have : ((sheafSections (ProEt.topology W) (ModuleCat.{u + 1} (ULift.{u + 1} (ZMod N)))).obj
      (op (ProEt.mk (𝟙 W)))).Additive := ⟨fun {_ _ _ _} ↦ rfl⟩
  have := (constantSheafAdj (ProEt.topology W) (ModuleCat.{u + 1} (ULift.{u + 1} (ZMod N)))
    (ProEt.isTerminalMkId W)).left_adjoint_additive
  have : Finite (⨁ A : ModuleCat.{u + 1} (ULift.{u + 1} (ZMod N))) :=
    Finite.of_equiv _ (ModuleCat.biproductIsoPi A).symm.toLinearEquiv.toEquiv
  exact ⟨⨁ A, this, ⟨biproduct.mapIso (fun i ↦ (e i).some) ≪≫ (Φ.mapBiproduct _).symm ≪≫
    Φ.mapIso (K.mapBiproduct A).symm⟩⟩

end FiniteConstant

variable {ℓ : ℕ} [Fact ℓ.Prime] {E : FiniteIntermediateField ℓ}

/-- The reduction of the regular `𝒪_{E,X}`-module modulo `ϖⁿ` is `C(-, 𝒪_E ⧸ ϖⁿ)`. -/
noncomputable def cokernelGlobalSmulRegularPowIso (X : Scheme.{u})
    (ϖ : integers ℓ E.val) (hϖ : ϖ ≠ 0) (n : ℕ) :
    letI := normedFieldOfAlgebra ℓ E.val
    cokernel ((End.of (Mod.globalSmul (padicIntegersConstSectionRingHom ℓ E X ϖ).hom
      (Mod.regular (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.val) X)))) ^ n).asHom ≅
      continuousMapAbSheaf X (integersModElemPow ℓ E.val ϖ n) :=
  letI := normedFieldOfAlgebra ℓ E.val
  cokernel.mapIso _ _ (asIso (continuousMapComparison X (integers ℓ E.val)))
      (asIso (continuousMapComparison X (integers ℓ E.val)))
      (End.pow_asHom_comp_eq_comp_pow_asHom _
        (globalSmul_continuousMapCoefficientSectionRingHom_const_comp X ϖ) n) ≪≫
    cokernelIsoOfEq (pow_asHom_continuousMapAbSheafMul X ϖ n) ≪≫
    (cokernelIsCokernel _).coconePointUniqueUpToIso
      (shortExact_padicIntegersElemPowReductionShortComplex X ℓ E.val hϖ n).gIsCokernel

/-- The powers of the multiplication by `c ∈ 𝒪_E` on an `𝒪_{E,X}`-module are the
multiplications by the powers of `c`. -/
lemma padicIntegersSmul_pow_asHom {X : Scheme.{u}}
    (M : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.val) X)) (c : integers ℓ E.val) (n : ℕ)
          :
    (padicIntegersSmul c M ^ n).asHom = (padicIntegersSmul (c ^ n) M).asHom := by
  let κ := (Mod.toCatCenter (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.val) X)).comp
    (padicIntegersConstSectionRingHom ℓ E X)
  have hκ (a : integers ℓ E.val) : (padicIntegersSmul a M).asHom = (κ a).app M := rfl
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, hκ, map_one]
    rfl
  | succ n ih =>
    rw [pow_succ, End.mul_asHom, ih, hκ, hκ, hκ, pow_succ, map_mul]
    rfl

/-- The reduction `M/ϖⁿM` of an `𝒪_{E,X}`-module modulo a uniformiser is killed by `ℓⁿ`. -/
lemma nsmul_id_cokernelEndPowTower_padicIntegersSmul_eq_zero {X : Scheme.{u}}
    (M : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.val) X))
    (ϖ : integers ℓ E.val) (hϖ : IsLocalRing.maximalIdeal (integers ℓ E.val) = Ideal.span {ϖ})
    (n : ℕ) :
    (ℓ ^ n) • 𝟙 ((cokernelEndPowTower (padicIntegersSmul ϖ M)).obj (op n)).X = 0 := by
  let R := condensedRingObj (Profinite.padicIntegersRingObj ℓ E.val) X
  let κ := (Mod.toCatCenter R).comp (padicIntegersConstSectionRingHom ℓ E X)
  have hκ (a : integers ℓ E.val) : (padicIntegersSmul a M).asHom = (κ a).app M := rfl
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1
    (hϖ ▸ natCast_mem_maximalIdeal_integers ℓ E.val)
  have hN : (ℓ ^ n) • 𝟙 M = (κ (d ^ n)).asHom.app M ≫ (padicIntegersSmul ϖ M ^ n).asHom := by
    rw [padicIntegersSmul_pow_asHom, hκ, ← NatTrans.comp_app, ← End.mul_asHom, ← map_mul,
      ← mul_pow, mul_comm ϖ, hd, ← Nat.cast_pow, map_natCast, ← nsmul_one]
    rfl
  rw [cokernelEndPowTower_obj]
  set f := (padicIntegersSmul ϖ M ^ n).asHom
  have h : (ℓ ^ n) • 𝟙 (cokernel f) = 0 := by
    refine (cancel_epi (cokernel.π f)).1 ?_
    rw [comp_zero, Preadditive.comp_nsmul, Category.comp_id,
      ← Category.id_comp (cokernel.π f), ← Preadditive.nsmul_comp, hN, Category.assoc,
      cokernel.condition, comp_zero]
  generalize cokernel f = K at h ⊢
  have := congrArg (Mod.forget (D := Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) R).map h
  rwa [Functor.map_nsmul, CategoryTheory.Functor.map_id, Functor.map_zero] at this

/-- For `g : W ⟶ X`, the reduction modulo `ϖⁿ` of the regular module over `g^* 𝒪_{E,X}` is the
underlying sheaf of a constant sheaf of finite `ℤ/ℓⁿ`-modules. -/
lemma isFiniteConstantZModSheaf_cokernel_smulNatTrans_regular {X W : Scheme.{u}} (g : W ⟶ X)
    (ϖ : integers ℓ E.val) (hϖ : IsLocalRing.maximalIdeal (integers ℓ E.val) = Ideal.span {ϖ})
    (n : ℕ) :
    IsFiniteConstantZModSheaf (ℓ ^ n) ((Mod.forget
      ((ProEtale.upperStar Ab.{u + 1} g).obj
        (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.val) X))).obj
      (cokernel ((End.of ((Mod.smulNatTrans (Functor.LaxMonoidal.ε
        (ProEtale.upperStar Ab.{u + 1} g) ≫ (ProEtale.upperStar Ab.{u + 1} g).map
          (padicIntegersConstSectionRingHom ℓ E X ϖ).hom)).app
        (Mod.regular ((ProEtale.upperStar Ab.{u + 1} g).obj
          (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.val) X))))) ^ n).asHom)) := by
  set F := ProEtale.upperStar Ab.{u + 1} g
  set R := condensedRingObj (Profinite.padicIntegersRingObj ℓ E.val) X
  set t := (padicIntegersConstSectionRingHom ℓ E X ϖ).hom
  set s := Functor.LaxMonoidal.ε F ≫ F.map t
  have hne : ϖ ≠ 0 := fun h ↦ maximalIdeal_integers_ne_bot ℓ E.val (by
    rw [hϖ, h, Ideal.span_singleton_eq_bot])
  have := finite_integersModElemPow ℓ E.val hϖ n
  have h1 : Functor.mapEnd _ F (End.of (Mod.globalSmul t (Mod.regular R))) =
      End.of (Mod.globalSmul s (Mod.regular (F.obj R))) := by
    rw [Mod.globalSmul_regular_obj F t]
    rfl
  refine IsFiniteConstantZModSheaf.of_iso ?_ (isFiniteConstantZModSheaf_constantSheaf
    (integersModElemPow ℓ E.val ϖ n) (nsmul_integersModElemPow_eq_zero ℓ E.val hϖ n))
  letI := normedFieldOfAlgebra ℓ E.val
  exact (constantSheafCompUpperStarMkIdIso Ab.{u + 1} g).symm.app _ ≪≫
    F.mapIso (constantSheafIsoContinuousMapRingSheaf X (integersModElemPow ℓ E.val ϖ n)) ≪≫
    F.mapIso (cokernelGlobalSmulRegularPowIso X ϖ hne n).symm ≪≫
    cokernelEndPowMapIso F (End.of (Mod.globalSmul t (Mod.regular R))) n ≪≫
    cokernelIsoOfEq (by rw [h1]; rfl) ≪≫
    (cokernelEndPowMapIso (Mod.forget (F.obj R))
      (End.of ((Mod.smulNatTrans s).app (Mod.regular (F.obj R)))) n).symm

/-- **Local structure of the reductions of a locally free module.** If `g^* M ≅ (g^* 𝒪_{E,X})ʳ`
for a morphism `g : W ⟶ X`, then the pullback `g^*(M/ϖⁿM)` of the reduction of `M` modulo the
`n`-th power of a uniformiser is the underlying sheaf of a constant sheaf of finite
`ℤ/ℓⁿ`-modules. -/
theorem isFiniteConstantZModSheaf_upperStar_cokernelEndPowTower {X W : Scheme.{u}} (g : W ⟶ X)
    (M : Mod (Sheaf (ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.val) X))
    (ϖ : integers ℓ E.val) (hϖ : IsLocalRing.maximalIdeal (integers ℓ E.val) = Ideal.span {ϖ})
    (n r : ℕ)
    (e : ((ProEtale.upperStar Ab.{u + 1} g).mapMod
        (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.val) X)).obj M ≅
      Mod.finiteFree ((ProEtale.upperStar Ab.{u + 1} g).obj
        (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.val) X)) r) :
    IsFiniteConstantZModSheaf (ℓ ^ n) ((ProEtale.upperStar Ab.{u + 1} g).obj
      ((cokernelEndPowTower (padicIntegersSmul ϖ M)).obj (op n)).X) := by
  set F := ProEtale.upperStar Ab.{u + 1} g
  set R := condensedRingObj (Profinite.padicIntegersRingObj ℓ E.val) X
  set t := (padicIntegersConstSectionRingHom ℓ E X ϖ).hom
  set s := Functor.LaxMonoidal.ε F ≫ F.map t
  set φ := (Mod.smulNatTrans s).app (Mod.regular (F.obj R))
  have h2 : Functor.mapEnd _ F (Functor.mapEnd _ (Mod.forget R) (padicIntegersSmul ϖ M)) =
      End.of (Mod.globalSmul s ((F.mapMod R).obj M)) := by
    rw [Mod.globalSmul_mapMod F t M]
    rfl
  have h3 : Mod.globalSmul s ((F.mapMod R).obj M) ≫ e.hom.hom =
      e.hom.hom ≫ ((Mod.smulNatTrans s).app (Mod.finiteFree (F.obj R) r)).hom := by
    simp only [Mod.globalSmul_eq_smulHom]
    exact Mod.smulHom_naturality s e.hom
  have h4 : (Mod.smulNatTrans s).app (Mod.finiteFree (F.obj R) r) =
      biproduct.map (f := fun _ : Fin r ↦ Mod.regular (F.obj R))
        (g := fun _ ↦ Mod.regular (F.obj R)) fun _ ↦ (End.of φ).asHom :=
    Mod.smulNatTrans_app_finiteFree _ s r
  refine IsFiniteConstantZModSheaf.of_iso ?_ (IsFiniteConstantZModSheaf.biproduct _
    fun _ : Fin r ↦ isFiniteConstantZModSheaf_cokernel_smulNatTrans_regular g ϖ hϖ n)
  refine ((Mod.forget (F.obj R)).mapBiproduct _).symm ≪≫ ?_
  refine (Mod.forget (F.obj R)).mapIso (cokernelEndPowBiproductIso _ (fun _ ↦ End.of φ) n).symm ≪≫
    ?_
  refine (Mod.forget (F.obj R)).mapIso (cokernelIsoOfEq (g :=
    ((End.of ((Mod.smulNatTrans s).app (Mod.finiteFree (F.obj R) r))) ^ n).asHom)
    (by rw [h4]; rfl)) ≪≫ ?_
  refine cokernelEndPowMapIso (Mod.forget (F.obj R))
    (End.of ((Mod.smulNatTrans s).app (Mod.finiteFree (F.obj R) r))) n ≪≫ ?_
  refine (cokernel.mapIso _ _ ((Mod.forget (F.obj R)).mapIso e) ((Mod.forget (F.obj R)).mapIso e)
    (End.pow_asHom_comp_eq_comp_pow_asHom _ h3 n)).symm ≪≫ ?_
  refine (cokernelIsoOfEq (g :=
    ((Functor.mapEnd _ F (Functor.mapEnd _ (Mod.forget R) (padicIntegersSmul ϖ M))) ^ n).asHom)
    (by rw [h2]; rfl)) ≪≫ ?_
  exact (cokernelEndPowMapIso F (Functor.mapEnd _ (Mod.forget R) (padicIntegersSmul ϖ M)) n).symm ≪≫
    F.mapIso (cokernelEndPowMapIso (Mod.forget R) (padicIntegersSmul ϖ M) n).symm

end AlgebraicGeometry.ProEtale
