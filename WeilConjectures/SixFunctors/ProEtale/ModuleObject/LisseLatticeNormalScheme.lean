/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.ProEtaleOriginFromFiniteModels
public import WeilConjectures.CategoryTheory.Abelian.CokernelEndPowTowerIsLimit
public import WeilConjectures.CategoryTheory.Abelian.CokernelEndPowTowerLimits
public import WeilConjectures.CategoryTheory.ModuleObjects.FreeSMulNatTrans
public import WeilConjectures.ConstructibleSheaf.UnderlyingAbelian
public import WeilConjectures.SixFunctors.ProEtale.Comparison.ForgetUpperStar
public import WeilConjectures.SixFunctors.ProEtale.IsLimitOfCover
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.LisseLatticeEmbedding
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.LocallyFreeReduction
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.PadicIntegersSmulRegularLimit
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.UniformizerReduction

/-!
# Lattices of lisse `E`-modules on connected normal schemes

Let `X` be a connected Noetherian scheme whose local rings are integrally closed domains (for
instance a nonempty connected normal scheme of finite type over a field), `ℓ` a prime and
`E ⊆ ℚ̄_ℓ` a finite extension of `ℚ_ℓ`, with ring of integers `𝒪_E` and uniformiser `ϖ`.
Every lisse `E_X`-module `L` contains a lisse `𝒪_{E,X}`-submodule `M` with `M[1/ℓ] = L`; the
reductions `Mₙ = M/ϖⁿM` are finite locally constant étale sheaves and `M ≅ lim Mₙ`
(`AlgebraicGeometry.ProEtale.exists_lisse_integral_lattice_of_isIntegrallyClosed_stalk`).

The lattice is
`ProEtale.exists_mono_isLocallyFree_padicIntegers_of_isIntegrallyClosed_stalk`.
The statements on the reductions hold for every locally free `𝒪_{E,X}`-module `M`:

* `AlgebraicGeometry.ProEtale.exists_isFiniteLocallyConstantSheaf_iso_of_isLocallyFree`: the
  reduction `M/ϖⁿM`, which is pro-étale locally `(𝒪_E/ϖⁿ)ʳ`, is `ν^* G` for a finite locally
  constant sheaf `G` on the small étale site of `X`;
* `AlgebraicGeometry.ProEtale.isLimit_cokernelEndPowTowerCone_of_isLocallyFree`: `M` is the limit
  of its reductions, `𝒪_{E,X} = C(-, 𝒪_E)` being the limit of the `C(-, 𝒪_E/ϖⁿ)`.

## Implementation details

The reduction `M/ϖⁿM` is killed by `ℓⁿ`, hence is the underlying abelian sheaf of a sheaf of
`ℤ/ℓⁿ`-modules. Pro-étale locally `M/ϖⁿM ≅ (𝒪_E/ϖⁿ)ʳ` is constant with finite value, so this
sheaf of `ℤ/ℓⁿ`-modules comes from a finite locally constant étale sheaf
(`AlgebraicGeometry.Scheme.etale_origin_of_finite_models`). That `M` is
the limit of its reductions is local on `X`.
-/

@[expose] public section

universe u

open CategoryTheory Limits Opposite

open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale

open Scheme PadicAlgCl CondensedRing

variable {ℓ : ℕ} [Fact ℓ.Prime] {E : FiniteIntermediateField ℓ}

/-- **The reductions of a locally free `𝒪_{E,X}`-module are finite locally constant étale
sheaves.** Let `M` be a locally free `𝒪_{E,X}`-module on a Noetherian scheme `X` and `ϖ` a
uniformiser of `𝒪_E`. The reduction `M/ϖⁿM` is, as a sheaf of abelian groups, the pullback
`ν^* G` of a finite locally constant sheaf `G` of abelian groups on the small étale site of `X`. -/
theorem exists_isFiniteLocallyConstantSheaf_iso_of_isLocallyFree {X : Scheme.{u}}
    [IsNoetherian X]
    (M : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.val) X))
    (hM : IsLocallyFree (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.val) X) M)
    (ϖ : integers ℓ E.val) (hϖ : IsLocalRing.maximalIdeal (integers ℓ E.val) = Ideal.span {ϖ})
    (n : ℕ) :
    ∃ G : Sheaf X.smallEtaleTopology Ab.{u + 1}, IsFiniteLocallyConstantSheaf G ∧
      Nonempty ((ν^*(X)[Ab.{u + 1}]).obj G ≅
        ((cokernelEndPowTower (padicIntegersSmul ϖ M)).obj (op n)).X) := by
  let Λ := ULift.{u + 1} (ZMod (ℓ ^ n))
  have : Finite Λ := inferInstanceAs (Finite (ULift (ZMod (ℓ ^ n))))
  set P := ((cokernelEndPowTower (padicIntegersSmul ϖ M)).obj (op n)).X
  let Φ (Y : Scheme.{u}) := sheafCompose (ProEt.topology Y)
    (forget₂ (ModuleCat.{u + 1} Λ) Ab.{u + 1})
  obtain ⟨M', ⟨eM'⟩⟩ := Sheaf.exists_ulift_zmod_module_sheaf_of_nsmul_id_eq_zero _ (ℓ ^ n) P
    (nsmul_id_cokernelEndPowTower_padicIntegersSmul_eq_zero M ϖ hϖ n)
  obtain ⟨𝒰, h𝒰⟩ := hM
  have hmodels : ∀ i : 𝒰.I₀, ∃ A : ModuleCat.{u + 1} Λ, Finite A ∧
      Nonempty ((ProEtale.upperStar (ModuleCat.{u + 1} Λ) (𝒰.f i)).obj M' ≅
        (constantSheaf (ProEt.topology (𝒰.X i)) (ModuleCat.{u + 1} Λ)).obj A) := by
    intro i
    obtain ⟨r, ⟨e⟩⟩ := h𝒰 i
    obtain ⟨A, hA, ⟨eA⟩⟩ :=
      isFiniteConstantZModSheaf_upperStar_cokernelEndPowTower (𝒰.f i) M ϖ hϖ n r e
    exact ⟨A, hA, ⟨(fullyFaithfulSheafCompose _
      (ModuleCat.fullyFaithfulForget₂ULiftZMod.{u + 1} (ℓ ^ n))).preimageIso
      ((sheafComposeForget₂CompUpperStarIso Λ (𝒰.f i)).symm.app M' ≪≫
        (ProEtale.upperStar Ab.{u + 1} (𝒰.f i)).mapIso eM' ≪≫ eA)⟩⟩
  obtain ⟨G', hG', ⟨eG'⟩⟩ := etale_origin_of_finite_models X Λ M'
    ⟨ULift.{u + 1} 𝒰.I₀, fun i ↦ 𝒰.X i.down, fun i ↦ 𝒰.f i.down, by
      have h : Presieve.ofArrows (fun i : ULift.{u + 1} 𝒰.I₀ ↦ 𝒰.X i.down)
          (fun i ↦ 𝒰.f i.down) = 𝒰.presieve₀ := by
        refine le_antisymm (fun _ _ ⟨i⟩ ↦ ⟨i.down⟩) fun _ _ ⟨i⟩ ↦ ?_
        exact Presieve.ofArrows.mk (ι := ULift.{u + 1} 𝒰.I₀) (Y := fun i ↦ 𝒰.X i.down) ⟨i⟩
      rw [h]
      exact 𝒰.mem₀, fun i ↦ hmodels i.down⟩
  exact ⟨(sheafCompose _ (forget₂ (ModuleCat.{u + 1} Λ) Ab.{u + 1})).obj G',
    IsFiniteLocallyConstantSheaf.sheafCompose_forget₂ G',
    ⟨(sheafComposeForget₂CompComparisonUpperStarIso Λ X).app G' ≪≫ (Φ X).mapIso eG' ≪≫ eM'⟩⟩

/-- For `f` weakly étale, the regular module over `f^* 𝒪_{E,X}` is the limit of its reductions
modulo the powers of the pulled back constant section `ϖ`. -/
noncomputable def isLimitCokernelEndPowTowerConeSmulRegularUpperStar {X U : Scheme.{u}}
    (f : U ⟶ X) [WeaklyEtale f] (ϖ : integers ℓ E.val)
    (hϖ : IsLocalRing.maximalIdeal (integers ℓ E.val) = Ideal.span {ϖ}) :
    IsLimit (cokernelEndPowTowerCone (End.of ((Mod.smulNatTrans
      (Functor.LaxMonoidal.ε (ProEtale.upperStar Ab.{u + 1} f) ≫
        (ProEtale.upperStar Ab.{u + 1} f).map (padicIntegersConstSectionRingHom ℓ E X ϖ).hom)).app
      (Mod.regular ((ProEtale.upperStar Ab.{u + 1} f).obj
        (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.val) X)))))) := by
  set F := ProEtale.upperStar Ab.{u + 1} f
  set R := condensedRingObj (Profinite.padicIntegersRingObj ℓ E.val) X
  set t := (padicIntegersConstSectionRingHom ℓ E X ϖ).hom
  refine isLimitOfReflects (Mod.forget (F.obj R))
    ((isLimitCokernelEndPowTowerConeMapEquiv (Mod.forget (F.obj R)) _).symm ?_)
  change IsLimit (cokernelEndPowTowerCone (A := F.obj R) (End.of (Mod.globalSmul
    (Functor.LaxMonoidal.ε F ≫ F.map t) (Mod.regular (F.obj R)))))
  rw [Mod.globalSmul_regular_obj F t]
  exact (isLimitCokernelEndPowTowerConeMapEquiv F _)
    (isLimitOfPreserves F (isLimitCokernelEndPowTowerConeGlobalSmulRegular X ϖ hϖ))

/-- **A locally free `𝒪_{E,X}`-module is the limit of its reductions.** For a uniformiser `ϖ` of
`𝒪_E`, the cone of the projections `M ⟶ M/ϖⁿM` is a limit cone. -/
theorem isLimit_cokernelEndPowTowerCone_of_isLocallyFree {X : Scheme.{u}}
    (M : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.val) X))
    (hM : IsLocallyFree (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.val) X) M)
    (ϖ : integers ℓ E.val) (hϖ : IsLocalRing.maximalIdeal (integers ℓ E.val) = Ideal.span {ϖ}) :
    Nonempty (IsLimit (cokernelEndPowTowerCone (padicIntegersSmul ϖ M))) := by
  set R := condensedRingObj (Profinite.padicIntegersRingObj ℓ E.val) X
  set t := (padicIntegersConstSectionRingHom ℓ E X ϖ).hom
  obtain ⟨𝒰, h𝒰⟩ := hM
  suffices h : Nonempty (IsLimit (cokernelEndPowTowerCone (A := M.X)
      (End.of (Mod.globalSmul t M)))) by
    obtain ⟨h⟩ := h
    exact ⟨isLimitOfReflects (Mod.forget R)
      ((isLimitCokernelEndPowTowerConeMapEquiv (Mod.forget R) (padicIntegersSmul ϖ M)).symm h)⟩
  refine nonempty_isLimit_of_cover _ 𝒰 fun i ↦ ?_
  have : WeaklyEtale (𝒰.f i) :=
    Scheme.proetalePrecoverage_le_precoverage_weaklyEtale _ 𝒰.mem₀ (.mk i)
  set F := ProEtale.upperStar Ab.{u + 1} (𝒰.f i)
  set s := Functor.LaxMonoidal.ε F ≫ F.map t
  obtain ⟨n, ⟨e⟩⟩ := h𝒰 i
  refine ⟨(isLimitCokernelEndPowTowerConeMapEquiv F _).symm ?_⟩
  change IsLimit (cokernelEndPowTowerCone (A := F.obj M.X) (End.of (F.map (Mod.globalSmul t M))))
  rw [← Mod.globalSmul_mapMod F t M]
  refine isLimitCokernelEndPowTowerConeOfIso ((Mod.forget _).mapIso e.symm)
    (End.of (Mod.globalSmul s (Mod.finiteFree (F.obj R) n))) _ ?_ ?_
  · simp only [Mod.globalSmul_eq_smulHom]
    exact Mod.smulHom_naturality s e.inv
  · have hP : IsLimit (cokernelEndPowTowerCone
        (End.of ((Mod.smulNatTrans s).app (Mod.finiteFree (F.obj R) n)))) := by
      rw [Mod.smulNatTrans_app_finiteFree]
      exact isLimitCokernelEndPowTowerConeBiproductMap _ _ fun _ ↦
        isLimitCokernelEndPowTowerConeSmulRegularUpperStar (𝒰.f i) ϖ hϖ
    have : PreservesLimitsOfShape ℕᵒᵖ
        (Mod.forget (D := Sheaf (Scheme.ProEt.topology (𝒰.X i)) Ab.{u + 1}) (F.obj R)) :=
      inferInstance
    have h := isLimitOfPreserves
      (Mod.forget (D := Sheaf (Scheme.ProEt.topology (𝒰.X i)) Ab.{u + 1}) (F.obj R)) hP
    have h3 := (isLimitCokernelEndPowTowerConeMapEquiv _ _) h
    exact h3

/-- **Lattices of lisse `E`-modules on connected normal schemes.** Let `X` be a connected Noetherian
scheme whose local rings are integrally closed domains and `E/ℚ_ℓ` finite. Every lisse (locally
free) `E_X`-module `L` contains a lisse `𝒪_{E,X}`-submodule `M` with `M[1/ℓ] = L`: there is a
monomorphism `ι : M ⟶ L` of `𝒪_{E,X}`-modules with adjoint `E_X ⊗_{𝒪_{E,X}} M ≅ L`. For every
uniformiser `ϖ` of `𝒪_E`, the reductions `Mₙ = M/ϖⁿM` are finite locally constant étale sheaves
(`Mₙ ≅ ν^* Gₙ` with `Gₙ` finite locally constant on the small étale site), and `M ≅ lim Mₙ`. -/
theorem exists_lisse_integral_lattice_of_isIntegrallyClosed_stalk {X : Scheme.{u}}
    [IsNoetherian X] [ConnectedSpace X]
    (hX : ∀ x : X, IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x))
    (L : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.continuousMapRingObj E.val) X))
    (hL : IsLocallyFree (condensedRingObj (Profinite.continuousMapRingObj E.val) X) L) :
    ∃ (M : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
        (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.val) X))
      (ι : M ⟶ (Mod.comap (padicIntegersToPadicSubfield X ℓ E)).obj L),
      IsLocallyFree (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.val) X) M ∧ Mono ι ∧
        IsIso (((Mod.extendRestrictAdjunction (padicIntegersToPadicSubfield X ℓ E)).homEquiv
          M L).symm ι) ∧
        ∀ ϖ : integers ℓ E.val, IsLocalRing.maximalIdeal (integers ℓ E.val) = Ideal.span {ϖ} →
          (∀ n : ℕ, ∃ G : Sheaf X.smallEtaleTopology Ab.{u + 1}, IsFiniteLocallyConstantSheaf G ∧
            Nonempty ((ν^*(X)[Ab.{u + 1}]).obj G ≅
              ((cokernelEndPowTower (padicIntegersSmul ϖ M)).obj (op n)).X)) ∧
          Nonempty (IsLimit (cokernelEndPowTowerCone (padicIntegersSmul ϖ M))) := by
  obtain ⟨M, ι, hM, hι, hι'⟩ :=
    exists_mono_isLocallyFree_padicIntegers_of_isIntegrallyClosed_stalk hX L hL
  exact ⟨M, ι, hM, hι, hι', fun ϖ hϖ ↦
    ⟨exists_isFiniteLocallyConstantSheaf_iso_of_isLocallyFree M hM ϖ hϖ,
      isLimit_cokernelEndPowTowerCone_of_isLocallyFree M hM ϖ hϖ⟩⟩

end AlgebraicGeometry.ProEtale
