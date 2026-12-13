/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.CartierPoleBoundaryPrincipal
public import WeilConjectures.EtaleCohomology.TateTwist.KummerClass.Basic

/-!
# Stalks of subsheaves and closed direct images of the constant sheaf `ℤ`

The stalks of a subsheaf of the constant étale sheaf `ℤ`, and of the direct image `i_* ℤ` along a
closed immersion, are projective abelian groups (they are `0` or `ℤ`). Hence extension of scalars
preserves short exact sequences ending in such sheaves
(`AlgebraicGeometry.Etale.shortExact_map_extendScalars`).

## Main statements

- `AlgebraicGeometry.Etale.projective_sheafFiber_of_mono`
- `AlgebraicGeometry.Etale.projective_sheafFiber_lowerStar_supportedIntegralConstant`
-/

@[expose] public section

universe v u

open CategoryTheory Limits

/-- An abelian group isomorphic to `ℤ` is projective. -/
lemma AddCommGrpCat.projective_of_addEquiv_int {G : AddCommGrpCat.{v}} (e : G ≃+ ℤ) :
    Projective G where
  factors {E F} f p hp := by
    rw [AddCommGrpCat.epi_iff_surjective] at hp
    obtain ⟨y, hy⟩ := hp (f.hom (e.symm 1))
    refine ⟨AddCommGrpCat.ofHom ((zmultiplesHom E y).comp e.toAddMonoidHom), ?_⟩
    ext g
    obtain ⟨n, rfl⟩ := e.symm.surjective g
    have hg : e.symm n = n • e.symm 1 := by
      rw [← map_zsmul, smul_eq_mul, mul_one]
    simp [hg, hy]

/-- A quotient of `ℤ` without torsion is projective: it is either `0` or isomorphic to `ℤ`. -/
lemma AddCommGrpCat.projective_of_surjective_of_injective_zsmul {G : AddCommGrpCat.{v}}
    (f : ℤ →+ G) (hf : Function.Surjective f)
    (hG : ∀ n : ℤ, n ≠ 0 → Function.Injective fun g : G ↦ n • g) : Projective G := by
  by_cases hinj : Function.Injective f
  · exact AddCommGrpCat.projective_of_addEquiv_int (AddEquiv.ofBijective f ⟨hinj, hf⟩).symm
  · obtain ⟨n, hn, hn0⟩ : ∃ n : ℤ, f n = 0 ∧ n ≠ 0 := by
      by_contra! h
      exact hinj ((injective_iff_map_eq_zero f).2 h)
    have : Subsingleton G := by
      refine ⟨fun a b ↦ ?_⟩
      obtain ⟨a, rfl⟩ := hf a
      obtain ⟨b, rfl⟩ := hf b
      refine hG n hn0 ?_
      simp only [← map_zsmul, smul_eq_mul]
      rw [mul_comm n a, mul_comm n b, ← smul_eq_mul, ← smul_eq_mul, map_zsmul, map_zsmul, hn,
        smul_zero, smul_zero]
    exact Projective.of_iso (AddCommGrpCat.isZero_of_subsingleton G).isoZero.symm inferInstance

/-- An abelian group embedding into `ℤ` is projective: it is either `0` or isomorphic to `ℤ`. -/
lemma AddCommGrpCat.projective_of_injective_int {G : AddCommGrpCat.{v}} (φ : G →+ ℤ)
    (hφ : Function.Injective φ) : Projective G := by
  have := isAddCyclic_of_injective φ hφ
  obtain ⟨g, hg⟩ := IsAddCyclic.exists_generator (α := G)
  refine AddCommGrpCat.projective_of_surjective_of_injective_zsmul (zmultiplesHom G g)
    (fun x ↦ ?_) fun n hn a b hab ↦ hφ (zsmul_right_injective hn ?_)
  · obtain ⟨k, hk⟩ := hg x
    exact ⟨k, hk⟩
  · simpa using congrArg φ hab

namespace AlgebraicGeometry.Etale

open Scheme

/-- A subsheaf of the constant sheaf `ℤ` has projective stalks. -/
theorem projective_sheafFiber_of_mono {X : Scheme.{u}}
    {L : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}} (t : L ⟶ supportedIntegralConstant X)
    [Mono t] (x : X) : Projective ((X.uliftPointSmallEtale x).sheafFiber.obj L) := by
  have : LocallySmall.{u + 1} X.Etale := locallySmall_max.{u + 1, u}
  let P := X.uliftPointSmallEtale x
  have hm : Mono (P.sheafFiber.map t ≫ (P.sheafFiberConstantSheafIso _).hom) := inferInstance
  rw [AddCommGrpCat.mono_iff_injective] at hm
  exact AddCommGrpCat.projective_of_injective_int
    (AddEquiv.ulift.toAddMonoidHom.comp (P.sheafFiber.map t ≫
      (P.sheafFiberConstantSheafIso _).hom).hom) (AddEquiv.ulift.injective.comp hm)

/-- The direct image `i_* ℤ` along a closed immersion has projective stalks. -/
theorem projective_sheafFiber_lowerStar_supportedIntegralConstant {D X : Scheme.{u}}
    (i : D ⟶ X) [IsClosedImmersion i] (x : X) :
    Projective ((X.uliftPointSmallEtale x).sheafFiber.obj
      ((lowerStar AddCommGrpCat.{u + 1} i).obj (supportedIntegralConstant D))) := by
  have : LocallySmall.{u + 1} X.Etale := locallySmall_max.{u + 1, u}
  let P := X.uliftPointSmallEtale x
  let e : supportedIntegralConstant X ⟶
      (lowerStar AddCommGrpCat.{u + 1} i).obj (supportedIntegralConstant D) :=
    (upperStarLowerStarAdjunction AddCommGrpCat.{u + 1} i).unit.app
        (supportedIntegralConstant X) ≫
      (lowerStar AddCommGrpCat.{u + 1} i).map
        ((Scheme.upperStarConstantSheafIso AddCommGrpCat.{u + 1} i).app _).hom
  have : Epi ((upperStarLowerStarAdjunction AddCommGrpCat.{u + 1} i).unit.app
      (supportedIntegralConstant X)) :=
    (Etale.shortExact_openClosedShortComplex AddCommGrpCat.{u + 1} i.openComplement.ι i _
      i.range_eq_compl_range_openComplement_ι).epi_g
  have : Epi e := epi_comp _ _
  have he : Epi ((P.sheafFiberConstantSheafIso _).inv ≫ P.sheafFiber.map e) := inferInstance
  rw [AddCommGrpCat.epi_iff_surjective] at he
  refine AddCommGrpCat.projective_of_surjective_of_injective_zsmul
    (((P.sheafFiberConstantSheafIso _).inv ≫ P.sheafFiber.map e).hom.comp
      (AddEquiv.ulift.symm : ℤ ≃+ ULift.{u + 1} ℤ).toAddMonoidHom)
      (he.comp AddEquiv.ulift.symm.surjective)
    fun n hn ↦ ?_
  have : Mono (n • 𝟙 (AddCommGrpCat.of (ULift.{u + 1} ℤ))) := by
    rw [AddCommGrpCat.mono_iff_injective]
    intro a b hab
    exact AddEquiv.ulift.injective
      (zsmul_right_injective hn (by simpa using congrArg ULift.down hab))
  have hm : Mono (P.sheafFiber.map ((lowerStar AddCommGrpCat.{u + 1} i).map
      ((constantSheaf D.smallEtaleTopology AddCommGrpCat.{u + 1}).map
        (n • 𝟙 (AddCommGrpCat.of (ULift.{u + 1} ℤ)))))) := inferInstance
  rw [AddCommGrpCat.mono_iff_injective] at hm
  have := P.sheafFiber_additive (A := AddCommGrpCat.{u + 1})
  simp only [Functor.map_smul, CategoryTheory.Functor.map_id, AddCommGrpCat.hom_zsmul,
    AddCommGrpCat.hom_id] at hm
  exact fun a b hab ↦ hm (by simpa using hab)

end AlgebraicGeometry.Etale
