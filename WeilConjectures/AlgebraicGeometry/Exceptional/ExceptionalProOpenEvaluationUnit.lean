/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.Exceptional.ExceptionalSystemInterfaces

/-!
# The derived open evaluation and the open adjunction units

For a pro-étale compact-support construction `P` over a compactification `c`, the derived open
evaluation `P.openDerivedEvaluation n : P.derivedOpen ⋙ PZ_n ≅ PX_n ⋙ P.levelDerivedOpen n` is
compatible with the units of the system open adjunction `P.derivedOpenAdjunction` and the level
open adjunction `P.levelDerivedOpenAdjunction n`, through the inverse-image evaluation of the
derived open image.

## Main statements

* `AlgebraicGeometry.ExceptionalProCompactSupport.openDerivedEvaluation_unit`: the units of the
  system and level open adjunctions are compatible with the derived open evaluation.

## Implementation details

Both sides are compared on images of cochain complexes, where the derived open adjunctions,
the inverse-image evaluation and the derived open evaluation are fixed by their representative
equations, and the ordinary open evaluation is the mate of the ordinary inverse-image evaluation.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open CategoryTheory CategoryTheory.Limits SheafOfModules
namespace AlgebraicGeometry

attribute [local semireducible] exceptionalProSystemDerived exceptionalProLevelDerived

variable {O : Type (u + 1)} [CommRing O] {ell : O}
  {X Y : Scheme.{u}} {f : X ⟶ Y} {c : Compactification f}
  {PX : ExceptionalProEvaluation X O ell} {PY : ExceptionalProEvaluation Y O ell}
  {PZ : ExceptionalProEvaluation c.Z O ell}

/-- The diagram chase for the system side of `openDerivedEvaluation_unit_Q`. -/
private theorem unitLeft_chase {C : Type*} [Category C]
    {o₀ o₁ o₂ o₃ o₄ o₅ o₆ q₁ q₂ q₃ : C}
    {e : o₀ ⟶ o₁} {a : o₁ ⟶ o₂} {i : o₂ ⟶ o₃} {m : o₃ ⟶ o₄} {t₁ : o₄ ⟶ o₅} {t₂ : o₅ ⟶ o₆}
    {p : o₂ ⟶ q₁} {i' : q₁ ⟶ o₄} {q : o₁ ⟶ q₂} {r : q₂ ⟶ q₁} {s : q₁ ⟶ q₂} {w : q₂ ⟶ q₃}
    {z : q₃ ⟶ o₆} {y : o₀ ⟶ q₃}
    (n₁ : i ≫ m = p ≫ i') (n₂ : a ≫ p = q ≫ r) (n₃ : i' ≫ t₁ ≫ t₂ = s ≫ w ≫ z)
    (n₄ : r ≫ s = 𝟙 _) (n₅ : e ≫ q ≫ w = y) :
    e ≫ a ≫ i ≫ m ≫ t₁ ≫ t₂ = y ≫ z := by
  rw [reassoc_of% n₁, reassoc_of% n₂, n₃, reassoc_of% n₄, reassoc_of% n₅]

/-- The diagram chase for the level side of `openDerivedEvaluation_unit_Q`. -/
private theorem unitRight_chase {C : Type*} [Category C]
    {o₀ o₁ o₂ o₃ o₄ o₅ o₆ q₁ q₂ q₃ : C}
    {e : o₀ ⟶ o₁} {η : o₁ ⟶ o₂} {a : o₂ ⟶ o₃} {b : o₃ ⟶ o₄} {c : o₄ ⟶ o₅} {d : o₅ ⟶ o₆}
    {η' : o₀ ⟶ q₁} {x : q₁ ⟶ o₂} {y : q₁ ⟶ q₂} {w : q₂ ⟶ o₅} {u : o₀ ⟶ q₃} {v : q₃ ⟶ q₂}
    {z : q₃ ⟶ o₆}
    (r₁ : e ≫ η = η' ≫ x) (r₂ : x ≫ a ≫ b ≫ c = y ≫ w) (r₃ : η' ≫ y = u ≫ v)
    (r₄ : v ≫ w ≫ d = z) :
    e ≫ η ≫ a ≫ b ≫ c ≫ d = u ≫ z := by
  rw [reassoc_of% r₁, reassoc_of% r₂, reassoc_of% r₃, r₄]

/-- `ExceptionalProCompactSupport.openDerivedEvaluation_unit` on the image of a cochain complex. -/
private theorem openDerivedEvaluation_unit_Q
    (P : ExceptionalProCompactSupport O ell c PX PY PZ) (n : ℕ)
    (K : CochainComplex (CoefficientSystem (J := Scheme.ProEt.topology X) O ell) ℤ) :
    (PX.evaluation n).map (P.val.derivedOpenAdjunction.unit.app (DerivedCategory.Q.obj K)) ≫
      (P.val.openDerived.inverseEvaluation n).hom.app
        (P.val.derivedOpen.obj (DerivedCategory.Q.obj K)) =
    (P.val.levelDerivedOpenAdjunction n).unit.app
        ((PX.evaluation n).obj (DerivedCategory.Q.obj K)) ≫
      (P.val.openDerived.level n).inverse.map
        ((P.val.openDerivedEvaluation n).inv.app (DerivedCategory.Q.obj K)) := by
  obtain ⟨-, hopenT, hdT, hldT, hrep⟩ := P.property
  let ext := P.val.openExtension
  let extH := ext.mapHomologicalComplex (.up ℤ)
  let evX := coefficientEvaluation (J := Scheme.ProEt.topology X) (O := O) (ell := ell) n
  let evXH := evX.mapHomologicalComplex (.up ℤ)
  let evZ := coefficientEvaluation (J := Scheme.ProEt.topology c.Z) (O := O) (ell := ell) n
  let evZH := evZ.mapHomologicalComplex (.up ℤ)
  let PXe := PX.evaluation n
  let PZe := PZ.evaluation n
  let evFX := PX.evaluationFactors n
  let evFZ := PZ.evaluationFactors n
  let OD := P.val.openDerived
  let inv := OD.system.inverse
  let invF := OD.system.inverseFactors
  let invL := (OD.level n).inverse
  let invLF := (OD.level n).inverseFactors
  let iEv := OD.inverseEvaluation n
  let dO := P.val.derivedOpen
  let oF := P.val.openFactors
  let ηS := P.val.derivedOpenAdjunction.unit
  let lDO := P.val.levelDerivedOpen n
  let lOF := P.val.levelOpenFactors n
  let ηL := (P.val.levelDerivedOpenAdjunction n).unit
  let oDE := P.val.openDerivedEvaluation n
  let adjH := P.val.openAdjunction.mapHomologicalComplex (.up ℤ)
  let ladjH := (P.val.levelOpenAdjunction n).mapHomologicalComplex (.up ℤ)
  let invEvH := NatIso.mapHomologicalComplex (P.val.openImage.inverseEvaluation n) (.up ℤ)
  let openEvH := NatIso.mapHomologicalComplex (P.val.openEvaluation n) (.up ℤ)
  let liftH := (P.val.openImage.lift n).modules.mapHomologicalComplex (.up ℤ)
  let V := evXH.obj K
  -- the ordinary unit equation, on complexes
  have hE : evXH.map (adjH.unit.app K) ≫ invEvH.hom.app (extH.obj K) =
      ladjH.unit.app V ≫ liftH.map (openEvH.inv.app K) := by
    have e5 := unit_mateEquiv P.val.openAdjunction (P.val.levelOpenAdjunction n)
      (.mk _ _ _ _ (P.val.openEvaluation n).inv)
    rw [← hopenT n] at e5
    refine HomologicalComplex.Hom.ext (funext fun i ↦ ?_)
    simp only [HomologicalComplex.comp_f]
    exact e5 (K.X i)
  have e1 : ηS.app (DerivedCategory.Q.obj K) ≫ inv.map (oF.hom.app K) =
      DerivedCategory.Q.map (adjH.unit.app K) ≫ invF.inv.app (extH.obj K) := by
    have := hdT K _ (𝟙 _)
    simpa [Adjunction.homEquiv_unit] using this
  have e3 : ηL.app (DerivedCategory.Q.obj V) ≫ invL.map (lOF.hom.app V) =
      DerivedCategory.Q.map (ladjH.unit.app V) ≫
        invLF.inv.app (((P.val.levelOpen n).mapHomologicalComplex (.up ℤ)).obj V) := by
    have := hldT n V _ (𝟙 _)
    simpa [Adjunction.homEquiv_unit] using this
  have hL : evFX.inv.app K ≫ PXe.map (ηS.app (DerivedCategory.Q.obj K)) ≫
      iEv.hom.app (dO.obj (DerivedCategory.Q.obj K)) ≫ invL.map (PZe.map (oF.hom.app K)) ≫
      invL.map (evFZ.hom.app (extH.obj K)) ≫ invLF.hom.app (evZH.obj (extH.obj K)) =
      DerivedCategory.Q.map (evXH.map (adjH.unit.app K)) ≫
        DerivedCategory.Q.map (invEvH.hom.app (extH.obj K)) := by
    have n₁ : iEv.hom.app (dO.obj (DerivedCategory.Q.obj K)) ≫ invL.map (PZe.map (oF.hom.app K)) =
        PXe.map (inv.map (oF.hom.app K)) ≫ iEv.hom.app (DerivedCategory.Q.obj (extH.obj K)) :=
      (iEv.hom.naturality _).symm
    have n₂ : PXe.map (ηS.app (DerivedCategory.Q.obj K)) ≫ PXe.map (inv.map (oF.hom.app K)) =
        PXe.map (DerivedCategory.Q.map (adjH.unit.app K)) ≫
          PXe.map (invF.inv.app (extH.obj K)) := by
      simpa only [Functor.map_comp] using congrArg PXe.map e1
    have n₃ := OD.inverseEvaluation_rep n (extH.obj K)
    have n₄ : PXe.map (invF.inv.app (extH.obj K)) ≫ PXe.map (invF.hom.app (extH.obj K)) = 𝟙 _ := by
      exact (PXe.map_comp _ _).symm.trans
        ((congrArg PXe.map (invF.inv_hom_id_app (extH.obj K))).trans (PXe.map_id _))
    have n₅ : evFX.inv.app K ≫ PXe.map (DerivedCategory.Q.map (adjH.unit.app K)) ≫
        evFX.hom.app _ = DerivedCategory.Q.map (evXH.map (adjH.unit.app K)) := by
      have := evFX.hom.naturality (adjH.unit.app K)
      dsimp only [Functor.comp_map] at this
      rw [this]
      exact Iso.inv_hom_id_app_assoc _ _ _
    exact unitLeft_chase n₁ n₂ n₃ n₄ n₅
  have hR : evFX.inv.app K ≫ ηL.app (PXe.obj (DerivedCategory.Q.obj K)) ≫
      invL.map (oDE.inv.app (DerivedCategory.Q.obj K)) ≫ invL.map (PZe.map (oF.hom.app K)) ≫
      invL.map (evFZ.hom.app (extH.obj K)) ≫ invLF.hom.app (evZH.obj (extH.obj K)) =
      DerivedCategory.Q.map (ladjH.unit.app V) ≫
        DerivedCategory.Q.map (liftH.map (openEvH.inv.app K)) := by
    have r₁ : evFX.inv.app K ≫ ηL.app (PXe.obj (DerivedCategory.Q.obj K)) =
        ηL.app (DerivedCategory.Q.obj V) ≫ invL.map (lDO.map (evFX.inv.app K)) :=
      ηL.naturality _
    have hlev : lDO.map (evFX.inv.app K) ≫ oDE.inv.app (DerivedCategory.Q.obj K) ≫
        PZe.map (oF.hom.app K) ≫ evFZ.hom.app (extH.obj K) =
        lOF.hom.app V ≫ DerivedCategory.Q.map (openEvH.inv.app K) := by
      rw [← cancel_mono (DerivedCategory.Q.map (openEvH.hom.app K))]
      have e4 := hrep n K
      simp only [Category.assoc]
      rw [← e4, Iso.inv_hom_id_app_assoc, ← lDO.map_comp_assoc, Iso.inv_hom_id_app,
        CategoryTheory.Functor.map_id, Category.id_comp, ← Functor.map_comp, Iso.inv_hom_id_app]
      change lOF.hom.app V = lOF.hom.app V ≫ DerivedCategory.Q.map (𝟙 _)
      rw [CategoryTheory.Functor.map_id]
      exact (Category.comp_id (lOF.hom.app V)).symm
    have r₂ := congrArg invL.map hlev
    simp only [Functor.map_comp] at r₂
    have r₄ : invLF.inv.app (((P.val.levelOpen n).mapHomologicalComplex (.up ℤ)).obj V) ≫
        invL.map (DerivedCategory.Q.map (openEvH.inv.app K)) ≫
        invLF.hom.app (evZH.obj (extH.obj K)) =
        DerivedCategory.Q.map (liftH.map (openEvH.inv.app K)) := by
      have := invLF.hom.naturality (openEvH.inv.app K)
      dsimp only [Functor.comp_map] at this
      exact (Iso.inv_comp_eq (invLF.app _)).2 this
    exact unitRight_chase r₁ r₂ e3 r₄
  have hE' := congrArg DerivedCategory.Q.map hE
  simp only [Functor.map_comp] at hE'
  apply (cancel_epi (evFX.inv.app K)).1
  apply (cancel_mono (invL.map (PZe.map (oF.hom.app K)) ≫ invL.map (evFZ.hom.app (extH.obj K)) ≫
    invLF.hom.app (evZH.obj (extH.obj K)))).1
  simp only [Category.assoc]
  exact hL.trans (hE'.trans hR.symm)


/-- The chase extending `openDerivedEvaluation_unit_Q` along an isomorphism. -/
private theorem unitIso_chase {C : Type*} [Category C]
    {o₀ o₁ o₂ o₃ q₁ q₂ q₃ q₄ : C}
    {x : o₀ ⟶ o₁} {s₁ : o₁ ⟶ o₂} {i₁ : o₂ ⟶ o₃} {s₀ : o₀ ⟶ q₁} {y : q₁ ⟶ o₂} {i₀ : q₁ ⟶ q₂}
    {z : q₂ ⟶ o₃} {l₀ : o₀ ⟶ q₃} {o₀' : q₃ ⟶ q₂} {w : q₃ ⟶ q₄} {o₁' : q₄ ⟶ o₃} {l₁ : o₁ ⟶ q₄}
    (a₁ : x ≫ s₁ = s₀ ≫ y) (a₂ : y ≫ i₁ = i₀ ≫ z) (h : s₀ ≫ i₀ = l₀ ≫ o₀')
    (b₂ : w ≫ o₁' = o₀' ≫ z) (b₁ : x ≫ l₁ = l₀ ≫ w) :
    x ≫ s₁ ≫ i₁ = x ≫ l₁ ≫ o₁' := by
  rw [reassoc_of% a₁, a₂, reassoc_of% h, ← b₂, reassoc_of% b₁]

/-- The derived open evaluation is compatible with the units of the system and level open
adjunctions: evaluating the system unit and the inverse-image evaluation is the level unit
followed by the level inverse image of the inverse derived open evaluation. -/
theorem ExceptionalProCompactSupport.openDerivedEvaluation_unit
    (P : ExceptionalProCompactSupport O ell c PX PY PZ) (n : ℕ)
    (M : DerivedCategory (CoefficientSystem (J := Scheme.ProEt.topology X) O ell)) :
    (PX.evaluation n).map (P.val.derivedOpenAdjunction.unit.app M) ≫
      (P.val.openDerived.inverseEvaluation n).hom.app (P.val.derivedOpen.obj M) =
    (P.val.levelDerivedOpenAdjunction n).unit.app ((PX.evaluation n).obj M) ≫
      (P.val.openDerived.level n).inverse.map ((P.val.openDerivedEvaluation n).inv.app M) := by
  let e := DerivedCategory.Q.objObjPreimageIso M
  let PXe := PX.evaluation n
  let invL := (P.val.openDerived.level n).inverse
  have h := openDerivedEvaluation_unit_Q P n (DerivedCategory.Q.objPreimage M)
  have a₁ : PXe.map e.hom ≫ PXe.map (P.val.derivedOpenAdjunction.unit.app M) =
      PXe.map (P.val.derivedOpenAdjunction.unit.app _) ≫
        PXe.map (P.val.openDerived.system.inverse.map (P.val.derivedOpen.map e.hom)) := by
    simpa only [Functor.map_comp, Functor.id_map, Functor.comp_map] using
      congrArg PXe.map (P.val.derivedOpenAdjunction.unit.naturality e.hom)
  have a₂ := (P.val.openDerived.inverseEvaluation n).hom.naturality (P.val.derivedOpen.map e.hom)
  dsimp only [Functor.comp_map] at a₂
  have b₁ := (P.val.levelDerivedOpenAdjunction n).unit.naturality (PXe.map e.hom)
  dsimp only [Functor.comp_map, Functor.id_map] at b₁
  have b₂ : invL.map ((P.val.levelDerivedOpen n).map (PXe.map e.hom)) ≫
      invL.map ((P.val.openDerivedEvaluation n).inv.app M) =
      invL.map ((P.val.openDerivedEvaluation n).inv.app _) ≫
        invL.map ((PZ.evaluation n).map (P.val.derivedOpen.map e.hom)) := by
    simpa only [Functor.map_comp, Functor.comp_map] using
      congrArg invL.map ((P.val.openDerivedEvaluation n).inv.naturality e.hom)
  rw [← cancel_epi (PXe.map e.hom)]
  exact unitIso_chase a₁ a₂ h b₂ b₁

end AlgebraicGeometry
