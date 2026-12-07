/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.LowerShriekComparison

/-!
# Sections of the comparisons of étale and pro-étale direct images

For an open immersion `j : U ⟶ X`, the iterated mate of the extension-by-zero comparison
`ProEtale.openImmersionLowerShriekComparisonUpperStarIso` along the adjunctions
`j^* ⊣ j_*`, `ν^* ⊣ ν_*` and `j_! ⊣ j^*` is the identity on sections
(`OpenSquare.openImmersion_iteratedMate_app`), and so is the commutation
`ProEtale.lowerStarCompComparisonLowerStarIso` of `ν_*` with direct images
(`OpenSquare.lowerStarCompComparisonLowerStarIso_hom_app_hom_app`).
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u' u
open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.ProEtale

namespace WeilConjectures.ExceptionalIntegralReconstruction.OpenSquare

/-- A component of the mate of a square. -/
theorem mateEquiv_app' {A B C D : Type*} [Category A] [Category B] [Category C] [Category D]
    {G : A ⥤ C} {H : B ⥤ D} {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C}
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (α : TwoSquare G L₁ L₂ H) (d : B) :
    (mateEquiv adj₁ adj₂ α).app d = adj₂.unit.app (G.obj (R₁.obj d)) ≫
      R₂.map (α.app (R₁.obj d)) ≫ R₂.map (H.map (adj₁.counit.app d)) := by
  simp [mateEquiv]

section

variable (A : Type u') [Category.{u + 1} A] {U X : Scheme.{u}} (j : U ⟶ X)

/-- `ν_*` acts on morphisms by restriction along the inclusion of the étale site. -/
theorem comparisonLowerStar_map_hom_app' {G G' : Sheaf (Scheme.ProEt.topology X) A}
    (φ : G ⟶ G') (V : X.Etaleᵒᵖ) :
    ((comparisonLowerStar A X).map φ).hom.app V = φ.hom.app ((Scheme.toProEt X).op.obj V) :=
  rfl

/-- The restriction maps of `ν_* G` are those of `G`. -/
theorem comparisonLowerStar_obj_map' (G : Sheaf (Scheme.ProEt.topology X) A)
    {V V' : X.Etaleᵒᵖ} (f : V ⟶ V') :
    ((comparisonLowerStar A X).obj G).obj.map f = G.obj.map ((Scheme.toProEt X).op.map f) :=
  rfl

/-- The étale direct image acts on morphisms by restriction along base change. -/
theorem etale_lowerStar_map_hom_app' {G G' : Sheaf U.smallEtaleTopology A} (φ : G ⟶ G')
    (V : X.Etaleᵒᵖ) :
    ((Etale.lowerStar A j).map φ).hom.app V =
      φ.hom.app ((MorphismProperty.Over.pullback _ ⊤ j).op.obj V) :=
  rfl

/-- The restriction maps of a pro-étale direct image are restrictions along base change. -/
theorem proEtale_lowerStar_obj_map' (G : Sheaf (Scheme.ProEt.topology U) A)
    {V V' : X.ProEtᵒᵖ} (f : V ⟶ V') :
    ((ProEtale.lowerStar A j).obj G).obj.map f =
      G.obj.map ((MorphismProperty.Over.pullback _ ⊤ j).op.map f) :=
  rfl

/-- The commutation of `ν_*` with the direct images is the identity on sections. -/
theorem lowerStarCompComparisonLowerStarIso_hom_app_hom_app
    (F : Sheaf (Scheme.ProEt.topology U) A) (V : X.Etaleᵒᵖ) :
    ((lowerStarCompComparisonLowerStarIso j A).hom.app F).hom.app V = 𝟙 _ := by
  simp only [lowerStarCompComparisonLowerStarIso, toProEtCompOverPullbackIso]
  simp only [Functor.comp_obj, Iso.trans_hom, Functor.sheafPushforwardContinuousIso_hom,
    Iso.symm_hom, NatTrans.comp_app, ObjectProperty.FullSubcategory.comp_hom,
    Functor.sheafPushforwardContinuousNatTrans_app_hom,
    Functor.sheafPushforwardContinuousComp_hom_app_hom_app, Functor.whiskerRight_app,
    Functor.op_obj, NatTrans.op_app, NatIso.ofComponents_inv_app, Iso.refl_inv,
    Functor.sheafPushforwardContinuousComp_inv_app_hom_app]
  erw [CategoryTheory.op_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp]
  rfl

variable [IsOpenImmersion j]

/-- The unit of the étale adjunction `j^* ⊣ j_*` on sections. -/
theorem etale_restriction_unit_app (G : Sheaf X.smallEtaleTopology A) (V : X.Etaleᵒᵖ) :
    ((Etale.openImmersionRestrictionLowerStarAdjunction A j).unit.app G).hom.app V =
      G.obj.map ((MorphismProperty.Over.mapPullbackAdj @Etale ⊤ j inferInstance
        _root_.trivial).counit.app V.unop).op :=
  Adjunction.sheafPushforwardContinuous_unit_app_hom_app _ _ _ _ _

/-- The counit of the pro-étale adjunction `j^* ⊣ j_*` on sections. -/
theorem proEtale_restriction_counit_app (F : Sheaf (Scheme.ProEt.topology U) A)
    (W : U.ProEtᵒᵖ) :
    ((ProEtale.openImmersionRestrictionLowerStarAdjunction A j).counit.app F).hom.app W =
      F.obj.map ((MorphismProperty.Over.mapPullbackAdj @WeaklyEtale ⊤ j inferInstance
        _root_.trivial).unit.app W.unop).op :=
  Adjunction.sheafPushforwardContinuous_counit_app_hom_app _ _ _ _ _

variable [Abelian A] [IsGrothendieckAbelian.{u + 1} A]

/-- The iterated mate of the extension-by-zero comparison along `j^* ⊣ j_*`, `ν^* ⊣ ν_*` and
`j_! ⊣ j^*` is the identity on sections. -/
theorem openImmersion_iteratedMate_app (F : Sheaf (Scheme.ProEt.topology U) A)
    (V : X.Etaleᵒᵖ) :
    ((mateEquiv (ProEtale.openImmersionRestrictionLowerStarAdjunction A j)
      (Etale.openImmersionRestrictionLowerStarAdjunction A j)
      (mateEquiv (comparisonAdjunction A X) (comparisonAdjunction A U)
        (mateEquiv (Etale.openImmersionLowerShriekAdjunction A j)
          (ProEtale.openImmersionLowerShriekAdjunction A j)
          (.mk _ _ _ _ (openImmersionLowerShriekComparisonUpperStarIso A j).inv)))).app
        F).hom.app V = 𝟙 _ := by
  rw [iterated_mateEquiv_conjugateEquiv (Etale.openImmersionLowerShriekAdjunction A j)
    (ProEtale.openImmersionLowerShriekAdjunction A j) (comparisonAdjunction A U)
    (comparisonAdjunction A X)]
  have h : conjugateEquiv ((Etale.openImmersionLowerShriekAdjunction A j).comp
      (comparisonAdjunction A X)) ((comparisonAdjunction A U).comp
        (ProEtale.openImmersionLowerShriekAdjunction A j))
      (openImmersionLowerShriekComparisonUpperStarIso A j).inv = 𝟙 _ :=
    (conjugateEquiv _ _).apply_symm_apply (𝟙 _)
  rw [h, mateEquiv_app']
  simp only [Functor.comp_obj, Functor.id_obj, NatTrans.id_app, CategoryTheory.Functor.map_id,
    Category.id_comp, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app]
  rw [etale_lowerStar_map_hom_app', comparisonLowerStar_map_hom_app',
    proEtale_restriction_counit_app, etale_restriction_unit_app, comparisonLowerStar_obj_map',
    proEtale_lowerStar_obj_map', ← Functor.map_comp]
  erw [← F.obj.map_id]
  congr 1
  apply Quiver.Hom.unop_inj
  simp only [unop_comp, Quiver.Hom.unop_op, Functor.op_map]
  ext
  apply CategoryTheory.Limits.pullback.hom_ext <;>
    simp only [Functor.op_obj, Functor.id_obj, op_unop, Functor.const_obj_obj, Functor.comp_obj,
      MorphismProperty.Over.mapPullbackAdj_unit_app,
      MorphismProperty.Over.mapPullbackAdj_counit_app, MorphismProperty.Comma.comp_hom,
      MorphismProperty.Over.homMk_hom, Comma.comp_left, Over.homMk_left,
      MorphismProperty.Over.pullback_map_left, Scheme.toProEt_map_hom, Category.assoc,
      Limits.limit.lift_π, Limits.PullbackCone.mk_pt, Limits.PullbackCone.mk_π_app, unop_id,
      MorphismProperty.Comma.id_hom, Comma.id_left]
  · erw [Limits.pullback.lift_fst_assoc, Category.id_comp]
  · erw [Limits.pullback.lift_snd, Category.id_comp]
    rfl

end

end WeilConjectures.ExceptionalIntegralReconstruction.OpenSquare
