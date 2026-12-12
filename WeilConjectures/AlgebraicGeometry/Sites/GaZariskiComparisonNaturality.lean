/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.Sites.GaZariskiComparisonDefs
public import WeilConjectures.AlgebraicGeometry.Cohomology.UnitCohomologyFunctor
public import WeilConjectures.SixFunctors.Etale.UpperLowerStar.TopologicalInvariance

/-!
# Naturality of the comparison `Hᵠ(T_Zar, 𝒪) ⟶ Hᵠ(T_ét, 𝔾ₐ)`

Let `t : T' ⟶ T` be a morphism of schemes. We compare the two exact functors
`t^* ∘ Φ_T` and `Φ_{T'} ∘ t⁻¹` from abelian Zariski sheaves on `T` to abelian étale sheaves on
`T'`, where `Φ_T = ε⁻¹ ∘ L` is `AlgebraicGeometry.Scheme.gaComparisonFunctor`, by a natural
transformation `AlgebraicGeometry.Scheme.gaComparisonPullbackNatTrans`. It is the transpose, under
the adjunction `ε⁻¹ ∘ t^* ⊣ t_* ∘ ε_*`, of the composite
`L F ⟶ L (t_* t⁻¹ F) = t_* L (t⁻¹ F) ⟶ t_* ε_* ε⁻¹ L (t⁻¹ F) ⟶ ε_* t_* ε⁻¹ L (t⁻¹ F)`, the last
map being restriction along the open immersions `U ×_T T' ⟶ t⁻¹ U`.

It is compatible with the comparisons of constant sheaves and with the coefficient maps
`Φ(𝒪) ⟶ 𝔾ₐ`, whence the naturality of the comparison on cohomology.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite TopologicalSpace Sheaf Abelian

namespace AlgebraicGeometry.Scheme

variable {T T' : Scheme.{u}} (t : T' ⟶ T)

/-- The continuous map of lifted spaces `T'.zariskiSpace ⟶ T.zariskiSpace` induced by `t`. -/
noncomputable def Hom.zariskiSpaceMap : T'.zariskiSpace ⟶ T.zariskiSpace :=
  TopCat.ofHom ⟨fun x ↦ ULift.up (t.base x.down),
    continuous_uliftUp.comp (t.base.hom.continuous.comp continuous_uliftDown)⟩

lemma zariskiSpaceOpens_map_zariskiSpaceMap (V : TopologicalSpace.Opens T.zariskiSpace) :
    zariskiSpaceOpens ((Opens.map t.zariskiSpaceMap).obj V) = t ⁻¹ᵁ zariskiSpaceOpens V :=
  rfl

/-- The open immersions `U ×_T T' ⟶ t⁻¹ U` of étale `T'`-schemes, natural in the open `U` of
`T`. -/
noncomputable def opensToEtalePullbackNatTrans :
    opensToEtale T ⋙ MorphismProperty.Over.pullback @Etale ⊤ t ⟶
      Opens.map t.zariskiSpaceMap ⋙ opensToEtale T' where
  app V := opensEtaleLift (U := zariskiSpaceOpens ((Opens.map t.zariskiSpaceMap).obj V)) (by
    intro a
    have h := congrArg (fun f : _ ⟶ T ↦ f a)
      (pullback.condition (f := (zariskiSpaceOpens V).ι) (g := t))
    simp only [Scheme.Hom.comp_apply] at h
    change t (pullback.snd (zariskiSpaceOpens V).ι t a) ∈ zariskiSpaceOpens V
    exact h ▸ (pullback.fst (zariskiSpaceOpens V).ι t a).property)
  naturality _ _ _ := opensEtale_hom_ext _ _

instance : (Opens.map t.zariskiSpaceMap).IsContinuous (Opens.grothendieckTopology T.zariskiSpace)
    (Opens.grothendieckTopology T'.zariskiSpace) :=
  instIsContinuousOpensCarrierMapGrothendieckTopology _

/-- The direct image along `T'.zariskiSpace ⟶ T.zariskiSpace` of abelian sheaves. -/
noncomputable abbrev zariskiSpacePushforward :
    Sheaf (Opens.grothendieckTopology T'.zariskiSpace) AddCommGrpCat.{u + 1} ⥤
      Sheaf (Opens.grothendieckTopology T.zariskiSpace) AddCommGrpCat.{u + 1} :=
  (Opens.map t.zariskiSpaceMap).sheafPushforwardContinuous _ _ _

/-- Restriction along the open immersions `U ×_T T' ⟶ t⁻¹ U`: the natural map
`t_* ε_* G ⟶ ε_* t_* G` for abelian étale sheaves `G` on `T'`. -/
noncomputable def etaleToZariskiLowerStarNatTrans :
    etaleToZariski T' ⋙ zariskiSpacePushforward t ⟶
      Etale.lowerStar AddCommGrpCat.{u + 1} t ⋙ etaleToZariski T where
  app G := ⟨Functor.whiskerRight (NatTrans.op (opensToEtalePullbackNatTrans t)) G.obj⟩
  naturality G G' f := by
    ext V : 3
    exact (f.hom.naturality _).symm

/-- The natural map `L (t_* G) = t_* L G ⟶ t_* ε_* ε⁻¹ L G ⟶ ε_* t_* ε⁻¹ L G` for abelian
Zariski sheaves `G` on `T'`. -/
noncomputable def zariskiULiftPushforwardToEtale :
    TopCat.Sheaf.pushforward AddCommGrpCat.{u} t.base ⋙ zariskiULift T ⟶
      zariskiULift T' ⋙ zariskiToEtale T' ⋙ Etale.lowerStar AddCommGrpCat.{u + 1} t ⋙
        etaleToZariski T :=
  Functor.whiskerLeft (zariskiULift T') (Functor.whiskerRight (zariskiToEtaleAdjunction T').unit
    (zariskiSpacePushforward t)) ≫
  Functor.whiskerLeft (zariskiULift T' ⋙ zariskiToEtale T') (etaleToZariskiLowerStarNatTrans t)

/-- The natural map `L F ⟶ L (t_* t⁻¹ F) ⟶ ε_* t_* ε⁻¹ L (t⁻¹ F)`, adjoint to the comparison
`gaComparisonPullbackNatTrans`. -/
noncomputable def gaComparisonPullbackNatTransAdj :
    zariskiULift T ⟶ Modules.invImage t ⋙ zariskiULift T' ⋙ zariskiToEtale T' ⋙
      Etale.lowerStar AddCommGrpCat.{u + 1} t ⋙ etaleToZariski T :=
  Functor.whiskerRight (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} t.base).unit
    (zariskiULift T) ≫ Functor.whiskerLeft (Modules.invImage t) (zariskiULiftPushforwardToEtale t)

/-- The adjunction `ε⁻¹ ∘ t^* ⊣ t_* ∘ ε_*`. -/
noncomputable abbrev zariskiToEtaleUpperStarAdjunction :
    zariskiToEtale T ⋙ Etale.upperStar AddCommGrpCat.{u + 1} t ⊣
      Etale.lowerStar AddCommGrpCat.{u + 1} t ⋙ etaleToZariski T :=
  (zariskiToEtaleAdjunction T).comp (Etale.upperStarLowerStarAdjunction AddCommGrpCat.{u + 1} t)

/-- The comparison `t^* Φ_T(F) ⟶ Φ_{T'}(t⁻¹ F)` of the functors `Φ = ε⁻¹ ∘ L`. -/
noncomputable def gaComparisonPullbackNatTrans :
    gaComparisonFunctor T ⋙ Etale.upperStar AddCommGrpCat.{u + 1} t ⟶
      Modules.invImage t ⋙ gaComparisonFunctor T' :=
  Functor.whiskerRight (gaComparisonPullbackNatTransAdj t)
      (zariskiToEtale T ⋙ Etale.upperStar AddCommGrpCat.{u + 1} t) ≫
    Functor.whiskerLeft (Modules.invImage t ⋙ zariskiULift T' ⋙ zariskiToEtale T')
      (zariskiToEtaleUpperStarAdjunction t).counit

/-- The comparison `t^* Φ_T ⟶ Φ_{T'} t⁻¹` is the transpose of `gaComparisonPullbackNatTransAdj`. -/
lemma gaComparisonPullbackNatTrans_app
    (F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}) :
    (gaComparisonPullbackNatTrans t).app F =
      ((zariskiToEtaleUpperStarAdjunction t).homEquiv _ _).symm
        ((gaComparisonPullbackNatTransAdj t).app F) := by
  rw [Adjunction.homEquiv_counit]
  rfl

/-- Composing the adjoint comparison with a morphism `Φ_{T'}(c) ≫ h` out of `Φ_{T'}(t⁻¹ F)`. -/
lemma gaComparisonPullbackNatTransAdj_app_comp
    (F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u})
    {G : Sheaf (Opens.grothendieckTopology T') AddCommGrpCat.{u}}
    (c : (Modules.invImage t).obj F ⟶ G)
    {H : Sheaf T'.smallEtaleTopology AddCommGrpCat.{u + 1}}
    (h : (zariskiToEtale T').obj ((zariskiULift T').obj G) ⟶ H) :
    (gaComparisonPullbackNatTransAdj t).app F ≫
        (Etale.lowerStar AddCommGrpCat.{u + 1} t ⋙ etaleToZariski T).map
          ((zariskiToEtale T').map ((zariskiULift T').map c) ≫ h) =
      (zariskiULift T).map
          ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} t.base).homEquiv _ _ c) ≫
        (zariskiSpacePushforward t).map
          ((zariskiToEtaleAdjunction T').homEquiv _ _ h) ≫
        (etaleToZariskiLowerStarNatTrans t).app H := by
  have e₁ : (gaComparisonPullbackNatTransAdj t).app F =
      (zariskiULift T).map
          ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} t.base).unit.app F) ≫
        (zariskiSpacePushforward t).map
          ((zariskiToEtaleAdjunction T').unit.app
            ((zariskiULift T').obj ((Modules.invImage t).obj F))) ≫
        (etaleToZariskiLowerStarNatTrans t).app _ := rfl
  have e₂ := (etaleToZariskiLowerStarNatTrans t).naturality
    ((zariskiToEtale T').map ((zariskiULift T').map c) ≫ h)
  have e₃ : (zariskiSpacePushforward t).map
        ((zariskiToEtaleAdjunction T').unit.app
          ((zariskiULift T').obj ((Modules.invImage t).obj F))) ≫
      (zariskiSpacePushforward t).map
        ((etaleToZariski T').map ((zariskiToEtale T').map ((zariskiULift T').map c) ≫ h)) =
      (zariskiSpacePushforward t).map
        ((zariskiULift T').map c) ≫
      (zariskiSpacePushforward t).map
        ((zariskiToEtaleAdjunction T').homEquiv _ _ h) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    rw [Functor.map_comp, ← Category.assoc]
    erw [Adjunction.unit_naturality]
    rw [Category.assoc, Adjunction.homEquiv_unit]
  have e₄ : (zariskiULift T).map
        ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} t.base).unit.app F) ≫
      (zariskiSpacePushforward t).map
        ((zariskiULift T').map c) = (zariskiULift T).map
          ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} t.base).homEquiv
            _ _ c) := by
    rw [Adjunction.homEquiv_unit, Functor.map_comp]
    rfl
  rw [e₁, Category.assoc, Category.assoc, ← e₂, Functor.comp_map, reassoc_of% e₃,
    reassoc_of% e₄]

/-- Restricting a function on `U` to the open subscheme `U` and pulling back along `p` is the
pullback along `p ≫ U.ι`. -/
lemma _root_.AlgebraicGeometry.Scheme.Opens.topIso_inv_comp_appTop {X W : Scheme.{u}}
    (U : X.Opens) (p : W ⟶ U.toScheme) (e : ⊤ ≤ (p ≫ U.ι) ⁻¹ᵁ U) :
    U.topIso.inv ≫ p.appTop = (p ≫ U.ι).appLE U ⊤ e := by
  have h₁ : U.topIso.inv = U.ι.appLE U ⊤ (by simp) := by
    rw [Scheme.Opens.topIso_inv, Scheme.Opens.ι_appLE]
    rfl
  rw [h₁, Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
  rfl

/-- The coefficient maps are compatible with the pullback of the comparison: on sections over
`U`, both sides pull back a function on `U` to `U ×_T T'`. -/
lemma unitAbSheafULiftIso_hom_comp_gaSheafToLowerStarGaSheaf :
    (unitAbSheafULiftIso T).hom ≫ (etaleToZariski T).map (gaSheafToLowerStarGaSheaf t) =
      (zariskiULift T).map ((SheafOfModules.toSheaf T.ringCatSheaf).map
          (SheafOfModules.unitToPushforwardObjUnit t.toRingCatSheafHom)) ≫
        (zariskiSpacePushforward t).map (unitAbSheafULiftIso T').hom ≫
          (etaleToZariskiLowerStarNatTrans t).app T'.gaSheaf := by
  ext V x
  apply ULift.ext
  change (pullback.fst (zariskiSpaceOpens V.unop).ι t).appTop
      ((zariskiSpaceOpens V.unop).topIso.inv (ULift.down (α := Γ(T, zariskiSpaceOpens V.unop)) x)) =
    ((opensToEtalePullbackNatTrans t).app V.unop).left.appTop
      ((t ⁻¹ᵁ zariskiSpaceOpens V.unop).topIso.inv
        (t.app (zariskiSpaceOpens V.unop) (ULift.down (α := Γ(T, zariskiSpaceOpens V.unop)) x)))
  have key : (zariskiSpaceOpens V.unop).topIso.inv ≫
      (pullback.fst (zariskiSpaceOpens V.unop).ι t).appTop =
      t.app (zariskiSpaceOpens V.unop) ≫ (t ⁻¹ᵁ zariskiSpaceOpens V.unop).topIso.inv ≫
        ((opensToEtalePullbackNatTrans t).app V.unop).left.appTop := by
    rw [Scheme.Opens.topIso_inv_comp_appTop _ _ (by simp),
      Scheme.Opens.topIso_inv_comp_appTop _ _ (by simp), ← Scheme.Hom.comp_appLE]
    have hm : pullback.fst (zariskiSpaceOpens V.unop).ι t ≫ (zariskiSpaceOpens V.unop).ι =
        (((opensToEtalePullbackNatTrans t).app V.unop).left ≫
          (t ⁻¹ᵁ zariskiSpaceOpens V.unop).ι) ≫ t := by
      rw [pullback.condition]
      congr 1
      exact (IsOpenImmersion.lift_fac _ _ _).symm
    have hc (g₁ g₂ : pullback (zariskiSpaceOpens V.unop).ι t ⟶ T) (h : g₁ = g₂) (e₁ e₂) :
        g₁.appLE (zariskiSpaceOpens V.unop) ⊤ e₁ = g₂.appLE (zariskiSpaceOpens V.unop) ⊤ e₂ := by
      subst h
      rfl
    exact hc _ _ hm _ _
  exact ConcreteCategory.congr_hom key _

/-- **The comparison of coefficient maps along a morphism of schemes.** -/
lemma upperStar_map_gaComparisonCoeff_comp :
    (Etale.upperStar AddCommGrpCat.{u + 1} t).map (gaComparisonCoeff T) ≫
        upperStarGaSheafToGaSheaf t =
      (gaComparisonPullbackNatTrans t).app (unitAbSheaf T) ≫
        (gaComparisonFunctor T').map
          (Modules.coeff t (SheafOfModules.unitToPushforwardObjUnit t.toRingCatSheafHom)) ≫
          gaComparisonCoeff T' := by
  have hL : (zariskiToEtaleUpperStarAdjunction t).homEquiv _ _
      ((Etale.upperStar AddCommGrpCat.{u + 1} t).map (gaComparisonCoeff T) ≫
        upperStarGaSheafToGaSheaf t) =
      (unitAbSheafULiftIso T).hom ≫ (etaleToZariski T).map (gaSheafToLowerStarGaSheaf t) := by
    rw [Adjunction.comp_homEquiv]
    have h₁ := (Etale.upperStarLowerStarAdjunction AddCommGrpCat.{u + 1} t).homEquiv_naturality_left
      (gaComparisonCoeff T) (upperStarGaSheafToGaSheaf t)
    erw [Equiv.trans_apply, h₁]
    rw [upperStarGaSheafToGaSheaf, Equiv.apply_symm_apply, Adjunction.homEquiv_naturality_right,
      gaComparisonCoeff, Equiv.apply_symm_apply]
  apply ((zariskiToEtaleUpperStarAdjunction t).homEquiv _ _).injective
  rw [hL, gaComparisonPullbackNatTrans_app, Adjunction.homEquiv_naturality_right]
  erw [Equiv.apply_symm_apply]
  erw [gaComparisonPullbackNatTransAdj_app_comp t (unitAbSheaf T)
    (Modules.coeff t (SheafOfModules.unitToPushforwardObjUnit t.toRingCatSheafHom))
    (gaComparisonCoeff T')]
  rw [    Modules.coeff, Equiv.apply_symm_apply, gaComparisonCoeff, Equiv.apply_symm_apply]
  exact unitAbSheafULiftIso_hom_comp_gaSheafToLowerStarGaSheaf t

/-- Evaluating the transpose of `g : X ⟶ ε_* t_* Y` on the image of a global section under the
units of the adjunctions. -/
lemma zariskiToEtaleUpperStarAdjunction_homEquiv_symm_app
    (X : Sheaf (Opens.grothendieckTopology T.zariskiSpace) AddCommGrpCat.{u + 1})
    (Y : Sheaf T'.smallEtaleTopology AddCommGrpCat.{u + 1})
    (g : X ⟶ (Etale.lowerStar AddCommGrpCat.{u + 1} t ⋙ etaleToZariski T).obj Y)
    (y : X.obj.obj (op ⊤)) :
    (((zariskiToEtaleUpperStarAdjunction t).homEquiv _ _).symm g).hom.app
        (op ((MorphismProperty.Over.pullback @Etale ⊤ t).obj ((opensToEtale T).obj ⊤)))
      (((Etale.upperStarLowerStarAdjunction AddCommGrpCat.{u + 1} t).unit.app
          ((zariskiToEtale T).obj X)).hom.app (op ((opensToEtale T).obj ⊤))
        (((zariskiToEtaleAdjunction T).unit.app X).hom.app (op ⊤) y)) = g.hom.app (op ⊤) y := by
  have h := (zariskiToEtaleUpperStarAdjunction t).homEquiv_unit X Y
    (((zariskiToEtaleUpperStarAdjunction t).homEquiv _ _).symm g)
  rw [Equiv.apply_symm_apply, Adjunction.comp_unit_app] at h
  have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (fun φ ↦ φ.hom) h) (op ⊤)) y
  rw [h₂]
  rfl

/-- **The comparison `t^* Φ_T ⟶ Φ_{T'} t⁻¹` on global sections.** The global section of
`t^* Φ_T(F)` obtained from a global section `s` of `F` is sent to the global section of
`Φ_{T'}(t⁻¹ F)` obtained from `t⁻¹ s`. -/
lemma gaComparisonPullbackNatTrans_app_sections
    (F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}) (s : F.obj.obj (op ⊤)) :
    ((gaComparisonPullbackNatTrans t).app F).hom.app (op (⊤_ T'.Etale))
      ((Etale.lowerStarCompSheafSectionsTerminalIso AddCommGrpCat.{u + 1} t).hom.app
          ((Etale.upperStar AddCommGrpCat.{u + 1} t).obj ((gaComparisonFunctor T).obj F))
        (((Etale.upperStarLowerStarAdjunction AddCommGrpCat.{u + 1} t).unit.app
            ((gaComparisonFunctor T).obj F)).hom.app (op (⊤_ T.Etale))
          (((gaComparisonFunctor T).obj F).obj.map
              ((isTerminalOpensToEtaleTop T).from (⊤_ T.Etale)).op
            (((zariskiToEtaleAdjunction T).unit.app ((zariskiULift T).obj F)).hom.app (op ⊤)
              (ULift.up s))))) =
      ((gaComparisonFunctor T').obj ((Modules.invImage t).obj F)).obj.map
          ((isTerminalOpensToEtaleTop T').from (⊤_ T'.Etale)).op
        (((zariskiToEtaleAdjunction T').unit.app
            ((zariskiULift T').obj ((Modules.invImage t).obj F))).hom.app (op ⊤)
          (ULift.up (((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} t.base).unit.app
            F).hom.app (op ⊤) s))) := by
  have n₁ := NatTrans.naturality_apply
    ((Etale.upperStarLowerStarAdjunction AddCommGrpCat.{u + 1} t).unit.app
      ((gaComparisonFunctor T).obj F)).hom ((isTerminalOpensToEtaleTop T).from (⊤_ T.Etale)).op
    (((zariskiToEtaleAdjunction T).unit.app ((zariskiULift T).obj F)).hom.app (op ⊤) (ULift.up s))
  erw [n₁]
  have n₂ (H : Sheaf T'.smallEtaleTopology AddCommGrpCat.{u + 1})
      (w : H.obj.obj (op ((MorphismProperty.Over.pullback @Etale ⊤ t).obj
        ((opensToEtale T).obj ⊤)))) :
      (Etale.lowerStarCompSheafSectionsTerminalIso AddCommGrpCat.{u + 1} t).hom.app H
        (((Etale.lowerStar AddCommGrpCat.{u + 1} t).obj H).obj.map
          ((isTerminalOpensToEtaleTop T).from (⊤_ T.Etale)).op w) =
      H.obj.map ((PreservesTerminal.iso t.Etale).inv ≫
        (MorphismProperty.Over.pullback @Etale ⊤ t).map
        ((isTerminalOpensToEtaleTop T).from (⊤_ T.Etale))).op w := by
    rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
    rfl
  erw [n₂, NatTrans.naturality_apply ((gaComparisonPullbackNatTrans t).app F).hom]
  have n₄ := zariskiToEtaleUpperStarAdjunction_homEquiv_symm_app t ((zariskiULift T).obj F) _
    ((gaComparisonPullbackNatTransAdj t).app F) (ULift.up s)
  rw [gaComparisonPullbackNatTrans_app]
  erw [n₄]
  have n₅ : ((gaComparisonPullbackNatTransAdj t).app F).hom.app (op ⊤) (ULift.up s) =
      ((gaComparisonFunctor T').obj ((Modules.invImage t).obj F)).obj.map
        ((opensToEtalePullbackNatTrans t).app ⊤).op
        (((zariskiToEtaleAdjunction T').unit.app
          ((zariskiULift T').obj ((Modules.invImage t).obj F))).hom.app (op ⊤)
          (ULift.up (((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} t.base).unit.app
            F).hom.app (op ⊤) s))) := rfl
  erw [n₅, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
  congr 3
  exact congrArg Quiver.Hom.op ((isTerminalOpensToEtaleTop T').hom_ext _ _)

variable (T) in
/-- The global section of `ℤ ≅ Φ_T(ℤ) ⟶ Φ_T(F)`. -/
lemma constantSection_gaComparisonConstIso_hom_comp
    {F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}} (m : zariskiConstInt T ⟶ F) :
    constantSection (isTerminalOpensToEtaleTop T)
        ((gaComparisonConstIso T).hom ≫ (gaComparisonFunctor T).map m) =
      ((zariskiToEtaleAdjunction T).unit.app ((zariskiULift T).obj F)).hom.app (op ⊤)
        (ULift.up (constantSection isTerminalTop m)) := by
  have e : (gaComparisonConstIso T).hom ≫ (gaComparisonFunctor T).map m =
      (zariskiToEtaleConstIso T).inv.app _ ≫
        (zariskiToEtale T).map ((zariskiULiftConstIso T).hom ≫ (zariskiULift T).map m) := by
    rw [Functor.map_comp]
    rfl
  rw [e]
  erw [constantSection_leftAdjointUniq_inv_app_comp isTerminalTop (isTerminalOpensToEtaleTop T)
    (zariskiToEtaleAdjunction T) (etaleToZariskiSectionsTopIso T)]
  erw [constantSection_zariskiULiftConstIso_hom_comp]
  rfl

/-- The global section of the comparison `ℤ ≅ t⁻¹ ℤ` of constant Zariski sheaves is the pullback
of `1`. -/
lemma constantSection_constIso_inv :
    constantSection isTerminalTop (Modules.constIso t).inv =
      ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} t.base).unit.app
        (zariskiConstInt T)).hom.app (op ⊤)
          (constantSection isTerminalTop (𝟙 (zariskiConstInt T))) := by
  have h := constantSection_leftAdjointUniq_inv_app_comp isTerminalTop isTerminalTop
    (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} t.base)
    ((Opens.map t.base).sheafPushforwardContinuousCompSheafSectionsObjIso _ _ _ (op ⊤))
    (𝟙 (zariskiConstInt T))
  erw [CategoryTheory.Functor.map_id, Category.comp_id] at h
  exact h

/-- **The comparison of constant sheaves along a morphism of schemes.** -/
lemma upperStarConstantSheafIso_inv_comp_gaComparisonConstIso :
    (upperStarConstantSheafIso AddCommGrpCat.{u + 1} t).inv.app (AddCommGrpCat.of (ULift ℤ)) ≫
        (Etale.upperStar AddCommGrpCat.{u + 1} t).map (gaComparisonConstIso T).hom ≫
          (gaComparisonPullbackNatTrans t).app (zariskiConstInt T) =
      (gaComparisonConstIso T').hom ≫
        (gaComparisonFunctor T').map (Modules.constIso t).inv := by
  apply constantSection_injective (terminalIsTerminal : IsTerminal (⊤_ T'.Etale))
  rw [← Category.assoc, constantSection_comp]
  erw [constantSection_leftAdjointUniq_inv_app_comp terminalIsTerminal terminalIsTerminal
    (Etale.upperStarLowerStarAdjunction AddCommGrpCat.{u + 1} t)
    (Etale.lowerStarCompSheafSectionsTerminalIso AddCommGrpCat.{u + 1} t)]
  rw [constantSection_of_isTerminal (isTerminalOpensToEtaleTop T) terminalIsTerminal,
    constantSection_of_isTerminal (isTerminalOpensToEtaleTop T') terminalIsTerminal]
  have h₁ := constantSection_gaComparisonConstIso_hom_comp T (𝟙 (zariskiConstInt T))
  erw [CategoryTheory.Functor.map_id, Category.comp_id] at h₁
  rw [h₁, constantSection_gaComparisonConstIso_hom_comp, constantSection_constIso_inv]
  exact gaComparisonPullbackNatTrans_app_sections t _ _

attribute [local instance] Modules.cohomologyHasSheafify Modules.cohomologyHasExt in
/-- **Naturality of the comparison `Hᵠ(T_Zar, 𝒪) ⟶ Hᵠ(T_ét, 𝔾ₐ)`** along a morphism of schemes
`t : T' ⟶ T`. -/
theorem gaComparison_naturality (q : ℕ) (x : Sheaf.H.{u} (unitAbSheaf T) q) :
    gaComparison T' q (Modules.unitCohomologyPullback t q x) =
      Sheaf.H.map (upperStarGaSheafToGaSheaf t) q
        (Etale.cohomologyMap t T.gaSheaf q (gaComparison T q x)) := by
  have hL : gaComparison T' q (Modules.unitCohomologyPullback t q x) =
      (Ext.mk₀ ((gaComparisonConstIso T').hom ≫
          (gaComparisonFunctor T').map (Modules.constIso t).inv)).comp
        ((x.mapExactFunctor (Modules.invImage t ⋙ gaComparisonFunctor T')).comp
          (Ext.mk₀ ((gaComparisonFunctor T').map
              (Modules.coeff t (SheafOfModules.unitToPushforwardObjUnit t.toRingCatSheafHom)) ≫
            gaComparisonCoeff T')) (add_zero q)) (zero_add q) := by
    rw [Modules.unitCohomologyPullback_apply, gaComparison_apply, Sheaf.H.map_apply,
      Sheaf.H.mapFunctor_apply, Ext.comp_mapExactFunctor]
    simp only [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
      Ext.comp_assoc_of_second_deg_zero, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
      Ext.mk₀_comp_mk₀_assoc, Iso.symm_hom]
    simp only [Ext.comp_mapExactFunctor, Functor.comp_map]
  have hR : Sheaf.H.map (upperStarGaSheafToGaSheaf t) q
        (Etale.cohomologyMap t T.gaSheaf q (gaComparison T q x)) =
      (Ext.mk₀ ((upperStarConstantSheafIso AddCommGrpCat.{u + 1} t).inv.app
          (AddCommGrpCat.of (ULift ℤ)) ≫
          (Etale.upperStar AddCommGrpCat.{u + 1} t).map (gaComparisonConstIso T).hom)).comp
        ((x.mapExactFunctor (gaComparisonFunctor T ⋙ Etale.upperStar AddCommGrpCat.{u + 1} t)).comp
          (Ext.mk₀ ((Etale.upperStar AddCommGrpCat.{u + 1} t).map (gaComparisonCoeff T) ≫
            upperStarGaSheafToGaSheaf t)) (add_zero q)) (zero_add q) := by
    rw [Etale.cohomologyMap_apply, gaComparison_apply, Sheaf.H.map_apply, Ext.comp_mapExactFunctor]
    simp only [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
      Ext.comp_assoc_of_second_deg_zero, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
      Ext.mk₀_comp_mk₀_assoc, Iso.symm_hom, Iso.app_hom]
    simp only [Ext.comp_mapExactFunctor]
  rw [hL, hR, upperStar_map_gaComparisonCoeff_comp,
    ← Ext.mk₀_comp_mk₀ ((gaComparisonPullbackNatTrans t).app (unitAbSheaf T)),
    ← Ext.comp_assoc_of_third_deg_zero
      (x.mapExactFunctor (gaComparisonFunctor T ⋙ Etale.upperStar AddCommGrpCat.{u + 1} t)),
    Ext.mapExactFunctor_comp_mk₀_natTransApp, Ext.comp_assoc_of_third_deg_zero,
    Ext.mk₀_comp_mk₀_assoc, Category.assoc,
    upperStarConstantSheafIso_inv_comp_gaComparisonConstIso]

end AlgebraicGeometry.Scheme
