/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.Sites.EtaleZariskiGaComparison
public import WeilConjectures.AlgebraicGeometry.Cohomology.FlatCohomologyComparison
public import WeilConjectures.SixFunctors.Etale.UpperLowerStar.Defs
public import WeilConjectures.ConstructibleSheaf.Defs

/-!
# Pullback compatibility of the comparison functor `Ψ = L ⋙ ε⁻¹`

For a morphism of schemes `t : T' ⟶ T`, we construct the base change morphism
`τ : Ψ_T ⋙ t^* ⟶ t⁻¹ ⋙ Ψ_{T'}` between the functors from abelian Zariski sheaves on `T` to
abelian étale sheaves on `T'`, where `Ψ_T = L_T ⋙ ε⁻¹` is the universe lift followed by the
inverse image to the étale site. It is the transpose of the composite of the unit of
`t⁻¹ ⊣ t_*` and of the unit of `ε⁻¹ ⊣ ε_*` on `T'`, using that for an open `U ⊆ T` the
étale `T'`-scheme `U ×_T T'` lies over the open subscheme `t⁻¹ U` of `T'`.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry.Scheme

variable {T T' : Scheme.{u}} (t : T' ⟶ T)

/-- The continuous map `T'.zariskiSpace ⟶ T.zariskiSpace` induced by `t`. -/
noncomputable def zariskiSpaceMap : T'.zariskiSpace ⟶ T.zariskiSpace :=
  TopCat.ofHom ⟨fun x ↦ ULift.up (t x.down), by fun_prop⟩

lemma zariskiSpaceOpens_map (V : TopologicalSpace.Opens T.zariskiSpace) :
    zariskiSpaceOpens ((TopologicalSpace.Opens.map (zariskiSpaceMap t)).obj V) =
      t ⁻¹ᵁ zariskiSpaceOpens V :=
  rfl

/-- For an open `U ⊆ T`, the étale `T'`-scheme `U ×_T T'` lies over the open subscheme
`t⁻¹ U`. -/
noncomputable def pullbackOpensEtaleLift (U : T.Opens) :
    (MorphismProperty.Over.pullback @Etale ⊤ t).obj (opensEtale U) ⟶ opensEtale (t ⁻¹ᵁ U) :=
  opensEtaleLift fun a ↦ by
    change t (pullback.snd U.ι t a) ∈ U
    rw [← Scheme.Hom.comp_apply, ← pullback.condition, Scheme.Hom.comp_apply]
    exact (pullback.fst U.ι t a).2

/-- The comparison `L_T (t_* G) ⟶ ε_* t_* ε⁻¹ L_{T'} G` for an abelian sheaf `G` on `T'`: on an
open `U ⊆ T` it is the unit of `ε⁻¹ ⊣ ε_*` over `t⁻¹ U`, followed by restriction along
`U ×_T T' ⟶ t⁻¹ U`. -/
noncomputable def zariskiULiftPushforwardToLowerStar
    (G : Sheaf (Opens.grothendieckTopology T') AddCommGrpCat.{u}) :
    (zariskiULift T).obj ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} t.base).obj G) ⟶
      (etaleToZariski T).obj ((Etale.lowerStar AddCommGrpCat.{u + 1} t).obj
        ((zariskiToEtale T').obj ((zariskiULift T').obj G))) :=
  ⟨{ app V := ((zariskiToEtaleAdjunction T').unit.app ((zariskiULift T').obj G)).hom.app
          (op ((TopologicalSpace.Opens.map (zariskiSpaceMap t)).obj V.unop)) ≫
        ((zariskiToEtale T').obj ((zariskiULift T').obj G)).obj.map
          (pullbackOpensEtaleLift t (zariskiSpaceOpens V.unop)).op
     naturality V V' i := by
        have h := ((zariskiToEtaleAdjunction T').unit.app ((zariskiULift T').obj G)).hom.naturality
          ((TopologicalSpace.Opens.map (zariskiSpaceMap t)).op.map i)
        rw [← Category.assoc]
        erw [h]
        let X := ((zariskiToEtale T').obj ((zariskiULift T').obj G)).obj
        have key : X.map ((opensToEtale T').map
              ((TopologicalSpace.Opens.map (zariskiSpaceMap t)).op.map i).unop).op ≫
            X.map (pullbackOpensEtaleLift t (zariskiSpaceOpens V'.unop)).op =
          X.map (pullbackOpensEtaleLift t (zariskiSpaceOpens V.unop)).op ≫
            X.map ((MorphismProperty.Over.pullback @Etale ⊤ t).map
              ((opensToEtale T).map i.unop)).op := by
          rw [← X.map_comp, ← X.map_comp]
          exact congrArg X.map (Quiver.Hom.unop_inj (opensEtale_hom_ext _ _))
        exact congrArg (_ ≫ ·) key }⟩

/-- The comparison `L_T (t_* G) ⟶ ε_* t_* ε⁻¹ L_{T'} G` is natural in `G`. -/
noncomputable def zariskiULiftPushforwardToLowerStarNatTrans :
    TopCat.Sheaf.pushforward AddCommGrpCat.{u} t.base ⋙ zariskiULift T ⟶
      zariskiULift T' ⋙ zariskiToEtale T' ⋙ Etale.lowerStar AddCommGrpCat.{u + 1} t ⋙
        etaleToZariski T where
  app G := zariskiULiftPushforwardToLowerStar t G
  naturality G G' g := by
    refine Sheaf.hom_ext (NatTrans.ext (funext fun V ↦ ?_))
    have h₁ := congrArg (fun φ ↦ φ.hom.app (op ((TopologicalSpace.Opens.map
      (zariskiSpaceMap t)).obj V.unop)))
        ((zariskiToEtaleAdjunction T').unit.naturality ((zariskiULift T').map g))
    have h₂ := ((zariskiToEtale T').map ((zariskiULift T').map g)).hom.naturality
      (pullbackOpensEtaleLift t (zariskiSpaceOpens V.unop)).op
    simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app] at h₁ ⊢
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h₂.symm)))

/-- The transpose `L_T ⟶ ε_* t_* ε⁻¹ L_{T'} t⁻¹` of the base change morphism
`gaComparisonBaseChange`: the universe lift of the unit of `t⁻¹ ⊣ t_*`, followed by
`zariskiULiftPushforwardToLowerStar`. -/
noncomputable def gaComparisonBaseChangeTranspose :
    zariskiULift T ⟶ Modules.invImage t ⋙ zariskiULift T' ⋙ zariskiToEtale T' ⋙
      Etale.lowerStar AddCommGrpCat.{u + 1} t ⋙ etaleToZariski T :=
  Functor.whiskerRight (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} t.base).unit
      (zariskiULift T) ≫
    Functor.whiskerLeft (Modules.invImage t) (zariskiULiftPushforwardToLowerStarNatTrans t)

/-- The adjunction `ε⁻¹ ⋙ t^* ⊣ t_* ⋙ ε_*`. -/
noncomputable abbrev zariskiToEtaleUpperStarAdjunction :
    zariskiToEtale T ⋙ Etale.upperStar AddCommGrpCat.{u + 1} t ⊣
      Etale.lowerStar AddCommGrpCat.{u + 1} t ⋙ etaleToZariski T :=
  (zariskiToEtaleAdjunction T).comp (Etale.upperStarLowerStarAdjunction _ t)

/-- The **base change morphism** `τ : Ψ_T ⋙ t^* ⟶ t⁻¹ ⋙ Ψ_{T'}` of the comparison functors
`Ψ = L ⋙ ε⁻¹`, the transpose of `gaComparisonBaseChangeTranspose`. -/
noncomputable def gaComparisonBaseChange :
    (zariskiULift T ⋙ zariskiToEtale T) ⋙ Etale.upperStar AddCommGrpCat.{u + 1} t ⟶
      Modules.invImage t ⋙ zariskiULift T' ⋙ zariskiToEtale T' where
  app F := ((zariskiToEtaleUpperStarAdjunction t).homEquiv _ _).symm
    ((gaComparisonBaseChangeTranspose t).app F)
  naturality F F' f := by
    apply ((zariskiToEtaleUpperStarAdjunction t).homEquiv _ _).injective
    refine (((zariskiToEtaleUpperStarAdjunction t).homEquiv_naturality_left _ _).trans ?_).trans
      ((zariskiToEtaleUpperStarAdjunction t).homEquiv_naturality_right _ _).symm
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact (gaComparisonBaseChangeTranspose t).naturality f

lemma homEquiv_gaComparisonBaseChange_app
    (F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}) :
    (zariskiToEtaleUpperStarAdjunction t).homEquiv _ _ ((gaComparisonBaseChange t).app F) =
      (gaComparisonBaseChangeTranspose t).app F :=
  Equiv.apply_symm_apply _ _

lemma zariskiULiftPushforwardToLowerStar_hom_app
    (G : Sheaf (Opens.grothendieckTopology T') AddCommGrpCat.{u})
    (V : TopologicalSpace.Opens T.zariskiSpace) :
    (zariskiULiftPushforwardToLowerStar t G).hom.app (op V) =
      ((zariskiToEtaleAdjunction T').unit.app ((zariskiULift T').obj G)).hom.app
          (op ((TopologicalSpace.Opens.map (zariskiSpaceMap t)).obj V)) ≫
        ((zariskiToEtale T').obj ((zariskiULift T').obj G)).obj.map
          (pullbackOpensEtaleLift t (zariskiSpaceOpens V)).op :=
  rfl

/-- Composing `zariskiULiftPushforwardToLowerStar` with the direct image of the transpose of
`h : L_{T'} G ⟶ ε_* Y` gives, over an open `U ⊆ T`, the component of `h` over `t⁻¹ U` followed
by restriction along `U ×_T T' ⟶ t⁻¹ U`. -/
lemma zariskiULiftPushforwardToLowerStar_comp_hom_app
    (G : Sheaf (Opens.grothendieckTopology T') AddCommGrpCat.{u})
    (Y : Sheaf T'.smallEtaleTopology AddCommGrpCat.{u + 1})
    (h : (zariskiULift T').obj G ⟶ (etaleToZariski T').obj Y)
    (V : TopologicalSpace.Opens T.zariskiSpace) :
    (zariskiULiftPushforwardToLowerStar t G ≫ (etaleToZariski T).map
        ((Etale.lowerStar AddCommGrpCat.{u + 1} t).map
          (((zariskiToEtaleAdjunction T').homEquiv _ _).symm h))).hom.app (op V) =
      h.hom.app (op ((TopologicalSpace.Opens.map (zariskiSpaceMap t)).obj V)) ≫
        Y.obj.map (pullbackOpensEtaleLift t (zariskiSpaceOpens V)).op := by
  let k := ((zariskiToEtaleAdjunction T').homEquiv _ _).symm h
  have h₁ := congrArg
    (fun φ ↦ φ.hom.app (op ((TopologicalSpace.Opens.map (zariskiSpaceMap t)).obj V)))
    (((zariskiToEtaleAdjunction T').homEquiv_unit _ _ k).symm.trans (Equiv.apply_symm_apply _ _))
  have h₂ := k.hom.naturality (pullbackOpensEtaleLift t (zariskiSpaceOpens V)).op
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app] at h₁ ⊢
  rw [zariskiULiftPushforwardToLowerStar_hom_app, ← h₁]
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans (Category.assoc _ _ _).symm)

/-- `appLE` only depends on the morphism. -/
lemma appLE_congr_hom {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g) (U : Y.Opens) (V : X.Opens)
    (e : V ≤ f ⁻¹ᵁ U) (e' : V ≤ g ⁻¹ᵁ U) : f.appLE U V e = g.appLE U V e' := by
  subst h
  rfl

/-- Pulling back a section of an open subscheme `U ⊆ X`, viewed as a global section of `U`, along
a morphism `h : Z ⟶ U` is pulling it back along `h ≫ U.ι`. -/
lemma appTop_topIso_inv_apply {Z X : Scheme.{u}} {U : X.Opens} (h : Z ⟶ U.toScheme)
    (s : Γ(X, U)) :
    h.appTop (U.topIso.inv s) = (h ≫ U.ι).appLE U ⊤ (fun x _ ↦ (h x).2) s := by
  have e : U.topIso.inv = U.ι.appLE U ⊤ (fun x _ ↦ x.2) := by
    rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
    rfl
  rw [e, ← ConcreteCategory.comp_apply, Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE,
    Scheme.Hom.appLE_comp_appLE]
  rfl

/-- Pulling back a section `s` of `T` over `U` to `U ×_T T'` along the first projection is
pulling back `t^* s` along `U ×_T T' ⟶ t⁻¹ U`. -/
lemma pullbackOpensEtaleLift_left_appTop_apply (U : T.Opens) (s : Γ(T, U)) :
    (pullbackOpensEtaleLift t U).left.appTop ((t ⁻¹ᵁ U).topIso.inv (t.app U s)) =
      (pullback.fst U.ι t).appTop (U.topIso.inv s) := by
  have hw : ((pullbackOpensEtaleLift t U).left ≫ (t ⁻¹ᵁ U).ι) ≫ t = pullback.fst U.ι t ≫ U.ι :=
    (congrArg (· ≫ t) (MorphismProperty.Over.w (pullbackOpensEtaleLift t U))).trans
      pullback.condition.symm
  refine (appTop_topIso_inv_apply (pullbackOpensEtaleLift t U).left _).trans
    (Eq.trans ?_ (appTop_topIso_inv_apply (pullback.fst U.ι t) s).symm)
  refine ((ConcreteCategory.comp_apply _ _ s).symm.trans (ConcreteCategory.congr_hom
    (Scheme.Hom.comp_appLE _ t U ⊤ _).symm s)).trans ?_
  exact ConcreteCategory.congr_hom (appLE_congr_hom hw _ _ _ _) s

lemma zariskiToEtaleUpperStarAdjunction_homEquiv
    (X : Sheaf (Opens.grothendieckTopology T.zariskiSpace) AddCommGrpCat.{u + 1})
    (Y : Sheaf T'.smallEtaleTopology AddCommGrpCat.{u + 1})
    (f : (Etale.upperStar AddCommGrpCat.{u + 1} t).obj ((zariskiToEtale T).obj X) ⟶ Y) :
    (zariskiToEtaleUpperStarAdjunction t).homEquiv X Y f =
      (zariskiToEtaleAdjunction T).homEquiv _ _
        ((Etale.upperStarLowerStarAdjunction _ t).homEquiv _ _ f) := by
  rw [zariskiToEtaleUpperStarAdjunction, Adjunction.comp_homEquiv]
  rfl

/-- The coefficient map `t⁻¹ 𝒪_T ⟶ 𝒪_{T'}` composed with the unit of `t⁻¹ ⊣ t_*` is pullback
of functions along `t`. -/
lemma coeff_app_unit_app_apply (U : T.Opens) (s : Γ(T, U)) :
    (Modules.coeff t (SheafOfModules.unitToPushforwardObjUnit t.toRingCatSheafHom)).hom.app
        (op (t ⁻¹ᵁ U))
      (((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} t.base).unit.app
        ((SheafOfModules.toSheaf T.ringCatSheaf).obj
          (SheafOfModules.unit T.ringCatSheaf))).hom.app (op U) s) = t.app U s := by
  have h := (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} t.base).homEquiv_unit
    _ _ (Modules.coeff t (SheafOfModules.unitToPushforwardObjUnit t.toRingCatSheafHom))
  rw [Modules.coeff, Equiv.apply_symm_apply] at h
  exact (ConcreteCategory.congr_hom (congrArg (fun φ ↦ φ.hom.app (op U)) h)
    (show ((SheafOfModules.toSheaf T.ringCatSheaf).obj
      (SheafOfModules.unit T.ringCatSheaf)).obj.obj (op U) from s)).symm

/-- **The base change morphism on `𝒪`**: the square formed by the comparisons `Ψ(𝒪) ⟶ 𝔾ₐ`, the
base change morphism `τ`, the coefficient map `t⁻¹ 𝒪_T ⟶ 𝒪_{T'}` and `t^* 𝔾ₐ ⟶ 𝔾ₐ`
commutes. -/
theorem upperStar_map_gaComparisonCoeff_comp_upperStarGaSheafToGaSheaf :
    (Etale.upperStar AddCommGrpCat.{u + 1} t).map (gaComparisonCoeff T) ≫
        upperStarGaSheafToGaSheaf t =
      (gaComparisonBaseChange t).app ((SheafOfModules.toSheaf T.ringCatSheaf).obj
          (SheafOfModules.unit T.ringCatSheaf)) ≫
        (zariskiULift T' ⋙ zariskiToEtale T').map
          (Modules.coeff t (SheafOfModules.unitToPushforwardObjUnit t.toRingCatSheafHom)) ≫
          gaComparisonCoeff T' := by
  have hL : (zariskiToEtaleUpperStarAdjunction t).homEquiv _ _
      ((Etale.upperStar AddCommGrpCat.{u + 1} t).map (gaComparisonCoeff T) ≫
        upperStarGaSheafToGaSheaf t) =
      (zariskiULiftStructureSheafIso T).hom ≫
        (etaleToZariski T).map (gaSheafToLowerStarGaSheaf t) := by
    have hL₀ : (zariskiToEtaleAdjunction T).homEquiv _ _
        ((Etale.upperStarLowerStarAdjunction _ t).homEquiv _ _
          ((Etale.upperStar AddCommGrpCat.{u + 1} t).map
            ((zariskiToEtaleAdjunction T).counit.app T.gaSheaf) ≫ upperStarGaSheafToGaSheaf t)) =
        (etaleToZariski T).map (gaSheafToLowerStarGaSheaf t) := by
      rw [Adjunction.homEquiv_naturality_left, upperStarGaSheafToGaSheaf]
      erw [Equiv.apply_symm_apply]
      rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_unit,
        Adjunction.right_triangle_components, Category.id_comp]
    rw [zariskiToEtaleUpperStarAdjunction_homEquiv, gaComparisonCoeff, Functor.map_comp,
      Category.assoc, Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_left,
      hL₀]
  have hm : (zariskiULift T' ⋙ zariskiToEtale T').map
        (Modules.coeff t (SheafOfModules.unitToPushforwardObjUnit t.toRingCatSheafHom)) ≫
        gaComparisonCoeff T' =
      ((zariskiToEtaleAdjunction T').homEquiv _ _).symm ((zariskiULift T').map
        (Modules.coeff t (SheafOfModules.unitToPushforwardObjUnit t.toRingCatSheafHom)) ≫
          (zariskiULiftStructureSheafIso T').hom) := by
    rw [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc]
    rfl
  refine ((zariskiToEtaleUpperStarAdjunction t).homEquiv _ _).injective
    (hL.trans (Eq.trans ?_
      ((zariskiToEtaleUpperStarAdjunction t).homEquiv_naturality_right _ _).symm))
  rw [homEquiv_gaComparisonBaseChange_app, hm]
  refine Sheaf.hom_ext (NatTrans.ext (funext fun V ↦ ?_))
  change _ = ((zariskiULift T).map ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u}
    t.base).unit.app ((SheafOfModules.toSheaf T.ringCatSheaf).obj
      (SheafOfModules.unit T.ringCatSheaf)))).hom.app V ≫
        (zariskiULiftPushforwardToLowerStar t _ ≫ (etaleToZariski T).map
          ((Etale.lowerStar AddCommGrpCat.{u + 1} t).map
            (((zariskiToEtaleAdjunction T').homEquiv _ _).symm _))).hom.app V
  rw [zariskiULiftPushforwardToLowerStar_comp_hom_app]
  ext x
  apply ULift.ext
  exact (pullbackOpensEtaleLift_left_appTop_apply t _ x.down).symm.trans
    (congrArg (fun s ↦ (pullbackOpensEtaleLift t (zariskiSpaceOpens V.unop)).left.appTop
      ((t ⁻¹ᵁ zariskiSpaceOpens V.unop).topIso.inv s)) (coeff_app_unit_app_apply t _ x.down).symm)

lemma upperStarConstantSheafIso_eq_constantSheafCompIso :
    upperStarConstantSheafIso AddCommGrpCat.{u + 1} t =
      (Etale.upperStarLowerStarAdjunction _ t).constantSheafCompIso terminalIsTerminal
        terminalIsTerminal (Etale.lowerStarCompSheafSectionsTerminalIso _ t) :=
  rfl

/-- The identification `t⁻¹ ℤ ≅ ℤ` of constant sheaves transposes to the unit of
`t⁻¹ ⊣ t_*` on sections. -/
theorem constantSheafAdj_homEquiv_constIso_inv_comp
    (F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u})
    (f : (constantSheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}).obj
      (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶ F) :
    (constantSheafAdj (Opens.grothendieckTopology T') AddCommGrpCat.{u}
      isTerminalTop).homEquiv _ _ ((Modules.constIso t).inv ≫ (Modules.invImage t).map f) =
    (constantSheafAdj (Opens.grothendieckTopology T) AddCommGrpCat.{u}
      isTerminalTop).homEquiv _ _ f ≫
      ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} t.base).unit.app
        F).hom.app (op ⊤) := by
  let a := constantSheafAdj (Opens.grothendieckTopology T) AddCommGrpCat.{u}
    isTerminalTop
  let b := (TopologicalSpace.Opens.map t.base).sheafAdjunctionContinuous AddCommGrpCat.{u}
    (Opens.grothendieckTopology T) (Opens.grothendieckTopology T')
  let e := (TopologicalSpace.Opens.map t.base).sheafPushforwardContinuousCompSheafSectionsObjIso
    AddCommGrpCat.{u} (Opens.grothendieckTopology T)
    (Opens.grothendieckTopology T') (op ⊤)
  let c := (a.comp b).ofNatIsoRight e
  let d := constantSheafAdj (Opens.grothendieckTopology T') AddCommGrpCat.{u}
    isTerminalTop
  have hc : d.homEquiv _ _ ((Modules.constIso t).inv ≫ (Modules.invImage t).map f) =
      c.homEquiv _ _ ((Modules.invImage t).map f) := by
    change d.homEquiv _ _ ((c.leftAdjointUniq d).inv.app _ ≫ (Modules.invImage t).map f) = _
    rw [Adjunction.leftAdjointUniq_inv_app, Adjunction.homEquiv_naturality_right,
      Adjunction.homEquiv_leftAdjointUniq_hom_app, Adjunction.homEquiv_unit]
    rfl
  rw [hc]
  change c.homEquiv _ _ ((Modules.invImage t).map f) = _
  rw [Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.comp_homEquiv]
  change a.homEquiv _ _ (b.homEquiv _ _ ((Modules.invImage t).map f)) ≫
    e.hom.app ((Modules.invImage t).obj F) = _
  dsimp only [Modules.invImage]
  rw [Adjunction.homEquiv_unit b, b.unit_naturality f,
    Adjunction.homEquiv_naturality_right]
  exact Category.comp_id _

/-- The universe lift of a morphism `g : ℤ ⟶ F` out of the constant sheaf on the global section
`1` is the universe lift of the corresponding section of `F`. -/
lemma zariskiULiftConstantSection_comp_hom_app {X : Scheme.{u}}
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    (g : (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
      (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶ F) :
    zariskiULiftConstantSection X ≫ ((zariskiULift X).map g).hom.app (op ⊤) =
      AddCommGrpCat.ofHom (AddEquiv.ulift.symm.toAddMonoidHom.comp
        (((constantSheafAdj _ AddCommGrpCat.{u} isTerminalTop).homEquiv _ _ g).hom.comp
          (AddEquiv.ulift.trans AddEquiv.ulift.symm).toAddMonoidHom)) := by
  rw [Adjunction.homEquiv_unit]
  rfl

/-- The global section `1` of `L_{T'} ℤ` is the pullback of the global section `1` of `L_T ℤ`. -/
lemma zariskiULiftConstantSection_comp_constIso :
    zariskiULiftConstantSection T' ≫ ((zariskiULift T').map (Modules.constIso t).inv).hom.app
        (op ⊤) =
      zariskiULiftConstantSection T ≫ ((zariskiULift T).map
        ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} t.base).unit.app
          ((constantSheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}).obj
            (AddCommGrpCat.of (ULift.{u} ℤ))))).hom.app (op ⊤) := by
  have h := constantSheafAdj_homEquiv_constIso_inv_comp t _ (𝟙 _)
  rw [zariskiULiftConstantSection_comp_hom_app, zariskiULiftConstantSection_comp_hom_app]
  have h' : (constantSheafAdj (Opens.grothendieckTopology T') AddCommGrpCat.{u}
      isTerminalTop).homEquiv _ _ (Modules.constIso t).inv =
      (constantSheafAdj (Opens.grothendieckTopology T) AddCommGrpCat.{u}
        isTerminalTop).homEquiv _ _
        ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} t.base).unit.app
          ((constantSheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}).obj
            (AddCommGrpCat.of (ULift.{u} ℤ)))) := by
    have e₁ : (Modules.constIso t).inv =
        (Modules.constIso t).inv ≫ (Modules.invImage t).map (𝟙 _) := by
      rw [CategoryTheory.Functor.map_id, Category.comp_id]
    have e₂ : (constantSheafAdj (Opens.grothendieckTopology T) AddCommGrpCat.{u}
        isTerminalTop).homEquiv _ _
        ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} t.base).unit.app
          ((constantSheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}).obj
            (AddCommGrpCat.of (ULift.{u} ℤ)))) =
        (constantSheafAdj (Opens.grothendieckTopology T) AddCommGrpCat.{u}
          isTerminalTop).homEquiv _ _ (𝟙 _) ≫
        ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} t.base).unit.app
          ((constantSheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}).obj
            (AddCommGrpCat.of (ULift.{u} ℤ)))).hom.app (op ⊤) := by
      exact (congrArg _ (Category.id_comp _).symm).trans
        (Adjunction.homEquiv_naturality_right _ _ _)
    rw [e₁, h, e₂]
  rw [h']

/-- The restrictions between the terminal objects `U ×_T T'` (for `U = T`), `t⁻¹ T` and `T'` of
the small étale site of `T'` compose to the identity. -/
lemma lowerStar_terminal_restriction_comp (Y : Sheaf T'.smallEtaleTopology AddCommGrpCat.{u + 1}) :
    Y.obj.map (pullbackOpensEtaleLift t (zariskiSpaceOpens ⊤)).op ≫
      ((Etale.lowerStar AddCommGrpCat.{u + 1} t).obj Y).obj.map
        ((isTerminalOpensToEtaleTop T).from (⊤_ T.Etale)).op ≫
      (Etale.lowerStarCompSheafSectionsTerminalIso AddCommGrpCat.{u + 1} t).hom.app Y ≫
      Y.obj.map (terminal.from ((opensToEtale T').obj ⊤)).op = 𝟙 _ := by
  change Y.obj.map _ ≫ Y.obj.map _ ≫ Y.obj.map _ ≫ Y.obj.map _ = _
  rw [← Y.obj.map_comp, ← Y.obj.map_comp, ← Y.obj.map_comp, ← Y.obj.map_id]
  exact congrArg Y.obj.map (Quiver.Hom.unop_inj (opensEtale_hom_ext _ _))

/-- **The base change morphism on `ℤ`**: under the identifications `t^* ℤ ≅ ℤ` and `t⁻¹ ℤ ≅ ℤ`,
the base change morphism `τ` is compatible with the comparisons `ℤ ⟶ Ψ(ℤ)`. -/
theorem upperStarConstantSheafIso_inv_comp_gaComparisonConstant :
    ((upperStarConstantSheafIso AddCommGrpCat.{u + 1} t).app
        (AddCommGrpCat.of (ULift.{u + 1} ℤ))).inv ≫
      (Etale.upperStar AddCommGrpCat.{u + 1} t).map (gaComparisonConstant T) ≫
        (gaComparisonBaseChange t).app ((constantSheaf (Opens.grothendieckTopology T)
          AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ))) =
      gaComparisonConstant T' ≫
        (zariskiULift T' ⋙ zariskiToEtale T').map (Modules.constIso t).inv := by
  apply ((constantSheafAdj T'.smallEtaleTopology AddCommGrpCat.{u + 1}
    (isTerminalOpensToEtaleTop T')).homEquiv _ _).injective
  have hr : (constantSheafAdj T'.smallEtaleTopology AddCommGrpCat.{u + 1}
      (isTerminalOpensToEtaleTop T')).homEquiv _ _ (gaComparisonConstant T' ≫
        (zariskiULift T' ⋙ zariskiToEtale T').map (Modules.constIso t).inv) =
      zariskiULiftConstantSection T' ≫
        ((zariskiULift T').map (Modules.constIso t).inv).hom.app (op ⊤) ≫
          ((zariskiToEtaleAdjunction T').unit.app ((zariskiULift T').obj
            ((Modules.invImage t).obj ((constantSheaf (Opens.grothendieckTopology T)
              AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ)))))).hom.app (op ⊤) := by
    rw [gaComparisonConstant, Category.assoc, Functor.comp_map, ← Functor.map_comp,
      zariskiToEtaleConstantIso, Iso.app_inv]
    erw [Adjunction.homEquiv_constantSheafCompIso_inv_app_comp]
    rw [Adjunction.homEquiv_naturality_right, zariskiULiftConstant, Equiv.apply_symm_apply,
      Category.assoc]
    rfl
  have hl : (constantSheafAdj T'.smallEtaleTopology AddCommGrpCat.{u + 1}
      (isTerminalOpensToEtaleTop T')).homEquiv _ _
        (((upperStarConstantSheafIso AddCommGrpCat.{u + 1} t).app
          (AddCommGrpCat.of (ULift.{u + 1} ℤ))).inv ≫
        (Etale.upperStar AddCommGrpCat.{u + 1} t).map (gaComparisonConstant T) ≫
          (gaComparisonBaseChange t).app ((constantSheaf (Opens.grothendieckTopology T)
            AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ)))) =
      zariskiULiftConstantSection T ≫
        ((zariskiULift T).map ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u}
          t.base).unit.app ((constantSheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}).obj
            (AddCommGrpCat.of (ULift.{u} ℤ))))).hom.app (op ⊤) ≫
          ((zariskiToEtaleAdjunction T').unit.app ((zariskiULift T').obj
            ((Modules.invImage t).obj ((constantSheaf (Opens.grothendieckTopology T)
              AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ)))))).hom.app (op ⊤) := by
    rw [constantSheafAdj_homEquiv_of_isTerminal _ _ terminalIsTerminal
        (isTerminalOpensToEtaleTop T') _ _ _ (terminal.from _),
      upperStarConstantSheafIso_eq_constantSheafCompIso, Iso.app_inv,
      Adjunction.homEquiv_constantSheafCompIso_inv_app_comp',
      Adjunction.homEquiv_naturality_left,
      constantSheafAdj_homEquiv_of_isTerminal _ _ (isTerminalOpensToEtaleTop T) terminalIsTerminal
        _ _ _ ((isTerminalOpensToEtaleTop T).from _),
      gaComparisonConstant, zariskiToEtaleConstantIso, Iso.app_inv]
    simp only [Category.assoc]
    erw [Adjunction.homEquiv_constantSheafCompIso_inv_app_comp']
    rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
      zariskiULiftConstant, Equiv.apply_symm_apply]
    erw [← zariskiToEtaleUpperStarAdjunction_homEquiv,
      homEquiv_gaComparisonBaseChange_app]
    have hσ : ((sheafSections _ AddCommGrpCat.{u + 1}).obj (op ⊤)).map
        ((gaComparisonBaseChangeTranspose t).app ((constantSheaf (Opens.grothendieckTopology T)
          AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ)))) =
        ((zariskiULift T).map ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u}
          t.base).unit.app ((constantSheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}).obj
            (AddCommGrpCat.of (ULift.{u} ℤ))))).hom.app (op ⊤) ≫
          (zariskiULiftPushforwardToLowerStar t ((Modules.invImage t).obj
            ((constantSheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}).obj
              (AddCommGrpCat.of (ULift.{u} ℤ))))).hom.app (op ⊤) :=
      rfl
    erw [hσ, zariskiULiftPushforwardToLowerStar_hom_app]
    simp only [Category.assoc]
    erw [Category.id_comp, lowerStar_terminal_restriction_comp, Category.comp_id]
    rfl
  refine hl.trans (Eq.trans ?_ hr.symm)
  rw [← Category.assoc, ← zariskiULiftConstantSection_comp_constIso, Category.assoc]

end AlgebraicGeometry.Scheme
