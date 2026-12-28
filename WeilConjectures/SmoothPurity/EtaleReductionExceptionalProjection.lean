/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.PoincareDuality.ProjectionFormulaCompositionIntegral
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.EtaleReductionProjection
public import WeilConjectures.TraceFormula.IntegralReductionLowerShriek
public import WeilConjectures.SixFunctors.Etale.Derived.LowerShriekProjectionBaseChange

/-!
# The reduction modulo `ℓⁿ` of the exceptional projection morphism along a compactification

Write `red_X : Dᵇc(X)⟦𝒪_E⟧ ⥤ D(X_ét, 𝒪_E ⧸ ℓⁿ)` for the reduction modulo `ℓⁿ` read on the small
étale site. For a compactification `X ⟶[i] P ⟶[p] Y` of `f`, the exceptional projection morphism
`Rf_!(c) T ⊗ B ⟶ Rf_!(c)(T ⊗ f^* B)` of bounded constructible `𝒪_E`-complexes is the projection
morphism of `Rp_*` followed by the inverse of the projection comparison of `i_!`. Their
reductions are the corresponding étale projection maps
(`ProEtale.CondensedRing.etaleReduction_map_projectionMorphism`,
`ProEtale.CondensedRing.etaleReduction_map_projectionComparison`), so the reduction of the
exceptional projection morphism is the étale projection map along `c`
(`ProEtale.CondensedRing.etaleReduction_map_exceptionalProjectionMorphismOfCompactification`).
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory Functor.OplaxMonoidal

open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] (E : PadicAlgCl.FiniteIntermediateField ℓ) (n : ℕ)
  {X Y : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
  [IsSeparated X.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]

attribute [local instance high] HasCompactification.of_over quasiCompact_left_of_over

attribute [local irreducible] DerivedCategory instCategoryDerivedCategory

/-- The coefficients `𝒪_E ⧸ ℓⁿ` of the étale sheaves. -/
local macro "𝐀" : term => do
  let u : Lean.TSyntax `level := ⟨Lean.mkIdent `u⟩
  `(ModuleCat.{$u + 1} (integersModPowCoeff.{$u} $(Lean.mkIdent `ℓ) $(Lean.mkIdent `E).val
    $(Lean.mkIdent `n)))

/-- The pullback comparisons of `red` along `p`, `q` and `f = p ≫ q` are compatible with the
composition isomorphisms `Lf^* ≅ Lq^* ⋙ Lp^*` and `f^* ≅ q^* ⋙ p^*` transported along
`p ≫ q = f`. -/
lemma etaleReductionUpperStarIso_hom_app_comp_leftDerivedUpperStarComp_inv
    {P : Over (Spec (.of k))} [LocallyOfFiniteType P.hom] [QuasiCompact P.hom]
    [IsSeparated P.hom] (p : X ⟶ P) (q : P ⟶ Y) (f : X ⟶ Y) (h : p ≫ q = f)
    (B : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧) :
    (etaleReductionUpperStarIso ℓ E.val n p).hom.app
        ((boundedConstructibleUpperStar _ ℓ q).obj B) ≫
      L(Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n)) p.left).map
        ((etaleReductionUpperStarIso ℓ E.val n q).hom.app B) ≫
      (Etale.leftDerivedUpperStarComp (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n))
        p.left q.left f.left (by simp [← h])).inv.app ((etaleReduction ℓ E.val n Y).obj B) =
    (etaleReduction ℓ E.val n X).map
        ((eqToIso (congrArg (boundedConstructibleUpperStar _ ℓ) h.symm) ≪≫
          boundedConstructibleUpperStarComp _ ℓ p q).inv.app B) ≫
      (etaleReductionUpperStarIso ℓ E.val n f).hom.app B := by
  subst h
  rw [Iso.trans_inv, NatTrans.comp_app, eqToIso.inv, eqToHom_app, eqToHom_refl, Category.comp_id,
    ← cancel_mono ((Etale.leftDerivedUpperStarComp
      (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n)) p.left q.left).hom.app
        ((etaleReduction ℓ E.val n Y).obj B)), Category.assoc, Category.assoc, Category.assoc,
    etaleReductionUpperStarIso_hom_app_comp, ← Functor.map_comp_assoc, Iso.inv_hom_id_app,
    CategoryTheory.Functor.map_id, Category.id_comp]
  erw [Iso.inv_hom_id_app, Category.comp_id]

/-- The reduction of the inverse of the projection comparison `j_!(K ⊗ j^* N) ⟶ j_! K ⊗ N` of an
open immersion `j` is the inverse of the étale projection formula of `j_!`: the inverse form of
`ProEtale.CondensedRing.etaleReduction_map_projectionComparison`. -/
lemma etaleReduction_map_inv_projectionComparison {U V : Over (Spec (.of k))}
    [LocallyOfFiniteType U.hom] [QuasiCompact U.hom] [IsSeparated U.hom]
    [LocallyOfFiniteType V.hom] [QuasiCompact V.hom] [IsSeparated V.hom]
    (j : U ⟶ V) [IsOpenImmersion j.left]
    (K : Dᵇc(U.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧)
    (N : Dᵇc(V.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧) :
    (etaleReduction ℓ E.val n V).map
        (inv ((boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction _ ℓ
          j).projectionComparison K N)) ≫
      (etaleReductionOpenImmersionLowerShriekIso ℓ E.val n j).hom.app _ ≫
      (Etale.openImmersionLowerShriek 𝐀 j.left).mapDerivedCategory.map
        ((etaleReductionTensorIso ℓ E.val n _ _).hom ≫
          (etaleReduction ℓ E.val n U).obj K ◁ (etaleReductionUpperStarIso ℓ E.val n j).hom.app N) =
    (etaleReductionTensorIso ℓ E.val n _ _).hom ≫
      (etaleReductionOpenImmersionLowerShriekIso ℓ E.val n j).hom.app K ▷
        (etaleReduction ℓ E.val n V).obj N ≫
      ((Etale.derivedOpenImmersionLowerShriekProjectionIso 𝐀 j.left).inv.app
        ((etaleReduction ℓ E.val n U).obj K)).app ((etaleReduction ℓ E.val n V).obj N) := by
  have h := etaleReduction_map_projectionComparison ℓ E.val n j K N
  rw [← Etale.derivedOpenImmersionLowerShriekProjectionIso_hom] at h
  rw [Functor.map_inv, IsIso.inv_comp_eq,
    ← Category.assoc (etaleReductionTensorIso ℓ E.val n _ _).hom,
    ← Category.assoc ((etaleReduction ℓ E.val n V).map _), h, Category.assoc,
    Category.assoc]
  erw [Iso.hom_inv_id_app_app, Category.comp_id]

-- The comparisons of the reduction with the six operations are compared through their
-- defining properties only; unfolding them in unification problems is very expensive.
attribute [local irreducible] etaleReductionTensorIso etaleReductionLowerStarMateIso
  etaleReductionUpperStarIso etaleReductionOpenImmersionLowerShriekIso
  Etale.rightDerivedLowerStarProjectionMap etaleReduction

/-- The open part of the reduction of the exceptional projection morphism along a
compactification `X ⟶[i] P ⟶[p] Y` of `f`: through the comparisons of `red`, the reduction of the
inverse of the projection comparison of `i_!` followed by the identification `i^* p^* ≅ f^*` is
the inverse of the étale projection formula of `i_!` followed by `Li^* Lp^* ≅ Lf^*`. -/
lemma etaleReduction_map_inv_projectionComparison_comp_upperStarComp {f : X ⟶ Y}
    (c : Compactification f.left)
    (T : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧)
    (B : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧) :
    (etaleReduction ℓ E.val n c.overObj).map
        (inv ((boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction _ ℓ
          c.overI).projectionComparison T ((boundedConstructibleUpperStar _ ℓ c.overG).obj B)) ≫
        (boundedConstructibleOpenImmersionLowerShriek _ ℓ c.overI).map
          (T ◁ (eqToIso (congrArg (boundedConstructibleUpperStar _ ℓ) c.overI_overG.symm) ≪≫
            boundedConstructibleUpperStarComp _ ℓ c.overI c.overG).inv.app B)) ≫
      (etaleReductionOpenImmersionLowerShriekIso ℓ E.val n c.overI).hom.app
        (T ⊗ (boundedConstructibleUpperStar _ ℓ f).obj B) ≫
      (Etale.openImmersionLowerShriek 𝐀 c.overI.left).mapDerivedCategory.map
        ((etaleReductionTensorIso ℓ E.val n T ((boundedConstructibleUpperStar _ ℓ f).obj B)).hom ≫
          (etaleReduction ℓ E.val n X).obj T ◁ (etaleReductionUpperStarIso ℓ E.val n f).hom.app B) =
    ((etaleReductionTensorIso ℓ E.val n
        ((boundedConstructibleOpenImmersionLowerShriek _ ℓ c.overI).obj T)
        ((boundedConstructibleUpperStar _ ℓ c.overG).obj B)).hom ≫
      (etaleReduction ℓ E.val n c.overObj).obj
          ((boundedConstructibleOpenImmersionLowerShriek _ ℓ c.overI).obj T) ◁
        (etaleReductionUpperStarIso ℓ E.val n c.overG).hom.app B) ≫
    (etaleReductionOpenImmersionLowerShriekIso ℓ E.val n c.overI).hom.app T ▷
      L(Etale.upperStar 𝐀 c.overG.left).obj ((etaleReduction ℓ E.val n Y).obj B) ≫
    ((Etale.derivedOpenImmersionLowerShriekProjectionIso 𝐀 c.overI.left).inv.app
        ((etaleReduction ℓ E.val n X).obj T)).app
      (L(Etale.upperStar 𝐀 c.overG.left).obj ((etaleReduction ℓ E.val n Y).obj B)) ≫
    (Etale.openImmersionLowerShriek 𝐀 c.overI.left).mapDerivedCategory.map
      (((Etale.derivedTensor 𝐀 X.left).obj ((etaleReduction ℓ E.val n X).obj T)).map
        ((Etale.leftDerivedUpperStarComp 𝐀 c.overI.left c.overG.left f.left
          (congrArg Over.Hom.left c.overI_overG).symm).symm.hom.app
          ((etaleReduction ℓ E.val n Y).obj B))) := by
  -- the naturality of the comparison of `red` with `i_!`
  have hnatI : (etaleReduction ℓ E.val n c.overObj).map
      ((boundedConstructibleOpenImmersionLowerShriek _ ℓ c.overI).map
        (T ◁ (eqToIso (congrArg (boundedConstructibleUpperStar _ ℓ) c.overI_overG.symm) ≪≫
          boundedConstructibleUpperStarComp _ ℓ c.overI c.overG).inv.app B)) ≫
      (etaleReductionOpenImmersionLowerShriekIso ℓ E.val n c.overI).hom.app
        (T ⊗ (boundedConstructibleUpperStar _ ℓ f).obj B) =
      (etaleReductionOpenImmersionLowerShriekIso ℓ E.val n c.overI).hom.app _ ≫
      (Etale.openImmersionLowerShriek 𝐀 c.overI.left).mapDerivedCategory.map
        ((etaleReduction ℓ E.val n X).map
          (T ◁ (eqToIso (congrArg (boundedConstructibleUpperStar _ ℓ) c.overI_overG.symm) ≪≫
            boundedConstructibleUpperStarComp _ ℓ c.overI c.overG).inv.app B)) :=
    (etaleReductionOpenImmersionLowerShriekIso ℓ E.val n c.overI).hom.naturality _
  -- the reduction of the projection comparison of `i_!`, in inverse form
  have hPC := etaleReduction_map_inv_projectionComparison ℓ E n c.overI T
    ((boundedConstructibleUpperStar _ ℓ c.overG).obj B)
  -- the reduction of the pullback identification `i^* p^* ≅ f^*`
  have hU := etaleReductionUpperStarIso_hom_app_comp_leftDerivedUpperStarComp_inv ℓ E n c.overI
    c.overG f c.overI_overG B
  -- the interchange of the whiskerings
  have hex : (etaleReduction ℓ E.val n c.overObj).obj
          ((boundedConstructibleOpenImmersionLowerShriek _ ℓ c.overI).obj T) ◁
        (etaleReductionUpperStarIso ℓ E.val n c.overG).hom.app B ≫
      (etaleReductionOpenImmersionLowerShriekIso ℓ E.val n c.overI).hom.app T ▷
        L(Etale.upperStar 𝐀 c.overG.left).obj ((etaleReduction ℓ E.val n Y).obj B) =
      (etaleReductionOpenImmersionLowerShriekIso ℓ E.val n c.overI).hom.app T ▷
        (etaleReduction ℓ E.val n c.overObj).obj
          ((boundedConstructibleUpperStar _ ℓ c.overG).obj B) ≫
      (etaleReduction ℓ E.val n X ⋙
        (Etale.openImmersionLowerShriek 𝐀 c.overI.left).mapDerivedCategory).obj T ◁
        (etaleReductionUpperStarIso ℓ E.val n c.overG).hom.app B :=
    whisker_exchange _ _
  -- the naturality of the inverse of the projection formula of `i_!`
  have hnatO : (etaleReduction ℓ E.val n X ⋙
        (Etale.openImmersionLowerShriek 𝐀 c.overI.left).mapDerivedCategory).obj T ◁
        (etaleReductionUpperStarIso ℓ E.val n c.overG).hom.app B ≫
      ((Etale.derivedOpenImmersionLowerShriekProjectionIso 𝐀 c.overI.left).inv.app
        ((etaleReduction ℓ E.val n X).obj T)).app
          (L(Etale.upperStar 𝐀 c.overG.left).obj ((etaleReduction ℓ E.val n Y).obj B)) =
      ((Etale.derivedOpenImmersionLowerShriekProjectionIso 𝐀 c.overI.left).inv.app
        ((etaleReduction ℓ E.val n X).obj T)).app
          ((etaleReduction ℓ E.val n c.overObj).obj
            ((boundedConstructibleUpperStar _ ℓ c.overG).obj B)) ≫
      (Etale.openImmersionLowerShriek 𝐀 c.overI.left).mapDerivedCategory.map
        (((Etale.derivedTensor 𝐀 X.left).obj ((etaleReduction ℓ E.val n X).obj T)).map
          (L(Etale.upperStar 𝐀 c.overI.left).map
            ((etaleReductionUpperStarIso ℓ E.val n c.overG).hom.app B))) :=
    ((Etale.derivedOpenImmersionLowerShriekProjectionIso 𝐀 c.overI.left).inv.app
      ((etaleReduction ℓ E.val n X).obj T)).naturality _
  rw [Functor.map_comp, Category.assoc, reassoc_of% hnatI, ← Functor.map_comp,
    ← Category.assoc ((etaleReduction ℓ E.val n X).map _),
    etaleReductionTensorIso_hom_natural_right, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp, ← hU, MonoidalCategory.whiskerLeft_comp,
    ← Category.assoc (etaleReductionTensorIso ℓ E.val n _ _).hom, Functor.map_comp,
    reassoc_of% hPC, Category.assoc, reassoc_of% hex, reassoc_of% hnatO, Iso.symm_hom,
    ← Functor.map_comp, ← Functor.map_comp]
  rfl

/-- The exceptional projection morphism along a compactification `X ⟶[i] P ⟶[p] Y` of `f` is the
projection morphism of `Rp_*` followed by the inverse of the projection comparison of `i_!` and
the identification `i^* p^* ≅ f^*`. -/
lemma homMk_exceptionalProjectionMorphismOfCompactification_eq_comp {f : X ⟶ Y}
    (c : Compactification f.left)
    (T : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧)
    (B : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧) :
    ObjectProperty.homMk
      (X := (PadicIntegersRingObj.boundedConstructibleLowerShriekOfCompactification ℓ E.val
        c).obj T ⊗ B)
      (Y := (PadicIntegersRingObj.boundedConstructibleLowerShriekOfCompactification ℓ E.val
        c).obj (T ⊗ (boundedConstructibleUpperStar _ ℓ f).obj B))
      (exceptionalProjectionMorphismOfCompactification _ c T.obj B.obj) =
      (PadicIntegersRingObj.boundedConstructibleUpperStarLowerStarAdjunction ℓ E.val
        c.overG).projectionMorphism
          ((boundedConstructibleOpenImmersionLowerShriek _ ℓ c.overI).obj T) B ≫
      (PadicIntegersRingObj.boundedConstructibleLowerStar ℓ E.val c.overG).map
        (inv ((boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction _ ℓ
          c.overI).projectionComparison T ((boundedConstructibleUpperStar _ ℓ c.overG).obj B)) ≫
        (boundedConstructibleOpenImmersionLowerShriek _ ℓ c.overI).map
          (T ◁ (eqToIso (congrArg (boundedConstructibleUpperStar _ ℓ) c.overI_overG.symm) ≪≫
            boundedConstructibleUpperStarComp _ ℓ c.overI c.overG).inv.app B)) := by
  open PadicIntegersRingObj in
  rw [homMk_exceptionalProjectionMorphismOfCompactification_eq_shriekProjection ℓ E c T B]
  unfold ExchangeFormalism.shriekProjection
  refine congrArg₂ (· ≫ ·) rfl (congrArg _ (congrArg₂ (· ≫ ·) rfl ?_))
  exact congrArg (fun e : boundedConstructibleUpperStar _ ℓ f ≅
      boundedConstructibleUpperStar _ ℓ c.overG ⋙ boundedConstructibleUpperStar _ ℓ c.overI ↦
        (boundedConstructibleOpenImmersionLowerShriek _ ℓ c.overI).map (T ◁ e.inv.app B))
    (PadicIntegersRingObj.exchangeFormalism_pbComp'_compactification ℓ E c)

/-- **The reduction modulo `ℓⁿ` of the exceptional projection morphism along a
compactification**: through the comparison `etaleReductionShriekIso` of `red` with the
compactly supported direct images along `c`, the comparison of `red` with the pullback and the
tensor isomorphisms of `red`, the reduction of the exceptional projection morphism
`Rf_!(c) T ⊗ B ⟶ Rf_!(c)(T ⊗ f^* B)` is the projection map of étale sheaves along `c`. -/
theorem etaleReduction_map_exceptionalProjectionMorphismOfCompactification {f : X ⟶ Y}
    (c : Compactification f.left)
    (T : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧)
    (B : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧) :
    (etaleReduction ℓ E.val n Y).map (ObjectProperty.homMk
        (X := (PadicIntegersRingObj.boundedConstructibleLowerShriekOfCompactification ℓ E.val
          c).obj T ⊗ B)
        (Y := (PadicIntegersRingObj.boundedConstructibleLowerShriekOfCompactification ℓ E.val
          c).obj (T ⊗ (boundedConstructibleUpperStar _ ℓ f).obj B))
        (exceptionalProjectionMorphismOfCompactification _ c T.obj B.obj)) ≫
      (etaleReductionShriekIso ℓ E n c).hom.app _ ≫
      (Etale.rightDerivedLowerShriekOfCompactification
          (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n)) c).map
        ((etaleReductionTensorIso ℓ E.val n _ _).hom ≫
          (etaleReduction ℓ E.val n X).obj T ◁ (etaleReductionUpperStarIso ℓ E.val n f).hom.app B) =
    (etaleReductionTensorIso ℓ E.val n _ _).hom ≫
      (etaleReductionShriekIso ℓ E n c).hom.app T ▷ (etaleReduction ℓ E.val n Y).obj B ≫
      ((Etale.projectionMapOfCompactification
        (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n)) c).app _).app _ := by
  have hPF := homMk_exceptionalProjectionMorphismOfCompactification_eq_comp ℓ E c T B
  -- the projection maps of `Rg_*` along `c.g` and along `c.overG.left`
  have hRPMeq : Etale.rightDerivedLowerStarProjectionMap 𝐀 c.g =
      Etale.rightDerivedLowerStarProjectionMap 𝐀 c.overG.left := rfl
  have hR : (etaleReduction ℓ E.val n Y).map
        ((PadicIntegersRingObj.boundedConstructibleUpperStarLowerStarAdjunction ℓ E.val
          c.overG).projectionMorphism
            ((boundedConstructibleOpenImmersionLowerShriek _ ℓ c.overI).obj T) B) ≫
      (etaleReductionLowerStarMateIso ℓ E.val n c.overG).hom.app _ ≫
      R(Etale.lowerStar 𝐀 c.g).map
        ((etaleReductionTensorIso ℓ E.val n _ _).hom ≫
          (etaleReduction ℓ E.val n c.overObj).obj
            ((boundedConstructibleOpenImmersionLowerShriek _ ℓ c.overI).obj T) ◁
          (etaleReductionUpperStarIso ℓ E.val n c.overG).hom.app B) =
      (etaleReductionTensorIso ℓ E.val n
        ((PadicIntegersRingObj.boundedConstructibleLowerShriekOfCompactification ℓ E.val
          c).obj T) B).hom ≫
      (etaleReductionLowerStarMateIso ℓ E.val n c.overG).hom.app
          ((boundedConstructibleOpenImmersionLowerShriek _ ℓ c.overI).obj T) ▷
        (etaleReduction ℓ E.val n Y).obj B ≫
      ((Etale.rightDerivedLowerStarProjectionMap 𝐀 c.g).app _).app _ := by
    refine (etaleReduction_map_projectionMorphism ℓ E.val n c.overG
      ((boundedConstructibleOpenImmersionLowerShriek _ ℓ c.overI).obj T) B).trans ?_
    exact congrArg (fun x ↦ (etaleReductionTensorIso ℓ E.val n
        ((PadicIntegersRingObj.boundedConstructibleLowerShriekOfCompactification ℓ E.val
          c).obj T) B).hom ≫
      (etaleReductionLowerStarMateIso ℓ E.val n c.overG).hom.app
          ((boundedConstructibleOpenImmersionLowerShriek _ ℓ c.overI).obj T) ▷
        (etaleReduction ℓ E.val n Y).obj B ≫
      (x.app ((etaleReduction ℓ E.val n c.overObj).obj
        ((boundedConstructibleOpenImmersionLowerShriek _ ℓ c.overI).obj T))).app
          ((etaleReduction ℓ E.val n Y).obj B)) hRPMeq.symm
  -- the naturality of the comparison of `red` with `Rp_*`
  have hnatP : (etaleReduction ℓ E.val n Y).map
      ((PadicIntegersRingObj.boundedConstructibleLowerStar ℓ E.val c.overG).map
        (inv ((boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction _ ℓ
          c.overI).projectionComparison T ((boundedConstructibleUpperStar _ ℓ c.overG).obj B)) ≫
        (boundedConstructibleOpenImmersionLowerShriek _ ℓ c.overI).map
          (T ◁ (eqToIso (congrArg (boundedConstructibleUpperStar _ ℓ) c.overI_overG.symm) ≪≫
            boundedConstructibleUpperStarComp _ ℓ c.overI c.overG).inv.app B))) ≫
      (etaleReductionLowerStarMateIso ℓ E.val n c.overG).hom.app
        ((boundedConstructibleOpenImmersionLowerShriek _ ℓ c.overI).obj
          (T ⊗ (boundedConstructibleUpperStar _ ℓ f).obj B)) =
      (etaleReductionLowerStarMateIso ℓ E.val n c.overG).hom.app _ ≫
      R(Etale.lowerStar 𝐀 c.g).map ((etaleReduction ℓ E.val n c.overObj).map
        (inv ((boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction _ ℓ
          c.overI).projectionComparison T ((boundedConstructibleUpperStar _ ℓ c.overG).obj B)) ≫
        (boundedConstructibleOpenImmersionLowerShriek _ ℓ c.overI).map
          (T ◁ (eqToIso (congrArg (boundedConstructibleUpperStar _ ℓ) c.overI_overG.symm) ≪≫
            boundedConstructibleUpperStarComp _ ℓ c.overI c.overG).inv.app B))) :=
    (etaleReductionLowerStarMateIso ℓ E.val n c.overG).hom.naturality _
  -- the naturality of the projection map of `Rg_*`
  have hnatRPM : R(Etale.lowerStar 𝐀 c.g).map
        ((etaleReductionOpenImmersionLowerShriekIso ℓ E.val n c.overI).hom.app T) ▷
          (etaleReduction ℓ E.val n Y).obj B ≫
      ((Etale.rightDerivedLowerStarProjectionMap 𝐀 c.g).app
        ((Etale.openImmersionLowerShriek 𝐀 c.i).mapDerivedCategory.obj
          ((etaleReduction ℓ E.val n X).obj T))).app ((etaleReduction ℓ E.val n Y).obj B) =
      ((Etale.rightDerivedLowerStarProjectionMap 𝐀 c.g).app _).app _ ≫
      R(Etale.lowerStar 𝐀 c.g).map
        ((etaleReductionOpenImmersionLowerShriekIso ℓ E.val n c.overI).hom.app T ▷
          L(Etale.upperStar 𝐀 c.g).obj ((etaleReduction ℓ E.val n Y).obj B)) :=
    NatTrans.congr_app ((Etale.rightDerivedLowerStarProjectionMap 𝐀 c.g).naturality
      ((etaleReductionOpenImmersionLowerShriekIso ℓ E.val n c.overI).hom.app T))
      ((etaleReduction ℓ E.val n Y).obj B)
  rw [hPF, etaleReductionShriekIso, Functor.pasteSquareIso_hom_app,
    Functor.pasteSquareIso_hom_app, Etale.projectionMapOfCompactification_app_app,
    Etale.leftDerivedUpperStarCompactificationIso_eq, Functor.map_comp, Category.assoc,
    Category.assoc, reassoc_of% hnatP, MonoidalCategory.comp_whiskerRight, Category.assoc,
    reassoc_of% hnatRPM, ← reassoc_of% hR]
  -- identify the étale pieces along `c` with those along `c.overI` and `c.overG`
  have hOpenEq : Etale.derivedOpenImmersionLowerShriekProjectionIso 𝐀 c.i =
      Etale.derivedOpenImmersionLowerShriekProjectionIso 𝐀 c.overI.left := rfl
  have hCompEq : Etale.leftDerivedUpperStarComp 𝐀 c.i c.g f.left c.comm =
      Etale.leftDerivedUpperStarComp 𝐀 c.overI.left c.overG.left f.left
        (congrArg Over.Hom.left c.overI_overG).symm := rfl
  have hOPapp : ((Etale.derivedOpenImmersionLowerShriekProjectionIso 𝐀 c.i).inv.app
        ((etaleReduction ℓ E.val n X).obj T)).app
        (L(Etale.upperStar 𝐀 c.g).obj ((etaleReduction ℓ E.val n Y).obj B)) =
      ((Etale.derivedOpenImmersionLowerShriekProjectionIso 𝐀 c.overI.left).inv.app
        ((etaleReduction ℓ E.val n X).obj T)).app
        (L(Etale.upperStar 𝐀 c.overG.left).obj ((etaleReduction ℓ E.val n Y).obj B)) := by
    rewrite [hOpenEq]
    rfl
  have hCPapp : (Etale.leftDerivedUpperStarComp 𝐀 c.i c.g f.left c.comm).symm.hom.app
        ((etaleReduction ℓ E.val n Y).obj B) =
      (Etale.leftDerivedUpperStarComp 𝐀 c.overI.left c.overG.left f.left
        (congrArg Over.Hom.left c.overI_overG).symm).symm.hom.app
          ((etaleReduction ℓ E.val n Y).obj B) :=
    congrArg (fun e ↦ e.symm.hom.app ((etaleReduction ℓ E.val n Y).obj B)) hCompEq
  have hWR : (etaleReductionOpenImmersionLowerShriekIso ℓ E.val n c.overI).hom.app T ▷
        L(Etale.upperStar 𝐀 c.g).obj ((etaleReduction ℓ E.val n Y).obj B) =
      (etaleReductionOpenImmersionLowerShriekIso ℓ E.val n c.overI).hom.app T ▷
        L(Etale.upperStar 𝐀 c.overG.left).obj ((etaleReduction ℓ E.val n Y).obj B) := rfl
  have hRlsc {K K'} (φ : K ⟶ K') :
      (Etale.rightDerivedLowerShriekOfCompactification 𝐀 c).map φ =
      R(Etale.lowerStar 𝐀 c.g).map
        ((Etale.openImmersionLowerShriek 𝐀 c.overI.left).mapDerivedCategory.map φ) := rfl
  have hD {K K'} (φ : K ⟶ K') : (Etale.openImmersionLowerShriek 𝐀 c.i).mapDerivedCategory.map φ =
      (Etale.openImmersionLowerShriek 𝐀 c.overI.left).mapDerivedCategory.map φ := rfl
  rw [hOPapp, hCPapp, hWR, hRlsc, hD]
  have hfin := congrArg (R(Etale.lowerStar 𝐀 c.g)).map
    (etaleReduction_map_inv_projectionComparison_comp_upperStarComp ℓ E n c T B)
  simp only [Functor.map_comp, Category.assoc] at hfin ⊢
  rw [hfin]

end AlgebraicGeometry.ProEtale.CondensedRing
