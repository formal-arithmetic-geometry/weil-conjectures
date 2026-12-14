/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.OrdinaryProperUnitInverseExchange
public import WeilConjectures.AlgebraicGeometry.Ordinary.OrdinarySupportedKummerBoundarySupplement
public import WeilConjectures.AlgebraicGeometry.EtaleExactExchangeComparison
public import WeilConjectures.CategoryTheory.DerivedCategory.MapDerivedCategoryMateSingle

/-!
# The closed exchange on the constant sheaf, with cached instances

Auxiliary statements for
`AlgebraicGeometry.Etale.properExchange_inv_app_comp_supportedConstantExchange`.

The ordinary finite derived functors (`AlgebraicGeometry.Etale.ordinaryFinitePushforward`,
`AlgebraicGeometry.Etale.ordinaryFiniteSinglePullbackIso`, ...) are elaborated with the
instances cached in `AlgebraicGeometry.Etale.DerivedCategoryModule`. The comparisons are proved
here with the same cached instances, and transported to the default instances through
`AlgebraicGeometry.Etale.singleFunctorCompRightDerivedFunctorIso_eq_cached` and
`AlgebraicGeometry.Etale.singleFunctor_map_eq_cached`. Rewriting with these keeps the kernel
from comparing the two versions of the main statement component by component, which is
expensive since the instances differ only inside proofs.

## Main statements

- `AlgebraicGeometry.Etale.properExchange_inv_app_comp_supportedConstantExchange_cached`
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Etale

section CachedInstances

attribute [local instance 100000] DerivedCategoryModule.hasSheafify
  DerivedCategoryModule.isGrothendieckAbelian

/-- Cancelling an isomorphism `φ` and the image of a composite isomorphism `s ≪≫ t` against
two commutative squares. Stated for abstract categories so that the concrete instance only
compares terms at the arguments. -/
theorem _root_.CategoryTheory.Functor.map_inv_comp_inv_comp_eq_of_comp_eq
    {C E : Type*} [Category C] [Category E] (P : C ⥤ E) {x₀ x₁ x₂ : C}
    (s : x₀ ≅ x₁) (t : x₁ ≅ x₂) {y a b q₁ q₂ : E} (φ : y ≅ P.obj x₀)
    (σ₀ : P.obj x₁ ⟶ q₁) (σ : P.obj x₂ ⟶ q₂) (m : q₁ ⟶ q₂)
    (l₁ : y ⟶ a) (l₂ : a ⟶ b) (l₃ : b ⟶ q₁)
    (hρ : P.map t.hom ≫ σ = σ₀ ≫ m) (hG : φ.hom ≫ P.map s.hom ≫ σ₀ = l₁ ≫ l₂ ≫ l₃) :
    P.map (s ≪≫ t).inv ≫ φ.inv ≫ l₁ ≫ l₂ ≫ l₃ ≫ m = σ := by
  rw [← reassoc_of% hG, ← hρ, Iso.inv_hom_id_assoc, ← P.map_comp_assoc, ← P.map_comp_assoc]
  simp

/-- The exact-derived base change map of a square with closed immersions as vertical arrows is
the abelian base change map on sheaves placed in degree zero, through the single-degree
comparisons. -/
theorem exactDerivedBaseChangeMap_app_singleFunctor (A : Type (u + 1)) [CommRing A]
    {D D' T T' : Scheme.{u}} {i : D ⟶ T} {i' : D' ⟶ T'} {v : T' ⟶ T} {w : D' ⟶ D}
    [IsClosedImmersion i] [IsClosedImmersion i'] (sq : CommSq w i' i v)
    (M : Sheaf D.smallEtaleTopology (ModuleCat.{u + 1} A)) :
    (exactDerivedBaseChangeMap (ModuleCat.{u + 1} A) sq).app
        ((DerivedCategory.singleFunctor _ 0).obj M) ≫
      (lowerStar (ModuleCat.{u + 1} A) i').rightDerivedFunctor.map
        (((upperStar (ModuleCat.{u + 1} A) w).mapDerivedCategorySingleFunctor 0).hom.app M) ≫
      (lowerStar (ModuleCat.{u + 1} A) i').singleFunctorCompRightDerivedFunctorIso.hom.app
        ((upperStar (ModuleCat.{u + 1} A) w).obj M) =
    (upperStar (ModuleCat.{u + 1} A) v).mapDerivedCategory.map
        ((lowerStar (ModuleCat.{u + 1} A) i).singleFunctorCompRightDerivedFunctorIso.hom.app M) ≫
      ((upperStar (ModuleCat.{u + 1} A) v).mapDerivedCategorySingleFunctor 0).hom.app _ ≫
      (DerivedCategory.singleFunctor _ 0).map ((baseChangeMap (ModuleCat.{u + 1} A) sq).app M) :=
  Adjunction.mateEquiv_mapDerivedCategory_app_singleFunctor
    (upperStarLowerStarAdjunction (ModuleCat.{u + 1} A) i)
    (upperStarLowerStarAdjunction (ModuleCat.{u + 1} A) i')
    (squareUpperStarIso (ModuleCat.{u + 1} A) sq) M

/-- The proper exchange isomorphism is the derived base change map. -/
theorem SfP1Transport.properExchange_hom_app (A : Type (u + 1)) [CommRing A] [Finite A]
    {Y Y' Z Z' : Scheme.{u}} {g : Y ⟶ Z} {g' : Y' ⟶ Z'} {v : Y' ⟶ Y} {w : Z' ⟶ Z}
    [IsProper g] (sq : IsPullback v g' g w) (M : DerivedCategoryModule A Y) :
    (SfP1Transport.properExchange A sq).hom.app M =
      (derivedBaseChangeMap (ModuleCat.{u + 1} A) sq.toCommSq).app M := by
  simp only [SfP1Transport.properExchange, asIso_hom]

/-- The derived base change map of a square with closed immersions as vertical arrows is the
abelian base change map on sheaves placed in degree zero, through the single-degree
comparisons. -/
theorem derivedBaseChangeMap_app_singleFunctor (A : Type (u + 1)) [CommRing A]
    {D D' T T' : Scheme.{u}} {i : D ⟶ T} {i' : D' ⟶ T'} {v : T' ⟶ T} {w : D' ⟶ D}
    [IsClosedImmersion i] [IsClosedImmersion i'] (sq : CommSq w i' i v)
    (M : Sheaf D.smallEtaleTopology (ModuleCat.{u + 1} A)) :
    (derivedBaseChangeMap (ModuleCat.{u + 1} A) sq).app
        ((DerivedCategory.singleFunctor _ 0).obj M) ≫
      (ordinaryFinitePushforward A i').map ((ordinaryFiniteSinglePullbackIso A w).hom.app M) ≫
      (lowerStar (ModuleCat.{u + 1} A) i').singleFunctorCompRightDerivedFunctorIso.hom.app
        ((upperStar (ModuleCat.{u + 1} A) w).obj M) =
    (ordinaryFinitePullback A v).map
        ((lowerStar (ModuleCat.{u + 1} A) i).singleFunctorCompRightDerivedFunctorIso.hom.app M) ≫
      (ordinaryFiniteSinglePullbackIso A v).hom.app _ ≫
      (DerivedCategory.singleFunctor _ 0).map ((baseChangeMap (ModuleCat.{u + 1} A) sq).app M) := by
  have h := exactDerivedBaseChangeMap_app_singleFunctor A sq M
  rw [derivedBaseChangeMap_eq_exact]
  simp only [ordinaryFiniteSinglePullbackIso, ordinaryFiniteSingleExactPullbackIso,
    Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
    ordinaryFinitePushforward, ordinaryFinitePullback, Functor.map_comp, Category.assoc]
  have hn := (leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{u + 1} A) v).hom.naturality
    ((lowerStar (ModuleCat.{u + 1} A) i).singleFunctorCompRightDerivedFunctorIso.hom.app M)
  erw [← Functor.map_comp_assoc (lowerStar (ModuleCat.{u + 1} A) i').rightDerivedFunctor,
    Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp, reassoc_of% hn]
  exact congrArg (_ ≫ ·) h

/-- Naturality of the single-degree comparison of `R i'_*` along a map
`w^* Λ_D ⟶ Λ_{D'}` of sheaves. -/
theorem ordinaryFinitePushforward_map_comp_singleFunctorCompRightDerivedFunctorIso
    (A : Type (u + 1)) [CommRing A] {D D' T' : Scheme.{u}} (i' : D' ⟶ T')
    [IsClosedImmersion i'] (w : D' ⟶ D)
    (f : (upperStar (ModuleCat.{u + 1} A) w).obj (ordinaryFiniteConstant A D) ⟶
      ordinaryFiniteConstant A D') :
    (ordinaryFinitePushforward A i').map ((ordinaryFiniteSingleFunctor A D').map f) ≫
      (lowerStar (ModuleCat.{u + 1} A) i').singleFunctorCompRightDerivedFunctorIso.hom.app
        (ordinaryFiniteConstant A D') =
    (lowerStar (ModuleCat.{u + 1} A) i').singleFunctorCompRightDerivedFunctorIso.hom.app
        ((upperStar (ModuleCat.{u + 1} A) w).obj (ordinaryFiniteConstant A D)) ≫
      (DerivedCategory.singleFunctor _ 0).map ((lowerStar (ModuleCat.{u + 1} A) i').map f) :=
  (lowerStar (ModuleCat.{u + 1} A) i').singleFunctorCompRightDerivedFunctorIso.hom.naturality f

/-- `derivedBaseChangeMap_app_singleFunctor` on the constant sheaf, for the proper exchange
isomorphism. -/
theorem properExchange_hom_app_ordinaryFiniteUnit (A : Type (u + 1)) [CommRing A]
    [Finite A] {D D' T T' : Scheme.{u}} {i : D ⟶ T} {i' : D' ⟶ T'} {v : T' ⟶ T} {w : D' ⟶ D}
    [IsClosedImmersion i] [IsClosedImmersion i'] (sq : IsPullback w i' i v) :
    (SfP1Transport.properExchange A sq).hom.app (ordinaryFiniteUnit A D) ≫
      (ordinaryFinitePushforward A i').map
        ((ordinaryFiniteSinglePullbackIso A w).hom.app (ordinaryFiniteConstant A D)) ≫
      (lowerStar (ModuleCat.{u + 1} A) i').singleFunctorCompRightDerivedFunctorIso.hom.app
        ((upperStar (ModuleCat.{u + 1} A) w).obj (ordinaryFiniteConstant A D)) =
    (ordinaryFinitePullback A v).map
        ((lowerStar (ModuleCat.{u + 1} A) i).singleFunctorCompRightDerivedFunctorIso.hom.app
          (ordinaryFiniteConstant A D)) ≫
      (ordinaryFiniteSinglePullbackIso A v).hom.app _ ≫
      (DerivedCategory.singleFunctor _ 0).map
        ((baseChangeMap (ModuleCat.{u + 1} A) sq.toCommSq).app (ordinaryFiniteConstant A D)) := by
  rw [SfP1Transport.properExchange_hom_app A sq]
  exact derivedBaseChangeMap_app_singleFunctor A sq.toCommSq (ordinaryFiniteConstant A D)

/-- The comparison `(-)[0] ⋙ R i_* ≅ i_* ⋙ (-)[0]` for étale sheaves of `A`-modules, with the
instances cached in `DerivedCategoryModule`. -/
noncomputable abbrev cachedSingleFunctorCompRightDerivedFunctorIso (A : Type (u + 1))
    [CommRing A] {X Y : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i] :=
  (lowerStar (ModuleCat.{u + 1} A) i).singleFunctorCompRightDerivedFunctorIso

/-- The embedding `(-)[0]` of étale sheaves of `A`-modules into the derived category, with the
instances cached in `DerivedCategoryModule`. -/
noncomputable abbrev cachedSingleFunctor (A : Type (u + 1)) [CommRing A] (X : Scheme.{u}) :=
  DerivedCategory.singleFunctor (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} A)) 0

/-- `properExchange_inv_app_comp_supportedConstantExchange`, elaborated with the instances
cached in `DerivedCategoryModule`. -/
theorem properExchange_inv_app_comp_supportedConstantExchange_cached (A : Type (u + 1))
    [CommRing A] [Finite A] {D D' T T' : Scheme.{u}} {i : D ⟶ T} {i' : D' ⟶ T'} {v : T' ⟶ T}
    {w : D' ⟶ D} [IsClosedImmersion i] [IsClosedImmersion i'] (sq : IsPullback w i' i v) :
    (ordinaryFinitePushforward A i').map (ordinaryFiniteUnitPullback A w).inv ≫
        (SfP1Transport.properExchange A sq).inv.app (ordinaryFiniteUnit A D) ≫
        (ordinaryFinitePullback A v).map
          ((cachedSingleFunctorCompRightDerivedFunctorIso A i).hom.app
            (ordinaryFiniteConstant A D)) ≫
        (ordinaryFiniteSinglePullbackIso A v).hom.app _ ≫
        (cachedSingleFunctor A T').map (supportedConstantExchange A i i' v w sq.toCommSq) =
      (cachedSingleFunctorCompRightDerivedFunctorIso A i').hom.app
        (ordinaryFiniteConstant A D') := by
  rw [ordinaryFiniteUnitPullback_eq, supportedConstantExchange, Functor.map_comp]
  exact Functor.map_inv_comp_inv_comp_eq_of_comp_eq (ordinaryFinitePushforward A i') _ _
    ((SfP1Transport.properExchange A sq).app (ordinaryFiniteUnit A D)) _ _ _ _ _ _
    (ordinaryFinitePushforward_map_comp_singleFunctorCompRightDerivedFunctorIso A i' w _)
    (properExchange_hom_app_ordinaryFiniteUnit A sq)

end CachedInstances

/-- The comparison `(-)[0] ⋙ R i_* ≅ i_* ⋙ (-)[0]` with the default instances is the one with
the cached instances. -/
theorem singleFunctorCompRightDerivedFunctorIso_eq_cached (A : Type (u + 1)) [CommRing A]
    {X Y : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i] :
    (lowerStar (ModuleCat.{u + 1} A) i).singleFunctorCompRightDerivedFunctorIso =
      cachedSingleFunctorCompRightDerivedFunctorIso A i :=
  rfl

/-- The embedding `(-)[0]` with the default instances is the one with the cached instances. -/
theorem singleFunctor_map_eq_cached (A : Type (u + 1)) [CommRing A] {X : Scheme.{u}}
    {M N : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} A)} (f : M ⟶ N) :
    (DerivedCategory.singleFunctor (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} A)) 0).map f =
      (cachedSingleFunctor A X).map f :=
  rfl

end AlgebraicGeometry.Etale
