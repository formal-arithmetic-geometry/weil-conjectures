/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.DiagonalTrace.Finite.Ordinary.FiniteOrdinaryEtaleCoordinates
public import WeilConjectures.AlgebraicGeometry.Etale.Origin.EtaleOriginPushforwardComparison
public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelPullbackRealization
public import WeilConjectures.CategoryTheory.DerivedCategory.MapDerivedCategorySquareSingle
public import WeilConjectures.Tactic.TransportExact

/-!
# The étale unit comparison and the pullback of coefficient coordinates

Let `Λ = O_E/ℓ^{n+1}`, let `C` be the comparison from étale to pro-étale constant coefficients
(`AlgebraicGeometry.ProEtale.finiteCoefficientIntrinsicDerivedComparison`) and let `f : X ⟶ Y`.
Coefficient coordinates on `X` and `Y` identify `C(𝟙)` with the level `n` coefficient sheaves `Λ_X`
and `Λ_Y` placed in degree zero (`AlgebraicGeometry.ProEtale.DiagonalTrace.levelUnitCoordinateIso`).
Through these identifications and the commutation `Lf^* C ≅ C Lf^*` of `C` with the derived
pullbacks, the unit comparison `η : Lf^* 𝟙 ⟶ 𝟙` of the monoidal étale derived pullback is the
canonical identification `Lf^* Λ_Y ≅ Λ_X`
(`AlgebraicGeometry.ProEtale.SpTowerClasses.levelUnitPullIso`).

## Main definitions

* `AlgebraicGeometry.ProEtale.finiteCoefficientIntrinsicComparisonPullbackIso`: the commutation
  `f^* ⋙ Φ_X ≅ Φ_Y ⋙ f^*` of the underived comparison `Φ` with the pullbacks.

## Main statements

* `DiagonalTrace.map_levelUnitCoordinateIso_inv_comp_η_comp_levelUnitCoordinateIso`:
  the unit comparison of the étale derived pullback is the canonical identification
  `Lf^* Λ_Y ≅ Λ_X`.

## Implementation details

Both sides are maps `Lf^* Λ_Y[0] ⟶ Λ_X[0]` between objects placed in degree zero. The derived
commutation of `C` with the pullbacks is induced in degree zero by the underived commutation
(`CategoryTheory.Functor.derivedPastedSquareIso_hom_app_singleFunctor`), so the statement reduces
to an equality of maps of sheaves `f^* Λ_Y ⟶ Λ_X`
(`CategoryTheory.Functor.map_singleIso_inv_comp_inv_app_comp_map_comp_singleIso_hom`). Such a map
is determined by the image of the section `1` under its adjoint
(`AlgebraicGeometry.ProEtale.SpTowerClasses.finiteUnit_ext_of_one`), and every map of the
composite sends `1` to `1`. The diagram chases in derived categories are proved for abstract
functors and then instantiated. The étale unit comparison is matched with the library lemma by
`transport_exact`, since the two are spelled with different instances of the étale categories.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite

open scoped CategoryTheory.Functor

namespace CategoryTheory.Functor

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

section Single

variable {C D E : Type*} [Category C] [Category D] [Category E] [Abelian C] [Abelian D]
  [Abelian E] [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory E]

/-- On an object placed in degree zero, the inverse of the isomorphism `D(F) ≅ D(G)` induced by
`e : F ≅ G` is `e⁻¹` placed in degree zero. -/
@[reassoc]
lemma mapDerivedCategoryNatIso_inv_app_singleFunctor {F G : C ⥤ D} [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] (e : F ≅ G) (X : C) :
    (mapDerivedCategoryNatIso e).inv.app ((DerivedCategory.singleFunctor C 0).obj X) ≫
        (F.mapDerivedCategorySingleFunctor 0).hom.app X =
      (G.mapDerivedCategorySingleFunctor 0).hom.app X ≫
        (DerivedCategory.singleFunctor D 0).map (e.inv.app X) := by
  rw [← cancel_epi ((mapDerivedCategoryNatIso e).hom.app _), Iso.hom_inv_id_app_assoc,
    reassoc_of% (mapDerivedCategoryNatIso_hom_app_singleFunctor e X), ← Functor.map_comp,
    Iso.hom_inv_id_app, Functor.map_id, Category.comp_id]

end Single

section Square

variable {A₁ A₂ B₁ B₂ E₁ E₂ : Type*} [Category A₁] [Category A₂] [Category B₁] [Category B₂]
  [Category E₁] [Category E₂] {_ : Abelian A₁} {_ : Abelian A₂} {_ : Abelian B₁}
  {_ : Abelian B₂} {_ : Abelian E₁} {_ : Abelian E₂} {_ : HasDerivedCategory A₁}
  {_ : HasDerivedCategory A₂} {_ : HasDerivedCategory B₁} {_ : HasDerivedCategory B₂}
  {_ : HasDerivedCategory E₁} {_ : HasDerivedCategory E₂}
  {pe : A₁ ⥤ A₂} {ν₁ : A₁ ⥤ B₁} {ν₂ : A₂ ⥤ B₂} {pb : B₁ ⥤ B₂} {ρ₁ : B₁ ⥤ E₁} {ρ₂ : B₂ ⥤ E₂}
  {s p : E₁ ⥤ E₂}
  [pe.Additive] [PreservesFiniteLimits pe] [PreservesFiniteColimits pe]
  [ν₁.Additive] [PreservesFiniteLimits ν₁] [PreservesFiniteColimits ν₁]
  [ν₂.Additive] [PreservesFiniteLimits ν₂] [PreservesFiniteColimits ν₂]
  [pb.Additive] [PreservesFiniteLimits pb] [PreservesFiniteColimits pb]
  [ρ₁.Additive] [PreservesFiniteLimits ρ₁] [PreservesFiniteColimits ρ₁]
  [ρ₂.Additive] [PreservesFiniteLimits ρ₂] [PreservesFiniteColimits ρ₂]
  [s.Additive] [PreservesFiniteLimits s] [PreservesFiniteColimits s]
  [p.Additive] [PreservesFiniteLimits p] [PreservesFiniteColimits p]

/-- The pasting `Le ⋙ D(ν₂ ⋙ ρ₂) ≅ D(ν₁ ⋙ ρ₁) ⋙ D(p)` of the derived squares induced by
`c : ν₁ ⋙ pb ≅ pe ⋙ ν₂`, `e : pb ⋙ ρ₂ ≅ ρ₁ ⋙ s` and `o : p ≅ s`, where `Le` and `Lb` are
functors identified with `D(pe)` and `D(pb)`. -/
def derivedPastedSquareIso (Le : DerivedCategory A₁ ⥤ DerivedCategory A₂)
    (ιe : Le ≅ pe.mapDerivedCategory) (Lb : DerivedCategory B₁ ⥤ DerivedCategory B₂)
    (ιb : Lb ≅ pb.mapDerivedCategory) (c : ν₁ ⋙ pb ≅ pe ⋙ ν₂) (e : pb ⋙ ρ₂ ≅ ρ₁ ⋙ s)
    (o : p ≅ s) :
    Le ⋙ (ν₂ ⋙ ρ₂).mapDerivedCategory ≅ (ν₁ ⋙ ρ₁).mapDerivedCategory ⋙ p.mapDerivedCategory :=
  isoWhiskerLeft _ (mapDerivedCategoryCompIso _ _).symm ≪≫
    (associator _ _ _).symm ≪≫
    isoWhiskerRight (isoWhiskerLeft _ ιb ≪≫ mapDerivedCategoryCompIso _ _ ≪≫
      mapDerivedCategoryNatIso c ≪≫ (mapDerivedCategoryCompIso _ _).symm ≪≫
      isoWhiskerRight ιe.symm _).symm _ ≪≫
    associator _ _ _ ≪≫
    isoWhiskerLeft _ (isoWhiskerRight ιb _ ≪≫ mapDerivedCategorySquareIso e) ≪≫
    (associator _ _ _).symm ≪≫
    isoWhiskerRight (mapDerivedCategoryCompIso _ _) _ ≪≫
    isoWhiskerLeft _ (mapDerivedCategoryNatIso o).symm

/-- The pasting `pe ⋙ ν₂ ⋙ ρ₂ ≅ (ν₁ ⋙ ρ₁) ⋙ p` of the squares `c : ν₁ ⋙ pb ≅ pe ⋙ ν₂`,
`e : pb ⋙ ρ₂ ≅ ρ₁ ⋙ s` and `o : p ≅ s`. -/
def pastedSquareIso (c : ν₁ ⋙ pb ≅ pe ⋙ ν₂) (e : pb ⋙ ρ₂ ≅ ρ₁ ⋙ s) (o : p ≅ s) :
    pe ⋙ ν₂ ⋙ ρ₂ ≅ (ν₁ ⋙ ρ₁) ⋙ p :=
  (associator _ _ _).symm ≪≫ isoWhiskerRight c.symm _ ≪≫ associator _ _ _ ≪≫
    isoWhiskerLeft _ e ≪≫ (associator _ _ _).symm ≪≫ isoWhiskerLeft _ o.symm

/-- On objects placed in degree zero, the pasting of derived squares `derivedPastedSquareIso` is
the pasting of the underived squares `pastedSquareIso` placed in degree zero. -/
lemma derivedPastedSquareIso_hom_app_singleFunctor
    (Le : DerivedCategory A₁ ⥤ DerivedCategory A₂) (ιe : Le ≅ pe.mapDerivedCategory)
    (Lb : DerivedCategory B₁ ⥤ DerivedCategory B₂) (ιb : Lb ≅ pb.mapDerivedCategory)
    (c : ν₁ ⋙ pb ≅ pe ⋙ ν₂) (e : pb ⋙ ρ₂ ≅ ρ₁ ⋙ s) (o : p ≅ s) (X : A₁) :
    (derivedPastedSquareIso Le ιe Lb ιb c e o).hom.app
        ((DerivedCategory.singleFunctor A₁ 0).obj X) ≫
      p.mapDerivedCategory.map (((ν₁ ⋙ ρ₁).mapDerivedCategorySingleFunctor 0).hom.app X) ≫
      (p.mapDerivedCategorySingleFunctor 0).hom.app ((ν₁ ⋙ ρ₁).obj X) =
    (ν₂ ⋙ ρ₂).mapDerivedCategory.map
        (ιe.hom.app _ ≫ (pe.mapDerivedCategorySingleFunctor 0).hom.app X) ≫
      ((ν₂ ⋙ ρ₂).mapDerivedCategorySingleFunctor 0).hom.app (pe.obj X) ≫
      (DerivedCategory.singleFunctor E₂ 0).map ((pastedSquareIso c e o).hom.app X) := by
  simp only [derivedPastedSquareIso, pastedSquareIso, Iso.trans_hom, NatTrans.comp_app,
    isoWhiskerLeft_hom, isoWhiskerRight_hom, Iso.symm_hom, Iso.symm_inv, Iso.trans_inv,
    whiskerLeft_app, whiskerRight_app, associator_hom_app, associator_inv_app,
    Category.id_comp, Category.assoc, isoWhiskerLeft_inv, isoWhiskerRight_inv, Functor.map_comp]
  rw [← (mapDerivedCategoryNatIso o).inv.naturality_assoc]
  erw [mapDerivedCategoryNatIso_inv_app_singleFunctor]
  rw [← Functor.map_comp_assoc (mapDerivedCategory s),
    mapDerivedCategoryCompIso_hom_app_comp_mapDerivedCategorySingleFunctor_hom_app,
    Functor.map_comp, Category.assoc]
  erw [← (mapDerivedCategoryCompIso ρ₁ s).inv.naturality_assoc,
    reassoc_of% (mapDerivedCategoryCompIso_hom_app_singleFunctor ρ₁ s (ν₁.obj X))]
  erw [← (mapDerivedCategoryNatIso e).hom.naturality_assoc,
    reassoc_of% (mapDerivedCategoryNatIso_hom_app_singleFunctor e (ν₁.obj X))]
  erw [← (mapDerivedCategoryCompIso pb ρ₂).hom.naturality_assoc,
    mapDerivedCategoryCompIso_hom_app_comp_mapDerivedCategorySingleFunctor_hom_app_assoc]
  rw [← Functor.map_comp_assoc (mapDerivedCategory ρ₂) (ιb.inv.app _), Iso.inv_hom_id_app,
    Functor.map_id, Category.id_comp]
  simp only [Functor.comp_map]
  simp only [← Functor.map_comp_assoc]
  rw [mapDerivedCategoryCompIso_hom_app_singleFunctor ν₁ pb X,
    mapDerivedCategoryNatIso_inv_app_singleFunctor,
    mapDerivedCategoryCompIso_hom_app_comp_mapDerivedCategorySingleFunctor_hom_app_assoc]
  simp only [Functor.map_comp, Category.assoc]
  erw [(ρ₂.mapDerivedCategorySingleFunctor 0).hom.naturality_assoc]
  erw [← (mapDerivedCategoryCompIso ν₂ ρ₂).inv.naturality_assoc,
    ← (mapDerivedCategoryCompIso ν₂ ρ₂).inv.naturality_assoc,
    reassoc_of% (mapDerivedCategoryCompIso_hom_app_singleFunctor ν₂ ρ₂ (pe.obj X))]
  rfl

end Square

section Unit

variable {A₁ A₂ E₁ E₂ : Type*} [Category A₁] [Category A₂] [Category E₁] [Category E₂]
  {instA₁ : Abelian A₁} {instA₂ : Abelian A₂} {_ : Abelian E₁} {_ : Abelian E₂}
  {hA₁ : HasDerivedCategory A₁} {hA₂ : HasDerivedCategory A₂} {_ : HasDerivedCategory E₁}
  {_ : HasDerivedCategory E₂}
  {pe : A₁ ⥤ A₂} {Φ₁ : A₁ ⥤ E₁} {Φ₂ : A₂ ⥤ E₂} {p : E₁ ⥤ E₂}
  [pe.Additive] [PreservesFiniteLimits pe] [PreservesFiniteColimits pe]
  [Φ₁.Additive] [PreservesFiniteLimits Φ₁] [PreservesFiniteColimits Φ₁]
  [Φ₂.Additive] [PreservesFiniteLimits Φ₂] [PreservesFiniteColimits Φ₂]
  [p.Additive] [PreservesFiniteLimits p] [PreservesFiniteColimits p]

/-- Let `πD : Le ⋙ D(Φ₂) ≅ D(Φ₁) ⋙ D(p)` be induced in degree zero by `π : pe ⋙ Φ₂ ≅ Φ₁ ⋙ p`,
where `Le ≅ D(pe)`. Let `η : Le O₁ ⟶ O₂` be induced in degree zero by `c₀ : pe I₁ ⟶ I₂` through
`s₁ : I₁[0] ≅ O₁` and `s₂ : I₂[0] ≅ O₂`. Then, through `Φᵢ Iᵢ ≅ aᵢ`, the map
`Lp (Φ₁ O₁) ⟶ Φ₂ O₂` given by `πD` and `η` is `p a₁ ≅ p (Φ₁ I₁) ⟶ Φ₂ (pe I₁) ⟶ Φ₂ I₂ ≅ a₂`
placed in degree zero. -/
lemma map_singleIso_inv_comp_inv_app_comp_map_comp_singleIso_hom
    (Le : DerivedCategory A₁ ⥤ DerivedCategory A₂) (ιe : Le ≅ pe.mapDerivedCategory)
    (πD : Le ⋙ Φ₂.mapDerivedCategory ≅ Φ₁.mapDerivedCategory ⋙ p.mapDerivedCategory)
    (π : pe ⋙ Φ₂ ≅ Φ₁ ⋙ p)
    (hπ : ∀ X : A₁, πD.hom.app ((DerivedCategory.singleFunctor A₁ 0).obj X) ≫
        p.mapDerivedCategory.map ((Φ₁.mapDerivedCategorySingleFunctor 0).hom.app X) ≫
        (p.mapDerivedCategorySingleFunctor 0).hom.app (Φ₁.obj X) =
      Φ₂.mapDerivedCategory.map (ιe.hom.app _ ≫ (pe.mapDerivedCategorySingleFunctor 0).hom.app X) ≫
        (Φ₂.mapDerivedCategorySingleFunctor 0).hom.app (pe.obj X) ≫
        (DerivedCategory.singleFunctor E₂ 0).map (π.hom.app X))
    {O₁ : DerivedCategory A₁} {O₂ : DerivedCategory A₂} {I₁ : A₁} {I₂ : A₂} {a₁ : E₁} {a₂ : E₂}
    (s₁ : (DerivedCategory.singleFunctor A₁ 0).obj I₁ ≅ O₁)
    (s₂ : (DerivedCategory.singleFunctor A₂ 0).obj I₂ ≅ O₂)
    (u₁ : Φ₁.obj I₁ ≅ a₁) (u₂ : Φ₂.obj I₂ ≅ a₂) (η : Le.obj O₁ ⟶ O₂) (c₀ : pe.obj I₁ ⟶ I₂)
    (hη : Le.map s₁.hom ≫ η ≫ s₂.inv = ιe.hom.app _ ≫
      (pe.mapDerivedCategorySingleFunctor 0).hom.app I₁ ≫
        (DerivedCategory.singleFunctor A₂ 0).map c₀)
    {d : p.obj a₁ ⟶ a₂} (hd : p.map u₁.inv ≫ π.inv.app I₁ ≫ Φ₂.map c₀ ≫ u₂.hom = d) :
    p.mapDerivedCategory.map (Φ₁.mapDerivedCategory.mapIso s₁.symm ≪≫
        (Φ₁.mapDerivedCategorySingleFunctor 0).app I₁ ≪≫
        (DerivedCategory.singleFunctor E₁ 0).mapIso u₁).inv ≫
      πD.inv.app O₁ ≫ Φ₂.mapDerivedCategory.map η ≫
      (Φ₂.mapDerivedCategory.mapIso s₂.symm ≪≫ (Φ₂.mapDerivedCategorySingleFunctor 0).app I₂ ≪≫
        (DerivedCategory.singleFunctor E₂ 0).mapIso u₂).hom =
    (p.mapDerivedCategorySingleFunctor 0).hom.app a₁ ≫
      (DerivedCategory.singleFunctor E₂ 0).map d := by
  subst hd
  have hπ' : πD.inv.app ((DerivedCategory.singleFunctor A₁ 0).obj I₁) ≫
      Φ₂.mapDerivedCategory.map
        (ιe.hom.app _ ≫ (pe.mapDerivedCategorySingleFunctor 0).hom.app I₁) ≫
        (Φ₂.mapDerivedCategorySingleFunctor 0).hom.app (pe.obj I₁) =
      p.mapDerivedCategory.map ((Φ₁.mapDerivedCategorySingleFunctor 0).hom.app I₁) ≫
        (p.mapDerivedCategorySingleFunctor 0).hom.app (Φ₁.obj I₁) ≫
        (DerivedCategory.singleFunctor E₂ 0).map (π.inv.app I₁) := by
    rw [← cancel_epi (πD.hom.app _), Iso.hom_inv_id_app_assoc, reassoc_of% (hπ I₁),
      ← Functor.map_comp, Iso.hom_inv_id_app]
    simp
  simp only [Iso.trans_inv, Iso.trans_hom, Functor.mapIso_inv, Functor.mapIso_hom, Iso.symm_inv,
    Iso.symm_hom, Iso.app_inv, Iso.app_hom, Functor.map_comp, Category.assoc]
  erw [πD.inv.naturality_assoc]
  simp only [Functor.comp_map, ← Functor.map_comp_assoc (Φ₂.mapDerivedCategory)]
  rw [hη, ← Category.assoc (ιe.hom.app _),
    Functor.map_comp (Φ₂.mapDerivedCategory) (ιe.hom.app _ ≫ _), Category.assoc]
  erw [(Φ₂.mapDerivedCategorySingleFunctor 0).hom.naturality_assoc]
  rw [reassoc_of% hπ', ← Functor.map_comp_assoc (p.mapDerivedCategory) _
    ((Φ₁.mapDerivedCategorySingleFunctor 0).hom.app I₁), Iso.inv_hom_id_app]
  erw [Functor.map_id, Category.id_comp]
  erw [(p.mapDerivedCategorySingleFunctor 0).hom.naturality_assoc]
  rfl

end Unit

section Pullback

variable {S₁ S₂ M₁ M₂ : Type*} [Category S₁] [Category S₂] [Category M₁] [Category M₂]
  {_ : Abelian S₁} {_ : Abelian S₂} {_ : Abelian M₁} {_ : Abelian M₂}
  {_ : HasDerivedCategory S₁} {_ : HasDerivedCategory S₂} {_ : HasDerivedCategory M₁}
  {_ : HasDerivedCategory M₂} {ev₁ : S₁ ⥤ M₁} {ev₂ : S₂ ⥤ M₂} {p : M₁ ⥤ M₂}
  [ev₁.Additive] [PreservesFiniteLimits ev₁] [PreservesFiniteColimits ev₁]
  [ev₂.Additive] [PreservesFiniteLimits ev₂] [PreservesFiniteColimits ev₂]
  [p.Additive] [PreservesFiniteLimits p] [PreservesFiniteColimits p]

/-- The isomorphism `D(p) (D(ev₁) c₁[0]) ≅ D(ev₂) c₂[0]` induced in degree zero by
`φ : p (ev₁ c₁) ≅ ev₂ c₂` is `φ` placed in degree zero. -/
lemma map_inv_app_comp_singleIso_hom_comp_hom_app {c₁ : S₁} {c₂ : S₂}
    (φ : p.obj (ev₁.obj c₁) ≅ ev₂.obj c₂) :
    p.mapDerivedCategory.map ((ev₁.mapDerivedCategorySingleFunctor 0).inv.app c₁) ≫
      (p.mapDerivedCategory.mapIso ((ev₁.mapDerivedCategorySingleFunctor 0).app c₁) ≪≫
        (p.mapDerivedCategorySingleFunctor 0).app (ev₁.obj c₁) ≪≫
        (DerivedCategory.singleFunctor M₂ 0).mapIso φ ≪≫
        ((ev₂.mapDerivedCategorySingleFunctor 0).app c₂).symm).hom ≫
      (ev₂.mapDerivedCategorySingleFunctor 0).hom.app c₂ =
    (p.mapDerivedCategorySingleFunctor 0).hom.app (ev₁.obj c₁) ≫
      (DerivedCategory.singleFunctor M₂ 0).map φ.hom := by
  simp

end Pullback

end CategoryTheory.Functor

namespace SheafOfModules

variable {C D : Type*} [Category C] [Category D] {J : GrothendieckTopology C}
  {K : GrothendieckTopology D} (F : C ⥤ D) [F.IsContinuous J K]

/-- If the ring `S` is the pushforward of the ring `R`, the unit module of `S` is the pushforward
of the unit module of `R`. -/
noncomputable def unitIsoPushforwardOfEq {R : Sheaf K RingCat.{u}} {S : Sheaf J RingCat.{u}}
    (e : S = (F.sheafPushforwardContinuous RingCat.{u} J K).obj R) :
    unit S ≅ (pushforward (F := F) (eqToHom e)).obj (unit R) := by
  subst e
  exact Iso.refl _

/-- The identification `unitIsoPushforwardOfEq` is the identity on sections. -/
theorem unitIsoPushforwardOfEq_hom_app {R : Sheaf K RingCat.{u}} {S : Sheaf J RingCat.{u}}
    (e : S = (F.sheafPushforwardContinuous RingCat.{u} J K).obj R) (U : Cᵒᵖ)
    (x : S.obj.obj U) :
    HEq ((unitIsoPushforwardOfEq F e).hom.val.app U x) x := by
  subst e
  rfl

end SheafOfModules

namespace AlgebraicGeometry.Etale

variable (B : Type*) [Category.{u + 1} B] [Abelian B]
  [IsGrothendieckAbelian.{u + 1} B] [MonoidalCategory B] [MonoidalPreadditive B]
  [SymmetricCategory B] [MonoidalClosed B] [Abelian.HasFunctorialFlatResolution B]
  [UpperStarPreservesFlat B]

attribute [local instance] leftDerivedUpperStarMonoidal in
/-- Through the identifications `𝟙[0] ≅ 𝟙`, the unit comparison `Lf^* 𝟙 ⟶ 𝟙` of the monoidal
derived pullback is the unit comparison `f^* 𝟙 ⟶ 𝟙` of the pullback of sheaves placed in degree
zero. -/
theorem map_singleFunctorObjUnitIso_hom_comp_η_comp_inv {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (L(upperStar B f)).map (singleFunctorObjUnitIso B Y).hom ≫
        Functor.OplaxMonoidal.η (L(upperStar B f)) ≫ (singleFunctorObjUnitIso B X).inv =
      (leftDerivedUpperStarIsoMapDerivedCategory B f).hom.app _ ≫
        ((upperStar B f).mapDerivedCategorySingleFunctor 0).hom.app _ ≫
        (DerivedCategory.singleFunctor _ 0).map
          ((Scheme.upperStarConstantSheafIso B f).hom.app (𝟙_ B)) := by
  have h₁ : Functor.OplaxMonoidal.η (L(upperStar B f)) = (leftDerivedUpperStarUnitIso B f).hom :=
    leftDerivedUpperStarOplaxMonoidal_η B f
  rw [h₁, reassoc_of% (pullback_singleUnit_hom B f), Iso.hom_inv_id, Category.comp_id]
  rfl

variable (Λ : Type (u + 1)) [CommRing Λ]

/-- The unit comparison `f^* 𝟙 ⟶ 𝟙` of the pullback of étale sheaves sends the image under the
unit of `f^* ⊣ f_*` of the constant section `a` of `𝟙` to the constant section `a`. -/
theorem upperStar_η_app_unit_app_ε {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Etale) (a : Λ) :
    (Functor.OplaxMonoidal.η (upperStar (ModuleCat.{u + 1} Λ) f)).hom.app
        (op ((MorphismProperty.Over.pullback @Etale ⊤ f).obj U))
      (((upperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) f).unit.app (𝟙_ _)).hom.app (op U)
        ((Functor.LaxMonoidal.ε (sheafToPresheaf Y.smallEtaleTopology
          (ModuleCat.{u + 1} Λ))).app (op U) a)) =
    (Functor.LaxMonoidal.ε (sheafToPresheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))).app
      (op ((MorphismProperty.Over.pullback @Etale ⊤ f).obj U)) a := by
  have : (MorphismProperty.Over.pullback @Etale ⊤ f).IsContinuous
      Y.smallEtaleTopology X.smallEtaleTopology := isContinuous_overPullback f
  have h := upperStarLowerStarAdjunction_homEquiv_η (ModuleCat.{u + 1} Λ) f
  rw [Adjunction.homEquiv_unit] at h
  refine (ConcreteCategory.congr_hom (congrArg (fun φ ↦ φ.hom.app (op U)) h)
    ((Functor.LaxMonoidal.ε (sheafToPresheaf Y.smallEtaleTopology
      (ModuleCat.{u + 1} Λ))).app (op U) a)).trans ?_
  exact ConcreteCategory.congr_hom
    (Functor.ε_sheafToPresheaf_app_comp_ε_sheafPushforwardContinuous_app
      (MorphismProperty.Over.pullback @Etale ⊤ f) (ModuleCat.{u + 1} Λ) Y.smallEtaleTopology
      X.smallEtaleTopology (op U)) a

end AlgebraicGeometry.Etale

namespace AlgebraicGeometry.ProEtale

open Scheme

variable (Λ : Type (u + 1)) [CommRing Λ]

/-- The commutation `g^* ν_Y^* ≅ ν_Z^* g^*` of the comparison with the pullbacks is compatible with
the units of the adjunctions `g^* ⊣ g_*` and `ν^* ⊣ ν_*`. -/
theorem comparisonUpperStarUpperStarIso_unit {Z Y : Scheme.{u}} (g : Z ⟶ Y)
    (M : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)) :
    (comparisonAdjunction (ModuleCat.{u + 1} Λ) Y).unit.app M ≫
      (comparisonLowerStar (ModuleCat.{u + 1} Λ) Y).map
        ((ProEtale.upperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) g).unit.app _ ≫
        (ProEtale.lowerStar (ModuleCat.{u + 1} Λ) g).map
          ((comparisonUpperStarUpperStarIso (ModuleCat.{u + 1} Λ) g).hom.app M)) =
    (Etale.upperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) g).unit.app M ≫
      (Etale.lowerStar (ModuleCat.{u + 1} Λ) g).map
        ((comparisonAdjunction (ModuleCat.{u + 1} Λ) Z).unit.app _) := by
  have h := unit_conjugateEquiv_symm
    ((Etale.upperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) g).comp
      (comparisonAdjunction (ModuleCat.{u + 1} Λ) Z))
    ((comparisonAdjunction (ModuleCat.{u + 1} Λ) Y).comp
      (ProEtale.upperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) g))
    (lowerStarComparisonLowerStarIso (ModuleCat.{u + 1} Λ) g).symm.hom M
  simp only [Adjunction.comp_unit_app, Functor.map_comp, Category.assoc] at h ⊢
  exact h.symm

variable (A : Type u) [CommRing A] [Finite A]

/-- The commutation `f^* ⋙ Φ_X ≅ Φ_Y ⋙ f^*` of the comparison `Φ` from étale sheaves to pro-étale
sheaves of modules over the constant ring with the pullbacks: the pasting of the commutation of
`ν^*` with the pullbacks, of the realization square of the pullback and of the identification of
the two pro-étale pullbacks. -/
def finiteCoefficientIntrinsicComparisonPullbackIso {Z Y : Scheme.{u}} (g : Z ⟶ Y) :
    Etale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) g ⋙
        finiteCoefficientIntrinsicComparison Z A ≅
      finiteCoefficientIntrinsicComparison Y A ⋙ proEtaleConstantRingPullback A g :=
  Functor.pastedSquareIso (comparisonUpperStarUpperStarIso _ g)
    ((sfIntrinsicModuleEquivalence Y A).funInvIdAssoc
      (upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) g ⋙
        (sfIntrinsicModuleEquivalence Z A).functor)).symm (openSquarePullbackModel A g)

/-- The inverse of `finiteCoefficientIntrinsicComparisonPullbackIso` is the realization square of
the pullback followed by the realization of the commutation of `ν^*` with the pullbacks. -/
theorem finiteCoefficientIntrinsicComparisonPullbackIso_inv_app {X Y : Scheme.{u}} (f : X ⟶ Y)
    (M : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) :
    (finiteCoefficientIntrinsicComparisonPullbackIso A f).inv.app M =
      (pullbackRealizationIso A f).hom.app
          ((comparisonUpperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) Y).obj M) ≫
        (sfIntrinsicModuleEquivalence X A).functor.map
          ((comparisonUpperStarUpperStarIso (ModuleCat.{u + 1} (ULift.{u + 1} A)) f).hom.app
            M) := by
  simp [finiteCoefficientIntrinsicComparisonPullbackIso, Functor.pastedSquareIso,
    pullbackRealizationIso]
  rfl

/-- The inverse of `finiteCoefficientIntrinsicComparisonPullbackIso` sends the image under the
unit of the constant-ring pullback of the comparison of a section `s` to the comparison of the
image of `s` under the unit of the étale pullback. -/
theorem finiteCoefficientIntrinsicComparisonPullbackIso_inv_app_unit {X Y : Scheme.{u}}
    (f : X ⟶ Y) (M : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} (ULift.{u + 1, u} A)))
    (U : Y.Etale) (s : M.obj.obj (op U)) (W : Y.ProEt) (g : W ⟶ (toProEt Y).obj U) :
    ((finiteCoefficientIntrinsicComparisonPullbackIso A f).inv.app M).val.app
        (op ((proEtaleBaseChange f).obj W))
      (((proEtaleConstantRingAdjunction A f).unit.app
        ((finiteCoefficientIntrinsicComparison Y A).obj M)).val.app (op W)
        (sfIntrinsicRealizationUnit Y A _ (op W)
          (((comparisonUpperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) Y).obj M).obj.map g.op
            (((comparisonAdjunction (ModuleCat.{u + 1} (ULift.{u + 1} A)) Y).unit.app M).hom.app
              (op U) s)))) =
    sfIntrinsicRealizationUnit X A _ (op ((proEtaleBaseChange f).obj W))
      (((comparisonUpperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) X).obj
          ((Etale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) f).obj M)).obj.map
        ((proEtaleBaseChange f).map g).op
        (((comparisonAdjunction (ModuleCat.{u + 1} (ULift.{u + 1} A)) X).unit.app
          ((Etale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) f).obj M)).hom.app
            (op ((MorphismProperty.Over.pullback @Etale ⊤ f).obj U))
          (((Etale.upperStarLowerStarAdjunction (ModuleCat.{u + 1} (ULift.{u + 1} A)) f).unit.app
            M).hom.app (op U) s))) := by
  set C := ModuleCat.{u + 1} (ULift.{u + 1} A)
  set N := (comparisonUpperStar C Y).obj M
  set x₀ := ((comparisonAdjunction C Y).unit.app M).hom.app (op U) s
  set k := (comparisonUpperStarUpperStarIso C f).hom.app M
  set up := (ProEtale.upperStarLowerStarAdjunction C f).unit.app N
  have h₁ := pullbackRealizationIso_hom_unit A f N W (N.obj.map g.op x₀)
  have h₂ := sfIntrinsicRealizationUnit_naturality A X k (op ((proEtaleBaseChange f).obj W))
    (up.hom.app (op W) (N.obj.map g.op x₀))
  have h₃ : up.hom.app (op W) (N.obj.map g.op x₀) =
      ((ProEtale.upperStar C f).obj N).obj.map ((proEtaleBaseChange f).map g).op
        (up.hom.app (op ((toProEt Y).obj U)) x₀) :=
    ConcreteCategory.congr_hom (up.hom.naturality g.op) x₀
  have h₄ : k.hom.app (op ((proEtaleBaseChange f).obj W))
      (((ProEtale.upperStar C f).obj N).obj.map ((proEtaleBaseChange f).map g).op
        (up.hom.app (op ((toProEt Y).obj U)) x₀)) =
      ((comparisonUpperStar C X).obj ((Etale.upperStar C f).obj M)).obj.map
        ((proEtaleBaseChange f).map g).op
        (k.hom.app (op ((proEtaleBaseChange f).obj ((toProEt Y).obj U)))
          (up.hom.app (op ((toProEt Y).obj U)) x₀)) :=
    ConcreteCategory.congr_hom (k.hom.naturality ((proEtaleBaseChange f).map g).op) _
  have h₅ := ConcreteCategory.congr_hom
    (congrArg (fun φ ↦ φ.hom.app (op U)) (comparisonUpperStarUpperStarIso_unit _ f M)) s
  rw [finiteCoefficientIntrinsicComparisonPullbackIso_inv_app]
  refine (congrArg (fun y ↦ ((sfIntrinsicModuleEquivalence X A).functor.map k).val.app _ y)
    h₁).trans ?_
  refine h₂.trans ?_
  rw [h₃, h₄]
  exact congrArg _ (congrArg _ h₅)

end AlgebraicGeometry.ProEtale

namespace AlgebraicGeometry.ProEtale.SpTowerClasses

open WeilConjectures

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]

/-- The level `n` coefficient module is the unit module of the level `n` coefficient ring. -/
noncomputable def coefficientEvaluationUnitIso (T : Scheme.{u}) (n : ℕ) :
    SheafOfModules.unit (SemilinearSections.ring (Scheme.ProEt.topology T)
      (SpTowerShriek.B l E T n)) ≅
      (SpTowerShriek.ev l E T n).obj (coefficient T (Arings l E T)) :=
  SheafOfModules.unitIsoPushforwardOfEq _
    (SemilinearSections.evaluation_ring.{u + 1, u, u + 1}
      (Scheme.ProEt.topology T) (SpTowerShriek.B l E T) (SpTowerShriek.tau l E T) n).symm

/-- The identification `coefficientEvaluationUnitIso` sends `1` to the constant section `1`. -/
theorem coefficientEvaluationUnitIso_hom_app_one (T : Scheme.{u}) (n : ℕ) (W : T.ProEtᵒᵖ) :
    (coefficientEvaluationUnitIso l E T n).hom.val.app W
        (1 : (SemilinearSections.ring (Scheme.ProEt.topology T)
          (SpTowerShriek.B l E T n)).obj.obj W) =
      (toSheafify (Scheme.ProEt.topology T)
        ((Functor.const T.ProEtᵒᵖ).obj (CommRingCat.of (SpTowerP1.levelRing l E n)))).app W 1 := by
  refine eq_of_heq ((SheafOfModules.unitIsoPushforwardOfEq_hom_app _ _ W 1).trans ?_)
  exact heq_of_eq (map_one _).symm

/-- A map `f^* Λ_Y ⟶ Λ_X` of level `n` coefficient modules is determined by the image of the
section `1` under its adjoint. -/
theorem finiteUnit_ext_of_one {X Y : Scheme.{u}} (f : X ⟶ Y) (n : ℕ)
    {d d' : (Scheme.proEtaleConstantRingPullback (SpTowerShriek.R l E n) f).obj
        ((SpTowerShriek.ev l E Y n).obj (coefficient Y (Arings l E Y))) ⟶
      (SpTowerShriek.ev l E X n).obj (coefficient X (Arings l E X))}
    (h : ∀ W : Y.ProEtᵒᵖ,
      ((Scheme.proEtaleConstantRingAdjunction (SpTowerShriek.R l E n) f).homEquiv _ _ d).val.app W
          ((coefficientEvaluationUnitIso l E Y n).hom.val.app W
            (1 : (SemilinearSections.ring (Scheme.ProEt.topology Y)
              (SpTowerShriek.B l E Y n)).obj.obj W)) =
        ((Scheme.proEtaleConstantRingAdjunction (SpTowerShriek.R l E n) f).homEquiv _ _
          d').val.app W ((coefficientEvaluationUnitIso l E Y n).hom.val.app W
            (1 : (SemilinearSections.ring (Scheme.ProEt.topology Y)
              (SpTowerShriek.B l E Y n)).obj.obj W))) :
    d = d' := by
  apply ((Scheme.proEtaleConstantRingAdjunction (SpTowerShriek.R l E n) f).homEquiv _ _).injective
  rw [← cancel_epi (coefficientEvaluationUnitIso l E Y n).hom]
  apply (SheafOfModules.unitHomEquiv _).injective
  ext W
  exact h W

end AlgebraicGeometry.ProEtale.SpTowerClasses

namespace AlgebraicGeometry.ProEtale.DiagonalTrace

open Scheme WeilConjectures

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]

set_option hygiene false in
/-- The étale coefficient ring `O_E/ℓ^{n+1}`. -/
local notation "𝚲" => ULift.{u + 1, u} (SpTowerShriek.R l E n)

variable (n : ℕ) [Finite (SpTowerShriek.R l E n)]

/-- Through coefficient coordinates, the pullback of the level `n` coefficient sheaf of `Y`
followed by the commutation of the comparison `Φ` with the pullbacks and by `Φ` of the unit
comparison `f^* 𝟙 ⟶ 𝟙` of étale sheaves is the canonical identification `f^* Λ_Y ≅ Λ_X`. -/
theorem map_unit_inv_comp_pullbackIso_inv_app_comp_map_η_comp_unit_hom {X Y : Scheme.{u}}
    (f : X ⟶ Y)
    {hX : IsUnit ((l ^ (n + 1) : ℕ) : Γ(X, ⊤))}
    (ccX : SpTowerP1.CoefficientCoordinates l E n X hX)
    {hY : IsUnit ((l ^ (n + 1) : ℕ) : Γ(Y, ⊤))}
    (ccY : SpTowerP1.CoefficientCoordinates l E n Y hY) :
    (proEtaleConstantRingPullback (SpTowerShriek.R l E n) f).map ccY.unit.inv ≫
      (finiteCoefficientIntrinsicComparisonPullbackIso (SpTowerShriek.R l E n) f).inv.app (𝟙_ _) ≫
      (finiteCoefficientIntrinsicComparison X (SpTowerShriek.R l E n)).map
        ((upperStarConstantSheafIso (ModuleCat.{u + 1} 𝚲) f).hom.app (𝟙_ _)) ≫
      ccX.unit.hom = (SpTowerClasses.finiteUnitPullIso l E f n).hom := by
  refine SpTowerClasses.finiteUnit_ext_of_one l E f n (fun W ↦ ?_)
  rw [SpTowerClasses.coefficientEvaluationUnitIso_hom_app_one]
  set U := Scheme.Etale.mk (𝟙 Y)
  set g : W.unop ⟶ (toProEt Y).obj U := (ProEt.isTerminalMkId Y).from W.unop
  have h₂ : ccY.unit.inv.val.app W ((toSheafify (ProEt.topology Y) ((Functor.const Y.ProEtᵒᵖ).obj
      (CommRingCat.of (SpTowerP1.levelRing l E n)))).app W 1) =
      sfIntrinsicRealizationUnit Y (SpTowerShriek.R l E n) _ W
        (((comparisonUpperStar (ModuleCat.{u + 1} 𝚲) Y).obj (𝟙_ _)).obj.map g.op
          (((comparisonAdjunction (ModuleCat.{u + 1} 𝚲) Y).unit.app (𝟙_ _)).hom.app (op U)
            ((toSheafify Y.smallEtaleTopology ((Functor.const Y.Etaleᵒᵖ).obj
              (ModuleCat.of (SpTowerP1.levelRing l E n) (SpTowerP1.levelRing l E n)))).app (op U)
                (1 : SpTowerP1.levelRing l E n)))) := by
    rw [← ccY.unit_sections (op U) W g 1]
    exact ConcreteCategory.congr_hom (congrArg (fun k ↦ k.val.app W) ccY.unit.hom_inv_id) _
  have h₁ := congrArg (fun k ↦ k.val.app W ((toSheafify (ProEt.topology Y)
      ((Functor.const Y.ProEtᵒᵖ).obj (CommRingCat.of (SpTowerP1.levelRing l E n)))).app W 1))
    ((proEtaleConstantRingAdjunction (SpTowerShriek.R l E n) f).unit.naturality ccY.unit.inv)
  have h₃ := finiteCoefficientIntrinsicComparisonPullbackIso_inv_app_unit
    (SpTowerShriek.R l E n) f (𝟙_ _) U ((toSheafify Y.smallEtaleTopology
      ((Functor.const Y.Etaleᵒᵖ).obj
        (ModuleCat.of (SpTowerP1.levelRing l E n) (SpTowerP1.levelRing l E n)))).app (op U)
          (1 : SpTowerP1.levelRing l E n)) W.unop g
  have h₄ (y : ((Etale.upperStar (ModuleCat.{u + 1} 𝚲) f).obj (𝟙_ _)).obj.obj
      (op ((MorphismProperty.Over.pullback @Etale ⊤ f).obj U))) :
      ((finiteCoefficientIntrinsicComparison X (SpTowerShriek.R l E n)).map
        ((upperStarConstantSheafIso (ModuleCat.{u + 1} 𝚲) f).hom.app (𝟙_ _))).val.app
          (op ((proEtaleBaseChange f).obj W.unop))
        (sfIntrinsicRealizationUnit X (SpTowerShriek.R l E n) _
          (op ((proEtaleBaseChange f).obj W.unop))
          (((comparisonUpperStar (ModuleCat.{u + 1} 𝚲) X).obj
              ((Etale.upperStar (ModuleCat.{u + 1} 𝚲) f).obj (𝟙_ _))).obj.map
            ((proEtaleBaseChange f).map g).op
            (((comparisonAdjunction (ModuleCat.{u + 1} 𝚲) X).unit.app
              ((Etale.upperStar (ModuleCat.{u + 1} 𝚲) f).obj (𝟙_ _))).hom.app
                (op ((MorphismProperty.Over.pullback @Etale ⊤ f).obj U)) y))) =
      sfIntrinsicRealizationUnit X (SpTowerShriek.R l E n) _
          (op ((proEtaleBaseChange f).obj W.unop))
          (((comparisonUpperStar (ModuleCat.{u + 1} 𝚲) X).obj (𝟙_ _)).obj.map
            ((proEtaleBaseChange f).map g).op
            (((comparisonAdjunction (ModuleCat.{u + 1} 𝚲) X).unit.app (𝟙_ _)).hom.app
                (op ((MorphismProperty.Over.pullback @Etale ⊤ f).obj U))
              (((upperStarConstantSheafIso (ModuleCat.{u + 1} 𝚲) f).hom.app (𝟙_ _)).hom.app _
                y))) := by
    refine (sfIntrinsicRealizationUnit_naturality (SpTowerShriek.R l E n) X _ _ _).trans ?_
    refine congrArg _ ((ConcreteCategory.congr_hom
      (((comparisonUpperStar (ModuleCat.{u + 1} 𝚲) X).map
        ((upperStarConstantSheafIso (ModuleCat.{u + 1} 𝚲) f).hom.app (𝟙_ _))).hom.naturality
          ((proEtaleBaseChange f).map g).op) _).trans ?_)
    exact congrArg _ (ConcreteCategory.congr_hom (congrArg (fun φ ↦ φ.hom.app _)
      ((comparisonAdjunction (ModuleCat.{u + 1} 𝚲) X).unit.naturality
        ((upperStarConstantSheafIso (ModuleCat.{u + 1} 𝚲) f).hom.app (𝟙_ _)))) y).symm
  have h₅ := (ConcreteCategory.congr_hom (congrArg
    (fun φ ↦ φ.hom.app (op ((MorphismProperty.Over.pullback @Etale ⊤ f).obj U)))
    (Etale.upperStarConstantSheafIso_hom_app_tensorUnit (ModuleCat.{u + 1} 𝚲) f)) _).trans
    (Etale.upperStar_η_app_unit_app_ε 𝚲 f U (1 : 𝚲))
  have h₆ := ccX.unit_sections (op ((MorphismProperty.Over.pullback @Etale ⊤ f).obj U))
    (op ((proEtaleBaseChange f).obj W.unop)) ((proEtaleBaseChange f).map g) 1
  have hL : ((proEtaleConstantRingAdjunction (SpTowerShriek.R l E n) f).homEquiv _ _
      ((proEtaleConstantRingPullback (SpTowerShriek.R l E n) f).map ccY.unit.inv ≫
        (finiteCoefficientIntrinsicComparisonPullbackIso (SpTowerShriek.R l E n) f).inv.app
          (𝟙_ _) ≫
        (finiteCoefficientIntrinsicComparison X (SpTowerShriek.R l E n)).map
          ((upperStarConstantSheafIso (ModuleCat.{u + 1} 𝚲) f).hom.app (𝟙_ _)) ≫
        ccX.unit.hom)).val.app W ((toSheafify (ProEt.topology Y) ((Functor.const Y.ProEtᵒᵖ).obj
          (CommRingCat.of (SpTowerP1.levelRing l E n)))).app W 1) =
      (toSheafify (ProEt.topology X) ((Functor.const X.ProEtᵒᵖ).obj
          (CommRingCat.of (SpTowerP1.levelRing l E n)))).app
        (op ((proEtaleBaseChange f).obj W.unop)) 1 := by
    rw [Adjunction.homEquiv_unit]
    refine (congrArg (fun z ↦ ccX.unit.hom.val.app _
      (((finiteCoefficientIntrinsicComparison X (SpTowerShriek.R l E n)).map
        ((upperStarConstantSheafIso (ModuleCat.{u + 1} 𝚲) f).hom.app (𝟙_ _))).val.app _
        (((finiteCoefficientIntrinsicComparisonPullbackIso (SpTowerShriek.R l E n) f).inv.app
          (𝟙_ _)).val.app (op ((proEtaleBaseChange f).obj W.unop)) z))) h₁).symm.trans ?_
    refine (congrArg (fun z ↦ ccX.unit.hom.val.app _
      (((finiteCoefficientIntrinsicComparison X (SpTowerShriek.R l E n)).map
        ((upperStarConstantSheafIso (ModuleCat.{u + 1} 𝚲) f).hom.app (𝟙_ _))).val.app _
        (((finiteCoefficientIntrinsicComparisonPullbackIso (SpTowerShriek.R l E n) f).inv.app
          (𝟙_ _)).val.app (op ((proEtaleBaseChange f).obj W.unop))
          (((proEtaleConstantRingAdjunction (SpTowerShriek.R l E n) f).unit.app _).val.app W
            z)))) h₂).trans ?_
    refine (congrArg (fun z ↦ ccX.unit.hom.val.app _
      (((finiteCoefficientIntrinsicComparison X (SpTowerShriek.R l E n)).map
        ((upperStarConstantSheafIso (ModuleCat.{u + 1} 𝚲) f).hom.app (𝟙_ _))).val.app _ z))
      h₃).trans ?_
    refine (congrArg (fun z ↦ ccX.unit.hom.val.app _ z) (h₄ _)).trans ?_
    refine (congrArg (fun z ↦ ccX.unit.hom.val.app _
      (sfIntrinsicRealizationUnit X (SpTowerShriek.R l E n) _
          (op ((proEtaleBaseChange f).obj W.unop))
          (((comparisonUpperStar (ModuleCat.{u + 1} 𝚲) X).obj (𝟙_ _)).obj.map
            ((proEtaleBaseChange f).map g).op
            (((comparisonAdjunction (ModuleCat.{u + 1} 𝚲) X).unit.app (𝟙_ _)).hom.app
                (op ((MorphismProperty.Over.pullback @Etale ⊤ f).obj U)) z)))) h₅).trans ?_
    exact h₆
  have hR := (SpTowerClasses.exists_finiteUnitIso l E f n).choose_spec W 1
    ((toSheafify (ProEt.topology Y) ((Functor.const Y.ProEtᵒᵖ).obj
      (CommRingCat.of (SpTowerP1.levelRing l E n)))).app W 1) (heq_of_eq (map_one _).symm)
  have hX : (toSheafify (ProEt.topology X) ((Functor.const X.ProEtᵒᵖ).obj
      (CommRingCat.of (SpTowerP1.levelRing l E n)))).app
        (op ((proEtaleBaseChange f).obj W.unop)) 1 = 1 := map_one _
  have hD : (Scheme.proEtaleConstantDirectImageMap f CommRingCat.{u + 1}
      (CommRingCat.of (ULift.{u + 1} (SpTowerShriek.R l E n)))).hom.app W 1 = 1 := map_one _
  exact eq_of_heq ((heq_of_eq (hL.trans hX)).trans (hR.trans (heq_of_eq hD)).symm)

attribute [local instance] AlgebraicGeometry.Etale.leftDerivedUpperStarMonoidal in
/-- **The étale unit comparison in coefficient coordinates.** Through the identifications
`C(𝟙) ≅ Λ[0]` given by coefficient coordinates and the commutation `Lf^* C ≅ C Lf^*` of the
comparison `C` with the derived pullbacks, the unit comparison `Lf^* 𝟙 ⟶ 𝟙` of the monoidal
étale derived pullback is the canonical identification `Lf^* Λ_Y ≅ Λ_X` of level `n` coefficient
sheaves (`AlgebraicGeometry.ProEtale.SpTowerClasses.levelUnitPullIso`). -/
theorem map_levelUnitCoordinateIso_inv_comp_η_comp_levelUnitCoordinateIso
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    {hX : IsUnit ((l ^ (n + 1) : ℕ) : Γ(X, ⊤))}
    (ccX : SpTowerP1.CoefficientCoordinates l E n X hX)
    {hY : IsUnit ((l ^ (n + 1) : ℕ) : Γ(Y, ⊤))}
    (ccY : SpTowerP1.CoefficientCoordinates l E n Y hY) :
    (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) f).map
        (levelUnitCoordinateIso l E n Y ccY).inv ≫
      (finiteCoefficientIntrinsicDerivedComparisonPullbackIso (SpTowerShriek.R l E n) f).inv.app
        (𝟙_ _) ≫
      (finiteCoefficientIntrinsicDerivedComparison X (SpTowerShriek.R l E n)).map
        (Functor.OplaxMonoidal.η (L(Etale.upperStar (ModuleCat.{u + 1} 𝚲) f))) ≫
      (levelUnitCoordinateIso l E n X ccX).hom =
    (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) f).map
        (((SpTowerShriek.ev l E Y n).mapDerivedCategorySingleFunctor 0).inv.app _) ≫
      (SpTowerClasses.levelUnitPullIso l E f n).hom ≫
      ((SpTowerShriek.ev l E X n).mapDerivedCategorySingleFunctor 0).hom.app _ := by
  refine Eq.trans (Functor.map_singleIso_inv_comp_inv_app_comp_map_comp_singleIso_hom _ _ _
    (finiteCoefficientIntrinsicComparisonPullbackIso (SpTowerShriek.R l E n) f)
    (Functor.derivedPastedSquareIso_hom_app_singleFunctor _ _ _ _ _ _ _) _ _ ccY.unit ccX.unit _ _
    ?_ (map_unit_inv_comp_pullbackIso_inv_app_comp_map_η_comp_unit_hom l E n f ccX ccY))
    (Functor.map_inv_app_comp_singleIso_hom_comp_hom_app _).symm
  transport_exact Etale.map_singleFunctorObjUnitIso_hom_comp_η_comp_inv (ModuleCat.{u + 1} 𝚲) f

end AlgebraicGeometry.ProEtale.DiagonalTrace
