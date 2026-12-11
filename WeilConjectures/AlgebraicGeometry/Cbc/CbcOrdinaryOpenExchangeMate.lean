/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.CategoryTheory.DerivedCategory.MapDerivedCategoryMate
public import WeilConjectures.AlgebraicGeometry.Complete.CompleteProperOpenGamma
public import WeilConjectures.AlgebraicGeometry.Pbc.PbcActualRingedExchange
public import WeilConjectures.CategoryTheory.Adjunction.SquareCompatibleMate
import all WeilConjectures.CategoryTheory.DerivedExactSquareComposition
import all WeilConjectures.AlgebraicGeometry.Completed.Open.CompletedOpenExchangeTransport
import all WeilConjectures.AlgebraicGeometry.Completed.CompletedExtensionZeroComparison
import all WeilConjectures.AlgebraicGeometry.Completed.CompletedTowerPullbackSupplement
import all WeilConjectures.AlgebraicGeometry.Completed.Open.CompletedOpenRestrictionPullback
import all WeilConjectures.AlgebraicGeometry.Pbc.PbcScalarAmbientOperations

/-! # Ordinary open exchange as a mate

For an open-immersion square, the ordinary open exchange `cbcDatumOrdinaryExchange`, defined
from K-flat representatives, is inverse to the mate of the pullback square along the recorded
open adjunctions `cbcDerivedOpenAdjunction`.

## Main definitions

- `AlgebraicGeometry.Scheme.cbcOpenModuleAdjunction`: the module adjunction underlying the
  recorded derived open adjunction, with the completed module pullback as right adjoint.
- `AlgebraicGeometry.Scheme.cbcDatumPullSquareIso`: the ordinary pullback square on the
  `d.pull` presentation, transported from the canonical composition comparisons.

## Main statements

- `CategoryTheory.Adjunction.mapDerivedCategory_mate`: mates of exact functors induce mates for
  unit-normalized adjunctions of the induced functors on derived categories.
- `AlgebraicGeometry.Scheme.cbcUnderivedInverseExchange_eq_mate`: underived open base change is
  the mate of the module pullback square.
- `AlgebraicGeometry.Scheme.cbcDatumOrdinaryExchange_comp_mate` and
  `AlgebraicGeometry.Scheme.cbcDatumOrdinaryExchange_mate_comp`: the ordinary open exchange is
  inverse to the mate of the pullback square.

## Implementation details

The derived mate statement is proved for an arbitrary adjunction between the functors induced
by exact functors, normalized on complexes by the termwise unit, so that it applies to the
recorded open adjunction. All transports are carried out in abstract lemmas whose functors and
comparisons are variables, and the concrete statements are instances of them. The concrete
exchange statements are stated for whole natural transformations: comparing components of
mates whose implicit category instances come from different elaborations makes kernel checking
unfold the mates.

The underived statement is reduced, by iterated mates, to an identity of direct images, the
transposed sectionwise base change map being the pasting of composition comparisons of direct
images.
-/

@[expose] public noncomputable section
set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Adjunction

variable {C₁ D₁ C₂ D₂ : Type*} [Category C₁] [Category D₁] [Category C₂] [Category D₂]
  [Abelian C₁] [Abelian D₁] [Abelian C₂] [Abelian D₂]
  [HasDerivedCategory C₁] [HasDerivedCategory D₁] [HasDerivedCategory C₂]
  [HasDerivedCategory D₂]

/-- An adjunction between the functors induced by exact functors on derived categories, whose
unit is the termwise unit of an adjunction of the exact functors on every complex. -/
def MapDerivedCategoryUnitNormalized {f : C₁ ⥤ D₁} {g : D₁ ⥤ C₁} (adj : f ⊣ g)
    [f.Additive] [PreservesFiniteLimits f] [PreservesFiniteColimits f]
    [g.Additive] [PreservesFiniteLimits g] [PreservesFiniteColimits g]
    (A : f.mapDerivedCategory ⊣ g.mapDerivedCategory) : Prop :=
  ∀ P : CochainComplex C₁ ℤ, A.unit.app (DerivedCategory.Q.obj P) ≫
      g.mapDerivedCategory.map (f.mapDerivedCategoryFactors.hom.app P) ≫
      g.mapDerivedCategoryFactors.hom.app ((f.mapHomologicalComplex (.up ℤ)).obj P) =
    DerivedCategory.Q.map ((adj.mapHomologicalComplex (.up ℤ)).unit.app P)

variable {f₁ : C₁ ⥤ D₁} {g₁ : D₁ ⥤ C₁} {f₂ : C₂ ⥤ D₂} {g₂ : D₂ ⥤ C₂} {u : C₁ ⥤ C₂} {v : D₁ ⥤ D₂}
  [f₁.Additive] [PreservesFiniteLimits f₁] [PreservesFiniteColimits f₁]
  [g₁.Additive] [PreservesFiniteLimits g₁] [PreservesFiniteColimits g₁]
  [f₂.Additive] [PreservesFiniteLimits f₂] [PreservesFiniteColimits f₂]
  [g₂.Additive] [PreservesFiniteLimits g₂] [PreservesFiniteColimits g₂]
  [u.Additive] [PreservesFiniteLimits u] [PreservesFiniteColimits u]
  [v.Additive] [PreservesFiniteLimits v] [PreservesFiniteColimits v]

/-- Mates of exact functors induce mates for unit-normalized adjunctions of the induced
functors on derived categories, on the image of a complex. -/
theorem mapDerivedCategory_mate_Q_obj (adj₁ : f₁ ⊣ g₁) (adj₂ : f₂ ⊣ g₂)
    (τ : g₁ ⋙ u ≅ v ⋙ g₂) (β : u ⋙ f₂ ≅ f₁ ⋙ v)
    (hβ : ∀ K, adj₂.unit.app (u.obj K) ≫ g₂.map (β.hom.app K) =
      u.map (adj₁.unit.app K) ≫ τ.hom.app (f₁.obj K))
    (A₁ : f₁.mapDerivedCategory ⊣ g₁.mapDerivedCategory)
    (A₂ : f₂.mapDerivedCategory ⊣ g₂.mapDerivedCategory)
    (h₁ : MapDerivedCategoryUnitNormalized adj₁ A₁)
    (h₂ : MapDerivedCategoryUnitNormalized adj₂ A₂) (P : CochainComplex C₁ ℤ) :
    A₂.unit.app (u.mapDerivedCategory.obj (DerivedCategory.Q.obj P)) ≫
        g₂.mapDerivedCategory.map
          ((Functor.mapDerivedCategorySquareIso β).hom.app (DerivedCategory.Q.obj P)) =
      u.mapDerivedCategory.map (A₁.unit.app (DerivedCategory.Q.obj P)) ≫
        (Functor.mapDerivedCategorySquareIso τ).hom.app
          (f₁.mapDerivedCategory.obj (DerivedCategory.Q.obj P)) := by
  rw [← cancel_epi (u.mapDerivedCategoryFactors.inv.app P),
    ← cancel_mono (g₂.mapDerivedCategory.map (v.mapDerivedCategory.map
      (f₁.mapDerivedCategoryFactors.hom.app P)) ≫
      g₂.mapDerivedCategory.map (v.mapDerivedCategoryFactors.hom.app
        ((f₁.mapHomologicalComplex (.up ℤ)).obj P)) ≫
      g₂.mapDerivedCategoryFactors.hom.app
        ((v.mapHomologicalComplex (.up ℤ)).obj ((f₁.mapHomologicalComplex (.up ℤ)).obj P)))]
  -- the left hand side
  have l₁ := A₂.unit.naturality (u.mapDerivedCategoryFactors.inv.app P)
  have l₂ : A₂.unit.app (DerivedCategory.Q.obj ((u.mapHomologicalComplex (.up ℤ)).obj P)) =
      DerivedCategory.Q.map ((adj₂.mapHomologicalComplex (.up ℤ)).unit.app
        ((u.mapHomologicalComplex (.up ℤ)).obj P)) ≫
        g₂.mapDerivedCategoryFactors.inv.app _ ≫
        g₂.mapDerivedCategory.map (f₂.mapDerivedCategoryFactors.inv.app _) := by
    rw [← h₂]
    simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
    rw [← Functor.map_comp, Iso.hom_inv_id_app]
    erw [CategoryTheory.Functor.map_id, Category.comp_id]
  have l₃ := Functor.exactSquare_fac β P
  have l₄ := g₂.mapDerivedCategoryFactors.hom.naturality
    ((NatTrans.mapHomologicalComplex β.hom (.up ℤ)).app P)
  dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at l₁ l₄
  have hL : u.mapDerivedCategoryFactors.inv.app P ≫
      A₂.unit.app (u.mapDerivedCategory.obj (DerivedCategory.Q.obj P)) ≫
      g₂.mapDerivedCategory.map
        ((Functor.mapDerivedCategorySquareIso β).hom.app (DerivedCategory.Q.obj P)) ≫
      g₂.mapDerivedCategory.map (v.mapDerivedCategory.map
        (f₁.mapDerivedCategoryFactors.hom.app P)) ≫
      g₂.mapDerivedCategory.map (v.mapDerivedCategoryFactors.hom.app
        ((f₁.mapHomologicalComplex (.up ℤ)).obj P)) ≫
      g₂.mapDerivedCategoryFactors.hom.app
        ((v.mapHomologicalComplex (.up ℤ)).obj ((f₁.mapHomologicalComplex (.up ℤ)).obj P)) =
      DerivedCategory.Q.map ((adj₂.mapHomologicalComplex (.up ℤ)).unit.app
        ((u.mapHomologicalComplex (.up ℤ)).obj P) ≫ (g₂.mapHomologicalComplex (.up ℤ)).map
          ((NatTrans.mapHomologicalComplex β.hom (.up ℤ)).app P)) := by
    rw [reassoc_of% l₁, l₂]
    have m : f₂.mapDerivedCategory.map (u.mapDerivedCategoryFactors.inv.app P) ≫
        (Functor.mapDerivedCategorySquareIso β).hom.app (DerivedCategory.Q.obj P) ≫
        v.mapDerivedCategory.map (f₁.mapDerivedCategoryFactors.hom.app P) ≫
        v.mapDerivedCategoryFactors.hom.app ((f₁.mapHomologicalComplex (.up ℤ)).obj P) =
        f₂.mapDerivedCategoryFactors.hom.app ((u.mapHomologicalComplex (.up ℤ)).obj P) ≫
          DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex β.hom (.up ℤ)).app P) := by
      rw [l₃, ← Functor.map_comp_assoc, Iso.inv_hom_id_app]
      erw [CategoryTheory.Functor.map_id, Category.id_comp]
    simp only [Category.assoc]
    rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
      ← Functor.map_comp_assoc]
    simp only [Category.assoc]
    rw [m, Iso.inv_hom_id_app_assoc]
    erw [l₄, Iso.inv_hom_id_app_assoc]
    rw [← Functor.map_comp]
  -- the right hand side
  have k₁ : A₁.unit.app (DerivedCategory.Q.obj P) =
      DerivedCategory.Q.map ((adj₁.mapHomologicalComplex (.up ℤ)).unit.app P) ≫
        g₁.mapDerivedCategoryFactors.inv.app _ ≫
        g₁.mapDerivedCategory.map (f₁.mapDerivedCategoryFactors.inv.app _) := by
    rw [← h₁]
    simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
    rw [← Functor.map_comp, Iso.hom_inv_id_app]
    erw [CategoryTheory.Functor.map_id, Category.comp_id]
  have k₂ := u.mapDerivedCategoryFactors.inv.naturality
    ((adj₁.mapHomologicalComplex (.up ℤ)).unit.app P)
  have k₃ := (Functor.mapDerivedCategorySquareIso τ).hom.naturality
    (f₁.mapDerivedCategoryFactors.inv.app P)
  have k₄ := Functor.exactSquare_fac τ ((f₁.mapHomologicalComplex (.up ℤ)).obj P)
  dsimp only [Functor.comp_obj, Functor.comp_map] at k₂ k₃
  have hR : u.mapDerivedCategoryFactors.inv.app P ≫
      u.mapDerivedCategory.map (A₁.unit.app (DerivedCategory.Q.obj P)) ≫
      (Functor.mapDerivedCategorySquareIso τ).hom.app
        (f₁.mapDerivedCategory.obj (DerivedCategory.Q.obj P)) ≫
      g₂.mapDerivedCategory.map (v.mapDerivedCategory.map
        (f₁.mapDerivedCategoryFactors.hom.app P)) ≫
      g₂.mapDerivedCategory.map (v.mapDerivedCategoryFactors.hom.app
        ((f₁.mapHomologicalComplex (.up ℤ)).obj P)) ≫
      g₂.mapDerivedCategoryFactors.hom.app
        ((v.mapHomologicalComplex (.up ℤ)).obj ((f₁.mapHomologicalComplex (.up ℤ)).obj P)) =
      DerivedCategory.Q.map ((u.mapHomologicalComplex (.up ℤ)).map
        ((adj₁.mapHomologicalComplex (.up ℤ)).unit.app P) ≫
          (NatTrans.mapHomologicalComplex τ.hom (.up ℤ)).app
            ((f₁.mapHomologicalComplex (.up ℤ)).obj P)) := by
    rw [k₁]
    simp only [Functor.map_comp, Category.assoc]
    erw [← reassoc_of% k₂]
    rw [reassoc_of% k₃, ← Functor.map_comp_assoc, ← Functor.map_comp v.mapDerivedCategory,
      Iso.inv_hom_id_app]
    erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp]
    rw [k₄, ← Functor.map_comp_assoc, Iso.inv_hom_id_app]
    erw [CategoryTheory.Functor.map_id, Category.id_comp]
    rw [Iso.inv_hom_id_app_assoc]
  simp only [Category.assoc] at hL hR ⊢
  rw [hL, hR]
  congr 1
  ext n
  simpa using hβ (P.X n)

/-- Mates of exact functors induce mates for unit-normalized adjunctions of the induced
functors on derived categories. -/
theorem mapDerivedCategory_mate (adj₁ : f₁ ⊣ g₁) (adj₂ : f₂ ⊣ g₂)
    (τ : g₁ ⋙ u ≅ v ⋙ g₂) (β : u ⋙ f₂ ≅ f₁ ⋙ v)
    (hβ : ∀ K, adj₂.unit.app (u.obj K) ≫ g₂.map (β.hom.app K) =
      u.map (adj₁.unit.app K) ≫ τ.hom.app (f₁.obj K))
    (A₁ : f₁.mapDerivedCategory ⊣ g₁.mapDerivedCategory)
    (A₂ : f₂.mapDerivedCategory ⊣ g₂.mapDerivedCategory)
    (h₁ : MapDerivedCategoryUnitNormalized adj₁ A₁)
    (h₂ : MapDerivedCategoryUnitNormalized adj₂ A₂) :
    (mateEquiv A₁ A₂).symm (Functor.mapDerivedCategorySquareIso τ).hom =
      (Functor.mapDerivedCategorySquareIso β).hom := by
  ext K
  apply (A₂.homEquiv _ _).injective
  have hm := unit_mateEquiv_symm A₁ A₂ (Functor.mapDerivedCategorySquareIso τ).hom K
  dsimp only [Functor.id_obj] at hm
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, ← hm]
  obtain ⟨P, ⟨e⟩⟩ : ∃ P, Nonempty (DerivedCategory.Q.obj P ≅ K) :=
    ⟨_, ⟨DerivedCategory.Q.objObjPreimageIso K⟩⟩
  rw [← cancel_epi (u.mapDerivedCategory.map e.hom)]
  have n₁ := A₂.unit.naturality (u.mapDerivedCategory.map e.hom)
  have n₂ := (Functor.mapDerivedCategorySquareIso β).hom.naturality e.hom
  have n₃ := A₁.unit.naturality e.hom
  have n₄ := (Functor.mapDerivedCategorySquareIso τ).hom.naturality
    (f₁.mapDerivedCategory.map e.hom)
  dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at n₁ n₂ n₃ n₄
  rw [reassoc_of% n₁, ← Functor.map_comp, n₂, Functor.map_comp, ← Functor.map_comp_assoc, n₃,
    Functor.map_comp, Category.assoc, n₄,
    reassoc_of% (mapDerivedCategory_mate_Q_obj adj₁ adj₂ τ β hβ A₁ A₂ h₁ h₂ P)]


/-- The inverse mate of a square, transported along isomorphisms of the right adjoints and of
the vertical functors. -/
theorem mateEquiv_symm_app_of_iso {C D E F : Type*} [Category C] [Category D] [Category E]
    [Category F] {L₁ : C ⥤ D} {R₁ R₁' : D ⥤ C} {L₂ : E ⥤ F} {R₂ R₂' : F ⥤ E}
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (i₁ : R₁' ≅ R₁) (i₂ : R₂' ≅ R₂)
    {G G' : C ⥤ E} {H H' : D ⥤ F} (iG : G' ≅ G) (iH : H' ≅ H)
    (α : R₁ ⋙ G ⟶ H ⋙ R₂) (α' : R₁' ⋙ G' ⟶ H' ⋙ R₂')
    (hα : ∀ X, α.app X = G.map (i₁.inv.app X) ≫ iG.inv.app (R₁'.obj X) ≫ α'.app X ≫
      i₂.hom.app (H'.obj X) ≫ R₂.map (iH.hom.app X)) (c : C) :
    ((mateEquiv adj₁ adj₂).symm α).app c =
      L₂.map (iG.inv.app c) ≫
        ((mateEquiv (adj₁.ofNatIsoRight i₁.symm) (adj₂.ofNatIsoRight i₂.symm)).symm α').app c ≫
        iH.hom.app (L₁.obj c) := by
  apply (adj₂.homEquiv _ _).injective
  have h₁ := unit_mateEquiv_symm adj₁ adj₂ α c
  have h₂ := unit_mateEquiv_symm (adj₁.ofNatIsoRight i₁.symm) (adj₂.ofNatIsoRight i₂.symm) α' c
  have n₁ := adj₂.unit.naturality (iG.inv.app c)
  have n₂ := i₂.hom.naturality
    (((mateEquiv (adj₁.ofNatIsoRight i₁.symm) (adj₂.ofNatIsoRight i₂.symm)).symm α').app c)
  have n₃ := iG.inv.naturality (adj₁.unit.app c ≫ i₁.inv.app (L₁.obj c))
  simp only [Functor.id_obj, Functor.comp_obj, Functor.comp_map, Functor.id_map,
    ofNatIsoRight_unit, NatTrans.comp_app, Functor.whiskerLeft_app, Iso.symm_hom,
    Functor.map_comp, Category.assoc] at h₁ h₂ n₁ n₂ n₃
  have key : adj₂.unit.app (G'.obj c) ≫
      R₂.map (((mateEquiv (adj₁.ofNatIsoRight i₁.symm) (adj₂.ofNatIsoRight i₂.symm)).symm
        α').app c) =
      G'.map (adj₁.unit.app c) ≫ G'.map (i₁.inv.app (L₁.obj c)) ≫ α'.app (L₁.obj c) ≫
        i₂.hom.app (H'.obj (L₁.obj c)) := by
    rw [reassoc_of% h₂, n₂, Iso.inv_hom_id_app_assoc]
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, ← h₁, hα, Functor.map_comp,
    Functor.map_comp, ← reassoc_of% n₁, reassoc_of% key, reassoc_of% n₃]


/-- The derived adjunction of an adjunction with exact adjoints, transported to the functor
induced by the right adjoint, is unit-normalized. -/
theorem mapDerivedCategoryRightDerivedAdjunction_unitNormalized {C D : Type*} [Category C]
    [Category D] [Abelian C] [Abelian D] [HasDerivedCategory C] [HasDerivedCategory D]
    [Abelian.HasKInjectiveResolutions D] {L : C ⥤ D} {R : D ⥤ C} (adm : L ⊣ R)
    [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
    {F : D ⥤ C} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (h : F = R) :
    MapDerivedCategoryUnitNormalized (adm.ofNatIsoRight (eqToIso h.symm))
      ((adm.mapDerivedCategoryRightDerivedAdjunction.ofNatIsoRight
        R.rightDerivedFunctorIsoMapDerivedCategory).ofNatIsoRight
          (Functor.mapDerivedCategoryNatIso (eqToIso h)).symm) := by
  subst h
  intro P
  have hu := exactLeftDerivedUnit L F adm P
  have hf := NatTrans.congr_app F.rightDerivedFunctorIsoMapDerivedCategory_hom_fac
    ((HomotopyCategory.quotient _ (.up ℤ)).obj ((L.mapHomologicalComplex (.up ℤ)).obj P))
  have hn := F.rightDerivedFunctorIsoMapDerivedCategory.hom.naturality
    (L.mapDerivedCategoryFactors.inv.app P)
  simp only [ofNatIsoRight_unit, NatTrans.comp_app, Functor.whiskerLeft_app, Iso.symm_hom,
    eqToIso_refl, Category.assoc] at hu hf hn ⊢
  have hr : Functor.mapDerivedCategoryNatIso (Iso.refl F) = Iso.refl _ :=
    Iso.ext (Functor.mapDerivedCategoryNatIso_refl)
  have hfac := F.mapDerivedCategoryFactorsh_hom_app ((L.mapHomologicalComplex (.up ℤ)).obj P)
  simp only [DerivedCategory.quotientCompQhIso, HomologicalComplexUpToQuasiIso.quotientCompQhIso,
    Quotient.lift.isLift_hom, Quotient.lift.isLift_inv, Functor.mapHomotopyCategoryFactors] at hfac
  erw [CategoryTheory.Functor.map_id, (DerivedCategory.Qh (C := C)).map_id, Category.id_comp,
    Category.id_comp, Category.comp_id] at hfac
  rw [hr, Iso.refl_inv, NatTrans.id_app]
  erw [Category.id_comp]
  rw [hu, Category.assoc, Category.assoc]
  erw [reassoc_of% hn, reassoc_of% hf]
  rw [← Functor.map_comp_assoc, Iso.inv_hom_id_app]
  erw [CategoryTheory.Functor.map_id, Category.id_comp, ← hfac, Iso.inv_hom_id_app,
    Category.comp_id]
  congr 1
  ext n
  simp


/-- The exchange map inverse to an underived exchange, transported to other presentations of
the derived functors, is a left inverse of the mate of the transported pullback square. -/
theorem exchange_comp_mate_of_transport {MU MU' MZ MZ' : Type*} [Category MU] [Category MU']
    [Category MZ] [Category MZ'] [Abelian MU] [Abelian MU'] [Abelian MZ] [Abelian MZ']
    [HasDerivedCategory MU] [HasDerivedCategory MU'] [HasDerivedCategory MZ]
    [HasDerivedCategory MZ']
    {J : MU ⥤ MZ} {J' : MU' ⥤ MZ'} {Fj : MZ ⥤ MU} {Fj' : MZ' ⥤ MU'} {Fg : MZ ⥤ MZ'}
    {Fgu : MU ⥤ MU'} {Fc₁ Fc₂ : MZ ⥤ MU'}
    [J.Additive] [PreservesFiniteLimits J] [PreservesFiniteColimits J]
    [J'.Additive] [PreservesFiniteLimits J'] [PreservesFiniteColimits J']
    [Fj.Additive] [PreservesFiniteLimits Fj] [PreservesFiniteColimits Fj]
    [Fj'.Additive] [PreservesFiniteLimits Fj'] [PreservesFiniteColimits Fj']
    [Fg.Additive] [PreservesFiniteLimits Fg] [PreservesFiniteColimits Fg]
    [Fgu.Additive] [PreservesFiniteLimits Fgu] [PreservesFiniteColimits Fgu]
    [Fc₁.Additive] [PreservesFiniteLimits Fc₁] [PreservesFiniteColimits Fc₁]
    [Fc₂.Additive] [PreservesFiniteLimits Fc₂] [PreservesFiniteColimits Fc₂]
    (admF : J ⊣ Fj) (admF' : J' ⊣ Fj')
    (c₁ : Fc₁ ≅ Fj ⋙ Fgu) (c₂ : Fc₂ ≅ Fg ⋙ Fj') (eqF : Fc₁ ≅ Fc₂)
    (b : Fgu ⋙ J' ≅ J ⋙ Fg)
    (hb : b.hom = (mateEquiv admF admF').symm (c₁.symm ≪≫ eqF ≪≫ c₂).hom)
    {aj : DerivedCategory MZ ⥤ DerivedCategory MU}
    {agu : DerivedCategory MU ⥤ DerivedCategory MU'}
    {ag : DerivedCategory MZ ⥤ DerivedCategory MZ'}
    {aj' : DerivedCategory MZ' ⥤ DerivedCategory MU'}
    {ac₁ ac₂ : DerivedCategory MZ ⥤ DerivedCategory MU'}
    (ej : aj ≅ Fj.mapDerivedCategory) (egu : agu ≅ Fgu.mapDerivedCategory)
    (eg : ag ≅ Fg.mapDerivedCategory) (ej' : aj' ≅ Fj'.mapDerivedCategory)
    (ec₁ : ac₁ ≅ Fc₁.mapDerivedCategory) (ec₂ : ac₂ ≅ Fc₂.mapDerivedCategory)
    {pj : DerivedCategory MZ ⥤ DerivedCategory MU}
    {pgu : DerivedCategory MU ⥤ DerivedCategory MU'}
    {pg : DerivedCategory MZ ⥤ DerivedCategory MZ'}
    {pj' : DerivedCategory MZ' ⥤ DerivedCategory MU'}
    (θj : Fj.mapDerivedCategory ≅ pj) (θgu : Fgu.mapDerivedCategory ≅ pgu)
    (θg : Fg.mapDerivedCategory ≅ pg) (θj' : Fj'.mapDerivedCategory ≅ pj')
    (τj : aj ≅ pj) (hτj : τj = ej ≪≫ θj) (τgu : agu ≅ pgu) (hτgu : τgu = egu ≪≫ θgu)
    (τg : ag ≅ pg) (hτg : τg = eg ≪≫ θg) (τj' : aj' ≅ pj') (hτj' : τj' = ej' ≪≫ θj')
    (compA₁ : ac₁ ≅ aj ⋙ agu)
    (hcomp₁ : compA₁ = ec₁ ≪≫ Functor.mapDerivedCategoryNatIso c₁ ≪≫
      (Functor.mapDerivedCategoryCompIso Fj Fgu).symm ≪≫ Functor.isoWhiskerLeft _ egu.symm ≪≫
      Functor.isoWhiskerRight ej.symm _)
    (compA₂ : ac₂ ≅ ag ⋙ aj')
    (hcomp₂ : compA₂ = ec₂ ≪≫ Functor.mapDerivedCategoryNatIso c₂ ≪≫
      (Functor.mapDerivedCategoryCompIso Fg Fj').symm ≪≫ Functor.isoWhiskerLeft _ ej'.symm ≪≫
      Functor.isoWhiskerRight eg.symm _)
    (eqA : ac₂ ≅ ac₁)
    (heq : eqA.hom ≫ ec₁.hom = ec₂.hom ≫ (Functor.mapDerivedCategoryNatIso eqF).inv)
    (PSq : ag ⋙ aj' ≅ aj ⋙ agu) (hP : PSq = compA₂.symm ≪≫ eqA ≪≫ compA₁)
    (S : pj ⋙ pgu ≅ pg ⋙ pj')
    (hS : S = Functor.isoWhiskerRight τj.symm _ ≪≫ Functor.isoWhiskerLeft _ τgu.symm ≪≫
      PSq.symm ≪≫ Functor.isoWhiskerRight τg _ ≪≫ Functor.isoWhiskerLeft _ τj')
    (adjD : J.mapDerivedCategory ⊣ pj) (adjD' : J'.mapDerivedCategory ⊣ pj')
    (hU : MapDerivedCategoryUnitNormalized admF (adjD.ofNatIsoRight θj.symm))
    (hU' : MapDerivedCategoryUnitNormalized admF' (adjD'.ofNatIsoRight θj'.symm))
    (cd : agu ⋙ J'.mapDerivedCategory ⟶ J.mapDerivedCategory ⋙ ag) [IsIso cd]
    (hcd : cd = Functor.whiskerRight egu.hom _ ≫
      (Functor.mapDerivedCategorySquareIso b).hom ≫ Functor.whiskerLeft _ eg.inv)
    (ex : J.mapDerivedCategory ⋙ pg ⟶ pgu ⋙ J'.mapDerivedCategory)
    (hex : ex = Functor.whiskerLeft _ τg.inv ≫ inv cd ≫ Functor.whiskerRight τgu.hom _) :
    ex ≫ (mateEquiv adjD adjD').symm S.hom = 𝟙 _ := by
  subst hτj hτgu hτg hτj' hcomp₁ hcomp₂ hP hS hex
  ext K
  rw [NatTrans.comp_app, NatTrans.id_app]
  have hβ (X : MU) : admF'.unit.app (Fgu.obj X) ≫ Fj'.map (b.hom.app X) =
      Fgu.map (admF.unit.app X) ≫ (c₁.symm ≪≫ eqF ≪≫ c₂).hom.app (J.obj X) := by
    have h := unit_mateEquiv_symm admF admF' (c₁.symm ≪≫ eqF ≪≫ c₂).hom X
    dsimp only [Functor.id_obj] at h
    rw [hb, h]
  have hW := mapDerivedCategory_mate admF admF' (c₁.symm ≪≫ eqF ≪≫ c₂) b hβ _ _ hU hU'
  have hinv : inv cd = Functor.whiskerLeft _ eg.hom ≫
      (Functor.mapDerivedCategorySquareIso b).inv ≫ Functor.whiskerRight egu.inv _ := by
    apply IsIso.inv_eq_of_hom_inv_id
    rw [hcd]
    ext X
    simp
  rw [mateEquiv_symm_app_of_iso adjD adjD' θj θj' θgu θg _
    (Functor.mapDerivedCategorySquareIso (c₁.symm ≪≫ eqF ≪≫ c₂)).hom ?_ K, hW, hinv]
  · simp
  · intro X
    simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, NatTrans.comp_app,
      Functor.isoWhiskerLeft_hom, Functor.isoWhiskerLeft_inv, Functor.isoWhiskerRight_hom,
      Functor.isoWhiskerRight_inv, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.mapDerivedCategorySquareIso, Functor.comp_obj, Functor.map_comp, Category.assoc,
      Functor.mapDerivedCategoryNatIso_trans, Functor.mapDerivedCategoryNatIso_symm]
    have q₁ : ec₁.inv.app X ≫ eqA.inv.app X ≫ ec₂.hom.app X =
        (Functor.mapDerivedCategoryNatIso eqF).hom.app X := by
      have h := NatTrans.congr_app heq X
      simp only [NatTrans.comp_app] at h
      rw [← cancel_epi (eqA.hom.app X ≫ ec₁.hom.app X), Category.assoc,
        Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app_assoc, h, Category.assoc,
        Iso.inv_hom_id_app, Category.comp_id]
    have q₂ := θgu.inv.naturality (ej.inv.app X)
    have q₃ := egu.inv.naturality (ej.hom.app X)
    have q₄ := ej'.inv.naturality (θg.hom.app X)
    have q₅ := θj'.hom.naturality (θg.hom.app X)
    rw [reassoc_of% q₁, ← aj'.map_comp_assoc, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id,
      Category.id_comp, ← reassoc_of% q₄, Iso.inv_hom_id_app_assoc, q₅,
      reassoc_of% q₂, ← reassoc_of% q₃, Iso.inv_hom_id_app_assoc, ← Functor.map_comp_assoc,
      Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp]


/-- An underived exchange defined as a conjugate of a right-adjoint exchange is the mate of a
square of left adjoints, provided the corresponding identity holds for right adjoints. -/
theorem conjugateEquiv_symm_eq_mateEquiv_symm {MU MU' MZ MZ' : Type*} [Category MU]
    [Category MU'] [Category MZ] [Category MZ']
    {J : MU ⥤ MZ} {R : MZ ⥤ MU} (adjR : J ⊣ R) {J' : MU' ⥤ MZ'} {R' : MZ' ⥤ MU'}
    (adjR' : J' ⊣ R') {Fj : MZ ⥤ MU} {Fj' : MZ' ⥤ MU'} (ι : R ≅ Fj) (ι' : R' ≅ Fj')
    {Fg : MZ ⥤ MZ'} {Dg : MZ' ⥤ MZ} (adjMg : Fg ⊣ Dg) {Fgu : MU ⥤ MU'} {Dgu : MU' ⥤ MU}
    (adjMgu : Fgu ⊣ Dgu) {Ej : MU ⥤ MZ} (adjE : R ⊣ Ej) {Ej' : MU' ⥤ MZ'} (adjE' : R' ⊣ Ej')
    (γ : Dg ⋙ R ⟶ R' ⋙ Dgu) (s : Fj ⋙ Fgu ⟶ Fg ⋙ Fj')
    (H : mateEquiv adjE' adjE γ = conjugateEquiv (adjMg.comp adjE') (adjE.comp adjMgu)
      (Functor.whiskerRight ι.hom Fgu ≫ s ≫ Functor.whiskerLeft Fg ι'.inv)) :
    (conjugateEquiv (adjR.comp adjMg) (adjMgu.comp adjR')).symm γ =
      (mateEquiv (adjR.ofNatIsoRight ι) (adjR'.ofNatIsoRight ι')).symm s := by
  rw [Equiv.eq_symm_apply, mateEquiv_ofNatIsoRight]
  have h₁ := iterated_mateEquiv_conjugateEquiv adjR adjR' adjMgu adjMg
    ((conjugateEquiv (adjR.comp adjMg) (adjMgu.comp adjR')).symm γ)
  rw [Equiv.apply_symm_apply] at h₁
  have h₂ := iterated_mateEquiv_conjugateEquiv adjMg adjMgu adjE adjE'
    (Functor.whiskerRight ι.hom Fgu ≫ s ≫ Functor.whiskerLeft Fg ι'.inv)
  rw [← H] at h₂
  have h₃ := (mateEquiv adjE' adjE).injective h₂
  rw [(mateEquiv adjMg adjMgu).injective (h₁.trans h₃.symm)]
  ext X
  simp


/-- The conjugate of a pasting of composition comparisons, transported along comparisons of
left adjoints, is the pasting of the conjugate comparisons. -/
theorem conjugateEquiv_pasting {MU MU' MZ MZ' : Type*} [Category MU] [Category MU']
    [Category MZ] [Category MZ'] {Rj : MZ ⥤ MU} {Ej : MU ⥤ MZ} (adjE : Rj ⊣ Ej)
    {Rj' : MZ' ⥤ MU'} {Ej' : MU' ⥤ MZ'} (adjE' : Rj' ⊣ Ej')
    {Fj : MZ ⥤ MU} {Dj : MU ⥤ MZ} (adjAj : Fj ⊣ Dj)
    {Fj' : MZ' ⥤ MU'} {Dj' : MU' ⥤ MZ'} (adjAj' : Fj' ⊣ Dj')
    {Fg : MZ ⥤ MZ'} {Dg : MZ' ⥤ MZ} (adjAg : Fg ⊣ Dg)
    {Fgu : MU ⥤ MU'} {Dgu : MU' ⥤ MU} (adjAgu : Fgu ⊣ Dgu)
    {Fc₁ : MZ ⥤ MU'} {Dc₁ : MU' ⥤ MZ} (adjAc₁ : Fc₁ ⊣ Dc₁)
    {Fc₂ : MZ ⥤ MU'} {Dc₂ : MU' ⥤ MZ} (adjAc₂ : Fc₂ ⊣ Dc₂)
    (ι : Rj ≅ Fj) (ι' : Rj' ≅ Fj') (κ : Dj ⟶ Ej) (hκ : conjugateEquiv adjAj adjE ι.hom = κ)
    (κ' : Ej' ⟶ Dj') (hκ' : conjugateEquiv adjE' adjAj' ι'.inv = κ')
    (DC₁ : Dgu ⋙ Dj ≅ Dc₁) (c₁ : Fc₁ ≅ Fj ⋙ Fgu)
    (hc₁ : c₁ = (conjugateIsoEquiv (adjAj.comp adjAgu) adjAc₁).symm DC₁)
    (DC₂ : Dj' ⋙ Dg ≅ Dc₂) (c₂ : Fc₂ ≅ Fg ⋙ Fj')
    (hc₂ : c₂ = (conjugateIsoEquiv (adjAg.comp adjAj') adjAc₂).symm DC₂)
    (eF : Fc₁ ≅ Fc₂) (eD : Dc₂ ⟶ Dc₁) (heF : conjugateEquiv adjAc₂ adjAc₁ eF.hom = eD) :
    conjugateEquiv (adjAg.comp adjE') (adjE.comp adjAgu)
        (Functor.whiskerRight ι.hom Fgu ≫ (c₁.symm ≪≫ eF ≪≫ c₂).hom ≫
          Functor.whiskerLeft Fg ι'.inv) =
      Functor.whiskerRight κ' Dg ≫ DC₂.hom ≫ eD ≫ DC₁.inv ≫ Functor.whiskerLeft Dgu κ := by
  subst hc₁ hc₂
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [← conjugateEquiv_comp _ (adjAj.comp adjAgu) _, ← conjugateEquiv_comp _ adjAc₁ _,
    ← conjugateEquiv_comp _ adjAc₂ _, ← conjugateEquiv_comp _ (adjAg.comp adjAj') _,
    conjugateEquiv_whiskerLeft, conjugateEquiv_whiskerRight, hκ, hκ', heF]
  have h₁ := congrArg Iso.inv
    ((conjugateIsoEquiv (adjAj.comp adjAgu) adjAc₁).apply_symm_apply DC₁)
  have h₂ := congrArg Iso.hom
    ((conjugateIsoEquiv (adjAg.comp adjAj') adjAc₂).apply_symm_apply DC₂)
  simp only [conjugateIsoEquiv_apply_hom, conjugateIsoEquiv_apply_inv] at h₁ h₂
  rw [h₁, h₂]
  simp only [Category.assoc]

end CategoryTheory.Adjunction

namespace AlgebraicGeometry.Scheme

variable {A : Type (u + 1)} [CommRing A] (d : AdicCoefficientDatum A)

attribute [local instance] completedModulePullback_additive completedModulePullback_finiteLimits
  completedModulePullback_finiteColimits

/-- The functor induced by the completed module pullback is ordinary derived pullback on the
`d.pull` presentation. -/
private def cbcDatumModulePullIso {S T : Scheme.{u}} (f : S ⟶ T) :
    (completedModulePullback f d).mapDerivedCategory ≅ d.pull f :=
  Functor.mapDerivedCategoryNatIso (eqToIso (cbcDatumModulePull_eq d f))

/-- The completed ordinary pullback is the functor induced by the completed module pullback. -/
private def cbcActualModulePullIso {S T : Scheme.{u}} (f : S ⟶ T) :
    completedOrdinaryPullback f d ≅ (completedModulePullback f d).mapDerivedCategory :=
  cbcDatumOrdinaryTransport d f ≪≫ (cbcDatumModulePullIso d f).symm

private theorem mapHomologicalComplex_eqToHom_app {C D : Type*} [Category C] [Category D]
    [Preadditive C] [Preadditive D] {F G : C ⥤ D} [F.Additive] [G.Additive] (h : F = G)
    (P : CochainComplex C ℤ)
    (hp : (F.mapHomologicalComplex (.up ℤ)).obj P = (G.mapHomologicalComplex (.up ℤ)).obj P) :
    (NatTrans.mapHomologicalComplex (eqToHom h) (.up ℤ)).app P = eqToHom hp := by
  subst h
  simp

private theorem cbcActualModulePullIso_fac {S T : Scheme.{u}} (f : S ⟶ T)
    (P : CochainComplex (pbcModules T (pbcAdicCompletion T d)) ℤ) :
    (cbcActualModulePullIso d f).hom.app (DerivedCategory.Q.obj P) ≫
        (completedModulePullback f d).mapDerivedCategoryFactors.hom.app P =
      completedOrdinaryPullbackComplexCounit f d P := by
  have hτ := (cbcDatumOrdinaryTransport_exists d f).exists.choose_spec P
  have hθ := Functor.mapDerivedCategoryNatIso_fac (eqToIso (cbcDatumModulePull_eq d f)) P
  have hp := cbcDatumModulePullComplex_eq d f P
  rw [eqToIso.hom, mapHomologicalComplex_eqToHom_app _ _ hp] at hθ
  have h₁ : (cbcDatumModulePullIso d f).inv.app (DerivedCategory.Q.obj P) ≫
      (completedModulePullback f d).mapDerivedCategoryFactors.hom.app P =
      (proEtaleRingModulePullback f (d.completedRing T) (d.completedRing S)
        (d.integralRingIso f)).mapDerivedCategoryFactors.hom.app P ≫
        DerivedCategory.Q.map (eqToHom hp.symm) := by
    rw [← cancel_epi ((cbcDatumModulePullIso d f).hom.app (DerivedCategory.Q.obj P)),
      Iso.hom_inv_id_app_assoc]
    erw [reassoc_of% hθ]
    rw [← Functor.map_comp, eqToHom_trans, eqToHom_refl, CategoryTheory.Functor.map_id,
      Category.comp_id]
  dsimp only [cbcActualModulePullIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app]
  rw [Category.assoc, h₁]
  erw [reassoc_of% hτ]
  rw [eqToIso.hom, ← Functor.map_comp, eqToHom_trans, eqToHom_refl, CategoryTheory.Functor.map_id,
    Category.comp_id]


/-- The composition comparison of completed ordinary pullbacks, induced by the module
composition comparison. -/
private def cbcActualPullCompIso {V W Z : Scheme.{u}} (h : Z ⟶ W) (k : W ⟶ V) :
    completedOrdinaryPullback (h ≫ k) d ≅
      completedOrdinaryPullback k d ⋙ completedOrdinaryPullback h d :=
  cbcActualModulePullIso d (h ≫ k) ≪≫
    Functor.mapDerivedCategoryNatIso (pbcActualModulePullCompIso h k d) ≪≫
    (Functor.mapDerivedCategoryCompIso (completedModulePullback k d)
      (completedModulePullback h d)).symm ≪≫
    Functor.isoWhiskerLeft _ (cbcActualModulePullIso d h).symm ≪≫
    Functor.isoWhiskerRight (cbcActualModulePullIso d k).symm _

/-- The canonical composition comparison of completed ordinary pullbacks is induced by the
module composition comparison. -/
private theorem pbcActualDerivedPullCompIso_eq {V W Z : Scheme.{u}} (h : Z ⟶ W) (k : W ⟶ V) :
    pbcActualDerivedPullCompIso h k d = cbcActualPullCompIso d h k := by
  refine (pbcActualDerivedPullCompIso_exists h k d).unique
    (pbcActualDerivedPullCompIso_exists h k d).exists.choose_spec ?_
  intro P _ _
  have hc (S' T' : Scheme.{u}) (m : S' ⟶ T') (X) :
      pbcActualPullComplexCounit m d X = completedOrdinaryPullbackComplexCounit m d X := rfl
  have f_k := cbcActualModulePullIso_fac d k P
  have f_h := cbcActualModulePullIso_fac d h
    (((completedModulePullback k d).mapHomologicalComplex (.up ℤ)).obj P)
  have f_hk := cbcActualModulePullIso_fac d (h ≫ k) P
  have n := (cbcActualModulePullIso d h).inv.naturality
    ((completedModulePullback k d).mapDerivedCategoryFactors.hom.app P)
  have fc := Functor.mapDerivedCategoryCompIso_hom_app_factors (completedModulePullback k d)
    (completedModulePullback h d) P
  have fn := Functor.mapDerivedCategoryNatIso_fac (pbcActualModulePullCompIso h k d) P
  rw [hc, hc, hc, ← f_k, ← f_hk]
  simp only [cbcActualPullCompIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Category.assoc]
  rw [cancel_epi]
  erw [← Functor.map_comp_assoc, Iso.inv_hom_id_app_assoc, ← reassoc_of% n, ← f_h,
    Iso.inv_hom_id_app_assoc, fc]
  erw [fn]
  have hr : (Functor.mapHomologicalComplexCompIso
      (Iso.refl (pbcActualModulePull k d ⋙ pbcActualModulePull h d)) (.up ℤ)).inv.app P =
        𝟙 _ := by
    rw [← cancel_epi ((Functor.mapHomologicalComplexCompIso
      (Iso.refl (pbcActualModulePull k d ⋙ pbcActualModulePull h d)) (.up ℤ)).hom.app P),
      Iso.hom_inv_id_app, Functor.mapHomologicalComplexCompIso_refl_hom_app, Category.id_comp]
    rfl
  simp only [pbcActualModulePullCompComplexIso, Iso.trans_hom, Iso.symm_hom,
    NatTrans.comp_app, hr, Category.comp_id]
  rfl

section Exchange

variable {U U' Z Z' : Scheme.{u}} {j : U ⟶ Z} {j' : U' ⟶ Z'} {g : Z' ⟶ Z} {gu : U' ⟶ U}
  (sq : OpenImmersionSquare gu j' j g)

attribute [local instance] cbcUnderivedInverseExchange_isIso

/-- The derived inverse exchange is induced by the underived inverse exchange. -/
private theorem cbcDerivedInverseExchange_eq :
    cbcDerivedInverseExchange d sq =
      Functor.whiskerRight (cbcActualModulePullIso d gu).hom
          (cbcDerivedOpenShriek d j' sq.isOpenImmersion') ≫
        (Functor.mapDerivedCategorySquareIso (asIso (cbcUnderivedInverseExchange d sq))).hom ≫
        Functor.whiskerLeft (cbcDerivedOpenShriek d j sq.isOpenImmersion)
          (cbcActualModulePullIso d g).inv :=
  (cbcDerivedInverseExchange_exists d sq).unique
    (cbcDerivedInverseExchange_exists d sq).exists.choose_spec
    (exactExchange_normalization _ _ _ _ _ _ _ _ _ _ (cbcActualModulePullIso_fac d gu)
      (cbcActualModulePullIso_fac d g) _ _)

end Exchange

/-- The open extension and module pullback adjunction underlying the derived open adjunction,
with the completed module pullback as right adjoint. -/
def cbcOpenModuleAdjunction {U Z : Scheme.{u}} (j : U ⟶ Z) [IsOpenImmersion j] :
    cbcOpenShriek d j inferInstance ⊣ completedModulePullback j d :=
  ((cbcOpenAdjunction d j inferInstance).ofNatIsoRight
    (@asIso _ _ _ _ (cbcPullToRestriction d j) (cbcPullToRestriction_isIso d j)).symm).ofNatIsoRight
      (eqToIso (cbcDatumModulePull_eq d j).symm)

private theorem cbcOpenModuleAdjunction_unitNormalized {U Z : Scheme.{u}} (j : U ⟶ Z)
    [IsOpenImmersion j] :
    Adjunction.MapDerivedCategoryUnitNormalized (cbcOpenModuleAdjunction d j)
      ((cbcDerivedOpenAdjunction d j).ofNatIsoRight (cbcDatumModulePullIso d j).symm) :=
  Adjunction.mapDerivedCategoryRightDerivedAdjunction_unitNormalized _ (cbcDatumModulePull_eq d j)

section OrdinaryExchange

variable {U U' Z Z' : Scheme.{u}} {j : U ⟶ Z} {j' : U' ⟶ Z'} {g : Z' ⟶ Z} {gu : U' ⟶ U}

/-- The ordinary pullback square of an open-immersion square on the `d.pull` presentation,
transported from the canonical composition comparisons. -/
def cbcDatumPullSquareIso (sq : OpenImmersionSquare gu j' j g) :
    d.pull j ⋙ d.pull gu ≅ d.pull g ⋙ d.pull j' :=
  Functor.isoWhiskerRight (cbcDatumOrdinaryTransport d j).symm _ ≪≫
    Functor.isoWhiskerLeft _ (cbcDatumOrdinaryTransport d gu).symm ≪≫
    (pbcActualCompletedPullSquareIso d sq.toChosenCartesianSquare).symm ≪≫
    Functor.isoWhiskerRight (cbcDatumOrdinaryTransport d g) _ ≪≫
    Functor.isoWhiskerLeft _ (cbcDatumOrdinaryTransport d j')

private theorem cbcModulePullbackAdjunction_eq {X Y : Scheme.{u}} (g : X ⟶ Y) :
    cbcModulePullbackAdjunction d g = pbcActualModuleAdjunction g d :=
  (pbcActualModuleAdjunction_exists g d).unique
    (cbcModulePullbackAdjunction_exists d g).exists.choose_spec
    (pbcActualModuleAdjunction_exists g d).exists.choose_spec

/-- Open restriction is the completed module pullback along an open immersion. -/
private def cbcOpenPullIso {U Z : Scheme.{u}} (j : U ⟶ Z) [IsOpenImmersion j] :
    cbcOpenRestriction d j inferInstance ≅ completedModulePullback j d :=
  (@asIso _ _ _ _ (cbcPullToRestriction d j) (cbcPullToRestriction_isIso d j)).symm ≪≫
    eqToIso (cbcDatumModulePull_eq d j).symm

private theorem cbcOpenModuleAdjunction_eq {U Z : Scheme.{u}} (j : U ⟶ Z) [IsOpenImmersion j] :
    cbcOpenModuleAdjunction d j =
      (cbcOpenAdjunction d j inferInstance).ofNatIsoRight (cbcOpenPullIso d j) := by
  apply Adjunction.ext
  ext M
  simp [cbcOpenModuleAdjunction, cbcOpenPullIso]


private theorem conjugateEquiv_eqToHom_of_unit {C D : Type*} [Category C] [Category D]
    {GD GA : C ⥤ D} {P : D ⥤ C} (adjD : GD ⊣ P) (adjA : GA ⊣ P) (e : GD = GA)
    (hu : ∀ M, adjD.unit.app M ≫ P.map ((eqToHom e).app M) = adjA.unit.app M) :
    conjugateEquiv adjA adjD (eqToHom e) = 𝟙 P := by
  subst e
  obtain rfl : adjD = adjA := Adjunction.ext (by ext M; simpa using hu M)
  simp

private theorem cbcPullToRestriction_eq {U Z : Scheme.{u}} (j : U ⟶ Z) [IsOpenImmersion j] :
    cbcPullToRestriction d j = ((proEtaleRingModuleAdjunction j (d.completedRing Z)
      (d.completedRing U) (d.integralRingIso j)).leftAdjointUniq
        (cbcRestrictionAdjunction d j)).hom := by
  have hu : cbcRestrictionUnit d j = (cbcRestrictionAdjunction d j).unit := by
    apply (cbcRestrictionUnit_existsUnique d j).unique
    · exact (cbcRestrictionUnit_existsUnique d j).choose_spec.1
    · exact cbcRestrictionAdjunction_unit d j
  apply ((proEtaleRingModuleAdjunction j (d.completedRing Z) (d.completedRing U)
    (d.integralRingIso j)).whiskerRight (proEtaleRingModules Z (d.completedRing Z))).homEquiv
      (𝟭 _) (cbcOpenRestriction d j inferInstance) |>.injective
  rw [cbcPullToRestriction, Equiv.apply_symm_apply, hu]
  apply NatTrans.ext
  funext M
  exact (Adjunction.homEquiv_leftAdjointUniq_hom_app _ _ M).symm

private theorem cbcOpenPullIso_hom_conj {U Z : Scheme.{u}} (j : U ⟶ Z) [IsOpenImmersion j] :
    conjugateEquiv (pbcActualModuleAdjunction j d) (cbcRestrictionAdjunction d j)
      (cbcOpenPullIso d j).hom = 𝟙 _ := by
  have := cbcPullToRestriction_isIso d j
  have hρ : inv (cbcPullToRestriction d j) = (conjugateEquiv (proEtaleRingModuleAdjunction j
      (d.completedRing Z) (d.completedRing U) (d.integralRingIso j))
        (cbcRestrictionAdjunction d j)).symm (𝟙 _) := by
    refine IsIso.inv_eq_of_hom_inv_id ?_
    rw [cbcPullToRestriction_eq]
    simp [Adjunction.leftAdjointUniq]
  have he := conjugateEquiv_eqToHom_of_unit (proEtaleRingModuleAdjunction j (d.completedRing Z)
    (d.completedRing U) (d.integralRingIso j)) (pbcActualModuleAdjunction j d)
    (cbcDatumModulePull_eq d j).symm (pbcModuleAdjunction_unit_compat j d)
  simp only [cbcOpenPullIso, Iso.trans_hom, Iso.symm_hom, asIso_inv, eqToIso.hom]
  rw [← conjugateEquiv_comp _ (proEtaleRingModuleAdjunction j (d.completedRing Z)
    (d.completedRing U) (d.integralRingIso j)) _, hρ, Equiv.apply_symm_apply,
    Category.comp_id]
  exact he

private theorem cbcOpenPullIso_inv_conj {U Z : Scheme.{u}} (j : U ⟶ Z) [IsOpenImmersion j] :
    conjugateEquiv (cbcRestrictionAdjunction d j) (pbcActualModuleAdjunction j d)
      (cbcOpenPullIso d j).inv = 𝟙 _ := by
  have := cbcPullToRestriction_isIso d j
  have hρ : cbcPullToRestriction d j = (conjugateEquiv (cbcRestrictionAdjunction d j)
      (proEtaleRingModuleAdjunction j (d.completedRing Z) (d.completedRing U)
        (d.integralRingIso j))).symm (𝟙 _) := by
    rw [cbcPullToRestriction_eq]
    simp [Adjunction.leftAdjointUniq]
  have hu (M : pbcModules Z (pbcAdicCompletion Z d)) :
      (pbcActualModuleAdjunction j d).unit.app M ≫
        (pbcActualModulePush j d).map ((eqToHom (cbcDatumModulePull_eq d j)).app M) =
      (proEtaleRingModuleAdjunction j (d.completedRing Z) (d.completedRing U)
        (d.integralRingIso j)).unit.app M := by
    rw [← pbcModuleAdjunction_unit_compat j d M, Category.assoc, ← Functor.map_comp,
      eqToHom_app, eqToHom_app, eqToHom_trans, eqToHom_refl, CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  have he := conjugateEquiv_eqToHom_of_unit (pbcActualModuleAdjunction j d)
    (proEtaleRingModuleAdjunction j (d.completedRing Z) (d.completedRing U) (d.integralRingIso j))
    (cbcDatumModulePull_eq d j) hu
  simp only [cbcOpenPullIso, Iso.trans_inv, Iso.symm_inv, asIso_hom, eqToIso.inv]
  rw [← conjugateEquiv_comp _ (proEtaleRingModuleAdjunction j (d.completedRing Z)
    (d.completedRing U) (d.integralRingIso j)) _, hρ, Equiv.apply_symm_apply,
    Category.id_comp]
  exact he

private theorem pbcActualModuleAdjunction_eqToHom {S T : Scheme.{u}} {m₁ m₂ : S ⟶ T}
    (hm : m₁ = m₂) :
    conjugateEquiv (pbcActualModuleAdjunction m₂ d) (pbcActualModuleAdjunction m₁ d)
      (eqToIso (congrArg (fun m ↦ completedModulePullback m d) hm)).hom =
      eqToHom (congrArg (fun m ↦ completedModuleDirectImage m d) hm.symm) := by
  subst hm
  simp

/-- Restriction of sections along two composable morphisms is restriction along the
composite. -/
private theorem sheafOfModules_map_map_apply {C : Type*} [Category C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u + 1}} (N : SheafOfModules.{u + 1} R)
    {X Y W : C} (f : X ⟶ Y) (g : Y ⟶ W) (x : N.val.obj (Opposite.op W)) :
    N.val.map f.op (N.val.map g.op x) = N.val.map (f ≫ g).op x := by
  rw [op_comp, PresheafOfModules.map_comp]
  rfl

/-- Restriction of sections along an isomorphism and then along its inverse is the
identity. -/
private theorem sheafOfModules_map_inv_hom_apply {C : Type*} [Category C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u + 1}} (N : SheafOfModules.{u + 1} R)
    {X Y : C} (e : X ≅ Y) (x : N.val.obj (Opposite.op X)) :
    N.val.map e.hom.op (N.val.map e.inv.op x) = x := by
  rw [sheafOfModules_map_map_apply, e.hom_inv_id, op_id, PresheafOfModules.map_id]
  rfl

/-- Sections of the inverse of a natural isomorphism of sheaf-of-modules valued functors undo
the sections of the isomorphism. -/
private theorem sheafOfModules_iso_inv_hom_apply {C : Type*} [Category C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u + 1}} {E : Type*} [Category E]
    {F G : E ⥤ SheafOfModules.{u + 1} R} (e : F ≅ G) (N : E) (X : Cᵒᵖ)
    (y : (F.obj N).val.obj X) :
    (e.inv.app N).val.app X ((e.hom.app N).val.app X y) = y := by
  rw [← ConcreteCategory.comp_apply, ← PresheafOfModules.comp_app, ← SheafOfModules.comp_val,
    Iso.hom_inv_id_app]
  rfl

/-- Base change along a reflexive equality is the identity. -/
private theorem pullbackCongr_refl_hom_app {C : Type*} [Category C] {P : MorphismProperty C}
    {X Y : C} (f : X ⟶ Y) [P.HasPullbacksAlong f] [P.IsStableUnderBaseChangeAlong f]
    (B : P.Over ⊤ Y) :
    (MorphismProperty.Over.pullbackCongr (Q := ⊤) (rfl : f = f)).hom.app B = 𝟙 _ := by
  ext
  apply pullback.hom_ext <;> simp

/-- Sections of the inverse of the direct-image composition comparison are restriction along
the inverse fiber-product pasting isomorphism. -/
private theorem pbcActualModuleDirectCompIso_inv_apply {V W Z : Scheme.{u}} (h : Z ⟶ W)
    (k : W ⟶ V) (N : pbcModules Z (pbcAdicCompletion Z d)) (U : V.ProEt)
    (m : ((pbcActualModulePush (h ≫ k) d).obj N).val.obj (Opposite.op U)) :
    ((pbcActualModuleDirectCompIso h k d).inv.app N).val.app (Opposite.op U) m =
      N.val.map ((MorphismProperty.Over.pullbackComp h k).inv.app U).op m := by
  have hh : ((pbcActualModuleDirectCompIso h k d).hom.app N).val.app (Opposite.op U)
      (N.val.map ((MorphismProperty.Over.pullbackComp h k).inv.app U).op m) = m :=
    ((pbcActualModuleDirectCompIso_exists h k d).exists.choose_spec N U _).trans
      (sheafOfModules_map_inv_hom_apply N ((MorphismProperty.Over.pullbackComp h k).app U) m)
  calc _ = ((pbcActualModuleDirectCompIso h k d).inv.app N).val.app (Opposite.op U)
        (((pbcActualModuleDirectCompIso h k d).hom.app N).val.app (Opposite.op U)
          (N.val.map ((MorphismProperty.Over.pullbackComp h k).inv.app U).op m)) := by
        rw [hh]
    _ = _ := sheafOfModules_iso_inv_hom_apply _ N _ _

/-- Sections of a composite of natural transformations of sheaf-of-modules valued functors. -/
private theorem sheafOfModules_natTrans_comp_apply {C : Type*} [Category C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u + 1}} {E : Type*} [Category E]
    {F G H : E ⥤ SheafOfModules.{u + 1} R} (α : F ⟶ G) (β : G ⟶ H) (N : E) (X : Cᵒᵖ)
    (y : (F.obj N).val.obj X) :
    ((α ≫ β).app N).val.app X y = (β.app N).val.app X ((α.app N).val.app X y) :=
  rfl

/-- Sections of a natural transformation into a direct image followed by an `eqToHom` between
direct images along equal morphisms: restriction along the base change isomorphism of the
equality. -/
private theorem completedModuleDirectImage_comp_eqToHom_apply {S T : Scheme.{u}}
    {m₁ m₂ : S ⟶ T} (e : m₁ = m₂) {F : pbcModules S (pbcAdicCompletion S d) ⥤
      pbcModules T (pbcAdicCompletion T d)} (θ : F ⟶ pbcActualModulePush m₁ d)
    (N : pbcModules S (pbcAdicCompletion S d)) (U : T.ProEt)
    (x : (F.obj N).val.obj (Opposite.op U)) :
    ((θ ≫ eqToHom (congrArg (fun m ↦ completedModuleDirectImage m d) e)).app N).val.app
        (Opposite.op U) x =
      N.val.map ((MorphismProperty.Over.pullbackCongr e.symm).hom.app U).op
        ((θ.app N).val.app (Opposite.op U) x) := by
  subst e
  rw [eqToHom_refl, Category.comp_id, pullbackCongr_refl_hom_app]
  simp
  rfl

/-- Sections of the direct-image composition comparison are restriction along the
fiber-product pasting isomorphism. -/
private theorem pbcActualModuleDirectCompIso_hom_apply {V W Z : Scheme.{u}} (h : Z ⟶ W)
    (k : W ⟶ V) (N : pbcModules Z (pbcAdicCompletion Z d)) (U : V.ProEt)
    (m : ((pbcActualModulePush h d ⋙ pbcActualModulePush k d).obj N).val.obj
      (Opposite.op U)) :
    ((pbcActualModuleDirectCompIso h k d).hom.app N).val.app (Opposite.op U) m =
      N.val.map ((MorphismProperty.Over.pullbackComp h k).hom.app U).op m :=
  (pbcActualModuleDirectCompIso_exists h k d).exists.choose_spec N U m

/-- Sections of the pasting of two direct-image composition comparisons along a commutative
square are restriction along the pasting of the fiber-product isomorphisms. -/
private theorem pbcActualModuleDirectCompIso_paste_apply {U U' Z Z' : Scheme.{u}}
    (h₁ : U' ⟶ U) (k₁ : U ⟶ Z) (h₂ : U' ⟶ Z') (k₂ : Z' ⟶ Z) (w : h₂ ≫ k₂ = h₁ ≫ k₁)
    (N : pbcModules U' (pbcAdicCompletion U' d)) (V : Z.ProEt)
    (x : ((pbcActualModulePush h₂ d ⋙ pbcActualModulePush k₂ d).obj N).val.obj
      (Opposite.op V)) :
    (((pbcActualModuleDirectCompIso h₂ k₂ d).hom ≫
        eqToHom (congrArg (fun m ↦ completedModuleDirectImage m d) w) ≫
          (pbcActualModuleDirectCompIso h₁ k₁ d).inv).app N).val.app (Opposite.op V) x =
      N.val.map ((MorphismProperty.Over.pullbackComp h₁ k₁).inv.app V ≫
        (MorphismProperty.Over.pullbackCongr w.symm).hom.app V ≫
          (MorphismProperty.Over.pullbackComp h₂ k₂).hom.app V).op x := by
  rw [← Category.assoc, sheafOfModules_natTrans_comp_apply, pbcActualModuleDirectCompIso_inv_apply,
    completedModuleDirectImage_comp_eqToHom_apply d w, pbcActualModuleDirectCompIso_hom_apply,
    sheafOfModules_map_map_apply, sheafOfModules_map_map_apply, Category.assoc]

/-- Morphisms into an iterated base change are determined by their components to the original
object. -/
private theorem over_pullback_pullback_hom_ext {C : Type*} [Category C]
    {P : MorphismProperty C} {U' Z' Z : C} {j' : U' ⟶ Z'} {g : Z' ⟶ Z}
    [P.HasPullbacksAlong g] [P.IsStableUnderBaseChangeAlong g] [P.HasPullbacksAlong j']
    [P.IsStableUnderBaseChangeAlong j'] {V : P.Over ⊤ Z} {A : P.Over ⊤ U'}
    (f₁ f₂ : A ⟶ (MorphismProperty.Over.pullback P ⊤ j').obj
      ((MorphismProperty.Over.pullback P ⊤ g).obj V))
    (h : f₁.left ≫ pullback.fst _ j' ≫ pullback.fst V.hom g =
      f₂.left ≫ pullback.fst _ j' ≫ pullback.fst V.hom g) : f₁ = f₂ := by
  ext
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · simpa using h
    · rw [Category.assoc, Category.assoc]
      erw [pullback.condition]
      exact (MorphismProperty.Over.w_assoc f₁ j').trans (MorphismProperty.Over.w_assoc f₂ j').symm
  · exact (MorphismProperty.Over.w f₁).trans (MorphismProperty.Over.w f₂).symm

/-- Pasting the unit of the open adjunction, the Beck–Chevalley comparison and the counit of
the open adjunction is the canonical identification of the iterated base changes along the two
sides of a commutative square. -/
private theorem mapPullbackAdj_pullbackMapComparison_paste {C : Type*} [Category C]
    {P : MorphismProperty C} [P.IsStableUnderComposition] {U' U Z' Z : C} {gu : U' ⟶ U}
    {j' : U' ⟶ Z'} {j : U ⟶ Z} {g : Z' ⟶ Z} (hj : P j) (hj' : P j')
    [P.HasPullbacksAlong gu] [P.IsStableUnderBaseChangeAlong gu] [P.HasPullbacksAlong g]
    [P.IsStableUnderBaseChangeAlong g] [P.HasPullbacksAlong j] [P.IsStableUnderBaseChangeAlong j]
    [P.HasPullbacksAlong j'] [P.IsStableUnderBaseChangeAlong j'] (sq : CommSq gu j' j g)
    (V : P.Over ⊤ Z) :
    (MorphismProperty.Over.mapPullbackAdj P ⊤ j' hj' trivial).unit.app
        ((MorphismProperty.Over.pullback P ⊤ gu).obj
          ((MorphismProperty.Over.pullback P ⊤ j).obj V)) ≫
      (MorphismProperty.Over.pullback P ⊤ j').map
        ((MorphismProperty.Over.pullbackMapComparison hj hj' sq).app
          ((MorphismProperty.Over.pullback P ⊤ j).obj V)) ≫
      (MorphismProperty.Over.pullback P ⊤ j').map ((MorphismProperty.Over.pullback P ⊤ g).map
        ((MorphismProperty.Over.mapPullbackAdj P ⊤ j hj trivial).counit.app V)) =
      (MorphismProperty.Over.pullbackComp gu j).inv.app V ≫
        (MorphismProperty.Over.pullbackCongr sq.w).hom.app V ≫
          (MorphismProperty.Over.pullbackComp j' g).hom.app V := by
  apply over_pullback_pullback_hom_ext
  simp only [Category.assoc, MorphismProperty.Comma.comp_left,
    MorphismProperty.Over.mapPullbackAdj_unit_app, MorphismProperty.Over.mapPullbackAdj_counit_app,
    MorphismProperty.Over.pullback_map_left, MorphismProperty.Over.pullbackMapComparison_app_left,
    MorphismProperty.Over.homMk_hom, Over.homMk_left, Functor.id_obj, Functor.comp_obj,
    pullback.lift_fst_assoc, pullback.lift_fst,
    MorphismProperty.Over.pullbackComp_inv_app_left]
  have : HasPullback (((MorphismProperty.Over.pullback P ⊤ gu).obj
      ((MorphismProperty.Over.pullback P ⊤ j).obj V)).hom ≫ j') j' :=
    inferInstanceAs (HasPullback ((MorphismProperty.Over.map ⊤ hj').obj
      ((MorphismProperty.Over.pullback P ⊤ gu).obj
        ((MorphismProperty.Over.pullback P ⊤ j).obj V))).hom j')
  have : HasPullback (((MorphismProperty.Over.pullback P ⊤ j).obj V).hom ≫ j) g :=
    inferInstanceAs (HasPullback ((MorphismProperty.Over.map ⊤ hj).obj
      ((MorphismProperty.Over.pullback P ⊤ j).obj V)).hom g)
  erw [pullback.lift_fst_assoc, Category.id_comp, pullback.lift_fst_assoc,
    MorphismProperty.Over.pullbackComp_left_fst_fst,
    MorphismProperty.Over.pullbackCongr_hom_app_left_fst]
  simp
  rfl

/-- Components of the mate of a square of functors. -/
private theorem mateEquiv_app_eq {C₁ D₁ C₂ D₂ : Type*} [Category C₁] [Category D₁]
    [Category C₂] [Category D₂] {G : C₁ ⥤ C₂} {H : D₁ ⥤ D₂} {L₁ : C₁ ⥤ D₁} {R₁ : D₁ ⥤ C₁}
    {L₂ : C₂ ⥤ D₂} {R₂ : D₂ ⥤ C₂} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (α : G ⋙ L₂ ⟶ L₁ ⋙ H) (X : D₁) :
    (mateEquiv adj₁ adj₂ α).app X = adj₂.unit.app (G.obj (R₁.obj X)) ≫
      R₂.map (α.app (R₁.obj X) ≫ H.map (adj₁.counit.app X)) := by
  simp [mateEquiv]

/-- Sections of a composite of morphisms of sheaves of modules. -/
private theorem sheafOfModules_comp_apply {C : Type*} [Category C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u + 1}}
    {M₁ M₂ M₃ : SheafOfModules.{u + 1} R} (f : M₁ ⟶ M₂) (g : M₂ ⟶ M₃) (X : Cᵒᵖ)
    (y : M₁.val.obj X) :
    (f ≫ g).val.app X y = g.val.app X (f.val.app X y) :=
  rfl

/-- Sections of the counit of the open restriction adjunction are restriction along the unit of
the open-site adjunction. -/
private theorem cbcRestrictionAdjunction_counit {U T : Scheme.{u}} (j : U ⟶ T)
    [IsOpenImmersion j] (N : pbcModules U (pbcAdicCompletion U d)) (W : U.ProEt)
    (x : ((proEtaleRingModuleDirectImage j (d.completedRing T) (d.completedRing U)
      (d.integralRingIso j) ⋙ cbcOpenRestriction d j inferInstance).obj N).val.obj
        (Opposite.op W)) :
    ((cbcRestrictionAdjunction d j).counit.app N).val.app (Opposite.op W) x =
      N.val.map ((MorphismProperty.Over.mapPullbackAdj @WeaklyEtale ⊤ j
        (inferInstance : WeaklyEtale j) trivial).unit.app W).op x := by
  unfold cbcRestrictionAdjunction
  rfl

/-- Restriction of sections along three composable morphisms is restriction along the
composite. -/
private theorem sheafOfModules_map_map_map_apply {C : Type*} [Category C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u + 1}} (N : SheafOfModules.{u + 1} R)
    {X Y W T : C} (f : X ⟶ Y) (g : Y ⟶ W) (h : W ⟶ T) (x : N.val.obj (Opposite.op T)) :
    N.val.map f.op (N.val.map g.op (N.val.map h.op x)) = N.val.map (f ≫ g ≫ h).op x := by
  rw [sheafOfModules_map_map_apply, sheafOfModules_map_map_apply, Category.assoc]

/-- Sections of the transposed underived open base change are restriction along the pasting of
the open-site adjunction unit, the base change comparison and the open-site counit. -/
private theorem cbcRightExchange_mate_apply [IsOpenImmersion j] [IsOpenImmersion j']
    (sq : OpenImmersionSquare gu j' j g) (N : pbcModules U' (pbcAdicCompletion U' d))
    (V : Z.ProEt)
    (x : ((proEtaleRingModuleDirectImage j' (d.completedRing Z') (d.completedRing U')
      (d.integralRingIso j') ⋙ cbcCompletedModuleDirectImage d g).obj N).val.obj
        (Opposite.op V)) :
    ((mateEquiv (cbcRestrictionAdjunction d j') (cbcRestrictionAdjunction d j)
        (cbcRightExchange d sq)).app N).val.app (Opposite.op V) x =
      N.val.map ((MorphismProperty.Over.mapPullbackAdj @WeaklyEtale ⊤ j'
          (inferInstance : WeaklyEtale j') trivial).unit.app
            ((proEtaleBaseChange gu).obj ((proEtaleBaseChange j).obj V)) ≫
        (proEtaleBaseChange j').map ((MorphismProperty.Over.pullbackMapComparison
          (cbcOpenWeaklyEtale j sq.isOpenImmersion) (cbcOpenWeaklyEtale j' sq.isOpenImmersion')
            sq.toCommSq).app ((proEtaleBaseChange j).obj V)) ≫
        (proEtaleBaseChange j').map ((proEtaleBaseChange g).map
          ((MorphismProperty.Over.mapPullbackAdj @WeaklyEtale ⊤ j
            (inferInstance : WeaklyEtale j) trivial).counit.app V))).op x := by
  rw [mateEquiv_app_eq, sheafOfModules_comp_apply]
  refine (congrArg _ (cbcRestrictionAdjunction_unit d j _ V x)).trans ?_
  rw [Functor.map_comp, sheafOfModules_comp_apply]
  refine (congrArg _ ((cbcRightExchange_exists d sq).exists.choose_spec _
    (Opposite.op ((proEtaleBaseChange j).obj V)) _)).trans ?_
  refine (cbcRestrictionAdjunction_counit d j' N _ _).trans ?_
  exact sheafOfModules_map_map_map_apply N _ _ ((proEtaleBaseChange j').map
    ((proEtaleBaseChange g).map ((MorphismProperty.Over.mapPullbackAdj @WeaklyEtale ⊤ j
      (inferInstance : WeaklyEtale j) trivial).counit.app V))) x

/-- Transposed to direct images, underived open base change is the pasting of the composition
comparisons of direct images. On sections over `V`, both sides are restriction along the
canonical identification of the iterated fiber products `V ×_Z U ×_U U'` and
`V ×_Z Z' ×_{Z'} U'`. -/
private theorem cbcRightExchange_mate_core [IsOpenImmersion j] [IsOpenImmersion j']
    (sq : OpenImmersionSquare gu j' j g) :
    mateEquiv (cbcRestrictionAdjunction d j') (cbcRestrictionAdjunction d j)
        (cbcRightExchange d sq) =
      (pbcActualModuleDirectCompIso j' g d).hom ≫
        eqToHom (congrArg (fun m ↦ completedModuleDirectImage m d) sq.w.symm) ≫
        (pbcActualModuleDirectCompIso gu j d).inv := by
  -- Retyped with `pbcActualModulePush` throughout: the kernel checks the sectionwise
  -- comparison cheaply only when both sides name the direct images in the same way.
  have key : @Eq (pbcActualModulePush j' d ⋙ pbcActualModulePush g d ⟶
        pbcActualModulePush gu d ⋙ pbcActualModulePush j d)
      (mateEquiv (cbcRestrictionAdjunction d j') (cbcRestrictionAdjunction d j)
        (cbcRightExchange d sq))
      ((pbcActualModuleDirectCompIso j' g d).hom ≫
        eqToHom (congrArg (fun m ↦ completedModuleDirectImage m d) sq.w.symm) ≫
        (pbcActualModuleDirectCompIso gu j d).inv) := by
    apply NatTrans.ext
    funext N
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro ⟨V⟩
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have hμρ : (MorphismProperty.Over.mapPullbackAdj @WeaklyEtale ⊤ j'
          (inferInstance : WeaklyEtale j') trivial).unit.app
            ((proEtaleBaseChange gu).obj ((proEtaleBaseChange j).obj V)) ≫
        (proEtaleBaseChange j').map ((MorphismProperty.Over.pullbackMapComparison
          (cbcOpenWeaklyEtale j sq.isOpenImmersion) (cbcOpenWeaklyEtale j' sq.isOpenImmersion')
            sq.toCommSq).app ((proEtaleBaseChange j).obj V)) ≫
        (proEtaleBaseChange j').map ((proEtaleBaseChange g).map
          ((MorphismProperty.Over.mapPullbackAdj @WeaklyEtale ⊤ j
            (inferInstance : WeaklyEtale j) trivial).counit.app V)) =
        (MorphismProperty.Over.pullbackComp gu j).inv.app V ≫
          (MorphismProperty.Over.pullbackCongr sq.w.symm.symm).hom.app V ≫
            (MorphismProperty.Over.pullbackComp j' g).hom.app V := by
      exact mapPullbackAdj_pullbackMapComparison_paste _ _ sq.toCommSq V
    exact (cbcRightExchange_mate_apply d sq N V x).trans
      ((congrArg (fun f : (proEtaleBaseChange gu).obj ((proEtaleBaseChange j).obj V) ⟶
          (proEtaleBaseChange j').obj ((proEtaleBaseChange g).obj V) ↦ N.val.map f.op x) hμρ).trans
        (pbcActualModuleDirectCompIso_paste_apply d gu j j' g sq.w.symm N V x).symm)
  exact key

/-- Underived open base change, transposed to direct images, is the pasting of the
composition comparisons of direct images. -/
private theorem cbcRightExchange_mate [IsOpenImmersion j] [IsOpenImmersion j']
    (sq : OpenImmersionSquare gu j' j g) :
    mateEquiv (cbcRestrictionAdjunction d j') (cbcRestrictionAdjunction d j)
        (cbcRightExchange d sq) =
      conjugateEquiv ((cbcModulePullbackAdjunction d g).comp (cbcRestrictionAdjunction d j'))
        ((cbcRestrictionAdjunction d j).comp (cbcModulePullbackAdjunction d gu))
        (Functor.whiskerRight (cbcOpenPullIso d j).hom _ ≫
          ((pbcActualModulePullCompIso gu j d).symm ≪≫
            eqToIso (congrArg (fun m ↦ completedModulePullback m d) sq.w) ≪≫
            pbcActualModulePullCompIso j' g d).hom ≫
          Functor.whiskerLeft _ (cbcOpenPullIso d j').inv) := by
  rw [cbcModulePullbackAdjunction_eq, cbcModulePullbackAdjunction_eq]
  refine Eq.trans ?_ (Adjunction.conjugateEquiv_pasting (cbcRestrictionAdjunction d j)
      (cbcRestrictionAdjunction d j') (pbcActualModuleAdjunction j d)
      (pbcActualModuleAdjunction j' d) (pbcActualModuleAdjunction g d)
      (pbcActualModuleAdjunction gu d) (pbcActualModuleAdjunction (gu ≫ j) d)
      (pbcActualModuleAdjunction (j' ≫ g) d) _ _ _ (cbcOpenPullIso_hom_conj d j) _
      (cbcOpenPullIso_inv_conj d j') (pbcActualModuleDirectCompIso gu j d) _ rfl
      (pbcActualModuleDirectCompIso j' g d) _ rfl _ _
      (pbcActualModuleAdjunction_eqToHom d sq.w)).symm
  rw [cbcRightExchange_mate_core]
  simp

/-- Underived open base change is the mate of the module pullback square. -/
theorem cbcUnderivedInverseExchange_eq_mate [IsOpenImmersion j] [IsOpenImmersion j']
    (sq : OpenImmersionSquare gu j' j g) :
    cbcUnderivedInverseExchange d sq =
      (mateEquiv (cbcOpenModuleAdjunction d j) (cbcOpenModuleAdjunction d j')).symm
        ((pbcActualModulePullCompIso gu j d).symm ≪≫
          eqToIso (congrArg (fun m ↦ completedModulePullback m d) sq.w) ≪≫
          pbcActualModulePullCompIso j' g d).hom := by
  rw [cbcOpenModuleAdjunction_eq, cbcOpenModuleAdjunction_eq]
  exact Adjunction.conjugateEquiv_symm_eq_mateEquiv_symm _ _ _ _ _ _
    (cbcRestrictionAdjunction d j) (cbcRestrictionAdjunction d j') _ _ (cbcRightExchange_mate d sq)

private theorem cbcActualModulePullIso_eqToHom {S T : Scheme.{u}} {m₁ m₂ : S ⟶ T}
    (hm : m₁ = m₂) :
    (eqToIso (congrArg (fun a ↦ pbcActualDerivedPull a d) hm.symm)).hom ≫
        (cbcActualModulePullIso d m₁).hom =
      (cbcActualModulePullIso d m₂).hom ≫
        (Functor.mapDerivedCategoryNatIso
          (eqToIso (congrArg (fun a ↦ completedModulePullback a d) hm))).inv := by
  subst hm
  rw [eqToIso_refl, eqToIso_refl, Iso.refl_hom, Category.id_comp,
    ← Functor.mapDerivedCategoryNatIso_symm, Iso.refl_symm, Functor.mapDerivedCategoryNatIso_refl]
  exact (Category.comp_id _).symm

/-- The ordinary open exchange is a left inverse of the mate of the pullback square. -/
theorem cbcDatumOrdinaryExchange_comp_mate [IsOpenImmersion j] [IsOpenImmersion j']
    (sq : OpenImmersionSquare gu j' j g) :
    cbcDatumOrdinaryExchange d sq ≫
        (mateEquiv (cbcDerivedOpenAdjunction d j) (cbcDerivedOpenAdjunction d j')).symm
          (cbcDatumPullSquareIso d sq).hom = 𝟙 _ :=
  Adjunction.exchange_comp_mate_of_transport (cbcOpenModuleAdjunction d j)
    (cbcOpenModuleAdjunction d j') (pbcActualModulePullCompIso gu j d)
    (pbcActualModulePullCompIso j' g d)
    (eqToIso (congrArg (fun m ↦ completedModulePullback m d) sq.w))
    (asIso (cbcUnderivedInverseExchange d sq)) (cbcUnderivedInverseExchange_eq_mate d sq)
    (cbcActualModulePullIso d j) (cbcActualModulePullIso d gu) (cbcActualModulePullIso d g)
    (cbcActualModulePullIso d j') (cbcActualModulePullIso d (gu ≫ j))
    (cbcActualModulePullIso d (j' ≫ g)) (cbcDatumModulePullIso d j)
    (cbcDatumModulePullIso d gu) (cbcDatumModulePullIso d g) (cbcDatumModulePullIso d j')
    (cbcDatumOrdinaryTransport d j) (by ext; simp [cbcActualModulePullIso])
    (cbcDatumOrdinaryTransport d gu) (by ext; simp [cbcActualModulePullIso])
    (cbcDatumOrdinaryTransport d g) (by ext; simp [cbcActualModulePullIso])
    (cbcDatumOrdinaryTransport d j') (by ext; simp [cbcActualModulePullIso])
    (pbcActualDerivedPullCompIso gu j d) (pbcActualDerivedPullCompIso_eq d gu j)
    (pbcActualDerivedPullCompIso j' g d) (pbcActualDerivedPullCompIso_eq d j' g)
    (eqToIso (congrArg (fun a ↦ pbcActualDerivedPull a d) sq.w.symm))
    (cbcActualModulePullIso_eqToHom d sq.w)
    (pbcActualCompletedPullSquareIso d sq.toChosenCartesianSquare) rfl
    (cbcDatumPullSquareIso d sq) rfl
    (cbcDerivedOpenAdjunction d j) (cbcDerivedOpenAdjunction d j')
    (cbcOpenModuleAdjunction_unitNormalized d j) (cbcOpenModuleAdjunction_unitNormalized d j')
    (cbcDerivedInverseExchange d sq) (cbcDerivedInverseExchange_eq d sq)
    (cbcDatumOrdinaryExchange d sq) rfl

/-- The mate of the pullback square is a left inverse of the ordinary open exchange. -/
theorem cbcDatumOrdinaryExchange_mate_comp [IsOpenImmersion j] [IsOpenImmersion j']
    (sq : OpenImmersionSquare gu j' j g) :
    (mateEquiv (cbcDerivedOpenAdjunction d j) (cbcDerivedOpenAdjunction d j')).symm
        (cbcDatumPullSquareIso d sq).hom ≫ cbcDatumOrdinaryExchange d sq = 𝟙 _ := by
  have : IsIso (cbcDatumOrdinaryExchange d sq) := by
    unfold cbcDatumOrdinaryExchange cbcOrdinaryExchange
    infer_instance
  have h := cbcDatumOrdinaryExchange_comp_mate d sq
  rw [← IsIso.eq_inv_comp, Category.comp_id] at h
  rw [h, IsIso.inv_hom_id]

end OrdinaryExchange

end AlgebraicGeometry.Scheme
