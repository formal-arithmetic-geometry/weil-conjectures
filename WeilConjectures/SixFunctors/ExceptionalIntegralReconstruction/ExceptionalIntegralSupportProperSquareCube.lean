/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# Cubes of inverse-image comparisons

This file contains the formal cube arguments used for the proper level square of the étale
proper/open comparison.

## Main definitions

* `WeilConjectures.ExceptionalIntegralReconstruction.IsRepresentativeSquare`: a square of
  functors on derived categories of abelian categories which is the localization of a square of
  additive functors on cochain complexes.

## Main statements

* `isRepresentativeSquare_mapDerivedCategory`: an isomorphism of exact functors induces a
  representative square on derived categories.
* `derivedCube_of_representative`, `derivedCube_inv_of_representative`: a cube of derived
  functors whose faces are representative squares commutes when the underlying cube of additive
  functors commutes.
* `rightCube_of_underlying`: transposing a cube of left adjoints through underlying functors.
* `leftCube_of_rightCube`: a cube of left adjoints commutes when the transposed cube of right
  adjoints commutes.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace WeilConjectures.ExceptionalIntegralReconstruction

/-- A square of functors on derived categories which is the localization of the square `α` of
additive functors: the image of `δ` on `Q K` is `α` on `K`, through the factorizations of the four
derived functors. -/
def IsRepresentativeSquare {A₀ A₁ A₂ A₃ : Type*} [Category A₀] [Category A₁] [Category A₂]
    [Category A₃] [Abelian A₀] [Abelian A₁] [Abelian A₂] [Abelian A₃]
    [HasDerivedCategory A₀] [HasDerivedCategory A₁] [HasDerivedCategory A₂]
    [HasDerivedCategory A₃]
    {p : A₀ ⥤ A₁} {q : A₁ ⥤ A₃} {r : A₀ ⥤ A₂} {t : A₂ ⥤ A₃}
    [p.Additive] [q.Additive] [r.Additive] [t.Additive]
    {pD : DerivedCategory A₀ ⥤ DerivedCategory A₁} {qD : DerivedCategory A₁ ⥤ DerivedCategory A₃}
    {rD : DerivedCategory A₀ ⥤ DerivedCategory A₂} {tD : DerivedCategory A₂ ⥤ DerivedCategory A₃}
    (φp : DerivedCategory.Q ⋙ pD ≅ p.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)
    (φq : DerivedCategory.Q ⋙ qD ≅ q.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)
    (φr : DerivedCategory.Q ⋙ rD ≅ r.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)
    (φt : DerivedCategory.Q ⋙ tD ≅ t.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)
    (α : p ⋙ q ⟶ r ⋙ t) (δ : pD ⋙ qD ⟶ rD ⋙ tD) : Prop :=
  ∀ K, δ.app (DerivedCategory.Q.obj K) ≫ tD.map (φr.hom.app K) ≫
      φt.hom.app ((r.mapHomologicalComplex (.up ℤ)).obj K) =
    qD.map (φp.hom.app K) ≫ φq.hom.app ((p.mapHomologicalComplex (.up ℤ)).obj K) ≫
      DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex α (.up ℤ)).app K)

/-- The square induced on derived categories by an isomorphism `e : p ⋙ q ≅ r ⋙ t` of exact
functors, through the composition isomorphisms, is a representative square for `e`. -/
theorem isRepresentativeSquare_mapDerivedCategory {A₀ A₁ A₂ A₃ : Type*} [Category A₀]
    [Category A₁] [Category A₂] [Category A₃] [Abelian A₀] [Abelian A₁] [Abelian A₂] [Abelian A₃]
    [HasDerivedCategory A₀] [HasDerivedCategory A₁] [HasDerivedCategory A₂]
    [HasDerivedCategory A₃]
    {p : A₀ ⥤ A₁} {q : A₁ ⥤ A₃} {r : A₀ ⥤ A₂} {t : A₂ ⥤ A₃}
    [p.Additive] [q.Additive] [r.Additive] [t.Additive]
    [PreservesFiniteLimits p] [PreservesFiniteColimits p]
    [PreservesFiniteLimits q] [PreservesFiniteColimits q]
    [PreservesFiniteLimits r] [PreservesFiniteColimits r]
    [PreservesFiniteLimits t] [PreservesFiniteColimits t] (e : p ⋙ q ≅ r ⋙ t) :
    IsRepresentativeSquare p.mapDerivedCategoryFactors q.mapDerivedCategoryFactors
      r.mapDerivedCategoryFactors t.mapDerivedCategoryFactors e.hom
      (Functor.mapDerivedCategoryCompIso p q ≪≫ Functor.mapDerivedCategoryNatIso e ≪≫
        (Functor.mapDerivedCategoryCompIso r t).symm).hom := by
  intro K
  have h₁ := Functor.mapDerivedCategoryCompIso_fac r t K
  have h₂ := Functor.mapDerivedCategoryNatIso_fac e K
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Category.assoc,
    Functor.mapDerivedCategoryCompIso_hom_app_Q_obj]
  have h₃ : (Functor.mapDerivedCategoryCompIso r t).inv.app (DerivedCategory.Q.obj K) ≫
      t.mapDerivedCategory.map (r.mapDerivedCategoryFactors.hom.app K) ≫
      t.mapDerivedCategoryFactors.hom.app ((r.mapHomologicalComplex (.up ℤ)).obj K) =
      (r ⋙ t).mapDerivedCategoryFactors.hom.app K ≫ DerivedCategory.Q.map
        ((Functor.mapHomologicalComplexCompIso (Iso.refl (r ⋙ t)) (.up ℤ)).inv.app K) := by
    rw [← h₁]
    simp [← Functor.map_comp]
  rw [h₃, reassoc_of% h₂, Iso.inv_hom_id_app_assoc]
  simp only [← Functor.map_comp]
  refine congrArg (fun z ↦ _ ≫ _ ≫ (DerivedCategory.Q (C := A₃)).map z) ?_
  ext i
  simp

/-- The diagram chase for `derivedCube_of_representative`, in an arbitrary category. -/
private theorem cube_chase {C : Type*} [Category C]
    {o₀ o₁ o₂ o₃ o₄ o₅ o₆ n₁ n₂ n₃ m₁ m₂ m₃ z₁ z₂ z₃ z₄ z₅ e₁ e₂ e₃ e₄ e₅ e₆ : C}
    {p₁ : o₀ ⟶ o₁} {p₂ : o₁ ⟶ o₂} {p₃ : o₂ ⟶ o₃} {p₄ : o₃ ⟶ o₄} {p₅ : o₄ ⟶ o₅} {p₆ : o₅ ⟶ o₆}
    {q₁ : o₂ ⟶ n₁} {q₂ : n₁ ⟶ o₄} {q₃ : n₁ ⟶ n₂} {q₄ : n₂ ⟶ n₃} {q₅ : n₃ ⟶ o₆}
    {s₁ : o₁ ⟶ m₁} {s₂ : m₁ ⟶ m₂} {s₃ : m₂ ⟶ n₂} {s₄ : m₂ ⟶ m₃} {s₅ : m₃ ⟶ n₃}
    {t₁ : o₀ ⟶ z₁} {t₂ : z₁ ⟶ m₁} {t₃ : z₁ ⟶ z₂} {t₄ : z₂ ⟶ z₃} {t₅ : z₃ ⟶ m₃}
    {w₁ : z₃ ⟶ z₄} {w₂ : z₄ ⟶ z₅} {w₃ : z₅ ⟶ o₆}
    {v₁ : o₀ ⟶ e₁} {v₂ : e₁ ⟶ e₂} {v₃ : e₂ ⟶ o₃}
    {y₁ : e₂ ⟶ e₃} {y₂ : e₃ ⟶ e₄} {y₃ : e₄ ⟶ o₅} {y₄ : e₄ ⟶ z₅}
    {x₁ : e₁ ⟶ e₅} {x₂ : e₅ ⟶ e₃} {x₃ : e₅ ⟶ e₆} {x₄ : e₆ ⟶ z₄} {x₅ : z₂ ⟶ e₆}
    (l₁ : q₁ ≫ q₂ = p₃ ≫ p₄) (l₂ : q₂ ≫ p₅ ≫ p₆ = q₃ ≫ q₄ ≫ q₅)
    (l₃ : p₂ ≫ q₁ ≫ q₃ = s₁ ≫ s₂ ≫ s₃) (l₄ : s₃ ≫ q₄ = s₄ ≫ s₅)
    (l₅ : t₁ ≫ t₂ = p₁ ≫ s₁) (l₆ : t₂ ≫ s₂ ≫ s₄ = t₃ ≫ t₄ ≫ t₅)
    (hc : t₅ ≫ s₅ ≫ q₅ = w₁ ≫ w₂ ≫ w₃)
    (r₁ : v₃ ≫ p₄ ≫ p₅ = y₁ ≫ y₂ ≫ y₃) (r₂ : y₃ ≫ p₆ = y₄ ≫ w₃)
    (r₃ : x₁ ≫ x₂ = v₂ ≫ y₁) (r₄ : x₂ ≫ y₂ ≫ y₄ = x₃ ≫ x₄ ≫ w₂)
    (r₅ : v₁ ≫ x₁ ≫ x₃ = t₁ ≫ t₃ ≫ x₅) (r₆ : x₅ ≫ x₄ = t₄ ≫ w₁) :
    p₁ ≫ p₂ ≫ p₃ ≫ p₄ ≫ p₅ ≫ p₆ = v₁ ≫ v₂ ≫ v₃ ≫ p₄ ≫ p₅ ≫ p₆ := by
  rw [reassoc_of% r₁, r₂, ← reassoc_of% r₃, reassoc_of% r₄, reassoc_of% r₅, reassoc_of% r₆,
    ← reassoc_of% l₁, l₂, reassoc_of% l₃, reassoc_of% l₄, ← reassoc_of% l₅, reassoc_of% l₆, hc]

section DerivedCube

variable {A B C D A' B' C' D' : Type*} [Category A] [Category B] [Category C] [Category D]
  [Category A'] [Category B'] [Category C'] [Category D']
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [Abelian A'] [Abelian B'] [Abelian C'] [Abelian D']
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  [HasDerivedCategory A'] [HasDerivedCategory B'] [HasDerivedCategory C']
  [HasDerivedCategory D']
  {f : A ⥤ B} {gC : A ⥤ C} {h : B ⥤ D} {k : C ⥤ D}
  [f.Additive] [gC.Additive] [h.Additive] [k.Additive]
  {a : A ⥤ A'} {b : B ⥤ B'} {c : C ⥤ C'} {d : D ⥤ D'}
  [a.Additive] [b.Additive] [c.Additive] [d.Additive]
  [PreservesFiniteLimits a] [PreservesFiniteColimits a]
  [PreservesFiniteLimits b] [PreservesFiniteColimits b]
  [PreservesFiniteLimits c] [PreservesFiniteColimits c]
  [PreservesFiniteLimits d] [PreservesFiniteColimits d]
  {f' : A' ⥤ B'} {g' : A' ⥤ C'} {h' : B' ⥤ D'} {k' : C' ⥤ D'}
  [f'.Additive] [g'.Additive] [h'.Additive] [k'.Additive]
  [PreservesFiniteLimits f'] [PreservesFiniteColimits f']
  [PreservesFiniteLimits g'] [PreservesFiniteColimits g']
  [PreservesFiniteLimits h'] [PreservesFiniteColimits h']
  [PreservesFiniteLimits k'] [PreservesFiniteColimits k']
  {FD : DerivedCategory A ⥤ DerivedCategory B} {GD : DerivedCategory A ⥤ DerivedCategory C}
  {HD : DerivedCategory B ⥤ DerivedCategory D} {KD : DerivedCategory C ⥤ DerivedCategory D}
  {φF : DerivedCategory.Q ⋙ FD ≅ f.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q}
  {φG : DerivedCategory.Q ⋙ GD ≅ gC.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q}
  {φH : DerivedCategory.Q ⋙ HD ≅ h.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q}
  {φK : DerivedCategory.Q ⋙ KD ≅ k.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q}

/-- A cube of exact functors whose six faces are fixed on representatives commutes on derived
categories when it commutes on the underlying abelian categories. -/
theorem derivedCube_of_representative
    {lev : gC ⋙ k ⟶ f ⋙ h} {sitY : gC ⋙ c ⟶ a ⋙ g'} {sitZ : h ⋙ d ⟶ b ⋙ h'}
    {pinv : k ⋙ d ⟶ c ⋙ k'} {einv : f ⋙ b ⟶ a ⋙ f'} {bc : g' ⋙ k' ⟶ f' ⋙ h'}
    {sq : GD ⋙ KD ⟶ FD ⋙ HD}
    {eY : GD ⋙ c.mapDerivedCategory ⟶ a.mapDerivedCategory ⋙ g'.mapDerivedCategory}
    {eZ : HD ⋙ d.mapDerivedCategory ⟶ b.mapDerivedCategory ⋙ h'.mapDerivedCategory}
    {iP : KD ⋙ d.mapDerivedCategory ⟶ c.mapDerivedCategory ⋙ k'.mapDerivedCategory}
    {iE : FD ⋙ b.mapDerivedCategory ⟶ a.mapDerivedCategory ⋙ f'.mapDerivedCategory}
    {β : g'.mapDerivedCategory ⋙ k'.mapDerivedCategory ⟶
      f'.mapDerivedCategory ⋙ h'.mapDerivedCategory}
    (hsq : IsRepresentativeSquare φG φK φF φH lev sq)
    (heY : IsRepresentativeSquare φG c.mapDerivedCategoryFactors a.mapDerivedCategoryFactors
      g'.mapDerivedCategoryFactors sitY eY)
    (heZ : IsRepresentativeSquare φH d.mapDerivedCategoryFactors b.mapDerivedCategoryFactors
      h'.mapDerivedCategoryFactors sitZ eZ)
    (hiP : IsRepresentativeSquare φK d.mapDerivedCategoryFactors c.mapDerivedCategoryFactors
      k'.mapDerivedCategoryFactors pinv iP)
    (hiE : IsRepresentativeSquare φF b.mapDerivedCategoryFactors a.mapDerivedCategoryFactors
      f'.mapDerivedCategoryFactors einv iE)
    (hβ : IsRepresentativeSquare g'.mapDerivedCategoryFactors k'.mapDerivedCategoryFactors
      f'.mapDerivedCategoryFactors h'.mapDerivedCategoryFactors bc β)
    (hcube : ∀ M, pinv.app (gC.obj M) ≫ k'.map (sitY.app M) ≫ bc.app (a.obj M) =
      d.map (lev.app M) ≫ sitZ.app (f.obj M) ≫ h'.map (einv.app M))
    (X : DerivedCategory A) :
    iP.app (GD.obj X) ≫ k'.mapDerivedCategory.map (eY.app X) ≫
        β.app (a.mapDerivedCategory.obj X) =
      d.mapDerivedCategory.map (sq.app X) ≫ eZ.app (FD.obj X) ≫
        h'.mapDerivedCategory.map (iE.app X) := by
  have key (J : CochainComplex A ℤ) :
      iP.app (GD.obj (DerivedCategory.Q.obj J)) ≫
        k'.mapDerivedCategory.map (eY.app (DerivedCategory.Q.obj J)) ≫
        β.app (a.mapDerivedCategory.obj (DerivedCategory.Q.obj J)) =
      d.mapDerivedCategory.map (sq.app (DerivedCategory.Q.obj J)) ≫
        eZ.app (FD.obj (DerivedCategory.Q.obj J)) ≫
        h'.mapDerivedCategory.map (iE.app (DerivedCategory.Q.obj J)) := by
    apply (cancel_mono (h'.mapDerivedCategory.map (f'.mapDerivedCategory.map
      (a.mapDerivedCategoryFactors.hom.app J)) ≫
      h'.mapDerivedCategory.map (f'.mapDerivedCategoryFactors.hom.app
        ((a.mapHomologicalComplex (.up ℤ)).obj J)) ≫
      h'.mapDerivedCategoryFactors.hom.app ((f'.mapHomologicalComplex (.up ℤ)).obj
        ((a.mapHomologicalComplex (.up ℤ)).obj J)))).1
    have hc : DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex pinv (.up ℤ)).app
          ((gC.mapHomologicalComplex (.up ℤ)).obj J)) ≫
        DerivedCategory.Q.map ((k'.mapHomologicalComplex (.up ℤ)).map
          ((NatTrans.mapHomologicalComplex sitY (.up ℤ)).app J)) ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex bc (.up ℤ)).app
          ((a.mapHomologicalComplex (.up ℤ)).obj J)) =
      DerivedCategory.Q.map ((d.mapHomologicalComplex (.up ℤ)).map
          ((NatTrans.mapHomologicalComplex lev (.up ℤ)).app J)) ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex sitZ (.up ℤ)).app
          ((f.mapHomologicalComplex (.up ℤ)).obj J)) ≫
        DerivedCategory.Q.map ((h'.mapHomologicalComplex (.up ℤ)).map
          ((NatTrans.mapHomologicalComplex einv (.up ℤ)).app J)) := by
      simp only [← Functor.map_comp]
      congr 1
      refine HomologicalComplex.Hom.ext (funext fun i ↦ ?_)
      simpa using hcube (J.X i)
    -- left side
    have l₁ := β.naturality (a.mapDerivedCategoryFactors.hom.app J)
    have l₂ := hβ ((a.mapHomologicalComplex (.up ℤ)).obj J)
    have l₃ := congrArg k'.mapDerivedCategory.map (heY J)
    have l₄ := k'.mapDerivedCategoryFactors_hom_naturality
      ((NatTrans.mapHomologicalComplex sitY (.up ℤ)).app J)
    have l₅ := iP.naturality (φG.hom.app J)
    have l₆ := hiP ((gC.mapHomologicalComplex (.up ℤ)).obj J)
    -- right side
    have r₁ := congrArg h'.mapDerivedCategory.map (hiE J)
    have r₂ := h'.mapDerivedCategoryFactors_hom_naturality
      ((NatTrans.mapHomologicalComplex einv (.up ℤ)).app J)
    have r₃ := eZ.naturality (φF.hom.app J)
    have r₄ := heZ ((f.mapHomologicalComplex (.up ℤ)).obj J)
    have r₅ := congrArg d.mapDerivedCategory.map (hsq J)
    have r₆ := d.mapDerivedCategoryFactors_hom_naturality
      ((NatTrans.mapHomologicalComplex lev (.up ℤ)).app J)
    simp only [Functor.map_comp, Functor.comp_map, Functor.comp_obj] at l₁ l₃ l₅ r₁ r₃ r₅
    simp only [Category.assoc]
    exact cube_chase l₁ l₂ l₃ l₄ l₅ l₆ hc r₁ r₂ r₃ r₄ r₅ r₆
  let lhs : (GD ⋙ KD) ⋙ d.mapDerivedCategory ⟶
      (a.mapDerivedCategory ⋙ f'.mapDerivedCategory) ⋙ h'.mapDerivedCategory :=
    (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft GD iP ≫
      (Functor.associator _ _ _).inv ≫ Functor.whiskerRight eY k'.mapDerivedCategory ≫
      (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft a.mapDerivedCategory β ≫
      (Functor.associator _ _ _).inv
  let rhs : (GD ⋙ KD) ⋙ d.mapDerivedCategory ⟶
      (a.mapDerivedCategory ⋙ f'.mapDerivedCategory) ⋙ h'.mapDerivedCategory :=
    Functor.whiskerRight sq d.mapDerivedCategory ≫ (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft FD eZ ≫ (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight iE h'.mapDerivedCategory
  have he : lhs = rhs := by
    apply Localization.natTrans_ext DerivedCategory.Q (HomologicalComplex.quasiIso A (.up ℤ))
    intro J
    simpa [lhs, rhs] using key J
  simpa [lhs, rhs] using congr_app he X


/-- `derivedCube_of_representative` for isomorphisms, in the form of the hypothesis of
`exchangeMate_cube`. -/
theorem derivedCube_inv_of_representative
    {lev : gC ⋙ k ⟶ f ⋙ h} {sitY : gC ⋙ c ⟶ a ⋙ g'} {sitZ : h ⋙ d ⟶ b ⋙ h'}
    {pinv : k ⋙ d ⟶ c ⋙ k'} {einv : f ⋙ b ⟶ a ⋙ f'} {bc : g' ⋙ k' ⟶ f' ⋙ h'}
    {sq : GD ⋙ KD ⟶ FD ⋙ HD}
    {eY : GD ⋙ c.mapDerivedCategory ≅ a.mapDerivedCategory ⋙ g'.mapDerivedCategory}
    {eZ : HD ⋙ d.mapDerivedCategory ≅ b.mapDerivedCategory ⋙ h'.mapDerivedCategory}
    {iP : KD ⋙ d.mapDerivedCategory ≅ c.mapDerivedCategory ⋙ k'.mapDerivedCategory}
    {iE : FD ⋙ b.mapDerivedCategory ≅ a.mapDerivedCategory ⋙ f'.mapDerivedCategory}
    {β : g'.mapDerivedCategory ⋙ k'.mapDerivedCategory ⟶
      f'.mapDerivedCategory ⋙ h'.mapDerivedCategory}
    (hsq : IsRepresentativeSquare φG φK φF φH lev sq)
    (heY : IsRepresentativeSquare φG c.mapDerivedCategoryFactors a.mapDerivedCategoryFactors
      g'.mapDerivedCategoryFactors sitY eY.hom)
    (heZ : IsRepresentativeSquare φH d.mapDerivedCategoryFactors b.mapDerivedCategoryFactors
      h'.mapDerivedCategoryFactors sitZ eZ.hom)
    (hiP : IsRepresentativeSquare φK d.mapDerivedCategoryFactors c.mapDerivedCategoryFactors
      k'.mapDerivedCategoryFactors pinv iP.hom)
    (hiE : IsRepresentativeSquare φF b.mapDerivedCategoryFactors a.mapDerivedCategoryFactors
      f'.mapDerivedCategoryFactors einv iE.hom)
    (hβ : IsRepresentativeSquare g'.mapDerivedCategoryFactors k'.mapDerivedCategoryFactors
      f'.mapDerivedCategoryFactors h'.mapDerivedCategoryFactors bc β)
    (hcube : ∀ M, pinv.app (gC.obj M) ≫ k'.map (sitY.app M) ≫ bc.app (a.obj M) =
      d.map (lev.app M) ≫ sitZ.app (f.obj M) ≫ h'.map (einv.app M))
    (X : DerivedCategory A) :
    k'.mapDerivedCategory.map (eY.inv.app X) ≫ iP.inv.app (GD.obj X) ≫
        d.mapDerivedCategory.map (sq.app X) =
      β.app (a.mapDerivedCategory.obj X) ≫ h'.mapDerivedCategory.map (iE.inv.app X) ≫
        eZ.inv.app (FD.obj X) := by
  have h := derivedCube_of_representative hsq heY heZ hiP hiE hβ hcube X
  rw [← cancel_mono (eZ.hom.app (FD.obj X)), ← cancel_mono
    (h'.mapDerivedCategory.map (iE.hom.app X))]
  simp [← h]
end DerivedCube

/-- The right-adjoint face of a cube of adjunctions, computed through underlying functors:
if the four left adjoints commute with the underlying functors compatibly with the
adjunctions, and the left cube commutes, then so does its transpose. -/
theorem rightCube_of_underlying {EY EZ PY PZ SY SZ TY TZ : Type*} [Category EY] [Category EZ]
    [Category PY] [Category PZ] [Category SY] [Category SZ] [Category TY] [Category TZ]
    {uEY : EY ⥤ SY} {uEZ : EZ ⥤ SZ} {uPY : PY ⥤ TY} {uPZ : PZ ⥤ TZ}
    {El : EY ⥤ EZ} {Er : EZ ⥤ EY} (adjE : El ⊣ Er)
    {CYl : EY ⥤ PY} {CYr : PY ⥤ EY} (adjCY : CYl ⊣ CYr)
    {CZl : EZ ⥤ PZ} {CZr : PZ ⥤ EZ} (adjCZ : CZl ⊣ CZr)
    {Pl : PY ⥤ PZ} {Pr : PZ ⥤ PY} (adjP : Pl ⊣ Pr)
    {Le : SY ⥤ SZ} {Re : SZ ⥤ SY} (gE : Le ⊣ Re)
    {LνY : SY ⥤ TY} {RνY : TY ⥤ SY} (νY : LνY ⊣ RνY)
    {LνZ : SZ ⥤ TZ} {RνZ : TZ ⥤ SZ} (νZ : LνZ ⊣ RνZ)
    {Lp : TY ⥤ TZ} {Rp : TZ ⥤ TY} (gP : Lp ⊣ Rp)
    {mE : El ⋙ uEZ ≅ uEY ⋙ Le} {mCY : CYl ⋙ uPY ≅ uEY ⋙ LνY}
    {mCZ : CZl ⋙ uPZ ≅ uEZ ⋙ LνZ} {mP : Pl ⋙ uPZ ≅ uPY ⋙ Lp}
    {rE : Er ⋙ uEY ≅ uEZ ⋙ Re} {rCY : CYr ⋙ uEY ≅ uPY ⋙ RνY}
    {rCZ : CZr ⋙ uEZ ≅ uPZ ⋙ RνZ} {rP : Pr ⋙ uPY ≅ uPZ ⋙ Rp}
    (tE : ∀ M N (f : El.obj M ⟶ N), uEY.map (adjE.homEquiv M N f) ≫ rE.hom.app N =
      gE.homEquiv _ _ (mE.inv.app M ≫ uEZ.map f))
    (tCY : ∀ M N (f : CYl.obj M ⟶ N), uEY.map (adjCY.homEquiv M N f) ≫ rCY.hom.app N =
      νY.homEquiv _ _ (mCY.inv.app M ≫ uPY.map f))
    (tCZ : ∀ M N (f : CZl.obj M ⟶ N), uEZ.map (adjCZ.homEquiv M N f) ≫ rCZ.hom.app N =
      νZ.homEquiv _ _ (mCZ.inv.app M ≫ uPZ.map f))
    (tP : ∀ M N (f : Pl.obj M ⟶ N), uPY.map (adjP.homEquiv M N f) ≫ rP.hom.app N =
      gP.homEquiv _ _ (mP.inv.app M ≫ uPZ.map f))
    {lsc : Rp ⋙ RνY ≅ RνZ ⋙ Re} {ccp : Le ⋙ LνZ ≅ LνY ⋙ Lp}
    (hccp : ∀ t, (gE.comp νZ).unit.app t ≫ lsc.inv.app _ =
      (νY.comp gP).unit.app t ≫ RνY.map (Rp.map (ccp.inv.app t)))
    {lev : CYl ⋙ Pl ≅ El ⋙ CZl}
    (hunder : ∀ M, uPZ.map (lev.hom.app M) ≫ mCZ.hom.app (El.obj M) ≫
      LνZ.map (mE.hom.app M) =
        mP.hom.app (CYl.obj M) ≫ Lp.map (mCY.hom.app M) ≫ ccp.inv.app (uEY.obj M))
    (M : EY) :
    uEY.map (adjE.unit.app M) ≫ rE.hom.app (El.obj M) ≫
        Re.map (uEZ.map (adjCZ.unit.app (El.obj M)) ≫ rCZ.hom.app (CZl.obj (El.obj M))) ≫
        lsc.inv.app (uPZ.obj (CZl.obj (El.obj M))) =
      uEY.map (adjCY.homEquiv _ _ (adjP.homEquiv _ _ (lev.hom.app M))) ≫
        rCY.hom.app _ ≫ RνY.map (rP.hom.app _) := by
  have hE₁ : uEY.map (adjE.unit.app M) ≫ rE.hom.app (El.obj M) =
      gE.unit.app (uEY.obj M) ≫ Re.map (mE.inv.app M) := by
    simpa [Adjunction.homEquiv_unit] using tE M (El.obj M) (𝟙 _)
  have hZ₁ : uEZ.map (adjCZ.unit.app (El.obj M)) ≫ rCZ.hom.app (CZl.obj (El.obj M)) =
      νZ.unit.app (uEZ.obj (El.obj M)) ≫ RνZ.map (mCZ.inv.app (El.obj M)) := by
    simpa [Adjunction.homEquiv_unit] using tCZ (El.obj M) (CZl.obj (El.obj M)) (𝟙 _)
  have hlev : mP.inv.app (CYl.obj M) ≫ uPZ.map (lev.hom.app M) =
      Lp.map (mCY.hom.app M) ≫ ccp.inv.app (uEY.obj M) ≫ LνZ.map (mE.inv.app M) ≫
        mCZ.inv.app (El.obj M) := by
    have h₂ : uPZ.map (lev.hom.app M) = mP.hom.app (CYl.obj M) ≫ Lp.map (mCY.hom.app M) ≫
        ccp.inv.app (uEY.obj M) ≫ LνZ.map (mE.inv.app M) ≫ mCZ.inv.app (El.obj M) := by
      rw [← reassoc_of% hunder]
      simp [← Functor.map_comp_assoc]
    rw [h₂, Iso.inv_hom_id_app_assoc]
  have hR : uEY.map (adjCY.homEquiv _ _ (adjP.homEquiv _ _ (lev.hom.app M))) ≫
      rCY.hom.app _ ≫ RνY.map (rP.hom.app _) =
      νY.homEquiv _ _ (gP.homEquiv _ _ (ccp.inv.app (uEY.obj M) ≫ LνZ.map (mE.inv.app M) ≫
        mCZ.inv.app (El.obj M))) := by
    rw [reassoc_of% (tCY M _ _), ← Adjunction.homEquiv_naturality_right, Category.assoc,
      tP, hlev, Adjunction.homEquiv_naturality_left, Iso.inv_hom_id_app_assoc]
    rfl
  rw [hR, reassoc_of% hE₁, hZ₁]
  have hn := lsc.inv.naturality (LνZ.map (mE.inv.app M) ≫ mCZ.inv.app (El.obj M))
  have hu := νZ.unit.naturality (mE.inv.app M)
  dsimp only [Functor.comp_map, Functor.comp_obj, Functor.id_map, Functor.id_obj] at hn hu
  have h₃ : νY.homEquiv _ _ (gP.homEquiv _ _ (ccp.inv.app (uEY.obj M) ≫
      LνZ.map (mE.inv.app M) ≫ mCZ.inv.app (El.obj M))) =
      ((νY.comp gP).unit.app (uEY.obj M) ≫ RνY.map (Rp.map (ccp.inv.app (uEY.obj M)))) ≫
        RνY.map (Rp.map (LνZ.map (mE.inv.app M) ≫ mCZ.inv.app (El.obj M))) := by
    simp [Adjunction.homEquiv_unit, Adjunction.comp_unit_app]
  rw [h₃, ← hccp, Category.assoc]
  erw [← hn]
  rw [Adjunction.comp_unit_app]
  simp only [Category.assoc]
  congr 1
  rw [← Re.map_comp_assoc, ← Re.map_comp_assoc]
  congr 2
  rw [Functor.map_comp, ← reassoc_of% hu]


/-- The left face of a cube of adjunctions from its right face: if the right adjoints commute
with the realizations compatibly with the transposes of the left adjoints, then the left
adjoints commute. -/
theorem leftCube_of_rightCube {EY EZ PY PZ SY SZ TY TZ : Type*} [Category EY] [Category EZ]
    [Category PY] [Category PZ] [Category SY] [Category SZ] [Category TY] [Category TZ]
    {ΦY : EY ⥤ SY} {ΦZ : EZ ⥤ SZ} {ρY : PY ⥤ TY} {ρZ : PZ ⥤ TZ}
    {El : EY ⥤ EZ} {Er : EZ ⥤ EY} (adjE : El ⊣ Er)
    {CYl : EY ⥤ PY} {CYr : PY ⥤ EY} (adjCY : CYl ⊣ CYr)
    {CZl : EZ ⥤ PZ} {CZr : PZ ⥤ EZ} (adjCZ : CZl ⊣ CZr)
    {Pl : PY ⥤ PZ} {Pr : PZ ⥤ PY} (adjP : Pl ⊣ Pr)
    {Le : SY ⥤ SZ} {Re : SZ ⥤ SY} (gE : Le ⊣ Re)
    {LνY : SY ⥤ TY} {RνY : TY ⥤ SY} (νY : LνY ⊣ RνY)
    {LνZ : SZ ⥤ TZ} {RνZ : TZ ⥤ SZ} (νZ : LνZ ⊣ RνZ)
    {Lp : TY ⥤ TZ} {Rp : TZ ⥤ TY} (gP : Lp ⊣ Rp)
    {etR : Er ⋙ ΦY ≅ ΦZ ⋙ Re} {sRY : CYr ⋙ ΦY ≅ ρY ⋙ RνY}
    {sRZ : CZr ⋙ ΦZ ≅ ρZ ⋙ RνZ} {pR : Pr ⋙ ρY ≅ ρZ ⋙ Rp}
    {etI : El ⋙ ΦZ ≅ ΦY ⋙ Le}
    (hEt : ∀ M N (h : El.obj M ⟶ N), gE.homEquiv _ _ (etI.inv.app M ≫ ΦZ.map h) =
      ΦY.map (adjE.homEquiv _ _ h) ≫ etR.hom.app N)
    {sIY : CYl ⋙ ρY ≅ ΦY ⋙ LνY}
    (hSY : ∀ M N (h : CYl.obj M ⟶ N), νY.homEquiv _ _ (sIY.inv.app M ≫ ρY.map h) =
      ΦY.map (adjCY.homEquiv _ _ h) ≫ sRY.hom.app N)
    {sIZ : CZl ⋙ ρZ ≅ ΦZ ⋙ LνZ}
    (hSZ : ∀ M N (h : CZl.obj M ⟶ N), νZ.homEquiv _ _ (sIZ.inv.app M ≫ ρZ.map h) =
      ΦZ.map (adjCZ.homEquiv _ _ h) ≫ sRZ.hom.app N)
    {pI : ρY ⋙ Lp ≅ Pl ⋙ ρZ}
    (hP : ∀ M N (h : Pl.obj M ⟶ N), gP.homEquiv _ _ (pI.hom.app M ≫ ρZ.map h) =
      ρY.map (adjP.homEquiv _ _ h) ≫ pR.hom.app N)
    {lsc : Rp ⋙ RνY ≅ RνZ ⋙ Re} {β₀ : LνY ⋙ Lp ≅ Le ⋙ LνZ}
    (hβ₀ : ∀ t, (gE.comp νZ).unit.app t ≫ lsc.inv.app _ =
      (νY.comp gP).unit.app t ≫ RνY.map (Rp.map (β₀.hom.app t)))
    {lev : CYl ⋙ Pl ≅ El ⋙ CZl}
    (hR : ∀ M, ΦY.map (adjE.unit.app M) ≫ etR.hom.app (El.obj M) ≫
        Re.map (ΦZ.map (adjCZ.unit.app (El.obj M)) ≫ sRZ.hom.app (CZl.obj (El.obj M))) ≫
        lsc.inv.app (ρZ.obj (CZl.obj (El.obj M))) =
      ΦY.map (adjCY.homEquiv _ _ (adjP.homEquiv _ _ (lev.hom.app M))) ≫
        sRY.hom.app _ ≫ RνY.map (pR.hom.app _))
    (M : EY) :
    pI.inv.app (CYl.obj M) ≫ Lp.map (sIY.hom.app M) ≫ β₀.hom.app (ΦY.obj M) =
      ρZ.map (lev.hom.app M) ≫ sIZ.hom.app (El.obj M) ≫ LνZ.map (etI.hom.app M) := by
  have hE₁ : ΦY.map (adjE.unit.app M) ≫ etR.hom.app (El.obj M) =
      gE.unit.app (ΦY.obj M) ≫ Re.map (etI.inv.app M) := by
    simpa [Adjunction.homEquiv_unit] using (hEt M (El.obj M) (𝟙 _)).symm
  have hZ₁ : ΦZ.map (adjCZ.unit.app (El.obj M)) ≫ sRZ.hom.app (CZl.obj (El.obj M)) =
      νZ.unit.app (ΦZ.obj (El.obj M)) ≫ RνZ.map (sIZ.inv.app (El.obj M)) := by
    simpa [Adjunction.homEquiv_unit] using (hSZ (El.obj M) (CZl.obj (El.obj M)) (𝟙 _)).symm
  have key : β₀.hom.app (ΦY.obj M) = Lp.map (sIY.inv.app M) ≫ pI.hom.app (CYl.obj M) ≫
      ρZ.map (lev.hom.app M) ≫ sIZ.hom.app (El.obj M) ≫ LνZ.map (etI.hom.app M) := by
    apply ((νY.comp gP).homEquiv _ _).injective
    have h₁ : (νY.comp gP).homEquiv _ _ (β₀.hom.app (ΦY.obj M)) =
        (gE.comp νZ).unit.app (ΦY.obj M) ≫ lsc.inv.app _ := by
      rw [hβ₀, Adjunction.homEquiv_unit]
      rfl
    rw [h₁]
    have hcomp : (νY.comp gP).homEquiv _ _ (Lp.map (sIY.inv.app M) ≫ pI.hom.app (CYl.obj M) ≫
        ρZ.map (lev.hom.app M) ≫ sIZ.hom.app (El.obj M) ≫ LνZ.map (etI.hom.app M)) =
        νY.homEquiv _ _ (gP.homEquiv _ _ (Lp.map (sIY.inv.app M) ≫ pI.hom.app (CYl.obj M) ≫
          ρZ.map (lev.hom.app M) ≫ sIZ.hom.app (El.obj M) ≫ LνZ.map (etI.hom.app M))) := by
      rw [Adjunction.comp_homEquiv]
      rfl
    erw [hcomp]
    rw [gP.homEquiv_naturality_left, ← Category.assoc (pI.hom.app _),
      gP.homEquiv_naturality_right]
    erw [hP (CYl.obj M) _ (lev.hom.app M)]
    rw [Category.assoc, ← Category.assoc (sIY.inv.app M), νY.homEquiv_naturality_right]
    erw [hSY M _ ((adjP.homEquiv _ _) (lev.hom.app M))]
    rw [Functor.map_comp, Category.assoc]
    erw [← reassoc_of% (hR M)]
    rw [reassoc_of% hE₁]
    have hn := lsc.inv.naturality (sIZ.hom.app (El.obj M) ≫ LνZ.map (etI.hom.app M))
    dsimp only [Functor.comp_map, Functor.comp_obj] at hn
    erw [← hn]
    have hu := νZ.unit.naturality (etI.hom.app M)
    dsimp only [Functor.comp_map, Functor.id_map, Functor.comp_obj, Functor.id_obj] at hu
    rw [Adjunction.comp_unit_app, hZ₁]
    simp only [Functor.map_comp, Category.assoc]
    simp only [← Functor.map_comp_assoc, ← Functor.map_comp]
    rw [Iso.inv_hom_id_app_assoc, ← hu, Iso.inv_hom_id_app_assoc]
    rfl
  rw [key]
  simp

end WeilConjectures.ExceptionalIntegralReconstruction
