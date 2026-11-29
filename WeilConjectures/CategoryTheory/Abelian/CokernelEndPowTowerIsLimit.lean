/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Abelian.CokernelEndPowTower
public import WeilConjectures.CategoryTheory.Abelian.CokernelPowTower

/-!
# Limits of towers of cokernels of powers of an endomorphism

Let `C` be a category with zero morphisms and cokernels, `A : C` and `φ : End A`. A cone `c` over a
tower whose legs `c.pt ⟶ Fₙ` are cokernels of `φⁿ` is isomorphic to `cokernelEndPowTowerCone φ`
(`CategoryTheory.Limits.cokernelEndPowTowerConeIsoOfIsColimit`), so `c` is a limit cone if and
only if `c.pt` is `φ`-adically complete and separated
(`CategoryTheory.Limits.isLimitCokernelEndPowTowerConeOfIsColimit`,
`CategoryTheory.Limits.isLimitOfIsColimitCokernelEndCofork`). In particular, `φ`-adic
completeness is invariant under isomorphisms intertwining the endomorphisms
(`CategoryTheory.Limits.isLimitCokernelEndPowTowerConeOfIso`).

These are the analogues for the powers of an endomorphism of the statements of
`WeilConjectures.CategoryTheory.Abelian.CokernelPowTower`.
-/

@[expose] public section

universe v u

open CategoryTheory Opposite

namespace CategoryTheory.End

/-- A morphism intertwining two endomorphisms intertwines their powers. -/
lemma pow_asHom_comp_eq_comp_pow_asHom {C : Type u} [Category.{v} C] {A B : C} (f : A ⟶ B)
    {φ : End A} {ψ : End B} (h : φ.asHom ≫ f = f ≫ ψ.asHom) (n : ℕ) :
    (φ ^ n).asHom ≫ f = f ≫ (ψ ^ n).asHom := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, End.mul_asHom, End.mul_asHom, Category.assoc, ih,
      reassoc_of% h]

end CategoryTheory.End

namespace CategoryTheory.Limits

section IsLimit

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasCokernels C]
  {F : ℕᵒᵖ ⥤ C} (c : Cone F) (φ : End c.pt)
  (w : ∀ n : ℕ, (φ ^ n).asHom ≫ c.π.app (op n) = 0)
  (hc : ∀ n : ℕ, IsColimit (CokernelCofork.ofπ _ (w n)))

/-- The identification `c.pt/φⁿ ≅ Fₙ` for a cone `c` whose `n`-th leg is a cokernel of `φⁿ`. -/
noncomputable def cokernelEndPowIsoOfIsColimit (n : ℕ) :
    cokernel (φ ^ n).asHom ≅ F.obj (op n) :=
  (cokernelIsCokernel (φ ^ n).asHom).coconePointUniqueUpToIso (hc n)

@[reassoc (attr := simp)]
lemma cokernel_π_cokernelEndPowIsoOfIsColimit_hom (n : ℕ) :
    cokernel.π (φ ^ n).asHom ≫ (cokernelEndPowIsoOfIsColimit c φ w hc n).hom = c.π.app (op n) :=
  (cokernelIsCokernel (φ ^ n).asHom).comp_coconePointUniqueUpToIso_hom (hc n)
    WalkingParallelPair.one

/-- The identification of the tower `n ↦ c.pt/φⁿ` with the diagram of a cone `c` whose legs
`c.pt ⟶ Fₙ` are cokernels of `φⁿ`. -/
noncomputable def cokernelEndPowTowerIsoOfIsColimit : cokernelEndPowTower φ ≅ F :=
  NatIso.ofComponents (fun n ↦ cokernelEndPowIsoOfIsColimit c φ w hc n.unop) (fun {X Y} f ↦ by
    induction X with | op m => ?_
    induction Y with | op n => ?_
    have h := (cokernelEndPowTowerCone φ).w f
    rw [cokernelEndPowTowerCone_π_app, cokernelEndPowTowerCone_π_app] at h
    rw [← cancel_epi (cokernel.π (φ ^ m).asHom), reassoc_of% h,
      cokernel_π_cokernelEndPowIsoOfIsColimit_hom,
      cokernel_π_cokernelEndPowIsoOfIsColimit_hom_assoc, c.w f])

@[simp]
lemma cokernelEndPowTowerIsoOfIsColimit_hom_app (n : ℕ) :
    (cokernelEndPowTowerIsoOfIsColimit c φ w hc).hom.app (op n) =
      (cokernelEndPowIsoOfIsColimit c φ w hc n).hom :=
  rfl

/-- A cone `c` whose legs `c.pt ⟶ Fₙ` are cokernels of `φⁿ` is isomorphic to the cone
`cokernelEndPowTowerCone φ`, transported along `cokernelEndPowTowerIsoOfIsColimit`. -/
noncomputable def cokernelEndPowTowerConeIsoOfIsColimit :
    (Cone.postcompose (cokernelEndPowTowerIsoOfIsColimit c φ w hc).hom).obj
      (cokernelEndPowTowerCone φ) ≅ c :=
  Cone.ext (Iso.refl _) (fun n ↦ by
    induction n with
    | op n =>
      rw [Iso.refl_hom, Category.id_comp, Cone.postcompose_obj_π, NatTrans.comp_app,
        cokernelEndPowTowerCone_π_app, cokernelEndPowTowerIsoOfIsColimit_hom_app,
        cokernel_π_cokernelEndPowIsoOfIsColimit_hom])

/-- A limit cone whose legs `c.pt ⟶ Fₙ` are cokernels of `φⁿ` exhibits `c.pt` as `φ`-adically
complete and separated. -/
noncomputable def isLimitCokernelEndPowTowerConeOfIsColimit (h : IsLimit c) :
    IsLimit (cokernelEndPowTowerCone φ) :=
  (IsLimit.postcomposeHomEquiv (cokernelEndPowTowerIsoOfIsColimit c φ w hc) _)
    (h.ofIsoLimit (cokernelEndPowTowerConeIsoOfIsColimit c φ w hc).symm)

/-- If `c.pt` is `φ`-adically complete and separated, a cone `c` whose legs `c.pt ⟶ Fₙ` are
cokernels of `φⁿ` is a limit cone. -/
noncomputable def isLimitOfIsColimitCokernelEndCofork (h : IsLimit (cokernelEndPowTowerCone φ)) :
    IsLimit c :=
  ((IsLimit.postcomposeHomEquiv (cokernelEndPowTowerIsoOfIsColimit c φ w hc) _).symm h).ofIsoLimit
    (cokernelEndPowTowerConeIsoOfIsColimit c φ w hc)

end IsLimit

section Iso

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCokernels C]

/-- **`φ`-adic completeness is invariant under isomorphisms**: if `e : A ≅ B` intertwines
`φ : End A` with `ψ : End B` and `A` is `φ`-adically complete and separated, then `B` is
`ψ`-adically complete and separated. -/
noncomputable def isLimitCokernelEndPowTowerConeOfIso {A B : C} (e : A ≅ B) (φ : End A)
    (ψ : End B) (h : φ.asHom ≫ e.hom = e.hom ≫ ψ.asHom) :
    IsLimit (cokernelEndPowTowerCone φ) → IsLimit (cokernelEndPowTowerCone ψ) := fun hφ ↦
  IsLimit.ofExtendIso e.hom (isLimitOfIsColimitCokernelEndCofork
    ((cokernelEndPowTowerCone ψ).extend e.hom) φ _
    (fun n ↦ isColimitCokernelCoforkOfIsoHomComp e
      (End.pow_asHom_comp_eq_comp_pow_asHom e.hom h n)
      (cokernel.condition _) (cokernelIsCokernel _)) hφ)

end Iso

end CategoryTheory.Limits
