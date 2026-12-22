/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.Purity.Smooth.AffineSpace
public import WeilConjectures.EtaleCohomology.Purity.Smooth.Basic

/-!
# The additivity of the twist-and-shifts through the commutation of `⊗ᴸ` with the shifts

With `U(m) = Λ_X(m)[2m]`, the additivity `(U(m))(m')[2m'] ≅ U(m + m')`
(`Etale.twistShiftTwistShiftIso`) followed by the reassociation
`(U(m))(m')[2m'] ≅ U(m) ⊗ᴸ U(m')` (`Etale.twistShiftObjIso`) is the commutation of the derived
tensor product with the shifts, moving out the shift of the second factor first, followed by the
additivity of the Tate twists
(`Etale.leftUnitor_inv_shift_tensorHom_comp_twistShiftTwistShiftIso_hom`,
`Etale.tensorHom_shift_leftUnitor_inv_eq`).

## Implementation details

The derived tensor product `Etale.derivedTensor` and its commutations with the shifts are built in
a context where the braiding of `ModuleCat Λ` is the one of its symmetric structure and where the
abelian structures of sheaf categories are `sheafIsAbelian`. The instances are aligned accordingly
in this file, so that the commutations of `K ⊗ᴸ -` and `- ⊗ᴸ K` with the shifts agree with those of
`Etale.derivedTensor` by `rfl` without unfolding them.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

open scoped CategoryTheory.Obj

attribute [local instance 10000] SymmetricCategory.toBraidedCategory
attribute [local instance 20000] AlgebraicGeometry.Etale.sheafBraidedCategory
namespace AlgebraicGeometry.Etale

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ] [HasTateTwist Λ] (X : Scheme.{u})
  [HasInvertibleExponent Λ X]

omit [Finite Λ] in
/-- With `U(m) = Λ_X(m)[2m]`, the inverse of the reassociation `(U(m))(m')[2m'] ≅ U(m) ⊗ᴸ U(m')`
followed by the additivity `(U(m))(m')[2m'] ≅ U(m + m')` is the commutation of `⊗ᴸ` with the
shifts followed by the additivity of the Tate twists. -/
lemma leftUnitor_inv_shift_tensorHom_comp_twistShiftTwistShiftIso_hom (m m' : ℤ) :
    ((shiftFunctor _ (2 * m)).map (λ_ (tateObject Λ X m)).inv ⊗ₘ
        (shiftFunctor _ (2 * m')).map (λ_ (tateObject Λ X m')).inv) ≫
      (twistShiftObjIso Λ X m' ((twistShift Λ X m).obj (constantComplex Λ X))).inv ≫
      (twistShiftTwistShiftIso Λ X m m' (constantComplex Λ X)).hom =
    ((((derivedTensor _ X).obj ((tateObject Λ X m)⟦2 * m⟧)).commShiftIso (2 * m')).hom.app
        (tateObject Λ X m')) ≫
      ((((derivedTensor _ X).flip.obj (tateObject Λ X m')).commShiftIso (2 * m)).hom.app
        (tateObject Λ X m))⟦2 * m'⟧' ≫
      (shiftFunctorAdd' _ (2 * m) (2 * m') (2 * (m + m')) (by ring)).inv.app _ ≫
      ((HasTateTwist.twistObjectAddIso X m m').hom ≫ (λ_ _).inv)⟦2 * (m + m')⟧' := by
  rw [twistShiftObjIso, twistShiftTwistShiftIso, twistShiftConstantComplexIso]
  simp only [Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom, Functor.mapIso_hom,
    Functor.mapIso_inv, Iso.app_hom, Iso.app_inv, derivedTensorLeftUnitor, derivedTensorAssociator]
  simp only [Category.assoc]
  have e1 : ((λ_ (tateObject Λ X m)).inv⟦2 * m⟧' ⊗ₘ (λ_ (tateObject Λ X m')).inv⟦2 * m'⟧') ≫
      ((derivedTensor _ X).obj ((twistShift Λ X m).obj (constantComplex Λ X))).map
            ((λ_ (tateObject Λ X m')).hom⟦2 * m'⟧') =
      ((derivedTensor _ X).map ((λ_ (tateObject Λ X m)).inv⟦2 * m⟧')).app
        ((tateObject Λ X m')⟦2 * m'⟧) := by
    have hL {K L L' : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
        (f : L ⟶ L') : ((derivedTensor _ X).obj K).map f = K ◁ f := rfl
    have hR {K K' : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
        (f : K ⟶ K') (L) : ((derivedTensor _ X).map f).app L = f ▷ L := rfl
    rw [hL, hR, MonoidalCategory.tensorHom_def, Category.assoc]
    refine (congrArg (_ ≫ ·) ?_).trans (Category.comp_id _)
    refine (whiskerLeft_comp _ _ _).symm.trans ?_
    rw [← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id, whiskerLeft_id]
  have e2 : ((derivedTensor _ X).map ((λ_ (tateObject Λ X m)).inv⟦2 * m⟧')).app
        ((tateObject Λ X m')⟦2 * m'⟧) ≫
      (Functor.commShiftIso ((derivedTensor _ X).obj
        ((twistShift Λ X m).obj (constantComplex Λ X))) (2 * m')).hom.app (tateObject Λ X m') =
      (Functor.commShiftIso ((derivedTensor _ X).obj ((tateObject Λ X m)⟦2 * m⟧)) (2 * m')).hom.app
        (tateObject Λ X m') ≫
      ((derivedTensor _ X).flip.obj (tateObject Λ X m')).map
        ((λ_ (tateObject Λ X m)).inv⟦2 * m⟧')⟦2 * m'⟧' :=
    (NatTrans.shift_app_comm ((derivedTensor _ X).map ((λ_ (tateObject Λ X m)).inv⟦2 * m⟧'))
      (2 * m') (tateObject Λ X m')).symm
  have e3 : ((derivedTensor _ X).flip.obj (tateObject Λ X m')).map
        ((λ_ (tateObject Λ X m)).inv⟦2 * m⟧') ≫
      (Functor.commShiftIso ((derivedTensor _ X).flip.obj (tateObject Λ X m')) (2 * m)).hom.app
        ((tateTwist Λ X m).obj (constantComplex Λ X)) =
      (Functor.commShiftIso ((derivedTensor _ X).flip.obj (tateObject Λ X m')) (2 * m)).hom.app
        (tateObject Λ X m) ≫
      ((derivedTensor _ X).flip.obj (tateObject Λ X m')).map (λ_ (tateObject Λ X m)).inv⟦2 * m⟧' :=
    ((derivedTensor _ X).flip.obj (tateObject Λ X m')).commShiftIso_hom_naturality
      (λ_ (tateObject Λ X m)).inv (2 * m)
  rw [reassoc_of% e1, reassoc_of% e2, ← Functor.map_comp_assoc, e3, Functor.map_comp_assoc]
  erw [(shiftFunctorAdd' _ (2 * m) (2 * m') (2 * (m + m')) (by ring)).inv.naturality_assoc]
  refine congrArg (fun x ↦ _ ≫ _ ≫ _ ≫ x) ?_
  rw [← Functor.map_comp]
  refine congrArg (shiftFunctor _ (2 * (m + m'))).map ?_
  have hR {K K' : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
      (f : K ⟶ K') (L) : ((derivedTensor _ X).flip.obj L).map f = f ▷ L := rfl
  have hL {K L L' : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
      (f : L ⟶ L') : ((derivedTensor _ X).obj K).map f = K ◁ f := rfl
  rw [hR, hL, ← Category.assoc]
  exact (congrArg (· ≫ _) (leftUnitor_tensor_inv _ _).symm).trans
    (leftUnitor_inv_naturality _).symm

omit [Finite Λ] [HasTateTwist Λ] [HasInvertibleExponent Λ X] in
/-- The commutation of `K ⊗ᴸ -` with the shifts is that of the derived tensor product. -/
lemma curriedTensor_obj_commShiftIso_eq
    (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) (n : ℤ) :
    ((curriedTensor _).obj K).commShiftIso n = ((derivedTensor _ X).obj K).commShiftIso n :=
  rfl

omit [Finite Λ] [HasTateTwist Λ] [HasInvertibleExponent Λ X] in
/-- The commutation of `- ⊗ᴸ K` with the shifts is that of the derived tensor product. -/
lemma curriedTensor_flip_obj_commShiftIso_eq
    (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) (n : ℤ) :
    ((curriedTensor _).flip.obj K).commShiftIso n =
      ((derivedTensor _ X).flip.obj K).commShiftIso n :=
  rfl

omit [Finite Λ] in
variable {Λ X} in
/-- With `U(m) = Λ_X(m)[2m]`, morphisms `s₁ : A' ⟶ a[2m]`, `s₂ : B' ⟶ b[2m']` followed by
`f : a ⟶ Λ_X(m)` and `g : b ⟶ Λ_X(m')` read in `U(m) ⊗ᴸ U(m')`: the commutations of `⊗ᴸ` with
the shifts, the additivity of the Tate twists and the inverse of the additivity of the
twist-and-shifts, followed by the reassociation. -/
lemma tensorHom_shift_leftUnitor_inv_eq (m m' p : ℤ) (hp : m + m' = p)
    {A' B' a b : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (s₁ : A' ⟶ a⟦2 * m⟧) (s₂ : B' ⟶ b⟦2 * m'⟧) (f : a ⟶ tateObject Λ X m)
    (g : b ⟶ tateObject Λ X m')
    (h : (twistShift Λ X p).obj (constantComplex Λ X) =
      (twistShift Λ X (m + m')).obj (constantComplex Λ X)) :
    (s₁ ≫ (f ≫ (λ_ _).inv)⟦2 * m⟧') ⊗ₘ (s₂ ≫ (g ≫ (λ_ _).inv)⟦2 * m'⟧') =
      A' ◁ s₂ ≫ (((curriedTensor _).obj A').commShiftIso (2 * m')).hom.app b ≫
        (s₁ ▷ b ≫ (((curriedTensor _).flip.obj b).commShiftIso (2 * m)).hom.app a)⟦2 * m'⟧' ≫
        (shiftFunctorAdd' _ (2 * m) (2 * m') (2 * p) (by rw [← hp]; ring)).inv.app _ ≫
        ((f ⊗ₘ g) ≫ (HasTateTwist.twistObjectAddIso X m m').hom ≫
          eqToHom (congrArg (tateObject Λ X) hp) ≫ (λ_ _).inv)⟦2 * p⟧' ≫
        eqToHom h ≫ (twistShiftTwistShiftIso Λ X m m' (constantComplex Λ X)).inv ≫
        (twistShiftObjIso Λ X m' ((twistShift Λ X m).obj (constantComplex Λ X))).hom := by
  subst hp
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.id_comp,
    curriedTensor_obj_commShiftIso_eq, curriedTensor_flip_obj_commShiftIso_eq]
  have hL {K L L' : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
      (f : L ⟶ L') : ((derivedTensor _ X).obj K).map f = K ◁ f := rfl
  have hR {K K' : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
      (f : K ⟶ K') (L) : ((derivedTensor _ X).map f).app L = f ▷ L := rfl
  have hR' {K K' : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
      (f : K ⟶ K') (L) : ((derivedTensor _ X).flip.obj L).map f = f ▷ L := rfl
  have hL' {K K' : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
      (f : K ⟶ K') (L) : ((derivedTensor _ X).flip.map f).app L = L ◁ f := rfl
  have n1 := NatTrans.shift_app_comm ((derivedTensor _ X).map s₁) (2 * m') b
  have n2 := ((derivedTensor _ X).flip.obj b).commShiftIso_hom_naturality f (2 * m)
  have n3 := NatTrans.shift_app_comm ((derivedTensor _ X).flip.map g) (2 * m) (tateObject Λ X m)
  have n4 := NatTrans.shift_app_comm ((derivedTensor _ X).map (f⟦2 * m⟧')) (2 * m') b
  have n5 := ((derivedTensor _ X).obj ((tateObject Λ X m)⟦2 * m⟧)).commShiftIso_hom_naturality g
    (2 * m')
  have n6 : ((f ⊗ₘ g)⟦2 * m⟧')⟦2 * m'⟧' ≫
      (shiftFunctorAdd' _ (2 * m) (2 * m') (2 * (m + m')) (by ring)).inv.app
        (((curriedTensor _).flip.obj (tateObject Λ X m')).obj (tateObject Λ X m)) =
      (shiftFunctorAdd' _ (2 * m) (2 * m') (2 * (m + m')) (by ring)).inv.app
        (((curriedTensor _).flip.obj b).obj a) ≫ (f ⊗ₘ g)⟦2 * (m + m')⟧' :=
    (shiftFunctorAdd' (DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
      (2 * m) (2 * m') (2 * (m + m')) (by ring)).inv.naturality (f ⊗ₘ g)
  rw [hR, hR] at n1 n4
  rw [hR', hR'] at n2
  rw [hL', hL'] at n3
  rw [hL, hL] at n5
  have hRn : (((derivedTensor _ X).flip.obj b).commShiftIso (2 * m)).hom.app a ≫
      (f ⊗ₘ g)⟦2 * m⟧' = (f⟦2 * m⟧' ⊗ₘ g) ≫
        (((derivedTensor _ X).flip.obj (tateObject Λ X m')).commShiftIso (2 * m)).hom.app
          (tateObject Λ X m) := by
    rw [MonoidalCategory.tensorHom_def, Functor.map_comp, ← reassoc_of% n2, n3,
      MonoidalCategory.tensorHom_def, Category.assoc]
  have hLn : (((derivedTensor _ X).obj (a⟦2 * m⟧)).commShiftIso (2 * m')).hom.app b ≫
      (f⟦2 * m⟧' ⊗ₘ g)⟦2 * m'⟧' = (f⟦2 * m⟧' ⊗ₘ g⟦2 * m'⟧') ≫
        (((derivedTensor _ X).obj ((tateObject Λ X m)⟦2 * m⟧)).commShiftIso (2 * m')).hom.app
          (tateObject Λ X m') := by
    rw [MonoidalCategory.tensorHom_def, Functor.map_comp, reassoc_of% n4, ← n5,
      MonoidalCategory.tensorHom_def, Category.assoc]
  have hcore : (((derivedTensor _ X).obj ((tateObject Λ X m)⟦2 * m⟧)).commShiftIso
        (2 * m')).hom.app (tateObject Λ X m') ≫
      ((((derivedTensor _ X).flip.obj (tateObject Λ X m')).commShiftIso (2 * m)).hom.app
        (tateObject Λ X m))⟦2 * m'⟧' ≫
      (shiftFunctorAdd' _ (2 * m) (2 * m') (2 * (m + m')) (by ring)).inv.app
        (((curriedTensor _).flip.obj (tateObject Λ X m')).obj (tateObject Λ X m)) ≫
      ((HasTateTwist.twistObjectAddIso X m m').hom ≫ (λ_ _).inv)⟦2 * (m + m')⟧' ≫
      (twistShiftTwistShiftIso Λ X m m' (constantComplex Λ X)).inv ≫
      (twistShiftObjIso Λ X m' ((twistShift Λ X m).obj (constantComplex Λ X))).hom =
      ((λ_ (tateObject Λ X m)).inv⟦2 * m⟧' ⊗ₘ (λ_ (tateObject Λ X m')).inv⟦2 * m'⟧') := by
    have h1 := congrArg (· ≫ (twistShiftTwistShiftIso Λ X m m' (constantComplex Λ X)).inv ≫
      (twistShiftObjIso Λ X m' ((twistShift Λ X m).obj (constantComplex Λ X))).hom)
      (leftUnitor_inv_shift_tensorHom_comp_twistShiftTwistShiftIso_hom Λ X m m')
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id] at h1
    exact h1.symm
  simp only [Functor.map_comp, Category.assoc] at hcore ⊢
  rw [reassoc_of% n1, ← reassoc_of% n6, ← Functor.map_comp_assoc, hRn, Functor.map_comp_assoc,
    reassoc_of% hLn]
  erw [hcore]
  rw [← tensorHom_def'_assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]

end AlgebraicGeometry.Etale
