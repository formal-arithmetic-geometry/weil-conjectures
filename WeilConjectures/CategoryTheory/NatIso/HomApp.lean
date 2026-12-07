/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.CategoryTheory.Iso
public import Mathlib.CategoryTheory.NatIso

/-!
# Components of isomorphisms of functors as regular definitions

For an isomorphism `θ : F ≅ G` of functors, `CategoryTheory.Iso.homApp θ X` and
`CategoryTheory.Iso.invApp θ X` are the components `θ.hom.app X` and `θ.inv.app X`.

## Implementation details

The kernel compares two components `θ.hom.app X` and `θ.hom.app X'` whose objects `X`, `X'` are
only definitionally equal by unfolding `θ`, which is very slow for isomorphisms of derived
functors. It compares applications of the regular definitions `Iso.homApp` and `Iso.invApp`
argument by argument instead. Rewriting with `CategoryTheory.Iso.hom_app_eq_homApp` and
`CategoryTheory.Iso.inv_app_eq_invApp` (which are `rfl`) before a definitional comparison avoids
the unfolding.
-/

@[expose] public section

namespace CategoryTheory.Iso

variable {C D : Type*} [Category* C] [Category* D] {F G : C ⥤ D}

/-- The component `θ.hom.app X` of an isomorphism of functors, as a regular definition. -/
def homApp (θ : F ≅ G) (X : C) : F.obj X ⟶ G.obj X :=
  θ.hom.app X

/-- The component `θ.inv.app X` of an isomorphism of functors, as a regular definition. -/
def invApp (θ : F ≅ G) (X : C) : G.obj X ⟶ F.obj X :=
  θ.inv.app X

lemma hom_app_eq_homApp (θ : F ≅ G) (X : C) : θ.hom.app X = θ.homApp X :=
  rfl

lemma inv_app_eq_invApp (θ : F ≅ G) (X : C) : θ.inv.app X = θ.invApp X :=
  rfl

@[reassoc]
lemma homApp_invApp (θ : F ≅ G) (X : C) : θ.homApp X ≫ θ.invApp X = 𝟙 _ :=
  θ.hom_inv_id_app X

@[reassoc]
lemma invApp_homApp (θ : F ≅ G) (X : C) : θ.invApp X ≫ θ.homApp X = 𝟙 _ :=
  θ.inv_hom_id_app X

@[reassoc]
lemma homApp_naturality (θ : F ≅ G) {X Y : C} (f : X ⟶ Y) :
    F.map f ≫ θ.homApp Y = θ.homApp X ≫ G.map f :=
  θ.hom.naturality f

end CategoryTheory.Iso
