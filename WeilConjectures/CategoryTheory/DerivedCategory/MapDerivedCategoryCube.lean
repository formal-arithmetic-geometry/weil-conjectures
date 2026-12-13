/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.DerivedCategory.MapDerivedCategoryPresentation

/-!
# Cubes of squares of exact functors on derived categories

Consider a cube of abelian categories whose twelve edges are exact functors, and six of whose
faces are filled by isomorphisms `F₁ ⋙ F₂ ≅ G₁ ⋙ G₂`. If the cube of these isomorphisms commutes,
then so does the cube of the induced isomorphisms `D(F₁) ⋙ D(F₂) ≅ D(G₁) ⋙ D(G₂)` of derived
categories (`CategoryTheory.Functor.mapDerivedCategorySquareIso_cube`). Both composites are
represented, through the canonical presentations of the derived functors, by the corresponding
composites of the underived isomorphisms (`CategoryTheory.Functor.DerivedRepresents`).
-/

@[expose] public section

open CategoryTheory Limits

namespace CategoryTheory.Functor

open DerivedPresentation

variable {A B C D A' B' C' D' : Type*} [Category A] [Category B] [Category C] [Category D]
  [Category A'] [Category B'] [Category C'] [Category D'] [Abelian A] [Abelian B] [Abelian C]
  [Abelian D] [Abelian A'] [Abelian B'] [Abelian C'] [Abelian D'] [HasDerivedCategory A]
  [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory A']
  [HasDerivedCategory B'] [HasDerivedCategory C'] [HasDerivedCategory D']
  {rA : A ⥤ B} {rC : C ⥤ D} {rA' : A' ⥤ B'} {rC' : C' ⥤ D'}
  {nA : A ⥤ C} {nB : B ⥤ D} {nA' : A' ⥤ C'} {nB' : B' ⥤ D'}
  {gA : A ⥤ A'} {gB : B ⥤ B'} {gC : C ⥤ C'} {gD : D ⥤ D'}
  [rA.Additive] [PreservesFiniteLimits rA] [PreservesFiniteColimits rA]
  [rC.Additive] [PreservesFiniteLimits rC] [PreservesFiniteColimits rC]
  [rA'.Additive] [PreservesFiniteLimits rA'] [PreservesFiniteColimits rA']
  [rC'.Additive] [PreservesFiniteLimits rC'] [PreservesFiniteColimits rC']
  [nA.Additive] [PreservesFiniteLimits nA] [PreservesFiniteColimits nA]
  [nB.Additive] [PreservesFiniteLimits nB] [PreservesFiniteColimits nB]
  [nA'.Additive] [PreservesFiniteLimits nA'] [PreservesFiniteColimits nA']
  [nB'.Additive] [PreservesFiniteLimits nB'] [PreservesFiniteColimits nB']
  [gA.Additive] [PreservesFiniteLimits gA] [PreservesFiniteColimits gA]
  [gB.Additive] [PreservesFiniteLimits gB] [PreservesFiniteColimits gB]
  [gC.Additive] [PreservesFiniteLimits gC] [PreservesFiniteColimits gC]
  [gD.Additive] [PreservesFiniteLimits gD] [PreservesFiniteColimits gD]

/-- **Cubes of squares of exact functors descend to derived categories.** Given six isomorphisms
filling the faces of a cube of exact functors, if the two composites
`nB' (gB (rA X)) ⟶ rC' (gC (nA X))` of the underived isomorphisms agree for every `X`, then so do
the two composites of the induced isomorphisms of derived categories. -/
theorem mapDerivedCategorySquareIso_cube (cB : nB ⋙ gD ≅ gB ⋙ nB') (cA : nA ⋙ gC ≅ gA ⋙ nA')
    (eY : rA ⋙ nB ≅ nA ⋙ rC) (eZ : rA' ⋙ nB' ≅ nA' ⋙ rC') (uB : rA ⋙ gB ≅ gA ⋙ rA')
    (uD : rC ⋙ gD ≅ gC ⋙ rC')
    (h : ∀ X, cB.inv.app (rA.obj X) ≫ gD.map (eY.hom.app X) ≫ uD.hom.app (nA.obj X) =
      nB'.map (uB.hom.app X) ≫ eZ.hom.app (gA.obj X) ≫ rC'.map (cA.inv.app X))
    (K : DerivedCategory A) :
    (mapDerivedCategorySquareIso cB).inv.app (rA.mapDerivedCategory.obj K) ≫
        gD.mapDerivedCategory.map ((mapDerivedCategorySquareIso eY).hom.app K) ≫
        (mapDerivedCategorySquareIso uD).hom.app (nA.mapDerivedCategory.obj K) =
      nB'.mapDerivedCategory.map ((mapDerivedCategorySquareIso uB).hom.app K) ≫
        (mapDerivedCategorySquareIso eZ).hom.app (gA.mapDerivedCategory.obj K) ≫
        rC'.mapDerivedCategory.map ((mapDerivedCategorySquareIso cA).inv.app K) := by
  have hl := (((((derivedRepresents_mapDerivedCategorySquareIso cB).inv.whiskerLeft
      (ofMap rA)).comp (derivedRepresents_associator_inv (ofMap rA) (ofMap nB) (ofMap gD))).comp
    ((derivedRepresents_mapDerivedCategorySquareIso eY).whiskerRight (ofMap gD))).comp
    (derivedRepresents_associator (ofMap nA) (ofMap rC) (ofMap gD))).comp
    ((derivedRepresents_mapDerivedCategorySquareIso uD).whiskerLeft (ofMap nA))
  have hr := (((((derivedRepresents_associator_inv (ofMap rA) (ofMap gB) (ofMap nB')).comp
    ((derivedRepresents_mapDerivedCategorySquareIso uB).whiskerRight (ofMap nB'))).comp
    (derivedRepresents_associator (ofMap gA) (ofMap rA') (ofMap nB'))).comp
    ((derivedRepresents_mapDerivedCategorySquareIso eZ).whiskerLeft (ofMap gA))).comp
    (derivedRepresents_associator_inv (ofMap gA) (ofMap nA') (ofMap rC'))).comp
    (((derivedRepresents_mapDerivedCategorySquareIso cA).inv.whiskerRight (ofMap rC')).comp
      (derivedRepresents_associator (ofMap nA) (ofMap gC) (ofMap rC')))
  have h₀ : Functor.whiskerLeft rA cB.inv ≫ (Functor.associator rA nB gD).inv ≫
      Functor.whiskerRight eY.hom gD ≫ (Functor.associator nA rC gD).hom ≫
      Functor.whiskerLeft nA uD.hom =
      (Functor.associator rA gB nB').inv ≫ Functor.whiskerRight uB.hom nB' ≫
        (Functor.associator gA rA' nB').hom ≫ Functor.whiskerLeft gA eZ.hom ≫
        (Functor.associator gA nA' rC').inv ≫ Functor.whiskerRight cA.inv rC' ≫
        (Functor.associator nA gC rC').hom := by
    ext X
    simpa using h X
  have := NatTrans.congr_app
    (hl.ext' (hr.congr rfl (by simpa only [Category.assoc] using h₀.symm))) K
  simpa using this

end CategoryTheory.Functor
