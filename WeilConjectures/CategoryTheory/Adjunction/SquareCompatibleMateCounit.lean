/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.CategoryTheory.Adjunction.Unique
public import WeilConjectures.CategoryTheory.Adjunction.SquareCompatibleMate

/-!
# Commutation squares and the counit of a retraction

Let `s ≫ g = 𝟙` be a retraction, with "exceptional direct images" `Ls_!`, `Lg_!`, `L𝟙_!` left
adjoint to `Rs^!`, `Rg^!`, `R𝟙^!`, a composition isomorphism `L𝟙_! ≅ Ls_! ⋙ Lg_!` and an identity
isomorphism `L𝟙_! ≅ 𝟭`. Their conjugates give `Rg^! ⋙ Rs^! ≅ R𝟙^! ≅ 𝟭`. A functor `T` with
commutation isomorphisms `γ` of the left adjoints, compatible with the composition and identity
isomorphisms, and their mates `ζ` carries this isomorphism, evaluated at an object `u`, to the one
on the second level, through `ζ_s` and `ζ_g` (`CategoryTheory.map_conjugateIsoEquiv_comp_eq`).
-/

@[expose] public section

namespace CategoryTheory

section Id

variable {A A' : Type*} [Category* A] [Category* A'] {T : A ⥤ A'} {L : A ⥤ A} {L' : A' ⥤ A'}

/-- An identity isomorphism `iL : L ≅ 𝟭` compatible with a commutation square `γ` makes `γ` and
the identity square mated under the adjunctions `L ⊣ 𝟭` induced by `iL`. -/
lemma Adjunction.isMateSquare_ofNatIsoLeft_id (iL : L ≅ 𝟭 A) (iL' : L' ≅ 𝟭 A')
    (γ : L ⋙ T ≅ T ⋙ L') (h : NatTrans.SquareCompatible γ (Functor.idSquareIso T) iL.hom iL'.hom) :
    (Adjunction.id.ofNatIsoLeft iL.symm).IsMateSquare (Adjunction.id.ofNatIsoLeft iL'.symm) γ
      (Functor.idSquareIso T) := by
  intro K
  have hK : T.map (iL.hom.app K) = γ.hom.app K ≫ iL'.hom.app (T.obj K) := by
    simpa using h K
  simp only [Functor.idSquareIso_hom_app, Adjunction.ofNatIsoLeft_unit,
    Adjunction.ofNatIsoLeft_counit, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Iso.symm_hom, Iso.symm_inv, Adjunction.id_unit, Adjunction.id_counit,
    Functor.id_obj, Functor.id_map, Category.id_comp, Functor.comp_obj]
  simp [hK]

end Id

variable {B V B' V' : Type*} [Category* B] [Category* V] [Category* B'] [Category* V']
  {TB : B ⥤ B'} {TV : V ⥤ V'}
  {Ls : B ⥤ V} {Rs : V ⥤ B} {Lg : V ⥤ B} {Rg : B ⥤ V} {L₁ R₁ : B ⥤ B}
  {Ls' : B' ⥤ V'} {Rs' : V' ⥤ B'} {Lg' : V' ⥤ B'} {Rg' : B' ⥤ V'} {L₁' R₁' : B' ⥤ B'}

/-- **The counit of a retraction under a commutation square**: let `as : Ls ⊣ Rs`,
`ag : Lg ⊣ Rg`, `a₁ : L₁ ⊣ R₁` with `cI : L₁ ≅ Ls ⋙ Lg` and `iI : L₁ ≅ 𝟭`, and similarly on a second
level. If commutation isomorphisms `γ` of the left adjoints are compatible with `cI` and `iI`, then
their mates `ζ` carry `Rg ⋙ Rs ≅ R₁ ≅ 𝟭` (the conjugates of `cI` and `iI`) at `u` to the one at
`u'`, through `ζ_s`, `ζ_g` and an isomorphism `TB u ≅ u'`. -/
lemma map_conjugateIsoEquiv_comp_eq (as : Ls ⊣ Rs) (ag : Lg ⊣ Rg) (a₁ : L₁ ⊣ R₁)
    (as' : Ls' ⊣ Rs') (ag' : Lg' ⊣ Rg') (a₁' : L₁' ⊣ R₁')
    (cI : L₁ ≅ Ls ⋙ Lg) (cE : L₁' ≅ Ls' ⋙ Lg') (iI : L₁ ≅ 𝟭 B) (iE : L₁' ≅ 𝟭 B')
    {γs : Ls ⋙ TV ≅ TB ⋙ Ls'} {γg : Lg ⋙ TB ≅ TV ⋙ Lg'} (γ₁ : L₁ ⋙ TB ≅ TB ⋙ L₁')
    {ζs : Rs ⋙ TB ≅ TV ⋙ Rs'} {ζg : Rg ⋙ TV ≅ TB ⋙ Rg'} {ζ₁ : R₁ ⋙ TB ≅ TB ⋙ R₁'}
    (hs : as.IsMateSquare as' γs ζs) (hg : ag.IsMateSquare ag' γg ζg)
    (h₁ : a₁.IsMateSquare a₁' γ₁ ζ₁)
    (hc : NatTrans.SquareCompatible γ₁ (Functor.pasteSquareIso γs γg) cI.hom cE.hom)
    (hi : NatTrans.SquareCompatible γ₁ (Functor.idSquareIso TB) iI.hom iE.hom)
    {u : B} {u' : B'} (r : TB.obj u ≅ u') :
    TB.map ((conjugateIsoEquiv (as.comp ag) a₁ cI ≪≫
        a₁.rightAdjointUniq (Adjunction.id.ofNatIsoLeft iI.symm)).hom.app u) ≫ r.hom =
      ζs.hom.app (Rg.obj u) ≫ Rs'.map (ζg.hom.app u ≫ Rg'.map r.hom) ≫
        (conjugateIsoEquiv (as'.comp ag') a₁' cE ≪≫
          a₁'.rightAdjointUniq (Adjunction.id.ofNatIsoLeft iE.symm)).hom.app u' := by
  -- the composition isomorphisms on the side of the right adjoints
  have hA := NatTrans.SquareCompatible.conjugateEquiv (hs.comp hg) h₁ hc
  -- the identity isomorphisms on the side of the right adjoints
  have hB := NatTrans.SquareCompatible.conjugateEquiv h₁
    (Adjunction.isMateSquare_ofNatIsoLeft_id iI iE γ₁ hi) (NatTrans.SquareCompatible.id γ₁)
  have hAu := hA u
  have hBu := hB u
  simp only [Functor.comp_obj, Functor.pasteSquareIso_hom_app, Functor.idSquareIso_hom_app,
    Functor.id_obj] at hAu hBu
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.map_comp, Category.assoc,
    conjugateIsoEquiv_apply_hom, Adjunction.rightAdjointUniq, Iso.refl_hom]
  rw [Category.comp_id] at hBu
  rw [hBu, Category.assoc, reassoc_of% hAu]
  have n := ((conjugateEquiv (as'.comp ag') a₁' cE.hom) ≫
    (conjugateEquiv a₁' (Adjunction.id.ofNatIsoLeft iE.symm) (𝟙 L₁'))).naturality r.hom
  simp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map,
    NatTrans.comp_app, Category.assoc] at n
  simp only [n]

end CategoryTheory
