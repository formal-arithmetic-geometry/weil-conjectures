/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Adjunction.ExchangeRightPaste
public import WeilConjectures.CategoryTheory.Adjunction.SquareCompatibleMate
public import WeilConjectures.CategoryTheory.ExchangeFormalism.Composition

/-!
# Morphisms of exchange formalisms

Let `F` and `G` be exchange formalisms (`CategoryTheory.ExchangeFormalism`) indexed by the same
category `𝒞` with the same class `𝒪` of open immersions. A *morphism* `F ⟶ G`
(`CategoryTheory.ExchangeFormalism.Morphism`) consists of functors `T_X : F.obj X ⥤ G.obj X`
(think: a change of coefficients) with commutation isomorphisms

* `f^* ⋙ T_X ≅ T_Y ⋙ f^*` with the pullbacks, compatible with their composition and identity
  isomorphisms;
* `j_! ⋙ T_Y ≅ T_X ⋙ j_!` with the extensions by zero, mated with the former under `j_! ⊣ j^*`;
* `f_* ⋙ T_Y ≅ T_X ⋙ f_*` with the pushforwards, mated with the former under `f^* ⊣ f_*`.

Since all the comparison maps of an exchange formalism are mates of the composition isomorphisms
of the pullbacks, they are compatible with these commutation squares
(`CategoryTheory.NatTrans.SquareCompatible`). This file proves it for the base change and
exchange maps (`squareCompatible_baseChange`, `squareCompatible_exchange`), the composition
isomorphisms of the pushforwards and of the extensions by zero, the comparisons along
refinements of factorizations (`squareCompatible_refinementComparison`) and the composition
isomorphisms of triangles of factorizations (`squareCompatible_compIso`), through the
commutation squares `shriekIso i p : (i_! ⋙ p_*) ⋙ T ≅ T ⋙ (i_! ⋙ p_*)` of the compactly
supported direct images.
-/

@[expose] public section

universe w₁ w₂ v₁ v₂ v u

namespace CategoryTheory

open NatTrans

section Whisker

variable {A B A' B' : Type*} [Category* A] [Category* B] [Category* A'] [Category* B']
  {T : A ⥤ A'} {T' : B ⥤ B'} {F G : A ⥤ B} {F' F'' G' G'' : A' ⥤ B'}

/-- Changing the target functors of commutation squares along isomorphisms `eF : F' ≅ F''` and
`eG : G' ≅ G''` preserves compatibility, the second transformation being conjugated by `eF` and
`eG`. -/
lemma NatTrans.SquareCompatible.trans_isoWhiskerLeft {ιF : F ⋙ T' ≅ T ⋙ F'}
    {ιG : G ⋙ T' ≅ T ⋙ G'} {α : F ⟶ G} {α' : F' ⟶ G'} (h : SquareCompatible ιF ιG α α')
    (eF : F' ≅ F'') (eG : G' ≅ G'') :
    SquareCompatible (ιF ≪≫ Functor.isoWhiskerLeft T eF) (ιG ≪≫ Functor.isoWhiskerLeft T eG) α
      (eF.inv ≫ α' ≫ eG.hom) := by
  intro K
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, Functor.comp_obj, reassoc_of% (h K)]
  simp

/-- Changing the target functor of the source commutation square along an isomorphism
`eF : F' ≅ F''` preserves compatibility, the second transformation being precomposed with
`eF⁻¹`. -/
lemma NatTrans.SquareCompatible.trans_isoWhiskerLeft_left {ιF : F ⋙ T' ≅ T ⋙ F'}
    {ιG : G ⋙ T' ≅ T ⋙ G'} {α : F ⟶ G} {α' : F' ⟶ G'} (h : SquareCompatible ιF ιG α α')
    (eF : F' ≅ F'') :
    SquareCompatible (ιF ≪≫ Functor.isoWhiskerLeft T eF) ιG α (eF.inv ≫ α') := by
  intro K
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, Functor.comp_obj, h K]
  simp

end Whisker

section PasteWhisker

variable {A₁ A₂ A₃ B₁ B₂ B₃ : Type*} [Category* A₁] [Category* A₂] [Category* A₃]
  [Category* B₁] [Category* B₂] [Category* B₃]
  {F₁ : A₁ ⥤ A₂} {F₂ : A₂ ⥤ A₃} {F₁' F₁'' : B₁ ⥤ B₂} {F₂' F₂'' : B₂ ⥤ B₃}
  {T₁ : A₁ ⥤ B₁} {T₂ : A₂ ⥤ B₂} {T₃ : A₃ ⥤ B₃}

/-- Pasting commutation squares whose target functors are changed along isomorphisms `e₁`, `e₂`
is changing the target of the pasted square along the horizontal composite of `e₁` and `e₂`. -/
lemma Functor.pasteSquareIso_trans_isoWhiskerLeft (ι₁ : F₁ ⋙ T₂ ≅ T₁ ⋙ F₁')
    (ι₂ : F₂ ⋙ T₃ ≅ T₂ ⋙ F₂') (e₁ : F₁' ≅ F₁'') (e₂ : F₂' ≅ F₂'') :
    Functor.pasteSquareIso (ι₁ ≪≫ Functor.isoWhiskerLeft T₁ e₁)
        (ι₂ ≪≫ Functor.isoWhiskerLeft T₂ e₂) =
      Functor.pasteSquareIso ι₁ ι₂ ≪≫ Functor.isoWhiskerLeft T₁ (NatIso.hcomp e₁ e₂) := by
  ext K
  simp only [Functor.pasteSquareIso_hom_app, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Functor.comp_obj, Functor.map_comp,
    NatIso.hcomp_hom, NatTrans.hcomp_app, Category.assoc]
  rw [← e₂.hom.naturality_assoc]

end PasteWhisker

section IdAdjunction

variable {A A' : Type*} [Category* A] [Category* A']

/-- The identity commutation squares are mated under the identity adjunctions. -/
lemma Adjunction.isMateSquare_id (T : A ⥤ A') :
    Adjunction.id.IsMateSquare Adjunction.id (Functor.idSquareIso T) (Functor.idSquareIso T) := by
  intro K
  simp

end IdAdjunction

namespace ExchangeFormalism

variable {𝒞 : Type u} [Category.{v} 𝒞] {𝒪 : MorphismProperty 𝒞}

/-- The base change map of the extension by zero is the exchange morphism
`CategoryTheory.Adjunction.exchangeLeft` of the square isomorphism. -/
lemma baseChange_eq_exchangeLeft (F : ExchangeFormalism.{w₁, v₁} 𝒞 𝒪) {U' U Z' Z : 𝒞}
    (t : U' ⟶ U) (l : U' ⟶ Z') (r : U ⟶ Z) (b : Z' ⟶ Z) [Fact (𝒪 l)] [Fact (𝒪 r)]
    (w : t ≫ r = l ≫ b) :
    F.baseChange t l r b w =
      Adjunction.exchangeLeft (F.shAdj r) (F.shAdj l) (F.sqIso t l r b w) := by
  ext K
  simp [baseChange, Adjunction.exchangeLeft_app, mateEquiv]

/-- The exchange map is the exchange morphism `CategoryTheory.Adjunction.exchangeRight` of the
inverse of the base change map. -/
lemma exchange_eq_exchangeRight (F : ExchangeFormalism.{w₁, v₁} 𝒞 𝒪) {U' U Z' Z : 𝒞}
    (t : U' ⟶ U) (l : U' ⟶ Z') (r : U ⟶ Z) (b : Z' ⟶ Z) [Fact (𝒪 l)] [Fact (𝒪 r)]
    (w : t ≫ r = l ≫ b) [IsIso (F.baseChange t l r b w)] :
    F.exchange t l r b w =
      Adjunction.exchangeRight (F.adj t) (F.adj b) (asIso (F.baseChange t l r b w)).symm := by
  rw [Adjunction.exchangeRight_eq_mateEquiv, exchange]
  rfl

variable (F : ExchangeFormalism.{w₁, v₁} 𝒞 𝒪) (G : ExchangeFormalism.{w₂, v₂} 𝒞 𝒪)

/-- **A morphism of exchange formalisms** `F ⟶ G` indexed by the same category: functors
`T_X : F.obj X ⥤ G.obj X` with commutation isomorphisms with the pullbacks (compatible with
their composition and identity isomorphisms), with the extensions by zero and with the
pushforwards, the last two mated with the first under the adjunctions `j_! ⊣ j^*` and
`f^* ⊣ f_*`. -/
structure Morphism where
  /-- The functor `T_X : F.obj X ⥤ G.obj X`. -/
  functor (X : 𝒞) : F.obj X ⥤ G.obj X
  /-- The commutation isomorphism `f^* ⋙ T_X ≅ T_Y ⋙ f^*` with the pullbacks. -/
  pbIso {X Y : 𝒞} (f : X ⟶ Y) : F.pb f ⋙ functor X ≅ functor Y ⋙ G.pb f
  squareCompatible_pbComp {X Y Z : 𝒞} (f : X ⟶ Y) (g : Y ⟶ Z) :
    SquareCompatible (pbIso (f ≫ g)) (Functor.pasteSquareIso (pbIso g) (pbIso f))
      (F.pbComp f g).hom (G.pbComp f g).hom
  squareCompatible_pbId (X : 𝒞) :
    SquareCompatible (pbIso (𝟙 X)) (Functor.idSquareIso (functor X)) (F.pbId X).hom
      (G.pbId X).hom
  /-- The commutation isomorphism `j_! ⋙ T_Y ≅ T_X ⋙ j_!` with the extensions by zero. -/
  shIso {X Y : 𝒞} (j : X ⟶ Y) [Fact (𝒪 j)] : F.sh j ⋙ functor Y ≅ functor X ⋙ G.sh j
  isMateSquare_shIso {X Y : 𝒞} (j : X ⟶ Y) [Fact (𝒪 j)] :
    (F.shAdj j).IsMateSquare (G.shAdj j) (shIso j) (pbIso j)
  /-- The commutation isomorphism `f_* ⋙ T_Y ≅ T_X ⋙ f_*` with the pushforwards. -/
  pfIso {X Y : 𝒞} (f : X ⟶ Y) : F.pf f ⋙ functor Y ≅ functor X ⋙ G.pf f
  isMateSquare_pfIso {X Y : 𝒞} (f : X ⟶ Y) :
    (F.adj f).IsMateSquare (G.adj f) (pbIso f) (pfIso f)

namespace Morphism

variable {F G} (M : Morphism F G)

/-- The commutation isomorphism `(i_! ⋙ p_*) ⋙ T ≅ T ⋙ (i_! ⋙ p_*)` with the compactly supported
direct image of a factorization `X ⟶[i] Z ⟶[p] Y`. -/
noncomputable abbrev shriekIso {X Y Z : 𝒞} (i : X ⟶ Z) [Fact (𝒪 i)] (p : Z ⟶ Y) :
    F.shriek i p ⋙ M.functor Y ≅ M.functor X ⋙ G.shriek i p :=
  Functor.pasteSquareIso (M.shIso i) (M.pfIso p)

section Pullback

variable {X Y Z : 𝒞}

/-- The commutation isomorphisms with the pullbacks are compatible with the flexible composition
isomorphisms `h^* ≅ g^* ⋙ f^*`. -/
lemma squareCompatible_pbComp' (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z) (w : f ≫ g = h) :
    SquareCompatible (M.pbIso h) (Functor.pasteSquareIso (M.pbIso g) (M.pbIso f))
      (F.pbComp' f g h w).hom (G.pbComp' f g h w).hom := by
  subst w
  rw [pbComp'_rfl, pbComp'_rfl]
  exact M.squareCompatible_pbComp f g

/-- The commutation isomorphisms with the pullbacks are compatible with the square isomorphisms
`r^* ⋙ t^* ≅ b^* ⋙ l^*`. -/
lemma squareCompatible_sqIso {U' U Z' Z : 𝒞} (t : U' ⟶ U) (l : U' ⟶ Z') (r : U ⟶ Z)
    (b : Z' ⟶ Z) (w : t ≫ r = l ≫ b) :
    SquareCompatible (Functor.pasteSquareIso (M.pbIso r) (M.pbIso t))
      (Functor.pasteSquareIso (M.pbIso b) (M.pbIso l)) (F.sqIso t l r b w).hom
      (G.sqIso t l r b w).hom :=
  (M.squareCompatible_pbComp' t r (t ≫ r) rfl).inv.comp
    (M.squareCompatible_pbComp' l b (t ≫ r) w.symm)

end Pullback

section Square

variable {U' U Z' Z : 𝒞} (t : U' ⟶ U) (l : U' ⟶ Z') (r : U ⟶ Z) (b : Z' ⟶ Z) [Fact (𝒪 l)]
  [Fact (𝒪 r)] (w : t ≫ r = l ≫ b)

/-- The base change maps `t^* ⋙ l_! ⟶ r_! ⋙ b^*` of the extension by zero are compatible with the
commutation squares. -/
lemma squareCompatible_baseChange :
    SquareCompatible (Functor.pasteSquareIso (M.pbIso t) (M.shIso l))
      (Functor.pasteSquareIso (M.shIso r) (M.pbIso b)) (F.baseChange t l r b w)
      (G.baseChange t l r b w) := by
  rw [baseChange_eq_exchangeLeft, baseChange_eq_exchangeLeft]
  exact SquareCompatible.exchangeLeft (M.isMateSquare_shIso r) (M.isMateSquare_shIso l)
    (M.squareCompatible_sqIso t l r b w)

/-- The exchange maps `t_* ⋙ r_! ⟶ l_! ⋙ b_*` are compatible with the commutation squares. -/
lemma squareCompatible_exchange [IsIso (F.baseChange t l r b w)]
    [IsIso (G.baseChange t l r b w)] :
    SquareCompatible (Functor.pasteSquareIso (M.pfIso t) (M.shIso r))
      (Functor.pasteSquareIso (M.shIso l) (M.pfIso b)) (F.exchange t l r b w)
      (G.exchange t l r b w) := by
  rw [exchange_eq_exchangeRight, exchange_eq_exchangeRight]
  exact SquareCompatible.exchangeRight (M.isMateSquare_pfIso t) (M.isMateSquare_pfIso b)
    (SquareCompatible.inv (e := asIso (F.baseChange t l r b w))
      (e' := asIso (G.baseChange t l r b w)) (M.squareCompatible_baseChange t l r b w))

end Square

section Composition

variable {X Y Z : 𝒞}

/-- The composition isomorphisms `h_* ≅ f_* ⋙ g_*` of the pushforwards are compatible with the
commutation squares. -/
lemma squareCompatible_pfComp' (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z) (w : f ≫ g = h) :
    SquareCompatible (M.pfIso h) (Functor.pasteSquareIso (M.pfIso f) (M.pfIso g))
      (F.pfComp' f g h w).hom (G.pfComp' f g h w).hom :=
  SquareCompatible.conjugateEquiv (M.isMateSquare_pfIso h)
    ((M.isMateSquare_pfIso g).comp (M.isMateSquare_pfIso f))
    (M.squareCompatible_pbComp' f g h w).inv

/-- The composition isomorphisms `j_! ≅ j₁_! ⋙ j₂_!` of the extensions by zero are compatible
with the commutation squares. -/
lemma squareCompatible_shComp' (j₁ : X ⟶ Y) (j₂ : Y ⟶ Z) (j : X ⟶ Z) [Fact (𝒪 j₁)]
    [Fact (𝒪 j₂)] [Fact (𝒪 j)] (w : j₁ ≫ j₂ = j) :
    SquareCompatible (M.shIso j) (Functor.pasteSquareIso (M.shIso j₁) (M.shIso j₂))
      (F.shComp' j₁ j₂ j w).hom (G.shComp' j₁ j₂ j w).hom :=
  SquareCompatible.conjugateEquiv_symm
    ((M.isMateSquare_shIso j₁).comp (M.isMateSquare_shIso j₂)) (M.isMateSquare_shIso j)
    (M.squareCompatible_pbComp' j₁ j₂ j w).inv

/-- The identity isomorphisms `(𝟙 X)_* ≅ 𝟭` are compatible with the commutation squares. -/
lemma squareCompatible_pfId (X : 𝒞) :
    SquareCompatible (M.pfIso (𝟙 X)) (Functor.idSquareIso (M.functor X)) (F.pfId X).hom
      (G.pfId X).hom :=
  SquareCompatible.conjugateEquiv (M.isMateSquare_pfIso (𝟙 X))
    (Adjunction.isMateSquare_id (M.functor X)) (M.squareCompatible_pbId X).inv

/-- The identity isomorphisms `(𝟙 X)_! ≅ 𝟭` are compatible with the commutation squares. -/
lemma squareCompatible_shId (X : 𝒞) [Fact (𝒪 (𝟙 X))] :
    SquareCompatible (M.shIso (𝟙 X)) (Functor.idSquareIso (M.functor X)) (F.shId X).hom
      (G.shId X).hom :=
  SquareCompatible.conjugateEquiv_symm (Adjunction.isMateSquare_id (M.functor X))
    (M.isMateSquare_shIso (𝟙 X)) (M.squareCompatible_pbId X).inv

end Composition

section Refinement

variable {X Y Z Z₁ : 𝒞}

/-- **The comparisons along refinements are compatible with the commutation squares** of the
compactly supported direct images. -/
lemma squareCompatible_refinementComparison (i : X ⟶ Z) (p : Z ⟶ Y) (i₁ : X ⟶ Z₁)
    (p₁ : Z₁ ⟶ Y) [Fact (𝒪 i)] [Fact (𝒪 i₁)] (r : Z ⟶ Z₁) (w : 𝟙 X ≫ i₁ = i ≫ r)
    (hp : r ≫ p₁ = p) [IsIso (F.baseChange (𝟙 X) i i₁ r w)]
    [IsIso (G.baseChange (𝟙 X) i i₁ r w)] :
    SquareCompatible (M.shriekIso i₁ p₁) (M.shriekIso i p)
      (F.refinementComparison i p i₁ p₁ r w hp) (G.refinementComparison i p i₁ p₁ r w hp) :=
  (SquareCompatible.leftUnitor_inv (M.shriekIso i₁ p₁)).comp
    ((SquareCompatible.whiskerRight (M.shriekIso i₁ p₁) (M.squareCompatible_pfId X).inv).comp
    ((SquareCompatible.associator_inv (M.pfIso (𝟙 X)) (M.shIso i₁) (M.pfIso p₁)).comp
    ((SquareCompatible.whiskerRight (M.pfIso p₁)
      (M.squareCompatible_exchange (𝟙 X) i i₁ r w)).comp
    ((SquareCompatible.associator_hom (M.shIso i) (M.pfIso r) (M.pfIso p₁)).comp
    (SquareCompatible.whiskerLeft (M.shIso i) (M.squareCompatible_pfComp' r p₁ p hp).inv)))))

end Refinement

section Triangle

variable {X Y S : 𝒞}

/-- **The composition isomorphisms of triangles of factorizations are compatible with the
commutation squares** of the compactly supported direct images. -/
lemma squareCompatible_compIso (T : ShriekTriangle 𝒪 X Y S)
    [IsIso (F.baseChange T.p₁ T.q T.i₂ T.r T.w)] [IsIso (F.exchange T.p₁ T.q T.i₂ T.r T.w)]
    [IsIso (G.baseChange T.p₁ T.q T.i₂ T.r T.w)] [IsIso (G.exchange T.p₁ T.q T.i₂ T.r T.w)] :
    SquareCompatible (Functor.pasteSquareIso (M.shriekIso T.i₁ T.p₁) (M.shriekIso T.i₂ T.p₂))
      (M.shriekIso T.i T.p) (F.compIso T).hom (G.compIso T).hom := by
  have hx : SquareCompatible (Functor.pasteSquareIso (M.pfIso T.p₁) (M.shIso T.i₂))
      (Functor.pasteSquareIso (M.shIso T.q) (M.pfIso T.r))
      (asIso (F.exchange T.p₁ T.q T.i₂ T.r T.w)).hom
      (asIso (G.exchange T.p₁ T.q T.i₂ T.r T.w)).hom :=
    M.squareCompatible_exchange T.p₁ T.q T.i₂ T.r T.w
  have h := (SquareCompatible.associator_hom (M.shIso T.i₁) (M.pfIso T.p₁)
    (M.shriekIso T.i₂ T.p₂)).comp
    ((SquareCompatible.whiskerLeft (M.shIso T.i₁)
      ((SquareCompatible.associator_inv (M.pfIso T.p₁) (M.shIso T.i₂) (M.pfIso T.p₂)).comp
        ((SquareCompatible.whiskerRight (M.pfIso T.p₂) hx).comp
          (SquareCompatible.associator_hom (M.shIso T.q) (M.pfIso T.r) (M.pfIso T.p₂))))).comp
    ((SquareCompatible.associator_inv (M.shIso T.i₁) (M.shIso T.q)
      (Functor.pasteSquareIso (M.pfIso T.r) (M.pfIso T.p₂))).comp
    ((SquareCompatible.whiskerRight (Functor.pasteSquareIso (M.pfIso T.r) (M.pfIso T.p₂))
      (M.squareCompatible_shComp' T.i₁ T.q T.i T.i_q).inv).comp
    (SquareCompatible.whiskerLeft (M.shIso T.i) (M.squareCompatible_pfComp' T.r T.p₂ T.p
      T.r_p).inv))))
  refine SquareCompatible.of_eq_natTrans h ?_ ?_
  · ext K
    simp [compIso, shriek]
  · ext K
    simp [compIso, shriek]

end Triangle

end Morphism

end ExchangeFormalism

end CategoryTheory
