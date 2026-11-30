/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.LowerShriek.CoefficientChangeComposition
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.LowerShriek.CompositionTriangle
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.LowerShriek.PushforwardDataExchangeFormalism

/-!
# The composition isomorphism of a pushforward datum and triangles of compactifications

For a pushforward datum `P` (`ProEtale.CondensedRing.BoundedConstructiblePushforwardData`), the
composition isomorphism `R(f ≫ g)_! ≅ Rf_!^c ⋙ Rg_!^{c'}` attached to compactifications `c`,
`c'` and `d` (`BoundedConstructiblePushforwardData.lowerShriekCompOfCompactifications`) is the
comparison with the composite compactification `c.overComp c' d` followed by the inverse of the
composition isomorphism of the triangle of compactifications
`ProEtale.CondensedRing.triangleOfCompactifications c c' d hd` in the exchange formalism of `P`
(`BoundedConstructiblePushforwardData.lowerShriekCompOfCompactifications_hom_eq`). This is the
generalisation to any pushforward datum of
`ProEtale.CondensedRing.boundedConstructibleLowerShriekCompOfCompactifications_padicAlgCl_hom_eq`,
with the same proof.
-/

@[expose] public section

universe u

open CategoryTheory Limits

open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme

namespace BoundedConstructiblePushforwardData

variable {Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ] [IsCommMonObj Λ]
  {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] (P : BoundedConstructiblePushforwardData Λ ℓ k)

/-- The exchange formalism of the pushforward datum `P`. -/
local notation "𝔽" => exchangeFormalism P

section Identifications

variable {X Y Z : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] [LocallyOfFiniteType Y.hom]
  [QuasiCompact Y.hom] [IsSeparated Y.hom] [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
  [IsSeparated Z.hom]

/-- The composition isomorphism `(j ≫ j')_! ≅ j_! ⋙ j'_!` of the extensions by zero is the one of
the exchange formalism of `P`. -/
lemma openImmersionLowerShriekComp_eq_shComp' (j : X ⟶ Y) (j' : Y ⟶ Z)
    [IsOpenImmersion j.left] [IsOpenImmersion j'.left] [IsOpenImmersion (j ≫ j').left] :
    boundedConstructibleOpenImmersionLowerShriekComp Λ ℓ j j' =
      (𝔽).shComp' (SepFinType.homMk j) (SepFinType.homMk j') (SepFinType.homMk (j ≫ j'))
        (ObjectProperty.hom_ext _ rfl) := by
  rw [ExchangeFormalism.shComp',
    show (𝔽).pbComp' (SepFinType.homMk j) (SepFinType.homMk j') (SepFinType.homMk (j ≫ j'))
      (ObjectProperty.hom_ext _ rfl) =
      (𝔽).pbComp' (SepFinType.homMk j) (SepFinType.homMk j')
        (SepFinType.homMk j ≫ SepFinType.homMk j') rfl from rfl,
    ExchangeFormalism.pbComp'_rfl]
  rfl

/-- The composition isomorphism `Rf_* ⋙ Rg_* ≅ R(f ≫ g)_*` of `P` is the inverse of the one of
the exchange formalism of `P`. -/
lemma lowerStarComp_eq_pfComp' (f : X ⟶ Y) (g : Y ⟶ Z) :
    P.lowerStarComp f g =
      ((𝔽).pfComp' (SepFinType.homMk f) (SepFinType.homMk g)
        (SepFinType.homMk f ≫ SepFinType.homMk g) rfl).symm := by
  rw [ExchangeFormalism.pfComp', ExchangeFormalism.pbComp'_rfl]
  rfl

end Identifications

section Exchange

variable {X Z X' Z' : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] [LocallyOfFiniteType Z.hom]
  [QuasiCompact Z.hom] [IsSeparated Z.hom] [LocallyOfFiniteType X'.hom] [QuasiCompact X'.hom]
  [IsSeparated X'.hom] [LocallyOfFiniteType Z'.hom] [QuasiCompact Z'.hom] [IsSeparated Z'.hom]
  {p : X' ⟶ X} {i' : X' ⟶ Z'} {j : X ⟶ Z} {p' : Z' ⟶ Z} [IsOpenImmersion i'.left]
  [IsOpenImmersion j.left]

/-- The exchange morphism `Rp_* ⋙ j_! ⟶ i'_! ⋙ Rp'_*` of `P` for a cartesian square is the
exchange map of the exchange formalism of `P`. -/
lemma lowerStarOpenImmersionLowerShriekExchange_eq_exchange (sq : IsPullback p i' j p') :
    haveI := P.isIso_baseChange_exchangeFormalism sq
    P.lowerStarOpenImmersionLowerShriekExchange sq =
      ((𝔽).exchange (SepFinType.homMk p) (SepFinType.homMk i') (SepFinType.homMk j)
        (SepFinType.homMk p') (SepFinType.homMk_comp_homMk sq.w)) := by
  rw [lowerStarOpenImmersionLowerShriekExchange, Adjunction.exchangeRight_eq_mateEquiv,
    ExchangeFormalism.exchange, P.boundedConstructibleOpenImmersionLowerShriekBaseChangeIso_hom_eq]
  rfl

end Exchange

variable {X Y S : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] [LocallyOfFiniteType Y.hom]
  [QuasiCompact Y.hom] [IsSeparated Y.hom] [LocallyOfFiniteType S.hom] [QuasiCompact S.hom]
  [IsSeparated S.hom] {f : X ⟶ Y} {g : Y ⟶ S}

/-- The base change map of the square of a triangle of compactifications is an isomorphism in the
exchange formalism of `P`. -/
lemma isIso_baseChange_triangleShriekTriangle
    (T : AlgebraicGeometry.Compactification.Triangle f.left g.left) :
    IsIso ((𝔽).baseChange (triangleShriekTriangle T).p₁ (triangleShriekTriangle T).q
      (triangleShriekTriangle T).i₂ (triangleShriekTriangle T).r
      (triangleShriekTriangle T).w) :=
  P.isIso_baseChange_exchangeFormalism (Compactification.Triangle.isPullback_over T)

/-- The exchange map of the square of a triangle of compactifications is an isomorphism in the
exchange formalism of `P` when the exchange morphism of `P` is. -/
lemma isIso_exchange_triangleShriekTriangle
    (T : AlgebraicGeometry.Compactification.Triangle f.left g.left)
    [IsIso (P.lowerStarOpenImmersionLowerShriekExchange
      (Compactification.Triangle.isPullback_over T))] :
    haveI := P.isIso_baseChange_triangleShriekTriangle T
    IsIso ((𝔽).exchange (triangleShriekTriangle T).p₁ (triangleShriekTriangle T).q
      (triangleShriekTriangle T).i₂ (triangleShriekTriangle T).r
      (triangleShriekTriangle T).w) := by
  have h : IsIso (P.lowerStarOpenImmersionLowerShriekExchange
      (Compactification.Triangle.isPullback_over T)) := inferInstance
  rw [P.lowerStarOpenImmersionLowerShriekExchange_eq_exchange] at h
  exact h

section OfData

variable (c : AlgebraicGeometry.Compactification f.left)
  (c' : AlgebraicGeometry.Compactification g.left)
  (d : AlgebraicGeometry.Compactification (c.overG ≫ c'.overI).left)
  (hd : IsPullback c.overG d.overI c'.overI d.overG)

/-- The base change map of the square of the triangle `compShriekTriangle` is an isomorphism in
the exchange formalism of `P`. -/
lemma isIso_baseChange_compShriekTriangle :
    IsIso ((𝔽).baseChange (compShriekTriangle c c' d hd).p₁ (compShriekTriangle c c' d hd).q
      (compShriekTriangle c c' d hd).i₂ (compShriekTriangle c c' d hd).r
      (compShriekTriangle c c' d hd).w) :=
  P.isIso_baseChange_exchangeFormalism hd

/-- The exchange map of the square of the triangle `compShriekTriangle` is an isomorphism in the
exchange formalism of `P` when the exchange morphism of `P` is. -/
lemma isIso_exchange_compShriekTriangle [IsIso (P.lowerStarOpenImmersionLowerShriekExchange hd)] :
    haveI := P.isIso_baseChange_compShriekTriangle c c' d hd
    IsIso ((𝔽).exchange (compShriekTriangle c c' d hd).p₁ (compShriekTriangle c c' d hd).q
      (compShriekTriangle c c' d hd).i₂ (compShriekTriangle c c' d hd).r
      (compShriekTriangle c c' d hd).w) := by
  have h : IsIso (P.lowerStarOpenImmersionLowerShriekExchange hd) := inferInstance
  rw [P.lowerStarOpenImmersionLowerShriekExchange_eq_exchange] at h
  exact h

/-- The isomorphism `(i ≫ i')_! ⋙ R(p' ≫ q)_* ≅ (i_! ⋙ Rp_*) ⋙ (j_! ⋙ Rq_*)` in the definition of
the composition isomorphism of `P` is the inverse of the composition isomorphism of the triangle
`compShriekTriangle` of the exchange formalism of `P`. -/
lemma compShriekTriangle_compIso_symm [IsIso (P.lowerStarOpenImmersionLowerShriekExchange hd)] :
    haveI := P.isIso_baseChange_compShriekTriangle c c' d hd
    haveI := P.isIso_exchange_compShriekTriangle c c' d hd
    Functor.isoWhiskerRight
        (boundedConstructibleOpenImmersionLowerShriekComp Λ ℓ c.overI d.overI) _ ≪≫
      Functor.isoWhiskerLeft _ (P.lowerStarComp d.overG c'.overG).symm ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight
          (asIso (P.lowerStarOpenImmersionLowerShriekExchange hd)).symm _ ≪≫
        Functor.associator _ _ _) ≪≫
      (Functor.associator _ _ _).symm =
    ((𝔽).compIso (compShriekTriangle c c' d hd)).symm := by
  have := P.isIso_baseChange_compShriekTriangle c c' d hd
  have := P.isIso_exchange_compShriekTriangle c c' d hd
  ext1
  rw [P.openImmersionLowerShriekComp_eq_shComp', P.lowerStarComp_eq_pfComp']
  simp only [P.lowerStarOpenImmersionLowerShriekExchange_eq_exchange]
  exact congrArg Iso.hom (Functor.compIso_symm_aux _ _ _)

/-- **The composition isomorphism of `P` through a triangle of compactifications**: the isomorphism
`R(f ≫ g)_! ≅ Rf_!^c ⋙ Rg_!^{c'}` of compactifications `c`, `c'` and `d` is the comparison with the
composite compactification followed by the inverse of the composition isomorphism of the triangle
of factorizations `triangleShriekTriangle (triangleOfCompactifications c c' d hd)`. -/
lemma lowerShriekCompOfCompactifications_hom_eq (hP : P.IsIsoRefinementPushforward)
    [IsIso (P.lowerStarOpenImmersionLowerShriekExchange hd)]
    [IsIso (P.lowerStarOpenImmersionLowerShriekExchange
      (Compactification.Triangle.isPullback_over (triangleOfCompactifications c c' d hd)))] :
    haveI := P.isIso_baseChange_triangleShriekTriangle (triangleOfCompactifications c c' d hd)
    haveI := P.isIso_exchange_triangleShriekTriangle (triangleOfCompactifications c c' d hd)
    (lowerShriekCompOfCompactifications hP c c' d hd).hom =
      (lowerShriekOfCompactificationIso hP (compactificationOverField (f ≫ g))
          (c.overComp c' d)).hom ≫
        ((𝔽).compIso (triangleShriekTriangle (triangleOfCompactifications c c' d hd))).inv := by
  have := P.isIso_baseChange_triangleShriekTriangle (triangleOfCompactifications c c' d hd)
  have := P.isIso_exchange_triangleShriekTriangle (triangleOfCompactifications c c' d hd)
  have := P.isIso_baseChange_compShriekTriangle c c' d hd
  have := P.isIso_exchange_compShriekTriangle c c' d hd
  have h1 : IsIso ((𝔽).baseChange (𝟙 (SepFinType.mk X)) (SepFinType.homMk c.overI)
      (SepFinType.homMk c.overI) (𝟙 _)
      (triangleShriekTriangleHomCompShriekTriangle c c' d hd).wf) :=
    P.isIso_baseChange_exchangeFormalism
      (IsPullback.of_horiz_isIso ⟨by simp⟩ : IsPullback (𝟙 X) c.overI c.overI (𝟙 _))
  have h2 : IsIso ((𝔽).baseChange (𝟙 (SepFinType.mk Y)) (SepFinType.homMk c'.overI)
      (SepFinType.homMk c'.overI) (𝟙 _)
      (triangleShriekTriangleHomCompShriekTriangle c c' d hd).wg) :=
    P.isIso_baseChange_exchangeFormalism
      (IsPullback.of_horiz_isIso ⟨by simp⟩ : IsPullback (𝟙 Y) c'.overI c'.overI (𝟙 _))
  have h3 : IsIso ((𝔽).baseChange (𝟙 (SepFinType.mk X)) (SepFinType.homMk (c.overComp c' d).overI)
      (SepFinType.homMk (c.overI ≫ d.overI))
      (SepFinType.homMk (AlgebraicGeometry.Compactification.overCompObjIso c c' d).hom)
      (triangleShriekTriangleHomCompShriekTriangle c c' d hd).wfg) :=
    P.isIso_baseChange_exchangeFormalism
      (IsPullback.of_horiz_isIso ⟨by simp⟩ : IsPullback (𝟙 X) (c.overComp c' d).overI
        (c.overI ≫ d.overI) (AlgebraicGeometry.Compactification.overCompObjIso c c' d).hom)
  have h4 : IsIso ((𝔽).baseChange (𝟙 (SepFinType.mk c.overObj))
      (SepFinType.homMk (Compactification.Triangle.overQ (triangleOfCompactifications c c' d hd)))
      (SepFinType.homMk d.overI)
      (SepFinType.homMk (AlgebraicGeometry.Compactification.overCompObjIso c c' d).hom)
      (triangleShriekTriangleHomCompShriekTriangle c c' d hd).q_comm) :=
    P.isIso_baseChange_exchangeFormalism
      (IsPullback.of_horiz_isIso ⟨Over.OverMorphism.ext (by
        simp [AlgebraicGeometry.Compactification.overCompObjIso,
          Compactification.Triangle.overQ])⟩ :
        IsPullback (𝟙 c.overObj)
          (Compactification.Triangle.overQ (triangleOfCompactifications c c' d hd)) d.overI
          (AlgebraicGeometry.Compactification.overCompObjIso c c' d).hom)
  have h5 : IsIso ((𝔽).baseChange (SepFinType.homMk c.overG)
      (SepFinType.homMk (Compactification.Triangle.overQ (triangleOfCompactifications c c' d hd)))
      (SepFinType.homMk c'.overI)
      (SepFinType.homMk (Compactification.Triangle.overP (triangleOfCompactifications c c' d hd)) ≫
        𝟙 _)
      (triangleShriekTriangleHomCompShriekTriangle c c' d hd).big_w) :=
    P.isIso_baseChange_exchangeFormalism
      (by simpa using
        Compactification.Triangle.isPullback_over (triangleOfCompactifications c c' d hd))
  have nat := (𝔽).compIso_naturality (triangleShriekTriangleHomCompShriekTriangle c c' d hd)
  rw [ExchangeFormalism.refinementComparison_id, ExchangeFormalism.refinementComparison_id] at nat
  have hid : ∀ {A B C : Type _} [Category A] [Category B] [Category C] (F₁ : A ⥤ B) (F₂ : B ⥤ C),
      NatTrans.hcomp (𝟙 F₁) (𝟙 F₂) = 𝟙 (F₁ ⋙ F₂) := fun _ _ ↦ by ext; simp
  rw [hid, Category.id_comp] at nat
  have sqe : IsPullback (𝟙 X) (c.overComp c' d).overI (c.overI ≫ d.overI)
      (AlgebraicGeometry.Compactification.overCompObjIso c c' d).hom :=
    IsPullback.of_horiz_isIso ⟨by simp⟩
  have : IsProper (AlgebraicGeometry.Compactification.overCompObjIso c c' d).hom.left := by
    simp only [AlgebraicGeometry.Compactification.overCompObjIso, Over.isoMk_hom_left,
      Iso.refl_hom]
    infer_instance
  have := hP sqe
  have hρ := P.lowerShriekRefinementIso_hom_eq sqe
      (AlgebraicGeometry.Compactification.overCompObjIso_hom_overG c c' d)
  have key : (𝔽).compIso (triangleShriekTriangle (triangleOfCompactifications c c' d hd)) =
      (𝔽).compIso (compShriekTriangle c c' d hd) ≪≫
        P.lowerShriekRefinementIso sqe
          (AlgebraicGeometry.Compactification.overCompObjIso_hom_overG c c' d) := by
    ext1
    rw [Iso.trans_hom, hρ]
    exact nat.symm
  unfold lowerShriekCompOfCompactifications
  dsimp only
  rw [P.compShriekTriangle_compIso_symm, key]
  simp

end OfData

end BoundedConstructiblePushforwardData

end AlgebraicGeometry.ProEtale.CondensedRing
