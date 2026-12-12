/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.SpTowerClasses.Class.TowerClassFiniteDiagonal
public import WeilConjectures.AlgebraicGeometry.SpTowerClasses.TowerForgetEvaluation
public import WeilConjectures.AlgebraicGeometry.SpTowerClasses.Class.TowerClassSupportedIntegralUnit
public import WeilConjectures.SixFunctors.Regular.RegularQuotientDirectImageScalar
public import WeilConjectures.AlgebraicGeometry.SpTowerClasses.TowerRestrictedScalarAdjunction
public import WeilConjectures.AlgebraicGeometry.SpTowerClasses.Class.TowerClassCoefficientBasis
public import WeilConjectures.AlgebraicGeometry.SpTowerClasses.Class.TowerClassDiagonalSource
public import WeilConjectures.AlgebraicGeometry.SpTowerClasses.DiagonalIntegralUnitEpi

/-!
# The supported quotient map of the diagonal on towers

Let `Δ : P ⟶ W` be the diagonal of the projective line and let `Δ_* O_E` be the direct image of the
coefficient unit of `P` on systems of `O_E/ℓ^{•+1}`-modules. The supported quotient maps
`Δ_* ℤ ⟶ Δ_* (O_E/ℓ^{n+1})` assemble to a map of towers of abelian sheaves
`θ : Δ_* ℤ ⟶ Δ_* O_E` whose restriction along the supported integral unit `ℤ ⟶ Δ_* ℤ` is the
unit of the diagonal geometry.

## Main definitions

* `AlgebraicGeometry.ProEtale.SpTowerClasses.diagonalSourceTower`: the map of towers `θ`.

## Main statements

* `AlgebraicGeometry.ProEtale.SpTowerClasses.supportedIntegralUnit_comp_diagonalSourceTower`:
  its restriction along the supported integral unit.
-/

@[expose] public noncomputable section
set_option autoImplicit false

attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall

universe u

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme WeilConjectures

namespace AlgebraicGeometry.ProEtale.SpTowerClasses

variable {l : ℕ} [Fact l.Prime] {E : Type u} [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]
  {b : SpTowerShriek.Base l E} {S : Scheme.{u}}

/-- The tower of abelian sheaves underlying `Δ_* O_E`. -/
abbrev diagonalPushForget (c : Chern l E (diagonalSurface S))
    (g : SpTowerShriek.Geometry l E b (diagonalImmersion S)) :
    Ab (diagonalSurface S) :=
  c.reduction.forget.F.obj ((SemilinearSections.res.{u + 1, u, u + 1}
    (coefficientSystemMap l E (diagonalSurface S))).obj
      (g.push.obj (coefficient (ProjectiveLine S) (Arings l E (ProjectiveLine S)))))

section LevelIso

attribute [local irreducible] SemilinearSections.systemRing
  SemilinearSections.ringPresheaf SemilinearSections.rings
  SemilinearSections.transition SemilinearSections.coefficientMap
  Scheme.proEtaleRingModulePullback Scheme.proEtaleRingModuleAdjunction
  Scheme.proEtaleConstantRingComparison Scheme.proEtaleRingDirectImageMap
  Padic Padic.coefficientExtensionIntegers
attribute [local implicit_reducible] SheafOfModules.toSheaf SheafOfModules.forget
  PresheafOfModules.toPresheaf
  SheafOfModules.restrictScalars PresheafOfModules.restrictScalars
  PresheafOfModules.restrictScalarsObj PresheafOfModules.presheaf ModuleCat.restrictScalars
attribute [local implicit_reducible] Scheme.ProEt spCoefficientCommRings SpTowerShriek.tau
  SemilinearSections.evaluation CategoryTheory.Functor.ofOpSequence
  CategoryTheory.Functor.ofSequence
  SheafOfModules.pushforward PresheafOfModules.pushforward PresheafOfModules.pushforward₀

/-- The level `n` of the tower `Δ_* O_E` is the level `n` evaluation of `Δ_* O_E`. -/
def diagonalPushLevelForgetIso (c : Chern l E (diagonalSurface S))
    (g : SpTowerShriek.Geometry l E b (diagonalImmersion S)) (n : ℕ) :
    (diagonalPushForget c g).obj (op n) ≅
      (levelAb l E (diagonalSurface S) n).obj ((SpTowerShriek.ev l E (diagonalSurface S) n).obj
        (g.push.obj (coefficient (ProjectiveLine S) (Arings l E (ProjectiveLine S))))) :=
  forgetEvaluationIso (diagonalSurface S) (Rrings l (diagonalSurface S)) c.reduction.forget _ n ≪≫
    restrictionEvaluationAb l E (diagonalSurface S) _ n

/-- The level `n` evaluation of `Δ_* O_E` is the direct image of `O_E/ℓ^{n+1}`. -/
def diagonalPushLevelEvalIso (g : SpTowerShriek.Geometry l E b (diagonalImmersion S)) (n : ℕ) :
    (levelAb l E (diagonalSurface S) n).obj ((SpTowerShriek.ev l E (diagonalSurface S) n).obj
        (g.push.obj (coefficient (ProjectiveLine S) (Arings l E (ProjectiveLine S))))) ≅
      (lowerStar AddCommGrpCat.{u + 1} (diagonalImmersion S)).obj
        ((levelAb l E (ProjectiveLine S) n).obj ((SpTowerShriek.ev l E (ProjectiveLine S) n).obj
          (coefficient (ProjectiveLine S) (Arings l E (ProjectiveLine S))))) :=
  (levelAb l E (diagonalSurface S) n).mapIso ((g.ordinaryPushEvaluation n).app
      (coefficient (ProjectiveLine S) (Arings l E (ProjectiveLine S)))) ≪≫
    (show (levelAb l E (diagonalSurface S) n).obj
        ((proEtaleConstantRingPushforward (SpTowerShriek.R l E n) (diagonalImmersion S)).obj
          ((SpTowerShriek.ev l E (ProjectiveLine S) n).obj
            (coefficient (ProjectiveLine S) (Arings l E (ProjectiveLine S))))) ≅
      (lowerStar AddCommGrpCat.{u + 1} (diagonalImmersion S)).obj
        ((levelAb l E (ProjectiveLine S) n).obj ((SpTowerShriek.ev l E (ProjectiveLine S) n).obj
          (coefficient (ProjectiveLine S) (Arings l E (ProjectiveLine S))))) from Iso.refl _)

/-- The level `n` of the tower `Δ_* O_E` is the direct image of `O_E/ℓ^{n+1}`. -/
def diagonalPushLevelIso (c : Chern l E (diagonalSurface S))
    (g : SpTowerShriek.Geometry l E b (diagonalImmersion S)) (n : ℕ) :
    (diagonalPushForget c g).obj (op n) ≅
      (lowerStar AddCommGrpCat.{u + 1} (diagonalImmersion S)).obj
        ((levelAb l E (ProjectiveLine S) n).obj ((SpTowerShriek.ev l E (ProjectiveLine S) n).obj
          (coefficient (ProjectiveLine S) (Arings l E (ProjectiveLine S))))) :=
  diagonalPushLevelForgetIso c g n ≪≫ diagonalPushLevelEvalIso g n

/-- Transport along an equality of abelian groups does not change elements up to `HEq`. -/
theorem eqToHom_apply_heq {A B : AddCommGrpCat.{u + 1}} (e : A = B) (x : A) :
    HEq ((eqToHom e) x) x := by
  subst e
  rfl

/-- The identification of level `n` of `Δ_* O_E` with the direct image of `O_E/ℓ^{n+1}` does not
change sections up to `HEq`. -/
theorem diagonalPushLevelIso_hom_heq (c : Chern l E (diagonalSurface S))
    (g : SpTowerShriek.Geometry l E b (diagonalImmersion S)) (n : ℕ)
    (U : (diagonalSurface S).ProEtᵒᵖ) (x : ((diagonalPushForget c g).obj (op n)).obj.obj U) :
    HEq ((diagonalPushLevelIso c g n).hom.hom.app U x) x := by
  change HEq (((g.ordinaryPushEvaluation n).hom.app
      (coefficient (ProjectiveLine S) (Arings l E (ProjectiveLine S)))).val.app U
    ((eqToHom (c.reduction.forget.sections _ n U)) x)) x
  exact (pushEvaluationSections l E g n _ U _).trans (eqToHom_apply_heq _ x)

/-- Composing with the identification of level `n` of `Δ_* O_E` with the direct image of
`O_E/ℓ^{n+1}` does not change sections up to `HEq`. -/
theorem toSheafify_comp_diagonalPushLevelIso_hom_heq (c : Chern l E (diagonalSurface S))
    (g : SpTowerShriek.Geometry l E b (diagonalImmersion S)) (n : ℕ)
    {X : (diagonalSurface S).ProEtᵒᵖ ⥤ AddCommGrpCat.{u + 1}}
    (t : X ⟶ (presheafToSheaf (Scheme.ProEt.topology (diagonalSurface S)) _).obj X |>.obj)
    (φ : (presheafToSheaf (Scheme.ProEt.topology (diagonalSurface S)) _).obj X ⟶
      (diagonalPushForget c g).obj (op n))
    (U : (diagonalSurface S).ProEtᵒᵖ) (k : X.obj U) :
    HEq ((t ≫ (φ ≫ (diagonalPushLevelIso c g n).hom).hom).app U k) ((t ≫ φ.hom).app U k) :=
  diagonalPushLevelIso_hom_heq c g n U _

/-- The identification of level `n` of the tower `Δ_* O_E` with the level `n` evaluation does not
change sections up to `HEq`. -/
theorem diagonalPushLevelForgetIso_hom_heq (c : Chern l E (diagonalSurface S))
    (g : SpTowerShriek.Geometry l E b (diagonalImmersion S)) (n : ℕ)
    (U : (diagonalSurface S).ProEtᵒᵖ) (x : ((diagonalPushForget c g).obj (op n)).obj.obj U) :
    HEq ((diagonalPushLevelForgetIso c g n).hom.hom.app U x) x := by
  change HEq ((eqToHom (c.reduction.forget.sections _ n U)) x) x
  exact eqToHom_apply_heq _ x

/-- Composing with the action of a constant `β` on level `n` of `Δ_* O_E` acts on sections by
`β • -`, up to `HEq`. -/
theorem toSheafify_comp_coefficientSmul_heq (c : Chern l E (diagonalSurface S))
    (g : SpTowerShriek.Geometry l E b (diagonalImmersion S)) (n : ℕ)
    (β : ULift.{u + 1} (SpTowerShriek.R l E n))
    {X : (diagonalSurface S).ProEtᵒᵖ ⥤ AddCommGrpCat.{u + 1}}
    (t : X ⟶ (presheafToSheaf (Scheme.ProEt.topology (diagonalSurface S)) _).obj X |>.obj)
    (φ : (presheafToSheaf (Scheme.ProEt.topology (diagonalSurface S)) _).obj X ⟶
      (diagonalPushForget c g).obj (op n))
    (U : (diagonalSurface S).ProEtᵒᵖ) (k : X.obj U) :
    HEq ((t ≫ (φ ≫ (diagonalPushLevelForgetIso c g n).hom ≫
        coefficientSmul l E (diagonalSurface S) n ((SpTowerShriek.ev l E (diagonalSurface S) n).obj
          (g.push.obj (coefficient (ProjectiveLine S) (Arings l E (ProjectiveLine S))))) β ≫
        (diagonalPushLevelEvalIso g n).hom).hom).app U k)
      (levelConstant l E (diagonalSurface S) n U β •
        (show ((SpTowerShriek.ev l E (diagonalSurface S) n).obj (g.push.obj
          (coefficient (ProjectiveLine S) (Arings l E (ProjectiveLine S))))).val.obj U from
          (diagonalPushLevelForgetIso c g n).hom.hom.app U ((t ≫ φ.hom).app U k))) :=
  pushEvaluationSections l E g n _ U _

/-- If a section of level `n` of `Δ_* O_E` comes from `x` along `v`, then the action of a constant
`β` on it is the push-evaluation of the image of `β • x` along `v`, up to `HEq`. -/
theorem toSheafify_comp_coefficientSmul_heq_map (c : Chern l E (diagonalSurface S))
    (g : SpTowerShriek.Geometry l E b (diagonalImmersion S)) (n : ℕ)
    (β : ULift.{u + 1} (SpTowerShriek.R l E n))
    {X : (diagonalSurface S).ProEtᵒᵖ ⥤ AddCommGrpCat.{u + 1}}
    (t : X ⟶ (presheafToSheaf (Scheme.ProEt.topology (diagonalSurface S)) _).obj X |>.obj)
    (φ : (presheafToSheaf (Scheme.ProEt.topology (diagonalSurface S)) _).obj X ⟶
      (diagonalPushForget c g).obj (op n))
    (U : (diagonalSurface S).ProEtᵒᵖ) (k : X.obj U)
    {N : Systems (diagonalSurface S) (Arings l E (diagonalSurface S))}
    (v : N ⟶ g.push.obj (coefficient (ProjectiveLine S) (Arings l E (ProjectiveLine S))))
    (x : ((SpTowerShriek.ev l E (diagonalSurface S) n).obj N).val.obj U)
    (hx : HEq ((diagonalPushLevelForgetIso c g n).hom.hom.app U ((t ≫ φ.hom).app U k))
      (((SpTowerShriek.ev l E (diagonalSurface S) n).map v).val.app U x)) :
    HEq ((t ≫ (φ ≫ (diagonalPushLevelForgetIso c g n).hom ≫
        coefficientSmul l E (diagonalSurface S) n ((SpTowerShriek.ev l E (diagonalSurface S) n).obj
          (g.push.obj (coefficient (ProjectiveLine S) (Arings l E (ProjectiveLine S))))) β ≫
        (diagonalPushLevelEvalIso g n).hom).hom).app U k)
      (((g.ordinaryPushEvaluation n).hom.app
        (coefficient (ProjectiveLine S) (Arings l E (ProjectiveLine S)))).val.app U
        (((SpTowerShriek.ev l E (diagonalSurface S) n).map v).val.app U
          (levelConstant l E (diagonalSurface S) n U β • x))) := by
  refine (toSheafify_comp_coefficientSmul_heq c g n β t φ U k).trans ?_
  refine HEq.trans ?_ (pushEvaluationSections l E g n _ U _).symm
  rw [eq_of_heq hx]
  exact heq_of_eq ((((SpTowerShriek.ev l E (diagonalSurface S) n).map v).val.app U).hom.map_smul
    _ _).symm

/-- The level `n` evaluation of a map of systems acts on sections as the map at level `n`. -/
theorem ev_map_val_app {T : Scheme.{u}} {M N : Systems T (Arings l E T)} (φ : M ⟶ N) (n : ℕ)
    (U : T.ProEtᵒᵖ) (x : M.val.obj (op (n, U.unop))) :
    ((SpTowerShriek.ev l E T n).map φ).val.app U x = φ.val.app (op (n, U.unop)) x :=
  rfl

/-- Composing with the restriction of scalars of a map `φ` acts on sections by applying `φ`. -/
theorem comp_res_map_val_app {T : Scheme.{u}} {M : Systems T (Rrings l T)}
    {N N' : Systems T (Arings l E T)}
    (a : M ⟶ (SemilinearSections.res.{u + 1, u, u + 1} (coefficientSystemMap l E T)).obj N)
    (φ : N ⟶ N') (X : (ℕ × T.ProEt)ᵒᵖ) (x : M.val.obj X) :
    (a ≫ (SemilinearSections.res.{u + 1, u, u + 1} (coefficientSystemMap l E T)).map φ).val.app
      X x = φ.val.app X (show N.val.obj X from a.val.app X x) :=
  rfl

/-- Applying the level `n` evaluation of `φ` after `a` agrees, up to `HEq`, with the composite of
`a` and the restriction of scalars of `φ`. -/
theorem ev_map_val_app_comp_res {T : Scheme.{u}} {M : Systems T (Rrings l T)}
    {N N' : Systems T (Arings l E T)}
    (a : M ⟶ (SemilinearSections.res.{u + 1, u, u + 1} (coefficientSystemMap l E T)).obj N)
    (φ : N ⟶ N') (n : ℕ) (U : T.ProEtᵒᵖ) (x : M.val.obj (op (n, U.unop))) :
    HEq (((SpTowerShriek.ev l E T n).map φ).val.app U
        (show N.val.obj (op (n, U.unop)) from a.val.app (op (n, U.unop)) x))
      ((a ≫ (SemilinearSections.res.{u + 1, u, u + 1} (coefficientSystemMap l E T)).map φ).val.app
        (op (n, U.unop)) x) :=
  HEq.rfl

end LevelIso

attribute [local implicit_reducible] SheafOfModules.toSheaf SheafOfModules.forget
  PresheafOfModules.toPresheaf
  SheafOfModules.restrictScalars PresheafOfModules.restrictScalars
  PresheafOfModules.restrictScalarsObj PresheafOfModules.presheaf ModuleCat.restrictScalars
attribute [local implicit_reducible] Scheme.ProEt spCoefficientCommRings SpTowerShriek.tau
  SemilinearSections.evaluation CategoryTheory.Functor.ofOpSequence
  CategoryTheory.Functor.ofSequence
  SheafOfModules.pushforward PresheafOfModules.pushforward PresheafOfModules.pushforward₀

/-- The supported quotient `Δ_* ℤ ⟶ Δ_* (O_E/ℓ^{n+1})` at level `n` of the tower `Δ_* O_E`. -/
def diagonalSourceLevel (c : Chern l E (diagonalSurface S))
    (g : SpTowerShriek.Geometry l E b (diagonalImmersion S)) (n : ℕ) :
    diagonalIntegralSource S ⟶ (diagonalPushForget c g).obj (op n) :=
  (lowerStar AddCommGrpCat.{u + 1} (diagonalImmersion S)).map
      (finiteQuotient l E (ProjectiveLine S) n) ≫ (diagonalPushLevelIso c g n).inv

/-- The map from the integers to `Δ_* O_E` given by the unit of the diagonal geometry. -/
abbrev diagonalUnitTower (c : Chern l E (diagonalSurface S))
    {g : SpTowerShriek.Geometry l E b (diagonalImmersion S)}
    (p : CoefficientPullback l E b (diagonalImmersion S) g) :
    integers (diagonalSurface S) ⟶ diagonalPushForget c g :=
  integerGenerator (diagonalSurface S) (Rrings l (diagonalSurface S)) c.reduction.forget ≫
    c.reduction.forget.F.map (scalarGenerator l E (diagonalSurface S) ≫
      (SemilinearSections.res.{u + 1, u, u + 1}
        (coefficientSystemMap l E (diagonalSurface S))).map
          (g.ordinaryAdjunction.homEquiv _ _ p.iso.hom))

/-- The direct image comparison `ℤ ⟶ Δ_* ℤ` followed by the supported quotient map at level `n` is
level `n` of the map `ℤ ⟶ Δ_* O_E` given by the unit of the diagonal geometry. -/
theorem directImageMap_comp_diagonalSourceLevel (c : Chern l E (diagonalSurface S))
    {g : SpTowerShriek.Geometry l E b (diagonalImmersion S)}
    (p : CoefficientPullback l E b (diagonalImmersion S) g) (n : ℕ) :
    Scheme.proEtaleConstantDirectImageMap (diagonalImmersion S) AddCommGrpCat.{u + 1}
        (AddCommGrpCat.of (ULift.{u + 1} ℤ)) ≫ diagonalSourceLevel c g n =
      (diagonalUnitTower c p).app (op n) := by
  let W := diagonalSurface S
  let P := ProjectiveLine S
  let J := Scheme.ProEt.topology W
  let F := c.reduction.forget
  let u := g.ordinaryAdjunction.homEquiv _ _ p.iso.hom
  let f := scalarGenerator l E (diagonalSurface S) ≫ (SemilinearSections.res.{u + 1, u, u + 1}
    (coefficientSystemMap l E (diagonalSurface S))).map u
  rw [diagonalSourceLevel, ← Category.assoc, Iso.comp_inv_eq]
  apply Sheaf.hom_ext
  refine sheafify_hom_ext J _ _ ?_ ?_
  · exact ObjectProperty.FullSubcategory.property _
  ext U k
  apply eq_of_heq
  have hσ := ConcreteCategory.congr_hom (toSheafify_comp_proEtaleConstantDirectImageMap_app
    (diagonalImmersion S) AddCommGrpCat.{u + 1} (AddCommGrpCat.of (ULift.{u + 1} ℤ)) U) k
  have hL : HEq ((finiteQuotient l E P n).hom.app (chart (diagonalImmersion S) U)
      ((toSheafify (Scheme.ProEt.topology P) ((Functor.const P.ProEtᵒᵖ).obj
        (AddCommGrpCat.of (ULift.{u + 1} ℤ)))).app (chart (diagonalImmersion S) U) k))
      (k.down : (SpTowerShriek.B l E P n).obj.obj (chart (diagonalImmersion S) U)) :=
    (finiteQuotient_existsUnique l E P n).exists.choose_spec _ k
  let y' := ((integerGenerator W (Rrings l W) F).app (op n)).hom.app U
    ((toSheafify J ((Functor.const W.ProEtᵒᵖ).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ)))).app U k)
  have hy : HEq y' (k.down : ((Rrings l W).obj (op n)).obj.obj U) :=
    (integerGenerator_existsUnique W (Rrings l W) F).exists.choose_spec n U k
  have ht := ConcreteCategory.congr_hom (transport_addHom (F.sections _ n U) (F.sections _ n U)
    (((F.F.map f).app (op n)).hom.app U)
    (AddCommGrpCat.ofHom (f.val.app (op (n, U.unop))).hom.toAddMonoidHom)
    (F.morphisms f n U)) y'
  let kR : (coefficient W (Rrings l W)).val.obj (op (n, U.unop)) :=
    (k.down : ((Rrings l W).obj (op n)).obj.obj U)
  have hy' : (eqToHom (F.sections _ n U)) y' = kR :=
    eq_of_heq ((eqToHom_apply_heq _ y').trans hy)
  have hsG : HEq ((scalarGenerator l E W).val.app (op (n, U.unop)) kR)
      (k.down : (SpTowerShriek.B l E W n).obj.obj U) := by
    refine ((scalarGenerator_existsUnique l E W).exists.choose_spec _ _).trans ?_
    rw [map_intCast]
  have hu := p.normalization n U (k.down : (SpTowerShriek.B l E W n).obj.obj U) _ hsG.symm
  have hd : (Scheme.proEtaleConstantDirectImageMap.{u, u + 2} (diagonalImmersion S)
      CommRingCat.{u + 1} (CommRingCat.of.{u + 1} (ULift.{u + 1} (SpTowerShriek.R l E n)))).hom.app
        U (k.down : (SpTowerShriek.B l E W n).obj.obj U) =
      (k.down : (SpTowerShriek.B l E P n).obj.obj (chart (diagonalImmersion S) U)) :=
    map_intCast _ _
  rw [hd] at hu
  refine HEq.trans (b := (k.down : (SpTowerShriek.B l E P n).obj.obj
    (chart (diagonalImmersion S) U))) ?_ ?_
  · change HEq ((finiteQuotient l E P n).hom.app (chart (diagonalImmersion S) U)
      ((Scheme.proEtaleConstantDirectImageMap (diagonalImmersion S) AddCommGrpCat.{u + 1}
        (AddCommGrpCat.of (ULift.{u + 1} ℤ))).hom.app U
          ((toSheafify J ((Functor.const W.ProEtᵒᵖ).obj
            (AddCommGrpCat.of (ULift.{u + 1} ℤ)))).app U k))) _
    have hσ' : (Scheme.proEtaleConstantDirectImageMap (diagonalImmersion S)
        AddCommGrpCat.{u + 1} (AddCommGrpCat.of (ULift.{u + 1} ℤ))).hom.app U
          ((toSheafify J ((Functor.const W.ProEtᵒᵖ).obj
            (AddCommGrpCat.of (ULift.{u + 1} ℤ)))).app U k) =
        (toSheafify (Scheme.ProEt.topology P) ((Functor.const P.ProEtᵒᵖ).obj
          (AddCommGrpCat.of (ULift.{u + 1} ℤ)))).app (chart (diagonalImmersion S) U) k := hσ
    rw [hσ']
    exact hL
  · refine hu.symm.trans ((pushEvaluationSections l E g n _ U _).trans ?_)
    have h₁ : f.val.app (op (n, U.unop)) kR =
        (eqToHom (F.sections _ n U)) (((F.F.map f).app (op n)).hom.app U y') := by
      rw [← hy']
      exact ht.symm
    have h₂ := ev_map_val_app_comp_res (scalarGenerator l E W) u n U kR
    have h₅ := h₂.trans (heq_of_eq h₁)
    have h₆ := h₅.trans (eqToHom_apply_heq _ _)
    refine h₆.trans ?_
    refine HEq.trans ?_ (toSheafify_comp_diagonalPushLevelIso_hom_heq c g n _ _ U k).symm
    exact heq_of_eq rfl

/-- Level `n` of the map `ℤ ⟶ Δ_* O_E` sends the integer `k` to the image under the adjoint of the
coefficient pullback of the scalar generator at `k`, up to `HEq`. -/
theorem forgetIso_diagonalUnitTower_heq (c : Chern l E (diagonalSurface S))
    {g : SpTowerShriek.Geometry l E b (diagonalImmersion S)}
    (p : CoefficientPullback l E b (diagonalImmersion S) g) (n : ℕ)
    (U : (diagonalSurface S).ProEtᵒᵖ) (k : ULift.{u + 1} ℤ) :
    HEq ((diagonalPushLevelForgetIso c g n).hom.hom.app U
      ((toSheafify (Scheme.ProEt.topology (diagonalSurface S))
        ((Functor.const (diagonalSurface S).ProEtᵒᵖ).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ))) ≫
          ((diagonalUnitTower c p).app (op n)).hom).app U k))
      (((SpTowerShriek.ev l E (diagonalSurface S) n).map
        (g.ordinaryAdjunction.homEquiv _ _ p.iso.hom)).val.app U
          ((scalarGenerator l E (diagonalSurface S)).val.app (op (n, U.unop))
            (k.down : ((Rrings l (diagonalSurface S)).obj (op n)).obj.obj U))) := by
  let W := diagonalSurface S
  let J := Scheme.ProEt.topology W
  let F := c.reduction.forget
  let u := g.ordinaryAdjunction.homEquiv _ _ p.iso.hom
  let f := scalarGenerator l E (diagonalSurface S) ≫ (SemilinearSections.res.{u + 1, u, u + 1}
    (coefficientSystemMap l E (diagonalSurface S))).map u
  let y' := ((integerGenerator W (Rrings l W) F).app (op n)).hom.app U
    ((toSheafify J ((Functor.const W.ProEtᵒᵖ).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ)))).app U k)
  have hy : HEq y' (k.down : ((Rrings l W).obj (op n)).obj.obj U) :=
    (integerGenerator_existsUnique W (Rrings l W) F).exists.choose_spec n U k
  have ht := ConcreteCategory.congr_hom (transport_addHom (F.sections _ n U) (F.sections _ n U)
    (((F.F.map f).app (op n)).hom.app U)
    (AddCommGrpCat.ofHom (f.val.app (op (n, U.unop))).hom.toAddMonoidHom)
    (F.morphisms f n U)) y'
  let kR : (coefficient W (Rrings l W)).val.obj (op (n, U.unop)) :=
    (k.down : ((Rrings l W).obj (op n)).obj.obj U)
  have hy' : (eqToHom (F.sections _ n U)) y' = kR :=
    eq_of_heq ((eqToHom_apply_heq _ y').trans hy)
  have h₁ : f.val.app (op (n, U.unop)) kR =
      (eqToHom (F.sections _ n U)) (((F.F.map f).app (op n)).hom.app U y') := by
    rw [← hy']
    exact ht.symm
  have h₅ := (ev_map_val_app_comp_res (scalarGenerator l E W) u n U kR).trans (heq_of_eq h₁)
  refine (diagonalPushLevelForgetIso_hom_heq c g n U _).trans ?_
  refine HEq.trans ?_ (h₅.trans (eqToHom_apply_heq _ _)).symm
  exact heq_of_eq rfl

/-- The map of towers `Δ_* ℤ ⟶ Δ_* O_E` given levelwise by the supported quotient maps. -/
def diagonalSourceTower (c : Chern l E (diagonalSurface S))
    {g : SpTowerShriek.Geometry l E b (diagonalImmersion S)}
    (p : CoefficientPullback l E b (diagonalImmersion S) g) :
    (constant (diagonalSurface S)).obj (diagonalIntegralSource S) ⟶ diagonalPushForget c g :=
  NatTrans.ofOpSequence (fun n ↦ diagonalSourceLevel c g n) (fun n ↦ by
    have := closedIntegralUnit_epi (diagonalImmersion S)
    rw [← cancel_epi (Scheme.proEtaleConstantDirectImageMap (diagonalImmersion S)
      AddCommGrpCat.{u + 1} (AddCommGrpCat.of (ULift.{u + 1} ℤ))),
      reassoc_of% directImageMap_comp_diagonalSourceLevel c p (n + 1),
      ← (diagonalUnitTower c p).naturality, ← directImageMap_comp_diagonalSourceLevel c p n]
    rfl)

/-- The restriction of `θ : Δ_* ℤ ⟶ Δ_* O_E` along the supported integral unit `ℤ ⟶ Δ_* ℤ` is
the unit of the diagonal geometry. -/
theorem supportedIntegralUnit_comp_diagonalSourceTower (c : Chern l E (diagonalSurface S))
    {g : SpTowerShriek.Geometry l E b (diagonalImmersion S)}
    (p : CoefficientPullback l E b (diagonalImmersion S) g) :
    (constant (diagonalSurface S)).map (supportedIntegralUnit S) ≫ diagonalSourceTower c p =
      diagonalUnitTower c p := by
  apply NatTrans.ext
  funext n
  rw [NatTrans.comp_app, supportedIntegralUnit_eq]
  exact directImageMap_comp_diagonalSourceLevel c p n.unop

/-- The ordinary source map attached to `θ` is normalized on the units. -/
theorem diagonalSourceMap_diagonalSourceTower (c : Chern l E (diagonalSurface S))
    {g : SpTowerShriek.Geometry l E b (diagonalImmersion S)}
    (p : CoefficientPullback l E b (diagonalImmersion S) g) :
    c.scalar.model.E.map (c.reduction.ordinary.map
        ((constant (diagonalSurface S)).map (supportedIntegralUnit S))) ≫
        diagonalSourceMap c g (diagonalSourceTower c p) =
      c.scalar.model.E.map (integerCounit l E c) ≫ scalarCounit l E c ≫
        g.ordinaryAdjunction.homEquiv _ _ p.iso.hom := by
  rw [diagonalSourceMap, ← Adjunction.homEquiv_naturality_left_symm,
    ← Adjunction.homEquiv_naturality_left_symm, supportedIntegralUnit_comp_diagonalSourceTower,
    diagonalUnitTower, Adjunction.homEquiv_naturality_right_symm, integerCounit, scalarCounit,
    Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_naturality_right_symm]

end AlgebraicGeometry.ProEtale.SpTowerClasses
