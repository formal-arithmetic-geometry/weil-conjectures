/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module
public import WeilConjectures.SmoothPurity.Exceptional.ExceptionalProEtaleRealization
public import WeilConjectures.AlgebraicGeometry.Exceptional.ExceptionalSystemInterfaces
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.UpperLowerStar.Defs
public import WeilConjectures.CategoryTheory.InverseMateEquivalence
import Mathlib.CategoryTheory.Sites.CartesianMonoidal

/-!
# Realization of pro-étale base change on strict levels

For a morphism `g : A ⟶ B` and the canonical pro-étale ordinary image `P` of `g` on strict
coefficient systems, the level-`n` direct and inverse images of `P` are compared with the
direct image `g_*` and the pullback `g^*` of pro-étale sheaves of
`ULift (𝒪_E/ϖⁿ⁺¹)`-modules through the finite pro-étale realization.

## Main definitions

* `integralExceptionalProRight`: the realization `P.right n ⋙ ρ_B ≅ ρ_A ⋙ g_*`, fixed on every
  section by the underlying set-sheaf comparison of `P`.
* `integralExceptionalProInverse`: the realization `ρ_B ⋙ g^* ≅ (P.lift n).modules ⋙ ρ_A`, the
  mate of `integralExceptionalProRight`.

## Implementation details

The proofs follow those of the étale/pro-étale site realization
`integralExceptionalSiteRight`: the underlying sections of `P.right n` are those of the
direct image, and additivity and linearity are read off from the algebraic inverse image.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry SheafOfModules
namespace WeilConjectures
private theorem constantSection_apply
    {C : Type*} [Category* C] (J : GrothendieckTopology C)
    [HasWeakSheafify J (Type (u + 1))] [HasWeakSheafify J CommRingCat.{u + 1}]
    [J.HasSheafCompose (CategoryTheory.forget CommRingCat.{u + 1})]
    (A : Type (u + 1)) [CommRing A] (a : A) (U : Cᵒᵖ)
    (z : ((constantSheaf J (Type (u + 1))).obj PUnit).obj.obj U) :
    ((((sheafificationAdjunction J (Type (u + 1))).homEquiv _
      ((sheafCompose J (CategoryTheory.forget CommRingCat.{u + 1})).obj
        ((constantSheaf J CommRingCat.{u + 1}).obj (CommRingCat.of A)))).symm
      ((Functor.const Cᵒᵖ).map (TypeCat.ofHom (fun (_ : PUnit.{u + 2}) ↦ a)) ≫
        Functor.whiskerRight (toSheafify J ((Functor.const Cᵒᵖ).obj (CommRingCat.of A)))
          (CategoryTheory.forget CommRingCat.{u + 1}))).hom.app U z) =
      (toSheafify J ((Functor.const Cᵒᵖ).obj (CommRingCat.of A))).app U a := by
  let T := (Functor.const Cᵒᵖ).obj (PUnit.{u + 2} : Type (u + 1))
  have hT : Presheaf.IsSheaf J T := Sheaf.tensorUnit_isSheaf J
  have : IsIso (toSheafify J T) := isIso_toSheafify J hT
  obtain ⟨t, rfl⟩ := (ConcreteCategory.bijective_of_isIso
    ((toSheafify J T).app U)).surjective z
  have h := ((sheafificationAdjunction J (Type (u + 1))).homEquiv _
      ((sheafCompose J (CategoryTheory.forget CommRingCat.{u + 1})).obj
        ((constantSheaf J CommRingCat.{u + 1}).obj (CommRingCat.of A)))).apply_symm_apply
    ((Functor.const Cᵒᵖ).map (TypeCat.ofHom (fun (_ : PUnit.{u + 2}) ↦ a)) ≫
      Functor.whiskerRight (toSheafify J ((Functor.const Cᵒᵖ).obj (CommRingCat.of A)))
        (CategoryTheory.forget CommRingCat.{u + 1}))
  exact congrArg (fun f ↦ f.app U t) h

private theorem constantRingScalar
    {C : Type*} [Category* C] (J : GrothendieckTopology C)
    [HasWeakSheafify J RingCat.{u + 1}] [HasWeakSheafify J CommRingCat.{u + 1}]
    [J.PreservesSheafification (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})]
    [J.HasSheafCompose (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})]
    (A : Type (u + 1)) [CommRing A] (U : Cᵒᵖ) (a : A) :
    (((constantCommuteCompose J (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).inv.app
      (CommRingCat.of A)).hom.app U)
      ((toSheafify J ((Functor.const Cᵒᵖ).obj (RingCat.of A))).app U a) =
    (toSheafify J ((Functor.const Cᵒᵖ).obj (CommRingCat.of A))).app U a := by
  have h := sheafComposeIso_hom_fac J (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})
    ((Functor.const Cᵒᵖ).obj (CommRingCat.of A))
  change ((sheafifyComposeIso J (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})
    ((Functor.const Cᵒᵖ).obj (CommRingCat.of A))).hom.app U)
      (((presheafToSheaf J RingCat.{u + 1}).map
        ((Functor.compConstIso Cᵒᵖ
          (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).hom.app
            (CommRingCat.of A))).hom.app U
              ((toSheafify J ((Functor.const Cᵒᵖ).obj (RingCat.of A))).app U a)) = _
  have hi : ((Functor.compConstIso Cᵒᵖ
      (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).hom.app
        (CommRingCat.of A)) = 𝟙 _ := rfl
  rw [hi, CategoryTheory.Functor.map_id]
  exact congrArg (fun f ↦ f.app U a) h

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] {A B : Scheme.{u}} (g : A ⟶ B)
  (P : ExceptionalProOrdinaryImage (integralExceptionalIntegers l E)
    (integralExceptionalUniformizer l E) g)

private theorem integralExceptionalProRight_underlying_apply (n : ℕ)
    (M : coefficientLevelModules (J := Scheme.ProEt.topology A)
      (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E) n)
    (T : Sheaf (Scheme.ProEt.topology B) (Type (u + 1)))
    (a : T ⟶ (coefficientUnderlying (J := Scheme.ProEt.topology B)
      (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E) n).obj
        ((P.right n).obj M)) (U : B.ProEtᵒᵖ) (z : T.obj.obj U) :
    ((P.rightUnderlying n).hom.app M).hom.app U (a.hom.app U z) =
    ((P.levelAdj n).counit.app M).val.app ((Scheme.proEtaleBaseChange g).op.obj U)
      (((P.lift n).moduleUnderlying.inv.app
        ((P.right n).obj M)).hom.app ((Scheme.proEtaleBaseChange g).op.obj U)
        (((Scheme.proEtaleSheafInverseImage g (Type (u + 1))).map a).hom.app
          ((Scheme.proEtaleBaseChange g).op.obj U)
          (((Scheme.proEtaleSheafAdjunction g (Type (u + 1))).unit.app T).hom.app U z))) := by
  let L := Scheme.proEtaleSheafInverseImage g (Type (u + 1))
  let adj := Scheme.proEtaleSheafAdjunction g (Type (u + 1))
  let Q := coefficientUnderlying (J := Scheme.ProEt.topology B)
    (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E) n
  let V := coefficientUnderlying (J := Scheme.ProEt.topology A)
    (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E) n
  let I := P.lift n
  let R := P.right n
  let β := P.rightUnderlying n
  have hβ (M) : β.hom.app M = adj.homEquiv _ _
      (I.moduleUnderlying.inv.app (R.obj M) ≫
        V.map ((P.levelAdj n).counit.app M)) := by
    have hc : (P.levelAdj n).homEquiv (R.obj M) M
        ((P.levelAdj n).counit.app M) = 𝟙 _ := by
      rw [← Adjunction.homEquiv_symm_id]
      exact ((P.levelAdj n).homEquiv (R.obj M) M).apply_symm_apply _
    have h := P.levelTranspose n (R.obj M) M
      ((P.levelAdj n).counit.app M)
    change (P.levelAdj n).homEquiv (R.obj M) M
      ((P.levelAdj n).counit.app M) = 𝟙 _ at hc
    change Q.map ((P.levelAdj n).homEquiv (R.obj M) M
      ((P.levelAdj n).counit.app M)) ≫ β.hom.app M = _ at h
    rw [hc, Q.map_id, Category.id_comp] at h
    exact h
  have hβ' := (hβ M).trans (adj.homEquiv_unit _ _ _)
  refine (congrArg (fun f ↦ f.hom.app U (a.hom.app U z)) hβ').trans ?_
  have h := congrArg (fun f ↦ f.hom.app U z) (adj.unit.naturality a)
  change (adj.unit.app (Q.obj (R.obj M))).hom.app U (a.hom.app U z) =
    (L.map a).hom.app ((Scheme.proEtaleBaseChange g).op.obj U)
      ((adj.unit.app T).hom.app U z) at h
  exact congrArg (fun x ↦
    ((P.levelAdj n).counit.app M).val.app ((Scheme.proEtaleBaseChange g).op.obj U)
      ((I.moduleUnderlying.inv.app (R.obj M)).hom.app
        ((Scheme.proEtaleBaseChange g).op.obj U) x)) h

private theorem integralExceptionalProRight_map_add (n : ℕ)
    (M : coefficientLevelModules (J := Scheme.ProEt.topology A)
      (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E) n)
    (U : B.ProEtᵒᵖ) (x y : ((P.right n).obj M).val.obj U) :
    ((P.rightUnderlying n).hom.app M).hom.app U (x + y) =
      (show M.val.obj ((Scheme.proEtaleBaseChange g).op.obj U) from
        ((P.rightUnderlying n).hom.app M).hom.app U x) +
      (show M.val.obj ((Scheme.proEtaleBaseChange g).op.obj U) from
        ((P.rightUnderlying n).hom.app M).hom.app U y) := by
  let adj := Scheme.proEtaleSheafAdjunction g (Type (u + 1))
  let Q := coefficientUnderlying (J := Scheme.ProEt.topology B)
    (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E) n
  let I := P.lift n
  let R := P.right n
  let β := P.rightUnderlying n
  have hunit := integralExceptionalProRight_underlying_apply l E g P n
  let X := Q.obj (R.obj M)
  let T := (CategoryTheory.MonoidalCategory.tensorObj X X)
  let a : T ⟶ X := CartesianMonoidalCategory.fst X X
  let b : T ⟶ X := CartesianMonoidalCategory.snd X X
  let t : T ⟶ X := ⟨{
    app := fun Y ↦ ↾fun z ↦
      (show (R.obj M).val.obj Y from z.1) +
        (show (R.obj M).val.obj Y from z.2)
    naturality := by
      intro Y Z f
      ext z
      exact ((R.obj M).val.map f).hom.map_add z.1 z.2 |>.symm }⟩
  have h := I.moduleAdd (R.obj M) T a b t (fun _ _ ↦ rfl)
    ((Scheme.proEtaleBaseChange g).op.obj U) ((adj.unit.app T).hom.app U (x, y))
  have ha := hunit M T a U (x, y)
  have hb := hunit M T b U (x, y)
  have ht := hunit M T t U (x, y)
  change (β.hom.app M).hom.app U (x + y) = _ at ht
  change (β.hom.app M).hom.app U x = _ at ha
  change (β.hom.app M).hom.app U y = _ at hb
  dsimp only [id] at h
  let ε := (((P.levelAdj n).counit.app M).val.app
    ((Scheme.proEtaleBaseChange g).op.obj U)).hom
  exact ht.trans ((congrArg ε h).trans
    ((ε.map_add _ _).trans (congrArg₂ (· + ·) ha.symm hb.symm)))

private theorem integralExceptionalProRight_map_smul (n : ℕ)
    (M : coefficientLevelModules (J := Scheme.ProEt.topology A)
      (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E) n)
    (U : B.ProEtᵒᵖ) (q : integralExceptionalQuotientRing l E n)
    (x : ((P.right n).obj M).val.obj U) :
    ((P.rightUnderlying n).hom.app M).hom.app U
      ((toSheafify (Scheme.ProEt.topology B) ((Functor.const B.ProEtᵒᵖ).obj
        (CommRingCat.of (integralExceptionalQuotientRing l E n)))).app U q • x) =
    (toSheafify (Scheme.ProEt.topology A) ((Functor.const A.ProEtᵒᵖ).obj
      (CommRingCat.of (integralExceptionalQuotientRing l E n)))).app
        ((Scheme.proEtaleBaseChange g).op.obj U) q •
      (show M.val.obj ((Scheme.proEtaleBaseChange g).op.obj U) from
        ((P.rightUnderlying n).hom.app M).hom.app U x) := by
  let L := Scheme.proEtaleSheafInverseImage g (Type (u + 1))
  let adj := Scheme.proEtaleSheafAdjunction g (Type (u + 1))
  let Q := coefficientUnderlying (J := Scheme.ProEt.topology B)
    (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E) n
  let I := P.lift n
  let R := P.right n
  let β := P.rightUnderlying n
  have hunit := integralExceptionalProRight_underlying_apply l E g P n
  let X := Q.obj (R.obj M)
  let S := (constantSheaf (Scheme.ProEt.topology B) (Type (u + 1))).obj PUnit
  let T := CategoryTheory.MonoidalCategory.tensorObj S X
  let a : T ⟶ _ := CartesianMonoidalCategory.fst S X ≫
    coefficientConstantSection (J := Scheme.ProEt.topology B)
      (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E) n q
  let b : T ⟶ X := CartesianMonoidalCategory.snd S X
  let t : T ⟶ X := ⟨{
    app := fun Y ↦ ↾fun z ↦
      (show (coefficientQuotientSheaf (J := Scheme.ProEt.topology B)
        (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E) n).obj.obj Y
          from a.hom.app Y z) • (show (R.obj M).val.obj Y from z.2)
    naturality := by
      intro Y Z f
      ext z
      have hn := congrArg (fun k ↦ k z) (a.hom.naturality f).symm
      change (coefficientQuotientSheaf (J := Scheme.ProEt.topology B)
        (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E) n).obj.map f
          (a.hom.app Y z) = a.hom.app Z (T.obj.map f z) at hn
      symm
      change (R.obj M).val.map f
        ((show (coefficientQuotientSheaf (J := Scheme.ProEt.topology B)
          (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E) n).obj.obj Y
            from a.hom.app Y z) • (show (R.obj M).val.obj Y from z.2)) =
        (show (coefficientQuotientSheaf (J := Scheme.ProEt.topology B)
          (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E) n).obj.obj Z
            from a.hom.app Z (T.obj.map f z)) •
          (show (R.obj M).val.obj Z from (R.obj M).val.map f z.2)
      exact ((R.obj M).val.map_smul f _ _).trans (congrArg (fun c : (coefficientQuotientSheaf
        (J := Scheme.ProEt.topology B) (integralExceptionalIntegers l E)
        (integralExceptionalUniformizer l E) n).obj.obj Z ↦
          c • (show (R.obj M).val.obj Z from (R.obj M).val.map f z.2)) hn) }⟩
  let z : T.obj.obj U :=
    ((toSheafify (Scheme.ProEt.topology B) ((Functor.const B.ProEtᵒᵖ).obj
      (PUnit.{u + 2} : Type (u + 1)))).app U PUnit.unit, x)
  have ha : a.hom.app U z =
      (toSheafify (Scheme.ProEt.topology B) ((Functor.const B.ProEtᵒᵖ).obj
        (CommRingCat.of (integralExceptionalQuotientRing l E n)))).app U q :=
    constantSection_apply (Scheme.ProEt.topology B) _ q U z.1
  have h := I.moduleSMul (R.obj M) T a b t (fun _ _ ↦ rfl)
    ((Scheme.proEtaleBaseChange g).op.obj U) ((adj.unit.app T).hom.app U z)
  have hc : L.map a ≫ I.ringUnderlying.hom =
      L.map (CartesianMonoidalCategory.fst S X) ≫ P.singleton.hom ≫
        coefficientConstantSection (J := Scheme.ProEt.topology A)
          (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E) n q := by
    dsimp only [a]
    rw [L.map_comp, Category.assoc, P.constants]
  have hc' := congrArg (fun f ↦ f.hom.app ((Scheme.proEtaleBaseChange g).op.obj U)
    ((adj.unit.app T).hom.app U z)) hc
  have ht := hunit M T t U z
  have hb := hunit M T b U z
  change (β.hom.app M).hom.app U
    ((show (coefficientQuotientSheaf (J := Scheme.ProEt.topology B)
      (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E) n).obj.obj U
        from a.hom.app U z) • x) = _ at ht
  change (β.hom.app M).hom.app U x = _ at hb
  have ht' := (congrArg (fun c : (coefficientQuotientSheaf
    (J := Scheme.ProEt.topology B) (integralExceptionalIntegers l E)
      (integralExceptionalUniformizer l E) n).obj.obj U ↦
        (β.hom.app M).hom.app U (c • x)) ha).symm.trans ht
  dsimp only [id] at h
  have hconst := constantSection_apply (Scheme.ProEt.topology A)
    (integralExceptionalQuotientRing l E n) q ((Scheme.proEtaleBaseChange g).op.obj U)
    ((P.singleton.hom).hom.app ((Scheme.proEtaleBaseChange g).op.obj U)
      ((L.map (CartesianMonoidalCategory.fst S X)).hom.app
        ((Scheme.proEtaleBaseChange g).op.obj U) ((adj.unit.app T).hom.app U z)))
  change (I.ringUnderlying.hom).hom.app ((Scheme.proEtaleBaseChange g).op.obj U)
    ((L.map a).hom.app ((Scheme.proEtaleBaseChange g).op.obj U)
      ((adj.unit.app T).hom.app U z)) = _ at hc'
  have hs := hc'.trans hconst
  let ε := (((P.levelAdj n).counit.app M).val.app
    ((Scheme.proEtaleBaseChange g).op.obj U)).hom
  exact ht'.trans ((congrArg ε h).trans
    ((ε.map_smul _ _).trans (congrArg₂ (· • ·) hs hb.symm)))

/-- The ordinary pro-étale direct-image realization `P.right n ⋙ ρ_B ≅ ρ_A ⋙ g_*` exists
and is unique subject to being the underlying set-sheaf comparison of `P` on every section. -/
theorem integralExceptionalProRight_existsUnique (n : ℕ) :
    ∃! e : P.right n ⋙ integralExceptionalProRealization l E B n ≅
      integralExceptionalProRealization l E A n ⋙
        ProEtale.lowerStar (ModuleCat.{u + 1}
          (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) g,
      ∀ (M : coefficientLevelModules (J := Scheme.ProEt.topology A)
        (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E) n)
        (U : B.ProEtᵒᵖ) (x : ((P.right n).obj M).val.obj U),
        (e.hom.app M).hom.app U x =
          ((P.rightUnderlying n).hom.app M).hom.app U x := by
  let := Scheme.purTwistForgetPreservesSheafification B
  let R := P.right n
  let β := P.rightUnderlying n
  have hadd := integralExceptionalProRight_map_add l E g P n
  have hsmul := integralExceptionalProRight_map_smul l E g P n
  let F := R ⋙ integralExceptionalProRealization l E B n
  let G := integralExceptionalProRealization l E A n ⋙
    ProEtale.lowerStar (ModuleCat.{u + 1}
      (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) g
  let γ : F ⟶ G := {
    app := fun M ↦ { hom := {
      app := fun U ↦ ModuleCat.ofHom
        (X := (F.obj M).obj.obj U) (Y := (G.obj M).obj.obj U) {
        toFun := fun x ↦ (β.hom.app M).hom.app U x
        map_add' := fun x y ↦ hadd M U x y
        map_smul' := by
          intro c x
          change (β.hom.app M).hom.app U
            (((constantCommuteCompose (Scheme.ProEt.topology B)
              (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).inv.app
                (CommRingCat.of (integralExceptionalQuotientRing l E n))).hom.app U
                  ((toSheafify (Scheme.ProEt.topology B) ((Functor.const B.ProEtᵒᵖ).obj
                    (RingCat.of (integralExceptionalQuotientRing l E n)))).app U
                      ((integralExceptionalQuotient l E n).symm c)) •
                (show (R.obj M).val.obj U from x)) =
            (((constantCommuteCompose (Scheme.ProEt.topology A)
              (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).inv.app
                (CommRingCat.of (integralExceptionalQuotientRing l E n))).hom.app
                  ((Scheme.proEtaleBaseChange g).op.obj U)
                    ((toSheafify (Scheme.ProEt.topology A) ((Functor.const A.ProEtᵒᵖ).obj
                      (RingCat.of (integralExceptionalQuotientRing l E n)))).app
                        ((Scheme.proEtaleBaseChange g).op.obj U)
                          ((integralExceptionalQuotient l E n).symm c))) •
              (show M.val.obj ((Scheme.proEtaleBaseChange g).op.obj U) from
                (β.hom.app M).hom.app U x)
          rw [constantRingScalar, constantRingScalar]
          exact hsmul M U ((integralExceptionalQuotient l E n).symm c) x }
      naturality := by
        intro U V f
        ext x
        exact congrArg (fun k ↦ k x) ((β.hom.app M).hom.naturality f) } }
    naturality := by
      intro M N f
      ext U x
      exact congrArg (fun k ↦ k.hom.app U x) (β.hom.naturality f) }
  have hγ (M) : IsIso (γ.app M) := by
    have hpoint (U) : IsIso ((γ.app M).hom.app U) := by
      rw [ConcreteCategory.isIso_iff_bijective]
      exact ConcreteCategory.bijective_of_isIso ((β.hom.app M).hom.app U)
    have : IsIso ((sheafToPresheaf (Scheme.ProEt.topology B) _).map (γ.app M)) :=
      NatIso.isIso_of_isIso_app (γ.app M).hom
    exact isIso_of_reflects_iso (γ.app M) (sheafToPresheaf (Scheme.ProEt.topology B) _)
  have : IsIso γ := NatIso.isIso_of_isIso_app γ
  refine ⟨asIso γ, ?_, ?_⟩
  · intro M U x
    rfl
  · intro e he
    apply Iso.ext
    apply NatTrans.ext
    apply funext
    intro M
    ext U x
    exact he M U x

/-- The ordinary pro-étale direct-image realization, fixed on all sections. -/
def integralExceptionalProRight (n : ℕ) :=
  (integralExceptionalProRight_existsUnique l E g P n).exists.choose

/-- The ordinary pro-étale inverse-image realization `ρ_B ⋙ g^* ≅ (P.lift n).modules ⋙ ρ_A`:
the mate of `integralExceptionalProRight` for the level adjunction of `P` and `g^* ⊣ g_*`. -/
def integralExceptionalProInverse (n : ℕ) :
    integralExceptionalProRealization l E B n ⋙ ProEtale.upperStar (ModuleCat.{u + 1}
        (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) g ≅
      (P.lift n).modules ⋙ integralExceptionalProRealization l E A n :=
  haveI := isIso_inverseMate_of_equivalences (P.levelAdj n)
    (ProEtale.upperStarLowerStarAdjunction (ModuleCat.{u + 1}
      (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) g)
    (integralExceptionalProRight l E g P n)
  asIso ((mateEquiv (P.levelAdj n) (ProEtale.upperStarLowerStarAdjunction (ModuleCat.{u + 1}
      (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) g)).symm
    (integralExceptionalProRight l E g P n).hom)

end WeilConjectures
