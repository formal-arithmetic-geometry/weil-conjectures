/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.SmoothPurity.Integral.IntegralExceptionalInverseImage
public import WeilConjectures.AlgebraicGeometry.Exceptional.ExceptionalSystemInterfaces
import all WeilConjectures.Algebra.Homology.Coefficient.CoefficientSystemUnboundedComparison
import all WeilConjectures.CategoryTheory.GeometricModuleConstruction
import all WeilConjectures.CategoryTheory.GeometricModuleTransport
import all WeilConjectures.SecSmoothPurity.CochainInverseComparison
import all WeilConjectures.SmoothPurity.Integral.IntegralExceptionalInverseImage
import all WeilConjectures.SixFunctors.IntegralSystemRealization.Pull.IntegralPullEvaluationDirectTransitionSquare

/-!
# The sequence inverse image as an ordinary pro-étale image

For a morphism `g : T ⟶ S` and an ordinary pro-étale image `P` of strict coefficient systems
along `g`, the inverse image on the ringed sequence site agrees with `P.inverse` through the
quotient coordinate change:
`integralExceptionalCoordinates S ⋙ P.inverse ≅ pullbackTensorSequenceInverse g ⋙
integralExceptionalCoordinates T` (`ordinaryInverseBridge`).

## Implementation details

Both sides are left adjoints, so it suffices to compare the right adjoints `P.rightSystem` and
the sectionwise direct image `pullbackTensorSequenceDirect`. At every level, the counit of the
set-sheaf adjunction, composed with the module comparison of `P.lift n`, is linear
(`levelCounit_exists`): linearity of a set map out of an algebraic inverse image is transported
from its transpose through the scalar actions, once the transposed ring identification is the
direct scalar map (`levelRing_transpose`); the latter is a ring map out of a constant ring sheaf
and is pinned by `P.constants`. These level counits commute with all transitions on underlying
set sheaves, giving a system counit `P.inverse ⋙ coordinates ⟶ coordinates` whose transpose
`rightComparison` is levelwise the identity of underlying set sheaves by `P.levelTranspose`.
Conjugating its inverse gives the bridge.

## References

* Stacks Project, Tags 03D2, 03D3 and 0941
* [Zheng, Construction 4.1 and Lemma 4.10]
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall
attribute [local implicit_reducible] WeilConjectures.integralCoefficientSheaf
  WeilConjectures.integralCoefficientCommRingSheaf

universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme Opposite
namespace WeilConjectures.ExceptionalIntegralReconstruction

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]

/-- Finite direct image at level `n`. -/
abbrev levelDirect {T S : Scheme.{u}} (g : T ⟶ S) (n : ℕ) :=
  coefficientProEtaleModuleDirectImage.{u, u} g
    (CommRingCat.of (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1))))

/-- Underlying set sheaves of modules over a commutative ring sheaf. -/
abbrev modSets {W : Scheme.{u}} (R : Sheaf (ProEt.topology W) CommRingCat.{u + 1}) :=
  SheafOfModules.toSheaf
      ((sheafCompose (ProEt.topology W) (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).obj R) ⋙
    sheafCompose (ProEt.topology W) (CategoryTheory.forget AddCommGrpCat.{u + 1})

/-- Underlying set sheaf of a commutative ring sheaf. -/
abbrev ringSets {W : Scheme.{u}} (R : Sheaf (ProEt.topology W) CommRingCat.{u + 1}) :=
  (sheafCompose (ProEt.topology W) (CategoryTheory.forget CommRingCat.{u + 1})).obj R

section UnderlyingSystems
open SheafOfModules
universe c cv e ev w
variable {A : Type c} [Category.{cv} A] {J : GrothendieckTopology A}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasSheafify J AddCommGrpCat.{w}]
  [HasWeakSheafify J CommRingCat.{w}] [HasWeakSheafify J (Type w)]
  [J.HasSheafCompose (CategoryTheory.forget CommRingCat.{w})]
  [J.HasSheafCompose (CategoryTheory.forget AddCommGrpCat.{w})]
  {B : Type e} [Category.{ev} B] {K : GrothendieckTopology B}
  [EssentiallySmall.{w} A] [EssentiallySmall.{w} B]
  [K.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [K.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasSheafify K AddCommGrpCat.{w}]
  [HasWeakSheafify K CommRingCat.{w}] [HasWeakSheafify K (Type w)]
  [K.HasSheafCompose (CategoryTheory.forget CommRingCat.{w})]
  [K.HasSheafCompose (CategoryTheory.forget AddCommGrpCat.{w})]
  {R : Type w} [CommRing R] {t : R}
  {L : Sheaf J (Type w) ⥤ Sheaf K (Type w)}
  {V : Sheaf K (Type w) ⥤ Sheaf J (Type w)} {adj : L ⊣ V}

/-- Underlying set-sheaf transitions of a strict system. -/
def systemSetTransition (M : CoefficientSystem (J := J) R t) (n : ℕ) :=
  (coefficientUnderlying (J := J) R t (n + 1)).map (M.transition n) ≫
    (coefficientRestrictionUnderlying (J := J) R t (Nat.le_succ n)).hom.app (M.level n)

/-- Underlying set sheaves of an ordinary image, through its level comparison. -/
def ordinaryImageUnderlying (S : CoefficientSystemOrdinaryImage R t L V adj)
    (M : CoefficientSystem (J := J) R t) (n : ℕ) :
    (coefficientUnderlying (J := K) R t n).obj ((S.inverse.obj M).level n) ≅
      L.obj ((coefficientUnderlying (J := J) R t n).obj (M.level n)) :=
  (coefficientUnderlying (J := K) R t n).mapIso ((S.inverseEvaluation n).app M) ≪≫
    (S.lift n).moduleUnderlying.app (M.level n)

/-- Ordinary images transport underlying transitions. -/
theorem ordinaryImageUnderlying_transition (S : CoefficientSystemOrdinaryImage R t L V adj)
    (M : CoefficientSystem (J := J) R t) (n : ℕ) :
    systemSetTransition (S.inverse.obj M) n ≫ (ordinaryImageUnderlying S M n).hom =
      (ordinaryImageUnderlying S M (n + 1)).hom ≫ L.map (systemSetTransition M n) := by
  exact (SheafOfModules.transition_bridge (F₀ := (S.lift n).modules)
    (F₁ := (S.lift (n + 1)).modules)
    (RA := coefficientRestriction (J := J) R t (Nat.le_succ n))
    (RB := coefficientRestriction (J := K) R t (Nat.le_succ n))
    (Ua := coefficientUnderlying (J := J) R t (n + 1))
    (Un := coefficientUnderlying (J := J) R t n)
    (Ub := coefficientUnderlying (J := K) R t (n + 1))
    (Uq := coefficientUnderlying (J := K) R t n)
    (L := L) (ra := coefficientRestrictionUnderlying (J := J) R t (Nat.le_succ n))
    (rb := coefficientRestrictionUnderlying (J := K) R t (Nat.le_succ n))
    (mu₀ := (S.lift n).moduleUnderlying) (mu₁ := (S.lift (n + 1)).moduleUnderlying)
    (β := S.restrictInverse (Nat.le_succ n)) (S.restrictInverseUnderlying (Nat.le_succ n))
    (M.level n) (M.level (n + 1)) ((S.inverse.obj M).level n)
    ((S.inverse.obj M).level (n + 1)) ((S.inverseEvaluation n).hom.app M)
    ((S.inverseEvaluation (n + 1)).hom.app M) ((S.inverse.obj M).transition n)
    (M.transition n)).mp (S.inverseTransition n M)

omit [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasSheafify J AddCommGrpCat.{w}]
  [HasWeakSheafify J (Type w)]
  [J.HasSheafCompose (CategoryTheory.forget CommRingCat.{w})] [EssentiallySmall.{w} A] in
/-- System maps may be checked on underlying set-sheaf transitions. -/
theorem systemMap_comm_of_underlying (M N : CoefficientSystem (J := J) R t)
    (f : ∀ n, M.level n ⟶ N.level n)
    (h : ∀ n,
      (coefficientUnderlying (J := J) R t (n + 1)).map (f (n + 1)) ≫
        systemSetTransition N n = systemSetTransition M n ≫
          (coefficientUnderlying (J := J) R t n).map (f n)) (n : ℕ) :
    f (n + 1) ≫ N.transition n = M.transition n ≫
      (coefficientRestriction (J := J) R t (Nat.le_succ n)).map (f n) := by
  apply (coefficientUnderlying (J := J) R t (n + 1)).map_injective
  apply (cancel_mono ((coefficientRestrictionUnderlying (J := J) R t
    (Nat.le_succ n)).hom.app (N.level n))).1
  simp only [Functor.map_comp, Category.assoc]
  have hr := (coefficientRestrictionUnderlying (J := J) R t
    (Nat.le_succ n)).hom.naturality (f n)
  dsimp only [Functor.comp_map] at hr
  erw [hr]
  simpa only [systemSetTransition, coefficientUnderlying, Functor.comp_map, Category.assoc]
    using h n

end UnderlyingSystems

section Level

variable {T S : Scheme.{u}} (g : T ⟶ S)

/-- The generic quotient coefficient ring sheaf at level `n`. -/
abbrev quotientRing (W : Scheme.{u}) (n : ℕ) :=
  SheafOfModules.coefficientQuotientSheaf (J := ProEt.topology W)
    (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E) n

/-- The quotient coordinate change, as a map of commutative ring sheaves. -/
def coordinateRingMap (W : Scheme.{u}) (n : ℕ) :
    quotientRing l E W n ⟶ integralCoefficientCommRingSheaf l E W n :=
  (constantSheaf (ProEt.topology W) CommRingCat.{u + 1}).map
    (CommRingCat.ofHom (integralExceptionalQuotient l E n).toRingHom)

/-- The scalar map of the finite direct image, in quotient coordinates. -/
def directRingMap (n : ℕ) :
    quotientRing l E S n ⟶ ((proEtaleBaseChange g).sheafPushforwardContinuous
      CommRingCat.{u + 1} (ProEt.topology S) (ProEt.topology T)).obj
        (integralCoefficientCommRingSheaf l E T n) :=
  coordinateRingMap l E S n ≫ coefficientProEtaleDirectRingMap.{u, u} g
    (CommRingCat.of (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1))))

/-- The underlying set sheaf of a finite direct image is the direct image of sets. -/
def directUnderlying (n : ℕ) (Y : normalizedDVRModules l E T n) :
    (modSets (quotientRing l E S n)).obj
        ((integralExceptionalLevel l E S n).obj ((levelDirect l E g n).obj Y)) ≅
      (proEtaleSheafDirectImage g (Type (u + 1))).obj
        ((modSets (integralCoefficientCommRingSheaf l E T n)).obj Y) :=
  Iso.refl _

/-- The same identification, with the target in quotient coordinates. -/
def directLevelUnderlying (n : ℕ) (Y : normalizedDVRModules l E T n) :
    (modSets (quotientRing l E S n)).obj
        ((integralExceptionalLevel l E S n).obj ((levelDirect l E g n).obj Y)) ≅
      (proEtaleSheafDirectImage g (Type (u + 1))).obj
        ((modSets (quotientRing l E T n)).obj ((integralExceptionalLevel l E T n).obj Y)) :=
  Iso.refl _

open SheafOfModules in
/-- When the coefficient sections match, the counit of the geometric inverse image, composed
with the module comparison of `P.lift n`, is the underlying map of a morphism of modules. -/
theorem levelCounit_exists (n : ℕ)
    (P : ExceptionalProOrdinaryImage (integralExceptionalIntegers l E)
      (integralExceptionalUniformizer l E) g)
    (hd : (proEtaleSheafAdjunction g (Type (u + 1))).homEquiv _ _
        ((P.lift n).ringUnderlying.hom ≫
          (sheafCompose _ (CategoryTheory.forget CommRingCat.{u + 1})).map
            (coordinateRingMap l E T n)) =
      (sheafCompose _ (CategoryTheory.forget CommRingCat.{u + 1})).map (directRingMap l E g n))
    (Y : normalizedDVRModules l E T n) :
    ∃ f : (P.lift n).modules.obj
        ((integralExceptionalLevel l E S n).obj ((levelDirect l E g n).obj Y)) ⟶
        (integralExceptionalLevel l E T n).obj Y,
      (modSets (quotientRing l E T n)).map f =
        (P.lift n).moduleUnderlying.hom.app
            ((integralExceptionalLevel l E S n).obj ((levelDirect l E g n).obj Y)) ≫
          (proEtaleSheafInverseImage g (Type (u + 1))).map (directLevelUnderlying l E g n Y).hom ≫
            (proEtaleSheafAdjunction g (Type (u + 1))).counit.app
              ((modSets (quotientRing l E T n)).obj
                ((integralExceptionalLevel l E T n).obj Y)) := by
  let A := P.lift n
  let L := proEtaleSheafInverseImage g (Type (u + 1))
  let V := proEtaleSheafDirectImage g (Type (u + 1))
  let adj := proEtaleSheafAdjunction g (Type (u + 1))
  let QS := quotientRing l E S n
  let QT := quotientRing l E T n
  let IT := integralCoefficientCommRingSheaf l E T n
  let Z := (integralExceptionalLevel l E S n).obj ((levelDirect l E g n).obj Y)
  let eR := A.ringUnderlying.symm
  let eI := A.moduleUnderlying.app Z
  let ε : (modSets QT).obj (A.modules.obj Z) ⟶ (modSets IT).obj Y :=
    eI.hom ≫ (adj.homEquiv _ _).symm (directUnderlying l E g n Y).hom
  have hLA : L.map (SheafOfModules.CochainInversePairing.madd QS Z) =
      prodComparison L ((modSets QS).obj Z) ((modSets QS).obj Z) ≫
        prod.map eI.inv eI.inv ≫
          SheafOfModules.CochainInversePairing.madd QT (A.modules.obj Z) ≫ eI.hom := by
    apply (cancel_mono eI.inv).mp
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact SheafOfModules.CochainInversePairing.binary_of_graph L eI.inv eI.inv eI.inv
      (SheafOfModules.CochainInversePairing.madd QS Z)
      (SheafOfModules.CochainInversePairing.madd QT (A.modules.obj Z))
      (fun U x y ↦ @Add.add (Z.val.obj U) inferInstance x y)
      (fun U x y ↦ @Add.add ((A.modules.obj Z).val.obj U) inferInstance x y)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun T x y z hz U t ↦ A.moduleAdd Z T x y z hz U t)
  have hLS : L.map (SheafOfModules.CochainInversePairing.msmul QS Z) =
      prodComparison L (ringSets QS) ((modSets QS).obj Z) ≫
        prod.map eR.inv eI.inv ≫
          SheafOfModules.CochainInversePairing.msmul QT (A.modules.obj Z) ≫ eI.hom := by
    apply (cancel_mono eI.inv).mp
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact SheafOfModules.CochainInversePairing.binary_of_graph L eR.inv eI.inv eI.inv
      (SheafOfModules.CochainInversePairing.msmul QS Z)
      (SheafOfModules.CochainInversePairing.msmul QT (A.modules.obj Z))
      (fun U x y ↦ @SMul.smul (QS.obj.obj U) (Z.val.obj U) inferInstance x y)
      (fun U x y ↦ @SMul.smul (QT.obj.obj U) ((A.modules.obj Z).val.obj U) inferInstance x y)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun T a x z hz U t ↦ A.moduleSMul Z T a x z hz U t)
  let p := directUnderlying l E g n Y
  have hm : adj.homEquiv _ _ (eI.inv ≫ ε) = 𝟙 _ ≫ p.hom := by
    simp only [ε, Iso.inv_hom_id_assoc, Equiv.apply_symm_apply, Category.id_comp]
    rfl
  have hVA : SheafOfModules.CochainInversePairing.madd QS Z ≫ p.hom =
      prod.map p.hom p.hom ≫ inv (prodComparison V _ _) ≫
        V.map (SheafOfModules.CochainInversePairing.madd IT Y) := by
    have h1 : (prod.map p.hom p.hom ≫ inv (prodComparison V _ _)) ≫ V.map prod.fst =
        prod.fst ≫ p.hom := by
      rw [Category.assoc, inv_prodComparison_map_fst, prod.map_fst]
    have h2 : (prod.map p.hom p.hom ≫ inv (prodComparison V _ _)) ≫ V.map prod.snd =
        prod.snd ≫ p.hom := by
      rw [Category.assoc, inv_prodComparison_map_snd, prod.map_snd]
    ext W x
    have e1 := congrArg (fun k ↦ k.hom.app W x) h1
    have e2 := congrArg (fun k ↦ k.hom.app W x) h2
    have s1 := SheafOfModules.CochainInversePairing.madd_spec QS Z W x
    have s2 := SheafOfModules.CochainInversePairing.madd_spec IT Y
      (op ((proEtaleBaseChange g).obj W.unop))
      ((prod.map p.hom p.hom ≫ inv (prodComparison V _ _)).hom.app W x)
    dsimp only at e1 e2
    change (SheafOfModules.CochainInversePairing.madd QS Z).hom.app W x =
      (SheafOfModules.CochainInversePairing.madd IT Y).hom.app
        (op ((proEtaleBaseChange g).obj W.unop))
        ((prod.map p.hom p.hom ≫ inv (prodComparison V _ _)).hom.app W x)
    rw [s1, s2]
    congr 1
    · exact e1.symm
    · exact e2.symm
  let dU : ringSets QS ⟶ V.obj (ringSets IT) :=
    (sheafCompose _ (CategoryTheory.forget CommRingCat.{u + 1})).map (directRingMap l E g n)
  have hVS : SheafOfModules.CochainInversePairing.msmul QS Z ≫ p.hom =
      prod.map dU p.hom ≫ inv (prodComparison V _ _) ≫
        V.map (SheafOfModules.CochainInversePairing.msmul IT Y) := by
    have h1 : (prod.map dU p.hom ≫ inv (prodComparison V _ _)) ≫ V.map prod.fst =
        prod.fst ≫ dU := by
      rw [Category.assoc, inv_prodComparison_map_fst, prod.map_fst]
    have h2 : (prod.map dU p.hom ≫ inv (prodComparison V _ _)) ≫ V.map prod.snd =
        prod.snd ≫ p.hom := by
      rw [Category.assoc, inv_prodComparison_map_snd, prod.map_snd]
    ext W x
    have e1 := congrArg (fun k ↦ k.hom.app W x) h1
    have e2 := congrArg (fun k ↦ k.hom.app W x) h2
    have s1 := SheafOfModules.CochainInversePairing.msmul_spec QS Z W x
    have s2 := SheafOfModules.CochainInversePairing.msmul_spec IT Y
      (op ((proEtaleBaseChange g).obj W.unop))
      ((prod.map dU p.hom ≫ inv (prodComparison V _ _)).hom.app W x)
    dsimp only at e1 e2
    change (SheafOfModules.CochainInversePairing.msmul QS Z).hom.app W x =
      (SheafOfModules.CochainInversePairing.msmul IT Y).hom.app
        (op ((proEtaleBaseChange g).obj W.unop))
        ((prod.map dU p.hom ≫ inv (prodComparison V _ _)).hom.app W x)
    rw [s1, s2]
    erw [e1, e2]
    rfl
  have : PreservesFiniteLimits L :=
    (AlgebraicGeometry.ProEtale.toposFunctorialityInverseImage g (𝟙 S)).2.2.2.1
  have : PreservesLimits V := adj.rightAdjoint_preservesLimits
  have hAdd := (SheafOfModules.binary_mate_iso_iff adj eI eI eI p.hom p.hom p
    (SheafOfModules.CochainInversePairing.madd QS Z)
    (SheafOfModules.CochainInversePairing.madd QT (A.modules.obj Z))
    (SheafOfModules.CochainInversePairing.madd IT Y)
    (SheafOfModules.CochainInversePairing.madd QS Z) hLA hVA ε ε ε (𝟙 _) (𝟙 _) (𝟙 _)
    hm hm hm).2 (by simp)
  have hSmul := (SheafOfModules.binary_mate_iso_iff adj eR eI eI dU p.hom p
    (SheafOfModules.CochainInversePairing.msmul QS Z)
    (SheafOfModules.CochainInversePairing.msmul QT (A.modules.obj Z))
    (SheafOfModules.CochainInversePairing.msmul IT Y)
    (SheafOfModules.CochainInversePairing.msmul QS Z) hLS hVS
    ((sheafCompose _ (CategoryTheory.forget CommRingCat.{u + 1})).map
      (coordinateRingMap l E T n)) ε ε (𝟙 _) (𝟙 _) (𝟙 _)
    (by rw [Category.id_comp]; exact hd) hm hm).2 (by simp)
  obtain ⟨f, hf⟩ := (SheafOfModules.linear_iff (coordinateRingMap l E T n) (A.modules.obj Z) Y
    (SheafOfModules.CochainInversePairing.madd QT (A.modules.obj Z))
    (SheafOfModules.CochainInversePairing.madd IT Y)
    (SheafOfModules.CochainInversePairing.msmul QT (A.modules.obj Z))
    (SheafOfModules.CochainInversePairing.msmul IT Y)
    (SheafOfModules.CochainInversePairing.madd_spec QT _)
    (SheafOfModules.CochainInversePairing.madd_spec IT Y)
    (SheafOfModules.CochainInversePairing.msmul_spec QT _)
    (SheafOfModules.CochainInversePairing.msmul_spec IT Y) ε).2 ⟨hAdd, hSmul⟩
  refine ⟨f, hf.trans ?_⟩
  simp only [ε, eI, Adjunction.homEquiv_counit, Iso.app_hom]
  rfl

/-- Sheafification followed by the transpose of a presheaf map recovers the map. -/
private theorem toSheafify_transpose {C : Type*} [Category C] {J : GrothendieckTopology C}
    {D : Type*} [Category D] [HasWeakSheafify J D] {P : Cᵒᵖ ⥤ D} {Q : Sheaf J D}
    (c : P ⟶ Q.obj) :
    toSheafify J P ≫ (((sheafificationAdjunction J D).homEquiv P Q).symm c).hom = c := by
  have h := ((sheafificationAdjunction J D).homEquiv P Q).apply_symm_apply c
  rw [Adjunction.homEquiv_unit] at h
  exact h

/-- Ring maps out of the quotient coefficient sheaf are determined on constant sections. -/
private theorem quotientRing_ext {W : Scheme.{u}} (n : ℕ)
    {X : Sheaf (ProEt.topology W) CommRingCat.{u + 1}} (q q' : quotientRing l E W n ⟶ X)
    (h : ∀ x, SheafOfModules.coefficientConstantSection (J := ProEt.topology W)
        (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E) n x ≫
          (sheafCompose _ (CategoryTheory.forget CommRingCat.{u + 1})).map q =
      SheafOfModules.coefficientConstantSection (J := ProEt.topology W)
        (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E) n x ≫
          (sheafCompose _ (CategoryTheory.forget CommRingCat.{u + 1})).map q') : q = q' := by
  apply Sheaf.hom_ext
  apply sheafify_hom_ext _ _ _ X.property
  ext V x
  have hx := congrArg
    ((sheafificationAdjunction (ProEt.topology W) (Type (u + 1))).homEquiv _ _) (h x)
  simp only [Adjunction.homEquiv_naturality_right,
    SheafOfModules.coefficientConstantSection, Equiv.apply_symm_apply] at hx
  exact congrArg (fun t ↦ t.app V PUnit.unit) hx

/-- The transpose of the ring identification of an ordinary image is a ring map. -/
theorem ringTranspose_exists (n : ℕ)
    (P : ExceptionalProOrdinaryImage (integralExceptionalIntegers l E)
      (integralExceptionalUniformizer l E) g) :
    ∃ d : quotientRing l E S n ⟶ ((proEtaleBaseChange g).sheafPushforwardContinuous
        CommRingCat.{u + 1} (ProEt.topology S) (ProEt.topology T)).obj
          (integralCoefficientCommRingSheaf l E T n),
      (sheafCompose _ (CategoryTheory.forget CommRingCat.{u + 1})).map d =
        (proEtaleSheafAdjunction g (Type (u + 1))).homEquiv _ _
          ((P.lift n).ringUnderlying.hom ≫
            (sheafCompose _ (CategoryTheory.forget CommRingCat.{u + 1})).map
              (coordinateRingMap l E T n)) := by
  let L := proEtaleSheafInverseImage g (Type (u + 1))
  let adj := proEtaleSheafAdjunction g (Type (u + 1))
  let QS := quotientRing l E S n
  let A := P.lift n
  let r := (sheafCompose _ (CategoryTheory.forget CommRingCat.{u + 1})).map
    (coordinateRingMap l E T n)
  let δ := adj.homEquiv _ _ (A.ringUnderlying.hom ≫ r)
  have hu {X : Sheaf (ProEt.topology S) (Type (u + 1))} (a : X ⟶ ringSets QS)
      (W : S.ProEtᵒᵖ) (p : X.obj.obj W) :
      (L.map a).hom.app (op ((proEtaleBaseChange g).obj W.unop))
          ((adj.unit.app X).hom.app W p) =
        (adj.unit.app (ringSets QS)).hom.app W (a.hom.app W p) :=
    (congrArg (fun k ↦ k.hom.app W p) (adj.unit.naturality a)).symm
  have hδ (W : S.ProEtᵒᵖ) (x : QS.obj.obj W) :
      δ.hom.app W x = r.hom.app _ (A.ringUnderlying.hom.hom.app _
        ((adj.unit.app (ringSets QS)).hom.app W x)) := by
    rfl
  let φ (W : S.ProEtᵒᵖ) : QS.obj.obj W →
      (integralCoefficientCommRingSheaf l E T n).obj.obj (op ((proEtaleBaseChange g).obj W.unop)) :=
    fun x ↦ δ.hom.app W x
  have hadd (W : S.ProEtᵒᵖ) (x y : QS.obj.obj W) :
      φ W (x + y) = φ W x + φ W y := by
    let X₀ := MonoidalCategory.tensorObj (ringSets QS) (ringSets QS)
    have h := A.ringAdd X₀ (CartesianMonoidalCategory.fst _ _)
      (CartesianMonoidalCategory.snd _ _) (SheafOfModules.GeometricConstruction.ringAdd QS)
      (fun _ _ ↦ rfl) (op ((proEtaleBaseChange g).obj W.unop))
      ((adj.unit.app X₀).hom.app W (x, y))
    rw [hu, hu, hu] at h
    simp only [φ, hδ]
    exact (congrArg (r.hom.app _) h).trans
      (((coordinateRingMap l E T n).hom.app _).hom.map_add _ _)
  have hmul (W : S.ProEtᵒᵖ) (x y : QS.obj.obj W) :
      φ W (x * y) = φ W x * φ W y := by
    let X₀ := MonoidalCategory.tensorObj (ringSets QS) (ringSets QS)
    have h := A.ringMul X₀ (CartesianMonoidalCategory.fst _ _)
      (CartesianMonoidalCategory.snd _ _) (SheafOfModules.GeometricConstruction.ringMul QS)
      (fun _ _ ↦ rfl) (op ((proEtaleBaseChange g).obj W.unop))
      ((adj.unit.app X₀).hom.app W (x, y))
    rw [hu, hu, hu] at h
    simp only [φ, hδ]
    exact (congrArg (r.hom.app _) h).trans
      (((coordinateRingMap l E T n).hom.app _).hom.map_mul _ _)
  have hone (W : S.ProEtᵒᵖ) : φ W 1 = 1 := by
    let X₀ := MonoidalCategory.tensorUnit (Sheaf (ProEt.topology S) (Type (u + 1)))
    have h := A.ringOne X₀ (SheafOfModules.GeometricConstruction.ringOne QS)
      (fun _ _ ↦ rfl) (op ((proEtaleBaseChange g).obj W.unop))
      ((adj.unit.app X₀).hom.app W PUnit.unit)
    rw [hu] at h
    simp only [φ, hδ]
    exact (congrArg (r.hom.app _) h).trans
      (((coordinateRingMap l E T n).hom.app _).hom.map_one)
  refine ⟨⟨{ app W := CommRingCat.ofHom (RingHom.mk' ⟨⟨φ W, hone W⟩, hmul W⟩ (hadd W)),
              naturality W W' f := by
                ext x
                exact congrArg (fun k ↦ k x) (δ.hom.naturality f) }⟩, ?_⟩
  ext W x
  rfl

/-- Constant sections are carried to constant sections by the direct scalar map. -/
private theorem directRingMap_constant (n : ℕ)
    (x : integralExceptionalIntegers l E ⧸
      (Ideal.span ({integralExceptionalUniformizer l E} :
        Set (integralExceptionalIntegers l E))) ^ (n + 1)) :
    SheafOfModules.coefficientConstantSection (J := ProEt.topology S)
        (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E) n x ≫
      (sheafCompose _ (CategoryTheory.forget CommRingCat.{u + 1})).map (directRingMap l E g n) =
    ((sheafificationAdjunction (ProEt.topology S) (Type (u + 1))).homEquiv
        ((Functor.const S.ProEtᵒᵖ).obj PUnit.{u + 2})
        ((proEtaleSheafDirectImage g (Type (u + 1))).obj
          ((constantSheaf (ProEt.topology T) (Type (u + 1))).obj PUnit.{u + 2}))).symm
        ((Functor.whiskerLeft (proEtaleBaseChange g).op
          (toSheafify (ProEt.topology T) ((Functor.const T.ProEtᵒᵖ).obj PUnit.{u + 2})) :
            (Functor.const S.ProEtᵒᵖ).obj PUnit.{u + 2} ⟶
              ((proEtaleSheafDirectImage g (Type (u + 1))).obj
                ((constantSheaf (ProEt.topology T) (Type (u + 1))).obj PUnit.{u + 2})).obj)) ≫
      (proEtaleSheafDirectImage g (Type (u + 1))).map
        (SheafOfModules.coefficientConstantSection (J := ProEt.topology T)
          (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E) n x ≫
        (sheafCompose _ (CategoryTheory.forget CommRingCat.{u + 1})).map
          (coordinateRingMap l E T n)) := by
  apply ((sheafificationAdjunction (ProEt.topology S) (Type (u + 1))).homEquiv _ _).injective
  simp only [Adjunction.homEquiv_naturality_right, SheafOfModules.coefficientConstantSection,
    Equiv.apply_symm_apply]
  ext W u
  let cA (W : Scheme.{u}) := (Functor.const W.ProEtᵒᵖ).obj (CommRingCat.of
    (integralExceptionalIntegers l E ⧸ (Ideal.span ({integralExceptionalUniformizer l E} :
      Set (integralExceptionalIntegers l E))) ^ (n + 1)))
  let cB (W : Scheme.{u}) := (Functor.const W.ProEtᵒᵖ).obj
    (CommRingCat.of (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1))))
  let φ : CommRingCat.of (integralExceptionalIntegers l E ⧸
      (Ideal.span ({integralExceptionalUniformizer l E} :
        Set (integralExceptionalIntegers l E))) ^ (n + 1)) ⟶
      CommRingCat.of (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1))) :=
    CommRingCat.ofHom (integralExceptionalQuotient l E n).toRingHom
  have eR (W : Scheme.{u}) (V : W.ProEtᵒᵖ) (y) :
      (coordinateRingMap l E W n).hom.app V ((toSheafify (ProEt.topology W) (cA W)).app V y) =
        (toSheafify (ProEt.topology W) (cB W)).app V (φ y) := by
    have e := congrArg (fun k ↦ (k.app V).hom y)
      (toSheafify_naturality (ProEt.topology W) ((Functor.const W.ProEtᵒᵖ).map φ))
    exact e.symm
  have eD (V : S.ProEtᵒᵖ) (y) :
      (coefficientProEtaleDirectRingMap.{u, u} g
          (CommRingCat.of (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1))))).hom.app V
          ((toSheafify (ProEt.topology S) (cB S)).app V y) =
        (toSheafify (ProEt.topology T) (cB T)).app (op ((proEtaleBaseChange g).obj V.unop)) y := by
    have e := congrArg (fun k ↦ (k.app V).hom y)
      (toSheafify_transpose (D := CommRingCat.{u + 1}) (P := cB S)
        (Q := ((proEtaleBaseChange g).sheafPushforwardContinuous CommRingCat.{u + 1}
          (ProEt.topology S) (ProEt.topology T)).obj
            ((constantSheaf (ProEt.topology T) CommRingCat.{u + 1}).obj
              (CommRingCat.of (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1))))))
        (Functor.whiskerLeft (proEtaleBaseChange g).op
          (toSheafify (ProEt.topology T) (cB T))))
    exact e
  have eC (V : T.ProEtᵒᵖ) (u' : PUnit.{u + 2}) :
      (SheafOfModules.coefficientConstantSection (J := ProEt.topology T)
          (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E) n x).hom.app V
          ((toSheafify (ProEt.topology T)
            ((Functor.const T.ProEtᵒᵖ).obj PUnit.{u + 2})).app V u') =
        (toSheafify (ProEt.topology T) (cA T)).app V x := by
    have e := congrArg (fun k ↦ k.app V u')
      (toSheafify_transpose (D := Type (u + 1))
        (P := (Functor.const T.ProEtᵒᵖ).obj PUnit.{u + 2})
        (Q := (sheafCompose _ (CategoryTheory.forget CommRingCat.{u + 1})).obj
          (quotientRing l E T n))
        ((Functor.const T.ProEtᵒᵖ).map (TypeCat.ofHom (fun (_ : PUnit.{u + 2}) ↦ x)) ≫
          Functor.whiskerRight (toSheafify (ProEt.topology T) (cA T))
            (CategoryTheory.forget CommRingCat.{u + 1})))
    exact e
  change (coefficientProEtaleDirectRingMap.{u, u} g
      (CommRingCat.of (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1))))).hom.app W
      ((coordinateRingMap l E S n).hom.app W ((toSheafify (ProEt.topology S) (cA S)).app W x)) =
    (coordinateRingMap l E T n).hom.app _
      ((SheafOfModules.coefficientConstantSection (J := ProEt.topology T)
          (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E) n x).hom.app _
        ((toSheafify (ProEt.topology T) ((Functor.const T.ProEtᵒᵖ).obj PUnit.{u + 2})).app _ u))
  rw [eC, eR, eD, eR]
  rfl

/-- The ring identification of an ordinary image transposes to the direct scalar map: both are
ring maps out of a constant ring sheaf with the same constant sections. -/
theorem levelRing_transpose (n : ℕ)
    (P : ExceptionalProOrdinaryImage (integralExceptionalIntegers l E)
      (integralExceptionalUniformizer l E) g) :
    (proEtaleSheafAdjunction g (Type (u + 1))).homEquiv _ _
        ((P.lift n).ringUnderlying.hom ≫
          (sheafCompose _ (CategoryTheory.forget CommRingCat.{u + 1})).map
            (coordinateRingMap l E T n)) =
      (sheafCompose _ (CategoryTheory.forget CommRingCat.{u + 1})).map (directRingMap l E g n) := by
  obtain ⟨d, hd⟩ := ringTranspose_exists l E g n P
  rw [← hd]
  congr 1
  apply quotientRing_ext l E n
  intro x
  rw [hd, ← Adjunction.homEquiv_naturality_left, ← Category.assoc, P.constants n x,
    directRingMap_constant, Category.assoc, Adjunction.homEquiv_unit, Functor.map_comp,
    ← Category.assoc]
  congr 1
  have : PreservesFiniteLimits (constantSheaf (ProEt.topology T) (Type (u + 1))) := by
    unfold constantSheaf
    infer_instance
  have ht : IsTerminal ((constantSheaf (ProEt.topology T) (Type (u + 1))).obj PUnit) :=
    Types.isTerminalPUnit.isTerminalObj _
  have : PreservesLimits (proEtaleSheafDirectImage g (Type (u + 1))) :=
    (proEtaleSheafAdjunction g (Type (u + 1))).rightAdjoint_preservesLimits
  exact (ht.isTerminalObj (proEtaleSheafDirectImage g (Type (u + 1))) _).hom_ext _ _

variable (P : ExceptionalProOrdinaryImage (integralExceptionalIntegers l E)
  (integralExceptionalUniformizer l E) g)

/-- The level counit of an ordinary image against finite direct image: on underlying sheaves
of sets it is the counit of the geometric inverse image. -/
def levelCounit (n : ℕ) (Y : normalizedDVRModules l E T n) :
    (P.lift n).modules.obj
        ((integralExceptionalLevel l E S n).obj ((levelDirect l E g n).obj Y)) ⟶
      (integralExceptionalLevel l E T n).obj Y :=
  (levelCounit_exists l E g n P (levelRing_transpose l E g n P) Y).choose

/-- On underlying set sheaves the level counit is the counit of the geometric adjunction. -/
theorem levelCounit_underlying (n : ℕ) (Y : normalizedDVRModules l E T n) :
    (modSets (quotientRing l E T n)).map (levelCounit l E g P n Y) =
      (P.lift n).moduleUnderlying.hom.app
          ((integralExceptionalLevel l E S n).obj ((levelDirect l E g n).obj Y)) ≫
        (proEtaleSheafInverseImage g (Type (u + 1))).map (directLevelUnderlying l E g n Y).hom ≫
          (proEtaleSheafAdjunction g (Type (u + 1))).counit.app
            ((modSets (quotientRing l E T n)).obj ((integralExceptionalLevel l E T n).obj Y)) :=
  (levelCounit_exists l E g n P (levelRing_transpose l E g n P) Y).choose_spec

/-- Naturality of the level counit. -/
theorem levelCounit_naturality (n : ℕ) {Y Y' : normalizedDVRModules l E T n} (f : Y ⟶ Y') :
    (P.lift n).modules.map
        ((integralExceptionalLevel l E S n).map ((levelDirect l E g n).map f)) ≫
        levelCounit l E g P n Y' =
      levelCounit l E g P n Y ≫ (integralExceptionalLevel l E T n).map f := by
  apply (modSets (quotientRing l E T n)).map_injective
  rw [Functor.map_comp, Functor.map_comp, levelCounit_underlying, levelCounit_underlying]
  have hμ : (modSets (quotientRing l E T n)).map ((P.lift n).modules.map
        ((integralExceptionalLevel l E S n).map ((levelDirect l E g n).map f))) ≫
        (P.lift n).moduleUnderlying.hom.app
          ((integralExceptionalLevel l E S n).obj ((levelDirect l E g n).obj Y')) =
      (P.lift n).moduleUnderlying.hom.app
          ((integralExceptionalLevel l E S n).obj ((levelDirect l E g n).obj Y)) ≫
        (proEtaleSheafInverseImage g (Type (u + 1))).map ((modSets (quotientRing l E S n)).map
          ((integralExceptionalLevel l E S n).map ((levelDirect l E g n).map f))) :=
    (P.lift n).moduleUnderlying.hom.naturality
      ((integralExceptionalLevel l E S n).map ((levelDirect l E g n).map f))
  have hd : (modSets (quotientRing l E S n)).map
        ((integralExceptionalLevel l E S n).map ((levelDirect l E g n).map f)) ≫
        (directLevelUnderlying l E g n Y').hom =
      (directLevelUnderlying l E g n Y).hom ≫ (proEtaleSheafDirectImage g (Type (u + 1))).map
        ((modSets (quotientRing l E T n)).map ((integralExceptionalLevel l E T n).map f)) := rfl
  have hc := (proEtaleSheafAdjunction g (Type (u + 1))).counit.naturality
    ((modSets (quotientRing l E T n)).map ((integralExceptionalLevel l E T n).map f))
  dsimp only [Functor.comp_map, Functor.id_map] at hc
  rw [← Category.assoc, hμ, Category.assoc, ← Functor.map_comp_assoc, hd,
    Functor.map_comp_assoc]
  simp only [Category.assoc]
  exact congrArg (fun k ↦ _ ≫ _ ≫ k) hc

/-- Underlying transitions of coordinate systems, with sources and targets in level form. -/
def coordinateSetTransition (W : Scheme.{u}) (M : coefficientSequenceModules l E W) (n : ℕ) :
    (modSets (quotientRing l E W (n + 1))).obj ((integralExceptionalLevel l E W (n + 1)).obj
        ((coefficientSequenceEvaluation l E W (n + 1)).obj M)) ⟶
      (modSets (quotientRing l E W n)).obj ((integralExceptionalLevel l E W n).obj
        ((coefficientSequenceEvaluation l E W n).obj M)) :=
  systemSetTransition ((integralExceptionalCoordinates l E W).obj M) n

section Sections

attribute [local irreducible] constantSheaf presheafToSheaf Functor.leftAdjoint
  coefficientSequenceCommRingSystem coefficientSequenceCommRingPresheaf
  coefficientSequenceCommRingSheaf pullbackTensorSequenceRing
  pullbackTensorSequenceDirectEvaluation
attribute [local implicit_reducible] coefficientSequenceEvaluation
  pullbackTensorSequenceDirect pullbackTensorSequenceBase coefficientProEtaleModuleDirectImage
  SheafOfModules.pushforward SheafOfModules.restrictScalars
  PresheafOfModules.pushforward PresheafOfModules.pushforward₀
  PresheafOfModules.pushforward₀Obj PresheafOfModules.restrictScalars
  PresheafOfModules.restrictScalarsObj ModuleCat.restrictScalars
  ModuleCat.RestrictScalars.obj' integralExceptionalCoordinates integralExceptionalCoordinatesObj
  SheafOfModules.coefficientEvaluation

/-- The underlying transitions of coordinate systems are the horizontal restrictions. -/
private theorem setTransition_coordinates_apply (W : Scheme.{u})
    (M : coefficientSequenceModules l E W) (n : ℕ) (U : W.ProEtᵒᵖ)
    (x : M.val.obj (op (n + 1, U.unop))) :
    (systemSetTransition ((integralExceptionalCoordinates l E W).obj M) n).hom.app U x =
      M.val.presheaf.map
        (Prod.mkHom (homOfLE (show n ≤ n + 1 from Nat.le_succ n)) (𝟙 U.unop)).op x := by
  have hs := WeilConjectures.coordinateTransitionSections l E W M n U
  have h2 := congrFun (eq_of_heq hs) x
  have h3 : (systemSetTransition ((integralExceptionalCoordinates l E W).obj M) n).hom.app U x =
      WeilConjectures.underlyingSectionMap
        (((integralExceptionalCoordinates l E W).obj M).transition n) U x := rfl
  exact h3.trans h2

/-- Horizontal restrictions of a direct image are those of the original sequence module. -/
private theorem directPresheaf_map (N : coefficientSequenceModules l E T) (n : ℕ)
    (W : S.ProEtᵒᵖ)
    (z : ((coefficientSequenceEvaluation l E S (n + 1)).obj
      ((pullbackTensorSequenceDirect l E g).obj N)).val.obj W) :
    ((pullbackTensorSequenceDirect l E g).obj N).val.presheaf.map
        (Prod.mkHom (homOfLE (show n ≤ n + 1 from Nat.le_succ n)) (𝟙 W.unop)).op z =
      N.val.presheaf.map (Prod.mkHom (homOfLE (show n ≤ n + 1 from Nat.le_succ n))
        (𝟙 ((proEtaleBaseChange g).obj W.unop))).op z := by
  have hm : (pullbackTensorSequenceBase g).map
      (Prod.mkHom (homOfLE (show n ≤ n + 1 from Nat.le_succ n)) (𝟙 W.unop)) =
      Prod.mkHom (homOfLE (show n ≤ n + 1 from Nat.le_succ n))
        (𝟙 ((proEtaleBaseChange g).obj W.unop)) := by
    dsimp only [pullbackTensorSequenceBase, Functor.prod_map, Functor.id_map]
    exact congrArg (fun k ↦ Prod.mkHom (homOfLE (show n ≤ n + 1 from Nat.le_succ n)) k)
      ((proEtaleBaseChange g).map_id W.unop)
  change N.val.presheaf.map ((pullbackTensorSequenceBase g).map
      (Prod.mkHom (homOfLE (show n ≤ n + 1 from Nat.le_succ n)) (𝟙 W.unop))).op z = _
  rw [hm]
  rfl

/-- The underlying map of the direct-image evaluation comparison, in quotient coordinates. -/
def directEvaluationUnderlying (n : ℕ) (N : coefficientSequenceModules l E T) :
    (modSets (quotientRing l E S n)).obj ((integralExceptionalLevel l E S n).obj
        ((coefficientSequenceEvaluation l E S n).obj
          ((pullbackTensorSequenceDirect l E g).obj N))) ⟶
      (proEtaleSheafDirectImage g (Type (u + 1))).obj
        ((modSets (quotientRing l E T n)).obj ((integralExceptionalLevel l E T n).obj
          ((coefficientSequenceEvaluation l E T n).obj N))) :=
  (modSets (quotientRing l E S n)).map ((integralExceptionalLevel l E S n).map
    ((pullbackTensorSequenceDirectEvaluation l E g n).hom.app N)) ≫
    (directLevelUnderlying l E g n ((coefficientSequenceEvaluation l E T n).obj N)).hom

/-- Direct image commutes with the underlying transitions of coordinate systems. -/
theorem directEvaluationUnderlying_transition (n : ℕ) (N : coefficientSequenceModules l E T) :
    coordinateSetTransition l E S ((pullbackTensorSequenceDirect l E g).obj N) n ≫
      directEvaluationUnderlying l E g n N =
    directEvaluationUnderlying l E g (n + 1) N ≫
      (proEtaleSheafDirectImage g (Type (u + 1))).map
        (coordinateSetTransition l E T N n) := by
  ext W z
  change (directEvaluationUnderlying l E g n N).hom.app W
      ((coordinateSetTransition l E S ((pullbackTensorSequenceDirect l E g).obj N) n).hom.app W z) =
    (coordinateSetTransition l E T N n).hom.app (op ((proEtaleBaseChange g).obj W.unop))
      ((directEvaluationUnderlying l E g (n + 1) N).hom.app W z)
  have e₁ := WeilConjectures.IntegralSystemRealization.direct_evaluation_sections l E g
    (n + 1) N W z
  have e₀ := WeilConjectures.IntegralSystemRealization.direct_evaluation_sections l E g n N W
    ((coordinateSetTransition l E S ((pullbackTensorSequenceDirect l E g).obj N) n).hom.app W z)
  have h₁ := setTransition_coordinates_apply l E S
    ((pullbackTensorSequenceDirect l E g).obj N) n W z
  have h₂ := setTransition_coordinates_apply l E T N n (op ((proEtaleBaseChange g).obj W.unop)) z
  have hmap := directPresheaf_map l E g N n W z
  refine (eq_of_heq e₀).trans ?_
  refine (h₁.trans hmap).trans ?_
  refine Eq.trans ?_
    (congrArg ((coordinateSetTransition l E T N n).hom.app _) (eq_of_heq e₁)).symm
  exact h₂.symm

/-- Morphisms of strict systems are determined by their levels. -/
theorem coefficientSystem_hom_ext {W : Scheme.{u}}
    {M N : SheafOfModules.CoefficientSystem (J := ProEt.topology W)
      (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E)}
    (f f' : M ⟶ N) (h : ∀ n, f.app n = f'.app n) : f = f' := by
  cases f
  cases f'
  congr 1
  funext n
  exact h n

/-- The level components of the counit of an ordinary image against sequence direct image. -/
def systemCounitApp (N : coefficientSequenceModules l E T) (n : ℕ) :
    (P.inverse.obj ((integralExceptionalCoordinates l E S).obj
        ((pullbackTensorSequenceDirect l E g).obj N))).level n ⟶
      ((integralExceptionalCoordinates l E T).obj N).level n :=
  (P.inverseEvaluation n).hom.app ((integralExceptionalCoordinates l E S).obj
      ((pullbackTensorSequenceDirect l E g).obj N)) ≫
    (P.lift n).modules.map ((integralExceptionalLevel l E S n).map
      ((pullbackTensorSequenceDirectEvaluation l E g n).hom.app N)) ≫
    levelCounit l E g P n ((coefficientSequenceEvaluation l E T n).obj N)

/-- The underlying set-sheaf map of a level component of the system counit. -/
theorem systemCounitApp_underlying (N : coefficientSequenceModules l E T) (n : ℕ) :
    (modSets (quotientRing l E T n)).map (systemCounitApp l E g P N n) =
      (ordinaryImageUnderlying P ((integralExceptionalCoordinates l E S).obj
          ((pullbackTensorSequenceDirect l E g).obj N)) n).hom ≫
        (proEtaleSheafInverseImage g (Type (u + 1))).map (directEvaluationUnderlying l E g n N) ≫
          (proEtaleSheafAdjunction g (Type (u + 1))).counit.app
            ((modSets (quotientRing l E T n)).obj ((integralExceptionalLevel l E T n).obj
              ((coefficientSequenceEvaluation l E T n).obj N))) := by
  have hμ : (modSets (quotientRing l E T n)).map ((P.lift n).modules.map
        ((integralExceptionalLevel l E S n).map
          ((pullbackTensorSequenceDirectEvaluation l E g n).hom.app N))) ≫
        (P.lift n).moduleUnderlying.hom.app ((integralExceptionalLevel l E S n).obj
          ((levelDirect l E g n).obj ((coefficientSequenceEvaluation l E T n).obj N))) =
      (P.lift n).moduleUnderlying.hom.app ((integralExceptionalLevel l E S n).obj
          ((coefficientSequenceEvaluation l E S n).obj
            ((pullbackTensorSequenceDirect l E g).obj N))) ≫
        (proEtaleSheafInverseImage g (Type (u + 1))).map ((modSets (quotientRing l E S n)).map
          ((integralExceptionalLevel l E S n).map
            ((pullbackTensorSequenceDirectEvaluation l E g n).hom.app N))) :=
    (P.lift n).moduleUnderlying.hom.naturality _
  rw [systemCounitApp, Functor.map_comp, Functor.map_comp, levelCounit_underlying]
  slice_lhs 2 3 => rw [hμ]
  simp only [ordinaryImageUnderlying, directEvaluationUnderlying, Iso.trans_hom,
    Functor.mapIso_hom, Iso.app_hom, Functor.map_comp, Category.assoc]
  rfl

/-- The level components of the system counit commute with all transitions. -/
theorem systemCounitApp_comm (N : coefficientSequenceModules l E T) (n : ℕ) :
    systemCounitApp l E g P N (n + 1) ≫
        ((integralExceptionalCoordinates l E T).obj N).transition n =
      (P.inverse.obj ((integralExceptionalCoordinates l E S).obj
          ((pullbackTensorSequenceDirect l E g).obj N))).transition n ≫
        (SheafOfModules.coefficientRestriction (J := ProEt.topology T)
          (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E)
          (Nat.le_succ n)).map (systemCounitApp l E g P N n) := by
  refine systemMap_comm_of_underlying _ _ (systemCounitApp l E g P N) (fun k ↦ ?_) n
  rw [systemCounitApp_underlying, systemCounitApp_underlying]
  have ht := ordinaryImageUnderlying_transition P ((integralExceptionalCoordinates l E S).obj
    ((pullbackTensorSequenceDirect l E g).obj N)) k
  have hd := directEvaluationUnderlying_transition l E g k N
  have hc := (proEtaleSheafAdjunction g (Type (u + 1))).counit.naturality
    (coordinateSetTransition l E T N k)
  dsimp only [Functor.comp_map, Functor.id_map] at hc
  simp only [coordinateSetTransition] at hd hc
  rw [reassoc_of% ht]
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc, hd, Functor.map_comp_assoc, hc]

/-- The counit of an ordinary image against sequence direct image, in quotient coordinates. -/
def systemCounit (N : coefficientSequenceModules l E T) :
    P.inverse.obj ((integralExceptionalCoordinates l E S).obj
        ((pullbackTensorSequenceDirect l E g).obj N)) ⟶
      (integralExceptionalCoordinates l E T).obj N where
  app := systemCounitApp l E g P N
  comm := systemCounitApp_comm l E g P N

/-- Naturality of the system counit. -/
theorem systemCounit_naturality {N N' : coefficientSequenceModules l E T} (f : N ⟶ N') :
    P.inverse.map ((integralExceptionalCoordinates l E S).map
        ((pullbackTensorSequenceDirect l E g).map f)) ≫ systemCounit l E g P N' =
      systemCounit l E g P N ≫ (integralExceptionalCoordinates l E T).map f := by
  apply coefficientSystem_hom_ext
  intro n
  have hi : (P.inverse.map ((integralExceptionalCoordinates l E S).map
        ((pullbackTensorSequenceDirect l E g).map f))).app n ≫
        (P.inverseEvaluation n).hom.app ((integralExceptionalCoordinates l E S).obj
          ((pullbackTensorSequenceDirect l E g).obj N')) =
      (P.inverseEvaluation n).hom.app ((integralExceptionalCoordinates l E S).obj
          ((pullbackTensorSequenceDirect l E g).obj N)) ≫
        (P.lift n).modules.map ((integralExceptionalLevel l E S n).map
          ((coefficientSequenceEvaluation l E S n).map
            ((pullbackTensorSequenceDirect l E g).map f))) :=
    (P.inverseEvaluation n).hom.naturality ((integralExceptionalCoordinates l E S).map
      ((pullbackTensorSequenceDirect l E g).map f))
  have hd := congrArg (fun k ↦ (P.lift n).modules.map ((integralExceptionalLevel l E S n).map k))
    ((pullbackTensorSequenceDirectEvaluation l E g n).hom.naturality f)
  simp only [Functor.comp_map, Functor.map_comp] at hd
  have hc := levelCounit_naturality l E g P n ((coefficientSequenceEvaluation l E T n).map f)
  change (P.inverse.map ((integralExceptionalCoordinates l E S).map
      ((pullbackTensorSequenceDirect l E g).map f))).app n ≫ systemCounitApp l E g P N' n =
    systemCounitApp l E g P N n ≫ (integralExceptionalLevel l E T n).map
      ((coefficientSequenceEvaluation l E T n).map f)
  rw [systemCounitApp, systemCounitApp, reassoc_of% hi, reassoc_of% hd]
  simp only [Category.assoc]
  exact congrArg (fun k ↦ _ ≫ _ ≫ k) hc

/-- The transpose of the system counit, comparing the two right adjoints. -/
def rightComparison :
    pullbackTensorSequenceDirect l E g ⋙ integralExceptionalCoordinates l E S ⟶
      integralExceptionalCoordinates l E T ⋙ P.rightSystem where
  app N := P.systemAdj.homEquiv _ _ (systemCounit l E g P N)
  naturality N N' f := by
    dsimp only [Functor.comp_obj, Functor.comp_map]
    rw [← Adjunction.homEquiv_naturality_left, systemCounit_naturality,
      Adjunction.homEquiv_naturality_right]

/-- Transposing the counit of a mapped morphism recovers the morphism. -/
private theorem homEquiv_map_counit {C D : Type*} [Category C] [Category D] {F : C ⥤ D}
    {G : D ⥤ C} (adj : F ⊣ G) {X : C} {Y : D} (d : X ⟶ G.obj Y) :
    adj.homEquiv X Y (F.map d ≫ adj.counit.app Y) = d := by
  rw [← Adjunction.homEquiv_counit, Equiv.apply_symm_apply]

/-- Every level of the comparison of right adjoints is invertible: on underlying set sheaves
it is the identity, by the transpose formula of the ordinary image. -/
theorem rightComparison_level_isIso (N : coefficientSequenceModules l E T) (n : ℕ) :
    IsIso ((SheafOfModules.coefficientEvaluation.{u + 1, u, u + 1} (J := ProEt.topology S)
      (O := integralExceptionalIntegers l E) (ell := integralExceptionalUniformizer l E) n).map
        ((rightComparison l E g P).app N)) := by
  have ht := P.systemTranspose ((integralExceptionalCoordinates l E S).obj
    ((pullbackTensorSequenceDirect l E g).obj N)) ((integralExceptionalCoordinates l E T).obj N)
    (systemCounit l E g P N) n
  let X := (integralExceptionalCoordinates l E S).obj ((pullbackTensorSequenceDirect l E g).obj N)
  let Y := (integralExceptionalCoordinates l E T).obj N
  let D := (P.lift n).modules.map ((integralExceptionalLevel l E S n).map
      ((pullbackTensorSequenceDirectEvaluation l E g n).hom.app N)) ≫
    levelCounit l E g P n ((coefficientSequenceEvaluation l E T n).obj N)
  have hf : (P.inverseEvaluation n).inv.app X ≫
      (SheafOfModules.coefficientEvaluation.{u + 1, u, u + 1} (J := ProEt.topology T)
        (O := integralExceptionalIntegers l E) (ell := integralExceptionalUniformizer l E) n).map
          (systemCounit l E g P N) = D := by
    change (P.inverseEvaluation n).inv.app X ≫ systemCounitApp l E g P N n = D
    rw [systemCounitApp, Iso.inv_hom_id_app_assoc]
  rw [hf] at ht
  have hμ : (P.lift n).moduleUnderlying.inv.app ((integralExceptionalLevel l E S n).obj
        ((coefficientSequenceEvaluation l E S n).obj
          ((pullbackTensorSequenceDirect l E g).obj N))) ≫
      (modSets (quotientRing l E T n)).map D =
      (proEtaleSheafInverseImage g (Type (u + 1))).map (directEvaluationUnderlying l E g n N) ≫
        (proEtaleSheafAdjunction g (Type (u + 1))).counit.app
          ((modSets (quotientRing l E T n)).obj (Y.level n)) := by
    have hn : (modSets (quotientRing l E T n)).map ((P.lift n).modules.map
          ((integralExceptionalLevel l E S n).map
            ((pullbackTensorSequenceDirectEvaluation l E g n).hom.app N))) ≫
          (P.lift n).moduleUnderlying.hom.app ((integralExceptionalLevel l E S n).obj
            ((levelDirect l E g n).obj ((coefficientSequenceEvaluation l E T n).obj N))) =
        (P.lift n).moduleUnderlying.hom.app ((integralExceptionalLevel l E S n).obj
            ((coefficientSequenceEvaluation l E S n).obj
              ((pullbackTensorSequenceDirect l E g).obj N))) ≫
          (proEtaleSheafInverseImage g (Type (u + 1))).map ((modSets (quotientRing l E S n)).map
            ((integralExceptionalLevel l E S n).map
              ((pullbackTensorSequenceDirectEvaluation l E g n).hom.app N))) :=
      (P.lift n).moduleUnderlying.hom.naturality _
    rw [Functor.map_comp, levelCounit_underlying]
    slice_lhs 2 3 => rw [hn]
    simp only [Category.assoc]
    rw [Iso.inv_hom_id_app_assoc]
    simp only [directEvaluationUnderlying, Functor.map_comp, Category.assoc]
    rfl
  have hU := P.levelTranspose n (X.level n) (Y.level n) D
  have hU' : (modSets (quotientRing l E S n)).map ((P.levelAdj n).homEquiv _ _ D) ≫
      (P.rightUnderlying n).hom.app (Y.level n) = directEvaluationUnderlying l E g n N := by
    refine hU.trans
      ((congrArg ((proEtaleSheafAdjunction g (Type (u + 1))).homEquiv _ _) hμ).trans ?_)
    exact homEquiv_map_counit _ _
  have : IsIso (directEvaluationUnderlying l E g n N) := by
    unfold directEvaluationUnderlying
    infer_instance
  rw [← hU'] at this
  have : IsIso ((modSets (quotientRing l E S n)).map ((P.levelAdj n).homEquiv _ _ D)) :=
    IsIso.of_isIso_comp_right _ ((P.rightUnderlying n).hom.app (Y.level n))
  have : IsIso ((P.levelAdj n).homEquiv _ _ D) :=
    isIso_of_reflects_iso _ (modSets (quotientRing l E S n))
  have hκ : IsIso ((SheafOfModules.coefficientEvaluation.{u + 1, u, u + 1} (J := ProEt.topology S)
      (O := integralExceptionalIntegers l E) (ell := integralExceptionalUniformizer l E) n).map
        (P.systemAdj.homEquiv X Y (systemCounit l E g P N)) ≫
      (P.rightEvaluation n).hom.app Y) := by
    rw [ht]
    exact this
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ ((P.rightEvaluation n).hom.app Y) _ hκ

/-- The comparison of right adjoints is invertible. -/
instance rightComparison_isIso : IsIso (rightComparison l E g P) := by
  have (N : coefficientSequenceModules l E T) : IsIso ((rightComparison l E g P).app N) := by
    have (n : ℕ) : IsIso (((rightComparison l E g P).app N).app n) :=
      rightComparison_level_isIso l E g P N n
    let e := WeilConjectures.coordinateSystemIso
      (fun n ↦ asIso (((rightComparison l E g P).app N).app n))
      (fun n ↦ ((rightComparison l E g P).app N).comm n)
    have he : (rightComparison l E g P).app N = e.hom :=
      coefficientSystem_hom_ext l E _ _ (fun n ↦ rfl)
    rw [he]
    infer_instance
  exact NatIso.isIso_of_isIso_app _

end Sections

/-- The comparison of the right adjoints, through the coordinate equivalences. -/
def rightBridge :
    (integralExceptionalCoordinates l E T).asEquivalence.inverse ⋙
        pullbackTensorSequenceDirect l E g ≅
      P.rightSystem ⋙ (integralExceptionalCoordinates l E S).asEquivalence.inverse :=
  Functor.isoWhiskerLeft (integralExceptionalCoordinates l E T).asEquivalence.inverse
      ((Functor.rightUnitor _).symm ≪≫
        Functor.isoWhiskerLeft _ (integralExceptionalCoordinates l E S).asEquivalence.unitIso ≪≫
        (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (asIso (rightComparison l E g P))
          (integralExceptionalCoordinates l E S).asEquivalence.inverse ≪≫
        Functor.associator _ _ _) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (integralExceptionalCoordinates l E T).asEquivalence.counitIso _ ≪≫
    Functor.leftUnitor _

/-- The ringed sequence-site inverse image agrees with the strict-system inverse image of an
ordinary pro-étale image, through the quotient coordinate change. -/
def ordinaryInverseBridge :
    integralExceptionalCoordinates l E S ⋙ P.inverse ≅
      pullbackTensorSequenceInverse l E g ⋙ integralExceptionalCoordinates l E T :=
  (conjugateIsoEquiv
    ((pullbackTensorSequenceAdjunction l E g).comp
      (integralExceptionalCoordinates l E T).asEquivalence.toAdjunction)
    ((integralExceptionalCoordinates l E S).asEquivalence.toAdjunction.comp P.systemAdj)).symm
    (rightBridge l E g P)

end Level

end WeilConjectures.ExceptionalIntegralReconstruction
