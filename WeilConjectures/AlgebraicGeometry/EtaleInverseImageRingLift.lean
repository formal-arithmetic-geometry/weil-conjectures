/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
public import Mathlib.Algebra.Category.Ring.Limits
public import WeilConjectures.AlgebraicGeometry.EtaleSheaves
import WeilConjectures.AlgebraicGeometry.EtaleInverseImageRingAdjunction
import Mathlib.CategoryTheory.Sites.CartesianMonoidal

/-!
# EtaleInverseImageRingLift

## References

* Stacks Project, Tag 00YV
-/

@[expose] public section

universe u
open CategoryTheory CategoryTheory.Limits
namespace AlgebraicGeometry

private local instance sheafTypesHasBinaryProduct.{uC, vC, w}
    {C : Type uC} [Category.{vC} C] (J : GrothendieckTopology C)
    (X Y : Sheaf J (Type w)) : HasBinaryProduct X Y :=
  have : HasBinaryProducts (Sheaf J (Type w)) := Sheaf.instHasLimitsOfShape
  HasLimitsOfShape.has_limit _

private noncomputable def ringAdd.{uC, vC, w} {C : Type uC} [Category.{vC} C]
    (J : GrothendieckTopology C) [J.HasSheafCompose (forget CommRingCat.{w})]
    (G : Sheaf J CommRingCat.{w}) :
    (sheafForget J |>.obj G) ⨯ (sheafForget J |>.obj G) ⟶ (sheafForget J |>.obj G) :=
  ⟨{ app := fun W ↦ ↾(fun x ↦ @Add.add (G.obj.obj W) inferInstance
       ((prod.fst : (sheafForget J |>.obj G) ⨯ (sheafForget J |>.obj G) ⟶
         (sheafForget J |>.obj G)).hom.app W x : G.obj.obj W)
       ((prod.snd : (sheafForget J |>.obj G) ⨯ (sheafForget J |>.obj G) ⟶
         (sheafForget J |>.obj G)).hom.app W x : G.obj.obj W))
     naturality := by
       intro W W' f
       ext x
       have hf := ConcreteCategory.congr_hom ((prod.fst : (sheafForget J |>.obj G) ⨯
         (sheafForget J |>.obj G) ⟶ (sheafForget J |>.obj G)).hom.naturality f) x
       have hs := ConcreteCategory.congr_hom ((prod.snd : (sheafForget J |>.obj G) ⨯
         (sheafForget J |>.obj G) ⟶ (sheafForget J |>.obj G)).hom.naturality f) x
       dsimp at hf hs ⊢
       rw [hf, hs]
       exact (G.obj.map f).hom.map_add _ _ |>.symm }⟩
private noncomputable def ringMul.{uC, vC, w} {C : Type uC} [Category.{vC} C]
    (J : GrothendieckTopology C) [J.HasSheafCompose (forget CommRingCat.{w})]
    (G : Sheaf J CommRingCat.{w}) :
    (sheafForget J |>.obj G) ⨯ (sheafForget J |>.obj G) ⟶ (sheafForget J |>.obj G) :=
  ⟨{ app := fun W ↦ ↾(fun x ↦ @Mul.mul (G.obj.obj W) inferInstance
       ((prod.fst : (sheafForget J |>.obj G) ⨯ (sheafForget J |>.obj G) ⟶
         (sheafForget J |>.obj G)).hom.app W x : G.obj.obj W)
       ((prod.snd : (sheafForget J |>.obj G) ⨯ (sheafForget J |>.obj G) ⟶
         (sheafForget J |>.obj G)).hom.app W x : G.obj.obj W))
     naturality := by
       intro W W' f
       ext x
       have hf := ConcreteCategory.congr_hom ((prod.fst : (sheafForget J |>.obj G) ⨯
         (sheafForget J |>.obj G) ⟶ (sheafForget J |>.obj G)).hom.naturality f) x
       have hs := ConcreteCategory.congr_hom ((prod.snd : (sheafForget J |>.obj G) ⨯
         (sheafForget J |>.obj G) ⟶ (sheafForget J |>.obj G)).hom.naturality f) x
       dsimp at hf hs ⊢
       rw [hf, hs]
       exact (G.obj.map f).hom.map_mul _ _ |>.symm }⟩
private def ringNeg.{uC, vC, w} {C : Type uC} [Category.{vC} C]
    (J : GrothendieckTopology C) [J.HasSheafCompose (forget CommRingCat.{w})]
    (G : Sheaf J CommRingCat.{w}) : (sheafForget J |>.obj G) ⟶ (sheafForget J |>.obj G) :=
  ⟨{ app := fun W ↦ ↾(fun x ↦ @Neg.neg (G.obj.obj W) inferInstance x)
     naturality := by
       intro W W' f
       ext x
       exact (G.obj.map f).hom.map_neg x |>.symm }⟩
private noncomputable def ringZero.{uC, vC, w} {C : Type uC} [Category.{vC} C]
    (J : GrothendieckTopology C) [J.HasSheafCompose (forget CommRingCat.{w})]
    (G : Sheaf J CommRingCat.{w}) : ⊤_ (Sheaf J (Type w)) ⟶ (sheafForget J |>.obj G) :=
  ⟨{ app := fun W ↦ ↾(fun _ ↦ (0 : G.obj.obj W))
     naturality := by
       intro W W' f
       ext x
       exact (G.obj.map f).hom.map_zero |>.symm }⟩
private noncomputable def ringOne.{uC, vC, w} {C : Type uC} [Category.{vC} C]
    (J : GrothendieckTopology C) [J.HasSheafCompose (forget CommRingCat.{w})]
    (G : Sheaf J CommRingCat.{w}) : ⊤_ (Sheaf J (Type w)) ⟶ (sheafForget J |>.obj G) :=
  ⟨{ app := fun W ↦ ↾(fun _ ↦ (1 : G.obj.obj W))
     naturality := by
       intro W W' f
       ext x
       exact (G.obj.map f).hom.map_one |>.symm }⟩

-- The exposed operation formulas require repeated reduction of the étale sheaf functors.
set_option backward.isDefEq.respectTransparency false in

/-- If the étale inverse image `f⁻¹` preserves finite limits, it lifts to sheaves of rings,
compatibly with the forgetful functors (Stacks, Tag 00YV). -/
theorem etaleInverseImageRingLift (U V : Scheme.{u}) (f : U ⟶ V)
    (hL : PreservesFiniteLimits (Scheme.etaleSetPullback f)) :
    let b := MorphismProperty.Over.pullback @Etale ⊤ f
    let L := Scheme.etaleSetPullback f
    let Rr := b.sheafPushforwardContinuous CommRingCat.{u + 1}
      (V.smallGrothendieckTopology @Etale) (U.smallGrothendieckTopology @Etale)
    let FrU := sheafForget (D := CommRingCat.{u + 1}) U.smallEtaleTopology
    let FrV := sheafForget (D := CommRingCat.{u + 1}) V.smallEtaleTopology
    let a := Functor.sheafPullbackConstruction.sheafAdjunctionContinuous b
      (Type (u + 1)) (V.smallGrothendieckTopology @Etale)
      (U.smallGrothendieckTopology @Etale)
    ∃ (Lr : Sheaf V.smallEtaleTopology CommRingCat.{u + 1} ⥤
          Sheaf U.smallEtaleTopology CommRingCat.{u + 1})
      (ar : Lr ⊣ Rr) (er : Lr ⋙ FrU ≅ FrV ⋙ L),
        (∀ (G : Sheaf V.smallEtaleTopology CommRingCat.{u + 1})
            (F : Sheaf U.smallEtaleTopology CommRingCat.{u + 1}) (h : Lr.obj G ⟶ F),
          FrV.map (ar.homEquiv G F h) =
            a.homEquiv (FrV.obj G) (FrU.obj F) (er.inv.app G ≫ FrU.map h)) ∧
        (∀ G : Sheaf V.smallEtaleTopology CommRingCat.{u + 1},
          ∃ (addV : (FrV.obj G) ⨯ (FrV.obj G) ⟶ (FrV.obj G))
            (addU : (FrU.obj (Lr.obj G)) ⨯ (FrU.obj (Lr.obj G)) ⟶ (FrU.obj (Lr.obj G)))
            (zeroV : ⊤_ (Sheaf V.smallEtaleTopology (Type (u + 1))) ⟶ (FrV.obj G))
            (zeroU : ⊤_ (Sheaf U.smallEtaleTopology (Type (u + 1))) ⟶ (FrU.obj (Lr.obj G)))
            (negV : (FrV.obj G) ⟶ (FrV.obj G))
            (negU : (FrU.obj (Lr.obj G)) ⟶ (FrU.obj (Lr.obj G)))
            (mulV : (FrV.obj G) ⨯ (FrV.obj G) ⟶ (FrV.obj G))
            (mulU : (FrU.obj (Lr.obj G)) ⨯ (FrU.obj (Lr.obj G)) ⟶ (FrU.obj (Lr.obj G)))
            (oneV : ⊤_ (Sheaf V.smallEtaleTopology (Type (u + 1))) ⟶ (FrV.obj G))
            (oneU : ⊤_ (Sheaf U.smallEtaleTopology (Type (u + 1))) ⟶ (FrU.obj (Lr.obj G))),
            (∀ (W : V.Etaleᵒᵖ) (x : ((FrV.obj G) ⨯ (FrV.obj G)).obj.obj W),
              addV.hom.app W x =
                (@Add.add (G.obj.obj W) inferInstance
                  ((prod.fst : (FrV.obj G) ⨯ (FrV.obj G) ⟶
                      (FrV.obj G)).hom.app W x : G.obj.obj W)
                  ((prod.snd :
                    (FrV.obj G) ⨯ (FrV.obj G) ⟶ (FrV.obj G)).hom.app W x :
                    G.obj.obj W))) ∧
            (∀ (W : U.Etaleᵒᵖ) (x : ((FrU.obj (Lr.obj G)) ⨯ (FrU.obj (Lr.obj G))).obj.obj W),
              addU.hom.app W x =
                (@Add.add ((Lr.obj G).obj.obj W) inferInstance
                  ((prod.fst :
                    (FrU.obj (Lr.obj G)) ⨯ (FrU.obj (Lr.obj G)) ⟶
                      (FrU.obj (Lr.obj G))).hom.app W x :
                    (Lr.obj G).obj.obj W)
                  ((prod.snd :
                    (FrU.obj (Lr.obj G)) ⨯ (FrU.obj (Lr.obj G)) ⟶
                      (FrU.obj (Lr.obj G))).hom.app W x :
                    (Lr.obj G).obj.obj W))) ∧
            L.map addV = prodComparison L (FrV.obj G) (FrV.obj G) ≫
              prod.map (er.inv.app G) (er.inv.app G) ≫ addU ≫ er.hom.app G ∧
            (∀ (W : V.Etaleᵒᵖ)
                (x : (⊤_ (Sheaf V.smallEtaleTopology (Type (u + 1)))).obj.obj W),
              zeroV.hom.app W x = (0 : G.obj.obj W)) ∧
            (∀ (W : U.Etaleᵒᵖ)
                (x : (⊤_ (Sheaf U.smallEtaleTopology (Type (u + 1)))).obj.obj W),
              zeroU.hom.app W x = (0 : (Lr.obj G).obj.obj W)) ∧
            L.map zeroV = terminal.from _ ≫ zeroU ≫ er.hom.app G ∧
            (∀ (W : V.Etaleᵒᵖ) (x : (FrV.obj G).obj.obj W),
              negV.hom.app W x = @Neg.neg (G.obj.obj W) inferInstance x) ∧
            (∀ (W : U.Etaleᵒᵖ) (x : (FrU.obj (Lr.obj G)).obj.obj W),
              negU.hom.app W x = @Neg.neg ((Lr.obj G).obj.obj W) inferInstance x) ∧
            L.map negV = er.inv.app G ≫ negU ≫ er.hom.app G ∧
            (∀ (W : V.Etaleᵒᵖ) (x : ((FrV.obj G) ⨯ (FrV.obj G)).obj.obj W),
              mulV.hom.app W x =
                (@Mul.mul (G.obj.obj W) inferInstance
                  ((prod.fst : (FrV.obj G) ⨯ (FrV.obj G) ⟶
                      (FrV.obj G)).hom.app W x : G.obj.obj W)
                  ((prod.snd :
                    (FrV.obj G) ⨯ (FrV.obj G) ⟶ (FrV.obj G)).hom.app W x :
                    G.obj.obj W))) ∧
            (∀ (W : U.Etaleᵒᵖ) (x : ((FrU.obj (Lr.obj G)) ⨯ (FrU.obj (Lr.obj G))).obj.obj W),
              mulU.hom.app W x =
                (@Mul.mul ((Lr.obj G).obj.obj W) inferInstance
                  ((prod.fst :
                    (FrU.obj (Lr.obj G)) ⨯ (FrU.obj (Lr.obj G)) ⟶
                      (FrU.obj (Lr.obj G))).hom.app W x :
                    (Lr.obj G).obj.obj W)
                  ((prod.snd :
                    (FrU.obj (Lr.obj G)) ⨯ (FrU.obj (Lr.obj G)) ⟶
                      (FrU.obj (Lr.obj G))).hom.app W x :
                    (Lr.obj G).obj.obj W))) ∧
            L.map mulV = prodComparison L (FrV.obj G) (FrV.obj G) ≫
              prod.map (er.inv.app G) (er.inv.app G) ≫ mulU ≫ er.hom.app G ∧
            (∀ (W : V.Etaleᵒᵖ)
                (x : (⊤_ (Sheaf V.smallEtaleTopology (Type (u + 1)))).obj.obj W),
              oneV.hom.app W x = (1 : G.obj.obj W)) ∧
            (∀ (W : U.Etaleᵒᵖ)
                (x : (⊤_ (Sheaf U.smallEtaleTopology (Type (u + 1)))).obj.obj W),
              oneU.hom.app W x = (1 : (Lr.obj G).obj.obj W)) ∧
            L.map oneV = terminal.from _ ≫ oneU ≫ er.hom.app G) := by
  obtain ⟨Lr, ar, er, hr⟩ := etaleInverseImageRingAdjunction U V f hL
  refine ⟨Lr, ar, er, hr, ?_⟩
  intro G
  let b := MorphismProperty.Over.pullback @Etale ⊤ f
  let L := Scheme.etaleSetPullback f
  let a := Functor.sheafPullbackConstruction.sheafAdjunctionContinuous b
    (Type (u + 1)) (V.smallGrothendieckTopology @Etale)
    (U.smallGrothendieckTopology @Etale)
  let R := b.sheafPushforwardContinuous (Type (u + 1))
    (V.smallGrothendieckTopology @Etale) (U.smallGrothendieckTopology @Etale)
  have hη := hr G (Lr.obj G) (𝟙 _)
  rw [ar.homEquiv_id, a.homEquiv_apply] at hη
  change (sheafForget V.smallEtaleTopology).map (ar.unit.app G) =
    a.unit.app ((sheafForget V.smallEtaleTopology).obj G) ≫
      (b.sheafPushforwardContinuous (Type (u + 1))
        (V.smallGrothendieckTopology @Etale) (U.smallGrothendieckTopology @Etale)).map
        (er.inv.app G) at hη
  let X := (sheafForget V.smallEtaleTopology).obj G
  let Y := (sheafForget U.smallEtaleTopology).obj (Lr.obj G)
  let q : L.obj (X ⨯ X) ⟶ Y ⨯ Y :=
    prodComparison L X X ≫ prod.map (er.inv.app G) (er.inv.app G)
  let t : X ⨯ X ⟶ R.obj (Y ⨯ Y) := a.unit.app (X ⨯ X) ≫ R.map q
  have ht (p : X ⨯ X ⟶ X) (p' : Y ⨯ Y ⟶ Y)
      (hp : q ≫ p' = L.map p ≫ er.inv.app G) :
      t ≫ R.map p' = p ≫ (sheafForget V.smallEtaleTopology).map (ar.unit.app G) := by
    dsimp only [t]
    have hn : a.unit.app (X ⨯ X) ≫ R.map (L.map p) = p ≫ a.unit.app X :=
      a.unit_naturality p
    rw [Category.assoc, ← R.map_comp, hp, R.map_comp, ← Category.assoc, hn,
      Category.assoc, ← hη]
  have hf := ht prod.fst prod.fst (by
    dsimp only [q]
    rw [Category.assoc, prod.map_fst, ← Category.assoc, prodComparison_fst])
  have hs := ht prod.snd prod.snd (by
    dsimp only [q]
    rw [Category.assoc, prod.map_snd, ← Category.assoc, prodComparison_snd])
  have key {P : Sheaf V.smallEtaleTopology (Type (u + 1))} (opV : P ⟶ X) (m : L.obj P ⟶ Y)
      (h : opV ≫ (sheafForget V.smallEtaleTopology).map (ar.unit.app G) =
        a.unit.app P ≫ R.map m) :
      L.map opV = m ≫ er.hom.app G := by
    apply (cancel_mono (er.inv.app G)).1
    simp only [Category.assoc, er.hom_inv_id_app]
    apply (a.homEquiv _ _).injective
    change a.unit.app P ≫ R.map (L.map opV ≫ er.inv.app G) = a.unit.app P ≫ R.map m
    have hn : a.unit.app P ≫ R.map (L.map opV) = opV ≫ a.unit.app X := a.unit_naturality opV
    rw [R.map_comp, ← Category.assoc, hn, Category.assoc, ← hη]
    exact h
  have hfs (W : V.Etaleᵒᵖ) (x : (X ⨯ X).obj.obj W) :
      (prod.fst : Y ⨯ Y ⟶ Y).hom.app (b.op.obj W) (t.hom.app W x) =
        (ar.unit.app G).hom.app W ((prod.fst : X ⨯ X ⟶ X).hom.app W x) ∧
      (prod.snd : Y ⨯ Y ⟶ Y).hom.app (b.op.obj W) (t.hom.app W x) =
        (ar.unit.app G).hom.app W ((prod.snd : X ⨯ X ⟶ X).hom.app W x) :=
    ⟨types_congr_hom (congrArg (fun k : X ⨯ X ⟶ R.obj Y ↦ k.hom.app W) hf) x,
      types_congr_hom (congrArg (fun k : X ⨯ X ⟶ R.obj Y ↦ k.hom.app W) hs) x⟩
  refine ⟨ringAdd _ G, ringAdd _ (Lr.obj G), ringZero _ G,
    ringZero _ (Lr.obj G), ringNeg _ G, ringNeg _ (Lr.obj G),
    ringMul _ G, ringMul _ (Lr.obj G), ringOne _ G, ringOne _ (Lr.obj G),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try (intros; rfl)
  · simp only [← Category.assoc]
    refine key _ _ ?_
    rw [R.map_comp, ← Category.assoc]
    change ringAdd _ G ≫ (sheafForget V.smallEtaleTopology).map (ar.unit.app G) =
      t ≫ R.map (ringAdd _ (Lr.obj G))
    ext W x
    change (ar.unit.app G).hom.app W
        (@Add.add (G.obj.obj W) inferInstance
          ((prod.fst : X ⨯ X ⟶ X).hom.app W x)
          ((prod.snd : X ⨯ X ⟶ X).hom.app W x)) =
      @Add.add ((Lr.obj G).obj.obj (b.op.obj W)) inferInstance
        ((prod.fst : Y ⨯ Y ⟶ Y).hom.app (b.op.obj W) (t.hom.app W x))
        ((prod.snd : Y ⨯ Y ⟶ Y).hom.app (b.op.obj W) (t.hom.app W x))
    rw [(hfs W x).1, (hfs W x).2]
    exact ((ar.unit.app G).hom.app W).hom.map_add _ _
  · simp only [← Category.assoc]
    refine key _ _ ?_
    ext W x
    exact ((ar.unit.app G).hom.app W).hom.map_zero
  · simp only [← Category.assoc]
    refine key _ _ ?_
    rw [R.map_comp, ← Category.assoc, ← hη]
    ext W x
    exact ((ar.unit.app G).hom.app W).hom.map_neg x
  · simp only [← Category.assoc]
    refine key _ _ ?_
    rw [R.map_comp, ← Category.assoc]
    change ringMul _ G ≫ (sheafForget V.smallEtaleTopology).map (ar.unit.app G) =
      t ≫ R.map (ringMul _ (Lr.obj G))
    ext W x
    change (ar.unit.app G).hom.app W
        (@Mul.mul (G.obj.obj W) inferInstance
          ((prod.fst : X ⨯ X ⟶ X).hom.app W x)
          ((prod.snd : X ⨯ X ⟶ X).hom.app W x)) =
      @Mul.mul ((Lr.obj G).obj.obj (b.op.obj W)) inferInstance
        ((prod.fst : Y ⨯ Y ⟶ Y).hom.app (b.op.obj W) (t.hom.app W x))
        ((prod.snd : Y ⨯ Y ⟶ Y).hom.app (b.op.obj W) (t.hom.app W x))
    rw [(hfs W x).1, (hfs W x).2]
    exact ((ar.unit.app G).hom.app W).hom.map_mul _ _
  · simp only [← Category.assoc]
    refine key _ _ ?_
    ext W x
    exact ((ar.unit.app G).hom.app W).hom.map_one

end AlgebraicGeometry
