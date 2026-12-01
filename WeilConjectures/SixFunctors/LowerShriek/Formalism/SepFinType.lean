/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.SepFinType
public import WeilConjectures.SixFunctors.LowerShriek.Formalism.Composition

/-!
# Compact support formalisms on separated schemes of finite type over a field

A compact support formalism `F` (`AlgebraicGeometry.CompactSupportFormalism`) is indexed by all
schemes. Its restriction to the separated `k`-schemes of finite type
(`AlgebraicGeometry.CompactSupportFormalism.toSepFinType`) is an exchange formalism indexed by
`AlgebraicGeometry.SepFinType k`, the index category of the formalisms of bounded constructible
complexes (for instance
`ProEtale.CondensedRing.BoundedConstructiblePushforwardData.exchangeFormalism`), so that morphisms
of exchange formalisms (`CategoryTheory.ExchangeFormalism.Morphism`) can compare the two.

All the constructions of the restriction are those of `F` on the underlying schemes; this file
records these identifications, which hold by definition.
-/

@[expose] public section

universe w v u

open CategoryTheory

namespace AlgebraicGeometry

namespace SepFinType

variable {k : Type u} [Field k] {X Y S : SepFinType k}

/-- A triangle of factorizations of morphisms of separated `k`-schemes of finite type, read on
the underlying schemes. -/
noncomputable abbrev shriekTriangleLeft
    (T : ExchangeFormalism.ShriekTriangle SepFinType.openImmersion X Y S) :
    ExchangeFormalism.ShriekTriangle @IsOpenImmersion X.obj.left Y.obj.left S.obj.left where
  Z₁ := T.Z₁.obj.left
  Z₂ := T.Z₂.obj.left
  W := T.W.obj.left
  i₁ := T.i₁.hom.left
  p₁ := T.p₁.hom.left
  i₂ := T.i₂.hom.left
  p₂ := T.p₂.hom.left
  i := T.i.hom.left
  p := T.p.hom.left
  q := T.q.hom.left
  r := T.r.hom.left
  i_q := congrArg (fun f ↦ f.hom.left) T.i_q
  r_p := congrArg (fun f ↦ f.hom.left) T.r_p
  w := congrArg (fun f ↦ f.hom.left) T.w

end SepFinType

namespace CompactSupportFormalism

variable (F : CompactSupportFormalism.{w, v, u}) (k : Type u) [Field k]

/-- **The restriction of a compact support formalism to separated `k`-schemes of finite type**:
the exchange formalism indexed by `SepFinType k` whose categories, pullbacks, pushforwards and
extensions by zero are those of `F` on the underlying schemes. -/
noncomputable abbrev toSepFinType :
    ExchangeFormalism.{w, v} (SepFinType k) SepFinType.openImmersion where
  obj X := F.obj X.obj.left
  category X := F.category X.obj.left
  pb f := F.pb f.hom.left
  pbId X := F.pbId X.obj.left
  pbComp f g := F.pbComp f.hom.left g.hom.left
  pbComp_assoc f g h M := F.pbComp_assoc f.hom.left g.hom.left h.hom.left M
  pbId_comp f M := F.pbId_comp f.hom.left M
  pbComp_id f M := F.pbComp_id f.hom.left M
  pf f := F.pf f.hom.left
  adj f := F.adj f.hom.left
  sh j _ := F.sh j.hom.left
  shAdj j _ := F.shAdj j.hom.left

variable {k} {X Y Z U' U Z' S : SepFinType k}

/-- The `obj` datum of `CompactSupportFormalism.toSepFinType` is that of the underlying
formalism on schemes. -/
@[simp]
lemma toSepFinType_obj : (F.toSepFinType k).obj X = F.obj X.obj.left := rfl

/-- The `pb` datum of `CompactSupportFormalism.toSepFinType` is that of the underlying
formalism on schemes. -/
@[simp]
lemma toSepFinType_pb (f : X ⟶ Y) : (F.toSepFinType k).pb f = F.pb f.hom.left := rfl

/-- The `pf` datum of `CompactSupportFormalism.toSepFinType` is that of the underlying
formalism on schemes. -/
@[simp]
lemma toSepFinType_pf (f : X ⟶ Y) : (F.toSepFinType k).pf f = F.pf f.hom.left := rfl

/-- The `adj` datum of `CompactSupportFormalism.toSepFinType` is that of the underlying
formalism on schemes. -/
@[simp]
lemma toSepFinType_adj (f : X ⟶ Y) : (F.toSepFinType k).adj f = F.adj f.hom.left := rfl

/-- The `sh` datum of `CompactSupportFormalism.toSepFinType` is that of the underlying
formalism on schemes. -/
@[simp]
lemma toSepFinType_sh (j : X ⟶ Y) [Fact (SepFinType.openImmersion j)] :
    (F.toSepFinType k).sh j = F.sh j.hom.left := rfl

/-- The `shAdj` datum of `CompactSupportFormalism.toSepFinType` is that of the underlying
formalism on schemes. -/
@[simp]
lemma toSepFinType_shAdj (j : X ⟶ Y) [Fact (SepFinType.openImmersion j)] :
    (F.toSepFinType k).shAdj j = F.shAdj j.hom.left := rfl

/-- The `pbId` datum of `CompactSupportFormalism.toSepFinType` is that of the underlying
formalism on schemes. -/
lemma toSepFinType_pbId : (F.toSepFinType k).pbId X = F.pbId X.obj.left := rfl

/-- The `pbComp'` datum of `CompactSupportFormalism.toSepFinType` is that of the underlying
formalism on schemes. -/
lemma toSepFinType_pbComp' (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z) (w : f ≫ g = h) :
    (F.toSepFinType k).pbComp' f g h w =
      F.pbComp' f.hom.left g.hom.left h.hom.left (congrArg (fun f ↦ f.hom.left) w) := rfl

/-- The `pfComp'` datum of `CompactSupportFormalism.toSepFinType` is that of the underlying
formalism on schemes. -/
lemma toSepFinType_pfComp' (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z) (w : f ≫ g = h) :
    (F.toSepFinType k).pfComp' f g h w =
      F.pfComp' f.hom.left g.hom.left h.hom.left (congrArg (fun f ↦ f.hom.left) w) := rfl

/-- The `pfId` datum of `CompactSupportFormalism.toSepFinType` is that of the underlying
formalism on schemes. -/
lemma toSepFinType_pfId : (F.toSepFinType k).pfId X = F.pfId X.obj.left := rfl

/-- The `shId` datum of `CompactSupportFormalism.toSepFinType` is that of the underlying
formalism on schemes. -/
lemma toSepFinType_shId [Fact (SepFinType.openImmersion (𝟙 X))] :
    (F.toSepFinType k).shId X = F.shId X.obj.left := rfl

/-- The `shComp'` datum of `CompactSupportFormalism.toSepFinType` is that of the underlying
formalism on schemes. -/
lemma toSepFinType_shComp' (j₁ : X ⟶ Y) (j₂ : Y ⟶ Z) (j : X ⟶ Z)
    [Fact (SepFinType.openImmersion j₁)] [Fact (SepFinType.openImmersion j₂)]
    [Fact (SepFinType.openImmersion j)] (w : j₁ ≫ j₂ = j) :
    (F.toSepFinType k).shComp' j₁ j₂ j w =
      F.shComp' j₁.hom.left j₂.hom.left j.hom.left (congrArg (fun f ↦ f.hom.left) w) := rfl

/-- The `baseChange` datum of `CompactSupportFormalism.toSepFinType` is that of the underlying
formalism on schemes. -/
lemma toSepFinType_baseChange (t : U' ⟶ U) (l : U' ⟶ Z') (r : U ⟶ Z) (b : Z' ⟶ Z)
    [Fact (SepFinType.openImmersion l)] [Fact (SepFinType.openImmersion r)]
    (w : t ≫ r = l ≫ b) :
    (F.toSepFinType k).baseChange t l r b w =
      F.baseChange t.hom.left l.hom.left r.hom.left b.hom.left
        (congrArg (fun f ↦ f.hom.left) w) := rfl

/-- The `exchange` datum of `CompactSupportFormalism.toSepFinType` is that of the underlying
formalism on schemes. -/
lemma toSepFinType_exchange (t : U' ⟶ U) (l : U' ⟶ Z') (r : U ⟶ Z) (b : Z' ⟶ Z)
    [Fact (SepFinType.openImmersion l)] [Fact (SepFinType.openImmersion r)]
    (w : t ≫ r = l ≫ b) [IsIso ((F.toSepFinType k).baseChange t l r b w)] :
    haveI : IsIso (F.baseChange t.hom.left l.hom.left r.hom.left b.hom.left
        (congrArg (fun f ↦ f.hom.left) w)) := ‹_›
    (F.toSepFinType k).exchange t l r b w =
      F.exchange t.hom.left l.hom.left r.hom.left b.hom.left
        (congrArg (fun f ↦ f.hom.left) w) := rfl

/-- The `shriek` datum of `CompactSupportFormalism.toSepFinType` is that of the underlying
formalism on schemes. -/
lemma toSepFinType_shriek (i : X ⟶ Z) [Fact (SepFinType.openImmersion i)] (p : Z ⟶ Y) :
    (F.toSepFinType k).shriek i p = ExchangeFormalism.shriek F i.hom.left p.hom.left := rfl

/-- The `refinementComparison` datum of `CompactSupportFormalism.toSepFinType` is that of the
underlying formalism on schemes. -/
lemma toSepFinType_refinementComparison (i : X ⟶ Z) (p : Z ⟶ Y) (i₁ : X ⟶ U) (p₁ : U ⟶ Y)
    [Fact (SepFinType.openImmersion i)] [Fact (SepFinType.openImmersion i₁)] (r : Z ⟶ U)
    (w : 𝟙 X ≫ i₁ = i ≫ r) (hp : r ≫ p₁ = p)
    [IsIso ((F.toSepFinType k).baseChange (𝟙 X) i i₁ r w)] :
    haveI : IsIso (F.baseChange (𝟙 X.obj.left) i.hom.left i₁.hom.left r.hom.left
        (congrArg (fun f ↦ f.hom.left) w)) := ‹_›
    (F.toSepFinType k).refinementComparison i p i₁ p₁ r w hp =
      ExchangeFormalism.refinementComparison F i.hom.left p.hom.left i₁.hom.left p₁.hom.left
        r.hom.left (congrArg (fun f ↦ f.hom.left) w) (congrArg (fun f ↦ f.hom.left) hp) := rfl

/-- The `compIso` datum of `CompactSupportFormalism.toSepFinType` is that of the underlying
formalism on schemes. -/
lemma toSepFinType_compIso (T : ExchangeFormalism.ShriekTriangle SepFinType.openImmersion X Y S)
    [IsIso ((F.toSepFinType k).baseChange T.p₁ T.q T.i₂ T.r T.w)]
    [IsIso ((F.toSepFinType k).exchange T.p₁ T.q T.i₂ T.r T.w)] :
    haveI : IsIso (F.baseChange (SepFinType.shriekTriangleLeft T).p₁
        (SepFinType.shriekTriangleLeft T).q (SepFinType.shriekTriangleLeft T).i₂
        (SepFinType.shriekTriangleLeft T).r (SepFinType.shriekTriangleLeft T).w) := ‹_›
    haveI : IsIso (F.exchange (SepFinType.shriekTriangleLeft T).p₁
        (SepFinType.shriekTriangleLeft T).q (SepFinType.shriekTriangleLeft T).i₂
        (SepFinType.shriekTriangleLeft T).r (SepFinType.shriekTriangleLeft T).w) := ‹_›
    (F.toSepFinType k).compIso T = ExchangeFormalism.compIso F (SepFinType.shriekTriangleLeft T) :=
  rfl

end CompactSupportFormalism

end AlgebraicGeometry
