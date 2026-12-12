/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityKernelUnitEtaleComparison
public import WeilConjectures.AlgebraicGeometry.Etale.Origin.EtaleOriginFiniteTorComparison
public import WeilConjectures.SixFunctors.Etale.Derived.SmoothDuality.ProjectiveLineDiagonalClass
public import WeilConjectures.SixFunctors.Etale.Derived.SmoothDuality.ProjectiveLineAdjunction
public import WeilConjectures.CategoryTheory.Adjunction.LeftAdjointUnitTransfer
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.EtaleLowerShriekCompactification
public import WeilConjectures.AlgebraicGeometry.Etale.Origin.EtaleOriginBaseChangeComparison

/-!
# Level kernel units of the projective line from étale diagonal classes

Let `q : P = ℙ¹_S ⟶ S` be the projective line, `W = P ×_S P` with projections `a, b : W ⟶ P` and
diagonal `Δ`. Let `κn` be a level `n` diagonal kernel of `P`, and suppose that it is the
comparison `C` from étale to pro-étale constant coefficients of the kernel of an étale diagonal
class `c : Δ_* Λ ⟶ a^* q^* Λ(1)[2]` (`AlgebraicGeometry.Etale.IsProjectiveLineDiagonalClass`):
the two agree through the comparison of the targets `a_*(a^* q^* Λ(1)[2] ⊗ N) ≅ (a_* N)(1)[2]`
given by the projection formula and a comparison of the Tate twists. Then the level `n` kernel
units of `κn` are universal arrows: they are the comparisons of the units of the étale adjunction
`Rq_! ⊣ Lq^*(1)[2]` given by `c`.

## Main definitions

* `AlgebraicGeometry.ProEtale.SpTowerCalculus.levelKernelTargetComparison`: the comparison
  `C (a_*(a^* q^* Λ(1)[2] ⊗ N)) ⟶ (a_* C N)(1)[2]`.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.IsEtaleClassLevelKernel`: a level `n` diagonal
  kernel is the comparison of the kernel of an étale diagonal class.

## Main statements

* `AlgebraicGeometry.ProEtale.SpTowerCalculus.levelKernelPreUnit_comp_inv_eq_of_isDiagonalClass`:
  the level `n` kernel unit at `C M` is the comparison of the étale unit at `M`.
* `SpTowerCalculus.bijective_levelKernelPreUnit_of_isEtaleClassLevelKernel`:
  the level `n` kernel unit of a level kernel given by an étale diagonal class is a universal
  arrow.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.exists_towerDiagonalKernel_etaleClass_projectiveLine`:
  there is a diagonal kernel on towers whose levels are given by étale diagonal classes.

## Implementation details

The level `n` kernel pre-unit at `C M` is computed in three steps. The level identification
`AlgebraicGeometry.ProEtale.SpTowerCalculus.levelKernelPreUnit_comp_projectiveLine` writes it
through the étale kernel unit of `c`. The étale kernel unit is the unit of the étale adjunction
`Rq_! ⊣ Lq^*(1)[2]` of `c`
(`AlgebraicGeometry.Etale.exists_projectiveLineAdjunction_of_isDiagonalClass_unit`) followed by
the projection formula and the base change map along `a`. The comparison `C` carries the étale
base change map to the level one
(`AlgebraicGeometry.ProEtale.map_kernelBaseChange_comp_pushforward`). The universal property is
then transported along the comparison, which is an equivalence on constructible complexes of
finite Tor dimension (`CategoryTheory.Adjunction.bijective_comp_map_of_comparison`).

The diagram chases are proved for abstract functors and instantiated with `transport_exact`:
rewriting directly in the derived categories makes the kernel time out. The statements are
spelled so that both sides of each transported equation have syntactically equal types.

## TODO

Prove `exists_towerDiagonalKernel_etaleClass_projectiveLine`. The intended kernel is the action
of the tower diagonal class (`AlgebraicGeometry.ProEtale.SpTowerClasses.Diagonal`, which exists by
`AlgebraicGeometry.ProEtale.SpTowerClasses.nonempty_diagonal`) followed by the projection formula
along `a`. At level `n` its class is the comparison of the Kummer class of the diagonal, whose
two integrals are `1` (`AlgebraicGeometry.Etale.finiteP1DiagonalClass_integral`).
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped CategoryTheory.Functor

-- As in `WeilConjectures.SixFunctors.Etale.Derived.SmoothDuality.ProjectiveLineKernelAssembly`.
attribute [local instance high] SymmetricCategory.toBraidedCategory

attribute [local instance 20000] AlgebraicGeometry.Etale.sheafBraidedCategory

attribute [-instance] CategoryTheory.sheafToPresheaf_isRightAdjoint ModuleCat.hasColimitsOfShape
  ModuleCat.hasColimitsOfSize

attribute [local instance] AlgebraicGeometry.Etale.leftDerivedUpperStarMonoidal
  _root_.DerivedCategory.braidedCategory'

-- Reuse the inherited coefficient-universe sheafification, as `levelDiagonalUnitTail` does.
attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall

namespace CategoryTheory

/-- Let `u = k ≫ (T ◁ bc ≫ p)⁻¹ ≫ T ◁ n' ≫ θ ▷ X ≫ τ⁻¹` for isomorphisms `θ : T ≅ Λ₂` and
`τ : Ts ≅ Λ₂ ⊗ -`, where `n'` is a right inverse of `n`. Then
`k ≫ p⁻¹ ≫ θ ▷ Y ≫ τ⁻¹ = u ≫ Ts (n ≫ bc)`. -/
lemma comp_inv_whiskerRight_comp_eq {D₀ D : Type*} [Category* D₀] [Category* D]
    [MonoidalCategory D] {T Λ₂ M Y Z : D} {X₀ X₀' : D₀} (Fq : D₀ ⥤ D) (Ts : D ⥤ D)
    (tsI : Ts ≅ (curriedTensor D).obj Λ₂) (θ : T ≅ Λ₂) (n : X₀ ⟶ X₀') (n' : X₀' ⟶ X₀)
    (hn : n' ≫ n = 𝟙 X₀') (bc : Fq.obj X₀' ⟶ Y) [IsIso bc] (p : T ⊗ Y ⟶ Z) [IsIso p]
    (k : M ⟶ Z) (u : M ⟶ (Fq ⋙ Ts).obj X₀)
    (hu : u = (k ≫ inv (T ◁ bc ≫ p)) ≫ (Fq ⋙ tensorLeft T).map n' ≫
      ((curriedTensor D).map θ.hom).app (Fq.obj X₀) ≫
        (Functor.isoWhiskerLeft Fq tsI).inv.app X₀) :
    k ≫ inv p ≫ θ.hom ▷ Y ≫ tsI.inv.app Y = u ≫ Ts.map (Fq.map n ≫ bc) := by
  have hn : Fq.map n' ≫ Fq.map n = 𝟙 _ := by rw [← Fq.map_comp, hn, Fq.map_id]
  have hn₁ := tsI.inv.naturality (Fq.map n ≫ bc)
  dsimp at hn₁ hu
  rw [hu]
  simp only [Category.assoc]
  rw [← hn₁, whisker_exchange_assoc, ← whiskerLeft_comp_assoc, reassoc_of% hn, IsIso.inv_comp,
    Category.assoc, ← whisker_exchange_assoc, IsIso.inv_hom_id_assoc]

/-- Abstract form of the comparison of a level kernel unit with an étale unit: if
`pre ≫ L g = ω ≫ C (d ≫ k) ≫ C χ₀ ≫ ζ ≫ L π` with `k ≫ χ₀ = u ≫ Ts x`, and
`C x ≫ π ≫ g⁻¹ = φ ≫ qχ ≫ R`, then `pre ≫ (L R)⁻¹ = ω ≫ C d ≫ C u ≫ ζ ≫ L φ ≫ L qχ`. -/
lemma comp_inv_map_eq_of_comparison {𝒟 ℰ : Type*} [Category* 𝒟] [Category* ℰ] (C : 𝒟 ⥤ ℰ)
    (L : ℰ ⥤ ℰ) (Ts : 𝒟 ⥤ 𝒟) (ζ : Ts ⋙ C ⟶ C ⋙ L) {K Y Y' Z₁ Z₂ : ℰ} {M₀ M X A₁ A₂ : 𝒟}
    (pre : K ⟶ L.obj Y) {K₁ K₂ : ℰ} (ω₁ : K ⟶ K₁) (ω₂ : K₁ ⟶ K₂) (ω₃ : K₂ ⟶ C.obj M₀)
    (d : M₀ ⟶ M) (kU : M ⟶ A₁) (u : M ⟶ Ts.obj X)
    (χ₀ : A₁ ⟶ Ts.obj A₂) (x : X ⟶ A₂) (hE : kU ≫ χ₀ = u ≫ Ts.map x) (πa : C.obj A₂ ⟶ Y')
    (g : Y ⟶ Y') (g' : Y' ⟶ Y) (hg : g ≫ g' = 𝟙 Y)
    (τY : C.obj A₁ ⟶ L.obj Y') (h₁ : pre ≫ L.map g = ω₁ ≫ ω₂ ≫ ω₃ ≫ C.map (d ≫ kU) ≫ τY)
    (hτ : τY = C.map χ₀ ≫ ζ.app A₂ ≫ L.map πa)
    (φ : C.obj X ⟶ Z₁) (qχ : Z₁ ⟶ Z₂) (R : Z₂ ⟶ Y) (hH : C.map x ≫ πa ≫ g' = φ ≫ qχ ≫ R)
    (ρ : L.obj Z₂ ⟶ L.obj Y) (hρ : ρ = L.map R) [IsIso ρ] :
    pre ≫ inv ρ = ((ω₁ ≫ ω₂ ≫ ω₃) ≫ C.map d) ≫ C.map u ≫ (ζ.app X ≫ L.map φ) ≫ L.map qχ := by
  subst hρ hτ
  rw [IsIso.comp_inv_eq]
  have hn := ζ.naturality x
  dsimp at hn
  have hpre : pre = (pre ≫ L.map g) ≫ L.map g' := by
    rw [Category.assoc, ← L.map_comp, hg, L.map_id, Category.comp_id]
  rw [hpre, h₁]
  simp only [Category.assoc, C.map_comp]
  rw [← C.map_comp_assoc kU χ₀, hE, C.map_comp_assoc, reassoc_of% hn]
  simp only [← L.map_comp]
  rw [hH]

/-- Abstract form of the comparison of base change maps along a transport `e = q`: if `C` carries
`bc` to `bc'` through `φ` and the transports `E`, then `C (Lq ν ≫ bc) ≫ π ≫ φ_b ≫ H t` is
`φ ≫ Fq (CS ν ≫ π_q ≫ Q t) ≫ E ≫ bc'`. -/
lemma map_comp_comp_eq_of_baseChange {𝒟S 𝒟P ℰS ℰP : Type*} [Category* 𝒟S] [Category* 𝒟P]
    [Category* ℰS] [Category* ℰP] (C : 𝒟P ⥤ ℰP) (CS : 𝒟S ⥤ ℰS) (Lq : 𝒟S ⥤ 𝒟P)
    (Fq Fe : ℰS ⥤ ℰP) (Q : ℰP ⥤ ℰS) (Hb : ℰP ⥤ ℰP) (φq : Lq ⋙ C ≅ CS ⋙ Fq) (Eqe : Fq ⟶ Fe)
    (Eeq : Fe ⟶ Fq) (hE : ∀ X, Eqe.app X ≫ Eeq.app X = 𝟙 _) (bc' : Q ⋙ Fe ⟶ Hb)
    {M₁ M₂ : 𝒟S} {B : 𝒟P} {Y K₀ V : ℰP} (ν : M₁ ⟶ M₂) (bc : Lq.obj M₂ ⟶ B)
    (πa : C.obj B ⟶ Y) (φbi : Hb.obj K₀ ⟶ Y) (φbh : Y ⟶ Hb.obj K₀) (hφ : φbi ≫ φbh = 𝟙 _)
    (πq : CS.obj M₂ ⟶ Q.obj K₀) (t : K₀ ⟶ V)
    (hBC : (Functor.whiskerLeft CS Eeq ≫ φq.inv).app M₂ ≫ C.map bc ≫ πa =
      Fe.map πq ≫ bc'.app K₀ ≫ φbi) :
    C.map (Lq.map ν ≫ bc) ≫ πa ≫ φbh ≫ Hb.map t =
      φq.hom.app M₁ ≫ Fq.map (CS.map ν ≫ πq ≫ Q.map t) ≫ Eqe.app (Q.obj V) ≫ bc'.app V := by
  have h₁ : C.map bc ≫ πa = φq.hom.app M₂ ≫ Eqe.app _ ≫ Fe.map πq ≫ bc'.app K₀ ≫ φbi := by
    rw [NatTrans.comp_app, Functor.whiskerLeft_app, Category.assoc] at hBC
    rw [← hBC, reassoc_of% (hE _), Iso.hom_inv_id_app_assoc]
  have nφ := φq.hom.naturality ν
  have nE := Eqe.naturality (CS.map ν ≫ πq ≫ Q.map t)
  have nb := bc'.naturality t
  dsimp at nφ nE nb
  rw [C.map_comp_assoc, reassoc_of% h₁, reassoc_of% hφ, ← nb, reassoc_of% nφ,
    reassoc_of% nE]
  simp [Fe.map_comp]

/-- `B (A e ≫ f⁻¹) ≫ B f ≫ B (A e⁻¹) = 𝟙` for isomorphisms `e` and `f`. -/
lemma map_comp_map_comp_eq_id {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (A : C ⥤ D) (B : D ⥤ E) {X X' : C} {Y : D} (e : X ⟶ X') (e' : X' ⟶ X)
    (he : e ≫ e' = 𝟙 X) (f : Y ⟶ A.obj X') (f' : A.obj X' ⟶ Y) (hf : f' ≫ f = 𝟙 _) :
    B.map (A.map e ≫ f') ≫ B.map f ≫ (A ⋙ B).map e' = 𝟙 _ := by
  rw [Functor.comp_map, ← B.map_comp, ← B.map_comp, Category.assoc, reassoc_of% hf,
    ← A.map_comp, he, A.map_id, B.map_id]

/-- Let `i : K ≅ K'`, and let `p : K ⟶ Y`, `p' : K' ⟶ Y'` and isomorphisms
`r : G (F K) ⟶ Y`, `r' : G (F K') ⟶ Y'` be compatible with `i` through an isomorphism
`h : Y ⟶ Y'`. If `β ↦ p' ≫ r'⁻¹ ≫ G β` is bijective, then so is `β ↦ p ≫ r⁻¹ ≫ G β`. -/
lemma bijective_comp_inv_comp_map_of_iso {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D}
    {G : D ⥤ C} {K K' Y Y' : C} (i : K ≅ K') (p : K ⟶ Y) (p' : K' ⟶ Y')
    (r : G.obj (F.obj K) ⟶ Y) (r' : G.obj (F.obj K') ⟶ Y') [IsIso r] [IsIso r'] (h : Y ⟶ Y')
    [IsIso h] (hp : p ≫ h = i.hom ≫ p') (hr : G.map (F.map i.hom) ≫ r' = r ≫ h) (N : D)
    (hb : Function.Bijective fun β : F.obj K' ⟶ N ↦ p' ≫ inv r' ≫ G.map β) :
    Function.Bijective fun β : F.obj K ⟶ N ↦ p ≫ inv r ≫ G.map β := by
  have h₁ : inv r = h ≫ inv r' ≫ G.map (F.map i.inv) := by
    rw [IsIso.inv_eq_of_hom_inv_id]
    rw [← reassoc_of% hr, IsIso.hom_inv_id_assoc, ← G.map_comp, ← F.map_comp,
      Iso.hom_inv_id, F.map_id, G.map_id]
  have key : (fun β : F.obj K ⟶ N ↦ p ≫ inv r ≫ G.map β) =
      (fun x ↦ i.hom ≫ x) ∘ (fun β : F.obj K' ⟶ N ↦ p' ≫ inv r' ≫ G.map β) ∘
        (fun β ↦ F.map i.inv ≫ β) := by
    funext β
    simp only [Function.comp_apply, G.map_comp, h₁, Category.assoc]
    rw [reassoc_of% hp]
  rw [key]
  refine Function.Bijective.comp ?_ (hb.comp ?_)
  · exact ⟨fun x y hxy ↦ by simpa using hxy, fun y ↦ ⟨i.inv ≫ y, by simp⟩⟩
  · refine ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨F.map i.hom ≫ y, by simp [← F.map_comp_assoc]⟩⟩
    simpa [← F.map_comp_assoc] using congrArg (F.map i.hom ≫ ·) hxy

end CategoryTheory

namespace AlgebraicGeometry.ProEtale.SpTowerCalculus

open Scheme

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E] (S : Scheme.{u})

set_option hygiene false in
/-- The projective line `P = ℙ¹_S`. -/
local notation "𝐏" => ℙ(Option (ULift.{u} (Fin 1)); S)

set_option hygiene false in
/-- The compactification `(𝟙, ℙ¹_S ⟶ S)` of the projective line. -/
local notation "𝐜" => projectiveLineCompactification S

set_option hygiene false in
/-- The fibre product `W = P ×_S P` of the projective line. -/
local notation "𝐖" => pullback (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)

set_option hygiene false in
/-- The étale coefficient ring `O_E/ℓ^{n+1}`. -/
local notation "𝚲" => ULift.{u + 1, u} (SpTowerShriek.R l E n)

set_option hygiene false in
/-- The étale coefficient category of finite `O_E/ℓ^{n+1}`-modules. -/
local notation "𝐌ₙ" => ModuleCat.{u + 1} 𝚲

/-- The comparison `C` from étale to pro-étale constant coefficients is bijective on maps between
constructible complexes of finite Tor dimension. -/
theorem bijective_map_finiteCoefficientIntrinsicDerivedComparison (X : Scheme.{u}) (A : Type u)
    [CommRing A] [Finite A]
    {K M : FiniteCoefficientEtaleDerivedCategory X (ULift.{u + 1, u} A)}
    (hK : Etale.DerivedCategory.constructibleFiniteTor (ModuleCat.{u + 1} (ULift.{u + 1, u} A))
      X K)
    (hM : Etale.DerivedCategory.constructibleFiniteTor (ModuleCat.{u + 1} (ULift.{u + 1, u} A))
      X M) :
    Function.Bijective ((finiteCoefficientIntrinsicDerivedComparison X A).map :
      (K ⟶ M) → _) := by
  have h := (Functor.FullyFaithful.ofFullyFaithful (finiteTorComparison X A)).map_bijective
    ⟨K, hK⟩ ⟨M, hM⟩
  have key : ((finiteCoefficientIntrinsicDerivedComparison X A).map : (K ⟶ M) → _) =
      (fun g : (finiteTorComparison X A).obj ⟨K, hK⟩ ⟶ (finiteTorComparison X A).obj ⟨M, hM⟩ ↦
        g.hom) ∘ (finiteTorComparison X A).map ∘
        (fun f : K ⟶ M ↦ (ObjectProperty.homMk f :
          (⟨K, hK⟩ : (Etale.DerivedCategory.constructibleFiniteTor
            (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) X).FullSubcategory) ⟶ ⟨M, hM⟩)) := by
    funext f
    rfl
  rw [key]
  refine Function.Bijective.comp ?_ (h.comp ?_)
  · exact ⟨fun g g' hg ↦ InducedCategory.hom_ext hg, fun g ↦ ⟨ObjectProperty.homMk g, rfl⟩⟩
  · exact ⟨fun f f' hf ↦ congrArg InducedCategory.Hom.hom hf, fun g ↦ ⟨g.hom, rfl⟩⟩

/-- The fibre product `W = P ×_S P` of the projective line is a fibre square of `q` with
itself. -/
theorem isPullback_projectiveLine :
    IsPullback (pullback.fst (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)) (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))
      (𝐏 ↘ S) (𝐏 ↘ S) :=
  (congrArg (IsPullback (pullback.fst (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))
    (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)) (𝐏 ↘ S)) (Category.id_comp _)).mp
      (IsPullback.of_hasPullback _ _)

/-- The unit `K ⟶ j^* j_! K` of the level `n` open adjunction along an open immersion `j` is
invertible. -/
instance isIso_comparisonLevelOpenAdjunction_unit_app (b : SpTowerShriek.Base l E)
    {U T : Scheme.{u}} (j : U ⟶ T) [IsOpenImmersion j] (n : ℕ)
    (K : proEtaleDerivedCategory U (SpTowerShriek.R l E n)) :
    IsIso ((SpTowerShriek.comparisonLevelOpenAdjunction l E b j n).unit.app K) := by
  let := b.finite n
  have : (SpTowerShriek.comparisonFiniteRealization l E b U n).IsEquivalence :=
    inferInstanceAs (sfIntrinsicDerivedEquivalence U _).functor.IsEquivalence
  rw [← NatTrans.isIso_app_iff_of_iso _
    ((SpTowerShriek.comparisonFiniteRealization l E b U n).objObjPreimageIso K)]
  have h := comparisonLevelOpenAdjunction_unit_app_realization l E b j n
    ((SpTowerShriek.comparisonFiniteRealization l E b U n).objPreimage K)
  have : IsIso ((SpTowerShriek.comparisonLevelOpenAdjunction l E b j n).unit.app
      ((SpTowerShriek.comparisonFiniteRealization l E b U n).obj
        ((SpTowerShriek.comparisonFiniteRealization l E b U n).objPreimage K)) ≫
      (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) j).map
        ((SpTowerShriek.comparisonFiniteOpen l E b j n).inv.app
          ((SpTowerShriek.comparisonFiniteRealization l E b U n).objPreimage K))) := by
    rw [h]
    infer_instance
  exact IsIso.of_isIso_comp_right _
    ((proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) j).map
      ((SpTowerShriek.comparisonFiniteOpen l E b j n).inv.app
        ((SpTowerShriek.comparisonFiniteRealization l E b U n).objPreimage K)))

/-- The transport of the level `n` twisted pullback along an equality `f = f'` is the level `n`
twist and shift of the transport of the derived pullback. -/
theorem levelTwistedPullback_eqToHom_app {X Y : Scheme.{u}} {f f' : X ⟶ Y} (h : f = f')
    (hX : IsUnit (l : Γ(X, ⊤))) (ch : SpTowerClasses.Chern l E X) (n : ℕ)
    (K : proEtaleDerivedCategory Y (SpTowerShriek.R l E n)) :
    (eqToHom (congrArg (fun f ↦ levelTwistedPullback l E f hX ch n) h)).app K =
      (levelTwistShift l E hX ch n).map
        ((eqToHom (congrArg (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n)) h)).app
          K) := by
  subst h
  simp only [eqToHom_refl, NatTrans.id_app]
  exact ((levelTwistShift l E hX ch n).map_id _).symm

section Level

variable (n : ℕ) [Finite (SpTowerShriek.R l E n)] [NeZero (ringChar 𝚲)]
  [HasInvertibleExponent 𝚲 S] [HasInvertibleExponent 𝚲 𝐏]
  (hP : IsUnit (l : Γ(𝐏, ⊤))) (ch : SpTowerClasses.Chern l E 𝐏)

set_option hygiene false in
/-- The object `a^* q^* Λ(1)[2]` on `W`. -/
local notation "𝐊" => (L(Etale.upperStar 𝐌ₙ (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)))).obj
  ((L(Etale.upperStar 𝐌ₙ (𝐏 ↘ S))).obj ((Etale.tateObject 𝚲 S 1)⟦(2 : ℤ)⟧))

/-- The comparison `C (a_*(a^* q^* Λ(1)[2] ⊗ N)) ⟶ (a_* C N)(1)[2]` of the targets of an étale
and a level `n` diagonal kernel: the inverse of the projection formula along `a`, the
identification `q^* Λ(1)[2] ≅ Λ(1)[2]`, a comparison `ζ` of the Tate twists and the comparison of
the direct images along `a`. -/
def levelKernelTargetComparison
    (ζ : Etale.twistShift 𝚲 𝐏 1 ⋙ finiteCoefficientIntrinsicDerivedComparison 𝐏
        (SpTowerShriek.R l E n) ≅
      finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n) ⋙
        levelTwistShift l E hP ch n) :
    tensorLeft 𝐊 ⋙ (Etale.lowerStar 𝐌ₙ (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).rightDerivedFunctor ⋙
        finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n) ⟶
      finiteCoefficientIntrinsicDerivedComparison 𝐖 (SpTowerShriek.R l E n) ⋙
        levelKernelTarget l E 𝐜 hP ch n :=
  letI := Etale.leftDerivedUpperStarBraidedModuleCat 𝚲 (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))
  haveI : IsIso ((Etale.derivedUpperStarLowerStarAdjunction 𝐌ₙ
      (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).monoidalProjectionLeftNatTrans
        ((L(Etale.upperStar 𝐌ₙ (𝐏 ↘ S))).obj ((Etale.tateObject 𝚲 S 1)⟦(2 : ℤ)⟧))) :=
    haveI : ∀ Y, IsIso (((Etale.derivedUpperStarLowerStarAdjunction 𝐌ₙ
        (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).monoidalProjectionLeftNatTrans
          ((L(Etale.upperStar 𝐌ₙ (𝐏 ↘ S))).obj
            ((Etale.tateObject 𝚲 S 1)⟦(2 : ℤ)⟧))).app Y) := fun _ ↦ by
      rw [Adjunction.monoidalProjectionLeftNatTrans_app]
      infer_instance
    NatIso.isIso_of_isIso_app _
  Functor.whiskerRight (inv ((Etale.derivedUpperStarLowerStarAdjunction 𝐌ₙ
      (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).monoidalProjectionLeftNatTrans
        ((L(Etale.upperStar 𝐌ₙ (𝐏 ↘ S))).obj ((Etale.tateObject 𝚲 S 1)⟦(2 : ℤ)⟧))))
      (finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n)) ≫
    Functor.whiskerRight (Functor.whiskerLeft
      (Etale.lowerStar 𝐌ₙ (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).rightDerivedFunctor
      ((Etale.derivedTensor 𝐌ₙ 𝐏).map (Etale.leftDerivedUpperStarTateTwoIso 𝚲 (𝐏 ↘ S)).hom ≫
        (Etale.twistShiftOneIsoTensor 𝚲 𝐏).inv))
      (finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n)) ≫
    Functor.whiskerLeft
      (Etale.lowerStar 𝐌ₙ (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).rightDerivedFunctor ζ.hom ≫
    Functor.whiskerRight (finiteCoefficientIntrinsicDerivedComparisonPushforward
      (SpTowerShriek.R l E n) (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))) (levelTwistShift l E hP ch n)

/-- The components of `levelKernelTargetComparison ζ`. -/
theorem levelKernelTargetComparison_app
    (ζ : Etale.twistShift 𝚲 𝐏 1 ⋙ finiteCoefficientIntrinsicDerivedComparison 𝐏
        (SpTowerShriek.R l E n) ≅
      finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n) ⋙
        levelTwistShift l E hP ch n)
    (Y : FiniteCoefficientEtaleDerivedCategory 𝐖 𝚲) :
    letI := Etale.leftDerivedUpperStarBraidedModuleCat 𝚲 (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))
    (levelKernelTargetComparison l E S n hP ch ζ).app Y =
      (finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n)).map
        (inv ((Etale.derivedUpperStarLowerStarAdjunction 𝐌ₙ
            (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).monoidalProjectionLeft
            ((L(Etale.upperStar 𝐌ₙ (𝐏 ↘ S))).obj ((Etale.tateObject 𝚲 S 1)⟦(2 : ℤ)⟧)) Y) ≫
          (Etale.leftDerivedUpperStarTateTwoIso 𝚲 (𝐏 ↘ S)).hom ▷
            (Etale.lowerStar 𝐌ₙ (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).rightDerivedFunctor.obj Y ≫
          (Etale.twistShiftOneIsoTensor 𝚲 𝐏).inv.app
            ((Etale.lowerStar 𝐌ₙ (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).rightDerivedFunctor.obj Y)) ≫
      ζ.hom.app
        ((Etale.lowerStar 𝐌ₙ (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).rightDerivedFunctor.obj Y) ≫
      (levelTwistShift l E hP ch n).map
        ((finiteCoefficientIntrinsicDerivedComparisonPushforward (SpTowerShriek.R l E n)
          (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).app Y) := by
  simp only [levelKernelTargetComparison, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, NatIso.isIso_inv_app, Adjunction.monoidalProjectionLeftNatTrans_app,
    Functor.map_comp, Category.assoc]
  rfl

/-- Proper base change along `a : W ⟶ P` for the kernel adjunction of the projective line. -/
instance isIso_kernelBaseChange_projectiveLine_snd
    (M : FiniteCoefficientEtaleDerivedCategory 𝐏 𝚲) :
    IsIso (Adjunction.kernelBaseChange
      (Etale.derivedUpperStarLowerStarAdjunction 𝐌ₙ (𝐏 ↘ S))
      (Etale.derivedUpperStarLowerStarAdjunction 𝐌ₙ (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)))
      (Etale.leftDerivedUpperStarCompSquareIso 𝐌ₙ (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))
        (pullback.fst (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)) (𝐏 ↘ S)
        (pullback.fst (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S) ≫ (𝐏 ↘ S)) (isPullback_projectiveLine S).w rfl) M) :=
  Etale.isIso_kernelBaseChange_of_isPullback 𝚲 (isPullback_projectiveLine S) _ _ _ M

/-- Proper base change along `b : W ⟶ P` for the kernel adjunction of the projective line. -/
instance isIso_kernelBaseChange_projectiveLine_fst
    (M : FiniteCoefficientEtaleDerivedCategory 𝐏 𝚲) :
    IsIso (Adjunction.kernelBaseChange
      (Etale.derivedUpperStarLowerStarAdjunction 𝐌ₙ (𝐏 ↘ S))
      (Etale.derivedUpperStarLowerStarAdjunction 𝐌ₙ (pullback.fst (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)))
      (Etale.leftDerivedUpperStarCompSquareIso 𝐌ₙ (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))
        (pullback.fst (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)) (𝐏 ↘ S)
        (pullback.fst (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S) ≫ (𝐏 ↘ S)) (isPullback_projectiveLine S).w
          rfl).symm M) := by
  rw [Etale.leftDerivedUpperStarCompSquareIso_symm]
  exact Etale.isIso_kernelBaseChange_of_isPullback 𝚲 (isPullback_projectiveLine S).flip _ _ _ M

/-- A level `n` diagonal kernel `κn` of the projective line is *given by an étale diagonal class*
if there are an étale diagonal class `c : Δ_* Λ ⟶ a^* q^* Λ(1)[2]` with coefficients
`Λ = O_E/ℓ^{n+1}` and a comparison `ζ` of the Tate twists such that, through the commutations of
the comparison `C` with `a_*`, `Δ_*` and `Δ^*`, `κn` at `C N` is the comparison of the kernel of
`c` at `N`, followed by `levelKernelTargetComparison ζ`. -/
def IsEtaleClassLevelKernel (κn : levelKernelSource l E 𝐜 n ⟶ levelKernelTarget l E 𝐜 hP ch n) :
    Prop :=
  ∃ (c : ((Etale.lowerStar 𝐌ₙ (𝐜).selfGraph).rightDerivedFunctor).obj (𝟙_ _) ⟶
      (L(Etale.upperStar 𝐌ₙ (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)))).obj
        ((L(Etale.upperStar 𝐌ₙ (𝐏 ↘ S))).obj ((Etale.tateObject 𝚲 S 1)⟦(2 : ℤ)⟧)))
    (ζ : Etale.twistShift 𝚲 𝐏 1 ⋙ finiteCoefficientIntrinsicDerivedComparison 𝐏
        (SpTowerShriek.R l E n) ≅
      finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n) ⋙
        levelTwistShift l E hP ch n),
    Etale.IsProjectiveLineDiagonalClass 𝚲 S (isPullback_projectiveLine S) (𝐜).selfGraph c ∧
    ∀ N, (finiteCoefficientIntrinsicDerivedComparisonPushforward (SpTowerShriek.R l E n)
          (pullback.snd (𝐜).g _)).app ((Etale.lowerStar 𝐌ₙ (𝐜).selfGraph).rightDerivedFunctor.obj
            ((L(Etale.upperStar 𝐌ₙ (𝐜).selfGraph)).obj N)) ≫
        (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
          (pullback.snd (𝐜).g _)).rightDerivedFunctor.map
          ((finiteCoefficientIntrinsicDerivedComparisonPushforward (SpTowerShriek.R l E n)
            (𝐜).selfGraph).app ((L(Etale.upperStar 𝐌ₙ (𝐜).selfGraph)).obj N)) ≫
        (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
          (pullback.snd (𝐜).g _)).rightDerivedFunctor.map
          ((proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
            (𝐜).selfGraph).rightDerivedFunctor.map
            ((finiteCoefficientIntrinsicDerivedComparisonPullbackIso (SpTowerShriek.R l E n)
              (𝐜).selfGraph).hom.app N)) ≫
        κn.app ((finiteCoefficientIntrinsicDerivedComparison _ (SpTowerShriek.R l E n)).obj N) =
      (finiteCoefficientIntrinsicDerivedComparison _ (SpTowerShriek.R l E n)).map
          ((Etale.lowerStar 𝐌ₙ (pullback.snd (𝐜).g _)).rightDerivedFunctor.map
            ((Adjunction.kernelOfClass
              (Etale.derivedUpperStarLowerStarAdjunction 𝐌ₙ (𝐜).selfGraph) c).app N)) ≫
        (levelKernelTargetComparison l E S n hP ch ζ).app N

/-- **The level `n` kernel unit of a level kernel given by an étale diagonal class.** Let `κn` be
a level `n` diagonal kernel which is the comparison of the kernel of an étale diagonal class `c`
(through `levelKernelTargetComparison ζ`), and let `adj : Rq_! ⊣ Lq^*(1)[2]` be an adjunction
whose unit is the kernel unit of `c`. Then for every étale complex `M` on `P`, the level `n`
kernel pre-unit of `κn` at `C M` followed by the inverse of base change is, up to the open unit
and the commutations of `C` with `𝟙^*`, `q^*`, `Rq_*`, the Tate twist and `Rq_! ≅ Rq_*`, the
comparison of the unit of `adj` at `M`. -/
theorem levelKernelPreUnit_comp_inv_eq_of_isDiagonalClass (b : SpTowerShriek.Base l E)
    (κn : levelKernelSource l E 𝐜 n ⟶ levelKernelTarget l E 𝐜 hP ch n)
    (c : (Etale.lowerStar 𝐌ₙ (𝐜).selfGraph).rightDerivedFunctor.obj (𝟙_ _) ⟶
      (L(Etale.upperStar 𝐌ₙ (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)))).obj
        ((L(Etale.upperStar 𝐌ₙ (𝐏 ↘ S))).obj ((Etale.tateObject 𝚲 S 1)⟦(2 : ℤ)⟧)))
    (ζ : Etale.twistShift 𝚲 𝐏 1 ⋙ finiteCoefficientIntrinsicDerivedComparison 𝐏
        (SpTowerShriek.R l E n) ≅
      finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n) ⋙
        levelTwistShift l E hP ch n)
    (hκ : ∀ N, (finiteCoefficientIntrinsicDerivedComparisonPushforward (SpTowerShriek.R l E n)
          (pullback.snd (𝐜).g _)).app ((Etale.lowerStar 𝐌ₙ (𝐜).selfGraph).rightDerivedFunctor.obj
            ((L(Etale.upperStar 𝐌ₙ (𝐜).selfGraph)).obj N)) ≫
        (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
          (pullback.snd (𝐜).g _)).rightDerivedFunctor.map
          ((finiteCoefficientIntrinsicDerivedComparisonPushforward (SpTowerShriek.R l E n)
            (𝐜).selfGraph).app ((L(Etale.upperStar 𝐌ₙ (𝐜).selfGraph)).obj N)) ≫
        (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
          (pullback.snd (𝐜).g _)).rightDerivedFunctor.map
          ((proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
            (𝐜).selfGraph).rightDerivedFunctor.map
            ((finiteCoefficientIntrinsicDerivedComparisonPullbackIso (SpTowerShriek.R l E n)
              (𝐜).selfGraph).hom.app N)) ≫
        κn.app ((finiteCoefficientIntrinsicDerivedComparison _ (SpTowerShriek.R l E n)).obj N) =
      (finiteCoefficientIntrinsicDerivedComparison _ (SpTowerShriek.R l E n)).map
          ((Etale.lowerStar 𝐌ₙ (pullback.snd (𝐜).g _)).rightDerivedFunctor.map
            ((Adjunction.kernelOfClass
              (Etale.derivedUpperStarLowerStarAdjunction 𝐌ₙ (𝐜).selfGraph) c).app N)) ≫
        (levelKernelTargetComparison l E S n hP ch ζ).app N)
    (M : FiniteCoefficientEtaleDerivedCategory 𝐏 𝚲)
    (u : M ⟶ (L(Etale.upperStar 𝐌ₙ (𝐏 ↘ S)) ⋙ Etale.twistShift 𝚲 𝐏 1).obj
      ((Etale.rightDerivedLowerShriek 𝐌ₙ (𝐏 ↘ S)).obj M))
    (hu :
      letI := Etale.leftDerivedUpperStarBraidedModuleCat 𝚲 (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))
      (Etale.derivedUpperStarLowerStarAdjunction 𝐌ₙ (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).homEquiv _ _
          ((Etale.derivedUpperStarLowerStarAdjunction 𝐌ₙ (𝐜).selfGraph).unit.app
              ((L(Etale.upperStar 𝐌ₙ (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)))).obj M) ≫
            (Etale.lowerStar 𝐌ₙ (𝐜).selfGraph).rightDerivedFunctor.map
              ((Etale.leftDerivedUpperStarSectionSquareIso 𝐌ₙ (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))
                (pullback.fst (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)) (𝐜).selfGraph
                ((𝐜).selfGraph_snd.trans (𝐜).selfGraph_fst.symm)).hom.app M) ≫
            (Adjunction.kernelOfClass
              (Etale.derivedUpperStarLowerStarAdjunction 𝐌ₙ (𝐜).selfGraph) c).app
                ((L(Etale.upperStar 𝐌ₙ (pullback.fst (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)))).obj M)) ≫
        inv ((Etale.derivedUpperStarLowerStarAdjunction 𝐌ₙ
            (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).monoidalProjectionLeft
            ((L(Etale.upperStar 𝐌ₙ (𝐏 ↘ S))).obj ((Etale.tateObject 𝚲 S 1)⟦(2 : ℤ)⟧))
            ((L(Etale.upperStar 𝐌ₙ (pullback.fst (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)))).obj M)) ≫
        (Etale.leftDerivedUpperStarTateTwoIso 𝚲 (𝐏 ↘ S)).hom ▷
          (Etale.lowerStar 𝐌ₙ (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).rightDerivedFunctor.obj
            ((L(Etale.upperStar 𝐌ₙ (pullback.fst (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)))).obj M) ≫
        (Etale.twistShiftOneIsoTensor 𝚲 𝐏).inv.app
          ((Etale.lowerStar 𝐌ₙ (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).rightDerivedFunctor.obj
            ((L(Etale.upperStar 𝐌ₙ (pullback.fst (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)))).obj M)) =
      u ≫ (Etale.twistShift 𝚲 𝐏 1).map
        ((L(Etale.upperStar 𝐌ₙ (𝐏 ↘ S))).map
            ((Etale.rightDerivedLowerShriekIsoRightDerivedLowerStar 𝐌ₙ (𝐏 ↘ S)).hom.app M) ≫
          Adjunction.kernelBaseChange (Etale.derivedUpperStarLowerStarAdjunction 𝐌ₙ (𝐏 ↘ S))
            (Etale.derivedUpperStarLowerStarAdjunction 𝐌ₙ (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)))
            (Etale.leftDerivedUpperStarCompSquareIso 𝐌ₙ (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))
              (pullback.fst (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)) (𝐏 ↘ S)
              (pullback.fst (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S) ≫ (𝐏 ↘ S)) (isPullback_projectiveLine S).w rfl)
            M))
    [IsIso ((levelBaseChange l E _ 𝐜 n).app ((levelOpen l E 𝐜 b n).obj
      ((finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n)).obj M)))] :
    levelKernelPreUnit l E 𝐜 b hP ch n κn
        ((finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n)).obj M) ≫
      inv ((eqToHom (congrArg (fun f ↦ levelTwistedPullback l E f hP ch n)
          (Category.id_comp (𝐏 ↘ S)).symm)).app _ ≫
        (levelTwistShift l E hP ch n).map
          ((levelBaseChange l E _ 𝐜 n).app ((levelOpen l E 𝐜 b n).obj
            ((finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n)).obj M)))) =
    (((SpTowerShriek.comparisonLevelOpenAdjunction l E b (𝐜).i n).unit.app
          ((finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n)).obj M) ≫
        (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) (𝐜).i).map
          ((sfIntrinsicDerivedOpenId (SpTowerShriek.R l E n) 𝐏).hom.app
            ((finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n)).obj M)) ≫
        (finiteCoefficientIntrinsicDerivedComparisonPullbackIso (SpTowerShriek.R l E n)
          (𝐜).i).inv.app M) ≫
        (finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n)).map
          ((Etale.leftDerivedUpperStarId 𝐌ₙ 𝐏).hom.app M)) ≫
      (finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n)).map u ≫
      (ζ.hom.app ((L(Etale.upperStar 𝐌ₙ (𝐏 ↘ S))).obj
        ((Etale.rightDerivedLowerShriek 𝐌ₙ (𝐏 ↘ S)).obj M)) ≫
      (levelTwistShift l E hP ch n).map
        ((finiteCoefficientIntrinsicDerivedComparisonPullbackIso (SpTowerShriek.R l E n)
          (𝐏 ↘ S)).hom.app ((Etale.rightDerivedLowerShriek 𝐌ₙ (𝐏 ↘ S)).obj M))) ≫
      (levelTwistShift l E hP ch n).map
        ((proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) (𝐏 ↘ S)).map
          ((finiteCoefficientIntrinsicDerivedComparison S (SpTowerShriek.R l E n)).map
              ((Etale.rightDerivedLowerShriekIsoRightDerivedLowerStar 𝐌ₙ (𝐏 ↘ S)).hom.app M) ≫
            (finiteCoefficientIntrinsicDerivedComparisonPushforward (SpTowerShriek.R l E n)
              (𝐏 ↘ S)).app M ≫
            (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
              (𝐏 ↘ S)).rightDerivedFunctor.map
              ((sfIntrinsicDerivedOpenId (SpTowerShriek.R l E n) 𝐏).inv.app
                ((finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n)).obj
                  M)))) := by
  have h₁ := levelKernelPreUnit_comp_projectiveLine l E S b hP ch n κn
    (Adjunction.kernelOfClass (Etale.derivedUpperStarLowerStarAdjunction 𝐌ₙ (𝐜).selfGraph) c)
    (levelKernelTargetComparison l E S n hP ch ζ) hκ M
    ((sfIntrinsicDerivedOpenId (SpTowerShriek.R l E n) 𝐏).hom.app
      ((finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n)).obj M))
  have hτ := levelKernelTargetComparison_app l E S n hP ch ζ
    ((L(Etale.upperStar 𝐌ₙ (pullback.fst (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)))).obj M)
  have hBC := map_kernelBaseChange_comp_pushforward (SpTowerShriek.R l E n) (𝐏 ↘ S)
    (𝟙 𝐏 ≫ 𝐏 ↘ S) (Category.id_comp _) (pullback.fst (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))
    (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)) pullback.condition M
  have hH := map_comp_comp_eq_of_baseChange
    (finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n))
    (finiteCoefficientIntrinsicDerivedComparison S (SpTowerShriek.R l E n))
    (L(Etale.upperStar 𝐌ₙ (𝐏 ↘ S)))
    (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) (𝐏 ↘ S))
    (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) (𝟙 𝐏 ≫ 𝐏 ↘ S))
    (proEtaleConstantRingPushforward (SpTowerShriek.R l E n) (𝐜).g).rightDerivedFunctor
    (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n)
        (pullback.fst (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)) ⋙
      (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
        (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).rightDerivedFunctor)
    (finiteCoefficientIntrinsicDerivedComparisonPullbackIso (SpTowerShriek.R l E n) (𝐏 ↘ S))
    (eqToHom (congrArg (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n))
      (Category.id_comp (𝐏 ↘ S)).symm))
    (eqToHom (congrArg (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n))
      (Category.id_comp (𝐏 ↘ S))))
    (fun _ ↦ by simp) (levelBaseChange l E (𝟙 𝐏 ≫ 𝐏 ↘ S) 𝐜 n)
    ((Etale.rightDerivedLowerShriekIsoRightDerivedLowerStar 𝐌ₙ (𝐏 ↘ S)).hom.app M)
    (Adjunction.kernelBaseChange (Etale.derivedUpperStarLowerStarAdjunction 𝐌ₙ (𝐏 ↘ S))
      (Etale.derivedUpperStarLowerStarAdjunction 𝐌ₙ (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)))
      (Etale.leftDerivedUpperStarCompSquareIso 𝐌ₙ (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))
        (pullback.fst (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)) (𝐏 ↘ S)
        (pullback.fst (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S) ≫ (𝐏 ↘ S)) (isPullback_projectiveLine S).w rfl) M)
    ((finiteCoefficientIntrinsicDerivedComparisonPushforward (SpTowerShriek.R l E n)
      (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).app
        ((L(Etale.upperStar 𝐌ₙ (pullback.fst (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)))).obj M))
    ((proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
      (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).rightDerivedFunctor.map
      ((finiteCoefficientIntrinsicDerivedComparisonPullbackIso (SpTowerShriek.R l E n)
        (pullback.fst (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).inv.app M))
    ((proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
      (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).rightDerivedFunctor.map
      ((finiteCoefficientIntrinsicDerivedComparisonPullbackIso (SpTowerShriek.R l E n)
        (pullback.fst (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).hom.app M))
    ((proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
      (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).rightDerivedFunctor.mapIso
        ((finiteCoefficientIntrinsicDerivedComparisonPullbackIso (SpTowerShriek.R l E n)
          (pullback.fst (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).app M)).inv_hom_id
    ((finiteCoefficientIntrinsicDerivedComparisonPushforward (SpTowerShriek.R l E n)
      (𝐏 ↘ S)).app M)
    ((sfIntrinsicDerivedOpenId (SpTowerShriek.R l E n) 𝐏).inv.app
      ((finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n)).obj M))
    (by transport_exact hBC)
  have hg := map_comp_map_comp_eq_id
    (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n)
      (pullback.fst (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)))
    (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
      (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).rightDerivedFunctor
    ((sfIntrinsicDerivedOpenId (SpTowerShriek.R l E n) 𝐏).hom.app
      ((finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n)).obj M))
    ((sfIntrinsicDerivedOpenId (SpTowerShriek.R l E n) 𝐏).inv.app
      ((finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n)).obj M))
    (Iso.hom_inv_id_app _ _)
    ((finiteCoefficientIntrinsicDerivedComparisonPullbackIso (SpTowerShriek.R l E n)
      (pullback.fst (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).hom.app M)
    ((finiteCoefficientIntrinsicDerivedComparisonPullbackIso (SpTowerShriek.R l E n)
      (pullback.fst (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).inv.app M)
    (Iso.inv_hom_id_app _ _)
  have hρ : (eqToHom (congrArg (fun f ↦ levelTwistedPullback l E f hP ch n)
        (Category.id_comp (𝐏 ↘ S)).symm)).app
          ((proEtaleConstantRingPushforward (SpTowerShriek.R l E n) (𝐜).g).rightDerivedFunctor.obj
            ((levelOpen l E 𝐜 b n).obj
              ((finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n)).obj M))) ≫
      (levelTwistShift l E hP ch n).map
        ((levelBaseChange l E _ 𝐜 n).app ((levelOpen l E 𝐜 b n).obj
          ((finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n)).obj M))) =
      (levelTwistShift l E hP ch n).map
        ((eqToHom (congrArg (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n))
            (Category.id_comp (𝐏 ↘ S)).symm)).app
          ((proEtaleConstantRingPushforward (SpTowerShriek.R l E n) (𝐜).g).rightDerivedFunctor.obj
            ((levelOpen l E 𝐜 b n).obj
              ((finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n)).obj M))) ≫
          (levelBaseChange l E _ 𝐜 n).app ((levelOpen l E 𝐜 b n).obj
            ((finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n)).obj M))) := by
    rw [levelTwistedPullback_eqToHom_app l E (Category.id_comp (𝐏 ↘ S)).symm, Functor.map_comp]
  have : IsIso ((Etale.derivedUpperStarLowerStarAdjunction 𝐌ₙ
      (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).monoidalProjectionLeft
      ((L(Etale.upperStar 𝐌ₙ (𝐏 ↘ S))).obj ((Etale.tateObject 𝚲 S 1)⟦(2 : ℤ)⟧))
      ((L(Etale.upperStar 𝐌ₙ (pullback.fst (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)))).obj M)) := by
    let := Etale.leftDerivedUpperStarBraidedModuleCat 𝚲 (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))
    infer_instance
  have key := comp_inv_map_eq_of_comparison
    (finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n))
    (levelTwistShift l E hP ch n) (Etale.twistShift 𝚲 𝐏 1) ζ.hom
    (levelKernelPreUnit l E 𝐜 b hP ch n κn
      ((finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n)).obj M))
    ((SpTowerShriek.comparisonLevelOpenAdjunction l E b (𝐜).i n).unit.app
      ((finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n)).obj M))
    ((proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) (𝐜).i).map
      ((sfIntrinsicDerivedOpenId (SpTowerShriek.R l E n) 𝐏).hom.app
        ((finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n)).obj M)))
    ((finiteCoefficientIntrinsicDerivedComparisonPullbackIso (SpTowerShriek.R l E n)
      (𝐜).i).inv.app M)
    ((Etale.leftDerivedUpperStarId 𝐌ₙ 𝐏).hom.app M)
    ((Etale.derivedUpperStarLowerStarAdjunction 𝐌ₙ
      (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).homEquiv _ _
        ((Etale.derivedUpperStarLowerStarAdjunction 𝐌ₙ (𝐜).selfGraph).unit.app
            ((L(Etale.upperStar 𝐌ₙ (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)))).obj M) ≫
          (Etale.lowerStar 𝐌ₙ (𝐜).selfGraph).rightDerivedFunctor.map
            ((Etale.leftDerivedUpperStarSectionSquareIso 𝐌ₙ
              (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)) (pullback.fst (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))
              (𝐜).selfGraph ((𝐜).selfGraph_snd.trans (𝐜).selfGraph_fst.symm)).hom.app M) ≫
          (Adjunction.kernelOfClass
            (Etale.derivedUpperStarLowerStarAdjunction 𝐌ₙ (𝐜).selfGraph) c).app
              ((L(Etale.upperStar 𝐌ₙ (pullback.fst (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)))).obj M)))
    u
    (inv ((Etale.derivedUpperStarLowerStarAdjunction 𝐌ₙ
        (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).monoidalProjectionLeft
        ((L(Etale.upperStar 𝐌ₙ (𝐏 ↘ S))).obj ((Etale.tateObject 𝚲 S 1)⟦(2 : ℤ)⟧))
        ((L(Etale.upperStar 𝐌ₙ (pullback.fst (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)))).obj M)) ≫
      (Etale.leftDerivedUpperStarTateTwoIso 𝚲 (𝐏 ↘ S)).hom ▷
        (Etale.lowerStar 𝐌ₙ (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).rightDerivedFunctor.obj
          ((L(Etale.upperStar 𝐌ₙ (pullback.fst (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)))).obj M) ≫
      (Etale.twistShiftOneIsoTensor 𝚲 𝐏).inv.app
        ((Etale.lowerStar 𝐌ₙ (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).rightDerivedFunctor.obj
          ((L(Etale.upperStar 𝐌ₙ (pullback.fst (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)))).obj M)))
    ((L(Etale.upperStar 𝐌ₙ (𝐏 ↘ S))).map
        ((Etale.rightDerivedLowerShriekIsoRightDerivedLowerStar 𝐌ₙ (𝐏 ↘ S)).hom.app M) ≫
      Adjunction.kernelBaseChange (Etale.derivedUpperStarLowerStarAdjunction 𝐌ₙ (𝐏 ↘ S))
        (Etale.derivedUpperStarLowerStarAdjunction 𝐌ₙ (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)))
        (Etale.leftDerivedUpperStarCompSquareIso 𝐌ₙ (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))
          (pullback.fst (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)) (𝐏 ↘ S)
          (pullback.fst (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S) ≫ (𝐏 ↘ S)) (isPullback_projectiveLine S).w rfl) M)
    (by transport_exact hu)
    ((finiteCoefficientIntrinsicDerivedComparisonPushforward (SpTowerShriek.R l E n)
      (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).app
        ((L(Etale.upperStar 𝐌ₙ (pullback.fst (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)))).obj M))
    ((proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
      (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).rightDerivedFunctor.map
      ((proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n)
          (pullback.fst (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).map
          ((sfIntrinsicDerivedOpenId (SpTowerShriek.R l E n) 𝐏).hom.app
            ((finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n)).obj M)) ≫
        (finiteCoefficientIntrinsicDerivedComparisonPullbackIso (SpTowerShriek.R l E n)
          (pullback.fst (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).inv.app M))
    ((proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
        (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).rightDerivedFunctor.map
        ((finiteCoefficientIntrinsicDerivedComparisonPullbackIso (SpTowerShriek.R l E n)
          (pullback.fst (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).hom.app M) ≫
      (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n)
          (pullback.fst (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)) ⋙
        (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
          (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).rightDerivedFunctor).map
        ((sfIntrinsicDerivedOpenId (SpTowerShriek.R l E n) 𝐏).inv.app
          ((finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n)).obj M)))
    (by transport_exact hg) ((levelKernelTargetComparison l E S n hP ch ζ).app
      ((L(Etale.upperStar 𝐌ₙ (pullback.fst (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)))).obj M))
    h₁ (by transport_exact hτ)
    ((finiteCoefficientIntrinsicDerivedComparisonPullbackIso (SpTowerShriek.R l E n)
      (𝐏 ↘ S)).hom.app ((Etale.rightDerivedLowerShriek 𝐌ₙ (𝐏 ↘ S)).obj M))
    ((proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) (𝐏 ↘ S)).map
      ((finiteCoefficientIntrinsicDerivedComparison S (SpTowerShriek.R l E n)).map
          ((Etale.rightDerivedLowerShriekIsoRightDerivedLowerStar 𝐌ₙ (𝐏 ↘ S)).hom.app M) ≫
        (finiteCoefficientIntrinsicDerivedComparisonPushforward (SpTowerShriek.R l E n)
          (𝐏 ↘ S)).app M ≫
        (proEtaleConstantRingPushforward (SpTowerShriek.R l E n) (𝐜).g).rightDerivedFunctor.map
          ((sfIntrinsicDerivedOpenId (SpTowerShriek.R l E n) 𝐏).inv.app
            ((finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n)).obj M))))
    ((eqToHom (congrArg (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n))
        (Category.id_comp (𝐏 ↘ S)).symm)).app
      ((proEtaleConstantRingPushforward (SpTowerShriek.R l E n) (𝐜).g).rightDerivedFunctor.obj
        ((sfIntrinsicDerivedOpen (SpTowerShriek.R l E n) (𝟙 𝐏)).obj
          ((finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n)).obj M))) ≫
      (levelBaseChange l E _ 𝐜 n).app ((sfIntrinsicDerivedOpen (SpTowerShriek.R l E n)
        (𝟙 𝐏)).obj ((finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n)).obj M)))
    (by transport_exact hH)
    ((eqToHom (congrArg (fun f ↦ levelTwistedPullback l E f hP ch n)
        (Category.id_comp (𝐏 ↘ S)).symm)).app
          ((proEtaleConstantRingPushforward (SpTowerShriek.R l E n) (𝐜).g).rightDerivedFunctor.obj
            ((levelOpen l E 𝐜 b n).obj
              ((finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n)).obj M))) ≫
      (levelTwistShift l E hP ch n).map
        ((levelBaseChange l E _ 𝐜 n).app ((levelOpen l E 𝐜 b n).obj
          ((finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n)).obj M))))
    (by transport_exact hρ)
  transport_exact key

end Level

section KernelUnit

/-- The level `n` kernel unit of a level kernel given by an étale diagonal class is a universal
arrow at the comparison `C M` of every étale constructible complex `M` of finite Tor dimension. -/
theorem bijective_levelKernelPreUnit_comparison (k : Type u) [Field k]
    [NeZero (l : k)] (b : SpTowerShriek.Base l E) [S.Over (Spec (.of k))]
    [IsSeparated (S ↘ Spec (.of k))] [LocallyOfFiniteType (S ↘ Spec (.of k))]
    [QuasiCompact (S ↘ Spec (.of k))] (hP : IsUnit (l : Γ(𝐏, ⊤)))
    (ch : SpTowerClasses.Chern l E 𝐏) (n : ℕ)
    (κn : levelKernelSource l E 𝐜 n ⟶ levelKernelTarget l E 𝐜 hP ch n)
    (h : letI := b.finite n
      haveI : NeZero (ringChar 𝚲) := ⟨CharP.ringChar_ne_zero_of_finite 𝚲⟩
      haveI : HasInvertibleExponent 𝚲 S := .of_hom (S ↘ Spec (.of k))
      haveI : HasInvertibleExponent 𝚲 𝐏 := .of_hom (𝐏 ↘ S)
      IsEtaleClassLevelKernel l E S n hP ch κn)
    (M : FiniteCoefficientEtaleDerivedCategory 𝐏 𝚲)
    (hM : Etale.DerivedCategory.constructibleFiniteTor 𝐌ₙ 𝐏 M)
    (N : proEtaleDerivedCategory S (SpTowerShriek.R l E n))
    (hN : spFiniteConstructibleTor S (SpTowerShriek.R l E n) N)
    [hbc : IsIso ((levelBaseChange l E _ 𝐜 n).app ((levelOpen l E 𝐜 b n).obj
      ((finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n)).obj M)))] :
    Function.Bijective fun β : (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
        (𝐜).g).rightDerivedFunctor.obj ((levelOpen l E 𝐜 b n).obj
          ((finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n)).obj M)) ⟶
        N ↦
      levelKernelPreUnit l E 𝐜 b hP ch n κn
          ((finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n)).obj M) ≫
        inv ((eqToHom (congrArg (fun f ↦ levelTwistedPullback l E f hP ch n)
            (Category.id_comp (𝐏 ↘ S)).symm)).app _ ≫
          (levelTwistShift l E hP ch n).map
            ((levelBaseChange l E _ 𝐜 n).app ((levelOpen l E 𝐜 b n).obj
              ((finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n)).obj M)))) ≫
        (levelTwistedPullback l E (𝐏 ↘ S) hP ch n).map β := by
  have := b.finite n
  have : NeZero (ringChar 𝚲) := ⟨CharP.ringChar_ne_zero_of_finite 𝚲⟩
  have : HasInvertibleExponent 𝚲 S := .of_hom (S ↘ Spec (.of k))
  have : HasInvertibleExponent 𝚲 𝐏 := .of_hom (𝐏 ↘ S)
  obtain ⟨cl, ζ, hcl, hκ⟩ := h
  obtain ⟨adj, hadj⟩ := Etale.exists_projectiveLineAdjunction_of_isDiagonalClass_unit 𝚲 S
    (isPullback_projectiveLine S) (𝐜).selfGraph ((𝐜).selfGraph_snd.trans (𝐜).selfGraph_fst.symm)
    cl hcl (Etale.projectiveLineLowerShriekTrace 𝚲 S)
    (Etale.rightDerivedLowerShriekIsoRightDerivedLowerStar_inv_app_projectiveLineLowerShriekTrace
      𝚲 S)
    (Functor.isoWhiskerLeft _ (Etale.twistShiftOneIsoTensor 𝚲 𝐏))
  have hp : IsIso ((Etale.derivedUpperStarLowerStarAdjunction 𝐌ₙ
      (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).monoidalProjectionLeft
      ((L(Etale.upperStar 𝐌ₙ (𝐏 ↘ S))).obj ((Etale.tateObject 𝚲 S 1)⟦(2 : ℤ)⟧))
      ((L(Etale.upperStar 𝐌ₙ (pullback.fst (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)))).obj M)) := by
    let := Etale.leftDerivedUpperStarBraidedModuleCat 𝚲 (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))
    infer_instance
  have hadj' := show (adj.homEquiv M _ (𝟙 _) : M ⟶ (Etale.twistShift 𝚲 𝐏 1).obj
      ((L(Etale.upperStar 𝐌ₙ (𝐏 ↘ S))).obj ((Etale.rightDerivedLowerShriek 𝐌ₙ (𝐏 ↘ S)).obj M))) =
      _ from (adj.homEquiv_id M).trans (hadj M)
  have hu :
        letI := Etale.leftDerivedUpperStarBraidedModuleCat 𝚲 (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))
        (Etale.derivedUpperStarLowerStarAdjunction 𝐌ₙ
          (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).homEquiv _ _
            ((Etale.derivedUpperStarLowerStarAdjunction 𝐌ₙ (𝐜).selfGraph).unit.app
                ((L(Etale.upperStar 𝐌ₙ (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)))).obj M) ≫
              (Etale.lowerStar 𝐌ₙ (𝐜).selfGraph).rightDerivedFunctor.map
                ((Etale.leftDerivedUpperStarSectionSquareIso 𝐌ₙ (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))
                  (pullback.fst (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)) (𝐜).selfGraph
                  ((𝐜).selfGraph_snd.trans (𝐜).selfGraph_fst.symm)).hom.app M) ≫
              (Adjunction.kernelOfClass
                (Etale.derivedUpperStarLowerStarAdjunction 𝐌ₙ (𝐜).selfGraph) cl).app
                  ((L(Etale.upperStar 𝐌ₙ (pullback.fst (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)))).obj M)) ≫
          inv ((Etale.derivedUpperStarLowerStarAdjunction 𝐌ₙ
              (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).monoidalProjectionLeft
              ((L(Etale.upperStar 𝐌ₙ (𝐏 ↘ S))).obj ((Etale.tateObject 𝚲 S 1)⟦(2 : ℤ)⟧))
              ((L(Etale.upperStar 𝐌ₙ (pullback.fst (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)))).obj M)) ≫
          (Etale.leftDerivedUpperStarTateTwoIso 𝚲 (𝐏 ↘ S)).hom ▷
            (Etale.lowerStar 𝐌ₙ (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).rightDerivedFunctor.obj
              ((L(Etale.upperStar 𝐌ₙ (pullback.fst (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)))).obj M) ≫
          (Etale.twistShiftOneIsoTensor 𝚲 𝐏).inv.app
            ((Etale.lowerStar 𝐌ₙ (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).rightDerivedFunctor.obj
              ((L(Etale.upperStar 𝐌ₙ (pullback.fst (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)))).obj M)) =
        adj.homEquiv M _ (𝟙 _) ≫ (Etale.twistShift 𝚲 𝐏 1).map
          ((L(Etale.upperStar 𝐌ₙ (𝐏 ↘ S))).map
              ((Etale.rightDerivedLowerShriekIsoRightDerivedLowerStar 𝐌ₙ (𝐏 ↘ S)).hom.app M) ≫
            Adjunction.kernelBaseChange (Etale.derivedUpperStarLowerStarAdjunction 𝐌ₙ (𝐏 ↘ S))
              (Etale.derivedUpperStarLowerStarAdjunction 𝐌ₙ (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)))
              (Etale.leftDerivedUpperStarCompSquareIso 𝐌ₙ (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))
                (pullback.fst (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)) (𝐏 ↘ S)
                (pullback.fst (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S) ≫ (𝐏 ↘ S)) (isPullback_projectiveLine S).w rfl)
              M) := by
    let := Etale.leftDerivedUpperStarBraidedModuleCat 𝚲 (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))
    exact comp_inv_whiskerRight_comp_eq (L(Etale.upperStar 𝐌ₙ (𝐏 ↘ S)))
      (Etale.twistShift 𝚲 𝐏 1)
      (Etale.twistShiftOneIsoTensor 𝚲 𝐏) (Etale.leftDerivedUpperStarTateTwoIso 𝚲 (𝐏 ↘ S))
      ((Etale.rightDerivedLowerShriekIsoRightDerivedLowerStar 𝐌ₙ (𝐏 ↘ S)).hom.app M)
      ((Etale.rightDerivedLowerShriekIsoRightDerivedLowerStar 𝐌ₙ (𝐏 ↘ S)).inv.app M)
      (Iso.inv_hom_id_app _ _)
      (Adjunction.kernelBaseChange (Etale.derivedUpperStarLowerStarAdjunction 𝐌ₙ (𝐏 ↘ S))
        (Etale.derivedUpperStarLowerStarAdjunction 𝐌ₙ (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)))
        (Etale.leftDerivedUpperStarCompSquareIso 𝐌ₙ (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))
          (pullback.fst (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)) (𝐏 ↘ S)
          (pullback.fst (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S) ≫ (𝐏 ↘ S)) (isPullback_projectiveLine S).w rfl) M)
      ((Etale.derivedUpperStarLowerStarAdjunction 𝐌ₙ
        (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).monoidalProjectionLeft
        ((L(Etale.upperStar 𝐌ₙ (𝐏 ↘ S))).obj ((Etale.tateObject 𝚲 S 1)⟦(2 : ℤ)⟧))
        ((L(Etale.upperStar 𝐌ₙ (pullback.fst (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)))).obj M))
      ((Etale.derivedUpperStarLowerStarAdjunction 𝐌ₙ
        (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).homEquiv _ _
          ((Etale.derivedUpperStarLowerStarAdjunction 𝐌ₙ (𝐜).selfGraph).unit.app
              ((L(Etale.upperStar 𝐌ₙ (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)))).obj M) ≫
            (Etale.lowerStar 𝐌ₙ (𝐜).selfGraph).rightDerivedFunctor.map
              ((Etale.leftDerivedUpperStarSectionSquareIso 𝐌ₙ
                (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)) (pullback.fst (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))
                (𝐜).selfGraph ((𝐜).selfGraph_snd.trans (𝐜).selfGraph_fst.symm)).hom.app M) ≫
            (Adjunction.kernelOfClass
              (Etale.derivedUpperStarLowerStarAdjunction 𝐌ₙ (𝐜).selfGraph) cl).app
                ((L(Etale.upperStar 𝐌ₙ (pullback.fst (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)))).obj M)))
      (adj.homEquiv M _ (𝟙 _)) (by transport_exact hadj')
  have key := levelKernelPreUnit_comp_inv_eq_of_isDiagonalClass l E S n hP ch b κn cl ζ hκ M
    (adj.homEquiv M _ (𝟙 _)) hu
  have hπ : IsIso ((finiteCoefficientIntrinsicDerivedComparisonPushforward (SpTowerShriek.R l E n)
      (𝐏 ↘ S)).app M) :=
    isIso_finiteCoefficientIntrinsicDerivedComparisonPushforward_app (SpTowerShriek.R l E n)
      (𝐏 ↘ S) ⟨M, hM.1.1.1⟩
  have hRM : Etale.DerivedCategory.constructibleFiniteTor 𝐌ₙ S
      ((Etale.rightDerivedLowerShriek 𝐌ₙ (𝐏 ↘ S)).obj M) :=
    (Etale.DerivedCategory.constructibleFiniteTor 𝐌ₙ S).prop_of_iso
      ((Etale.rightDerivedLowerShriekIsoRightDerivedLowerStar 𝐌ₙ (𝐏 ↘ S)).app M).symm
      (Etale.constructibleFiniteTor_rightDerivedLowerStar_of_isProper (k := k) 𝚲
        (𝐏 ↘ S ≫ S ↘ Spec (.of k)) (S ↘ Spec (.of k)) (𝐏 ↘ S) rfl hM)
  have h₁ : IsIso ((Functor.whiskerLeft (SpTowerShriek.finiteF l E b 𝐜 n)
      (eqToHom (congrArg (fun f ↦ levelTwistedPullback l E f hP ch n)
        (Category.id_comp (𝐏 ↘ S)).symm))).app
          ((finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n)).obj M)) :=
    inferInstance
  have h₂ : IsIso ((Functor.whiskerLeft (levelOpen l E 𝐜 b n)
      (Functor.whiskerRight (levelBaseChange l E _ 𝐜 n) (levelTwistShift l E hP ch n))).app
        ((finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n)).obj M)) :=
    Functor.map_isIso _ _
  have hρM : IsIso ((Functor.whiskerLeft (SpTowerShriek.finiteF l E b 𝐜 n)
      (eqToHom (congrArg (fun f ↦ levelTwistedPullback l E f hP ch n)
        (Category.id_comp (𝐏 ↘ S)).symm)) ≫
      Functor.whiskerLeft (levelOpen l E 𝐜 b n)
        (Functor.whiskerRight (levelBaseChange l E _ 𝐜 n) (levelTwistShift l E hP ch n))).app
          ((finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n)).obj M)) :=
    @CategoryTheory.IsIso.comp_isIso _ _ _ _ _ _ _ h₁ h₂
  have univ := Adjunction.bijective_comp_map_of_comparison adj
    (C₁ := finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n))
    (C₂ := finiteCoefficientIntrinsicDerivedComparison S (SpTowerShriek.R l E n))
    (G' := levelTwistedPullback l E (𝐏 ↘ S) hP ch n)
    (X := (proEtaleConstantRingPushforward (SpTowerShriek.R l E n) (𝐜).g).rightDerivedFunctor.obj
      ((levelOpen l E 𝐜 b n).obj
        ((finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n)).obj M)))
    (Functor.isoWhiskerLeft (L(Etale.upperStar 𝐌ₙ (𝐏 ↘ S))) ζ ≪≫
      Functor.isoWhiskerRight
        (finiteCoefficientIntrinsicDerivedComparisonPullbackIso (SpTowerShriek.R l E n) (𝐏 ↘ S))
        (levelTwistShift l E hP ch n)).symm
    (Q := Etale.DerivedCategory.constructibleFiniteTor 𝐌ₙ S)
    (Q' := spFiniteConstructibleTor S (SpTowerShriek.R l E n))
    (asIso ((((SpTowerShriek.comparisonLevelOpenAdjunction l E b (𝐜).i n).unit.app
          ((finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n)).obj M) ≫
        (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) (𝐜).i).map
          ((sfIntrinsicDerivedOpenId (SpTowerShriek.R l E n) 𝐏).hom.app
            ((finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n)).obj M)) ≫
        (finiteCoefficientIntrinsicDerivedComparisonPullbackIso (SpTowerShriek.R l E n)
          (𝐜).i).inv.app M) ≫
        (finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n)).map
          ((Etale.leftDerivedUpperStarId 𝐌ₙ 𝐏).hom.app M))))
    (asIso ((finiteCoefficientIntrinsicDerivedComparison S (SpTowerShriek.R l E n)).map
          ((Etale.rightDerivedLowerShriekIsoRightDerivedLowerStar 𝐌ₙ (𝐏 ↘ S)).hom.app M) ≫
        (finiteCoefficientIntrinsicDerivedComparisonPushforward (SpTowerShriek.R l E n)
          (𝐏 ↘ S)).app M ≫
        (proEtaleConstantRingPushforward (SpTowerShriek.R l E n) (𝐏 ↘ S)).rightDerivedFunctor.map
          ((sfIntrinsicDerivedOpenId (SpTowerShriek.R l E n) 𝐏).inv.app
            ((finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n)).obj M))))
    (fun N hN ↦ bijective_map_finiteCoefficientIntrinsicDerivedComparison 𝐏
      (SpTowerShriek.R l E n) hM
      (Etale.DerivedCategory.boundedConstructibleFiniteTor.shift
        (Etale.constructibleFiniteTor_tensor 𝚲 𝐏
          (Etale.constructibleFiniteTor_leftDerivedUpperStar _ (𝐏 ↘ S) hN)
          (Etale.boundedConstructibleFiniteTor_tateObject 𝚲 𝐏 1)) (2 * 1)))
    (fun N hN ↦ bijective_map_finiteCoefficientIntrinsicDerivedComparison S
      (SpTowerShriek.R l E n) hRM hN)
    (fun N' hN' ↦ exists_constructibleFiniteTor_iso S (SpTowerShriek.R l E n) hN')
    (u₁ := levelKernelPreUnit l E 𝐜 b hP ch n κn
        ((finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n)).obj M))
    (u₂ := inv ((eqToHom (congrArg (fun f ↦ levelTwistedPullback l E f hP ch n)
          (Category.id_comp (𝐏 ↘ S)).symm)).app _ ≫
        (levelTwistShift l E hP ch n).map
          ((levelBaseChange l E _ 𝐜 n).app ((levelOpen l E 𝐜 b n).obj
            ((finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n)).obj M)))))
    (by transport_exact key) N hN
  exact univ

/-- **Level kernel units from étale diagonal classes.** Let `κn` be a level `n` diagonal kernel of
the projective line given by an étale diagonal class (`IsEtaleClassLevelKernel`). Then for every
constructible complex `K` of finite Tor dimension on `P` and every such complex `N` on `S`, the
map `β ↦ u_K ≫ G_n β` from `Rq_* K ⟶ N` to `K ⟶ G_n N` is bijective, where `u_K` is the level `n`
kernel pre-unit of `κn` at `K` followed by the inverse of base change. -/
theorem bijective_levelKernelPreUnit_of_isEtaleClassLevelKernel (k : Type u) [Field k]
    [NeZero (l : k)] (b : SpTowerShriek.Base l E) [S.Over (Spec (.of k))]
    [IsSeparated (S ↘ Spec (.of k))] [LocallyOfFiniteType (S ↘ Spec (.of k))]
    [QuasiCompact (S ↘ Spec (.of k))] (hP : IsUnit (l : Γ(𝐏, ⊤)))
    (ch : SpTowerClasses.Chern l E 𝐏) (n : ℕ)
    (κn : levelKernelSource l E 𝐜 n ⟶ levelKernelTarget l E 𝐜 hP ch n)
    (h : letI := b.finite n
      haveI : NeZero (ringChar 𝚲) := ⟨CharP.ringChar_ne_zero_of_finite 𝚲⟩
      haveI : HasInvertibleExponent 𝚲 S := .of_hom (S ↘ Spec (.of k))
      haveI : HasInvertibleExponent 𝚲 𝐏 := .of_hom (𝐏 ↘ S)
      IsEtaleClassLevelKernel l E S n hP ch κn)
    (K : proEtaleDerivedCategory 𝐏 (SpTowerShriek.R l E n))
    (hK : spFiniteConstructibleTor 𝐏 (SpTowerShriek.R l E n) K)
    (N : proEtaleDerivedCategory S (SpTowerShriek.R l E n))
    (hN : spFiniteConstructibleTor S (SpTowerShriek.R l E n) N)
    [IsIso ((levelBaseChange l E _ 𝐜 n).app ((levelOpen l E 𝐜 b n).obj K))] :
    Function.Bijective fun β : (SpTowerShriek.finiteF l E b 𝐜 n).obj K ⟶ N ↦
      levelKernelPreUnit l E 𝐜 b hP ch n κn K ≫
        inv ((eqToHom (congrArg (fun f ↦ levelTwistedPullback l E f hP ch n)
            (Category.id_comp (𝐏 ↘ S)).symm)).app _ ≫
          (levelTwistShift l E hP ch n).map
            ((levelBaseChange l E _ 𝐜 n).app ((levelOpen l E 𝐜 b n).obj K))) ≫
        (levelTwistedPullback l E (𝐏 ↘ S) hP ch n).map β := by
  have := b.finite n
  obtain ⟨M, hM, ⟨e⟩⟩ := exists_constructibleFiniteTor_iso 𝐏 (SpTowerShriek.R l E n) hK
  have hbc : IsIso ((levelBaseChange l E _ 𝐜 n).app ((levelOpen l E 𝐜 b n).obj
      ((finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n)).obj M))) :=
    (NatTrans.isIso_app_iff_of_iso _ ((levelOpen l E 𝐜 b n).mapIso e)).2 inferInstance
  have univ := bijective_levelKernelPreUnit_comparison l E S k b hP ch n κn h M hM N hN
  have hp : levelKernelPreUnit l E 𝐜 b hP ch n κn K ≫
      (levelOpen l E 𝐜 b n ⋙ proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n)
        (pullback.fst (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)) ⋙ levelKernelTarget l E 𝐜 hP ch n).map e.inv =
      e.inv ≫ levelKernelPreUnit l E 𝐜 b hP ch n κn
        ((finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n)).obj M) :=
    ((levelDiagonalUnit l E 𝐜 b n ≫ Functor.whiskerLeft (levelOpen l E 𝐜 b n ⋙
      proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n)
        (pullback.fst (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))) κn).naturality e.inv).symm
  have hr := (Functor.whiskerLeft (SpTowerShriek.finiteF l E b 𝐜 n)
      (eqToHom (congrArg (fun f ↦ levelTwistedPullback l E f hP ch n)
        (Category.id_comp (𝐏 ↘ S)).symm)) ≫
      Functor.whiskerLeft (levelOpen l E 𝐜 b n)
        (Functor.whiskerRight (levelBaseChange l E _ 𝐜 n)
          (levelTwistShift l E hP ch n))).naturality e.inv
  exact bijective_comp_inv_comp_map_of_iso (F := SpTowerShriek.finiteF l E b 𝐜 n)
    (G := levelTwistedPullback l E (𝐏 ↘ S) hP ch n) e.symm _ _
    ((eqToHom (congrArg (fun f ↦ levelTwistedPullback l E f hP ch n)
        (Category.id_comp (𝐏 ↘ S)).symm)).app _ ≫
      (levelTwistShift l E hP ch n).map
        ((levelBaseChange l E _ 𝐜 n).app ((levelOpen l E 𝐜 b n).obj K)))
    ((eqToHom (congrArg (fun f ↦ levelTwistedPullback l E f hP ch n)
        (Category.id_comp (𝐏 ↘ S)).symm)).app _ ≫
      (levelTwistShift l E hP ch n).map
        ((levelBaseChange l E _ 𝐜 n).app ((levelOpen l E 𝐜 b n).obj
          ((finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n)).obj M))))
    _ hp hr N univ

end KernelUnit

section Tower

/-- **The diagonal kernel of the projective line on towers, through étale diagonal classes.**
There is a diagonal kernel `κ : a_* Δ_* Δ^* N ⟶ (a_* N)(1)[2]` on towers on `W = P ×_S P` such
that every level `n` diagonal kernel `κn` realizing `κ` at level `n` is given by an étale diagonal
class (`IsEtaleClassLevelKernel`). -/
theorem exists_towerDiagonalKernel_etaleClass_projectiveLine (k : Type u) [Field k]
    [NeZero (l : k)] (b : SpTowerShriek.Base l E) (o : SpTowerShriek.Operations l E b)
    (q : Coordinates l E b) [S.Over (Spec (.of k))] [IsSeparated (S ↘ Spec (.of k))]
    [LocallyOfFiniteType (S ↘ Spec (.of k))] [QuasiCompact (S ↘ Spec (.of k))]
    (hP : IsUnit (l : Γ(𝐏, ⊤))) (c : SpTowerClasses.Chern l E 𝐏) (hc : c.Normalized l E)
    (t : SpTowerClasses.Twisting l E c) :
    ∃ κ : towerKernelSource l E 𝐜 b o q ⟶ towerKernelTarget l E 𝐜 b o q t,
      ∀ (n : ℕ) (κn : levelKernelSource l E 𝐜 n ⟶ levelKernelTarget l E 𝐜 hP c n),
        (∀ N, (spDerivedCoefficientEvaluation l E 𝐏 (q.abelian 𝐏) n).map (κ.app N) ≫
            (towerKernelTargetEvaluationIso l E 𝐜 b o q hP t n).hom.app N =
          (towerKernelSourceEvaluationIso l E 𝐜 b o q n).hom.app N ≫ κn.app _) →
        letI := b.finite n
        haveI : NeZero (ringChar 𝚲) := ⟨CharP.ringChar_ne_zero_of_finite 𝚲⟩
        haveI : HasInvertibleExponent 𝚲 S := .of_hom (S ↘ Spec (.of k))
        haveI : HasInvertibleExponent 𝚲 𝐏 := .of_hom (𝐏 ↘ S)
        IsEtaleClassLevelKernel l E S n hP c κn := by
  sorry

end Tower

end AlgebraicGeometry.ProEtale.SpTowerCalculus
