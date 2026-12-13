/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.CartierReductionData
public import WeilConjectures.AlgebraicGeometry.PrincipalCartierTorsorFrame

/-!
# The pole boundary of a principal Cartier divisor

Let `0 → L → ℤ → Q → 0` be a short exact sequence of abelian sheaves on `X_ét` in which `L`
corepresents the sections over an étale `U ⟶ X`, with `L ⟶ ℤ` corresponding to `1`; for
`U` the complement of a closed subscheme `D` this is `0 → j_! ℤ → ℤ → i_* ℤ → 0`. An extension
`0 → G → E → Q → 0` admitting a global section `s` of `E` over `1 ∈ Q` and a section `g` of
`G` over `U` with `g + s|_U = 0` is the pushout of `0 → L → ℤ → Q → 0` along `-g : L ⟶ G`
(`AlgebraicGeometry.Etale.extClass_eq_comp_of_globalSection`).

For the principal divisor `D = V(f)` the frame torsor of `𝒪(D)` has the global frame `e`, and the
canonical section on the complement is `f · e`
(`AlgebraicGeometry.Etale.principalCartierTorsorFrame`). Hence the pole boundary
`AlgebraicGeometry.Etale.cartierPoleBoundary` of `D` is the boundary of `0 → j_! ℤ → ℤ → i_* ℤ → 0`
applied to `-f|_{U} = f⁻¹` (`AlgebraicGeometry.Etale.cartierPoleBoundary_principal`).

## References

* [Stacks, Tags 03AJ and 0A45]
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite

namespace AlgebraicGeometry.Etale

/-- An extension `0 → G → E → Q → 0` with a global section `s` of `E` lifting `1 ∈ Q`, and a
section `g` of `G` over `U` with `g + s|_U = 0`, is the pushout along `-g : L ⟶ G` of a short
exact sequence `0 → L → ℤ → Q → 0` in which `L` corepresents the sections over `U` and
`L ⟶ ℤ` corresponds to `1`. -/
theorem extClass_eq_comp_of_globalSection (X : Scheme.{u})
    {G Q L E : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}} (U : X.Etale)
    (t : L ⟶ supportedIntegralConstant X) (q : supportedIntegralConstant X ⟶ Q)
    (htq : t ≫ q = 0) (hT : (ShortComplex.mk t q htq).ShortExact)
    (η : ∀ A : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1},
      (L ⟶ A) ≃+ A.obj.obj (op U))
    (hη : ∀ {A B} (f : A ⟶ B) (g : L ⟶ A), η B (g ≫ f) = f.hom.app (op U) (η A g))
    (hηt : η (supportedIntegralConstant X) t = (toSheafify X.smallEtaleTopology
      ((Functor.const X.Etaleᵒᵖ).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ)))).app (op U) ⟨1⟩)
    (a : G ⟶ E) (b : E ⟶ Q) (hab : a ≫ b = 0) (hE : (ShortComplex.mk a b hab).ShortExact)
    (s : E.obj.obj (op (Scheme.Etale.mk (𝟙 X))))
    (hs : b.hom.app _ s = q.hom.app _ (supportedIntegralOne X))
    (g : G.obj.obj (op U))
    (hg : a.hom.app (op U) g +
      E.obj.map ((MorphismProperty.Over.mkIdTerminal @AlgebraicGeometry.Etale X).from U).op s =
        0) :
    hE.extClass = hT.extClass.comp (Ext.mk₀ (-(η G).symm g)) (add_zero 1) := by
  let hX := MorphismProperty.Over.mkIdTerminal @AlgebraicGeometry.Etale X
  let adj := constantSheafAdj X.smallEtaleTopology AddCommGrpCat.{u + 1} hX
  let one := (toSheafify X.smallEtaleTopology
    ((Functor.const X.Etaleᵒᵖ).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ))))
  -- the morphism `ℤ ⟶ E` given by the global section `s`
  let σ : supportedIntegralConstant X ⟶ E := (adj.homEquiv _ _).symm
    (AddCommGrpCat.ofHom ((zmultiplesHom _ s).comp AddEquiv.ulift.toAddMonoidHom))
  have hσ : σ.hom.app (op (Scheme.Etale.mk (𝟙 X))) (supportedIntegralOne X) = s := by
    have h := constantSheafAdj_homEquiv_apply X.smallEtaleTopology AddCommGrpCat.{u + 1} hX _ _ σ
    rw [Equiv.apply_symm_apply] at h
    have h' := congrArg (fun φ ↦ φ ⟨1⟩) (congrArg AddCommGrpCat.Hom.hom h)
    simp only [AddCommGrpCat.hom_ofHom, AddCommGrpCat.hom_comp] at h'
    exact h'.symm.trans (one_smul ℤ s)
  have hone : one.app (op U) ⟨1⟩ =
      (supportedIntegralConstant X).obj.map (hX.from U).op (supportedIntegralOne X) := by
    have h := ConcreteCategory.congr_hom (one.naturality (hX.from U).op) (ULift.up 1)
    simp only [Functor.const_obj_obj, Functor.const_obj_map, ConcreteCategory.comp_apply] at h
    exact h
  have hσU : σ.hom.app (op U) (one.app (op U) ⟨1⟩) = E.obj.map (hX.from U).op s := by
    rw [hone, ← hσ, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      σ.hom.naturality]
  -- the morphism of short exact sequences
  have h₁ : t ≫ σ = (-(η G).symm g) ≫ a := by
    apply (η E).injective
    rw [hη, hη, hηt, hσU, map_neg, AddEquiv.apply_symm_apply, map_neg]
    exact eq_neg_of_add_eq_zero_right hg
  have h₂ : σ ≫ b = q := by
    apply (adj.homEquiv _ _).injective
    rw [constantSheafAdj_homEquiv_apply, constantSheafAdj_homEquiv_apply]
    apply AddCommGrpCat.hom_ext_uliftInt
    exact (congrArg (b.hom.app _) hσ).trans hs
  have hh := hT.extClass_naturality hE
    (ShortComplex.homMk (-(η G).symm g) σ (𝟙 _) h₁.symm (by simpa using h₂))
  exact (Ext.mk₀_id_comp hE.extClass).symm.trans hh.symm

/-- **The pole boundary of a principal Cartier divisor.** Let `i : V(f) ⟶ T` be cut out by a
global function `f` with invertible ideal, and let `0 → L → ℤ → i_* ℤ → 0` be a short exact
sequence in which `L` corepresents the sections over the complement `T_f` and `L ⟶ ℤ`
corresponds to `1` (for instance `0 → j_! ℤ → ℤ → i_* ℤ → 0`). Then the pole boundary
`β ∈ Ext¹(i_* ℤ, 𝔾ₘ)` is the boundary of this sequence applied to `-f|_{T_f} = f⁻¹`, read as a
morphism `L ⟶ 𝔾ₘ`. -/
theorem cartierPoleBoundary_principal (T : Scheme.{u}) (f : Γ(T, ⊤))
    (hI : (T.zeroLocusSubschemeι {f}).ker.IsInvertible)
    {L : Sheaf T.smallEtaleTopology AddCommGrpCat.{u + 1}} (t : L ⟶ supportedIntegralConstant T)
    (htq : t ≫ supportedIntegralUnit (T.zeroLocusSubschemeι {f}) = 0)
    (hT : (ShortComplex.mk t _ htq).ShortExact)
    (η : ∀ A : Sheaf T.smallEtaleTopology AddCommGrpCat.{u + 1},
      (L ⟶ A) ≃+ A.obj.obj (op (Scheme.Etale.mk (T.basicOpen f).ι)))
    (hη : ∀ {A B} (φ : A ⟶ B) (g : L ⟶ A),
      η B (g ≫ φ) = φ.hom.app (op (Scheme.Etale.mk (T.basicOpen f).ι)) (η A g))
    (hηt : η (supportedIntegralConstant T) t = (toSheafify T.smallEtaleTopology
      ((Functor.const T.Etaleᵒᵖ).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ)))).app
        (op (Scheme.Etale.mk (T.basicOpen f).ι)) ⟨1⟩) :
    cartierPoleBoundary (T.zeroLocusSubschemeι {f}) hI =
      hT.extClass.comp (Ext.mk₀ (-(η T.gmSheaf).symm ⟨Additive.ofMul (T.basicOpenUnit f)⟩))
        (add_zero 1) := by
  let i := T.zeroLocusSubschemeι {f}
  let := hI.isInvertible_dual_toModules
  let := Scheme.Modules.IsInvertible.sheafOfModules_isInvertible
    (Scheme.Modules.dual i.ker.toModules)
  let hX := MorphismProperty.Over.mkIdTerminal @AlgebraicGeometry.Etale T
  have hW : ((T.basicOpen f : T.Opens) : Set T) = (Set.range i.base)ᶜ := by
    rw [Scheme.range_zeroLocusSubschemeι_singleton, compl_compl, Scheme.Opens.range_ι]
  obtain ⟨τ, E, a, b, hab, hE, φ, hτ, hφ, hb, hzero, hβ⟩ :=
    (Classical.choose_spec (cartierPoleBoundary_existsUnique i hI)).1 _ hW
  obtain ⟨e, he⟩ := principalCartierTorsorFrame T f hI
  have hτe := he τ hτ
  have hs : b.hom.app _ (φ.hom.app (op (Scheme.Etale.mk (𝟙 T))) e) =
      (supportedIntegralUnit i).hom.app _ (supportedIntegralOne T) := by
    rw [hb]
    have h1 : hX.from (Scheme.Etale.mk (𝟙 T)) = 𝟙 _ := hX.hom_ext _ _
    rw [h1, op_id, CategoryTheory.Functor.map_id]
    rfl
  refine hβ.trans (extClass_eq_comp_of_globalSection T _ t _ htq hT η hη hηt a b hab hE _ hs
    _ ?_)
  have hn := ConcreteCategory.congr_hom
    (φ.hom.naturality (hX.from (Scheme.Etale.mk (T.basicOpen f).ι)).op) e
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hn
  rw [← hzero, hτe, hφ]
  congr 1
  exact hn.symm

/-- **The supported Kummer boundary of a principal Cartier divisor.** For `i : V(f) ⟶ T` with
invertible ideal and `0 → L → ℤ → i_* ℤ → 0` as in
`AlgebraicGeometry.Etale.cartierPoleBoundary_principal`, the normalized supported Kummer boundary
`κ ∈ Ext²(i_* A, μ_N ⊗ A)` satisfies: its integral image is the boundary of
`0 → L → ℤ → i_* ℤ → 0` applied to `f⁻¹ : L ⟶ 𝔾ₘ`, followed by the Kummer boundary
`𝔾ₘ ⟶ μ_N[1]` and the coefficient map `μ_N ⟶ μ_N ⊗ A`. -/
theorem supportedKummerBoundary_principal (A : Type (u + 1)) [CommRing A] (N : ℕ)
    (hA : (N : A) = 0) (T : Scheme.{u}) (f : Γ(T, ⊤))
    (hI : (T.zeroLocusSubschemeι {f}).ker.IsInvertible) (hN : IsUnit (N : Γ(T, ⊤)))
    (κ : Ext ((lowerStar (ModuleCat.{u + 1} A) (T.zeroLocusSubschemeι {f})).obj
      (ordinaryFiniteConstant A (T.zeroLocusSubscheme {f})))
      (Scheme.finiteEtaleTateLine T N A hA) 2)
    (hκ : SupportedKummerBoundary A N hA (T.zeroLocusSubschemeι {f}) hI hN κ)
    {L : Sheaf T.smallEtaleTopology AddCommGrpCat.{u + 1}} (t : L ⟶ supportedIntegralConstant T)
    (htq : t ≫ supportedIntegralUnit (T.zeroLocusSubschemeι {f}) = 0)
    (hT : (ShortComplex.mk t _ htq).ShortExact)
    (η : ∀ A : Sheaf T.smallEtaleTopology AddCommGrpCat.{u + 1},
      (L ⟶ A) ≃+ A.obj.obj (op (Scheme.Etale.mk (T.basicOpen f).ι)))
    (hη : ∀ {A B} (φ : A ⟶ B) (g : L ⟶ A),
      η B (g ≫ φ) = φ.hom.app (op (Scheme.Etale.mk (T.basicOpen f).ι)) (η A g))
    (hηt : η (supportedIntegralConstant T) t = (toSheafify T.smallEtaleTopology
      ((Functor.const T.Etaleᵒᵖ).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ)))).app
        (op (Scheme.Etale.mk (T.basicOpen f).ι)) ⟨1⟩) :
    (Ext.mk₀ (supportedIntegralGenerator A (T.zeroLocusSubschemeι {f}))).comp
        (κ.mapExactFunctor (moduleAbelianForget A T)) (zero_add 2) =
      ((hT.extClass.comp (Ext.mk₀ (-(η T.gmSheaf).symm ⟨Additive.ofMul (T.basicOpenUnit f)⟩))
          (add_zero 1)).comp (T.kummerSequence_shortExact N hN).extClass (rfl : 1 + 1 = 2)).comp
        (Ext.mk₀ (ordinaryFiniteRootMap A N hA T)) (add_zero 2) := by
  let i := T.zeroLocusSubschemeι {f}
  let := hI.isInvertible_dual_toModules
  let := Scheme.Modules.IsInvertible.sheafOfModules_isInvertible
    (Scheme.Modules.dual i.ker.toModules)
  have hW : ((T.basicOpen f : T.Opens) : Set T) = (Set.range i.base)ᶜ := by
    rw [Scheme.range_zeroLocusSubschemeι_singleton, compl_compl, Scheme.Opens.range_ι]
  unfold SupportedKummerBoundary at hκ
  obtain ⟨τ, E, a, b, hab, hE, φ, hτ, hφ, hb, hzero, hext⟩ := hκ _ hW
  have hspec : CartierPoleBoundarySpec i hI hE.extClass := by
    intro W' hW'
    obtain rfl : W' = T.basicOpen f := SetLike.coe_injective (hW'.trans hW.symm)
    exact ⟨τ, E, a, b, hab, hE, φ, hτ, hφ, hb, hzero, rfl⟩
  have hβ : hE.extClass = cartierPoleBoundary i hI :=
    (Classical.choose_spec (cartierPoleBoundary_existsUnique i hI)).2 _ hspec
  rw [hext, hβ, cartierPoleBoundary_principal T f hI t htq hT η hη hηt]

end AlgebraicGeometry.Etale
