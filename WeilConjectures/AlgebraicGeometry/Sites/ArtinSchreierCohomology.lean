/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Sites.ArtinSchreier
public import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences

/-!
# `H¹(X_ét, ℤ/p)` of an affine scheme in characteristic `p`

Let `X` be an affine scheme on which the prime `p` vanishes. Since `H¹(X_ét, 𝔾ₐ) = 0`, the long
exact sequence of the Artin–Schreier sequence `0 → ℤ/p → 𝔾ₐ → 𝔾ₐ → 0` gives

```
  Γ(X, 𝒪) ──℘──▶ Γ(X, 𝒪) ──δ──▶ H¹(X_ét, ℤ/p) ──▶ 0,     ℘(x) = xᵖ - x,
```

so `H¹(X_ét, ℤ/p) ≅ Γ(X, 𝒪)/℘Γ(X, 𝒪)`.

## Main definitions

- `AlgebraicGeometry.Scheme.sheafHOneConstantZModAddEquiv`:
  `H¹(X_ét, ℤ/p) ≃+ Γ(X, 𝒪)/℘Γ(X, 𝒪)` for an affine scheme `X` with `p = 0` in `Γ(X, 𝒪)`.

## Main statements

- `AlgebraicGeometry.Scheme.nonempty_sheafHOne_constantZMod_addEquiv_of_charP`:
  `H¹(U_ét, ℤ/p) ≅ Γ(U, 𝒪)/℘Γ(U, 𝒪)` for an affine scheme `U`
  over an algebraically closed field of characteristic `p`.
- `AlgebraicGeometry.Scheme.sheafH_constantZMod_of_isAffine_of_charP`: for an affine scheme `U`
  over an algebraically closed field of characteristic `p`, `H¹(U_ét, ℤ/p) ≅ Γ(U, 𝒪)/℘Γ(U, 𝒪)`
  and `Hᵠ(U_ét, ℤ/p) = 0` for `q > 1`.
-/

@[expose] public section

universe u

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u}) (p : ℕ) [Fact p.Prime] (hp : (p : Γ(X, ⊤)) = 0)

/-- The connecting map `Γ(X, 𝒪) → H¹(X_ét, ker ℘)` of the Artin–Schreier sequence. -/
noncomputable def artinSchreierδ :
    Γ(X, ⊤) →+ Sheaf.H (kernel (X.gaArtinSchreier p hp)) 1 :=
  (Sheaf.H.δ (X.artinSchreierSequence_shortExact p hp) 0 1 rfl).comp
    ((Sheaf.H.equiv₀ X.gaSheaf (MorphismProperty.Over.mkIdTerminal @Etale X)).symm.toAddMonoidHom
      |>.comp AddEquiv.ulift.symm.toAddMonoidHom)

/-- The connecting map is surjective, as `H¹(X_ét, 𝔾ₐ) = 0` on an affine scheme. -/
lemma surjective_artinSchreierδ [IsAffine X] : Function.Surjective (X.artinSchreierδ p hp) := by
  intro x
  have : Subsingleton (Sheaf.H (X.artinSchreierSequence p hp).X₂ 1) :=
    X.subsingleton_sheafH_gaSheaf_of_isAffine 0
  obtain ⟨y, rfl⟩ := Sheaf.H.longSequence_exact₁ (X.artinSchreierSequence_shortExact p hp) x
    (Subsingleton.elim _ _) (n₀ := 0) rfl
  refine ⟨ULift.down ((Sheaf.H.equiv₀ X.gaSheaf
    (MorphismProperty.Over.mkIdTerminal @Etale X)) y), ?_⟩
  exact congrArg (Sheaf.H.δ (X.artinSchreierSequence_shortExact p hp) 0 1 rfl)
    ((Sheaf.H.equiv₀ X.gaSheaf (MorphismProperty.Over.mkIdTerminal @Etale X)).symm_apply_apply y)

/-- The kernel of the connecting map is the image of `℘` on global sections. -/
lemma ker_artinSchreierδ :
    (X.artinSchreierδ p hp).ker = (artinSchreierAddHom p hp).range := by
  set hT := MorphismProperty.Over.mkIdTerminal @Etale X
  have hS := X.artinSchreierSequence_shortExact p hp
  ext x
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := Sheaf.H.longSequence_equiv₀_exact₃ hS hT (ULift.up x) hx
    exact ⟨ULift.down (α := Γ(X, ⊤)) y, congrArg ULift.down hy⟩
  · rintro ⟨y, rfl⟩
    have e : (Sheaf.H.equiv₀ X.gaSheaf hT).symm (ULift.up (artinSchreierAddHom p hp y)) =
        Sheaf.H.map (X.artinSchreierSequence p hp).g 0
          ((Sheaf.H.equiv₀ X.gaSheaf hT).symm (ULift.up y)) :=
      (Sheaf.H.equiv₀_symm_naturality hT (X.artinSchreierSequence p hp).g _).symm
    change Sheaf.H.δ hS 0 1 rfl ((Sheaf.H.equiv₀ X.gaSheaf hT).symm
      (ULift.up (artinSchreierAddHom p hp y))) = 0
    rw [e]
    generalize (Sheaf.H.equiv₀ X.gaSheaf hT).symm (ULift.up y) = z
    change (z.comp (Abelian.Ext.mk₀ (X.artinSchreierSequence p hp).g) (add_zero 0)).comp
      hS.extClass (zero_add 1) = 0
    rw [Abelian.Ext.comp_assoc (a₂₃ := 1) _ _ _ (add_zero 0) (zero_add 1) rfl, hS.comp_extClass,
      Abelian.Ext.comp_zero]

/-- **`H¹` of `ℤ/p` on an affine scheme in characteristic `p`.** For an affine scheme `X` with
`p = 0` in `Γ(X, 𝒪)`, `H¹(X_ét, ℤ/p) ≅ Γ(X, 𝒪)/℘Γ(X, 𝒪)` where `℘(x) = xᵖ - x`. -/
noncomputable def sheafHOneConstantZModAddEquiv [IsAffine X] :
    Sheaf.H (X.constantZMod p) 1 ≃+ Γ(X, ⊤) ⧸ (artinSchreierAddHom p hp).range :=
  ((Sheaf.functorH _ 1).mapIso
      (X.constantZModIsoKernelGaArtinSchreier p hp)).addCommGroupIsoToAddEquiv.trans
    ((QuotientAddGroup.quotientKerEquivOfSurjective _ (X.surjective_artinSchreierδ p hp)).symm.trans
      (QuotientAddGroup.quotientAddEquivOfEq (X.ker_artinSchreierδ p hp)))

/-- **`H¹` of `ℤ/p` on an affine scheme over an algebraically closed field of characteristic
`p`.** `H¹(U_ét, ℤ/p) ≅ Γ(U, 𝒪)/(φ - 1)Γ(U, 𝒪)` for the Frobenius `φ(a) = aᵖ`. -/
theorem nonempty_sheafHOne_constantZMod_addEquiv_of_charP {k : Type u} [Field k] [IsAlgClosed k]
    [CharP k p] (U : Scheme.{u}) [IsAffine U] (f : U ⟶ Spec (.of k)) :
    ∃ hp : (p : Γ(U, ⊤)) = 0,
      Nonempty (Sheaf.H (U.constantZMod p) 1 ≃+ Γ(U, ⊤) ⧸ (artinSchreierAddHom p hp).range) := by
  have hp : (p : Γ(U, ⊤)) = 0 := by
    rw [← map_natCast ((ΓSpecIso (.of k)).inv ≫ f.appTop).hom, CharP.cast_eq_zero, map_zero]
  exact ⟨hp, ⟨U.sheafHOneConstantZModAddEquiv p hp⟩⟩

/-- **`ℤ/p`-cohomology of an affine scheme over an algebraically closed field of
characteristic `p`.**
`H¹(U_ét, ℤ/p) ≅ Γ(U, 𝒪)/(φ - 1)Γ(U, 𝒪)` for the Frobenius `φ(a) = aᵖ`, and
`Hᵠ(U_ét, ℤ/p) = 0` for `q > 1`. -/
theorem sheafH_constantZMod_of_isAffine_of_charP {k : Type u} [Field k] [IsAlgClosed k]
    [CharP k p] (U : Scheme.{u}) [IsAffine U] (f : U ⟶ Spec (.of k)) :
    ∃ hp : (p : Γ(U, ⊤)) = 0,
      Nonempty (Sheaf.H (U.constantZMod p) 1 ≃+ Γ(U, ⊤) ⧸ (artinSchreierAddHom p hp).range) ∧
      ∀ q, 1 < q → Subsingleton (Sheaf.H (U.constantZMod p) q) := by
  obtain ⟨hp, he⟩ := U.nonempty_sheafHOne_constantZMod_addEquiv_of_charP p f
  exact ⟨hp, he, fun q hq ↦ U.subsingleton_sheafH_constantZMod_of_isAffine p hp q hq⟩

end AlgebraicGeometry.Scheme
