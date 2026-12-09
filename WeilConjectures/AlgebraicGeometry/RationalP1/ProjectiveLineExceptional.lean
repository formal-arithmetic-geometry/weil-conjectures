/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.RationalP1.ProjectiveLineRationalCoefficients
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.Compactification.CompactificationLocalizing

/-!
# The exceptional inverse image along the projective line

Let `k` be a field of characteristic `p ≠ ℓ`, `Y` a separated `k`-scheme of finite type and
`q : ℙ¹_Y ⟶ Y` the projection. For `Λ = E` a finite extension of `ℚ_ℓ` or `Λ = ℚ̄_ℓ`, the
compactly supported direct image `Rq_!` along any compactification of `q` maps
`Loc(D^b_ctf(ℙ¹_Y, Λ))` into `Loc(D^b_ctf(Y, Λ))`, and every right adjoint `q^!` of the resulting
functor is isomorphic to `q^*(1)[2]`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits
namespace AlgebraicGeometry.ProEtale.RationalP1
open CondensedRing

variable (l : ℕ) [Fact l.Prime] (c : Option (PadicAlgCl.FiniteIntermediateField l))
  (k : Type u) [Field k] [Fact (ringChar k).Prime] [Fact (ringChar k ≠ l)]
  (Y : Scheme.{u}) [Y.Over (Spec (.of k))]
  [LocallyOfFiniteType (Y ↘ Spec (.of k))] [QuasiCompact (Y ↘ Spec (.of k))]
  [IsSeparated (Y ↘ Spec (.of k))]

include k in
/-- For `Λ = E` or `ℚ̄_ℓ` and any compactification of `q : ℙ¹_Y ⟶ Y`, the compactly supported
direct image `Rq_!` maps `Loc(D^b_ctf(ℙ¹_Y, Λ))` into `Loc(D^b_ctf(Y, Λ))`. -/
theorem localizingClosureProEtale_rightDerivedLowerShriekOfCompactification
    (compactification : Compactification.BoundaryCompactification (ProjectiveLine Y ↘ Y))
    (A : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (ProjectiveLine Y))
      Ab.{u + 1}) (condensedRingObj (coefficient l c).X (ProjectiveLine Y))))
    (hA : localizingClosureProEtale (coefficient l c).X (ProjectiveLine Y) A) :
    localizingClosureProEtale (coefficient l c).X Y
      ((CondensedRing.rightDerivedLowerShriekOfCompactification (coefficient l c).X
        compactification.obj.obj).obj A) := by
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace (Y ↘ Spec (.of k))
  have : QuasiSeparatedSpace Y := quasiSeparatedSpace_of_quasiSeparated (Y ↘ Spec (.of k))
  have : LocallyOfFiniteType (ProjectiveLine Y ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType ((ProjectiveLine Y ↘ Y) ≫ (Y ↘ Spec (.of k))))
  have : QuasiCompact (ProjectiveLine Y ↘ Spec (.of k)) :=
    inferInstanceAs (QuasiCompact ((ProjectiveLine Y ↘ Y) ≫ (Y ↘ Spec (.of k))))
  have : IsSeparated (ProjectiveLine Y ↘ Spec (.of k)) :=
    inferInstanceAs (IsSeparated ((ProjectiveLine Y ↘ Y) ≫ (Y ↘ Spec (.of k))))
  have : (ProjectiveLine Y ↘ Y).IsOver (Spec (.of k)) := ⟨rfl⟩
  have hΛ : IsLocalizingAdmissibleCoefficient l (coefficient.{u} l c).X := by
    cases c with
    | none => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Iso.refl _⟩))))
    | some E => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨E, ⟨Iso.refl _⟩⟩)))
  exact (compactification_localizing (coefficient l c).X l k (ProjectiveLine Y ↘ Y)
    compactification hΛ).1 A hA

/-- For `Λ = E` or `ℚ̄_ℓ`, `q^! ≅ q^*(1)[2]`: for every compactification of `q : ℙ¹_Y ⟶ Y` and
every right adjoint `G` of the corresponding `Rq_! : Loc(D^b_ctf(ℙ¹_Y, Λ)) ⥤ Loc(D^b_ctf(Y, Λ))`,
`G` is isomorphic to `q^*(1)[2]` under the identifications
`Loc(D^b_ctf(-, Λ)) = Loc(D^b_c(-, Λ))`. -/
theorem exists_localizingLowerShriek_rightAdjoint_iso_exceptional
    (compactification : Compactification.BoundaryCompactification (ProjectiveLine Y ↘ Y))
    (G : (localizingClosureProEtale (coefficient l c).X Y).FullSubcategory ⥤
      (localizingClosureProEtale (coefficient l c).X (ProjectiveLine Y)).FullSubcategory)
    (adjG : localizingLowerShriek (coefficient l c).X compactification.obj.obj
      (localizingClosureProEtale_rightDerivedLowerShriekOfCompactification l c k Y
        compactification) ⊣ G) :
    ∃ (eP : (localizingClosureProEtale (coefficient l c).X (ProjectiveLine Y)).FullSubcategory ≌
        rationalLocalizingCategory (coefficient l c).X (ProjectiveLine Y))
      (eY : (localizingClosureProEtale (coefficient l c).X Y).FullSubcategory ≌
        rationalLocalizingCategory (coefficient l c).X Y),
      Nonempty (eP.functor ⋙ rationalLocalizingInclusion (coefficient l c).X (ProjectiveLine Y) ≅
        (localizingClosureProEtale (coefficient l c).X (ProjectiveLine Y)).ι) ∧
      Nonempty (eY.functor ⋙ rationalLocalizingInclusion (coefficient l c).X Y ≅
        (localizingClosureProEtale (coefficient l c).X Y).ι) ∧
      Nonempty (G ⋙ eP.functor ≅
        eY.functor ⋙ exceptional l c k (ringChar k) (Fact.out : ringChar k ≠ l) Y) :=
  exists_rightAdjoint_iso_exceptional l c k Y compactification _ G adjG

end AlgebraicGeometry.ProEtale.RationalP1
