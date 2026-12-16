/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.RingObjects.Condensed.ContinuousMapRingObjMap
public import WeilConjectures.CategoryTheory.RingObjects.Condensed.IntegersModPow

/-!
# Morphisms `𝒪̲_E ⟶ T̲` induced by continuous ring homomorphisms

A continuous ring homomorphism `φ : 𝒪_E →+* T` to a topological ring induces by postcomposition a
morphism of condensed rings `𝒪̲_E ⟶ T̲` (`Profinite.padicIntegersRingObjMap`). If `T` is discrete,
`φ` factors through some reduction `𝒪_E → 𝒪_E ⧸ ℓⁿ`
(`PadicAlgCl.exists_ne_zero_ringHom_comp_integersModPowMk_eq`), and then so does the morphism of
condensed rings (`Profinite.padicIntegersRingObjMap_comp_integersModPowMk`).
-/

@[expose] public section

universe u

open CategoryTheory MonObj

namespace Profinite

variable (ℓ : ℕ) [Fact ℓ.Prime] (E : Type) [Field E] [Algebra E (PadicAlgCl ℓ)]
  {T : Type} [TopologicalSpace T] [CommRing T] [IsTopologicalRing T]

/-- The morphism `𝒪̲_E ⟶ T̲` of condensed rings induced by a continuous ring homomorphism
`φ : 𝒪_E →+* T`: postcomposition with `φ`. -/
noncomputable def padicIntegersRingObjMap (φ : PadicAlgCl.integers ℓ E →+* T)
    (hφ : letI := PadicAlgCl.normedFieldOfAlgebra ℓ E; Continuous φ) :
    padicIntegersRingObj.{u} ℓ E ⟶ continuousMapRingObj T :=
  letI := PadicAlgCl.normedFieldOfAlgebra ℓ E
  (sheafCompose (coherentTopology Profinite.{u}) (forget₂ RingCat.{u + 1} Ab.{u + 1})).map
    (continuousMapRingSheafMap φ hφ)

instance (φ : PadicAlgCl.integers ℓ E →+* T)
    (hφ : letI := PadicAlgCl.normedFieldOfAlgebra ℓ E; Continuous φ) :
    IsMonHom (padicIntegersRingObjMap.{u} ℓ E φ hφ) :=
  letI := PadicAlgCl.normedFieldOfAlgebra ℓ E
  inferInstanceAs (IsMonHom
    ((sheafCompose (coherentTopology Profinite.{u}) (forget₂ RingCat.{u + 1} Ab.{u + 1})).map
      (continuousMapRingSheafMap φ hφ)))

/-- The morphism induced by the composite `𝒪_E → 𝒪_E ⧸ ℓⁿ → T` of the reduction and `ψ` is the
reduction `𝒪̲_E ⟶ (𝒪_E ⧸ ℓⁿ)̲` followed by the morphism induced by `ψ`. -/
lemma padicIntegersRingObjMap_comp_integersModPowMk (n : ℕ)
    (ψ : PadicAlgCl.integersModPow ℓ E n →+* T) (hψ : Continuous ψ)
    (hφ : letI := PadicAlgCl.normedFieldOfAlgebra ℓ E;
      Continuous (ψ.comp (PadicAlgCl.integersModPowMk ℓ E n))) :
    padicIntegersRingObjMap ℓ E (ψ.comp (PadicAlgCl.integersModPowMk ℓ E n)) hφ =
      (padicIntegersRingObjToIntegersModPow.{u} ℓ E n :
        padicIntegersRingObj ℓ E ⟶ continuousMapRingObj (PadicAlgCl.integersModPow ℓ E n)) ≫
      continuousMapRingObjMap ψ hψ :=
  letI := PadicAlgCl.normedFieldOfAlgebra ℓ E
  ((sheafCompose (coherentTopology Profinite.{u}) (forget₂ RingCat.{u + 1} Ab.{u + 1})).map_comp
    (continuousMapRingSheafMap (PadicAlgCl.integersModPowMk ℓ E n)
      (PadicAlgCl.continuous_integersModPowMk ℓ E n)) (continuousMapRingSheafMap ψ hψ))

end Profinite
