module

public import WeilConjectures.EtaleCohomology.Purity.Smooth.ReductionTateTwist
public import WeilConjectures.SixFunctors.Etale.ScalarExtension.Monoidal

open CategoryTheory AlgebraicGeometry

variable {Λ Λ' : Type 1} [CommRing Λ] [CommRing Λ'] (ρ : Λ →+* Λ') (X : Scheme.{0})

example : (inferInstance : (Sheaf.extendScalars X.smallEtaleTopology ρ).Monoidal) =
    Sheaf.monoidal_extendScalars _ _ := rfl

set_option pp.explicit true in
#check (inferInstance : (Sheaf.extendScalars X.smallEtaleTopology ρ).Monoidal)

example : (inferInstance : (Sheaf.extendScalars X.smallEtaleTopology ρ).Monoidal) =
    Etale.monoidal_sheafExtendScalars ρ X := rfl
