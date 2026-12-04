import WeilConjectures.CategoryTheory.DerivedCategory.Complete.Defs

open CategoryTheory Limits MonoidalCategory Opposite

universe w v' u' u

namespace HistoricalR2Shared

variable {C : Type (u + 1)} [Category.{u} C] [EssentiallySmall.{u + 1} C]
  (J : GrothendieckTopology C) {R : Type (u + 1)} [CommRing R] (I : Ideal R)

noncomputable def localDiagram
    [MonoidalCategory (DerivedCategory (Sheaf J (ModuleCat.{u + 1} R)))]
    (K : DerivedCategory (Sheaf J (ModuleCat.{u + 1} R))) :
    ℕᵒᵖ ⥤ DerivedCategory (Sheaf J (ModuleCat.{u + 1} R)) :=
  DerivedCategory.quotPowFunctor J I ⋙ tensorLeft K

noncomputable def sharedInlineCone
    [MonoidalCategory (DerivedCategory (Sheaf J (ModuleCat.{u + 1} R)))]
    (K : DerivedCategory (Sheaf J (ModuleCat.{u + 1} R))) :
    Cone (DerivedCategory.quotPowFunctor J I ⋙ tensorLeft K) :=
  ((tensorLeft K).mapCone (DerivedCategory.quotPowCone J I)).extend (ρ_ K).inv

noncomputable def sharedNamedCone
    [MonoidalCategory (DerivedCategory (Sheaf J (ModuleCat.{u + 1} R)))]
    (K : DerivedCategory (Sheaf J (ModuleCat.{u + 1} R))) :
    Cone (localDiagram J I K) :=
  ((tensorLeft K).mapCone (DerivedCategory.quotPowCone J I)).extend (ρ_ K).inv

end HistoricalR2Shared
