import WeilConjectures.CategoryTheory.DerivedCategory.HasMonoidalDerivedCategory
import WeilConjectures.CategoryTheory.GrothendieckAbelian.Sheaf
import WeilConjectures.CategoryTheory.GrothendieckAbelian.Monoidal.FlatResolution
import WeilConjectures.CategoryTheory.GrothendieckAbelian.Monoidal.TensorColimits
import WeilConjectures.Mathlib.CategoryTheory.Sites.Monoidal
import WeilConjectures.SixFunctors.Etale.UpperLowerStar.Defs
import WeilConjectures.CategoryTheory.Monoidal.Instances.CochainComplex
import WeilConjectures.CategoryTheory.Monoidal.Instances.DerivedCategory

set_option synthInstance.maxHeartbeats 0
set_option maxHeartbeats 0

attribute [-instance] instMonoidalCategoryHomotopyCategoryIntUp_weilConjectures
attribute [-instance] DerivedCategory.monoidalCategoryOfMonoidalClosedBraidedCategory

open CategoryTheory Limits MonoidalCategory
open AlgebraicGeometry Scheme

universe u' u

namespace Round17

variable (A : Type u') [Category.{u + 1} A] [Abelian A] [IsGrothendieckAbelian.{u + 1} A]
  [MonoidalCategory A] [MonoidalPreadditive A] [SymmetricCategory A]
variable (X : Scheme.{u})
variable [MonoidalClosed A] [Abelian.HasFunctorialFlatResolution A]

noncomputable instance directTensorControl :
    (curriedTensor (DerivedCategory (Sheaf X.smallEtaleTopology A))).IsLeftDerivedFunctor₂
      (Functor.LaxMonoidal.μNatTrans DerivedCategory.Qh)
      (HomotopyCategory.quasiIso (Sheaf X.smallEtaleTopology A) (ComplexShape.up ℤ))
      (HomotopyCategory.quasiIso (Sheaf X.smallEtaleTopology A) (ComplexShape.up ℤ)) :=
  DerivedCategory.isLeftDerivedFunctor₂CurriedTensor (Sheaf X.smallEtaleTopology A)

end Round17

