import WeilConjectures.CategoryTheory.DerivedCategory.HasMonoidalDerivedCategory
import WeilConjectures.CategoryTheory.GrothendieckAbelian.Sheaf
import WeilConjectures.CategoryTheory.GrothendieckAbelian.Monoidal.FlatResolution
import WeilConjectures.CategoryTheory.GrothendieckAbelian.Monoidal.TensorColimits
import WeilConjectures.Mathlib.CategoryTheory.Sites.Monoidal
import WeilConjectures.SixFunctors.Etale.UpperLowerStar.Defs
import WeilConjectures.CategoryTheory.Monoidal.Instances.CochainComplex
import WeilConjectures.CategoryTheory.Monoidal.Instances.DerivedCategory

open CategoryTheory Limits MonoidalCategory
open AlgebraicGeometry Scheme

universe u' u

namespace Round16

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

end Round16

open Lean Elab Command Meta

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let some info := env.find? `Round16.directTensorControl
    | throwError "missing direct control"
  let value := info.value! true
  let startCheck ← IO.monoMsNow
  let .ok inferred := Kernel.check env default value
    | throwError "Kernel.check failed"
  let stopCheck ← IO.monoMsNow
  let startEq ← IO.monoMsNow
  let .ok result := Kernel.isDefEq env default inferred info.type
    | throwError "Kernel.isDefEq failed"
  let stopEq ← IO.monoMsNow
  logInfo m!"check_ms={stopCheck-startCheck} defeq={result} defeq_ms={stopEq-startEq} structural={inferred == info.type}"
  logInfo m!"stored={info.type.getAppFn} inferred={inferred.getAppFn}"
