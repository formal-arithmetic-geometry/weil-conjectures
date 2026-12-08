import WeilConjectures.CategoryTheory.DerivedCategory.Complete.Defs

open Lean Elab Command Meta

private def hint (info : ConstantInfo) : String :=
  match info with
  | .defnInfo d => match d.hints with
    | .opaque => "opaque"
    | .abbrev => "abbrev"
    | .regular h => s!"regular:{h}"
  | _ => "not-definition"

run_cmd do
  let env ← getEnv
  for name in #[``CategoryTheory.MonoidalCategory.tensorLeft,
      ``CategoryTheory.MonoidalCategory.curriedTensor,
      ``CategoryTheory.Functor.obj,
      ``CategoryTheory.Functor.comp,
      ``DerivedCategory.monoidalCategoryOfMonoidalClosedBraidedCategory,
      ``CategoryTheory.MonoidalCategoryStruct.tensorObj] do
    let some info := env.find? name | throwError m!"missing {name}"
    let value := match info with
      | .defnInfo _ => s!"{repr (info.value! true)}"
      | _ => "none"
    logInfo m!"AUDIT name={name} levelParams={info.levelParams} hint={hint info} meta={repr (getReducibilityStatusCore env name)} type={repr info.type} value={value}"
