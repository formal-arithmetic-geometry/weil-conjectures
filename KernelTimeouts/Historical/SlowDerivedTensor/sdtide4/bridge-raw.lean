import WeilConjectures.SixFunctors.Etale.Derived.Tensor

open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  for (label, name) in #[("target-bridge", `DerivedCategory.instMonoidalCategory),
      ("target-bridge-aux1", `DerivedCategory.instMonoidalCategory._aux_1),
      ("target-bridge-aux3", `DerivedCategory.instMonoidalCategory._aux_3),
      ("target-bridge-aux5", `DerivedCategory.instMonoidalCategory._aux_5)] do
    let some info := env.find? name | throwError "missing {name}"
    IO.FS.writeFile s!"results/current-{label}-type.raw" (repr info.type).pretty
    IO.FS.writeFile s!"results/current-{label}-value.raw" (repr (info.value! true)).pretty
    logInfo m!"[RAW] {label} typeSize={info.type.sizeWithoutSharing} valueSize={(info.value! true).sizeWithoutSharing}"
