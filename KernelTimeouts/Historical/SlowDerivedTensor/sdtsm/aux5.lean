import WeilConjectures.SixFunctors.Etale.Derived.Tensor

open Lean Elab Command Meta

set_option maxHeartbeats 0 in
run_cmd do
  let env <- getEnv
  let name := `CategoryTheory.Sheaf.monoidalCategory._aux_5
  let some info := env.find? name | throwError "missing Sheaf aux5"
  let value := info.value! true
  logInfo m!"[SM-AUX5] name={name} typeHash={info.type.hash} typeSize={info.type.sizeWithoutSharing} valueHash={value.hash} valueSize={value.sizeWithoutSharing}"
  match info with
  | .defnInfo d =>
    let hint := match d.hints with
      | .regular n => s!"regular:{n}"
      | .abbrev => "abbrev"
      | .opaque => "opaque"
    logInfo m!"[SM-AUX5] hint={hint}"
  | _ => logInfo m!"[SM-AUX5] declaration-kind=other"
  logInfo m!"[SM-AUX5-TYPE] {info.type}"
  logInfo m!"[SM-AUX5-VALUE] {value}"
