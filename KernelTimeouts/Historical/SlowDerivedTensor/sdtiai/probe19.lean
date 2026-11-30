import Direct

open Lean Elab Command Meta

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let some info := env.find? `Round17.directTensorControl
    | throwError "missing direct consumer"
  let value := info.value! true
  let startCheck ← IO.monoMsNow
  let .ok inferred := Kernel.check env default value
    | throwError "Kernel.check failed"
  let stopCheck ← IO.monoMsNow
  logInfo m!"[ROOT] stored_hash={info.type.hash} inferred_hash={inferred.hash} value_hash={value.hash} structural={inferred == info.type} check_ms={stopCheck-startCheck}"
  let startEq ← IO.monoMsNow
  let .ok result := Kernel.isDefEq env default inferred info.type
    | throwError "Kernel.isDefEq failed"
  let stopEq ← IO.monoMsNow
  logInfo m!"[DEFEQ] result={result} ms={stopEq-startEq}"
