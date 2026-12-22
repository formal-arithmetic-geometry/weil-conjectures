import Lean
import Calibration

open Lean Elab Command

private def probe (a b : Name) : CommandElabM Unit := do
  let env ← getEnv
  let some (.defnInfo da) := env.find? a | logError s!"Missing {a}"; return
  let some (.defnInfo db) := env.find? b | logError s!"Missing {b}"; return
  let valid := match Kernel.isDefEq env .empty da.type db.type with
    | .ok true => true
    | _ => false
  let start ← liftIO IO.getNumHeartbeats
  let startNs ← liftIO IO.monoNanosNow
  let answer := match Kernel.isDefEq env .empty da.value db.value with
    | .ok true => "true"
    | .ok false => "false"
    | .error _ => "error"
  let doneNs ← liftIO IO.monoNanosNow
  let done ← liftIO IO.getNumHeartbeats
  logInfo m!"{a} vs {b}: typeDefEq={valid}, structural={da.value == db.value}, result={answer}, HB={done - start}, ns={doneNs - startNs}"

run_cmd do
  probe ``Scale.g2A ``Scale.g2A
  probe ``Scale.g2A ``Scale.g2B
  probe ``Scale.g4A ``Scale.g4B
  probe ``Scale.g8A ``Scale.g8B
  probe ``Scale.g12A ``Scale.g12B
  probe ``Scale.g2T1A ``Scale.g2T1B
  probe ``Scale.g2T2A ``Scale.g2T2B
  probe ``Scale.g8T1A ``Scale.g8T1B
  probe ``Scale.g8T2A ``Scale.g8T2B
  probe ``Scale.g12T1A ``Scale.g12T1B
  probe ``Scale.g12T2A ``Scale.g12T2B
  probe ``Scale.z8A ``Scale.z8B
  probe ``Scale.z2A ``Scale.z2B
  probe ``Scale.z2T1A ``Scale.z2T1B
  probe ``Scale.z2T2A ``Scale.z2T2B
  probe ``Scale.z12A ``Scale.z12B
  probe ``Scale.z8T1A ``Scale.z8T1B
  probe ``Scale.z8T2A ``Scale.z8T2B
  probe ``Scale.z12T1A ``Scale.z12T1B
  probe ``Scale.z12T2A ``Scale.z12T2B
  probe ``Scale.g2B ``Scale.g2B
  probe ``Scale.g2A ``Scale.g2B
