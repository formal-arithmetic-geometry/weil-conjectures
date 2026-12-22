import Lean
import Round1Inline
open Lean Meta
def probe (a b : Name) : MetaM Unit := do
  let env ← getEnv
  let va := (env.find? a).get!.value!; let vb := (env.find? b).get!.value!
  let t0 ← IO.getNumHeartbeats
  match Kernel.isDefEq env {} va vb with
  | .ok r => let t1 ← IO.getNumHeartbeats; logInfo m!"{a} vs {b}: {r} HB {t1-t0}"
  | .error _ => logInfo "err"
run_meta do
  probe ``Repro.groupA ``Repro.groupA
  probe ``Repro.groupA ``Repro.groupB
  probe ``Repro.alternateA ``Repro.alternateB
