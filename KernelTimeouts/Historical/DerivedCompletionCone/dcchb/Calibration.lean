import Lean.AddDecl

open Lean

private def calibrationDecl (n : Name) : Declaration :=
  .defnDecl {
    name := n
    levelParams := []
    type := .const `Nat []
    value := .app (.const `Nat.succ []) (.const `Nat.zero [])
    hints := .regular 0
    safety := .safe
  }

def runCalibration : CoreM Unit := do
  let env ← getEnv
  let env1 ← ofExceptKernelException <|
    env.addDeclCore 1000000 512 (calibrationDecl `DccHbFirst) none
  let env2 ← ofExceptKernelException <|
    env1.addDeclCore 1000000 512 (calibrationDecl `DccHbSecond) none
  let task := Task.spawn (fun _ =>
    env2.addDeclCore 1000000 512 (calibrationDecl `DccHbFreshTask) none)
    Task.Priority.dedicated
  let _ ← ofExceptKernelException task.get
  pure ()

#eval runCalibration
