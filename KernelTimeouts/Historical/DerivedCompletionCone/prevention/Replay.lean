import Lean.CoreM
import Lean.Replay
open Lean
/- Replay the constants of each module after its own imports; print one line per module. -/
unsafe def one (module : Name) : IO Unit := do
  let mFile ← findOLean module
  let mut fnames := #[mFile]
  let sFile := OLeanLevel.server.adjustFileName mFile
  if (← sFile.pathExists) then
    fnames := fnames.push sFile
    let pFile := OLeanLevel.private.adjustFileName mFile
    if (← pFile.pathExists) then fnames := fnames.push pFile
  let parts ← readModuleDataParts fnames
  if h : parts.size = 0 then throw <| IO.userError "no data" else
  let (mod, _) := parts[0]
  let (_, s) ← importModulesCore mod.imports |>.run
  let env ← finalizeImport s mod.imports {} 0 false false (isModule := true)
  let mut new := {}
  for name in parts[parts.size-1].1.constNames, ci in parts[parts.size-1].1.constants do
    new := new.insert name ci
  let h0 ← IO.getNumHeartbeats
  let t0 ← IO.monoNanosNow
  let r ← (env.replay new).toBaseIO
  let t1 ← IO.monoNanosNow
  let h1 ← IO.getNumHeartbeats
  let msg := match r with
    | .ok _ => "ok"
    | .error e => "FAIL " ++ ((toString e).replace "\n" " ").take 300
  IO.println s!"{module}\t{h1 - h0}\t{(t1 - t0) / 1000000}\t{msg}"
unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  for a in args do one a.toName
  return 0
