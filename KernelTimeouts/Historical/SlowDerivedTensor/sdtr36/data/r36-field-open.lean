import Direct

open Lean Elab Command Meta

private def head (e : Expr) : String :=
  match e.getAppFn with
  | .const n ls => s!"{n}/{e.getAppNumArgs}/{ls}"
  | .proj n i _ => s!"proj:{n}.{i}/{e.getAppNumArgs}"
  | .fvar _ => "fvar"
  | .bvar i => s!"bvar:{i}"
  | x => s!"{x.ctorName}/{e.getAppNumArgs}"

private partial def visit (e : Expr) (path : String) (fuel : Nat) : MetaM Unit := do
  if fuel == 0 then return
  if e.getAppFn.isConstOf `CategoryTheory.MonoidalCategory.curriedTensor && e.getAppNumArgs == 3 then
    let a := e.getAppArgs
    if a[0]!.getAppFn.isConstOf `HomotopyCategory then
      logInfo m!"[K] path={path} tensor={head e} instance={head a[2]!} hash={a[2]!.hash}"
  if e.getAppFn.isConstOf `CategoryTheory.Functor.comp && e.getAppNumArgs == 8 then
    let a := e.getAppArgs
    logInfo m!"[COMP] path={path} left={head a[6]!} right={head a[7]!}"
  if e.getAppFn.isConstOf `CategoryTheory.Functor.uncurry && e.getAppNumArgs == 6 then
    logInfo m!"[UNCURRY] path={path} head={head e}"
  match e with
  | .app f a => visit f (path ++ "/fn") (fuel-1); visit a (path ++ "/arg") (fuel-1)
  | .lam _ d b _ | .forallE _ d b _ =>
    visit d (path ++ "/domain") (fuel-1)
    visit b (path ++ "/body") (fuel-1)
  | .letE _ t v b _ =>
    visit t (path ++ "/type") (fuel-1)
    visit v (path ++ "/value") (fuel-1)
    visit b (path ++ "/body") (fuel-1)
  | .proj _ _ x | .mdata _ x => visit x (path ++ "/sub") (fuel-1)
  | _ => pure ()

private def inspect (label : String) (e : Expr) : MetaM Unit := do
  forallTelescope e fun xs body => do
    logInfo m!"[BODY] {label} binders={xs.size} head={head body} hash={body.hash}"
    let body ← whnf body
    logInfo m!"[BODY-WHNF] {label} head={head body} hash={body.hash}"
    IO.FS.writeFile ("r36-" ++ label ++ "-body.raw") (repr body).pretty
    let args := body.getAppArgs
    for i in [0:args.size] do
      let a := args[i]!
      logInfo m!"[ARG] {label} {i} head={head a} hash={a.hash}"
      if i == 0 || i == 1 || i == 2 || i == 3 then
        IO.FS.writeFile ("r36-" ++ label ++ "-arg" ++ toString i ++ ".raw") (repr a).pretty
        visit a s!"arg[{i}]" 100
    if args.size > 7 then
      let source := args[7]!
      let expanded ← whnf source
      logInfo m!"[SOURCE-WHNF] {label} head={head expanded} hash={expanded.hash} args={expanded.getAppNumArgs}"
      IO.FS.writeFile ("r36-" ++ label ++ "-source-mk.raw") (repr expanded).pretty
      let fields := expanded.getAppArgs
      for i in [0:fields.size] do
        let field := fields[i]!
        logInfo m!"[FIELD] {label} {i} head={head field} hash={field.hash}"
        if i >= 4 then
          IO.FS.writeFile ("r36-" ++ label ++ "-field" ++ toString i ++ ".raw") (repr field).pretty
          visit field s!"field[{i}]" 100
        if i == 7 then
          let fieldType ← inferType field
          IO.FS.writeFile ("r36-" ++ label ++ "-mapcomp-type.raw") (repr fieldType).pretty
          forallTelescope fieldType fun ys eq => do
            logInfo m!"[MAPCOMP-TYPE] {label} binders={ys.size} head={head eq} hash={eq.hash}"
            IO.FS.writeFile ("r36-" ++ label ++ "-mapcomp-eq.raw") (repr eq).pretty
            let eqArgs := eq.getAppArgs
            for j in [0:eqArgs.size] do
              let endpoint := eqArgs[j]!
              logInfo m!"[MAPCOMP-ARG] {label} {j} head={head endpoint} hash={endpoint.hash}"
              IO.FS.writeFile ("r36-" ++ label ++ "-mapcomp-arg" ++ toString j ++ ".raw") (repr endpoint).pretty
              visit endpoint s!"mapcomp.arg[{j}]" 100

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let some info := env.find? `Round17.directTensorControl
    | throwError "missing direct consumer"
  let .ok inferred := Kernel.check env default (info.value! true)
    | throwError "Kernel.check failed"
  liftTermElabM do
    inspect "stored" info.type
    inspect "inferred" inferred
