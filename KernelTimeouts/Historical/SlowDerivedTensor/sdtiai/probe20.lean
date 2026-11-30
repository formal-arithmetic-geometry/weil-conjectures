import Direct

open Lean Elab Command Meta
open CategoryTheory Limits MonoidalCategory

private def head (e : Expr) : String :=
  match e.getAppFn with
  | .const n ls => s!"{n}/{e.getAppNumArgs}/{ls}"
  | .bvar i => s!"bvar:{i}/{e.getAppNumArgs}"
  | x => s!"{x.ctorName}/{e.getAppNumArgs}"

private partial def walk (e : Expr) (path : String) (f : String → Expr → CommandElabM Unit) :
    CommandElabM Unit := do
  f path e
  match e with
  | .app fn arg => walk fn (path ++ "/fn") f; walk arg (path ++ "/arg") f
  | .lam _ d b _ | .forallE _ d b _ => walk d (path ++ "/domain") f; walk b (path ++ "/body") f
  | .letE _ t v b _ => walk t (path ++ "/type") f; walk v (path ++ "/value") f; walk b (path ++ "/body") f
  | .proj _ _ x | .mdata _ x => walk x (path ++ "/sub") f
  | _ => pure ()

private def appSummary (label : String) (e : Expr) : CommandElabM Unit := do
  let args := e.getAppArgs
  logInfo m!"[{label}] head={head e} hash={e.hash} argc={args.size}"
  for i in [0:args.size] do
    logInfo m!"[{label}-ARG] {i} head={head args[i]!} hash={args[i]!.hash}"

private def reportK (label : String) (e : Expr) : CommandElabM Unit := do
  if e.getAppFn.isConstOf `CategoryTheory.MonoidalCategory.curriedTensor && e.getAppNumArgs == 3 &&
      e.getAppArgs[0]!.getAppFn.isConstOf `HomotopyCategory then
    let k := e.getAppArgs[2]!
    let a := k.getAppArgs
    logInfo m!"[K] {label} path={head e} k={head k} hash={k.hash} argc={a.size}"
    for i in [0:a.size] do
      logInfo m!"[K-ARG] {label} {i} head={head a[i]!} hash={a[i]!.hash} repr={repr a[i]!}"

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let some direct := env.find? `Round17.directTensorControl | throwError "missing direct"
  let value := direct.value! true
  let .ok inferred := Kernel.check env default value | throwError "check failed"
  logInfo m!"[DIRECT] stored={direct.type.hash} inferred={inferred.hash} value={value.hash}"
  let reportRaw (label : String) (root : Expr) := do
    walk root "root" fun path e => do
      if e.getAppFn.isConstOf `CategoryTheory.MonoidalCategoryStruct.tensorObj then
        appSummary (label ++ "/tensorObj/" ++ path) e
        let w ← liftTermElabM <| whnf e
        appSummary (label ++ "/tensorObj-whnf/" ++ path) w
      if e.getAppFn.isConstOf `DerivedCategory.instMonoidalCategory._aux_1 then
        appSummary (label ++ "/aux1/" ++ path) e
      if e.getAppFn.isConstOf `DerivedCategory.hasDerivedMonoidalCategory then
        appSummary (label ++ "/hasDerived/" ++ path) e
      reportK (label ++ "/" ++ path) e
  reportRaw "stored" direct.type
  reportRaw "inferred" inferred
  let some ti := env.find? `DerivedCategory.isLeftDerivedFunctor₂CurriedTensor |
    throwError "missing derived instance"
  logInfo m!"[DERIVED-DECL] type_hash={ti.type.hash} type_head={head ti.type}"
  reportRaw "derived-type" ti.type
