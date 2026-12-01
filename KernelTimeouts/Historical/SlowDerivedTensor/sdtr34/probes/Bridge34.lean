import Direct

open Lean Elab Command Meta

private def head (e : Expr) : String :=
  match e.getAppFn with
  | .const n ls => s!"{n}/{e.getAppNumArgs}/{ls}"
  | x => s!"{x.ctorName}/{e.getAppNumArgs}"

private def save (name : String) (e : Expr) : MetaM Unit := do
  IO.FS.writeFile s!"data/{name}.raw" (repr e).pretty
  logInfo m!"[SAVE] {name} {head e}"

private def applyBody (env : Environment) (e : Expr) : MetaM Expr := do
  let .const name levels := e.getAppFn | throwError "not a constant application"
  let some info := env.find? name | throwError "missing {name}"
  let mut body := (info.value! true).instantiateLevelParams info.levelParams levels
  for arg in e.getAppArgs do
    match body with
    | .lam _ _ next _ => body := next.instantiate1 arg
    | _ => throwError "too many arguments for {name}"
  return body

private def extract (env : Environment) (e : Expr) : MetaM Unit := do
  save "C-bridge-proof-body" e
  let first ← applyBody env e
  save "C-dprime-derivedness-body" first
  let second ← applyBody env first
  save "C-dprime-derivedness-helper-body" second
  let field := second.getAppArgs[9]!
  save "C-concrete-field-app" field
  for i in [0:field.getAppNumArgs] do
    let arg := field.getAppArgs[i]!
    save s!"C-concrete-field-arg-{i}" arg
    logInfo m!"[FIELD-ARG] {i} {head arg}"
  let prop ← inferType field
  save "C-concrete-field-type" prop
  logInfo m!"[TYPE] {head prop}"
  let source := prop.getAppArgs[6]!
  save "C-concrete-source" source
  logInfo m!"[SOURCE] {head source}"
  let tensor := source.getAppArgs[6]!
  save "C-concrete-tensor" tensor
  logInfo m!"[TENSOR] {head tensor} K={head tensor.getAppArgs[2]!}"
  save "C-concrete-K" tensor.getAppArgs[2]!

private def descend (env : Environment) (ty val : Expr) (n : Nat) : MetaM Unit := do
  match n with
  | 0 => extract env val
  | n + 1 =>
    match ty, val with
    | .forallE name domain body _, .lam _ _ valueBody _ =>
      withLocalDeclD name domain fun x =>
        descend env (body.instantiate1 x) (valueBody.instantiate1 x) n
    | _, _ => throwError "expected binder pair at {n}"

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let some info := env.find? `DerivedCategory.instIsLeftDerivedFunctor₂HomotopyCategoryIntUpCurriedTensorμNatTransQhQuasiIso
    | throwError "missing generic bridge"
  let mut value := info.value! true
  for _ in [0:11] do
    match value with
    | .lam _ _ body _ => value := body
    | _ => throwError "generic bridge has fewer than eleven binders"
  let .const helper _ := value.getAppFn | throwError "missing generated proof"
  let some proof := env.find? helper | throwError "missing generated proof helper"
  liftTermElabM <| descend env proof.type (proof.value! true) 11
