import Direct

open Lean Elab Command Meta

private def head (e : Expr) : String :=
  match e.getAppFn with
  | .const n ls => s!"{n}/{e.getAppNumArgs}/{ls}"
  | .fvar _ => "fvar"
  | .bvar i => s!"bvar:{i}"
  | x => s!"{x.ctorName}/{e.getAppNumArgs}"

private def save (name : String) (e : Expr) : MetaM Unit := do
  IO.FS.writeFile s!"r38-{name}.raw" (repr e).pretty
  logInfo m!"[SAVE] {name} {head e} hash={e.hash}"

private def applyBody (env : Environment) (label : String) (e : Expr) : MetaM Expr := do
  let .const name levels := e.getAppFn | throwError "not a constant application: {head e}"
  let some info := env.find? name | throwError "missing {name}"
  save s!"{label}-app" e
  save s!"{label}-decl-type" info.type
  save s!"{label}-decl-value" (info.value! true)
  logInfo m!"[DECL] {label} name={name} levels={repr info.levelParams}"
  let mut body := (info.value! true).instantiateLevelParams info.levelParams levels
  for arg in e.getAppArgs do
    match body with
    | .lam _ _ next _ => body := next.instantiate1 arg
    | _ => throwError "too many arguments for {name}"
  save s!"{label}-applied-body" body
  return body

private def saveDecl (env : Environment) (label : String) (name : Name) : MetaM Unit := do
  let some info := env.find? name | throwError "missing {name}"
  save s!"{label}-type" info.type
  save s!"{label}-value" (info.value! true)

private partial def inventory (label path : String) (e : Expr) : MetaM Unit := do
  if e.getAppFn.isConstOf `CategoryTheory.MonoidalCategory.curriedTensor &&
      e.getAppNumArgs == 3 && e.getAppArgs[0]!.getAppFn.isConstOf `HomotopyCategory then
    let k := e.getAppArgs[2]!
    logInfo m!"[K-OCC] {label} path={path} tensor={head e} K={head k} hash={k.hash}"
    save s!"{label}-tensor" e
    save s!"{label}-K" k
  match e with
  | .app .. =>
    for i in [0:e.getAppNumArgs] do
      inventory label s!"{path}.arg{i}" e.getAppArgs[i]!
  | .forallE _ domain body _ | .lam _ domain body _ =>
    inventory label (path ++ ".domain") domain
    inventory label (path ++ ".body") body
  | .letE _ ty value body _ =>
    inventory label (path ++ ".type") ty
    inventory label (path ++ ".value") value
    inventory label (path ++ ".body") body
  | .proj _ _ x | .mdata _ x => inventory label (path ++ ".sub") x
  | _ => pure ()

private def fromOriginal (env : Environment) (value : Expr) : MetaM Unit := do
  save "direct-proof-app" value
  let adapterBody ← applyBody env "adapter" value
  save "adapter-applied" adapterBody
  let bridge := adapterBody.getAppArgs[1]!
  save "bridge-app" bridge
  let bridgeProof ← applyBody env "bridge" bridge
  save "bridge-proof-app" bridgeProof
  let dprime ← applyBody env "generated-proof" bridgeProof
  save "dprime-proof-app" dprime
  let helper ← applyBody env "dprime" dprime
  save "helper-app" helper
  let bifunctorProof ← applyBody env "helper" helper
  save "bifunctor-proof-app" bifunctorProof
  let field := bifunctorProof.getAppArgs[9]!
  let .const bifunctorName _ := bifunctorProof.getAppFn | throwError "missing bifunctor constant"
  let some bifunctorInfo := env.find? bifunctorName | throwError "missing bifunctor proof"
  save "bifunctor-decl-type" bifunctorInfo.type
  save "bifunctor-decl-value" (bifunctorInfo.value! true)
  logInfo m!"[DECL] bifunctor name={bifunctorName} levels={repr bifunctorInfo.levelParams}"
  save "field-app" field
  for i in [0:field.getAppNumArgs] do
    save s!"field-arg-{i}" field.getAppArgs[i]!
  let prop ← inferType field
  save "field-inferred-proposition" prop
  let source := prop.getAppArgs[6]!
  save "source-comp" source
  unless source.getAppFn.isConstOf `CategoryTheory.Functor.comp do
    throwError "source is not Functor.comp"
  for i in [0:source.getAppNumArgs] do
    save s!"source-arg-{i}" source.getAppArgs[i]!
  let tensor := source.getAppArgs[6]!
  save "source-tensor" tensor
  let k := tensor.getAppArgs[2]!
  save "source-k" k
  let .ok checked := Kernel.check env (← getLCtx) source
    | throwError "Kernel.check source failed"
  save "source-checked-type" checked
  let ctx ← getLCtx
  for decl in ctx do
    if !decl.isImplementationDetail then
      logInfo m!"[CTX] {decl.userName}: {head decl.type} value={decl.value?.map head}"
  logInfo m!"[DIRECT] field={head field} arg4={head field.getAppArgs[4]!} source={head source} K={head k}"

private def openDirect (env : Environment) (ty value : Expr) (n : Nat) : MetaM Unit := do
  match n with
  | 0 =>
    save "direct-opened-proposition" ty
    for i in [0:ty.getAppNumArgs] do
      save s!"direct-proposition-arg-{i}" ty.getAppArgs[i]!
    fromOriginal env value
  | n + 1 =>
    match ty, value with
    | .forallE name domain body _, .lam _ _ valueBody _ =>
      save s!"direct-binder-{10 - (n + 1)}-domain" domain
      logInfo m!"[BINDER] index={10 - (n + 1)} name={name} domain={head domain}"
      withLocalDeclD name domain fun x =>
        openDirect env (body.instantiate1 x) (valueBody.instantiate1 x) n
    | _, _ => throwError "expected direct binder pair"

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  for (label, name) in #[("direct", `Round17.directTensorControl),
      ("adapter", `DerivedCategory.isLeftDerivedFunctor₂CurriedTensor),
      ("bridge", `DerivedCategory.instIsLeftDerivedFunctor₂HomotopyCategoryIntUpCurriedTensorμNatTransQhQuasiIso),
      ("target", `DerivedCategory.instMonoidalCategory),
      ("mc-d-wrapper", `DerivedCategory.monoidalCategoryOfMonoidalClosedBraidedCategory),
      ("mc-dprime-provider", `CategoryTheory.DerivedMonoidal.instMonoidalCategory),
      ("canonical", `HomotopyCategory.MonoidalCategory.instMonoidalCategory),
      ("shortcut", `instMonoidalCategoryHomotopyCategoryIntUp_weilConjectures),
      ("field", `CategoryTheory.Functor.HasDerivedMonoidalCategory.curriedTensor_hasLeftDerivedFunctor₂)] do
    liftTermElabM <| saveDecl env label name
  let some direct := env.find? `Round17.directTensorControl | throwError "missing direct"
  let .ok inferred := Kernel.check env default (direct.value! true)
    | throwError "Kernel.check direct failed"
  liftTermElabM do
    save "direct-inferred-type" inferred
    inventory "direct-stored" "root" direct.type
    inventory "direct-inferred" "root" inferred
    let some adapter := env.find? `DerivedCategory.isLeftDerivedFunctor₂CurriedTensor
      | throwError "missing adapter"
    inventory "adapter-type" "root" adapter.type
    inventory "adapter-value" "root" (adapter.value! true)
    openDirect env direct.type (direct.value! true) 10
