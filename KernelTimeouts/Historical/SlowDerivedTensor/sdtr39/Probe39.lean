import WeilConjectures.CategoryTheory.Monoidal.Instances.DerivedCategory

open Lean Elab Command Meta

private def exprHead (e : Expr) : String :=
  match e.getAppFn with
  | .const n ls => s!"{n}/{e.getAppNumArgs}/{ls}"
  | .fvar _ => "fvar"
  | .bvar i => s!"bvar:{i}"
  | x => s!"{x.ctorName}/{e.getAppNumArgs}"

private def capture (label : String) (e : Expr) : MetaM Unit := do
  IO.FS.writeFile s!"r39-{label}.raw" (repr e).pretty
  logInfo m!"[CAPTURE] {label} head={exprHead e} hash={e.hash}"

private partial def containsExact (hay needle : Expr) : Bool :=
  if hay == needle then true else
  match hay with
  | .app f a => containsExact f needle || containsExact a needle
  | .forallE _ t b _ | .lam _ t b _ =>
    containsExact t needle || containsExact b needle
  | .letE _ t v b _ =>
    containsExact t needle || containsExact v needle || containsExact b needle
  | .proj _ _ e | .mdata _ e => containsExact e needle
  | _ => false

private def captureProp (label : String) (e : Expr) : MetaM Unit := do
  capture s!"{label}-prop" e
  if e.getAppNumArgs != 21 then
    logInfo m!"[UNEXPECTED] {label} has {e.getAppNumArgs} arguments"
    return
  for (name, i) in #[("target", 10), ("source", 11), ("mu", 14)] do
    let arg := e.getAppArgs[i]!
    capture s!"{label}-{name}" arg
    logInfo m!"[PATH] {label}.arg{i} {exprHead arg}"
  let target := e.getAppArgs[10]!
  let source := e.getAppArgs[11]!
  let tensor := source.getAppArgs[5]!
  let mu := e.getAppArgs[14]!
  let d := target.getAppArgs[2]!
  let k := tensor.getAppArgs[2]!
  capture s!"{label}-d" target.getAppArgs[2]!
  capture s!"{label}-tensor" tensor
  capture s!"{label}-k" tensor.getAppArgs[2]!
  logInfo m!"[PATH] {label}.arg10.arg2 {exprHead target.getAppArgs[2]!}"
  logInfo m!"[PATH] {label}.arg11.arg5 {exprHead tensor}"
  logInfo m!"[PATH] {label}.arg11.arg5.arg2 {exprHead tensor.getAppArgs[2]!}"
  for i in [0:d.getAppNumArgs] do
    let a := d.getAppArgs[i]!
    logInfo m!"[DARG] {label}.arg10.arg2.arg{i} {exprHead a} contains-source-K={containsExact a k}"
  for i in [0:mu.getAppNumArgs] do
    let a := mu.getAppArgs[i]!
    logInfo m!"[MU] {label}.arg14.arg{i} {exprHead a} contains-source-K={containsExact a k} contains-target-D={containsExact a d}"
    if i == 2 || i == 5 then capture s!"{label}-mu-arg{i}" a

private partial def stripBinders (e : Expr) : Expr :=
  match e with
  | .forallE _ _ body _ | .lam _ _ body _ => stripBinders body
  | _ => e

private def inspectDecl (label : String) (name : Name) : MetaM Unit := do
  let env ← getEnv
  let some info := env.find? name | throwError "missing {name}"
  capture s!"{label}-decl-type" info.type
  capture s!"{label}-decl-value" (info.value! true)
  logInfo m!"[DECL] {label} {name} levels={repr info.levelParams}"
  let typeBody := stripBinders info.type
  let valueBody := stripBinders (info.value! true)
  capture s!"{label}-type-body" typeBody
  capture s!"{label}-value-body" valueBody
  if label == "bridge" || label == "adapter" then
    captureProp s!"{label}-type" typeBody
  if label == "adapter" && valueBody.getAppNumArgs == 2 then
    captureProp "adapter-value-expected" valueBody.getAppArgs[0]!
    capture "adapter-value-bridge" valueBody.getAppArgs[1]!
  if label == "wrapper-d" && valueBody.getAppNumArgs == 2 then
    capture "wrapper-d-infer-target" valueBody.getAppArgs[0]!
    let proof := valueBody.getAppArgs[1]!
    capture "wrapper-d-infer-proof" proof
    logInfo m!"[WRAPPER] proof={exprHead proof} last-arg={exprHead proof.getAppArgs[proof.getAppNumArgs - 1]!}"
    capture "wrapper-d-infer-proof-last-arg" proof.getAppArgs[proof.getAppNumArgs - 1]!

private partial def openAdapter (ty value : Expr) (n : Nat) : MetaM Unit := do
  if n == 0 then
    let expected := value.getAppArgs[0]!
    let bridge := value.getAppArgs[1]!
    let inferred ← inferType bridge
    captureProp "adapter-open-expected" expected
    captureProp "adapter-open-bridge-inferred" inferred
    capture "adapter-open-bridge-app" bridge
    logInfo m!"[OPEN] bridge inferred equals expected structurally: {inferred == expected}"
  else
    match ty, value with
    | .forallE name domain tyBody _, .lam _ _ valueBody _ =>
      withLocalDeclD name domain fun x =>
        openAdapter (tyBody.instantiate1 x) (valueBody.instantiate1 x) (n - 1)
    | _, _ => throwError "unexpected adapter binder pair at {n}"

private partial def openType (label : String) (ty : Expr)
    (domains vars : Array Expr := #[]) : MetaM Unit := do
  match ty with
  | .forallE name domain body _ =>
    withLocalDeclD name domain fun x =>
      openType label (body.instantiate1 x) (domains.push domain) (vars.push x)
  | prop =>
    let target := prop.getAppArgs[10]!
    let k := (prop.getAppArgs[11]!.getAppArgs[5]!).getAppArgs[2]!
    let d := target.getAppArgs[2]!
    for i in [0:domains.size] do
      let domain := domains[i]!
      let hasK := containsExact domain k
      logInfo m!"[BINDER] {label} index={i} domain={exprHead domain} contains-source-K={hasK}"
      if hasK then
        capture s!"{label}-binder-{i}-domain" domain
        for j in [0:domain.getAppNumArgs] do
          let a := domain.getAppArgs[j]!
          logInfo m!"[BINDER-ARG] {label}.binder{i}.arg{j} {exprHead a} equals-source-K={a == k} contains-source-K={containsExact a k}"
    for i in [0:d.getAppNumArgs] do
      let a := d.getAppArgs[i]!
      let localIndex := vars.toList.idxOf a
      logInfo m!"[DARG-BINDER] {label}.arg10.arg2.arg{i} local-index={localIndex}"

private partial def openProvider (label : String) (ty : Expr)
    (domains : Array Expr := #[]) : MetaM Unit := do
  match ty with
  | .forallE name domain body _ =>
    withLocalDeclD name domain fun x =>
      openProvider label (body.instantiate1 x) (domains.push domain)
  | _ =>
    let domain := domains[domains.size - 1]!
    let k := domain.getAppArgs[4]!
    logInfo m!"[PROVIDER-BINDER] {label} count={domains.size} last={exprHead domain} last.arg4={exprHead k}"
    capture s!"{label}-provider-class-domain" domain
    capture s!"{label}-provider-class-k" k

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  liftTermElabM do
    inspectDecl "bridge" `DerivedCategory.instIsLeftDerivedFunctor₂HomotopyCategoryIntUpCurriedTensorμNatTransQhQuasiIso
    inspectDecl "adapter" `DerivedCategory.isLeftDerivedFunctor₂CurriedTensor
    inspectDecl "specialized-d" `DerivedCategory.instMonoidalCategory
    inspectDecl "wrapper-d" `DerivedCategory.monoidalCategoryOfMonoidalClosedBraidedCategory
    inspectDecl "canonical-k" `HomotopyCategory.MonoidalCategory.instMonoidalCategory
    inspectDecl "shortcut-k" `instMonoidalCategoryHomotopyCategoryIntUp_weilConjectures
    let some bridge := env.find? `DerivedCategory.instIsLeftDerivedFunctor₂HomotopyCategoryIntUpCurriedTensorμNatTransQhQuasiIso
      | throwError "missing bridge"
    let some adapter := env.find? `DerivedCategory.isLeftDerivedFunctor₂CurriedTensor
      | throwError "missing adapter"
    let some specialized := env.find? `DerivedCategory.instMonoidalCategory
      | throwError "missing specialized D"
    let some wrapper := env.find? `DerivedCategory.monoidalCategoryOfMonoidalClosedBraidedCategory
      | throwError "missing wrapper D"
    openType "bridge" bridge.type
    openType "adapter" adapter.type
    openProvider "specialized-d" specialized.type
    openProvider "wrapper-d" wrapper.type
    openAdapter adapter.type (adapter.value! true) 10
