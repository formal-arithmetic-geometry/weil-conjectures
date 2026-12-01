import Direct

open Lean Elab Command Meta

private def head (e : Expr) : String :=
  match e.getAppFn with
  | .const n ls => s!"{n}/{e.getAppNumArgs}/{ls}"
  | .proj n i _ => s!"proj:{n}.{i}/{e.getAppNumArgs}"
  | x => s!"{x.ctorName}/{e.getAppNumArgs}"

private partial def visit (e : Expr) (path : String)
    (f : String → Expr → CommandElabM Unit) : CommandElabM Unit := do
  f path e
  match e with
  | .app fn arg =>
    visit fn (path ++ "/fn") f
    visit arg (path ++ "/arg") f
  | .lam _ d b _ | .forallE _ d b _ =>
    visit d (path ++ "/domain") f
    visit b (path ++ "/body") f
  | .letE _ t v b _ =>
    visit t (path ++ "/type") f
    visit v (path ++ "/value") f
    visit b (path ++ "/body") f
  | .proj _ _ x | .mdata _ x => visit x (path ++ "/sub") f
  | _ => pure ()

private def save (name : String) (e : Expr) : CommandElabM Unit := do
  IO.FS.writeFile s!"data/{name}.raw" (repr e).pretty
  logInfo m!"[SAVE] {name} {head e}"

private partial def openValue (e : Expr) : Expr :=
  match e with
  | .lam _ _ body _ => openValue body
  | _ => e

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let some bridge := env.find? `DerivedCategory.instIsLeftDerivedFunctor₂HomotopyCategoryIntUpCurriedTensorμNatTransQhQuasiIso
    | throwError "missing generic bridge"
  let .const helper _ := (openValue (bridge.value! true)).getAppFn
    | throwError "missing generic bridge helper"
  let some dprimeDerived := env.find? `CategoryTheory.DerivedMonoidal.instIsLeftDerivedFunctor₂CurriedTensorμNatTransToDerivedMonoidal
    | throwError "missing Dprime derivedness instance"
  let .const dprimeHelper _ := (openValue (dprimeDerived.value! true)).getAppFn
    | throwError "missing Dprime derivedness helper"
  for (label, name) in #[
      ("mcd", `DerivedCategory.monoidalCategoryOfMonoidalClosedBraidedCategory),
      ("specialized", `DerivedCategory.instMonoidalCategory),
      ("specialized-aux1", `DerivedCategory.instMonoidalCategory._aux_1),
      ("specialized-weil", `DerivedCategory.instMonoidalCategory_weilConjectures),
      ("dprime-provider", `CategoryTheory.DerivedMonoidal.instMonoidalCategory),
      ("class-provider", `DerivedCategory.hasDerivedMonoidalCategory),
      ("generic-field", `CategoryTheory.Functor.HasDerivedMonoidalCategory.curriedTensor_hasLeftDerivedFunctor₂),
      ("adapter", `DerivedCategory.isLeftDerivedFunctor₂CurriedTensor),
      ("generic-bridge", `DerivedCategory.instIsLeftDerivedFunctor₂HomotopyCategoryIntUpCurriedTensorμNatTransQhQuasiIso),
      ("generic-bridge-proof", helper),
      ("dprime-derivedness", `CategoryTheory.DerivedMonoidal.instIsLeftDerivedFunctor₂CurriedTensorμNatTransToDerivedMonoidal),
      ("dprime-derivedness-proof", dprimeHelper),
      ("wrapper", `CategoryTheory.toDerivedMonoidal)] do
    let some info := env.find? name | do
      logInfo m!"[MISSING] {label} {name}"
      continue
    let value := info.value! true
    save s!"B-{label}-type" info.type
    save s!"B-{label}-value" value
    logInfo m!"[DECL] {label} levels={info.levelParams}"
    let mut t := info.type
    let mut n : Nat := 0
    for _ in [0:40] do
      match t with
      | .forallE bn domain body bi =>
        logInfo m!"[BINDER] {label} {n} {bn} {repr bi} {head domain}"
        t := body
        n := n + 1
      | _ => break
    let mut v := value
    let mut j : Nat := 0
    for _ in [0:40] do
      match v with
      | .lam bn domain body bi =>
        logInfo m!"[LAMBDA] {label} {j} {bn} {repr bi} {head domain}"
        v := body
        j := j + 1
      | _ => break
    logInfo m!"[BODY] {label} type={head t} value={head v}"
    if label == "adapter" || label == "generic-bridge" ||
        label == "generic-bridge-proof" || label == "dprime-derivedness" ||
        label == "dprime-derivedness-proof" then
      save s!"B-{label}-body" v
      for i in [0:v.getAppNumArgs] do
        let arg := v.getAppArgs[i]!
        save s!"B-{label}-body-arg-{i}" arg
        logInfo m!"[BODY-ARG] {label} {i} {head arg}"
    let count ← IO.mkRef (0 : Nat)
    visit value "value" fun path e => do
      if e.getAppFn.isConstOf `CategoryTheory.Functor.comp && e.getAppNumArgs == 8 then
        let arg6 := e.getAppArgs[6]!
        if arg6.getAppFn.isConstOf `CategoryTheory.MonoidalCategory.curriedTensor &&
            arg6.getAppNumArgs == 3 then
          let index ← count.get
          save s!"C-{label}-candidate-{index}" e
          logInfo m!"[CANDIDATE] {label} {index} path={path} arg6={head arg6} K={head arg6.getAppArgs[2]!} target={head e.getAppArgs[2]!}"
          count.set (index + 1)
      if e.getAppFn.isConstOf `CategoryTheory.Functor.HasDerivedMonoidalCategory.curriedTensor_hasLeftDerivedFunctor₂ && e.getAppNumArgs == 10 then
        let index ← count.get
        save s!"B-{label}-field-app-{index}" e
        logInfo m!"[FIELD-APP] {label} {index} path={path} arg4={head e.getAppArgs[4]!}"
        count.set (index + 1)
    visit info.type "type" fun path e => do
      if e.getAppFn.isConstOf `CategoryTheory.Functor.comp && e.getAppNumArgs == 8 then
        let arg6 := e.getAppArgs[6]!
        if arg6.getAppFn.isConstOf `CategoryTheory.MonoidalCategory.curriedTensor &&
            arg6.getAppNumArgs == 3 then
          let index ← count.get
          save s!"C-{label}-type-candidate-{index}" e
          logInfo m!"[TYPE-CANDIDATE] {label} {index} path={path} arg6={head arg6} K={head arg6.getAppArgs[2]!} target={head e.getAppArgs[2]!}"
          count.set (index + 1)
    let total ← count.get
    logInfo m!"[COUNT] {label} relevant={total}"
