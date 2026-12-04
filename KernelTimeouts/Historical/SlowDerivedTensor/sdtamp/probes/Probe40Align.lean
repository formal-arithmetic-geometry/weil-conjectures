import WeilConjectures.CategoryTheory.Monoidal.Instances.DerivedCategory

open Lean Elab Command Meta

private def levels (e : Expr) : List Level :=
  match e.getAppFn with
  | .const _ ls => ls
  | _ => []

private partial def openPair (adapterType adapterValue wrapperValue : Expr)
    (n : Nat) : MetaM Unit := do
  if n == 0 then
    let mut context := ""
    for x in (← getLCtx).getFVars do
      let ld ← x.fvarId!.getDecl
      context := context ++ s!"{ld.userName}\t{repr ld.type}\n"
    IO.FS.writeFile "../captures/align-local-context.raw" context
    let expected := adapterValue.getAppArgs[0]!
    let bridge := adapterValue.getAppArgs[1]!
    let inferred ← inferType bridge
    let leftD := inferred.getAppArgs[10]!.getAppArgs[2]!
    let rightD := expected.getAppArgs[10]!.getAppArgs[2]!
    let leftK := inferred.getAppArgs[11]!.getAppArgs[5]!.getAppArgs[2]!
    let rightK := expected.getAppArgs[11]!.getAppArgs[5]!.getAppArgs[2]!
    let inner := wrapperValue.getAppArgs[1]!
    check leftD
    check rightD
    check inner
    check leftK
    check rightK
    logInfo m!"[ALIGN] leftD={leftD.getAppFn.constName?}/{leftD.getAppNumArgs} rightD={rightD.getAppFn.constName?}/{rightD.getAppNumArgs} wrapper-inner={inner.getAppFn.constName?}/{inner.getAppNumArgs}"
    logInfo m!"[ALIGN] leftK={leftK.getAppFn.constName?}/{leftK.getAppNumArgs} rightK={rightK.getAppFn.constName?}/{rightK.getAppNumArgs}"
    logInfo m!"[ALIGN] leftD==inner:{leftD == inner} leftD==rightD:{leftD == rightD} leftK==rightK:{leftK == rightK}"
    logInfo m!"[ALIGN] leftD levels={levels leftD} inner levels={levels inner} rightD levels={levels rightD}"
    for i in [0:leftD.getAppNumArgs] do
      logInfo m!"[ALIGN-DARG] {i} left==inner:{leftD.getAppArgs[i]! == inner.getAppArgs[i]!} left-head={leftD.getAppArgs[i]!.getAppFn.constName?} inner-head={inner.getAppArgs[i]!.getAppFn.constName?}"
    logInfo m!"[ALIGN] leftD type={← inferType leftD} inner type={← inferType inner}"
    let typeEq ← withNewMCtxDepth <| isDefEq (← inferType leftD) (← inferType inner)
    logInfo m!"[ALIGN] D types defeq={typeEq}"
    let fullEq ← withNewMCtxDepth <| isDefEq leftD inner
    logInfo m!"[ALIGN] full D defeq={fullEq}"
    let crossDEq ← withNewMCtxDepth <| isDefEq leftD rightD
    logInfo m!"[ALIGN] cross-side D defeq={crossDEq}"
    let env ← getEnv
    let some specialized := env.find? `DerivedCategory.instMonoidalCategory
      | throwError "missing specialized D provider"
    let mut providerType := specialized.type
    for i in [0:10] do
      match providerType with
      | .forallE _ _ body _ => providerType := body.instantiate1 leftD.getAppArgs[i]!
      | _ => throwError "specialized provider has too few binders"
    let .forallE _ expectedClass _ _ := providerType
      | throwError "missing specialized class binder"
    let suppliedClass ← inferType leftD.getAppArgs[10]!
    logInfo m!"[ALIGN-CLASS] domain-structural-eq={expectedClass == suppliedClass} expected-K={expectedClass.getAppArgs[4]!.getAppFn.constName?} supplied-K={suppliedClass.getAppArgs[4]!.getAppFn.constName?}"
    let classEq ← withNewMCtxDepth <| isDefEq expectedClass suppliedClass
    logInfo m!"[ALIGN-CLASS] domain-defeq={classEq}"
    let kEq ← withNewMCtxDepth <| isDefEq leftK rightK
    logInfo m!"[ALIGN] full K defeq={kEq}"
    for (label, e) in #[
        ("left-d", leftD), ("right-d", rightD), ("inner-d", inner),
        ("left-k", leftK), ("right-k", rightK),
        ("left-prop", inferred), ("right-prop", expected),
        ("expected-class", expectedClass), ("supplied-class", suppliedClass)] do
      IO.FS.writeFile s!"../captures/align-{label}.raw" (repr e).pretty
  else
    match adapterType, adapterValue, wrapperValue with
    | .forallE name domain tyBody _, .lam _ _ valBody _, .lam _ _ wrapBody _ =>
      withLocalDeclD name domain fun x =>
        openPair (tyBody.instantiate1 x) (valBody.instantiate1 x)
          (wrapBody.instantiate1 x) (n - 1)
    | _, _, _ => throwError "incompatible adapter/wrapper binder telescope at {n}"

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let some adapter := env.find? `DerivedCategory.isLeftDerivedFunctor₂CurriedTensor
    | throwError "missing adapter"
  let some wrapper := env.find? `DerivedCategory.monoidalCategoryOfMonoidalClosedBraidedCategory
    | throwError "missing wrapper"
  logInfo m!"[ALIGN-LEVELS] adapter={adapter.levelParams} wrapper={wrapper.levelParams}"
  liftTermElabM <| openPair adapter.type (adapter.value! true) (wrapper.value! true) 10
