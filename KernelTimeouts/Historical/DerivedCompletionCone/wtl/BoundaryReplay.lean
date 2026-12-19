import WeilConjectures.CategoryTheory.DerivedCategory.Complete.Defs

open Lean Elab Command Meta
open CategoryTheory Limits MonoidalCategory Opposite

universe v u

namespace DCCLocalBoundary

run_cmd do
  let some original := (← getEnv).find? ``tensorLeft
    | throwError "missing compiled tensorLeft"
  let names := #[(`DCCLocalBoundary.tensorLeftAbbrev, ReducibilityHints.abbrev),
      (`DCCLocalBoundary.tensorLeftDef, ReducibilityHints.regular 4),
      (`DCCLocalBoundary.tensorLeftReducibleDef, ReducibilityHints.regular 4)]
  for (name, hints) in names do
    liftCoreM <| addDecl <| .defnDecl {
      name, levelParams := original.levelParams, type := original.type,
      value := original.value! true, hints, safety := .safe
    }

attribute [reducible] DCCLocalBoundary.tensorLeftAbbrev
attribute [reducible] DCCLocalBoundary.tensorLeftReducibleDef

end DCCLocalBoundary

universe w v' u'

namespace HistoricalR2

variable {C : Type (u + 1)} [Category.{u} C] [EssentiallySmall.{u + 1} C]
  (J : GrothendieckTopology C) {R : Type (u + 1)} [CommRing R] (I : Ideal R)

set_option debug.skipKernelTC true in
noncomputable def realInlineCone
    (K : DerivedCategory (Sheaf J (ModuleCat.{u + 1} R))) :
    Cone (DerivedCategory.quotPowFunctor J I ⋙ tensorLeft K) :=
  ((tensorLeft K).mapCone (DerivedCategory.quotPowCone J I)).extend (ρ_ K).inv

private def hint (info : ConstantInfo) : String :=
  match info with
  | .defnInfo d => match d.hints with
    | .opaque => "opaque"
    | .abbrev => "abbrev"
    | .regular h => s!"regular:{h}"
  | _ => "unavailable"

private def rehead (e : Expr) (name : Name) : Expr :=
  match e.getAppFn with
  | .const _ levels => mkAppN (.const name levels) e.getAppArgs
  | _ => e

private def checked (env : Environment) (lctx : LocalContext) (e : Expr) : String :=
  match Kernel.check env lctx e with
  | .ok _ => "ok"
  | .error _ => "error"

private def boolResult (r : Except Kernel.Exception Bool) : String :=
  match r with
  | .ok b => s!"{b}"
  | .error _ => "error"

set_option maxHeartbeats 10000 in
run_cmd do
  let env ← getEnv
  let mode := (← IO.getEnv "DCC_LB_CELL").getD "audit"
  let some old := env.find? ``tensorLeft | throwError "missing tensorLeft"
  let some base := env.find? ``realInlineCone | throwError "missing realInlineCone"
  let names := #[``DCCLocalBoundary.tensorLeftAbbrev,
      ``DCCLocalBoundary.tensorLeftDef,
      ``DCCLocalBoundary.tensorLeftReducibleDef]
  if mode == "audit" then
    logInfo m!"ORIGINAL name={old.name} levels={old.levelParams} hint={hint old} meta={repr (getReducibilityStatusCore env old.name)} type={repr old.type} value={repr (old.value! true)}"
    for name in names do
      let some info := env.find? name | throwError m!"missing {name}"
      logInfo m!"ALIAS name={name} levels={info.levelParams} hint={hint info} meta={repr (getReducibilityStatusCore env name)} typeEqual={info.type.equal old.type} bodyEqual={(info.value! true).equal (old.value! true)} type={repr info.type} value={repr (info.value! true)}"
  let inferred ← liftTermElabM <| inferType (base.value! true)
  logInfo m!"BASE inferredHash={hash inferred} declaredHash={hash base.type} mode={mode}"
  liftTermElabM <| forallTelescope base.type fun declaredVars declaredBody =>
    forallTelescope inferred fun inferredVars inferredBody => do
      let rightIndex := declaredBody.getAppArgs[4]!
      let leftIndex := inferredBody.getAppArgs[4]!
      let rightOld := rightIndex.getAppArgs[7]!
      let leftOld := leftIndex.getAppArgs[7]!
      unless leftOld.getAppFn.isConstOf ``tensorLeft &&
          rightOld.getAppFn.isConstOf ``tensorLeft do
        throwError "index does not contain original tensorLeft"
      let leftProvider := leftOld.getAppArgs[2]!
      let rightProvider := rightOld.getAppArgs[2]!
      let alignedLeftProvider := leftProvider.replaceFVars inferredVars declaredVars
      logInfo m!"ORIGINAL_OPERANDS leftHash={hash leftOld} rightHash={hash rightOld} leftProviderHash={hash leftProvider} rightProviderHash={hash rightProvider} providerEqual={alignedLeftProvider.equal rightProvider}"
      if mode == "capture" then
        let dir := (← IO.getEnv "DCC_LB_CAPTURE_DIR").getD "."
        let leftClosed ← mkLambdaFVars declaredVars alignedLeftProvider
        let rightClosed ← mkLambdaFVars declaredVars rightProvider
        IO.FS.writeFile s!"{dir}/baseline-provider-left.expr" s!"{repr leftClosed}"
        IO.FS.writeFile s!"{dir}/baseline-provider-right.expr" s!"{repr rightClosed}"
        logInfo m!"DCC_LB_CAPTURE baselineLeftClosedHash={hash leftClosed} baselineRightClosedHash={hash rightClosed}"
      if mode == "provider" then
        let lctx ← getLCtx
        let selected := (← IO.getEnv "DCC_LB_ARG").bind String.toNat?
        logInfo m!"PROVIDER_CHECK left={checked env lctx alignedLeftProvider} right={checked env lctx rightProvider}"
        for i in [:10] do
          if selected.isSome && selected != some i then continue
          let x := alignedLeftProvider.getAppArgs[i]!
          let y := rightProvider.getAppArgs[i]!
          let cx := checked env lctx x
          let cy := checked env lctx y
          let tx := Kernel.check env lctx x
          let ty := Kernel.check env lctx y
          let typeEqual : Bool := match tx, ty with
            | .ok a, .ok b => a.equal b
            | _, _ => false
          let valueResult := Kernel.isDefEq env lctx x y
          let typeLeft := match tx with | .ok t => repr t | .error _ => "error"
          let typeRight := match ty with | .ok t => repr t | .error _ => "error"
          logInfo m!"ARG index={i} leftHash={hash x} rightHash={hash y} structural={x.equal y} checkLeft={cx} checkRight={cy} typeEqual={typeEqual} result={boolResult valueResult}\nLEFT={repr x}\nRIGHT={repr y}\nTYPE_LEFT={typeLeft}\nTYPE_RIGHT={typeRight}"
        if selected.isNone then
          logInfo m!"PROVIDER_RESULT={boolResult (Kernel.isDefEq env lctx alignedLeftProvider rightProvider)}"
      for (cell, replacement) in #[("B0", ``tensorLeft),
          ("B1", names[0]!), ("B2", names[1]!), ("B3", names[2]!),
          ("B4", names[1]!)] do
        if mode == "validate" || mode == cell then
          let leftName := replacement
          let rightName := if cell == "B4" then ``tensorLeft else replacement
          let leftTensor := rehead leftOld leftName
          let rightTensor := rehead rightOld rightName
          let leftIdx := mkAppN leftIndex.getAppFn (leftIndex.getAppArgs.set! 7 leftTensor)
          let rightIdx := mkAppN rightIndex.getAppFn (rightIndex.getAppArgs.set! 7 rightTensor)
          let leftBody := mkAppN inferredBody.getAppFn (inferredBody.getAppArgs.set! 4 leftIdx)
          let rightBody := mkAppN declaredBody.getAppFn (declaredBody.getAppArgs.set! 4 rightIdx)
          let leftRoot ← mkForallFVars inferredVars leftBody
          let rightRoot ← mkForallFVars declaredVars rightBody
          let lctx ← getLCtx
          let leftInfo := (env.find? leftName).get!
          let rightInfo := (env.find? rightName).get!
          let leftExpanded ← instantiateLambda
            (leftInfo.instantiateValueLevelParams! leftOld.getAppFn.constLevels! true) leftOld.getAppArgs
          let rightExpanded ← instantiateLambda
            (rightInfo.instantiateValueLevelParams! rightOld.getAppFn.constLevels! true) rightOld.getAppArgs
          let originalLeftExpanded ← instantiateLambda
            (old.instantiateValueLevelParams! leftOld.getAppFn.constLevels! true) leftOld.getAppArgs
          let originalRightExpanded ← instantiateLambda
            (old.instantiateValueLevelParams! rightOld.getAppFn.constLevels! true) rightOld.getAppArgs
          logInfo m!"VALID cell={cell} leftRootHash={hash leftRoot} rightRootHash={hash rightRoot} headOnlyLeft={(rehead leftTensor ``tensorLeft).equal leftOld} headOnlyRight={(rehead rightTensor ``tensorLeft).equal rightOld} oldArgsLeft={leftTensor.getAppArgs == leftOld.getAppArgs} oldArgsRight={rightTensor.getAppArgs == rightOld.getAppArgs} bodyLeft={leftExpanded.equal originalLeftExpanded} bodyRight={rightExpanded.equal originalRightExpanded} providerLeft={(leftTensor.getAppArgs[2]!).equal leftProvider} providerRight={(rightTensor.getAppArgs[2]!).equal rightProvider} tensorLeft={checked env lctx leftTensor} tensorRight={checked env lctx rightTensor} indexLeft={checked env lctx leftIdx} indexRight={checked env lctx rightIdx} rootLeft={checked env default leftRoot} rootRight={checked env default rightRoot}"
          if mode == cell then
            logInfo m!"RESULT cell={cell} root={boolResult (Kernel.isDefEq env default leftRoot rightRoot)}"

end HistoricalR2
