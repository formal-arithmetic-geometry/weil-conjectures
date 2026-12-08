import WeilConjectures.CategoryTheory.DerivedCategory.Complete.Defs

open Lean Elab Command Meta
open CategoryTheory Limits MonoidalCategory Opposite

namespace DCCLocalBoundary

run_cmd do
  let some original := (← getEnv).find? ``tensorLeft
    | throwError "missing compiled tensorLeft"
  for name in [`DCCLocalBoundary.tensorLeftAbbrev,
      `DCCLocalBoundary.tensorLeftDef,
      `DCCLocalBoundary.tensorLeftReducibleDef] do
    let hints := if name == `DCCLocalBoundary.tensorLeftAbbrev then
      ReducibilityHints.abbrev else ReducibilityHints.regular 4
    liftCoreM <| addDecl <| .defnDecl {
      name, levelParams := original.levelParams, type := original.type,
      value := original.value! true, hints, safety := .safe
    }

attribute [reducible] DCCLocalBoundary.tensorLeftAbbrev
attribute [reducible] DCCLocalBoundary.tensorLeftReducibleDef

end DCCLocalBoundary

universe u

namespace HistoricalR2

variable {C : Type (u + 1)} [Category.{u} C] [EssentiallySmall.{u + 1} C]
  (J : GrothendieckTopology C) {R : Type (u + 1)} [CommRing R] (I : Ideal R)

noncomputable def localCone
    (K : DerivedCategory (Sheaf J (ModuleCat.{u + 1} R))) :
    Cone (DerivedCategory.quotPowFunctor J I ⋙
      DCCLocalBoundary.tensorLeftDef K) :=
  ((DCCLocalBoundary.tensorLeftDef K).mapCone
    (DerivedCategory.quotPowCone J I)).extend (ρ_ K).inv

set_option debug.skipKernelTC true in
noncomputable def realInlineCone
    (K : DerivedCategory (Sheaf J (ModuleCat.{u + 1} R))) :
    Cone (DerivedCategory.quotPowFunctor J I ⋙ tensorLeft K) :=
  ((tensorLeft K).mapCone (DerivedCategory.quotPowCone J I)).extend (ρ_ K).inv

run_cmd do
  let env ← getEnv
  let some info := env.find? ``localCone | throwError "missing checked localCone"
  let inferred ← liftTermElabM <| inferType (info.value! true)
  let some baseline := env.find? ``realInlineCone | throwError "missing baseline overlay"
  let baselineInferred ← liftTermElabM <| inferType (baseline.value! true)
  logInfo m!"DCC_LB_SOURCE_BASELINE inferredHash={hash baselineInferred} declaredHash={hash baseline.type}"
  logInfo m!"DCC_LB_SOURCE_ROOT declaredHash={hash info.type} inferredHash={hash inferred} bodyHash={hash (info.value! true)} checked={(Kernel.check env default (info.value! true)).isOk}"
  liftTermElabM <| forallTelescope info.type fun declaredVars declaredBody =>
    forallTelescope inferred fun inferredVars inferredBody => do
      let rightIdx := declaredBody.getAppArgs[4]!
      let leftIdx := inferredBody.getAppArgs[4]!
      let rightTensor := rightIdx.getAppArgs[7]!
      let leftTensor := leftIdx.getAppArgs[7]!
      let leftAligned := leftTensor.replaceFVars inferredVars declaredVars
      logInfo m!"DCC_LB_SOURCE_INDEX leftHead={repr leftIdx.getAppFn} rightHead={repr rightIdx.getAppFn} leftTensorHead={repr leftTensor.getAppFn} rightTensorHead={repr rightTensor.getAppFn} leftTensorHash={hash leftTensor} rightTensorHash={hash rightTensor} alignedTensorEqual={leftAligned.equal rightTensor}"
      let leftProvider := leftAligned.getAppArgs[2]!
      let rightProvider := rightTensor.getAppArgs[2]!
      logInfo m!"DCC_LB_SOURCE_PROVIDER leftHash={hash leftProvider} rightHash={hash rightProvider} equal={leftProvider.equal rightProvider}"
      let dir := (← IO.getEnv "DCC_LB_CAPTURE_DIR").getD "."
      let leftClosed ← mkLambdaFVars declaredVars leftProvider
      let rightClosed ← mkLambdaFVars declaredVars rightProvider
      IO.FS.writeFile s!"{dir}/source-provider-left.expr" s!"{repr leftClosed}"
      IO.FS.writeFile s!"{dir}/source-provider-right.expr" s!"{repr rightClosed}"
      logInfo m!"DCC_LB_SOURCE_CLOSED leftHash={hash leftClosed} rightHash={hash rightClosed}"
      for i in [:10] do
        let x := leftProvider.getAppArgs[i]!
        let y := rightProvider.getAppArgs[i]!
        logInfo m!"DCC_LB_SOURCE_ARG index={i} equal={x.equal y} leftHash={hash x} rightHash={hash y}"
      forallTelescope baseline.type fun baselineDeclaredVars baselineDeclaredBody =>
        forallTelescope baselineInferred fun baselineInferredVars baselineInferredBody => do
          let baselineRight := (baselineDeclaredBody.getAppArgs[4]!.getAppArgs[7]!).getAppArgs[2]!
          let baselineLeft := (baselineInferredBody.getAppArgs[4]!.getAppArgs[7]!).getAppArgs[2]!
          let baselineRight := baselineRight.replaceFVars baselineDeclaredVars declaredVars
          let baselineLeft := baselineLeft.replaceFVars baselineInferredVars declaredVars
          logInfo m!"DCC_LB_SOURCE_FIXED leftProviderEqual={leftProvider.equal baselineLeft} rightProviderEqual={rightProvider.equal baselineRight} baselineLeftHash={hash baselineLeft} baselineRightHash={hash baselineRight}"

end HistoricalR2
