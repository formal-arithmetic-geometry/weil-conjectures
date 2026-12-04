import WeilConjectures.CategoryTheory.DerivedCategory.Complete.Defs

open Lean Elab Command Meta
open CategoryTheory Limits MonoidalCategory Opposite

universe w v' u' u

namespace HistoricalR2

noncomputable abbrev abbrevDiagram
    {E : Type w} (sourceCat : Category.{0} ℕᵒᵖ) (cat : Category.{v'} E)
    (m : @MonoidalCategory.{v'} E cat) (q : @Functor ℕᵒᵖ sourceCat E cat)
    (K : E) : @Functor ℕᵒᵖ sourceCat E cat :=
  @Functor.comp ℕᵒᵖ sourceCat E cat E cat q (@tensorLeft E cat m K)

noncomputable def defDiagram
    {E : Type w} (sourceCat : Category.{0} ℕᵒᵖ) (cat : Category.{v'} E)
    (m : @MonoidalCategory.{v'} E cat) (q : @Functor ℕᵒᵖ sourceCat E cat)
    (K : E) : @Functor ℕᵒᵖ sourceCat E cat :=
  @Functor.comp ℕᵒᵖ sourceCat E cat E cat q (@tensorLeft E cat m K)

@[reducible] noncomputable def reducibleDiagram
    {E : Type w} (sourceCat : Category.{0} ℕᵒᵖ) (cat : Category.{v'} E)
    (m : @MonoidalCategory.{v'} E cat) (q : @Functor ℕᵒᵖ sourceCat E cat)
    (K : E) : @Functor ℕᵒᵖ sourceCat E cat :=
  @Functor.comp ℕᵒᵖ sourceCat E cat E cat q (@tensorLeft E cat m K)

variable {C : Type (u + 1)} [Category.{u} C] [EssentiallySmall.{u + 1} C]
  (J : GrothendieckTopology C) {R : Type (u + 1)} [CommRing R] (I : Ideal R)

set_option debug.skipKernelTC true in
noncomputable def realInlineCone
    (K : DerivedCategory (Sheaf J (ModuleCat.{u + 1} R))) :
    Cone (DerivedCategory.quotPowFunctor J I ⋙ tensorLeft K) :=
  ((tensorLeft K).mapCone (DerivedCategory.quotPowCone J I)).extend (ρ_ K).inv

private def wrapperIndex (wrapper : ConstantInfo) (idx : Expr) : MetaM (Expr × Expr) := do
  let .const _ compLevels := idx.getAppFn | throwError "index is not a constant application"
  let ia := idx.getAppArgs
  let ta := (ia[7]!).getAppArgs
  let ls := compLevels.toArray
  let levels := [ls[4]!, ls[1]!]
  let args := #[ia[2]!, ia[1]!, ia[3]!, ta[2]!, ia[6]!, ta[3]!]
  let app := mkAppN (.const wrapper.name levels) args
  let expanded ← instantiateLambda (wrapper.instantiateValueLevelParams! levels true) args
  return (app, expanded)

private def hint (info : ConstantInfo) : String :=
  match info with
  | .defnInfo d => match d.hints with
    | .opaque => "opaque"
    | .abbrev => "abbrev"
    | .regular h => s!"regular:{h}"
  | _ => "unavailable"

set_option maxHeartbeats 800000 in
run_cmd do
  let env ← getEnv
  let mode := (← IO.getEnv "DCC_NS_CELL").getD "validate"
  let some baseline := env.find? ``realInlineCone | throwError "missing staged inline cone"
  let inferred ← liftTermElabM <| inferType (baseline.value! true)
  logInfo m!"REPLAY_BASE inferredHash={hash inferred} declaredHash={hash baseline.type} mode={mode}"
  let some abbrevInfo := env.find? ``abbrevDiagram | throwError "missing abbreviation"
  let some defInfo := env.find? ``defDiagram | throwError "missing definition"
  let some reducibleInfo := env.find? ``reducibleDiagram | throwError "missing reducible definition"
  if mode == "validate" then
    logInfo m!"WRAPPER_META abbrevHint={hint abbrevInfo} defHint={hint defInfo} reducibleHint={hint reducibleInfo} abbrevMeta={repr (getReducibilityStatusCore env abbrevInfo.name)} defMeta={repr (getReducibilityStatusCore env defInfo.name)} reducibleMeta={repr (getReducibilityStatusCore env reducibleInfo.name)} typeEqual={(abbrevInfo.type).equal defInfo.type} defReducibleTypeEqual={(defInfo.type).equal reducibleInfo.type} bodyEqual={(abbrevInfo.value! true).equal (defInfo.value! true)} defReducibleBodyEqual={(defInfo.value! true).equal (reducibleInfo.value! true)} levels={defInfo.levelParams}"
  let cells := #["inline-mismatched", "inline-aligned", "abbrev-mismatched",
      "abbrev-aligned", "def-mismatched", "def-aligned",
      "reducible-mismatched", "reducible-aligned", "one-sided-def-mismatched"]
  liftTermElabM <| forallTelescope baseline.type fun declaredVars declaredBody =>
    forallTelescope inferred fun inferredVars inferredBody => do
      let declaredIdx := declaredBody.getAppArgs[4]!
      let inferredIdx := inferredBody.getAppArgs[4]!
      let declaredM := ((declaredIdx.getAppArgs[7]!).getAppArgs[2]!)
      let inferredM := ((inferredIdx.getAppArgs[7]!).getAppArgs[2]!)
      let transportedM := declaredM.replaceFVars declaredVars inferredVars
      logInfo m!"REPLAY_INSTANCE inferredHash={hash inferredM} declaredHash={hash declaredM} alignedInContextHash={hash transportedM} originalEqual={inferredM.equal transportedM}"
      if mode == "validate" then
        let some production := env.find? ``DerivedCategory.derivedCompletionDiagram
          | throwError "missing production diagram"
        let productionValue := production.instantiateValueLevelParams! [Level.param `u] true
        let fixedM ← lambdaTelescope productionValue fun productionVars productionBody => do
          let exposed := productionBody.replaceFVars productionVars declaredVars
          let some productionM := exposed.find? (fun e =>
            e.getAppFn.isConstOf `DerivedCategory.monoidalCategoryOfMonoidalClosedBraidedCategory)
            | throwError "missing fixed monoidal application in production body"
          let inferredAlignedM := inferredM.replaceFVars inferredVars declaredVars
          logInfo m!"PRODUCTION_BODY exposedHash={hash exposed} equalsInferred={exposed.equal (inferredIdx.replaceFVars inferredVars declaredVars)} equalsDeclared={exposed.equal declaredIdx} fixedMHash={hash productionM} equalsInferredM={productionM.equal inferredAlignedM} equalsDeclaredM={productionM.equal declaredM} arity={productionM.getAppArgs.size}"
          for i in [:productionM.getAppArgs.size] do
            logInfo m!"PRODUCTION_M_ARG index={i} fixedHash={hash productionM.getAppArgs[i]!} inferredHash={hash inferredAlignedM.getAppArgs[i]!} declaredHash={hash declaredM.getAppArgs[i]!} fixedEqualsInferred={(productionM.getAppArgs[i]!).equal (inferredAlignedM.getAppArgs[i]!)} fixedEqualsDeclared={(productionM.getAppArgs[i]!).equal (declaredM.getAppArgs[i]!)}"
          logInfo m!"PRODUCTION_EXPRS\nEXPOSED_BODY={repr exposed}\nFIXED_MONOIDAL={repr productionM}"
          return productionM
        let some productionCone := env.find? ``DerivedCategory.derivedCompletionCone
          | throwError "missing production cone"
        let productionInferred ← inferType (productionCone.value! true)
        logInfo m!"PRODUCTION_CONE inferredHash={hash productionInferred} declaredHash={hash productionCone.type} equal={productionInferred.equal productionCone.type}"
        forallTelescope productionCone.type fun productionConeVars productionConeDeclared =>
          forallTelescope productionInferred fun productionConeInferredVars productionConeInferred => do
            let prodLeft := productionConeInferred.getAppArgs[4]!
            let prodRight := productionConeDeclared.getAppArgs[4]!
            logInfo m!"PRODUCTION_INDEX inferredHead={repr prodLeft.getAppFn} declaredHead={repr prodRight.getAppFn} declaredArity={prodRight.getAppArgs.size} inferredArity={prodLeft.getAppArgs.size}"
            let prodLeftAligned := prodLeft.replaceFVars productionConeInferredVars productionConeVars
            let .const _ prodLevels := prodRight.getAppFn
              | throwError "production declared index has no constant head"
            let exposedActual ← instantiateLambda
              (production.instantiateValueLevelParams! prodLevels true) prodRight.getAppArgs
            let some prodLeftM := prodLeftAligned.find? (fun e =>
              e.getAppFn.isConstOf `DerivedCategory.monoidalCategoryOfMonoidalClosedBraidedCategory)
              | throwError "missing production inferred monoidal application"
            let some exposedM := exposedActual.find? (fun e =>
              e.getAppFn.isConstOf `DerivedCategory.monoidalCategoryOfMonoidalClosedBraidedCategory)
              | throwError "missing instantiated fixed monoidal application"
            let prodLeftMInBaseline := prodLeftM.replaceFVars productionConeVars declaredVars
            let exposedMInBaseline := exposedM.replaceFVars productionConeVars declaredVars
            logInfo m!"PRODUCTION_ACTUAL exposedEqualsInferred={exposedActual.equal prodLeftAligned} fixedEqualsExposed={fixedM.equal exposedMInBaseline} fixedEqualsOwnInferred={fixedM.equal prodLeftMInBaseline} ownInferredEqualsBaselineInferred={prodLeftMInBaseline.equal (inferredM.replaceFVars inferredVars declaredVars)} ownInferredEqualsBaselineDeclared={prodLeftMInBaseline.equal declaredM} ownInferredHash={hash prodLeftMInBaseline} fixedActualHash={hash exposedMInBaseline}"
            for i in [:prodLeftM.getAppArgs.size] do
              logInfo m!"PRODUCTION_OWN_M_ARG index={i} inferredHash={hash prodLeftM.getAppArgs[i]!} fixedHash={hash exposedM.getAppArgs[i]!} equal={(prodLeftM.getAppArgs[i]!).equal (exposedM.getAppArgs[i]!)}"
            logInfo m!"PRODUCTION_ROOTS\nINFERRED={repr productionInferred}\nDECLARED={repr productionCone.type}\nINDEX_INFERRED={repr prodLeft}\nINDEX_DECLARED={repr prodRight}"
      for cell in cells do
        if mode == "validate" || mode == cell then
          let mut leftIdx := inferredIdx
          let mut rightIdx := declaredIdx
          if cell.endsWith "aligned" then
            let originalTensor := inferredIdx.getAppArgs[7]!
            let alignedTensor := mkAppN originalTensor.getAppFn
              (originalTensor.getAppArgs.set! 2 transportedM)
            leftIdx := mkAppN inferredIdx.getAppFn (inferredIdx.getAppArgs.set! 7 alignedTensor)
          let inlineLeft := leftIdx
          let inlineRight := rightIdx
          let mut leftExpanded := true
          let mut rightExpanded := true
          if !cell.startsWith "inline" then
            let wrapper := if cell.startsWith "abbrev" then abbrevInfo
              else if cell.startsWith "reducible" then reducibleInfo else defInfo
            let (namedLeft, expandedLeft) ← wrapperIndex wrapper leftIdx
            let (namedRight, expandedRight) ← wrapperIndex wrapper rightIdx
            leftExpanded := expandedLeft.equal leftIdx
            rightExpanded := expandedRight.equal rightIdx
            if !cell.startsWith "one-sided" then
              leftIdx := namedLeft
            rightIdx := namedRight
          let leftBody := mkAppN inferredBody.getAppFn (inferredBody.getAppArgs.set! 4 leftIdx)
          let rightBody := mkAppN declaredBody.getAppFn (declaredBody.getAppArgs.set! 4 rightIdx)
          let leftRoot ← mkForallFVars inferredVars leftBody
          let rightRoot ← mkForallFVars declaredVars rightBody
          logInfo m!"CELL cell={cell} leftHash={hash leftRoot} rightHash={hash rightRoot} structural={leftRoot.equal rightRoot} leftHead={repr leftIdx.getAppFn} rightHead={repr rightIdx.getAppFn} leftOneStep={leftExpanded} rightOneStep={rightExpanded} inlineLeftHash={hash inlineLeft} inlineRightHash={hash inlineRight}"
          if mode == "validate" then
            let lctx ← getLCtx
            let leftIndexValid := (Kernel.check env lctx leftIdx).isOk
            let rightIndexValid := (Kernel.check env lctx rightIdx).isOk
            let leftRootValid := (Kernel.check env default leftRoot).isOk
            let rightRootValid := (Kernel.check env default rightRoot).isOk
            logInfo m!"VALID cell={cell} leftIndex={leftIndexValid} rightIndex={rightIndexValid} leftRoot={leftRootValid} rightRoot={rightRootValid}"
            logInfo m!"CELL_EXPRS cell={cell}\nLEFT_ROOT={repr leftRoot}\nRIGHT_ROOT={repr rightRoot}\nLEFT_INDEX={repr leftIdx}\nRIGHT_INDEX={repr rightIdx}\nINFERRED_MONOIDAL={repr inferredM}\nDECLARED_MONOIDAL={repr declaredM}"
          else
            let result := Kernel.isDefEq env default leftRoot rightRoot
            match result with
            | .ok b => logInfo m!"REPLAY_RESULT cell={cell} result={b}"
            | .error _ => logInfo m!"REPLAY_RESULT cell={cell} result=error"

end HistoricalR2
