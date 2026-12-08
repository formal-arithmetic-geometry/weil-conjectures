/-
Copyright (c) 2020 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Lean.Compiler.NoncomputableAttr
public import Lean.Util.NumApps
public import Lean.Meta.Eqns
public import Lean.Elab.RecAppSyntax
public import Lean.Meta.WrapInstance
public import Lean.Elab.DefView
public section

namespace Lean.Elab
open Meta
open Term

register_builtin_option cleanup.letToHave : Bool := {
  defValue := true
  descr    := "Enables transforming `let`s to `have`s after elaborating declarations."
}

/--
  A (potentially recursive) definition.
  The elaborator converts it into Kernel definitions using many different strategies.
-/
structure PreDefinition where
  ref         : Syntax
  kind        : DefKind
  levelParams : List Name
  modifiers   : Modifiers
  declName    : Name
  binders     : Syntax
  numSectionVars : Nat := 0
  type        : Expr
  value       : Expr
  termination : TerminationHints
  deriving Inhabited

def PreDefinition.filterAttrs (preDef : PreDefinition) (p : Attribute → Bool) : PreDefinition :=
  { preDef with modifiers := preDef.modifiers.filterAttrs p }

/--
Applies `Lean.instantiateMVars` to the types of values of each predefinition.
-/
def instantiateMVarsAtPreDecls (preDefs : Array PreDefinition) : TermElabM (Array PreDefinition) :=
  preDefs.mapM fun preDef => do
    pure { preDef with type := (← instantiateMVars preDef.type), value := (← instantiateMVars preDef.value) }

/--
Applies `Lean.Elab.Term.levelMVarToParam` to the types of each predefinition.
-/
def levelMVarToParamTypesPreDecls (preDefs : Array PreDefinition) : TermElabM (Array PreDefinition) :=
  preDefs.mapM fun preDef => do
    pure { preDef with type := (← levelMVarToParam preDef.type) }

/--
Collects all the level parameters in sorted order from the types and values of each predefinition.
Throws an "unused universe parameter" error if there is an unused `.{...}` parameter.

See `Lean.collectLevelParams`.
-/
private def getLevelParamsPreDecls (preDefs : Array PreDefinition) (scopeLevelNames allUserLevelNames : List Name) : TermElabM (List Name) := do
  let mut s : CollectLevelParams.State := {}
  for preDef in preDefs do
    s := collectLevelParams s preDef.type
    s := collectLevelParams s preDef.value
  match sortDeclLevelParams scopeLevelNames allUserLevelNames s.params with
  | Except.error msg      => throwError msg
  | Except.ok levelParams => pure levelParams

def fixLevelParams (preDefs : Array PreDefinition) (scopeLevelNames allUserLevelNames : List Name) : TermElabM (Array PreDefinition) := do
  profileitM Exception s!"fix level params" (← getOptions) do
    withTraceNode `Elab.def.fixLevelParams (fun _ => return m!"fix level params") do
      -- We used to use `shareCommon` here, but is was a bottleneck
      let levelParams ← getLevelParamsPreDecls preDefs scopeLevelNames allUserLevelNames
      let us := levelParams.map mkLevelParam
      let fixExpr (e : Expr) : Expr :=
        e.replace fun c => match c with
          | Expr.const declName _ => if preDefs.any fun preDef => preDef.declName == declName then some $ Lean.mkConst declName us else none
          | _ => none
      return preDefs.map fun preDef =>
        { preDef with
          type        := fixExpr preDef.type,
          value       := fixExpr preDef.value,
          levelParams := levelParams }

def applyAttributesOf (preDefs : Array PreDefinition) (applicationTime : AttributeApplicationTime) : TermElabM Unit := do
  for preDef in preDefs do
    applyAttributesAt preDef.declName preDef.modifiers.attrs applicationTime

/--
Applies `Meta.letToHave` to the values of defs, instances, and abbrevs.
Does not apply the transformation to values that are proofs, or to unsafe definitions.
-/
def letToHaveValue (preDef : PreDefinition) : MetaM PreDefinition := withRef preDef.ref do
  if !cleanup.letToHave.get (← getOptions)
      || preDef.modifiers.isUnsafe
      || preDef.kind matches .theorem | .example | .opaque then
    return preDef
  else if ← Meta.isProp preDef.type then
    return preDef
  else
    let value ← Meta.letToHave preDef.value
    return { preDef with value }

/--
Applies `Meta.letToHave` to the type of the predef.
-/
def letToHaveType (preDef : PreDefinition) : MetaM PreDefinition := withRef preDef.ref do
  if !cleanup.letToHave.get (← getOptions) || preDef.kind matches .example then
    return preDef
  else
    let type ← Meta.letToHave preDef.type
    return { preDef with type }

private def dccTraceAnchors (stage : String) (e : Expr) : MetaM Unit := do
  Meta.forEachExpr e fun sub => do
    let fn := sub.getAppFn
    let args := sub.getAppArgs
    if (fn.isConstOf `DerivedCategory.monoidalCategoryOfMonoidalClosedBraidedCategory &&
        args.size == 10) ||
        (fn.isConstOf `CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall &&
        args.size == 8) then
      IO.println s!"DCC_FU_ANCHOR_BEGIN stage={stage} hash={hash sub} arity={args.size} argHashes={repr (args.map hash)}"
      (← IO.getStdout).flush
      IO.println s!"DCC_FU_ANCHOR_EXPR stage={stage} expr={repr sub}"
      (← IO.getStdout).flush

private def dccFindProvider (e : Expr) : Option Expr :=
  e.find? fun sub => sub.getAppFn.isConstOf
    `DerivedCategory.monoidalCategoryOfMonoidalClosedBraidedCategory && sub.getAppArgs.size == 10

private def dccFindSheafify (e : Expr) : Option Expr :=
  e.find? fun sub => sub.getAppFn.isConstOf
    `CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall &&
      sub.getAppArgs.size == 8

private partial def dccFirstDifference (a b : Expr) (path : String) : String :=
  if a.equal b then "equal"
  else match a, b with
  | .app f x, .app g y =>
    if f.equal g then dccFirstDifference x y s!"{path}/arg"
    else dccFirstDifference f g s!"{path}/fn"
  | .forallE _ d body _, .forallE _ d' body' _ =>
    if d.equal d' then dccFirstDifference body body' s!"{path}/body"
    else dccFirstDifference d d' s!"{path}/domain"
  | .lam _ d body _, .lam _ d' body' _ =>
    if d.equal d' then dccFirstDifference body body' s!"{path}/body"
    else dccFirstDifference d d' s!"{path}/domain"
  | _, _ => path

private def dccHeadName (e : Expr) : String :=
  match e.getAppFn with
  | .const n _ => toString n
  | x => toString x.ctorName

private def dccGeneratedNames (e : Expr) : Array Name :=
  let names := #[`HistoricalR2.realInlineCone._proof_1,
    `HistoricalR2.realInlineCone._proof_2, `HistoricalR2.realInlineCone._proof_3,
    `HistoricalR2.realInlineCone._proof_4, `HistoricalR2.realInlineCone._proof_5,
    `HistoricalR2.realInlineCone._proof_6, `HistoricalR2.realInlineCone._proof_7,
    `HistoricalR2.realInlineCone._proof_8, `HistoricalR2.realInlineCone._proof_9,
    `HistoricalR2.realInlineCone._proof_10, `HistoricalR2.realInlineCone._proof_11,
    `HistoricalR2.realInlineCone._proof_12]
  names.filter fun n => (e.find? fun sub => sub.isConstOf n).isSome

private partial def dccAoPath (e : Expr) (path : String) : Option String :=
  if e.getAppFn.isConstOf `DerivedCategory.monoidalCategoryOfMonoidalClosedBraidedCategory &&
      e.getAppArgs.size == 10 then some path
  else match e with
  | .app f a =>
    (dccAoPath f s!"{path}/fn").orElse fun _ =>
      dccAoPath a s!"{path}/arg"
  | .lam _ d b _ | .forallE _ d b _ =>
    (dccAoPath d s!"{path}/domain").orElse fun _ =>
      dccAoPath b s!"{path}/body"
  | .letE _ t v b _ =>
    (dccAoPath t s!"{path}/type").orElse fun _ =>
      (dccAoPath v s!"{path}/value").orElse fun _ =>
        dccAoPath b s!"{path}/body"
  | .mdata _ b => dccAoPath b s!"{path}/body"
  | .proj _ _ b => dccAoPath b s!"{path}/body"
  | _ => none

private def dccAoCapture (stage : String) (declType value : Expr) : MetaM Unit := do
  let some diagram := (← getEnv).find? `DerivedCategory.derivedCompletionDiagram
    | return
  let diagramValue := diagram.value! true
  lambdaTelescope value fun valueBinders valueBody =>
    lambdaTelescope diagramValue fun diagramBinders diagramBody =>
      forallTelescope declType fun typeBinders _ => do
        IO.println s!"DCC_AO_BINDERS stage={stage} value={valueBinders.size} diagram={diagramBinders.size} type={typeBinders.size}"
        for i in [:valueBinders.size] do
          let vd ← valueBinders[i]!.fvarId!.getDecl
          let dd ← diagramBinders[i]!.fvarId!.getDecl
          let td ← typeBinders[i]!.fvarId!.getDecl
          IO.println s!"DCC_AO_BINDER stage={stage} index={i} value={repr valueBinders[i]!} diagram={repr diagramBinders[i]!} type={repr typeBinders[i]!} valueName={vd.userName} diagramName={dd.userName} typeName={td.userName} valueDomainHash={hash vd.type} diagramDomainHash={hash dd.type} typeDomainHash={hash td.type}"
        let diagramBody := diagramBody.replaceFVars diagramBinders valueBinders
        if let some vp := dccFindProvider valueBody then
          if let some dp := dccFindProvider diagramBody then
            IO.println s!"DCC_AO_PROVIDER stage={stage} valueHash={hash vp} diagramHash={hash dp} equal={vp.equal dp} valueFn={repr vp.getAppFn} diagramFn={repr dp.getAppFn}"
            (← IO.getStdout).flush
            IO.println s!"DCC_AO_PROVIDER_EXPR stage={stage} side=value expr={repr vp}"
            (← IO.getStdout).flush
            IO.println s!"DCC_AO_PROVIDER_EXPR stage={stage} side=diagram expr={repr dp}"
            (← IO.getStdout).flush
            for i in [:10] do
              let va := vp.getAppArgs[i]!
              let da := dp.getAppArgs[i]!
              IO.println s!"DCC_AO_ARG stage={stage} index={i} equal={va.equal da} valueHash={hash va} diagramHash={hash da} first={dccFirstDifference va da "provider"} valueHead={dccHeadName va} diagramHead={dccHeadName da}"
            (← IO.getStdout).flush
        else
          IO.println s!"DCC_AO_PROVIDER_MISSING stage={stage} side=value"
        if valueBinders.size == 8 then
          let vd ← valueBinders[7]!.fvarId!.getDecl
          IO.println s!"DCC_AO_K_DOMAIN stage={stage} expr={repr vd.type}"
          (← IO.getStdout).flush

private def dccTraceAligned (stage : String) (declType value : Expr)
    (verbose : Bool := true) : MetaM Unit := do
  lambdaTelescope value fun xs valueBody =>
    forallTelescope declType fun ys typeBody => do
      IO.println s!"DCC_FU_ALIGN_BEGIN stage={stage} valueBinders={xs.size} typeBinders={ys.size}"
      (← IO.getStdout).flush
      if xs.size == 8 && ys.size == 8 then
        let typeBody := typeBody.replaceFVars ys xs
        let valueKDomain := (← xs[7]!.fvarId!.getDecl).type
        let typeKDomain := ((← ys[7]!.fvarId!.getDecl).type).replaceFVars ys xs
        if let some vp := dccFindSheafify valueKDomain then
          if let some tp := dccFindSheafify typeKDomain then
            if verbose then
              IO.println s!"DCC_FU_ALIGN_P1 stage={stage} equal={vp.equal tp} valueHash={hash vp} typeHash={hash tp}\nVALUE={repr vp}\nTYPE={repr tp}"
              (← IO.getStdout).flush
        if let some vp := valueKDomain.find? fun sub =>
            sub.getAppFn.isConstOf `HistoricalR2.realInlineCone._proof_1 &&
              sub.getAppArgs.size == 6 then
          if let some tp := dccFindSheafify typeKDomain then
            if verbose then
              IO.println s!"DCC_FU_ALIGN_P1_REPLACED stage={stage} valueHash={hash vp} typeHash={hash tp}\nVALUE={repr vp}\nTYPE={repr tp}"
              (← IO.getStdout).flush
        if let some vp := dccFindProvider valueBody then
          if let some tp := dccFindProvider typeBody then
            if verbose then
              IO.println s!"DCC_FU_ALIGN_P2 stage={stage} equal={vp.equal tp} valueHash={hash vp} typeHash={hash tp}\nVALUE={repr vp}\nTYPE={repr tp}"
              (← IO.getStdout).flush
            let va := vp.getAppArgs
            let ta := tp.getAppArgs
            for i in [:10] do
              if verbose then
                IO.println s!"DCC_FU_ALIGN_ARG stage={stage} index={i} equal={(va[i]!).equal (ta[i]!)} valueHash={hash (va[i]!)} typeHash={hash (ta[i]!)} valueHead={dccHeadName (va[i]!)} typeHead={dccHeadName (ta[i]!)} first={dccFirstDifference (va[i]!) (ta[i]!) "root"} aux={repr (dccGeneratedNames (va[i]!))}"
              else
                IO.println s!"DCC_FU_ALIGN_ARG stage={stage} index={i} equal={(va[i]!).equal (ta[i]!)} valueHash={hash (va[i]!)} typeHash={hash (ta[i]!)}"
            (← IO.getStdout).flush
            if let .const providerName levels := vp.getAppFn then
              if let some info := (← getEnv).find? providerName then
                let mut valueType := info.instantiateTypeLevelParams levels
                let mut declaredType := info.instantiateTypeLevelParams levels
                for i in [:10] do
                  match valueType, declaredType with
                  | .forallE _ valueDomain valueBody _, .forallE _ declaredDomain declaredBody _ =>
                    IO.println s!"DCC_FU_DOMAIN stage={stage} index={i} equal={valueDomain.equal declaredDomain} valueHash={hash valueDomain} typeHash={hash declaredDomain}"
                    if stage == "post" && verbose then
                      IO.println s!"DCC_FU_DOMAIN_EXPR stage={stage} index={i}\nVALUE={repr valueDomain}\nTYPE={repr declaredDomain}"
                    valueType := valueBody.instantiate1 (va[i]!)
                    declaredType := declaredBody.instantiate1 (ta[i]!)
                  | _, _ => IO.println s!"DCC_FU_DOMAIN_MISSING stage={stage} index={i}"
                IO.println s!"DCC_FU_RESULT_TYPE stage={stage} equal={valueType.equal declaredType} valueHash={hash valueType} typeHash={hash declaredType}"
                if stage == "post" && verbose then
                  IO.println s!"DCC_FU_RESULT_TYPE_EXPR stage={stage}\nVALUE={repr valueType}\nTYPE={repr declaredType}"
                (← IO.getStdout).flush

def abstractNestedProofs (preDef : PreDefinition) (cache := true) : MetaM PreDefinition := withRef preDef.ref do
  if preDef.kind.isTheorem || preDef.kind.isExample then
    pure preDef
  else do
    let aoTrace := (← IO.getEnv "DCC_AO_TRACE") == some "1" &&
      preDef.declName == `DerivedCategory.derivedCompletionCone
    if aoTrace then
      IO.println s!"DCC_AO_PRE event=AO-PRE-1 name={preDef.declName} levels={preDef.levelParams} typeHash={hash preDef.type} valueHash={hash preDef.value}"
      (← IO.getStdout).flush
      dccAoCapture "pre" preDef.type preDef.value
      if (← IO.getEnv "DCC_AO_FULL") == some "1" then
        IO.println s!"DCC_AO_FULL_TYPE stage=pre expr={repr preDef.type}"
        (← IO.getStdout).flush
        IO.println s!"DCC_AO_FULL_VALUE stage=pre expr={repr preDef.value}"
        (← IO.getStdout).flush
    if (← IO.getEnv "DCC_NS_STAGE_TRACE") == some "1" then
      IO.println s!"DCC_NS_PREDEF_SEEN name={preDef.declName}"
    if preDef.declName == `HistoricalR2.realInlineCone &&
        (← IO.getEnv "DCC_HB_CONTROL_LOG") == some "1" then
      IO.println s!"DCC_HB_OPTION maxHeartbeats={maxHeartbeats.get (← getOptions)} maxRecDepth={maxRecDepth.get (← getOptions)}"
    let nsTarget ← IO.getEnv "DCC_NS_TARGET"
    let nsTrace := nsTarget == some preDef.declName.toString
    let trace := ((← IO.getEnv "DCC_FU_TRACE") == some "1" &&
      preDef.declName == `HistoricalR2.realInlineCone) ||
      ((← IO.getEnv "DCC_NS_STAGE_TRACE") == some "1" && nsTrace)
    let summary := (← IO.getEnv "DCC_HB_STAGE_SUMMARY") == some "1" &&
      preDef.declName == `HistoricalR2.realInlineCone
    if summary then
      IO.println s!"DCC_FU_PRE_BEGIN decl={preDef.declName} levels={preDef.levelParams} typeHash={hash preDef.type} valueHash={hash preDef.value}"
      dccTraceAligned "pre" preDef.type preDef.value false
    if trace then
      IO.println s!"DCC_FU_PRE_BEGIN decl={preDef.declName} levels={preDef.levelParams} typeHash={hash preDef.type} valueHash={hash preDef.value}"
      (← IO.getStdout).flush
      IO.println s!"DCC_FU_PRE_TYPE type={repr preDef.type}"
      (← IO.getStdout).flush
      if nsTrace then
        IO.println s!"DCC_NS_PRE_VALUE value={repr preDef.value}"
        (← IO.getStdout).flush
      dccTraceAnchors "declared-pre" preDef.type
      dccTraceAnchors "value-pre" preDef.value
      dccTraceAligned "pre" preDef.type preDef.value
    let value ←
      withDeclNameForAuxNaming preDef.declName do
        Meta.abstractNestedProofs (cache := cache) preDef.value
    if aoTrace then
      IO.println s!"DCC_AO_POST event=AO-POST-1 name={preDef.declName} typeHash={hash preDef.type} valueHash={hash value}"
      (← IO.getStdout).flush
      dccAoCapture "post" preDef.type value
      if (← IO.getEnv "DCC_AO_FULL") == some "1" then
        IO.println s!"DCC_AO_FULL_TYPE stage=post expr={repr preDef.type}"
        (← IO.getStdout).flush
        IO.println s!"DCC_AO_FULL_VALUE stage=post expr={repr value}"
        (← IO.getStdout).flush
    if summary then
      IO.println s!"DCC_FU_POST_BEGIN decl={preDef.declName} typeHash={hash preDef.type} valueHash={hash value}"
      dccTraceAligned "post" preDef.type value false
    if trace then
      IO.println s!"DCC_FU_POST_BEGIN decl={preDef.declName} typeHash={hash preDef.type} valueHash={hash value}"
      (← IO.getStdout).flush
      if nsTrace then
        IO.println s!"DCC_NS_POST_VALUE value={repr value}"
        (← IO.getStdout).flush
      dccTraceAnchors "value-post" value
      dccTraceAligned "post" preDef.type value
    pure { preDef with value := value }

/-- Auxiliary method for (temporarily) adding pre definition as an axiom -/
def addAsAxiom (preDef : PreDefinition) : MetaM Unit := do
  withRef preDef.ref do
    addDecl <| Declaration.axiomDecl { name := preDef.declName, levelParams := preDef.levelParams, type := preDef.type, isUnsafe := preDef.modifiers.isUnsafe }

private def shouldGenCodeFor (preDef : PreDefinition) : Bool :=
  !preDef.kind.isTheorem && !preDef.modifiers.isNoncomputable

private def compileDecl (decl : Declaration) : TermElabM Unit := do
  Lean.compileDecl
    -- `meta` should disregard `noncomputable section`
    (logErrors := !(← read).isNoncomputableSection || decl.getTopLevelNames.any (isMarkedMeta (← getEnv)))
    decl

register_builtin_option diagnostics.threshold.proofSize : Nat := {
  defValue := 16384
  descr    := "only display proof statistics when proof has at least this number of terms"
}

private def reportTheoremDiag (d : TheoremVal) : TermElabM Unit := do
  if (← isDiagnosticsEnabled) then
    let proofSize ← d.value.numObjs
    if proofSize > diagnostics.threshold.proofSize.get (← getOptions) then
      let sizeMsg := MessageData.trace { cls := `size } m!"{proofSize}" #[]
      let constOccs ← d.value.numApps (threshold := diagnostics.threshold.get (← getOptions))
      let constOccsMsg ← constOccs.mapM fun (declName, numOccs) => return MessageData.trace { cls := `occs } m!"{.ofConstName declName} ↦ {numOccs}" #[]
      -- let info
      logInfo <| MessageData.trace { cls := `theorem } m!"{d.name}" (#[sizeMsg] ++ constOccsMsg)

/--
Adds the docstring, if relevant.

This should be done just after compilation so the predefinition can be executed in examples in its
docstring. If code generation will not occur, then it should be done after adding the declaration
to the environment.
-/
def addPreDefDocs (docCtx : LocalContext × LocalInstances) (preDef : PreDefinition) : TermElabM Unit := do
  if let some doc := preDef.modifiers.docString? then
    withLCtx docCtx.1 docCtx.2 do
      addDocString preDef.declName preDef.binders doc

/--
Adds constant info to the definition name. This should occur after executing post-compilation
attributes, in case they have an effect on hovers.
-/
def addPreDefInfo (preDef : PreDefinition) : TermElabM Unit := do
  withSaveInfoContext do  -- save new env that includes docstring and constant
    addTermInfo' preDef.ref (← mkConstWithLevelParams preDef.declName) (isBinder := true)


private def addNonRecAux (docCtx : LocalContext × LocalInstances) (preDef : PreDefinition) (compile : Bool)
    (all : List Name) (applyAttrAfterCompilation := true) (cacheProofs := true) (cleanupValue := false)
    (isRecursive := false) : TermElabM Unit :=
  withRef preDef.ref do
    let lbMode ← IO.getEnv "DCC_LB_AUX_MODE"
    let lbTarget := preDef.declName == `DerivedCategory.derivedCompletionCone
    let effectiveCache := cacheProofs && !(lbTarget && lbMode == some "whole")
    if lbTarget && lbMode.isSome then
      IO.println s!"DCC_LB_PIPELINE decl={preDef.declName} compile={compile} cacheProofs={cacheProofs} effectiveCache={effectiveCache} mode={lbMode.getD ""} typeHash={hash preDef.type} valueHash={hash preDef.value}"
      (← IO.getStdout).flush
    let preDef ← abstractNestedProofs (cache := effectiveCache) preDef
    let preDef ← letToHaveType preDef
    let preDef ← if cleanupValue then letToHaveValue preDef else pure preDef
    let mkDefDecl : TermElabM Declaration :=
      return Declaration.defnDecl {
          name := preDef.declName, levelParams := preDef.levelParams, type := preDef.type, value := preDef.value
          hints := ReducibilityHints.regular (getMaxHeight (← getEnv) preDef.value + 1)
          safety := if preDef.modifiers.isUnsafe then DefinitionSafety.unsafe else DefinitionSafety.safe,
          all }
    let mkThmDecl : TermElabM Declaration := do
      let d := {
        name := preDef.declName, levelParams := preDef.levelParams, type := preDef.type, value := preDef.value, all
      }
      reportTheoremDiag d
      return Declaration.thmDecl d
    let decl ←
      match preDef.kind with
      | DefKind.«theorem» => mkThmDecl
      | DefKind.«opaque»  =>
        pure <| Declaration.opaqueDecl {
          name := preDef.declName, levelParams := preDef.levelParams, type := preDef.type, value := preDef.value
          isUnsafe := preDef.modifiers.isUnsafe, all
        }
      | DefKind.«abbrev»  =>
        pure <| Declaration.defnDecl {
          name := preDef.declName, levelParams := preDef.levelParams, type := preDef.type, value := preDef.value
          hints := ReducibilityHints.«abbrev»
          safety := if preDef.modifiers.isUnsafe then DefinitionSafety.unsafe else DefinitionSafety.safe,
          all }
      | DefKind.def | DefKind.example => mkDefDecl
      | DefKind.«instance» => if ← Meta.isProp preDef.type then mkThmDecl else mkDefDecl
    if ((← IO.getEnv "DCC_FU_TRACE") == some "1" &&
        preDef.declName == `HistoricalR2.realInlineCone) ||
        ((← IO.getEnv "DCC_NS_STAGE_TRACE") == some "1" &&
          (← IO.getEnv "DCC_NS_TARGET") == some preDef.declName.toString) then
      IO.println s!"DCC_FU_FINAL_BEGIN decl={preDef.declName} typeHash={hash preDef.type} valueHash={hash preDef.value}"
      (← IO.getStdout).flush
    if (← IO.getEnv "DCC_HB_STAGE_SUMMARY") == some "1" &&
        preDef.declName == `HistoricalR2.realInlineCone then
      IO.println s!"DCC_FU_FINAL_BEGIN decl={preDef.declName} typeHash={hash preDef.type} valueHash={hash preDef.value}"
    addDecl decl
    if isRecursive then markAsRecursive preDef.declName
    applyAttributesOf #[preDef] AttributeApplicationTime.afterTypeChecking
    match preDef.modifiers.computeKind with
    -- Tags may have been added by `elabMutualDef` already, but that is not the only caller
    | .meta          => if !isMarkedMeta (← getEnv) preDef.declName then modifyEnv (markMeta · preDef.declName)
    | .noncomputable => if !isNoncomputable (asyncMode := .local) (← getEnv) preDef.declName then modifyEnv (addNoncomputable · preDef.declName)
    | _              => pure ()
    if compile && shouldGenCodeFor preDef then
      compileDecl decl
    if applyAttrAfterCompilation then
      saveEqnAffectingOptions preDef.declName
      enableRealizationsForConst preDef.declName
    addPreDefDocs docCtx preDef
    if applyAttrAfterCompilation then
      applyAttributesOf #[preDef] AttributeApplicationTime.afterCompilation
    addPreDefInfo preDef


def addAndCompileNonRec (docCtx : LocalContext × LocalInstances) (preDef : PreDefinition)
    (all : List Name := [preDef.declName]) (cleanupValue := false) (isRecursive := false) : TermElabM Unit := do
  addNonRecAux docCtx preDef (compile := true) (all := all) (cleanupValue := cleanupValue) (isRecursive := isRecursive)

def addNonRec (docCtx : LocalContext × LocalInstances) (preDef : PreDefinition)
    (applyAttrAfterCompilation := true) (all : List Name := [preDef.declName]) (cacheProofs := true)
    (cleanupValue := false) (isRecursive := false) : TermElabM Unit := do
  addNonRecAux docCtx preDef (compile := false) (applyAttrAfterCompilation := applyAttrAfterCompilation)
    (all := all) (cacheProofs := cacheProofs) (cleanupValue := cleanupValue) (isRecursive := isRecursive)

/--
  Eliminate recursive application annotations containing syntax. These annotations are used by the well-founded recursion module
  to produce better error messages. -/
def eraseRecAppSyntaxExpr (e : Expr) : CoreM Expr := do
  if e.find? hasRecAppSyntax |>.isSome then
    Core.transform e (post := fun e => pure <| TransformStep.done <| if hasRecAppSyntax e then e.mdataExpr! else e)
  else
    return e

def eraseRecAppSyntax (preDef : PreDefinition) : CoreM PreDefinition :=
  return { preDef with value := (← eraseRecAppSyntaxExpr preDef.value) }

def addAndCompileUnsafe
    (docCtx : LocalContext × LocalInstances) (preDefs : Array PreDefinition)
    (safety := DefinitionSafety.unsafe) :
    TermElabM Unit := do
  let preDefs ← preDefs.mapM fun d => eraseRecAppSyntax d
  withRef preDefs[0]!.ref do
    let all  := preDefs.toList.map (·.declName)
    let decl := Declaration.mutualDefnDecl <| ← preDefs.toList.mapM fun preDef => return {
        name        := preDef.declName
        levelParams := preDef.levelParams
        type        := preDef.type
        value       := preDef.value
        hints       := ReducibilityHints.opaque
        safety, all
      }
    addDecl decl
    applyAttributesOf preDefs AttributeApplicationTime.afterTypeChecking
    compileDecl decl
    for preDef in preDefs do
      addPreDefDocs docCtx preDef
    applyAttributesOf preDefs AttributeApplicationTime.afterCompilation
    for preDef in preDefs do
      addPreDefInfo preDef
    return ()

def addAndCompilePartialRec
    (docCtx : LocalContext × LocalInstances) (preDefs : Array PreDefinition) :
    TermElabM Unit := do
  if preDefs.all shouldGenCodeFor then
    withEnableInfoTree false do
      addAndCompileUnsafe docCtx (safety := DefinitionSafety.partial) <| preDefs.map fun preDef =>
        { preDef with
          declName  := Compiler.mkUnsafeRecName preDef.declName
          value     := preDef.value.replace fun e => match e with
            | Expr.const declName us =>
              if preDefs.any fun preDef => preDef.declName == declName then
                some <| mkConst (Compiler.mkUnsafeRecName declName) us
              else
                none
            | _ => none
          modifiers := default }

private def containsRecFn (recFnNames : Array Name) (e : Expr) : Bool :=
  (e.find? fun e => e.isConst && recFnNames.contains e.constName!).isSome

def ensureNoRecFn (recFnNames : Array Name) (e : Expr) : MetaM Unit := do
  if containsRecFn recFnNames e then
    Meta.forEachExpr e fun e => do
      if e.getAppFn.isConst && recFnNames.contains e.getAppFn.constName! then
        throwError "unexpected occurrence of recursive application{indentExpr e}"

/--
Checks that all codomains have the same level, throws an error otherwise.
-/
def checkCodomainsLevel (preDefs : Array PreDefinition) : MetaM Unit := do
  if preDefs.size = 1 then return
  let arities ← preDefs.mapM fun preDef =>
    lambdaTelescope preDef.value fun xs _ => return xs.size
  forallBoundedTelescope preDefs[0]!.type arities[0]!  fun _ type₀ => do
    let u₀ ← getLevel type₀
    for h : i in 1...preDefs.size do
      forallBoundedTelescope preDefs[i].type arities[i]! fun _ typeᵢ =>
      unless ← isLevelDefEq u₀ (← getLevel typeᵢ) do
        withOptions (fun o => pp.sanitizeNames.set o false) do
          throwError m!"invalid mutual definition, result types must be in the same universe " ++
            m!"level, resulting type " ++
            m!"for `{preDefs[0]!.declName}` is{indentExpr type₀} : {← inferType type₀}\n" ++
            m!"and for `{preDefs[i]!.declName}` is{indentExpr typeᵢ} : {← inferType typeᵢ}"

def shareCommonPreDefs (preDefs : Array PreDefinition) : CoreM (Array PreDefinition) := do
  profileitM Exception "share common exprs" (← getOptions) do
    withTraceNode `Elab.def.maxSharing (fun _ => return m!"share common exprs") do
      let mut es := #[]
      for preDef in preDefs do
        es := es.push preDef.type |>.push preDef.value
      es := ShareCommon.shareCommon' es
      let mut result := #[]
      for h : i in *...preDefs.size do
        let preDef := preDefs[i]
        result := result.push { preDef with type := es[2*i]!, value := es[2*i+1]! }
      return result

end Lean.Elab
