/-
Copyright (c) 2020 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Init.Grind.Util
public import Lean.Meta.Closure
public import Lean.Meta.Transform

public section

namespace Lean.Meta

private def dccPtLog [Monad m] [MonadLiftT MetaM m] (s : String) : m Unit :=
  liftMetaM do IO.println s

private initialize dccAoEventCounter : IO.Ref Nat ← IO.mkRef 0

/-- Abstracts the given proof into an auxiliary theorem, suitably pre-processing its type. -/
def abstractProof [Monad m] [MonadLiftT MetaM m] [MonadEnv m] [MonadOptions m] [MonadFinally m]
    (proof : Expr) (cache := true) (postprocessType : Expr → m Expr := pure) : m Expr := do
  let ptTrace := (← liftMetaM do IO.getEnv "DCC_PT_TYPE_TRACE") == some "1" &&
    (proof.getAppFn.isConstOf
        `CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall ||
      proof.getAppFn.isConstOf `instIsGrothendieckAbelianModuleCat)
  if ptTrace then
    dccPtLog s!"DCC_PT_ORIGINAL head={proof.getAppFn.constName!} hash={hash proof} expr={repr proof}"
    for fv in (← liftMetaM getLCtx).getFVars do
      let decl ← liftMetaM fv.fvarId!.getDecl
      dccPtLog s!"DCC_PT_LOCAL id={repr fv} userName={decl.userName} type={repr decl.type} value={repr (decl.value? (allowNondep := true))}"
  let type ← withoutExporting do inferType proof
  if ptTrace then
    dccPtLog s!"DCC_PT_TYPE stage=inferred hash={hash type} expr={repr type}"
  let type ← (Core.betaReduce type : MetaM _)
  if ptTrace then
    dccPtLog s!"DCC_PT_TYPE stage=beta hash={hash type} expr={repr type}"
  let type ← zetaReduce type
  if ptTrace then
    dccPtLog s!"DCC_PT_TYPE stage=zeta hash={hash type} expr={repr type}"
  let type ← postprocessType type
  if ptTrace then
    dccPtLog s!"DCC_PT_TYPE stage=visited hash={hash type} expr={repr type}"
  /- https://github.com/leanprover/lean4/issues/10196
     If we use the cache when the proof contains `sorry`,
     then we may fail to get a "declaration contains 'sorry'" warning for the current declaration. -/
  let cache := cache && !proof.hasSorry
  /- We turn on zetaDelta-expansion to make sure we don't need to perform an expensive `check` step to
    identify which let-decls can be abstracted. If we design a more efficient test, we can avoid the eager zetaDelta expansion step.
    In a benchmark created by @selsam, The extra `check` step was a bottleneck. -/
  let replacement ← mkAuxTheorem (cache := cache) type proof (zetaDelta := true)
  if ptTrace then
    let auxName := replacement.getAppFn.constName!
    dccPtLog s!"DCC_PT_AUX_INPUT name={auxName} hash={hash type} expr={repr type}"
    if let some aux := (← getEnv).find? auxName then
      dccPtLog s!"DCC_PT_AUX_STORED name={auxName} levelParams={repr aux.levelParams} typeHash={hash aux.type} type={repr aux.type} value={repr (aux.value! true)}"
    dccPtLog s!"DCC_PT_REPLACEMENT name={auxName} hash={hash replacement} expr={repr replacement}"
  return replacement

namespace AbstractNestedProofs

def getLambdaBody (e : Expr) : Expr :=
  match e with
  | .lam _ _ b _ => getLambdaBody b
  | _ => e

def isNonTrivialProof (e : Expr) : MetaM Bool := do
  let origEnv ← getEnv
  -- NOTE: this `withoutExporting` is not strictly necessary when considering the Lean elaborator
  -- per se because there `e` is an elaboration result that should have been produced under the same
  -- `Environment.isExporting` setting as the current one, so all referenced constants should be
  -- accessible as is. However, Mathlib's `[to_additive]`, for example, uses `abstractNestedProofs`
  -- on terms that contain the unfolding of non-exposed definitions and so may reference private
  -- declarations but the code might still be run under `isExporting = true` in order to create the
  -- new aux decls in the public scope. Thus we always shift to the private scope here.
  withoutExporting do
  if !(← isProof e) then
    return false
  else if e.isAppOf ``Grind.nestedProof then
    -- Grind.nestedProof is a gadget created by the `grind` tactic.
    -- We want to avoid the situation where `grind` keeps creating them,
    -- and this module, which is used by `grind`, keeps abstracting them.
    return false
  else
    -- We consider proofs such as `fun x => f x a` as trivial.
    -- For example, we don't want to abstract the body of `def rfl`
    (getLambdaBody e).withApp fun f args =>
      pure $ !f.isAtomic ||
        -- Again we may need to re-do an abstraction here for `to_additive` even if in base
        -- elaborator, this condition should never be fulfilled
        f.const?.any (!origEnv.contains ·.1) ||
        args.any fun arg => !arg.isAtomic

structure Context where
  cache    : Bool

abbrev M := ReaderT Context $ MonadCacheT ExprStructEq Expr MetaM

partial def visit (e : Expr) : M Expr := do
  checkSystem "abstract nested proofs"
  if e.isAtomic then
    pure e
  else
    let visitBinders (xs : Array Expr) (k : M Expr) : M Expr := do
      let localInstances ← getLocalInstances
      let mut lctx ← getLCtx
      for x in xs do
        let xFVarId := x.fvarId!
        let localDecl ← xFVarId.getDecl
        let type      ← visit localDecl.type
        let localDecl := localDecl.setType type
        let localDecl ← match localDecl.value? (allowNondep := true) with
           | some value => let value ← visit value; pure <| localDecl.setValue value
           | none       => pure localDecl
        lctx := lctx.modifyLocalDecl xFVarId fun _ => localDecl
      withLCtx lctx localInstances k
    checkCache { val := e : ExprStructEq } fun _ => do
      if (← isNonTrivialProof e) && !e.hasSorry then
        /- Ensure proofs nested in type are also abstracted.
           We skip abstraction for proofs containing `sorry` to avoid generating extra
           "declaration uses sorry" warnings for auxiliary theorems: one per abstracted proof
           instead of a single warning for the main declaration. Additionally, the `zetaDelta`
           expansion in `mkAuxTheorem` can inline let-bound sorry values, causing warnings
           even for proofs that only transitively reference sorry-containing definitions. -/
        let before ← getEnv
        let lbMode ← IO.getEnv "DCC_LB_AUX_MODE"
        let lbTarget := (← getDeclNGen).namePrefix == `DerivedCategory.derivedCompletionCone
        let lbP1 := e.getAppFn.isConstOf
          `CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall
        let lbP3 := e.getAppFn.isConstOf `instIsGrothendieckAbelianModuleCat
        let lbBypass := lbTarget &&
          ((lbMode == some "p1" && lbP1) ||
           (lbMode == some "p3" && lbP3) ||
           (lbMode == some "both" && (lbP1 || lbP3)))
        let replacement ← abstractProof e ((← read).cache && !lbBypass) visit
        let auxName := replacement.getAppFn.constName!
        if lbTarget && (← IO.getEnv "DCC_LB_AUX_TYPE_TRACE") == some "1" then
          let originalType ← withoutExporting do inferType e
          let replacementType ← withoutExporting do inferType replacement
          IO.println s!"DCC_LB_AUX_TYPES originalHash={hash e} originalTypeHash={hash originalType} replacementHash={hash replacement} replacementTypeHash={hash replacementType} originalType={repr originalType} replacementType={repr replacementType}"
          (← IO.getStdout).flush
        if lbTarget && lbMode.isSome then
          IO.println s!"DCC_LB_VISIT mode={lbMode.getD ""} originalHash={hash e} originalHead={e.getAppFn.constName?.getD .anonymous} selected={lbBypass} replacementHash={hash replacement} replacement={auxName} created={!(before.contains auxName)} original={repr e} replacementExpr={repr replacement}"
          (← IO.getStdout).flush
        if (← IO.getEnv "DCC_AO_TRACE") == some "1" &&
            (← getDeclNGen).namePrefix == `DerivedCategory.derivedCompletionCone then
          let event := (← dccAoEventCounter.get) + 1
          dccAoEventCounter.set event
          IO.println s!"DCC_AO_ABSTRACT event=AO-ABS-{event} originalHash={hash e} replacementHash={hash replacement} originalHead={e.getAppFn.constName?.getD .anonymous} replacementHead={auxName} created={!(before.contains auxName)} source=AbstractNestedProofs.visit/abstractProof/mkAuxTheorem"
          (← IO.getStdout).flush
          IO.println s!"DCC_AO_ABSTRACT_ORIGINAL event=AO-ABS-{event} expr={repr e}"
          (← IO.getStdout).flush
          IO.println s!"DCC_AO_ABSTRACT_REPLACEMENT event=AO-ABS-{event} expr={repr replacement}"
          (← IO.getStdout).flush
        let family : Option Nat :=
          if auxName == `HistoricalR2.realInlineCone._proof_1 then some 0
          else if auxName == `HistoricalR2.realInlineCone._proof_2 then some 1
          else if auxName == `HistoricalR2.realInlineCone._proof_3 then some 2
          else if auxName == `HistoricalR2.realInlineCone._proof_6 then some 3
          else if auxName == `HistoricalR2.realInlineCone._proof_12 then some 4
          else none
        let mask := ((← IO.getEnv "DCC_HB_ALIGN_MASK").getD "0").toNat?.getD 0
        let retain := family.any fun i => mask / (2 ^ i) % 2 == 1
        if (← IO.getEnv "DCC_HB_CONTROL_LOG") == some "1" then
          IO.println s!"DCC_HB_OCCURRENCE aux={auxName} originalHash={hash e} replacementHash={hash replacement} created={!(before.contains auxName)} retained={retain}"
        if (← IO.getEnv "DCC_FU_TRACE") == some "1" then
          let auxName := replacement.getAppFn.constName!
          IO.println s!"DCC_FU_REPLACE_BEGIN originalHash={hash e} replacementHash={hash replacement} auxName={auxName} created={!(before.contains auxName)} replacement={repr replacement}"
          (← IO.getStdout).flush
          IO.println s!"DCC_FU_REPLACE_ORIGINAL original={repr e}"
          (← IO.getStdout).flush
          if auxName == `HistoricalR2.realInlineCone._proof_1 ||
              auxName == `HistoricalR2.realInlineCone._proof_12 then
            if let some aux := (← getEnv).find? auxName then
              IO.println s!"DCC_FU_AUX name={auxName} type={repr aux.type}\nvalue={repr (aux.value! true)}"
              (← IO.getStdout).flush
        if retain || (replacement.getAppFn.isConstOf `HistoricalR2.realInlineCone._proof_12 &&
            (← IO.getEnv "DCC_FU_RETAIN_12") == some "1") then
          return e
        pure replacement
      else match e with
        | .lam ..
        | .letE ..     => lambdaLetTelescope e fun xs b => visitBinders xs do mkLambdaFVars xs (← visit b) (usedLetOnly := false) (generalizeNondepLet := false)
        | .forallE ..  => forallTelescope e fun xs b => visitBinders xs do mkForallFVars xs (← visit b)
        | .mdata _ b   => return e.updateMData! (← visit b)
        | .proj _ _ b  => return e.updateProj! (← visit b)
        | .app ..      => e.withApp fun f args => return mkAppN (← visit f) (← args.mapM visit)
        | _            => pure e

end AbstractNestedProofs

/-- Replace proofs nested in `e` with new lemmas. The new lemmas are named using `getDeclNGen`. -/
def abstractNestedProofs (e : Expr) (cache := true) : MetaM Expr := do
  if (← isProof e) then
    -- `e` is a proof itself. So, we don't abstract nested proofs
    return e
  else
    AbstractNestedProofs.visit e |>.run { cache } |>.run

end Lean.Meta
