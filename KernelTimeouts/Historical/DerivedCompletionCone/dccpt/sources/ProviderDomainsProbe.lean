import WeilConjectures.CategoryTheory.DerivedCategory.Complete.Defs

open Lean Elab Command Meta
open CategoryTheory Limits MonoidalCategory Opposite

universe w v' u' u

namespace HistoricalR2

variable {C : Type (u + 1)} [Category.{u} C] [EssentiallySmall.{u + 1} C]
  (J : GrothendieckTopology C) {R : Type (u + 1)} [CommRing R] (I : Ideal R)

set_option debug.skipKernelTC true in
noncomputable def realInlineCone
    (K : DerivedCategory (Sheaf J (ModuleCat.{u + 1} R))) :
    Cone (DerivedCategory.quotPowFunctor J I ⋙ tensorLeft K) :=
  ((tensorLeft K).mapCone (DerivedCategory.quotPowCone J I)).extend (ρ_ K).inv

private def findProvider (e : Expr) : Option Expr :=
  e.find? fun sub => sub.getAppFn.isConstOf
    `DerivedCategory.monoidalCategoryOfMonoidalClosedBraidedCategory &&
      sub.getAppArgs.size == 10

private def probeDomains (value declared : Expr) : MetaM Unit := do
  lambdaTelescope value fun xs valueBody =>
    forallTelescope declared fun ys declaredBody => do
      let declaredBody := declaredBody.replaceFVars ys xs
      let some valueProvider := findProvider valueBody
        | throwError "missing value-side provider"
      let some declaredProvider := findProvider declaredBody
        | throwError "missing declared-side provider"
      let .const providerName levels := valueProvider.getAppFn
        | throwError "unexpected provider head"
      let some provider := (← getEnv).find? providerName
        | throwError "missing provider declaration"
      let valueArgs := valueProvider.getAppArgs
      let declaredArgs := declaredProvider.getAppArgs
      let mut valueType := provider.instantiateTypeLevelParams levels
      let mut declaredType := provider.instantiateTypeLevelParams levels
      let env ← getEnv
      let lctx ← getLCtx
      for i in [:10] do
        match valueType, declaredType with
        | .forallE _ valueDomain valueBody _, .forallE _ declaredDomain declaredBody _ =>
          let result := Kernel.isDefEq env lctx valueDomain declaredDomain
          let defeq := match result with
            | .ok b => toString b
            | .error _ => "kernel-error"
          logInfo m!"DCC_PT_PROVIDER_DOMAIN index={i} valueHash={hash valueDomain} declaredHash={hash declaredDomain} structural={valueDomain.equal declaredDomain} kernelDefEq={defeq} valueArgHash={hash (valueArgs[i]!)} declaredArgHash={hash (declaredArgs[i]!)}"
          valueType := valueBody.instantiate1 (valueArgs[i]!)
          declaredType := declaredBody.instantiate1 (declaredArgs[i]!)
        | _, _ => throwError m!"provider telescope stopped at argument {i}"
      let result := Kernel.isDefEq env lctx valueType declaredType
      let defeq := match result with
        | .ok b => toString b
        | .error _ => "kernel-error"
      logInfo m!"DCC_PT_PROVIDER_RESULT valueHash={hash valueType} declaredHash={hash declaredType} structural={valueType.equal declaredType} kernelDefEq={defeq}"

set_option maxHeartbeats 800000 in
run_cmd do
  let env ← getEnv
  let some info := env.find? ``realInlineCone | throwError "missing realInlineCone"
  liftTermElabM do
    let inferred ← inferType (info.value! true)
    let inferredSort ← inferType inferred
    let declaredSort ← inferType info.type
    logInfo m!"DCC_PT_ROOT inferredHash={hash inferred} declaredHash={hash info.type} inferredSort={repr inferredSort} declaredSort={repr declaredSort}"
    probeDomains (info.value! true) info.type

end HistoricalR2
