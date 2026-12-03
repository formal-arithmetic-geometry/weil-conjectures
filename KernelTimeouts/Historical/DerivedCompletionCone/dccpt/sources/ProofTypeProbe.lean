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

private def checkProofType (auxName : Name) : MetaM Unit := do
  let env ← getEnv
  let some aux := env.find? auxName | throwError m!"missing auxiliary {auxName}"
  let declarationKind := match aux with
    | .thmInfo _ => "theorem"
    | .opaqueInfo _ => "opaque"
    | .defnInfo _ => "definition"
    | _ => "other"
  lambdaTelescope (aux.value! true) fun xs body =>
    forallTelescope aux.type fun ys storedResult => do
      let storedResult := storedResult.replaceFVars ys xs
      let lctx ← getLCtx
      let .ok originalType := Kernel.check env lctx body
        | throwError m!"Kernel.check failed on original body of {auxName}"
      let replacement := mkAppN (.const auxName (aux.levelParams.map Level.param)) xs
      let .ok replacementType := Kernel.check env lctx replacement
        | throwError m!"Kernel.check failed on replacement of {auxName}"
      let .ok originalStoredDefEq := Kernel.isDefEq env lctx originalType storedResult
        | throwError m!"Kernel.isDefEq failed for original/stored {auxName}"
      let .ok originalReplacementDefEq := Kernel.isDefEq env lctx originalType replacementType
        | throwError m!"Kernel.isDefEq failed for original/replacement {auxName}"
      logInfo m!"DCC_PT_KERNEL_PROBE name={auxName} kind={declarationKind} binders={xs.size} originalHash={hash originalType} storedHash={hash storedResult} replacementHash={hash replacementType} originalStoredStructural={originalType.equal storedResult} originalStoredDefEq={originalStoredDefEq} originalReplacementStructural={originalType.equal replacementType} originalReplacementDefEq={originalReplacementDefEq}\nORIGINAL_TYPE={repr originalType}\nSTORED_RESULT={repr storedResult}\nREPLACEMENT_TYPE={repr replacementType}"

set_option maxHeartbeats 0 in
run_cmd do
  for auxName in [`HistoricalR2.realInlineCone._proof_1,
      `HistoricalR2.realInlineCone._proof_3] do
    liftTermElabM <| checkProofType auxName

end HistoricalR2
