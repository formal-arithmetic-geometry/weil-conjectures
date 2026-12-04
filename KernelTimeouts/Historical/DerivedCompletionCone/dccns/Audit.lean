import WeilConjectures.CategoryTheory.DerivedCategory.Complete.Defs

open Lean Elab Command Meta
open CategoryTheory Limits MonoidalCategory Opposite

universe w v' u' u

namespace HistoricalNS

variable {C : Type (u + 1)} [Category.{u} C] [EssentiallySmall.{u + 1} C]
  (J : GrothendieckTopology C) {R : Type (u + 1)} [CommRing R] (I : Ideal R)

noncomputable abbrev abbrevDiagram
    (K : DerivedCategory (Sheaf J (ModuleCat.{u + 1} R))) :
    ℕᵒᵖ ⥤ DerivedCategory (Sheaf J (ModuleCat.{u + 1} R)) :=
  DerivedCategory.quotPowFunctor J I ⋙ tensorLeft K

noncomputable def defDiagram
    (K : DerivedCategory (Sheaf J (ModuleCat.{u + 1} R))) :
    ℕᵒᵖ ⥤ DerivedCategory (Sheaf J (ModuleCat.{u + 1} R)) :=
  DerivedCategory.quotPowFunctor J I ⋙ tensorLeft K

@[reducible] noncomputable def reducibleDiagram
    (K : DerivedCategory (Sheaf J (ModuleCat.{u + 1} R))) :
    ℕᵒᵖ ⥤ DerivedCategory (Sheaf J (ModuleCat.{u + 1} R)) :=
  DerivedCategory.quotPowFunctor J I ⋙ tensorLeft K

private partial def telescope (n : Name) (e : Expr) (i : Nat := 0) : CommandElabM Unit := do
  match e with
  | .forallE binder domain body info =>
    logInfo m!"TELESCOPE name={n} index={i} binder={binder} info={repr info}\nDOMAIN={repr domain}"
    telescope n body (i + 1)
  | _ => logInfo m!"TELESCOPE_END name={n} binders={i}\nRESULT={repr e}"

private def dump (n : Name) : CommandElabM Unit := do
  let env ← getEnv
  let some info := env.find? n | throwError m!"missing {n}"
  let kind := match info with
    | .defnInfo _ => "definition"
    | .thmInfo _ => "theorem"
    | .opaqueInfo _ => "opaque"
    | _ => "other"
  let hints := match info with
    | .defnInfo d => match d.hints with
      | .opaque => "opaque"
      | .abbrev => "abbrev"
      | .regular h => s!"regular:{h}"
    | _ => "unavailable"
  logInfo m!"DECL name={n} kind={kind} hints={hints} metaReducibility={repr (getReducibilityStatusCore env n)} levels={info.levelParams} typeHash={hash info.type}\nTYPE={repr info.type}"
  telescope n info.type
  if kind == "definition" then
    let value := info.value! true
    logInfo m!"VALUE name={n} hash={hash value}\nEXPR={repr value}"

set_option maxHeartbeats 0 in
run_cmd do
  for n in [``DerivedCategory.derivedCompletionDiagram,
      ``HistoricalNS.abbrevDiagram, ``HistoricalNS.defDiagram,
      ``HistoricalNS.reducibleDiagram,
      ``DerivedCategory.derivedCompletionCone] do
    dump n
  let env ← getEnv
  for (n, info) in env.constants.map₂.toList do
    if n.toString.startsWith "DerivedCategory.derivedCompletionDiagram._proof_" ||
        n.toString.startsWith "HistoricalNS.abbrevDiagram._proof_" ||
        n.toString.startsWith "HistoricalNS.defDiagram._proof_" ||
        n.toString.startsWith "HistoricalNS.reducibleDiagram._proof_" then
      logInfo m!"AUX name={n}\nTYPE={repr info.type}"

end HistoricalNS
