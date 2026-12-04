import WeilConjectures.CategoryTheory.DerivedCategory.Complete.Defs

open Lean Elab Command Meta

open CategoryTheory Limits MonoidalCategory Opposite

universe w v' u' u

namespace HistoricalR2
variable {C : Type (u + 1)} [Category.{u} C] [EssentiallySmall.{u + 1} C]
  (J : GrothendieckTopology C) {R : Type (u + 1)} [CommRing R] (I : Ideal R)
noncomputable abbrev abbrevDiagram (K : DerivedCategory (Sheaf J (ModuleCat.{u + 1} R))) :
    ℕᵒᵖ ⥤ DerivedCategory (Sheaf J (ModuleCat.{u + 1} R)) :=
  DerivedCategory.quotPowFunctor J I ⋙ tensorLeft K
noncomputable def defDiagram (K : DerivedCategory (Sheaf J (ModuleCat.{u + 1} R))) :
    ℕᵒᵖ ⥤ DerivedCategory (Sheaf J (ModuleCat.{u + 1} R)) :=
  DerivedCategory.quotPowFunctor J I ⋙ tensorLeft K
@[reducible] noncomputable def reducibleDiagram
    (K : DerivedCategory (Sheaf J (ModuleCat.{u + 1} R))) :
    ℕᵒᵖ ⥤ DerivedCategory (Sheaf J (ModuleCat.{u + 1} R)) :=
  DerivedCategory.quotPowFunctor J I ⋙ tensorLeft K
noncomputable def namedAbbrev
    (K : DerivedCategory (Sheaf J (ModuleCat.{u + 1} R))) : Cone (abbrevDiagram J I K) := sorry
noncomputable def namedDef
    (K : DerivedCategory (Sheaf J (ModuleCat.{u + 1} R))) : Cone (defDiagram J I K) := sorry
noncomputable def namedReducible
    (K : DerivedCategory (Sheaf J (ModuleCat.{u + 1} R))) : Cone (reducibleDiagram J I K) := sorry
noncomputable def sharedUnnamed
    [MonoidalCategory (DerivedCategory (Sheaf J (ModuleCat.{u + 1} R)))]
    (K : DerivedCategory (Sheaf J (ModuleCat.{u + 1} R))) :
    Cone (DerivedCategory.quotPowFunctor J I ⋙ tensorLeft K) := sorry
noncomputable def namedExplicit
    [MonoidalCategory (DerivedCategory (Sheaf J (ModuleCat.{u + 1} R)))]
    (K : DerivedCategory (Sheaf J (ModuleCat.{u + 1} R))) :
    Cone (DerivedCategory.derivedCompletionDiagram J I K) := sorry

private partial def auditTelescope (n : Name) (e : Expr) (i : Nat := 0) : CommandElabM Unit := do
  match e with
  | .forallE binder domain body info =>
    logInfo m!"HIST_BINDER decl={n} index={i} name={binder} info={repr info}\nDOMAIN={repr domain}"
    auditTelescope n body (i + 1)
  | _ => logInfo m!"HIST_TELESCOPE_END decl={n} count={i}\nRESULT={repr e}"

private def auditOne (n : Name) : CommandElabM Unit := do
  let env ← getEnv
  let some info := env.find? n | throwError m!"missing {n}"
  let hint := match info with
    | .defnInfo d => match d.hints with
      | .abbrev => "abbrev"
      | .regular h => s!"regular:{h}"
      | .opaque => "opaque"
    | _ => "unavailable"
  logInfo m!"HIST_DECL name={n} hint={hint} metaReducibility={repr (getReducibilityStatusCore env n)} levels={info.levelParams} typeHash={hash info.type} valueHash={hash (info.value! true)}\nTYPE={repr info.type}\nVALUE={repr (info.value! true)}"
  auditTelescope n info.type

set_option maxHeartbeats 800000 in
run_cmd do
  for n in [``abbrevDiagram, ``defDiagram, ``reducibleDiagram,
      ``namedAbbrev, ``namedDef, ``namedReducible,
      ``sharedUnnamed, ``namedExplicit] do
    auditOne n
end HistoricalR2
