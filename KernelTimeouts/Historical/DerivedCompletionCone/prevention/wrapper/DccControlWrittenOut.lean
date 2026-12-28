import WeilConjectures.CategoryTheory.DerivedCategory.Complete.Defs

open CategoryTheory Limits MonoidalCategory Opposite

universe w v' u' u

namespace HistoricalR2

variable {C : Type (u + 1)} [Category.{u} C] [EssentiallySmall.{u + 1} C]
  (J : GrothendieckTopology C) {R : Type (u + 1)} [CommRing R] (I : Ideal R)

noncomputable def diagram (K : DerivedCategory (Sheaf J (ModuleCat.{u + 1} R))) :
    ℕᵒᵖ ⥤ DerivedCategory (Sheaf J (ModuleCat.{u + 1} R)) :=
  DerivedCategory.quotPowFunctor J I ⋙ tensorLeft K

set_option debug.skipKernelTC true in
noncomputable def wrappedCone
    (K : DerivedCategory (Sheaf J (ModuleCat.{u + 1} R))) :
    Cone (diagram J I K) :=
  ((tensorLeft K).mapCone (DerivedCategory.quotPowCone J I)).extend (ρ_ K).inv

set_option debug.skipKernelTC true in
noncomputable def backToInline
    (K : DerivedCategory (Sheaf J (ModuleCat.{u + 1} R))) :
    Cone (DerivedCategory.quotPowFunctor J I ⋙ tensorLeft K) :=
  wrappedCone J I K

end HistoricalR2

open Lean Meta

def auxNames (e : Expr) : List Name :=
  (e.getUsedConstants.filter fun n => (n.toString.splitOn "_proof_").length > 1).toList

run_meta do
  let env ← getEnv
  let some (ConstantInfo.defnInfo d) := env.find? `HistoricalR2.backToInline | throwError "no decl"
  let out (t : String) : MetaM Unit := do
    let h ← IO.FS.Handle.mk ((← IO.getEnv "KQ_LOG").getD "/dev/null") .append; h.putStrLn t
  out s!"AUX value {auxNames d.value}"
  out s!"AUX type {auxNames d.type}"
  match env.find? `HistoricalR2.diagram with
  | some (.defnInfo g) => out s!"AUX diagram {auxNames g.value} hint {match g.hints with | .abbrev => "abbrev" | .regular n => s!"regular {n}" | .opaque => "opaque"}"
  | _ => out "no diagram"
  if (← IO.getEnv "KQ_STEPS").isSome then
    let .ok ty := Lean.Kernel.check env {} d.value | throwError "check"
    match Lean.Kernel.isDefEq env {} ty d.type with
    | .ok b => out s!"RESULT {b}"
    | .error _ => out "RESULT error"
