import WeilConjectures.CategoryTheory.DerivedCategory.Complete.Defs

open CategoryTheory Limits MonoidalCategory Opposite

universe w v' u' u

namespace HistoricalR2

variable {C : Type (u + 1)} [Category.{u} C] [EssentiallySmall.{u + 1} C]
  (J : GrothendieckTopology C) {R : Type (u + 1)} [CommRing R] (I : Ideal R)

noncomputable abbrev diagram (K : DerivedCategory (Sheaf J (ModuleCat.{u + 1} R))) :
    ℕᵒᵖ ⥤ DerivedCategory (Sheaf J (ModuleCat.{u + 1} R)) :=
  DerivedCategory.quotPowFunctor J I ⋙ tensorLeft K

set_option debug.skipKernelTC true in
noncomputable def wrappedCone
    (K : DerivedCategory (Sheaf J (ModuleCat.{u + 1} R))) :
    Cone (diagram J I K) :=
  ((tensorLeft K).mapCone (DerivedCategory.quotPowCone J I)).extend (ρ_ K).inv

end HistoricalR2

open Lean Meta

def auxNames (e : Expr) : List Name :=
  (e.getUsedConstants.filter fun n => (n.toString.splitOn "_proof_").length > 1).toList


run_meta do
  let env ← getEnv
  let out (t : String) : MetaM Unit := do
    let h ← IO.FS.Handle.mk ((← IO.getEnv "KQ_LOG").getD "/dev/null") .append; h.putStrLn t
  let some (ConstantInfo.defnInfo d) := env.find? `HistoricalR2.wrappedCone | throwError "no decl"
  let .ok ty := Lean.Kernel.check env {} d.value | throwError "check"
  for _ in [0:2] do
    match Lean.Kernel.isDefEq env {} ty d.type with
    | .ok b => out s!"RESULT {b}"
    | .error _ => out "RESULT error"
  let some (ConstantInfo.defnInfo g) := env.find? `HistoricalR2.diagram | throwError "no diagram"
  -- the body of the diagram against itself, with `K` replaced by `id K` on one side
  let (a, b) ← lambdaTelescope g.value fun xs b => do
    let k := xs[xs.size-1]!
    let kt ← inferType k
    let u ← getLevel kt
    return (← mkLambdaFVars xs b, ← mkLambdaFVars xs (b.replaceFVar k (mkApp2 (.const ``id [u]) kt k)))
  match Lean.Kernel.isDefEq env {} a a with | .ok b => out s!"SAME {b}" | .error _ => out "SAME error"
  match Lean.Kernel.isDefEq env {} a b with | .ok b => out s!"IDK {b}" | .error _ => out "IDK error"
