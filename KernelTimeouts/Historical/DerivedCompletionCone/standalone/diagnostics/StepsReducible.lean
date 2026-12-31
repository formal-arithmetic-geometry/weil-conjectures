import DccStandaloneNoSorry

open CategoryTheory Limits MonoidalCategory Opposite

universe w v' u' u

universe v₁ u₁
@[reducible] def tl {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] (X : D) : D ⥤ D := (curriedTensor D).obj X
run_meta Lean.logInfo m!"hint {match (← Lean.getConstInfo `tl) with | .defnInfo d => (match d.hints with | .abbrev => "abbrev" | .regular _ => "regular" | .opaque => "opaque") | _ => "?"}; tensorLeft {match (← Lean.getConstInfo ``tensorLeft) with | .defnInfo d => (match d.hints with | .abbrev => "abbrev" | .regular _ => "regular" | .opaque => "opaque") | _ => "?"}"

namespace HistoricalR2

variable {C : Type (u + 1)} [Category.{u} C] [EssentiallySmall.{u + 1} C]
  (J : GrothendieckTopology C) {R : Type (u + 1)} [CommRing R] (I : Ideal R)

set_option debug.skipKernelTC true in
noncomputable def realInlineCone
    (K : DerivedCategory (Sheaf J (ModuleCat.{u + 1} R))) :
    Cone (DerivedCategory.quotPowFunctor J I ⋙ tl K) :=
  ((tl K).mapCone (DerivedCategory.quotPowCone J I)).extend (ρ_ K).inv

end HistoricalR2


/- The final comparison alone, for the kernel trace. -/
run_meta do
  let env ← Lean.getEnv
  let some (Lean.ConstantInfo.defnInfo d) := env.find? `HistoricalR2.realInlineCone | throwError "no decl"
  let .ok ty := Lean.Kernel.check env {} d.value | throwError "check"
  let r := match Lean.Kernel.isDefEq env {} ty d.type with | .ok b => toString b | .error _ => "error"
  IO.println s!"final comparison: {r}"
