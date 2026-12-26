import WeilConjectures.CategoryTheory.DerivedCategory.Complete.Defs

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

open Lean Meta Elab Command

/-- Replace the auxiliary theorems that proof abstraction created by their proofs. -/
def unabstract (env : Environment) (all : Bool) (e : Expr) : Expr :=
  e.replace fun s =>
    match s.getAppFn with
    | .const n ls =>
      if s.isApp || s.isConst then
        if (`HistoricalR2.realInlineCone).isPrefixOf n || (all && n.isInternalDetail && (n.toString.splitOn "_proof_").length > 1) then
          match env.find? n with
          | some (.thmInfo t) => some ((t.value.instantiateLevelParams t.levelParams ls).beta (s.getAppArgs.map id))
          | _ => none
        else none
      else none
    | _ => none

def auxNames (e : Expr) : List Name :=
  (e.getUsedConstants.filter fun n => (n.toString.splitOn "_proof_").length > 1).toList

run_meta do
  let env ← getEnv
  let some (ConstantInfo.defnInfo d) := env.find? `HistoricalR2.realInlineCone | throwError "no decl"
  let variant := (← IO.getEnv "DV").getD "stock"
  logInfo m!"aux in value {auxNames d.value}; in type {auxNames d.type}"
  let raw := unabstract env false d.value
  let (type, value) ← match variant with
    | "stock" => pure (d.type, d.value)
    | "both" => pure (← withDeclNameForAuxNaming `HistoricalR2.realInlineCone (Meta.abstractNestedProofs d.type), d.value)
    | "none" => pure (d.type, raw)
    | "noneall" => pure (d.type, unabstract env true (unabstract env true raw))
    | "typeonly" => pure (← withDeclNameForAuxNaming `HistoricalR2.realInlineCone (Meta.abstractNestedProofs d.type), raw)
    | _ => throwError "variant"
  logInfo m!"after: value {auxNames value}; type {auxNames type}"
  let env ← getEnv
  let t0 ← IO.getNumHeartbeats
  let m0 ← IO.monoNanosNow
  let r := env.toKernelEnv.addDeclCore 0 100000 (Declaration.defnDecl { d with name := `Fresh.copy, type, value }) none
  let ok := match r with | .ok _ => "ok" | .error _ => "FAIL"
  let m1 ← IO.monoNanosNow
  let t1 ← IO.getNumHeartbeats
  logInfo m!"ROW {variant} {ok} HB={t1 - t0} ms={(m1 - m0) / 1000000}"
