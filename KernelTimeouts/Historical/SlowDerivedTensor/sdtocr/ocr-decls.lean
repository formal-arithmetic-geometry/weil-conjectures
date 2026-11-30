import WeilConjectures.SixFunctors.Etale.Derived.Tensor

open Lean Elab Command Meta

private def head (e : Expr) : String :=
  match e.getAppFn with
  | .const n ls => s!"{n}/{e.getAppNumArgs}/{ls}"
  | .proj n i _ => s!"proj:{n}.{i}/{e.getAppNumArgs}"
  | x => s!"{x.ctorName}/{e.getAppNumArgs}"

private partial def peel (e : Expr) (kind : String) (index : Nat := 0) : Array String × Expr :=
  match e with
  | .forallE n d b _ =>
    let (rest, body) := peel b kind (index+1)
    (#[s!"[{kind}-BINDER] {index} {n} {head d} size={d.sizeWithoutSharing}"] ++ rest, body)
  | .lam n d b _ =>
    let (rest, body) := peel b kind (index+1)
    (#[s!"[{kind}-BINDER] {index} {n} {head d} size={d.sizeWithoutSharing}"] ++ rest, body)
  | _ => (#[], e)

private def audit (env : Environment) (label : String) (name : Name) : CommandElabM Unit := do
  let some info := env.find? name | do
    logInfo m!"[MISSING] {name}"
    return
  let value := info.value! true
  let (tbs, t) := peel info.type label
  let (vbs, v) := peel value label
  logInfo m!"[DECL] {label} {name} typeBinders={tbs.size} valueBinders={vbs.size} typeBody={head t} valueBody={head v}"
  for line in tbs do logInfo line
  for line in vbs do logInfo line
  for (side, e) in #[("type", info.type), ("value", value),
      ("typeBody", t), ("valueBody", v)] do
    IO.FS.writeFile s!"../results/ocr-decl-{label}-{side}.raw" (repr e).pretty
  for (side, e) in #[("type", t), ("value", v)] do
    for i in [0:e.getAppNumArgs] do
      let a := e.getAppArgs[i]!
      logInfo m!"[SPINE] {label}.{side}.{i} {head a} size={a.sizeWithoutSharing}"

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  for (label, name) in #[("field", `CategoryTheory.Functor.HasDerivedMonoidalCategory.curriedTensor_hasLeftDerivedFunctor₂),
      ("adapter", `DerivedCategory.isLeftDerivedFunctor₂CurriedTensor),
      ("class-provider", `DerivedCategory.hasDerivedMonoidalCategory),
      ("generic-bridge", `DerivedCategory.instIsLeftDerivedFunctor₂HomotopyCategoryIntUpCurriedTensorμNatTransQhQuasiIso),
      ("target-provider", `DerivedCategory.monoidalCategoryOfMonoidalClosedBraidedCategory),
      ("target-bridge", `DerivedCategory.instMonoidalCategory_weilConjectures),
      ("target-bridge-aux", `DerivedCategory.instMonoidalCategory_weilConjectures._aux_1),
      ("Dprime-provider", `CategoryTheory.DerivedMonoidal.instMonoidalCategory),
      ("K-shortcut", `instMonoidalCategoryHomotopyCategoryIntUp_weilConjectures),
      ("K-canonical", `HomotopyCategory.MonoidalCategory.instMonoidalCategory),
      ("wrapper", `CategoryTheory.toDerivedMonoidal)] do
    audit env label name
