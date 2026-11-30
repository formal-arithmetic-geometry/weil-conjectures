import WeilConjectures.SixFunctors.Etale.Derived.Tensor

open Lean Elab Command

private def head (e : Expr) : String :=
  match e.getAppFn with
  | .const n ls => s!"{n}/{e.getAppNumArgs}/{ls}"
  | .proj n i _ => s!"proj:{n}.{i}/{e.getAppNumArgs}"
  | x => s!"{x.ctorName}/{e.getAppNumArgs}"

private partial def peel (e : Expr) (i : Nat := 0) : Array String × Expr :=
  match e with
  | .forallE n d b _ | .lam n d b _ =>
    let (rest, body) := peel b (i+1)
    (#[s!"[BINDER] {i} {n} {head d}"] ++ rest, body)
  | _ => (#[], e)

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  for (label, name) in #[
      ("proof9", `AlgebraicGeometry.Etale.derivedTensor._proof_9),
      ("class", `DerivedCategory.hasDerivedMonoidalCategory),
      ("proof3", `AlgebraicGeometry.Etale.derivedTensor._proof_3),
      ("proof7", `AlgebraicGeometry.Etale.derivedTensor._proof_7),
      ("proof8", `AlgebraicGeometry.Etale.derivedTensor._proof_8)] do
    let some info := env.find? name | throwError "missing {name}"
    let v := info.value! true
    let (tb, t) := peel info.type
    let (vb, b) := peel v
    let .ok inferred := Kernel.check env default v
      | throwError "Kernel.check failed for {name}"
    let .ok same := Kernel.isDefEq env default inferred info.type
      | throwError "Kernel.isDefEq failed for {name}"
    IO.FS.writeFile s!"{label}-type.raw" (repr info.type).pretty
    IO.FS.writeFile s!"{label}-value.raw" (repr v).pretty
    logInfo m!"[CHECK] {label} inferredStructural={inferred == info.type} defeq={same}"
    logInfo m!"[DECL] {label} {name} typeBinders={tb.size} valueBinders={vb.size} typeBody={head t} valueBody={head b} typeSize={info.type.sizeWithoutSharing} valueSize={v.sizeWithoutSharing}"
    for line in tb do logInfo m!"[{label}-TYPE] {line}"
    for line in vb do logInfo m!"[{label}-VALUE] {line}"
    logInfo m!"[OCC] {label} typeField={(repr info.type).pretty.splitOn "curriedTensor_hasLeftDerivedFunctor₂" |>.length} valueField={(repr v).pretty.splitOn "curriedTensor_hasLeftDerivedFunctor₂" |>.length}"
