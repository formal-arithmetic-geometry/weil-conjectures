import Direct
import WeilConjectures.SixFunctors.Etale.Derived.Tensor

open Lean Elab Command Meta
open CategoryTheory Limits MonoidalCategory

namespace AlgebraicGeometry
open Scheme
universe u' u

set_option debug.skipKernelTC true in
lemma stm34_reference
    (A : Type u') [Category.{u + 1, u'} A] [Abelian A]
    [IsGrothendieckAbelian.{u + 1, u + 1, u'} A] [MonoidalCategory A]
    [MonoidalPreadditive A] [SymmetricCategory A] (X : Scheme.{u})
    [MonoidalClosed A] [Abelian.HasFunctorialFlatResolution A]
    (K L : DerivedCategory (Sheaf X.smallEtaleTopology A)) :
    @tensorObj (DerivedCategory (Sheaf X.smallEtaleTopology A)) _ inferInstance K L =
    @tensorObj (DerivedMonoidal DerivedCategory.Qh
      (HomotopyCategory.quasiIso (Sheaf X.smallEtaleTopology A) (ComplexShape.up ℤ)))
      _ inferInstance K L := by
  rfl

private def head (e : Expr) : String :=
  match e.getAppFn with
  | .const n ls => s!"{n}/{e.getAppNumArgs}/{ls}"
  | x => s!"{x.ctorName}/{e.getAppNumArgs}"

private def save (name : String) (e : Expr) : MetaM Unit := do
  IO.FS.writeFile s!"data/{name}.raw" (repr e).pretty
  logInfo m!"[SAVE] {name} {head e}"

private def applyBody (env : Environment) (e : Expr) : MetaM Expr := do
  let .const name levels := e.getAppFn | throwError "not a constant application"
  let some info := env.find? name | throwError "missing {name}"
  let mut body := (info.value! true).instantiateLevelParams info.levelParams levels
  for arg in e.getAppArgs do
    match body with
    | .lam _ _ next _ => body := next.instantiate1 arg
    | _ => throwError "too many arguments for {name}"
  return body

private def fromOriginal (env : Environment) (value : Expr) : MetaM Expr := do
  let adapterBody ← applyBody env value
  let bridge := adapterBody.getAppArgs[1]!
  save "C-specialized-bridge-app" bridge
  let bridgeProof ← applyBody env bridge
  let dprime ← applyBody env bridgeProof
  let helper ← applyBody env dprime
  let bifunctorProof ← applyBody env helper
  let field := bifunctorProof.getAppArgs[9]!
  save "C-specialized-field-app" field
  let prop ← inferType field
  save "C-specialized-field-type" prop
  let source := prop.getAppArgs[6]!
  save "C-specialized-source" source
  save "C-specialized-tensor" source.getAppArgs[6]!
  save "C-specialized-K" source.getAppArgs[6]!.getAppArgs[2]!
  logInfo m!"[DIRECT] field={head field} arg4={head field.getAppArgs[4]!} source={head source} K={head source.getAppArgs[6]!.getAppArgs[2]!}"
  return source

private def stmSources (env : Environment) (checked expected : Expr) (direct : Expr) : MetaM Unit := do
  let leftProvider := checked.getAppArgs[2]!.getAppArgs[2]!
  let rightProvider := expected.getAppArgs[2]!.getAppArgs[2]!
  let leftParent ← whnf leftProvider
  let rightParent ← whnf rightProvider
  let leftField ← whnf leftParent.getAppArgs[2]!
  let rightField ← whnf rightParent.getAppArgs[2]!
  let rec openFields (left right : Expr) (n : Nat) : MetaM Unit := do
    match n with
    | 0 =>
      let proofLeft := (left.getAppArgs[4]!.getAppArgs[4]!).getAppArgs[9]!
      let proofRight := (right.getAppArgs[4]!.getAppArgs[4]!).getAppArgs[9]!
      let leftSource := (← inferType proofLeft).getAppArgs[6]!
      let rightSource := (← inferType proofRight).getAppArgs[6]!
      save "C-aligned-stm-left" leftSource
      save "C-aligned-stm-right" rightSource
      logInfo m!"[MATCH] left_structural={direct == leftSource} right_structural={direct == rightSource}"
      let leftDefEq := Kernel.isDefEq env (← getLCtx) direct leftSource
      let rightDefEq := Kernel.isDefEq env (← getLCtx) direct rightSource
      let leftResult := match leftDefEq with
        | .ok result => toString result
        | .error _ => "error"
      let rightResult := match rightDefEq with
        | .ok result => toString result
        | .error _ => "error"
      logInfo m!"[MATCH] left_kernel={leftResult} right_kernel={rightResult}"
      logInfo m!"[STM] leftK={head leftSource.getAppArgs[6]!.getAppArgs[2]!} rightK={head rightSource.getAppArgs[6]!.getAppArgs[2]!}"
    | n + 1 =>
      match left, right with
      | .lam name domain body _, .lam _ _ other _ =>
        withLocalDeclD name domain fun x =>
          openFields (body.instantiate1 x) (other.instantiate1 x) n
      | _, _ => throwError "expected field lambdas"
  openFields leftField rightField 2

private def openStm (env : Environment) (checked expected : Expr) (direct : Expr)
    (n : Nat) : MetaM Unit := do
  match n with
  | 0 => stmSources env checked expected direct
  | n + 1 =>
    match checked, expected with
    | .forallE name domain body _, .forallE _ _ other _ =>
      withLocalDeclD name domain fun x =>
        openStm env (body.instantiate1 x) (other.instantiate1 x) direct n
    | _, _ => throwError "expected STM binders"

private def openCommon (env : Environment) (directType directValue stmChecked stmExpected : Expr)
    (n : Nat) : MetaM Unit := do
  match n with
  | 0 =>
    let direct ← fromOriginal env directValue
    openStm env stmChecked stmExpected direct 2
  | n + 1 =>
    match directType, directValue, stmChecked, stmExpected with
    | .forallE name domain nextType _, .lam _ _ nextValue _,
      .forallE _ _ nextChecked _, .forallE _ _ nextExpected _ =>
      withLocalDeclD name domain fun x =>
        openCommon env (nextType.instantiate1 x) (nextValue.instantiate1 x)
          (nextChecked.instantiate1 x) (nextExpected.instantiate1 x) n
    | _, _, _, _ => throwError "expected common binder pair"

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let some direct := env.find? `Round17.directTensorControl | throwError "missing direct"
  let some stm := env.find? ``stm34_reference | throwError "missing STM"
  let .ok checked := Kernel.check env default (stm.value! true)
    | throwError "STM Kernel.check failed"
  liftTermElabM <| openCommon env direct.type (direct.value! true) checked stm.type 10

end AlgebraicGeometry
