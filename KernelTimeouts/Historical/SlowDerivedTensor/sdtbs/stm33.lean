import WeilConjectures.SixFunctors.Etale.Derived.Tensor

open Lean Elab Command Meta
open CategoryTheory Limits MonoidalCategory

namespace AlgebraicGeometry
open Scheme
universe u' u

set_option debug.skipKernelTC true in
lemma stm2_tensorObj_probe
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
  | f => s!"{f.ctorName}/{e.getAppNumArgs}"

private def capture (name : String) (e : Expr) : MetaM Unit := do
  IO.FS.writeFile s!"data/stm-{name}.raw" (repr e).pretty
  logInfo m!"[CAPTURE] stm-{name} head={head e} hash={e.hash}"

private def unfoldWrapper (env : Environment) (e : Expr) : MetaM Expr := do
  let .const name levels := e.getAppFn | throwError "wrapper head is not a constant"
  let some info := env.find? name | throwError "missing wrapper declaration"
  let mut body := (info.value! true).instantiateLevelParams info.levelParams levels
  for arg in e.getAppArgs do
    match body with
    | .lam _ _ next _ => body := next.instantiate1 arg
    | _ => throwError "wrapper application exceeds declaration binders"
  return body

private def timedCompare (env : Environment) (label : String) (a b : Expr) : MetaM Unit := do
  let start ← IO.monoMsNow
  let result := Kernel.isDefEq env (← getLCtx) a b
  let stop ← IO.monoMsNow
  let outcome := match result with
    | .ok value => toString value
    | .error _ => "error"
  logInfo m!"[COMPARE] {label} result={outcome} wall_ms={stop - start}"

private def extract (env : Environment) (a b : Expr) : MetaM Unit := do
  let leftProvider := (a.getAppArgs[2]!).getAppArgs[2]!
  let rightProvider := (b.getAppArgs[2]!).getAppArgs[2]!
  capture "provider-left" leftProvider
  capture "provider-right" rightProvider
  let leftParent ← whnf leftProvider
  let rightParent ← whnf rightProvider
  capture "provider-whnf-left" leftParent
  capture "provider-whnf-right" rightParent
  let leftField := leftParent.getAppArgs[2]!
  let rightField := rightParent.getAppArgs[2]!
  capture "field-left" leftField
  capture "field-right" rightField
  logInfo m!"[FIELD] left={head leftField} right={head rightField}"
  let leftField ← whnf leftField
  let rightField ← whnf rightField
  capture "field-whnf-left" leftField
  capture "field-whnf-right" rightField
  logInfo m!"[FIELD-WHNF] left={head leftField} right={head rightField}"
  let rec bindLams (a b : Expr) (n : Nat) : MetaM Unit := do
    match n with
    | 0 =>
      let bodyArgsA := a.getAppArgs
      let bodyArgsB := b.getAppArgs
      let bifA := (bodyArgsA[4]!).getAppArgs[4]!
      let bifB := (bodyArgsB[4]!).getAppArgs[4]!
      let proofA := bifA.getAppArgs[9]!
      let proofB := bifB.getAppArgs[9]!
      let propA ← inferType proofA
      let propB ← inferType proofB
      let sourceA := propA.getAppArgs[6]!
      let sourceB := propB.getAppArgs[6]!
      capture "proof-type-left" propA
      capture "proof-type-right" propB
      capture "source-left" sourceA
      capture "source-right" sourceB
      let srcArgsA := sourceA.getAppArgs
      let srcArgsB := sourceB.getAppArgs
      let curryA := srcArgsA[6]!
      let curryB := srcArgsB[6]!
      capture "tensor-left" curryA
      capture "tensor-right" curryB
      let instA := curryA.getAppArgs[2]!
      let instB := curryB.getAppArgs[2]!
      capture "k-left" instA
      capture "k-right" instB
      capture "transport-left" srcArgsA[7]!
      capture "transport-right" srcArgsB[7]!
      let qA := srcArgsA[7]!.getAppArgs[5]!
      let qB := srcArgsB[7]!.getAppArgs[5]!
      capture "q-left" qA
      capture "q-right" qB
      capture "q-type-left" (← inferType qA)
      capture "q-type-right" (← inferType qB)
      let qBetaA ← unfoldWrapper env qA
      let qBetaB ← unfoldWrapper env qB
      capture "q-beta-left" qBetaA
      capture "q-beta-right" qBetaB
      logInfo m!"[WRAPPER-BETA] left={head qBetaA} right={head qBetaB} structural={qBetaA == qBetaB}"
      timedCompare env "q-left-beta" qA qBetaA
      timedCompare env "q-right-beta" qB qBetaB
      capture "q-whnf-left" (← whnf qA)
      capture "q-whnf-right" (← whnf qB)
      logInfo m!"[EXTRACT] source=proof.type.arg6 left={head sourceA} right={head sourceB}"
      logInfo m!"[EXTRACT] source.comp.arg6 left={head curryA} right={head curryB}"
      logInfo m!"[INSTANCE] source.comp.arg6.curriedTensor.arg2 left={head instA}"
      logInfo m!"[INSTANCE] source.comp.arg6.curriedTensor.arg2 right={head instB}"
      logInfo m!"[TRANSPORT] source.comp.arg7 left={head srcArgsA[7]!} right={head srcArgsB[7]!}"
      logInfo m!"[EXPR] source-left={sourceA}"
      logInfo m!"[EXPR] source-right={sourceB}"
      timedCompare env "source-F" sourceA sourceB
      let whnfA ← whnf propA
      let whnfB ← whnf propB
      let uncurryA := whnfA.getAppArgs[4]!
      let uncurryB := whnfB.getAppArgs[4]!
      capture "uncurry-left" uncurryA
      capture "uncurry-right" uncurryB
      logInfo m!"[EXTRACT] uncurried=whnf(proof.type).arg4 left={head uncurryA} right={head uncurryB}"
      timedCompare env "uncurried-F" uncurryA uncurryB
    | n + 1 =>
      match a, b with
      | .lam name ty body _, .lam _ _ other _ =>
        withLocalDeclD name ty fun x => bindLams (body.instantiate1 x) (other.instantiate1 x) n
      | _, _ => throwError "expected two lambdas at depth {n}: {head a} / {head b}"
  bindLams leftField rightField 2

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let some info := env.find? ``stm2_tensorObj_probe | throwError "missing probe"
  let .ok inferred := Kernel.check env default (info.value! true)
    | throwError "Kernel.check failed"
  IO.FS.writeFile "data/stm-checked-type.raw" (repr inferred).pretty
  IO.FS.writeFile "data/stm-stored-type.raw" (repr info.type).pretty
  let rec bindForalls (a b : Expr) (n : Nat) : MetaM Unit := do
    match n with
    | 0 => extract env a b
    | n + 1 =>
      match a, b with
      | .forallE name ty body _, .forallE _ _ other _ =>
        withLocalDeclD name ty fun x =>
          bindForalls (body.instantiate1 x) (other.instantiate1 x) n
      | _, _ => throwError "expected two foralls"
  liftTermElabM <| bindForalls inferred info.type 12

end AlgebraicGeometry
