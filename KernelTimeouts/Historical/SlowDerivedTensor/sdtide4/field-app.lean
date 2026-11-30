import WeilConjectures.SixFunctors.Etale.Derived.Tensor

open Lean Elab Command Meta

private def head (e : Expr) : String :=
  match e.getAppFn with
  | .const n ls => s!"{n}/{e.getAppNumArgs}/{ls}"
  | .fvar _ => "fvar"
  | .bvar _ => "bvar"
  | x => s!"{x.ctorName}/{e.getAppNumArgs}"

private partial def walk (e : Expr) (path : String) : Array (String × Expr) := Id.run do
  let mut found := #[(path, e)]
  match e with
  | .app f a =>
    found := found ++ walk f (path ++ "/fn") ++ walk a (path ++ "/arg")
  | .lam _ d b _ | .forallE _ d b _ =>
    found := found ++ walk d (path ++ "/domain") ++ walk b (path ++ "/body")
  | .letE _ t v b _ =>
    found := found ++ walk t (path ++ "/type") ++ walk v (path ++ "/value") ++
      walk b (path ++ "/body")
  | .proj _ _ x | .mdata _ x => found := found ++ walk x (path ++ "/sub")
  | _ => pure ()
  return found

private def audit (label : String) (e : Expr) : CommandElabM Unit := do
  let mut field : Nat := 0
  let mut tensorK : Nat := 0
  let mut tensorD : Nat := 0
  let mut mu : Nat := 0
  for (path, x) in walk e "root" do
    let fn := x.getAppFn
    if fn.isConstOf `CategoryTheory.Functor.HasDerivedMonoidalCategory.curriedTensor_hasLeftDerivedFunctor₂
        && x.getAppNumArgs == 10 then
      let args := x.getAppArgs
      logInfo m!"[FIELD] {label} id={field} path={path} levels={head x} K={head args[4]!} K-expr={repr args[4]!} self={head args[9]!}"
      field := field + 1
    if fn.isConstOf `CategoryTheory.MonoidalCategory.curriedTensor && x.getAppNumArgs == 3 then
      let args := x.getAppArgs
      let category := head args[0]!
      if args[0]!.getAppFn.isConstOf `HomotopyCategory then
        logInfo m!"[TENSOR-K] {label} id={tensorK} path={path} levels={head x} K={head args[2]!} K-expr={repr args[2]!}"
        tensorK := tensorK + 1
      else if args[0]!.getAppFn.isConstOf `DerivedCategory then
        logInfo m!"[TENSOR-D] {label} id={tensorD} path={path} levels={head x} D={head args[2]!} D-expr={repr args[2]!}"
        tensorD := tensorD + 1
      else
        logInfo m!"[TENSOR-OTHER] {label} path={path} category={category}"
    if fn.isConstOf `CategoryTheory.Functor.LaxMonoidal.μNatTrans && x.getAppNumArgs == 8 then
      let args := x.getAppArgs
      logInfo m!"[MU] {label} id={mu} path={path} K={head args[2]!} D={head args[5]!} levels={head x}"
      mu := mu + 1
  logInfo m!"[TOTAL] {label} field={field} tensorK={tensorK} tensorD={tensorD} mu={mu}"

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let some consumer := env.find? `AlgebraicGeometry.Etale.isLeftDerivedFunctor₂_derivedTensor
    | throwError "missing consumer"
  let .ok inferred := Kernel.check env default (consumer.value! true)
    | throwError "kernel check failed"
  audit "A.expected" consumer.type
  audit "A.inferred" inferred
  audit "A.value" (consumer.value! true)
  for (label, name) in #[
      ("class-provider.value", `DerivedCategory.hasDerivedMonoidalCategory),
      ("generic-bridge.type", `DerivedCategory.instIsLeftDerivedFunctor₂HomotopyCategoryIntUpCurriedTensorμNatTransQhQuasiIso),
      ("target-bridge.value", `DerivedCategory.instMonoidalCategory),
      ("Dprime-provider.value", `CategoryTheory.DerivedMonoidal.instMonoidalCategory)] do
    if let some info := env.find? name then
      audit label (info.value! true)
