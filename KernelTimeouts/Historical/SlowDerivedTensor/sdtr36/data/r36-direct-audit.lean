import Direct

open Lean Elab Command Meta

private def head (e : Expr) : String :=
  match e.getAppFn with
  | .const n ls => s!"{n}/{e.getAppNumArgs}/{ls}"
  | .fvar _ => "fvar"
  | .bvar i => s!"bvar:{i}"
  | .proj n i _ => s!"proj:{n}.{i}/{e.getAppNumArgs}"
  | x => s!"{x.ctorName}/{e.getAppNumArgs}"

private partial def walk (e : Expr) (path : String) : Array (String × Expr) := Id.run do
  let mut out := #[(path, e)]
  match e with
  | .app f a =>
    out := out ++ walk f (path ++ "/fn") ++ walk a (path ++ "/arg")
  | .lam _ d b _ | .forallE _ d b _ =>
    out := out ++ walk d (path ++ "/domain") ++ walk b (path ++ "/body")
  | .letE _ t v b _ =>
    out := out ++ walk t (path ++ "/type") ++ walk v (path ++ "/value") ++
      walk b (path ++ "/body")
  | .proj _ _ x | .mdata _ x => out := out ++ walk x (path ++ "/sub")
  | _ => pure ()
  return out

private def isConstApp (e : Expr) (n : Name) (arity : Nat) : Bool :=
  e.getAppFn.isConstOf n && e.getAppNumArgs == arity

private def writeRaw (name : String) (e : Expr) : CommandElabM Unit :=
  IO.FS.writeFile ("r36-" ++ name ++ ".raw") (repr e).pretty

private def audit (label : String) (e : Expr) : CommandElabM Unit := do
  let mut nUncurry : Nat := 0
  let mut nComp : Nat := 0
  let mut nTensorK : Nat := 0
  let mut nTensorD : Nat := 0
  let mut nField : Nat := 0
  let mut nMapProof : Nat := 0
  for (path, x) in walk e "root" do
    if isConstApp x `CategoryTheory.Functor.uncurry 6 then
      logInfo m!"[UNCURRY] {label} id={nUncurry} path={path} head={head x} expr={repr x}"
      nUncurry := nUncurry + 1
    if isConstApp x `CategoryTheory.Functor.comp 8 then
      logInfo m!"[COMP] {label} id={nComp} path={path} head={head x} expr={repr x}"
      nComp := nComp + 1
    if isConstApp x `CategoryTheory.MonoidalCategory.curriedTensor 3 then
      let args := x.getAppArgs
      if args[0]!.getAppFn.isConstOf `HomotopyCategory then
        logInfo m!"[TENSOR-K] {label} id={nTensorK} path={path} head={head x} K={head args[2]!} K-expr={repr args[2]!}"
        nTensorK := nTensorK + 1
      else if args[0]!.getAppFn.isConstOf `DerivedCategory then
        logInfo m!"[TENSOR-D] {label} id={nTensorD} path={path} head={head x} D={head args[2]!} D-expr={repr args[2]!}"
        nTensorD := nTensorD + 1
    if x.getAppFn.isConstOf `CategoryTheory.Functor.uncurry._proof_2 ||
        x.getAppFn.isConstOf `CategoryTheory.Functor.uncurry._proof_3 ||
        x.getAppFn.isConstOf `CategoryTheory.Functor.uncurry._proof_4 then
      logInfo m!"[UNCURRY-PROOF] {label} id={nMapProof} path={path} head={head x} expr={repr x}"
      nMapProof := nMapProof + 1
    if x.getAppFn.isConstOf `Functor.mk then
      logInfo m!"[FUNCTOR-MK] {label} id={nField} path={path} head={head x} expr={repr x}"
      nField := nField + 1
  logInfo m!"[TOTAL] {label} uncurry={nUncurry} comp={nComp} tensorK={nTensorK} tensorD={nTensorD} functorMk={nField} uncurryProof={nMapProof}"
  writeRaw label e

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let some info := env.find? `Round17.directTensorControl
    | throwError "missing direct consumer"
  let value := info.value! true
  let .ok inferred := Kernel.check env default value
    | throwError "Kernel.check failed"
  let unfoldedType ← liftTermElabM do whnf info.type
  let unfoldedInferred ← liftTermElabM do whnf inferred
  logInfo m!"[ROOT] stored={head info.type} inferred={head inferred} value={head value}"
  logInfo m!"[WHNF] stored={head unfoldedType} inferred={head unfoldedInferred}"
  audit "stored" info.type
  audit "inferred" inferred
  audit "value" value
  audit "stored-whnf" unfoldedType
  audit "inferred-whnf" unfoldedInferred
