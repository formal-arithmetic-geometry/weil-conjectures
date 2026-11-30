import Direct

open Lean Elab Command Meta

private def head (e : Expr) : String :=
  match e.getAppFn with
  | .const n ls => s!"{n}/{e.getAppNumArgs}/{ls}"
  | .bvar i => s!"bvar:{i}/{e.getAppNumArgs}"
  | .fvar _ => s!"fvar/{e.getAppNumArgs}"
  | x => s!"{x.ctorName}/{e.getAppNumArgs}"

private partial def walk (e : Expr) (path : String) (f : String → Expr → MetaM Unit) : MetaM Unit := do
  f path e
  match e with
  | .app fn arg => walk fn (path ++ "/fn") f; walk arg (path ++ "/arg") f
  | .lam _ d b _ | .forallE _ d b _ => walk d (path ++ "/domain") f; walk b (path ++ "/body") f
  | .letE _ t v b _ => walk t (path ++ "/type") f; walk v (path ++ "/value") f; walk b (path ++ "/body") f
  | .proj _ _ x | .mdata _ x => walk x (path ++ "/sub") f
  | _ => pure ()

private def report (label : String) (e : Expr) : MetaM Unit := do
  logInfo m!"[ROOT] {label} head={head e} hash={e.hash} size={e.sizeWithoutSharing}"
  walk e "root" fun path x => do
    if x.getAppFn.isConstOf `CategoryTheory.MonoidalCategory.curriedTensor && x.getAppNumArgs == 3 then
      let a := x.getAppArgs
      let k := a[2]!
      logInfo m!"[TENSOR] {label} {path} cat={head a[0]!} k={head k} k_hash={k.hash} k_arg3={head (k.getAppArgs[3]? |>.getD (.bvar 0))}"
    if x.getAppFn.isConstOf `CategoryTheory.Functor.comp && x.getAppNumArgs == 8 then
      let a := x.getAppArgs
      logInfo m!"[COMP] {label} {path} hash={x.hash} arg6={head a[6]!} arg7={head a[7]!}"
    if x.getAppFn.isConstOf `CategoryTheory.Functor.uncurry && x.getAppNumArgs == 6 then
      let a := x.getAppArgs
      logInfo m!"[UNCURRY-BOUNDARY] {label} {path} hash={x.hash} arg5={head a[5]!}"
    if x.getAppFn.isConstOf `CategoryTheory.Functor.HasDerivedMonoidalCategory.curriedTensor_hasLeftDerivedFunctor₂ && x.getAppNumArgs == 10 then
      let a := x.getAppArgs
      logInfo m!"[FIELD] {label} {path} arg4={head a[4]!} self9={head a[9]!}"

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let some info := env.find? `Round17.directTensorControl | throwError "missing direct"
  let .ok inferred := Kernel.check env default (info.value! true) | throwError "check failed"
  let rec bind (stored checked : Expr) (n : Nat) : MetaM Unit := do
    match n with
    | 0 =>
      let sa := stored.getAppArgs
      let ca := checked.getAppArgs
      logInfo m!"[ALIGNED] stored={head stored} checked={head checked} args={sa.size}/{ca.size}"
      for (label, x) in #[("stored-arg11", sa[11]!), ("checked-arg11", ca[11]!),
                          ("stored-mu", sa[14]!), ("checked-mu", ca[14]!)] do
        report label x
        let w ← whnf x
        report (label ++ "-whnf") w
    | n+1 =>
      match stored, checked with
      | .forallE name domain body _, .forallE _ _ body' _ =>
        withLocalDeclD name domain fun v => bind (body.instantiate1 v) (body'.instantiate1 v) n
      | _, _ => throwError "binder mismatch"
  liftTermElabM <| bind info.type inferred 10
