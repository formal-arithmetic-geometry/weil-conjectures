import Direct

open Lean Elab Command Meta

private def describe (e : Expr) : String :=
  match e.getAppFn with
  | .const n ls => s!"{n}/{e.getAppNumArgs}/{ls}"
  | x => s!"{x.ctorName}/{e.getAppNumArgs}"

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let some info := env.find? `Round17.directTensorControl
    | throwError "missing direct consumer"
  let .ok inferred := Kernel.check env default (info.value! true)
    | throwError "Kernel.check failed"
  let rec bind (stored checked : Expr) (n : Nat) : MetaM Unit := do
    match n with
    | 0 =>
      let sa := stored.getAppArgs
      let ca := checked.getAppArgs
      let st := (sa[11]!).getAppArgs[5]!
      let ct := (ca[11]!).getAppArgs[5]!
      let sk := st.getAppArgs[2]!
      let ck := ct.getAppArgs[2]!
      logInfo m!"[K1] stored={describe sk} checked={describe ck} structural={sk == ck}"
      let start ← IO.monoMsNow
      let eq ← isDefEq sk ck
      let stop ← IO.monoMsNow
      logInfo m!"[K1-DEFEQ] result={eq} ms={stop-start}"
      let .ok kernelEq := Kernel.isDefEq env (← getLCtx) sk ck
        | throwError "isolated K1 Kernel.isDefEq failed"
      logInfo m!"[K1-KERNEL-DEFEQ] result={kernelEq}"
      let startSupport ← IO.monoMsNow
      let supportEq ← isDefEq (sk.getAppArgs[3]!) (ck.getAppArgs[3]!)
      let stopSupport ← IO.monoMsNow
      logInfo m!"[SUPPORT-DEFEQ] result={supportEq} ms={stopSupport-startSupport}"
      let .ok kernelSupportEq := Kernel.isDefEq env (← getLCtx)
        (sk.getAppArgs[3]!) (ck.getAppArgs[3]!)
        | throwError "isolated support Kernel.isDefEq failed"
      logInfo m!"[SUPPORT-KERNEL-DEFEQ] result={kernelSupportEq}"
    | n+1 =>
      match stored, checked with
      | .forallE name domain body _, .forallE _ _ body' _ =>
        withLocalDeclD name domain fun v => bind (body.instantiate1 v) (body'.instantiate1 v) n
      | _, _ => throwError "binder mismatch"
  liftTermElabM <| bind info.type inferred 10
