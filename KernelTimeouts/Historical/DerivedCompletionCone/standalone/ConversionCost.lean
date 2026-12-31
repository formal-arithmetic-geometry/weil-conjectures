import Lean

/-! `#conversion_cost decl`: what the final kernel comparison of a definition costs. Works with unmodified Lean.

The kernel infers the type of the value and compares it with the declared type. The command runs the two steps
separately, each in a fresh checker, and prints the heartbeats of each. It also lists the auxiliary theorems `_proof_i`
in the declared type and in the value. A theorem that occurs on one side only means that Lean abstracted a proof there
and left the original proof on the other side.

If the kernel check of the declaration does not finish, put `set_option debug.skipKernelTC true in` before the
declaration, so that it can be inspected. -/

open Lean Elab Command

/-- The auxiliary theorems made by proof abstraction in `e`. -/
def auxProofs (e : Expr) : List Name :=
  (e.getUsedConstants.filter fun n => (n.toString.splitOn "_proof_").length > 1).toList

elab "#conversion_cost " id:ident : command => do
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let env ← getEnv
  let some (.defnInfo d) := env.find? n | throwError "{n} is not a definition"
  let (t, v) := (auxProofs d.type, auxProofs d.value)
  let h0 ← IO.getNumHeartbeats
  let ty ← match Kernel.check env {} d.value with
    | .ok ty => pure ty
    | .error _ => throwError "the kernel rejects the value"
  let h1 ← IO.getNumHeartbeats
  let r : String := match Kernel.isDefEq env {} ty d.type with
    | .ok b => toString b
    | .error _ => "error or timeout"
  let h2 ← if r.isEmpty then pure 0 else IO.getNumHeartbeats
  logInfo m!"{n}\nabstracted proofs only in the type: {t.filter (!v.contains ·)}\n\
    abstracted proofs only in the value: {v.filter (!t.contains ·)}\n\
    checking the value: {h1 - h0}\nfinal comparison: {h2 - h1} (result: {r})"
