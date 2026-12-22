import Lean
import NaturalRich

open Lean Elab Command

private def probe (label : String) (lctx : LocalContext) (a b : Expr) : CommandElabM Unit := do
  let env ← getEnv
  let t0 ← liftIO IO.getNumHeartbeats
  let n0 ← liftIO IO.monoNanosNow
  let answer := match Kernel.isDefEq env lctx a b with
    | .ok true => "true"
    | .ok false => "false"
    | .error _ => "error"
  let n1 ← liftIO IO.monoNanosNow
  let t1 ← liftIO IO.getNumHeartbeats
  logInfo m!"{label}: structural={a == b} result={answer} HB={t1-t0} ns={n1-n0}"

run_cmd do
  let env ← getEnv
  let some (.defnInfo info) := env.find? ``ZeroDiagram.canonicalSection |
    logError "declaration missing"; return
  let .forallE _ _ rest _ := info.type | logError "Bool binder missing"; return
  let .forallE _ kTy _ _ := rest | logError "K binder missing"; return
  let pId : FVarId := ⟨Name.mkNum `_kernel_fresh 10⟩
  let pairTy := mkApp2 (mkConst ``Prod [1, 1]) kTy kTy
  let lctx := LocalContext.empty.mkLocalDecl pId `p pairTy
  let p := mkFVar pId
  let proofA := mkConst ``ZeroDiagram.canonicalSection._proof_1
  let proofB := mkApp2 (mkConst ``ZeroDiagram.instStableZeroOfPointwiseZero)
    (mkApp (mkConst ``ZeroDiagram.zerosOf) (mkConst ``ZeroDiagram.paEval))
    (mkConst ``ZeroDiagram.instPointwiseZeroZerosOfPaEval)
  let zm := fun proof => mkApp (mkConst ``ZeroDiagram.instZM)
    (mkApp (mkConst ``ZeroDiagram.instPABuild) proof)
  let ch := fun proof => mkApp (mkConst ``ZeroDiagram.CH) (zm proof)
  let fst := fun proof => mkApp3 (mkConst ``Prod.fst [1, 1]) (ch proof) (ch proof) p
  let snd := fun proof => mkApp3 (mkConst ``Prod.snd [1, 1]) (ch proof) (ch proof) p
  let x := fun proof c i => mkApp3 (mkConst ``ZeroDiagram.CH.X) (zm proof) c (mkNatLit i)
  let source := fun proof => x proof (fst proof) 0
  let target := fun proof => x proof (snd proof) 1
  let carrier := fun proof => mkApp2 (mkConst ``ZeroDiagram.Hom) (source proof) (target proof)
  let group := fun proof => mkApp3 (mkConst ``ZeroDiagram.RawPA.homGroup)
    (mkConst ``ZeroDiagram.paEval) (source proof) (target proof)
  let a := group proofA
  let b := group proofB
  let za := mkApp2 (mkConst ``ZeroDiagram.G.zero) (carrier proofA) a
  let zb := mkApp2 (mkConst ``ZeroDiagram.G.zero) (carrier proofB) b
  let .ok aa := Kernel.whnf env lctx a | logError "whnf A"; return
  let .ok bb := Kernel.whnf env lctx b | logError "whnf B"; return
  logInfo m!"captured group hashes {hash aa} {hash bb}"
  probe "throwaway C" lctx a b
  probe "C" lctx a b
  probe "Z" lctx za zb
  for (name, field) in #[
    ("zero_add", ``ZeroDiagram.G.zero_add),
    ("add_zero", ``ZeroDiagram.G.add_zero),
    ("add_assoc", ``ZeroDiagram.G.add_assoc),
    ("add_comm", ``ZeroDiagram.G.add_comm),
    ("neg_add", ``ZeroDiagram.G.neg_add),
    ("add_neg", ``ZeroDiagram.G.add_neg),
    ("neg_neg", ``ZeroDiagram.G.neg_neg),
    ("interchange", ``ZeroDiagram.G.interchange)] do
    probe name lctx (mkApp2 (mkConst field) (carrier proofA) a)
      (mkApp2 (mkConst field) (carrier proofB) b)
