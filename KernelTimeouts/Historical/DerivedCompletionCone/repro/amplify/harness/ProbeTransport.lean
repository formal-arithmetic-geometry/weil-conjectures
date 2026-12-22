import Lean
import TransportFour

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
  let some (.defnInfo slow) := env.find? ``Minimal.slow | logError "slow missing"; return
  let .forallE _ kTy _ _ := slow.type | logError "K binder missing"; return
  let kId : FVarId := ⟨Name.mkNum `_kernel_fresh 7⟩
  let lId : FVarId := ⟨Name.mkNum `_kernel_fresh 8⟩
  let pairTy := mkApp2 (mkConst ``Prod [1, 1]) kTy kTy
  let lctx := (LocalContext.empty.mkLocalDecl kId `P pairTy).mkLocalDecl lId `Q pairTy
  let k := mkFVar kId
  let l := mkFVar lId
  let pA := mkConst ``Minimal.slow._proof_1
  let pB := mkApp (mkConst ``Minimal.instGood)
    (mkApp (mkConst ``Minimal.Envelope) (mkConst ``Nat))
  let zm := fun p => mkApp (mkConst ``Minimal.instZM)
    (mkApp (mkConst ``Minimal.instPABuild) p)
  let ch := fun p => mkApp (mkConst ``Minimal.CH) (zm p)
  let fst := fun p c => mkApp3 (mkConst ``Prod.fst [1, 1]) (ch p) (ch p) c
  let snd := fun p c => mkApp3 (mkConst ``Prod.snd [1, 1]) (ch p) (ch p) c
  let x := fun p c i => mkApp3 (mkConst ``Minimal.CH.X) (zm p) c (mkNatLit i)
  let source := fun p => x p (fst p k) 0
  let target := fun p => x p (snd p l) 1
  let group := fun p => mkApp3 (mkConst ``Minimal.PA.homGroup)
    (mkConst ``Minimal.paEval) (source p) (target p)
  let a := group pA
  let b := group pB
  let .ok aa := Kernel.whnf env lctx a | logError "whnf A"; return
  let .ok bb := Kernel.whnf env lctx b | logError "whnf B"; return
  -- G.zero has its carrier as an implicit argument.
  let za := mkApp2 (mkConst ``Minimal.G.zero) (mkApp2 (mkConst ``Minimal.Hom) (source pA) (target pA)) a
  let zb := mkApp2 (mkConst ``Minimal.G.zero) (mkApp2 (mkConst ``Minimal.Hom) (source pB) (target pB)) b
  probe "throwaway C" lctx a b
  probe "C" lctx a b
  probe "C exposed" lctx aa bb
  probe "Z" lctx za zb
  let fId : FVarId := ⟨`_amp_f⟩
  let gId : FVarId := ⟨`_amp_g⟩
  let carrierA := mkApp2 (mkConst ``Minimal.Hom) (source pA) (target pA)
  let carrierB := mkApp2 (mkConst ``Minimal.Hom) (source pB) (target pB)
  let addCtx := (lctx.mkLocalDecl fId `f carrierA).mkLocalDecl gId `g carrierA
  let plusA := mkApp4 (mkConst ``Minimal.G.add) carrierA a (mkFVar fId) (mkFVar gId)
  let plusB := mkApp4 (mkConst ``Minimal.G.add) carrierB b (mkFVar fId) (mkFVar gId)
  probe "one add pair" addCtx plusA plusB
  let wrap := fun t => mkApp (mkConst ``TransportFour.Wrap) t
  let tr := fun t g => mkApp2 (mkConst ``TransportFour.transport) t g
  let a1 := tr carrierA a
  let b1 := tr carrierB b
  let a2 := tr (wrap carrierA) a1
  let b2 := tr (wrap carrierB) b1
  probe "T1 C" lctx a1 b1
  probe "T1 Z" lctx
    (mkApp2 (mkConst ``Minimal.G.zero) (wrap carrierA) a1)
    (mkApp2 (mkConst ``Minimal.G.zero) (wrap carrierB) b1)
  probe "T2 C" lctx a2 b2
  probe "T2 Z" lctx
    (mkApp2 (mkConst ``Minimal.G.zero) (wrap (wrap carrierA)) a2)
    (mkApp2 (mkConst ``Minimal.G.zero) (wrap (wrap carrierB)) b2)
  for (nm, field) in #[
    ("zero_add", ``Minimal.G.zero_add),
    ("add_assoc", ``Minimal.G.add_assoc),
    ("add_comm", ``Minimal.G.add_comm),
    ("interchange", ``Minimal.G.interchange)] do
    let carrierA := mkApp2 (mkConst ``Minimal.Hom) (source pA) (target pA)
    let carrierB := mkApp2 (mkConst ``Minimal.Hom) (source pB) (target pB)
    probe nm lctx (mkApp2 (mkConst field) carrierA a)
      (mkApp2 (mkConst field) carrierB b)
