import Lean
import Compatible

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
  let some (.defnInfo info) := env.find? ``Minimal.slow | logError "slow missing"; return
  let .forallE _ chTy _ _ := info.type | logError "CH missing"; return
  let pairTy := mkApp2 (mkConst ``Prod [1, 1]) chTy chTy
  let pId : FVarId := ⟨`_square_p⟩
  let qId : FVarId := ⟨`_square_q⟩
  let uId : FVarId := ⟨`_square_u⟩
  let vId : FVarId := ⟨`_square_v⟩
  let p := mkFVar pId
  let q := mkFVar qId
  let proofA := mkConst ``Minimal.slow._proof_1
  let proofB := mkApp (mkConst ``Minimal.instGood)
    (mkApp (mkConst ``Minimal.Envelope) (mkConst ``Nat))
  let zm := fun proof => mkApp (mkConst ``Minimal.instZM)
    (mkApp (mkConst ``Minimal.instPABuild) proof)
  let ch := fun proof => mkApp (mkConst ``Minimal.CH) (zm proof)
  let fst := fun proof t => mkApp3 (mkConst ``Prod.fst [1, 1]) (ch proof) (ch proof) t
  let snd := fun proof t => mkApp3 (mkConst ``Prod.snd [1, 1]) (ch proof) (ch proof) t
  let x := fun proof c i => mkApp3 (mkConst ``Minimal.CH.X) (zm proof) c (mkNatLit i)
  let a₀ := fun proof => x proof (fst proof p) 0
  let a₁ := fun proof => x proof (fst proof p) 1
  let b₀ := fun proof => x proof (snd proof q) 0
  let b₁ := fun proof => x proof (snd proof q) 1
  let hom := fun a b => mkApp2 (mkConst ``Minimal.Hom) a b
  let lctx := ((LocalContext.empty.mkLocalDecl pId `p pairTy).mkLocalDecl qId `q pairTy)
    |>.mkLocalDecl uId `u (hom (a₀ proofA) (a₁ proofA))
    |>.mkLocalDecl vId `v (hom (b₀ proofA) (b₁ proofA))
  let group := fun proof => mkApp6 (mkConst ``Compatible.group)
    (a₀ proof) (a₁ proof) (b₀ proof) (b₁ proof) (mkFVar uId) (mkFVar vId)
  let carrier := fun proof => mkApp6 (mkConst ``Compatible.Pair)
    (a₀ proof) (a₁ proof) (b₀ proof) (b₁ proof) (mkFVar uId) (mkFVar vId)
  let left := group proofA
  let right := group proofB
  let .ok exposedA := Kernel.whnf env lctx left | logError "whnf left"; return
  let .ok exposedB := Kernel.whnf env lctx right | logError "whnf right"; return
  let .ok _ := Kernel.check env lctx left | logError "group ill-typed"; return
  probe "throwaway C" lctx left right
  probe "C" lctx left right
  probe "C exposed" lctx exposedA exposedB
  probe "Z" lctx
    (mkApp2 (mkConst ``Minimal.G.zero) (carrier proofA) left)
    (mkApp2 (mkConst ``Minimal.G.zero) (carrier proofB) right)
  let fId : FVarId := ⟨`_square_f⟩
  let gId : FVarId := ⟨`_square_g⟩
  let lctx' := (lctx.mkLocalDecl fId `f (carrier proofA)).mkLocalDecl gId `g (carrier proofA)
  probe "one add pair" lctx'
    (mkApp4 (mkConst ``Minimal.G.add) (carrier proofA) left (mkFVar fId) (mkFVar gId))
    (mkApp4 (mkConst ``Minimal.G.add) (carrier proofB) right (mkFVar fId) (mkFVar gId))
