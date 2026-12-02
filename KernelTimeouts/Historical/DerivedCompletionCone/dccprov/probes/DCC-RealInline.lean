import WeilConjectures.CategoryTheory.DerivedCategory.Complete.Defs

open Lean Elab Command Meta
open CategoryTheory Limits MonoidalCategory Opposite

universe w v' u' u

namespace HistoricalR2

variable {C : Type (u + 1)} [Category.{u} C] [EssentiallySmall.{u + 1} C]
  (J : GrothendieckTopology C) {R : Type (u + 1)} [CommRing R] (I : Ideal R)

set_option debug.skipKernelTC true in
noncomputable def realInlineCone
    (K : DerivedCategory (Sheaf J (ModuleCat.{u + 1} R))) :
    Cone (DerivedCategory.quotPowFunctor J I ⋙ tensorLeft K) :=
  ((tensorLeft K).mapCone (DerivedCategory.quotPowCone J I)).extend (ρ_ K).inv

private def headName (e : Expr) : String :=
  match e.getAppFn with
  | .const n _ => toString n
  | .proj n i _ => s!"{n}.{i}"
  | x => toString x.ctorName

private def expandedProofMatches (env : Environment) (left right : Expr) : MetaM Bool := do
  let .const n levels := left.getAppFn | return false
  let some aux := env.find? n | return false
  let body := aux.instantiateValueLevelParams! levels true
  let expanded ← Core.betaReduce (mkAppN body left.getAppArgs)
  return expanded.equal right

private partial def firstProof (env : Environment) (a b : Expr)
    (path : String) : MetaM Bool := do
  if a.equal b then return false
  if (← isProof a) && (← isProof b) then
    let lctx ← getLCtx
    let .ok ta := Kernel.check env lctx a | return false
    let .ok tb := Kernel.check env lctx b | return false
    logInfo m!"PAIR path={path}\nLEFT={repr a}\nRIGHT={repr b}\nTYPE_LEFT={repr ta}\nTYPE_RIGHT={repr tb}\nTYPE_STRUCT_EQ={ta.equal tb}"
    logInfo m!"PAIR_EXPANDED_BODY_MATCH={← expandedProofMatches env a b}"
    return true
  match a, b with
  | .forallE n d body _, .forallE _ d' body' _ =>
    if (← firstProof env d d' s!"{path}/domain") then return true
    withLocalDeclD n d fun x =>
      firstProof env (body.instantiate1 x) (body'.instantiate1 x) s!"{path}/body"
  | .app f x, .app g y =>
    if (← firstProof env f g s!"{path}/fn") then return true
    firstProof env x y s!"{path}/arg"
  | _, _ => return false

private partial def firstMonoidalPair (a b : Expr) (path : String) : MetaM Bool := do
  let target := `DerivedCategory.monoidalCategoryOfMonoidalClosedBraidedCategory
  if a.getAppFn.isConstOf target && b.getAppFn.isConstOf target &&
      a.getAppArgs.size >= 10 && b.getAppArgs.size >= 10 then
    let aa := a.getAppArgs
    let bb := b.getAppArgs
    logInfo m!"MC_PAIR path={path} leftArity={aa.size} rightArity={bb.size}\nLEFT_LEVELS={repr a.getAppFn}\nRIGHT_LEVELS={repr b.getAppFn}"
    let env ← getEnv
    let lctx ← getLCtx
    match Kernel.check env lctx a, Kernel.check env lctx b with
    | .ok ta, .ok tb =>
      logInfo m!"MC_TYPE equal={ta.equal tb}\nLEFT={repr ta}\nRIGHT={repr tb}"
    | _, _ => logInfo m!"MC_TYPE unavailable"
    for i in [:min aa.size bb.size] do
      let x := aa[i]!
      let y := bb[i]!
      logInfo m!"MC_ARG index={i} equal={x.equal y} leftHead={headName x} rightHead={headName y}"
      if i == 9 then
        logInfo m!"MC_ARG_EXPR index={i}\nLEFT={repr x}\nRIGHT={repr y}"
        logInfo m!"MC_ARG_EXPANDED_BODY_MATCH index={i} result={← expandedProofMatches env x y}"
        match Kernel.check env lctx x, Kernel.check env lctx y with
        | .ok tx, .ok ty =>
          logInfo m!"MC_ARG_TYPE index={i} equal={tx.equal ty}\nLEFT={repr tx}\nRIGHT={repr ty}"
        | _, _ => logInfo m!"MC_ARG_TYPE index={i} unavailable"
    return true
  match a, b with
  | .forallE n d body _, .forallE _ d' body' _ =>
    if (← firstMonoidalPair d d' s!"{path}/domain") then return true
    withLocalDeclD n d fun x =>
      firstMonoidalPair (body.instantiate1 x) (body'.instantiate1 x) s!"{path}/body"
  | .app f x, .app g y =>
    if (← firstMonoidalPair f g s!"{path}/fn") then return true
    firstMonoidalPair x y s!"{path}/arg"
  | _, _ => return false

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let some info := env.find? ``realInlineCone | throwError "missing realInlineCone"
  let v := info.value! true
  let .ok inferred := Kernel.check env default v | throwError "value type check failed"
  logInfo m!"ROOT value={repr v}\nROOT_TYPE={repr info.type}\nROOT_INFERRED={repr inferred}"
  let found ← liftTermElabM <| firstProof env inferred info.type "root"
  logInfo m!"FIRST_PROOF_FOUND={found}"
  let mcFound ← liftTermElabM <| firstMonoidalPair inferred info.type "root"
  logInfo m!"MONOIDAL_PAIR_FOUND={mcFound}"
  for auxName in [`HistoricalR2.realInlineCone._proof_1,
      `HistoricalR2.realInlineCone._proof_12] do
    let some aux := env.find? auxName | throwError m!"missing {auxName}"
    logInfo m!"AUX_NAME={auxName}\nAUX_TYPE={repr aux.type}\nAUX_VALUE={repr (aux.value! true)}"

end HistoricalR2
