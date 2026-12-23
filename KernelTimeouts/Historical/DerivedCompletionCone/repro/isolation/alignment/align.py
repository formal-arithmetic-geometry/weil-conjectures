"""Alignment and fixed-operand head tests with the stock kernel. Run in this directory; writes temporary modules here."""
import os,re,subprocess
R="../../"; B=os.path.expanduser("~/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean")
E={**os.environ,"LEAN_NUM_THREADS":"1","LEAN_PATH":"."}
T='''import Lean
import %(mod)s
open Lean Meta Elab Command ZeroDiagram

def ker (env : Environment) (lctx : LocalContext) (lbl : String) (a b : Expr) : CommandElabM Unit := do
  let ta := Kernel.check env lctx a
  let tb := Kernel.check env lctx b
  let okT : Bool := match ta, tb with
    | .ok x, .ok y => (match Kernel.isDefEq env lctx x y with | .ok r => r | _ => false)
    | _, _ => false
  let run := do
    let t0 ← liftIO IO.getNumHeartbeats
    let r : Bool := match Kernel.isDefEq env lctx a b with | .ok r => r | .error _ => false
    let t1 ← liftIO IO.getNumHeartbeats
    return (r, t1 - t0)
  let _ ← run
  let (r, h) ← run
  logInfo m!"ROW {lbl} | typesOK={okT} same={a == b} defeq={r} HB={h}"

-- fresh structural copy, to check that rebuilding changes nothing
partial def rebuild (e : Expr) : Expr := match e with
  | .app f a => .app (rebuild f) (rebuild a)
  | e => e

run_cmd do
  let env ← getEnv
  let some (.defnInfo info) := env.find? `canonicalSections | throwError "missing"
  let .ok inferred := Kernel.check env .empty info.value | throwError "check"
  -- the two instance families: last argument `inst` of Sections in the two types
  let getInst := fun (e : Expr) => Id.run do
    let b := e.getForallBody
    return b
  let bl := getInst inferred; let br := getInst info.type
  let argsL := bl.getAppArgs; let argsR := br.getAppArgs
  let diffs := (List.range argsL.size).filter fun i => argsL[i]! != argsR[i]!
  logInfo m!"ROW differing argument slots of Sections: {diffs} of {argsL.size}; heads equal={bl.getAppFn == br.getAppFn}"
  let i := diffs.head!
  -- open the telescope
  let (rows, lctx) ← liftTermElabM do
    forallTelescope info.type fun xs _ => do
      let fL := argsL[i]!.instantiateRev xs; let fR := argsR[i]!.instantiateRev xs
      let Y := xs[xs.size-1]!
      let Y0 := mkApp Y (mkNatLit 0)
      let iL := (mkApp fL (mkNatLit 0)).headBeta; let iR := (mkApp fR (mkNatLit 0)).headBeta
      let Cx := mkApp2 (mkConst ``Complex) Y0 iL
      withLocalDeclD `K Cx fun K => do
        let src := fun (i : Expr) => mkApp3 (mkConst ``Complex.A) Y0 i K
        let zero := fun (r s : Expr) => mkApp3 (mkConst ``ZM.zero) Y0 r (src s)
        let grp := fun (s : Expr) => mkApp3 (mkConst ``RawPA.homGroup) (mkConst ``paEval) (src s) Y0
        let mo := fun (h : Name) (i : Expr) => mkAppN (mkConst h) (if xs.size == 2 then #[xs[0]!, Y0, i] else #[Y0, i])
        let rows : Array (String × Expr × Expr) := #[
          ("instance", iL, iR),
          ("source object", src iL, src iR),
          ("zero: original", zero iL iL, zero iR iR),
          ("zero: sham rebuild", rebuild (zero iL iL), rebuild (zero iR iR)),
          ("zero: receiver aligned", zero iR iL, zero iR iR),
          ("zero: source aligned", zero iL iR, zero iR iR),
          ("zero: both aligned", zero iR iR, zero iR iR),
          ("group: original (receiver paEval on both sides)", grp iL, grp iR),
          ("group: source aligned", grp iR, grp iR),
          ("group zero: original", mkApp2 (mkConst ``G.zero) (mkApp2 (mkConst ``Hom) (src iL) Y0) (grp iL), mkApp2 (mkConst ``G.zero) (mkApp2 (mkConst ``Hom) (src iR) Y0) (grp iR)),
          ("HEAD orig", mo ``middleObjects iL, mo ``middleObjects iR),
          ("HEAD abbrev/abbrev", mo `aliasAbbrev iL, mo `aliasAbbrev iR),
          ("HEAD regular/regular", mo `aliasRegular iL, mo `aliasRegular iR),
          ("HEAD abbrev/regular", mo `aliasAbbrev iL, mo `aliasRegular iR),
          ("HEAD regular/abbrev", mo `aliasRegular iL, mo `aliasAbbrev iR)]
        logInfo m!"ROW source sides: {src iL}  /  receiver instance L = {iL}  /  R = {iR}"
        return (rows, ← getLCtx)
  let some (.defnInfo m) := env.find? ``middleObjects | throwError "mo"
  let mk := fun (n : Name) (h : ReducibilityHints) => Declaration.defnDecl { m with name := n, hints := h, all := [n] }
  let some (.defnInfo reg) := env.find? ``zeroSection | throwError "zs"
  let .ok env1 := env.addDeclCore 0 4096 (mk `aliasAbbrev .abbrev) none | throwError "a1"
  let .ok env2 := env1.addDeclCore 0 4096 (mk `aliasRegular (.regular (reg.hints.getHeightEx + 5))) none | throwError "a2"
  let hs := match m.hints with | .abbrev => "abbrev" | .opaque => "opaque" | .regular n => s!"regular {n}"
  logInfo m!"ROW hints middleObjects={hs}"
  for (l, a, b) in rows do ker env2 lctx l a b
'''
for name,f in (("Graph Abbrev","visible-delay/TargetsGraphAbbrev"),("Graph Def","visible-delay/TargetsGraphDef"),("Forward Abbrev","simplified/TargetsForwardAbbrev")):
    s=open(R+f+".lean").read(); s=re.sub(r"\b321\b","1",s); m="Al"+name.replace(" ",""); open(m+".lean","w").write(s)
    subprocess.run([B,"-o",m+".olean",m+".lean"],env=E,check=True,capture_output=True)
    open("PAl.lean","w").write(T%{"mod":m}); p=subprocess.run([B,"PAl.lean"],env=E,text=True,capture_output=True)
    print("=====",name); o=p.stdout+p.stderr
    print("\n".join(l for l in o.splitlines() if "ROW" in l or "error" in l or l.startswith(" "))[:6000])
