import WeilConjectures.CategoryTheory.DerivedCategory.Complete.Defs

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

end HistoricalR2

open Lean Meta

@[extern "lean_kq_last"] opaque kqLast (n : Nat) : Nat × Nat
@[extern "lean_kq_captured"] opaque kqCaptured (u : Unit) : Option (Expr × Expr × LocalContext)
@[extern "lean_kq_seq"] opaque kqSeq (env : Environment) (lctx : LocalContext) (warm first : Bool)
  (a b c d : Expr) : Except Kernel.Exception Bool

/-- Replace the abstracted proof `realInlineCone._proof_i` by its body. -/
def unabs (env : Environment) (is : List String) (e : Expr) : Expr :=
  e.replace fun s => match s.getAppFn with
    | .const n ls =>
      if (`HistoricalR2.realInlineCone).isPrefixOf n && is.any (fun i => n.toString.endsWith ("_proof_" ++ i)) then
        match env.find? n with
        | some (.thmInfo t) =>
          let as := s.getAppArgs
          if as.size ≥ t.value.getNumHeadLambdas then some ((t.value.instantiateLevelParams t.levelParams ls).beta as) else none
        | _ => none
      else none
    | _ => none

def head (e : Expr) : String := match e.getAppFn with
  | .const n _ => s!"{n}/{e.getAppNumArgs}" | .fvar _ => "fvar" | .proj n i _ => s!"proj {n}.{i}" | .lam .. => "fun" | .forallE .. => "forall" | _ => "?"

/-- Positions of the first occurrence of an abstracted proof, as a path of heads and argument indices. -/
partial def pathTo (sfx : String) (e : Expr) : Option (List String) :=
  if (e.find? fun x => x.isConst && (`HistoricalR2.realInlineCone).isPrefixOf x.constName! && x.constName!.toString.endsWith sfx).isNone then none else
  match e with
  | .const n _ => some [n.toString]
  | .app .. =>
    let as := e.getAppArgs
    match pathTo sfx e.getAppFn with
    | some p => some p
    | none => Id.run do
      for h : i in [0:as.size] do
        if let some p := pathTo sfx as[i] then return some (s!"{head e}[{i}]" :: p)
      return none
  | .lam _ t b _ | .forallE _ t b _ => (pathTo sfx t).map ("binder type" :: ·) <|> (pathTo sfx b).map ("body" :: ·)
  | .letE _ t v b _ => (pathTo sfx t).map ("let type" :: ·) <|> (pathTo sfx v).map ("let value" :: ·) <|> pathTo sfx b
  | .mdata _ b => pathTo sfx b
  | .proj s i b => (pathTo sfx b).map (s!"proj {s}.{i}" :: ·)
  | _ => none

def countOcc (sfx : String) (e : Expr) : Nat := Id.run do
  let mut n := 0
  for c in e.getUsedConstants do if (`HistoricalR2.realInlineCone).isPrefixOf c && c.toString.endsWith sfx then n := n + 1
  return n

run_meta do
  let env ← getEnv
  let some (ConstantInfo.defnInfo d) := env.find? `HistoricalR2.realInlineCone | throwError "no decl"
  let .ok ty := Lean.Kernel.check env {} d.value | throwError "check"
  let line (tag : String) (r : Except Kernel.Exception Bool) : MetaM Unit := do
    let (st, ca) := kqLast ((← IO.monoNanosNow) % 1000)
    let ok := match r with | .ok b => toString b | .error e => match e with | .other m => s!"error {m}" | .deepRecursion => "error deep" | .appTypeMismatch .. => "error app" | .unknownConstant _ n => s!"error unknown {n}" | .deterministicTimeout => "error timeout" | .excessiveMemory => "error memory" | .invalidProj .. => "error proj" | .funExpected .. => "error fun" | .typeExpected .. => "error type" | _ => "error"
    IO.println s!"PROBE\t{tag}\t{ok}\t{st}\t{ca}"
  let m0 ← IO.monoNanosNow
  let r := Lean.Kernel.isDefEq env {} ty d.type
  match r with | .ok _ => line "root" r | .error _ => line "root" r
  IO.println s!"root ms {((← IO.monoNanosNow) - m0) / 1000000}"
  for (nm, e) in [("inferred", ty), ("declared", d.type)] do
    for x in ["_proof_1", "_proof_3"] do IO.println s!"ROOT {nm} {x} {(pathTo x e).map (String.intercalate " > ")}"
  let some (a0, b0, lctx0) := kqCaptured () | return
  -- A fresh checker numbers its variables from the start again, so rename the captured ones.
  let mut lctx : LocalContext := {}
  let mut olds : Array Expr := #[]
  let mut news : Array Expr := #[]
  for decl? in lctx0.decls do
    let some dcl := decl? | continue
    let id : FVarId := ⟨(`kq).mkNum olds.size⟩
    let ty := dcl.type.replaceFVars olds news
    lctx := match dcl.value? with
      | some v => lctx.mkLetDecl id dcl.userName ty (v.replaceFVars olds news)
      | none => lctx.mkLocalDecl id dcl.userName ty dcl.binderInfo
    olds := olds.push (mkFVar dcl.fvarId); news := news.push (mkFVar id)
  let a := a0.replaceFVars olds news
  let b := b0.replaceFVars olds news
  IO.println s!"local variables {olds.size}"
  withLCtx lctx #[] do
    let A := a.getAppArgs; let B := b.getAppArgs
    IO.println s!"captured {head a} {head b}"
    for i in [0:A.size] do
      IO.println s!"ARG {i} {head A[i]!} | {head B[i]!} structurally equal {A[i]! == B[i]!}"
      for s in ["_proof_1", "_proof_3"] do
        IO.println s!"   {s} left {(pathTo s A[i]!).map (String.intercalate " > ")}"
        IO.println s!"   {s} right {(pathTo s B[i]!).map (String.intercalate " > ")}"
    for i in [0:A.size] do
      IO.println s!"SHORT {i} LEFT\n{← ppExpr A[i]!}\nSHORT {i} RIGHT\n{← ppExpr B[i]!}"
