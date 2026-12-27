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

/-- The smallest pairs of subterms in which `x` and `y` differ as written, each pair once. -/
partial def diffs (x y : Expr) : StateM (Std.HashSet (Expr × Expr) × Array (Expr × Expr)) Unit := do
  if x == y || (← get).1.contains (x, y) then return
  modify fun (s, a) => (s.insert (x, y), a)
  match x, y with
  | .mdata _ x, _ => diffs x y
  | _, .mdata _ y => diffs x y
  | .lam _ t b _, .lam _ t' b' _ | .forallE _ t b _, .forallE _ t' b' _ => diffs t t'; diffs b b'
  | .letE _ t v b _, .letE _ t' v' b' _ => diffs t t'; diffs v v'; diffs b b'
  | .proj _ i e, .proj _ i' e' => if i == i' then diffs e e' else modify fun (s, a) => (s, a.push (x, y))
  | .app .., .app .. =>
    if x.getAppFn == y.getAppFn && x.getAppNumArgs == y.getAppNumArgs then
      for u in x.getAppArgs, v in y.getAppArgs do diffs u v
    else modify fun (s, a) => (s, a.push (x, y))
  | _, _ => modify fun (s, a) => (s, a.push (x, y))

def showDiffs (tag : String) (x y : Expr) : MetaM Unit := do
  let (_, _, a) := (diffs x y).run ({}, #[]) |>.run
  let mut c : Std.HashMap String Nat := {}
  for (u, v) in a do let k := s!"{head u}  |  {head v}"; c := c.insert k (c.getD k 0 + 1)
  IO.println s!"DIFF\t{tag}\t{a.size}\t{c.toList.map fun (k, n) => s!"{n} x {k}"}"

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
  -- A second copy of all local variables, to state the same comparison about other objects.
  let mut news2 : Array Expr := #[]
  for decl? in lctx0.decls do
    let some dcl := decl? | continue
    let id : FVarId := ⟨(`kq2).mkNum news2.size⟩
    let o2 := olds.extract 0 news2.size
    let ty := dcl.type.replaceFVars o2 news2
    lctx := match dcl.value? with
      | some v => lctx.mkLetDecl id dcl.userName ty (v.replaceFVars o2 news2)
      | none => lctx.mkLocalDecl id dcl.userName ty dcl.binderInfo
    news2 := news2.push (mkFVar id)
  let a := a0.replaceFVars olds news
  let b := b0.replaceFVars olds news
  IO.println s!"local variables {olds.size}"
  withLCtx lctx #[] do
    let q (tag : String) (x y : Expr) : MetaM Unit := do line tag (Lean.Kernel.isDefEq env lctx x y)
    let wh (x : Expr) : MetaM Expr := do match Lean.Kernel.whnf env lctx x with | .ok r => pure r | .error _ => throwError "whnf"
    let A := a.getAppArgs; let B := b.getAppArgs
    IO.println s!"captured {head a} {head b} "
    for i in [0:5] do
      IO.println s!"ARG {i} {head A[i]!} | {head B[i]!} structurally equal {A[i]! == B[i]!}"
      for s in ["_proof_1", "_proof_3"] do
        IO.println s!"   {s} left {(pathTo s A[i]!).map (String.intercalate " > ")}"
        IO.println s!"   {s} right {(pathTo s B[i]!).map (String.intercalate " > ")}"
    if (← IO.getEnv "KQ_PP").isSome then
      let o := fun (o : Options) => ((o.set `pp.explicit true).set `pp.maxSteps (2000000 : Nat)).set `pp.deepTerms true
      withOptions o do
        for i in [2, 3, 4] do
          IO.println s!"PP {i} LEFT\n{← ppExpr A[i]!}\nPP {i} RIGHT\n{← ppExpr B[i]!}"
    q "baseline" a b
    for i in [2, 3, 4] do showDiffs s!"argument {i}" A[i]! B[i]!
    q "baseline again, fresh checker" a b
    q "left = left" a (a.instantiateLevelParams [] [])
    q "right = right" b (b.instantiateLevelParams [] [])
    let setA (ps : List (Nat × Expr)) : Expr := mkAppN a.getAppFn (ps.foldl (fun as (i, e) => as.set! i e) A)
    let a1 := unabs env ["1"] a; let a3 := unabs env ["3"] a; let a13 := unabs env ["1", "3"] a
    IO.println s!"aligned both structurally equal {a13 == b}"
    q "P1 aligned" a1 b; q "P3 aligned" a3 b; q "P1 and P3 aligned" a13 b
    q "instance aligned" (setA [(2, B[2]!)]) b
    q "source aligned" (setA [(3, B[3]!)]) b
    q "target aligned" (setA [(4, B[4]!)]) b
    q "source and target aligned" (setA [(3, B[3]!), (4, B[4]!)]) b
    q "instance and source aligned" (setA [(2, B[2]!), (3, B[3]!)]) b
    q "instance and target aligned" (setA [(2, B[2]!), (4, B[4]!)]) b
    for i in [2, 3, 4] do q s!"operand {i} alone" A[i]! B[i]!
    -- fields
    let rec go (tag : String) (depth : Nat) (x y : Expr) : MetaM Unit := do
      let x' ← wh x; let y' ← wh y
      let (.const n _, .const m _) := (x'.getAppFn, y'.getAppFn) | return
      if n != m then return
      let some (.ctorInfo c) := env.find? n | return
      q s!"{tag} exposed {n}" x' y'
      if tag.startsWith "group" then showDiffs s!"{tag} exposed" x' y'
      let xs := x'.getAppArgs; let ys := y'.getAppArgs
      let names := (getStructureFields env c.induct)
      for i in [c.numParams : xs.size] do
        let nm := s!"{tag}.{names[i - c.numParams]!}"
        let isP ← (do let t ← inferType ys[i]!; isProp t)
        q s!"{nm}{if isP then " (law)" else ""}" xs[i]! ys[i]!
        if nm.startsWith "group" then
          showDiffs nm xs[i]! ys[i]!
          if isP then showDiffs s!"{nm} (statement)" (← inferType xs[i]!) (← inferType ys[i]!)
        if isP then
          let t ← inferType xs[i]!; let s ← inferType ys[i]!
          q s!"{nm} (statement)" t s
        else if depth > 0 then
          let t ← whnf (← inferType ys[i]!)
          if let .const s _ := t.getAppFn then if isStructure env s then go nm (depth - 1) xs[i]! ys[i]!
    go "group" 5 a b
    go "P1 aligned: group" 5 a1 b
    go "P3 aligned: group" 5 a3 b
    go "endpoints aligned: group" 5 (setA [(3, B[3]!), (4, B[4]!)]) b
    go "instance aligned: group" 5 (setA [(2, B[2]!)]) b
    -- caches, in one checker
    let sq (tag : String) (w f : Bool) (a b c d : Expr) : MetaM Unit := do line tag (kqSeq env lctx w f a b c d)
    sq "same pair again, same checker" false true a b a b
    sq "same pair reversed, same checker" false true a b b a
    sq "after weak-head reduction of both" true false a b a b
    sq "after the pair: instance written in the other form" false true a b (setA [(2, B[2]!)]) b
    sq "after the pair: P1 written in the other form" false true a b a1 b
    let fixed := A[0]!.app A[1]! |>.app A[2]!
    let fixed := fixed.app (B[2]!)
    let keep := (List.range olds.size).filter fun i => fixed.containsFVar news[i]!.fvarId!
    IO.println s!"copy: {olds.size - keep.length} of {olds.size} variables renamed"
    -- Variables of the group instance stay; the declarations of the renamed ones must refer to the kept ones.
    let mut lctx := lctx
    let mut tgt : Array Expr := #[]
    for i in [0:olds.size] do
      if keep.contains i then tgt := tgt.push news[i]! else
        let id : FVarId := ⟨(`kq3).mkNum i⟩
        let dcl := lctx.get! news[i]!.fvarId!
        let ty := dcl.type.replaceFVars (news.extract 0 i) tgt
        lctx := match dcl.value? with
          | some v => lctx.mkLetDecl id dcl.userName ty (v.replaceFVars (news.extract 0 i) tgt)
          | none => lctx.mkLocalDecl id dcl.userName ty dcl.binderInfo
        tgt := tgt.push (mkFVar id)
    let q (tag : String) (x y : Expr) : MetaM Unit := do line tag (Lean.Kernel.isDefEq env lctx x y)
    let sq (tag : String) (w f : Bool) (a b c d : Expr) : MetaM Unit := do line tag (kqSeq env lctx w f a b c d)
    let tgt' := tgt
    let mv := fun (e : Expr) => e.replaceFVars olds tgt'
    let a' := mv a0; let b' := mv b0
    let A' := a'.getAppArgs
    IO.println s!"copy: instance unchanged {A'[2]! == A[2]!}, source unchanged {A'[3]! == A[3]!}, target unchanged {A'[4]! == A[4]!}"
    q "copy with other variables, fresh checker" a' b'
    sq "same instances, other variables, after the pair" false true a b a' b'
    sq "same instances, other variables, after weak-head reduction of the first pair only" true false a b a' b'
