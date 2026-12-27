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

def outLn {m : Type → Type} [Monad m] [MonadLiftT IO m] (t : String) : m Unit := do
  let p := ((← (IO.getEnv "KQ_LOG" : IO _)).getD "/dev/null")
  (do let h ← IO.FS.Handle.mk p .append; h.putStrLn t : IO Unit)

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
  outLn s!"DIFF\t{tag}\t{a.size}\t{c.toList.map fun (k, n) => s!"{n} x {k}"}"

/-- Reduce `x` and `y` to constructors, below binders and inside fields, and rebuild `x`.
With `rep`, every proof in a field of `x` is replaced by the proof in the same field of `y`. -/
partial def expose (rep : Bool) (stop : Name → Bool) (x y : Expr) (d : Nat := 8) : MetaM Expr := do
  if d == 0 then return x
  let env ← getEnv; let lctx ← getLCtx
  let wh (e : Expr) : MetaM Expr := do match Lean.Kernel.whnf env lctx e with | .ok r => pure r | .error _ => throwError "whnf"
  let x' ← wh x; let y' ← wh y
  match x', y' with
  | .lam n t b bi, .lam _ _ b' _ =>
    withLocalDecl n bi t fun v => do
      let r ← expose rep stop (b.instantiate1 v) (b'.instantiate1 v) (d-1)
      return .lam n t (r.abstract #[v]) bi
  | _, _ =>
    let (.const c _, .const c' _) := (x'.getAppFn, y'.getAppFn) | return x
    let some (.ctorInfo ci) := env.find? c | return x
    if c != c' || stop c then return x
    let mut xs := x'.getAppArgs; let ys := y'.getAppArgs
    for i in [ci.numParams : xs.size] do
      if ← isProof ys[i]! then xs := if rep then xs.set! i ys[i]! else xs
      else if ← isType xs[i]! then pure ()
      else xs := xs.set! i (← expose rep stop xs[i]! ys[i]! (d-1))
    return mkAppN x'.getAppFn xs

/-- Rebuild a group as nested constructors down to its operations, replacing data fields by `fd` and laws by `fl`. -/
partial def rebuild (fd : Name → Expr → Expr → MetaM Expr) (fl : Expr → Expr → Expr) (x y : Expr) : MetaM Expr := do
  let env ← getEnv; let lctx ← getLCtx
  let wh (e : Expr) : MetaM Expr := do match Lean.Kernel.whnf env lctx e with | .ok r => pure r | .error _ => throwError "whnf"
  let x' ← wh x; let y' ← wh y
  let .const c _ := x'.getAppFn | throwError "rebuild"
  let some (.ctorInfo ci) := env.find? c | throwError "rebuild"
  let names := getStructureFields env ci.induct
  let mut xs := x'.getAppArgs; let ys := y'.getAppArgs
  for i in [ci.numParams : xs.size] do
    let f := names[i - ci.numParams]!
    if ← isProof ys[i]! then xs := xs.set! i (fl xs[i]! ys[i]!)
    else if [`add, `neg, `sub, `nsmul, `zsmul, `zero].contains f then xs := xs.set! i (← fd f xs[i]! ys[i]!)
    else xs := xs.set! i (← rebuild fd fl xs[i]! ys[i]!)
  return mkAppN x'.getAppFn xs

run_meta do
  let env ← getEnv
  let some (ConstantInfo.defnInfo d) := env.find? `HistoricalR2.realInlineCone | throwError "no decl"
  let .ok ty := Lean.Kernel.check env {} d.value | throwError "check"
  let line (tag : String) (r : Except Kernel.Exception Bool) : MetaM Unit := do
    let (st, ca) := kqLast ((← IO.monoNanosNow) % 1000)
    let ok := match r with | .ok b => toString b | .error e => match e with | .other m => s!"error {m}" | .deepRecursion => "error deep" | .appTypeMismatch .. => "error app" | .unknownConstant _ n => s!"error unknown {n}" | .deterministicTimeout => "error timeout" | .excessiveMemory => "error memory" | .invalidProj .. => "error proj" | .funExpected .. => "error fun" | .typeExpected .. => "error type" | _ => "error"
    outLn s!"PROBE\t{tag}\t{ok}\t{st}\t{ca}"
  let m0 ← IO.monoNanosNow
  let r := Lean.Kernel.isDefEq env {} ty d.type
  match r with | .ok _ => line "root" r | .error _ => line "root" r
  outLn s!"root ms {((← IO.monoNanosNow) - m0) / 1000000}"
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
  withLCtx lctx #[] do
    let nRef ← IO.mkRef 1
    let q (grp tag : String) (x y : Expr) : MetaM Unit := do
      nRef.modify (· + 1)
      let r := Lean.Kernel.isDefEq env (← getLCtx) x y
      let ok := match r with | .ok true => "true" | .ok false => "false" | .error _ => "error"
      outLn s!"RUN\t{← nRef.get}\t{grp}\t{tag}\t{ok}"
    let A := a.getAppArgs; let B := b.getAppArgs
    let setA (ps : List (Nat × Expr)) : Expr := mkAppN a.getAppFn (ps.foldl (fun as (i, e) => as.set! i e) A)
    let a1 := unabs env ["1"] a; let a3 := unabs env ["3"] a; let a13 := unabs env ["1", "3"] a
    outLn s!"operands {head a} category {head A[0]!}, both aligned = right as written: {a13 == b}"
    for i in [2, 3, 4] do
      for s in ["_proof_1", "_proof_3"] do outLn s!"LEAF\targument {i}\t{s}\t{(pathTo s A[i]!).map (String.intercalate " > ")}"
    q "pair" "original" a b
    q "pair" "source aligned" (setA [(3, B[3]!)]) b
    q "pair" "target aligned" (setA [(4, B[4]!)]) b
    q "pair" "source and target aligned" (setA [(3, B[3]!), (4, B[4]!)]) b
    q "pair" "group instance aligned" (setA [(2, B[2]!)]) b
    q "pair" "P1 aligned" a1 b
    q "pair" "P3 aligned" a3 b
    q "pair" "P1 and P3 aligned" a13 b
    -- fields
    let fields (z : Expr) : MetaM (Array (String × Bool × Expr)) := do
      let out ← IO.mkRef #[]
      let rec go (z : Expr) (d : Nat) : MetaM Unit := do
        if d == 0 then return
        let z' ← match Lean.Kernel.whnf env (← getLCtx) z with | .ok r => pure r | .error _ => throwError "whnf"
        let .const c _ := z'.getAppFn | return
        let some (.ctorInfo ci) := env.find? c | return
        let names := getStructureFields env ci.induct
        let zs := z'.getAppArgs
        for i in [ci.numParams : zs.size] do
          let f := names[i - ci.numParams]!
          if ← isProof zs[i]! then out.modify (·.push (f.toString, true, zs[i]!))
          else if [`add, `neg, `sub, `nsmul, `zsmul, `zero].contains f then out.modify (·.push (f.toString, false, zs[i]!))
          else go zs[i]! (d-1)
      go z 6
      out.get
    let fa ← fields a; let fb ← fields b
    let f1 ← fields a1; let f3 ← fields a3; let f13 ← fields a13
    let info (tag : String) (x y : Expr) : MetaM Unit := do
      for s in ["_proof_1", "_proof_3"] do outLn s!"LEAF\t{tag}\t{s}\t{(pathTo s x).map (String.intercalate " > ")}"
    let nostop := fun (_ : Name) => false
    for i in [0:fa.size] do
      let (n, law, x) := fa[i]!; let (_, _, y) := fb[i]!
      info n x y
      if law then
        let t ← inferType x; let s ← inferType y
        withOptions (fun o => o.set `pp.maxSteps (100000 : Nat)) do outLn s!"LAW\t{n}\t{((← ppExpr s).pretty 100000).replace "\n" " "}"
        q "law" n x y
        q "lawstatement" n t s
      else
        let ex ← expose false nostop x y; let al ← expose true nostop x y
        let ey ← expose false nostop y y
        outLn s!"HEAD\t{n}\t{head x}\t{head y}\t{head (Expr.getForallBody (← inferType x))}"
        withOptions (fun o => o.set `pp.maxSteps (100000 : Nat)) do outLn s!"OPERATION\t{n}\t{((← ppExpr ey).pretty 100000).replace "\n" " "}"
        withOptions (fun o => ((o.set `pp.explicit true).set `pp.maxSteps (2000000 : Nat)).set `pp.deepTerms true) do
          outLn s!"RAW {n} LEFT\n{← ppExpr x}\nRAW {n} RIGHT\n{← ppExpr y}\nENDRAW"
        q "data" n x y
        q "datatype" n (← inferType x) (← inferType y)
        q "exposed" n ex ey
        q "proofsaligned" n al ey
      q "P1" n f1[i]!.2.2 y
      q "P3" n f3[i]!.2.2 y
      q "P1P3" n f13[i]!.2.2 y
    -- the group as constructors, with the proofs of one kind replaced by those of the right side
    let keep := fun (_ : Name) (x _ : Expr) => (pure x : MetaM Expr)
    let align := fun (_ : Name) (x y : Expr) => expose true nostop x y
    let ex := fun (_ : Name) (x y : Expr) => expose false nostop x y
    let kl := fun (x _ : Expr) => x
    let al := fun (_ y : Expr) => y
    let y0 ← rebuild keep kl b b
    let y1 ← rebuild ex kl b b
    q "matrix" "constructors only: data original, laws original" (← rebuild keep kl a b) y0
    q "matrix" "constructors only: data original, laws aligned" (← rebuild keep al a b) y0
    q "matrix" "operations unfolded: data original, laws original" (← rebuild ex kl a b) y1
    q "matrix" "operations unfolded: proofs in data aligned, laws original" (← rebuild align kl a b) y1
    q "matrix" "operations unfolded: data original, laws aligned" (← rebuild ex al a b) y1
    q "matrix" "operations unfolded: proofs in data aligned, laws aligned" (← rebuild align al a b) y1
    outLn "END"
