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
  let set := ((← IO.getEnv "KQ_SET").getD "info").splitOn ","
  withLCtx lctx #[] do
    let nRef ← IO.mkRef 1
    -- Steps are taken from the trace file of each run; the run number links them.
    let q (grp tag : String) (x y : Expr) : MetaM Unit := do
      unless set.contains grp do return
      nRef.modify (· + 1)
      let r := Lean.Kernel.isDefEq env lctx x y
      let ok := match r with | .ok true => "true" | .ok false => "false" | .error _ => "error"
      outLn s!"RUN\t{← nRef.get}\t{grp}\t{tag}\t{ok}"
    let A := a.getAppArgs; let B := b.getAppArgs
    let L (ps : List (Nat × Expr)) : Expr := mkAppN a.getAppFn (ps.foldl (fun as (i, e) => as.set! i e) A)
    let wh (x : Expr) : MetaM Expr := do match Lean.Kernel.whnf env lctx x with | .ok r => pure r | .error _ => throwError "whnf"
    let where' (tag : String) (l r : Expr) : MetaM Unit := do
      if set.contains "info" then
        for s in ["_proof_1", "_proof_3"] do
          outLn s!"LEAF\t{tag}\t{s}\t{(pathTo s l).map (String.intercalate " > ")}\t{(pathTo s r).isSome}"
        showDiffs tag l r
    let nm := #["α", "r", "β", "f", "h", "q"]
    for i in [0:6] do where' nm[i]! A[i]! B[i]!
    -- h: the statement, as a term
    let hl ← inferType A[4]!; let hr ← inferType B[4]!
    where' "h statement" hl hr
    if set.contains "info" then
      withOptions (fun o => o.set `pp.proofs true |>.set `pp.deepTerms true |>.set `pp.maxSteps (1000000:Nat)) do
        outLn s!"HTYPE LEFT\n{← ppExpr hl}\nHTYPE RIGHT\n{← ppExpr hr}"
      withOptions (fun o => ((o.set `pp.explicit true).set `pp.maxSteps (2000000 : Nat)).set `pp.deepTerms true) do
        for i in [2, 3, 4] do outLn s!"PP {nm[i]!} LEFT\n{← ppExpr A[i]!}\nPP {nm[i]!} RIGHT\n{← ppExpr B[i]!}"
    -- whole lift: the 2 x 2 x 2 matrix
    for (g, ps) in [("m000", []), ("m100", [2]), ("m010", [3]), ("m001", [4]), ("m110", [2,3]), ("m101", [2,4]), ("m011", [3,4]), ("m111", [2,3,4])] do
      q g s!"aligned {ps.map (nm[·]!)}" (L (ps.map fun i => (i, B[i]!))) b
    -- one parameter alone, with the proofs aligned
    for i in [2, 3, 4] do
      for (v, is) in [("original", []), ("P1", ["1"]), ("P3", ["3"]), ("P1+P3", ["1","3"])] do
        q s!"p{i}" s!"{nm[i]!} alone, aligned {v}" (if is.isEmpty then A[i]! else unabs env is A[i]!) B[i]!
    -- β = F ⟶ G
    let bl := A[2]!.getAppArgs; let br := B[2]!.getAppArgs
    if bl.size != 4 then throwError "β has {bl.size} arguments"
    let mkB (ps : List Nat) := mkAppN A[2]!.getAppFn (ps.foldl (fun as i => as.set! i br[i]!) bl)
    q "b" "β, source functor aligned" (mkB [2]) B[2]!
    q "b" "β, target functor aligned" (mkB [3]) B[2]!
    q "b" "β, both functors aligned" (mkB [2,3]) B[2]!
    q "b" "source functor alone" bl[2]! br[2]!
    q "b" "target functor alone" bl[3]! br[3]!
    where' "β source functor" bl[2]! br[2]!; where' "β target functor" bl[3]! br[3]!
    -- f = fun x : D => body
    let .lam n dl fl bi := A[3]! | throwError "f"
    let .lam _ dr fr _ := B[3]! | throwError "f"
    q "f" "f, binder type aligned" (.lam n dr fl bi) B[3]!
    q "f" "f, body aligned" (.lam n dl fr bi) B[3]!
    where' "f binder type" dl dr; where' "f body" fl fr
    let ftl ← inferType A[3]!; let ftr ← inferType B[3]!
    q "f" "type of f alone" ftl ftr
    withLocalDecl `x .default dr fun x => do
      let lctx ← getLCtx
      let whx (e : Expr) : MetaM Expr := do match Lean.Kernel.whnf env lctx e with | .ok r => pure r | .error _ => throwError "whnf"
      let ml ← whx (fl.instantiate1 x); let mr ← whx (fr.instantiate1 x)
      let las := ml.getAppArgs; let ras := mr.getAppArgs
      if set.contains "info" then
        outLn s!"BODY {head ml} | {head mr}"
        for i in [0:las.size] do where' s!"f value argument {i}" las[i]! ras[i]!
      let V (ps : List Nat) := mkAppN ml.getAppFn (ps.foldl (fun as i => as.set! i ras[i]!) las)
      let q (g t : String) (x' y : Expr) : MetaM Unit := q g t (.lam n dr (x'.abstract #[x]) bi) (.lam n dr (y.abstract #[x]) bi)
      let c := ml.getAppNumArgs
      q "fv" "f value (reduced), nothing aligned" ml mr
      q "fv" "f value, component map aligned" (V [c-2]) mr
      q "fv" "f value, naturality aligned" (V [c-1]) mr
      q "fv" "f value, component map and naturality aligned" (V [c-2,c-1]) mr
    -- h: a variable of the required statement stands for the proof, so that only its statement matters
    let rec split (x y : Expr) (k : Nat) : MetaM (List (String × Expr)) := do
      -- replace the binder types (relation) or one side of the final equation of `x` by those of `y`
      let rec go (x y : Expr) (w : String) (d : Nat) : Expr := match x, y with
        | .forallE n t b i, .forallE _ t' b' _ => .forallE n (if w.contains 'R' then t' else t) (go b b' w (d+1)) i
        | x, y => if x.isAppOfArity ``Eq 3 && y.isAppOfArity ``Eq 3 then
            let xa := x.getAppArgs; let ya := y.getAppArgs
            mkAppN x.getAppFn #[if w.contains 'T' then ya[0]! else xa[0]!, if w.contains 'l' then ya[1]! else xa[1]!, if w.contains 'r' then ya[2]! else xa[2]!]
          else x
      return [("nothing aligned", go x y "" k), ("left side aligned", go x y "l" k), ("right side aligned", go x y "r" k), ("both sides aligned", go x y "lr" k), ("relation (binder types) aligned", go x y "R" k), ("relation and type of the equation aligned", go x y "RT" k), ("everything aligned", go x y "RTlr" k)]
    let hl' ← Core.betaReduce hl; let hr' ← Core.betaReduce hr
    for (t, e) in ← split hl' hr' 0 do
      q "h" s!"statement of h, {t}" e hr'
